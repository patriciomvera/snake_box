import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2314786 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 68727732019261) (lf 155653) (lf 155653)) (node (lf 30239724216359) (lf 15301910628) (lf 30239724216359) (lf 30239724216359)) (lf 8523341871) (lf 140202699612367)) (node (node (lf 1695879) (lf 3195149) (lf 1695879) (lf 1695879)) (node (lf 129205167022243) (lf 15436226662) (lf 129205167022243) (lf 129205167022243)) (lf 12027664488512300269574) (lf 1612349146650951718)) (node (node (lf 7895918115861830975622) (lf 3359035) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1080961228892078224) (lf 125358553464916) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 15906480325) (lf 62129722712109)) (node (node (lf 6375612447) (lf 3195245) (lf 6375612447) (lf 6375612447)) (lf 8120639529) (lf 52232641470535) (lf 140203773485287))) (node (node (node (lf 1089541) (lf 1153060608667254972) (lf 1089541) (lf 1089541)) (node (lf 127005875298467) (lf 10201653272) (lf 127005875298467) (lf 127005875298467)) (lf 1144019321196298414) (lf 6510223393)) (node (node (lf 1812111379) (lf 3211543) (lf 1812111379) (lf 1812111379)) (node (lf 11611234469) (lf 14630977560) (lf 11611234469) (lf 11611234469)) (lf 14027382921) (lf 15638257893)) (node (node (lf 720660063086346376) (lf 3195205) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3825623061) (lf 1785952) (lf 3825623061) (lf 3825623061)) (lf 14966989007) (lf 110016824881924623227781164)) (node (node (lf 14966841503) (lf 3375481) (lf 14966841503) (lf 14966841503)) (lf 94905178115550791936065562) (lf 8120885273) (lf 62129856716849))) (node (node (node (lf 1630343) (lf 140754602934462) (lf 1630343) (lf 1630343)) (node (lf 10920724719606218129416) (lf 15301927012) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 5033730115) (lf 15504007363)) (node (node (lf 1946329107) (lf 3162407) (lf 1946329107) (lf 1946329107)) (node (lf 4228243499) (lf 126455112319016) (lf 4228243499) (lf 4228243499)) (lf 120410416455883) (lf 16175145129)) (node (node (lf 102815008776339) (lf 3342675) (lf 102815008776339) (lf 102815008776339)) (node (lf 11437260579666835849238) (lf 128658162139236) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 16174948559) (lf 139104127590573)) (node (node (lf 6644129827) (lf 3506557) (lf 6644129827) (lf 6644129827)) (lf 855786745484361882) (lf 68725987057749) (lf 9445818464107210014928))) (node (node (node (lf 1679493) (lf 3252619) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034123400) (lf 11275477032) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55531042086981) (lf 128108474425509)) (node (node (lf 47832447000599) (lf 3178801) (lf 47832447000599) (lf 47832447000599)) (node (lf 1450033) (lf 138550679928886) (lf 1450033) (lf 1450033)) (lf 7315497035) (lf 131407546245291)) (node (node (lf 6241624093) (lf 3375461) (lf 6241624093) (lf 6241624093)) (node (lf 1515577) (lf 139654083887216) (lf 1515577) (lf 1515577)) (lf 6241820693) (lf 69826572574767)) (node (node (lf 3020234789) (lf 10201636888) (lf 3020234789) (lf 3020234789)) (lf 8389107741) (lf 1135028616763703500) (lf 25233924152)))) (node (node (node (node (lf 548899) (lf 1711436586065690684) (lf 548899) (lf 548899)) (node (lf 56628540203047) (lf 15704563818) (lf 56628540203047) (lf 56628540203047)) (lf 69823216705567) (lf 1004422578034032798)) (node (node (lf 927837191354318982) (lf 3326221) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1417261) (lf 16107315312) (lf 1417261) (lf 1417261)) (lf 14430101703) (lf 128108608643239)) (node (node (lf 1253401) (lf 3522875) (lf 1253401) (lf 1253401)) (node (lf 417827) (lf 136353669906516) (lf 417827) (lf 417827)) (lf 5436465227) (lf 68726792478797)) (node (node (lf 4228112407) (lf 3375473) (lf 4228112407) (lf 4228112407)) (lf 136901614297257) (lf 12617996332616565440534) (lf 140203773485231))) (node (node (node (lf 565253) (lf 1720444884832075870) (lf 565253) (lf 565253)) (node (lf 8486322021408760414342) (lf 12214919222) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9371806279240076607646) (lf 7181475939)) (node (node (lf 5570224147) (lf 3195163) (lf 5570224147) (lf 5570224147)) (node (lf 12685025453) (lf 128653061865496) (lf 12685025453) (lf 12685025453)) (lf 15637979273) (lf 132506789404841)) (node (node (lf 828750302635262088) (lf 3227975) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1387141674337452068) (lf 16107913328) (lf 1387141674337452068) (lf 1387141674337452068)) (lf 16040714443) (lf 132507057873069)) (node (node (lf 6509830173) (lf 3473785) (lf 6509830173) (lf 6509830173)) (lf 105016045559963) (lf 8120967193) (lf 13577312605488510795824))) (node (node (node (lf 6198790635083801870468) (lf 141304359002353) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289447) (lf 15704580202) (lf 128104984289447) (lf 128104984289447)) (lf 5570617411) (lf 8634112179769926238370)) (node (node (lf 5704491029) (lf 3326247) (lf 5704491029) (lf 5704491029)) (node (lf 7449600047) (lf 138549740404776) (lf 7449600047) (lf 7449600047)) (lf 129207314784459) (lf 67627415085163)) (node (node (lf 837756402579759250) (lf 3473751) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 101717107957911) (lf 139653278580836) (lf 101717107957911) (lf 101717107957911)) (lf 5704933443) (lf 9298240007368015970476)) (node (node (lf 12013838499) (lf 3408255) (lf 12013838499) (lf 12013838499)) (lf 8389107771) (lf 68725718556749) (lf 9445818464106941382832))) (node (node (node (lf 918828892453732484) (lf 3326211) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827831861283) (lf 12483436602) (lf 58827831861283) (lf 58827831861283)) (lf 15369543875) (lf 128108474179749)) (node (node (lf 84023517438318590189256710) (lf 3375413) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3288703017) (lf 14631256122) (lf 3288703017) (lf 3288703017)) (lf 6241755205) (lf 131407411962027)) (node (node (lf 12684861595) (lf 3539301) (lf 12684861595) (lf 12684861595)) (lf 8120639543) (lf 121510330671253) (lf 69826438324271)) (node (node (lf 88255274378863047984037892) (lf 12214902838) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 138551150198956) (lf 1135028616360984732) (lf 17181909176)))) (node (node (node (node (lf 1597573) (lf 1711436585126035516) (lf 1597573) (lf 1597573)) (node (lf 96218610196643) (lf 16644087928) (lf 96218610196643) (lf 96218610196643)) (lf 105015911309487) (lf 53332690051153)) (node (node (lf 401425) (lf 3260687) (lf 401425) (lf 401425)) (node (lf 7315234859) (lf 16912621692) (lf 7315234859) (lf 7315234859)) (lf 127007486173379) (lf 131407143297191)) (node (node (lf 2214797335) (lf 3408193) (lf 2214797335) (lf 2214797335)) (node (lf 3691405331) (lf 14362083414) (lf 3691405331) (lf 3691405331)) (lf 5302214727) (lf 62129722662957)) (node (node (lf 10805829783) (lf 3482023) (lf 10805829783) (lf 10805829783)) (lf 136351858475176) (lf 14430027926) (lf 9372026984762366017710))) (node (node (node (lf 1613957) (lf 1720444884026638398) (lf 1613957) (lf 1613957)) (node (lf 26940786663461) (lf 14228185172) (lf 26940786663461) (lf 26940786663461)) (lf 11806195463340117327904) (lf 6913024067)) (node (node (lf 10403094675) (lf 3490077) (lf 10403094675) (lf 10403094675)) (node (lf 15906349229) (lf 139648178307096) (lf 15906349229) (lf 15906349229)) (lf 127556637982856) (lf 136905372803301)) (node (node (lf 1270031589472165906) (lf 3244363) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 1387141674337337364) (lf 15301640288) (lf 1387141674337337364) (lf 1387141674337337364)) (lf 8781650092566125297862) (lf 139104127639757)) (node (node (lf 88521290481808) (lf 3187075) (lf 88521290481808) (lf 88521290481808)) (lf 105015911276715) (lf 122610245001371) (lf 141303419363561))) (node (node (node (lf 368669) (lf 141304291885296) (lf 368669) (lf 368669)) (node (lf 101716168319113) (lf 16644104312) (lf 101716168319113) (lf 101716168319113)) (lf 15235326147) (lf 59930162274341)) (node (node (lf 117108525670547) (lf 3457321) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040468655) (lf 117659958689846) (lf 16040468655) (lf 16040468655)) (lf 129207314768067) (lf 109412288176133265261609034)) (node (node (lf 2214830107) (lf 3342685) (lf 2214830107) (lf 2214830107)) (node (lf 105015642841239) (lf 138553901154406) (lf 105015642841239) (lf 105015642841239)) (lf 12470386349580669698066) (lf 62129856929895)) (node (node (lf 15235080355) (lf 3539327) (lf 15235080355) (lf 15235080355)) (lf 68723570860077) (lf 105181121531399715324264476) (lf 1007667))) (node (node (node (lf 385055) (lf 3482023) (lf 385055) (lf 385055)) (node (lf 102816082665643) (lf 14362484822) (lf 102816082665643) (lf 102816082665643)) (lf 14295867589) (lf 1044961022799544484)) (node (node (lf 100615985504407) (lf 3506485) (lf 100615985504407) (lf 100615985504407)) (node (lf 91882494582086001678942224) (lf 128655343566906) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14027432139) (lf 1071986469458690218)) (node (node (lf 12684861589) (lf 3457383) (lf 12684861589) (lf 12684861589)) (lf 66524279136297) (lf 14295793812) (lf 140203907735787)) (node (node (lf 125905692598437) (lf 14228168788) (lf 125905692598437) (lf 125905692598437)) (lf 1564735) (lf 69825498701903) (lf 8523849851)))) (node (node (node (node (lf 1335443) (lf 140754468831452) (lf 1335443) (lf 1335443)) (node (lf 127005338443943) (lf 17046741118) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866527) (lf 53332689952801)) (node (node (lf 1450129) (lf 3178773) (lf 1450129) (lf 1450129)) (node (lf 4094009381) (lf 100065759117336) (lf 4094009381) (lf 4094009381)) (lf 14027382981) (lf 1071984270166769830)) (node (node (lf 101715094462613) (lf 3547567) (lf 101715094462613) (lf 101715094462613)) (node (lf 12282388627) (lf 131955757547606) (lf 12282388627) (lf 12282388627)) (lf 7449731143) (lf 68726792429613)) (node (node (lf 12819095707) (lf 3424627) (lf 12819095707) (lf 12819095707)) (lf 94902964506261946789871642) (lf 8120885333) (lf 9372022478413690945710))) (node (node (node (lf 581639) (lf 141304358756543) (lf 581639) (lf 581639)) (node (lf 10920724719606218145828) (lf 1785991) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1441185969377509408) (lf 15772459235)) (node (node (lf 12013756563) (lf 3178789) (lf 12013756563) (lf 12013756563)) (node (lf 3288719399) (lf 117659019165736) (lf 3288719399) (lf 3288719399)) (lf 43435877294147) (lf 136904835899561)) (node (node (lf 120407194837147) (lf 3178833) (lf 120407194837147) (lf 120407194837147)) (node (lf 93694038668630720082395158) (lf 16643981408) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 62128917192781) (lf 132507057823917)) (node (node (lf 2885984291) (lf 3391869) (lf 2885984291) (lf 2885984291)) (lf 855787295844221098) (lf 120960977551514) (lf 141303419347177))) (node (node (node (lf 1417361) (lf 3187075) (lf 1417361) (lf 1417361)) (node (lf 6789194545579406164104) (lf 17046757502) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1017924579749298371) (lf 13134568224772871192612)) (node (node (lf 954848892909928580) (lf 3244331) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819226791) (lf 126456051843126) (lf 12819226791) (lf 12819226791)) (lf 1679437) (lf 109412288167125515646877738)) (node (node (lf 4093911069) (lf 3375457) (lf 4093911069) (lf 4093911069)) (node (lf 855785096552530070) (lf 138554169589866) (lf 855785096552530070) (lf 855785096552530070)) (lf 51132995625029) (lf 69826572574823)) (node (node (lf 1351717) (lf 139269) (lf 1351717) (lf 1351717)) (lf 1024061) (lf 139103053766861) (lf 1666398938913718322))) (node (node (node (lf 1433745) (lf 3178761) (lf 1433745) (lf 1433745)) (node (lf 129205167038635) (lf 1187936) (lf 129205167038635) (lf 129205167038635)) (lf 8412670172895966150788) (lf 61029808365607)) (node (node (lf 118208171532435) (lf 3424567) (lf 118208171532435) (lf 118208171532435)) (node (lf 132503030833321) (lf 139650460008506) (lf 132503030833321) (lf 132503030833321)) (lf 14027432133) (lf 1941613)) (node (node (lf 1302559) (lf 3441003) (lf 1302559) (lf 1302559)) (lf 3825541145) (lf 5839151175) (lf 132507192058063)) (node (node (lf 1026915284316102788) (lf 1785989) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 8523341883) (lf 12913153249393488019486) (lf 8523833403))))) (node (node (node (node (node (lf 548871) (lf 68727731888189) (lf 548871) (lf 548871)) (node (lf 56628003282983) (lf 15435874309) (lf 56628003282983) (lf 56628003282983)) (lf 8523341855) (lf 140202699612319)) (node (node (lf 1433759) (lf 3244301) (lf 1433759) (lf 1433759)) (node (lf 837765199746654370) (lf 15704342545) (lf 837765199746654370) (lf 837765199746654370)) (lf 13893165251) (lf 13208364209366475784230)) (node (node (lf 7896026202252887867526) (lf 3391803) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1466419) (lf 126458065109076) (lf 1466419) (lf 1466419)) (lf 15906611405) (lf 68726792478821)) (node (node (lf 2080595991) (lf 3309933) (lf 2080595991) (lf 2080595991)) (lf 8120639513) (lf 52232641470487) (lf 131407411994831))) (node (node (node (lf 73733) (lf 2089087) (lf 73733) (lf 73733)) (node (lf 127005875364007) (lf 11274616839) (lf 127005875364007) (lf 127005875364007)) (lf 1144019321196298398) (lf 12986944728738600452128)) (node (node (lf 3422724115) (lf 3227927) (lf 3422724115) (lf 3422724115)) (node (lf 12684992683) (lf 10201333784) (lf 12684992683) (lf 12684992683)) (lf 15637995657) (lf 128108608659625)) (node (node (lf 828750302635278484) (lf 3227973) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 4094058533) (lf 15302606948) (lf 4094058533) (lf 4094058533)) (lf 16040730831) (lf 132507057873125)) (node (node (lf 8191210140627843104918) (lf 3408249) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 94905178124557991190806554) (lf 8120967253) (lf 62129722499121))) (node (node (node (lf 1122313) (lf 1153061708313116862) (lf 1122313) (lf 1122313)) (node (lf 101716168335525) (lf 15435874311) (lf 101716168335525) (lf 101716168335525)) (lf 5570601027) (lf 15504007331)) (node (node (lf 5704425491) (lf 3211559) (lf 5704425491) (lf 5704425491)) (node (lf 7449468971) (lf 128654135607336) (lf 7449468971) (lf 7449468971)) (lf 129206509478091) (lf 16712016041)) (node (node (lf 120407194820755) (lf 3424597) (lf 120407194820755) (lf 120407194820755)) (node (lf 11437260579116744491030) (lf 131956697071716) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 16174948557) (lf 9298240007368016167116)) (node (node (lf 87650737709102135901454371) (lf 3539325) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1548349) (lf 53332555767837) (lf 9445818464107210014896))) (node (node (node (lf 1417373) (lf 3260675) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034107016) (lf 12214255633) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11953868503918561476612) (lf 130307497681093)) (node (node (lf 30238650327059) (lf 3211569) (lf 30238650327059) (lf 30238650327059)) (node (lf 3288719401) (lf 139650191573046) (lf 3288719401) (lf 3288719401)) (lf 5436448837) (lf 130307900334283)) (node (node (lf 85837127663781805736280084) (lf 3391845) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 466999) (lf 138555109113976) (lf 466999) (lf 466999)) (lf 5704818709) (lf 69826438324327)) (node (node (lf 55528357437477) (lf 11274616837) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021037) (lf 995415378645057692) (lf 141303956185273)))) (node (node (node (node (lf 9518817198302440767492) (lf 1711436586065559612) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88858040197222780681601030) (lf 16107044869) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823216672815) (lf 1144036915530023070)) (node (node (lf 1187857) (lf 3162383) (lf 1187857) (lf 1187857)) (node (lf 3288703019) (lf 16643981329) (lf 3288703019) (lf 3288703019)) (lf 15503843527) (lf 131407277777095)) (node (node (lf 18143619768341) (lf 3309887) (lf 18143619768341) (lf 18143619768341)) (node (lf 417811) (lf 138552693194836) (lf 417811) (lf 417811)) (lf 5436465223) (lf 68726792478765)) (node (node (lf 6375596055) (lf 3408241) (lf 6375596055) (lf 6375596055)) (lf 136901614297241) (lf 122609976533143) (lf 140203773452495))) (node (node (node (lf 1122437) (lf 1720444884832075838) (lf 1122437) (lf 1122437)) (node (lf 8486322024707362447494) (lf 12482723847) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 4228358193) (lf 6778806339)) (node (node (lf 5570256915) (lf 3244315) (lf 5570256915) (lf 5570256915)) (node (lf 15906250925) (lf 131951596797976) (lf 15906250925) (lf 15906250925)) (lf 127557309087940) (lf 16712016103)) (node (node (lf 1269787) (lf 3342663) (lf 1269787) (lf 1269787)) (node (lf 1387141674337452052) (lf 16644784248) (lf 1387141674337452052) (lf 1387141674337452052)) (lf 14966972615) (lf 139104127639781)) (node (node (lf 6509830169) (lf 3506553) (lf 6509830169) (lf 6509830169)) (lf 103916399648939) (lf 122610379350219) (lf 1657386792661942320))) (node (node (node (lf 237585) (lf 141304358969585) (lf 237585) (lf 237585)) (node (lf 101716168335497) (lf 16107044871) (lf 101716168335497) (lf 101716168335497)) (lf 97322144410151951708749891) (lf 1876069)) (node (node (lf 83418980732527781374738436) (lf 3375401) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702699) (lf 139649252048936) (lf 11879702699) (lf 11879702699)) (lf 120410416439491) (lf 61030211084331)) (node (node (lf 981871590655615122) (lf 3490135) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015777091751) (lf 128658296356966) (lf 105015777091751) (lf 105015777091751)) (lf 5704933395) (lf 9298226494919463764140)) (node (node (lf 15235063971) (lf 3441023) (lf 15235063971) (lf 15235063971)) (lf 4094124077) (lf 68725718556701) (lf 9445818463007429755056))) (node (node (node (lf 253969) (lf 3350935) (lf 253969) (lf 253969)) (node (lf 10994520702001000833058) (lf 14227767313) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 117111747289283) (lf 130307497435301)) (node (node (lf 84023517546408279781031942) (lf 3391797) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 62125695672361) (lf 12483035194) (lf 62125695672361) (lf 62125695672361)) (lf 7315497029) (lf 131407411765419)) (node (node (lf 14832345243) (lf 3359079) (lf 14832345243) (lf 14832345243)) (lf 3825655849) (lf 14765695172) (lf 69826438291535)) (node (node (lf 95119098552483) (lf 12482723845) (lf 95119098552483) (lf 95119098552483)) (lf 138551150198940) (lf 1826911) (lf 16712007864)))) (node (node (node (node (lf 1204359) (lf 141304224653533) (lf 1204359) (lf 1204359)) (node (lf 100616656707747) (lf 16912449541) (lf 100616656707747) (lf 100616656707747)) (lf 105015911309471) (lf 53332690051105)) (node (node (lf 663569) (lf 3293455) (lf 663569) (lf 663569)) (node (lf 3288703013) (lf 17046683665) (lf 3288703013) (lf 3288703013)) (lf 127008023044291) (lf 1071984270166999238)) (node (node (lf 3825410071) (lf 3440961) (lf 3825410071) (lf 3825410071)) (node (lf 3959840803) (lf 125358687682646) (lf 3959840803) (lf 3959840803)) (lf 6375989323) (lf 68727060930637)) (node (node (lf 12819112095) (lf 3539313) (lf 12819112095) (lf 12819112095)) (lf 136351858475160) (lf 122060220711062) (lf 8855513644349823500462))) (node (node (node (lf 73735) (lf 14093884496544365527102) (lf 73735) (lf 73735)) (node (lf 31338833174565) (lf 14362001415) (lf 31338833174565) (lf 31338833174565)) (lf 1441185969646010416) (lf 6913024035)) (node (node (lf 12013707411) (lf 3178785) (lf 12013707411) (lf 12013707411)) (node (lf 8707709976289488486564) (lf 100066832859176) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127557309087880) (lf 16175145189)) (node (node (lf 1270046982769172498) (lf 3293515) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 1499191) (lf 15435874400) (lf 1499191) (lf 1499191)) (lf 1712209) (lf 139104127639725)) (node (node (lf 88521156264080) (lf 3195259) (lf 88521156264080) (lf 88521156264080)) (lf 105015911276699) (lf 122060556427466) (lf 132507192074417))) (node (node (node (lf 630813) (lf 141304291852528) (lf 630813) (lf 630813)) (node (lf 128105521160357) (lf 16912449543) (lf 128105521160357) (lf 128105521160357)) (lf 13624729795) (lf 1603340847750594628)) (node (node (lf 117108525703317) (lf 3522857) (lf 117108525703317) (lf 117108525703317)) (node (lf 11745452199) (lf 14631223350) (lf 11745452199) (lf 11745452199)) (lf 981897982156300482) (lf 109412288176133265261609002)) (node (node (lf 1946378261) (lf 3277151) (lf 1946378261) (lf 1946378261)) (node (lf 100617327796375) (lf 139653412798566) (lf 100617327796375) (lf 100617327796375)) (lf 1744981) (lf 69826572574827)) (node (node (lf 12013887651) (lf 57349) (lf 12013887651) (lf 12013887651)) (lf 68723570860061) (lf 121510733455565) (lf 811091))) (node (node (node (lf 647215) (lf 3514795) (lf 647215) (lf 647215)) (node (lf 129204361732267) (lf 1785873) (lf 129204361732267) (lf 129204361732267)) (lf 15369609413) (lf 1062975421309026468)) (node (node (lf 118208171548823) (lf 3522869) (lf 118208171548823) (lf 118208171548823)) (node (lf 97318524526761) (lf 131953878499386) (lf 97318524526761) (lf 97318524526761)) (lf 13758980293) (lf 1071986469458493610)) (node (node (lf 14832345237) (lf 3539303) (lf 14832345237) (lf 14832345237)) (lf 466985) (lf 120960574849172) (lf 132507192090831)) (node (node (lf 774711505958748292) (lf 14362001413) (lf 774711505958748292) (lf 774711505958748292)) (lf 4228341815) (lf 69825498701855) (lf 8389615723)))) (node (node (node (node (lf 1597587) (lf 140754468831420) (lf 1597587) (lf 1597587)) (node (lf 127005875314855) (lf 1187847) (lf 127005875314855) (lf 127005875314855)) (lf 140200551833775) (lf 6510321745)) (node (node (lf 1712273) (lf 3195157) (lf 1712273) (lf 1712273)) (node (lf 7315234853) (lf 102264782405656) (lf 7315234853) (lf 7315234853)) (lf 15637995717) (lf 1071983720075411622)) (node (node (lf 101715094462601) (lf 3391811) (lf 101715094462601) (lf 101715094462601)) (node (lf 12550824099) (lf 136353804124246) (lf 12550824099) (lf 12550824099)) (lf 7449862223) (lf 110016382146554406048989228)) (node (node (lf 14966579355) (lf 3473779) (lf 14966579355) (lf 14966579355)) (lf 94905178124558541550665770) (lf 5839167513) (lf 1974385))) (node (node (node (lf 1122439) (lf 140203773386943) (lf 1122439) (lf 1122439)) (node (lf 10920688686960707141640) (lf 786439) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1441184869865881632) (lf 15369789635)) (node (node (lf 801725406134829203) (lf 3195173) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 4228259887) (lf 14631108648) (lf 4228259887) (lf 4228259887)) (lf 58829174300739) (lf 15638241449)) (node (node (lf 102814874558611) (lf 3211601) (lf 102814874558611) (lf 102814874558611)) (node (lf 11437260579666835947558) (lf 16912449632) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 12396644407632502292496) (lf 139104396091597)) (node (node (lf 6644080675) (lf 3416479) (lf 6644080675) (lf 6644080675)) (lf 855787295844221082) (lf 122060489179290) (lf 141303419347153))) (node (node (node (lf 1679505) (lf 3195139) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034123428) (lf 10200743953) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1613893) (lf 1603340847750348836)) (node (node (lf 954848893111279748) (lf 3260715) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 16040452263) (lf 128655075131446) (lf 16040452263) (lf 16040452263)) (lf 5436448843) (lf 109412288176132714901618730)) (node (node (lf 6241394717) (lf 3408225) (lf 6241394717) (lf 6241394717)) (node (lf 828762948696850582) (lf 139653681234026) (lf 828762948696850582) (lf 828762948696850582)) (lf 51132995624981) (lf 62129856897103)) (node (node (lf 2751766563) (lf 1187845) (lf 2751766563) (lf 2751766563)) (lf 8389107757) (lf 139103053766813) (lf 1859763))) (node (node (node (lf 1695889) (lf 3211529) (lf 1695889) (lf 1695889)) (node (lf 102816082649251) (lf 15301640209) (lf 102816082649251) (lf 102816082649251)) (lf 1630279) (lf 1612349146651181126)) (node (node (lf 118209782145171) (lf 3473719) (lf 118209782145171) (lf 118209782145171)) (node (lf 797232803100295312) (lf 117661971955796) (lf 797232803100295312) (lf 797232803100295312)) (lf 14832771277) (lf 62129722712165)) (node (node (lf 2214846491) (lf 3457387) (lf 2214846491) (lf 2214846491)) (lf 8120639529) (lf 6376054855) (lf 132507192058031)) (node (node (lf 1368103) (lf 786437) (lf 1368103) (lf 1368103)) (lf 4228309039) (lf 122610245099727) (lf 8255266875))))) (node (node (node (node (node (lf 286739) (lf 68726792364093) (lf 286739) (lf 286739)) (node (lf 56628540153895) (lf 15436128358) (lf 56628540153895) (lf 56628540153895)) (lf 69823216705591) (lf 140202699579599)) (node (node (lf 1695903) (lf 3260685) (lf 1695903) (lf 1695903)) (node (lf 1053937981860438178) (lf 15704662122) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14430036163) (lf 131407277777123)) (node (node (lf 7896026205551489900678) (lf 3440955) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 450611) (lf 128657088397396) (lf 450611) (lf 450611)) (lf 8707854109071898132676) (lf 59930565189709)) (node (node (lf 4228112411) (lf 3342701) (lf 4228112411) (lf 4228112411)) (lf 66524279021593) (lf 47834326425623) (lf 131407411994799))) (node (node (node (lf 172037) (lf 69827243663455) (lf 172037) (lf 172037)) (node (lf 6715398561535624495238) (lf 11275395112) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1144019321196232862) (lf 1859683)) (node (node (lf 5570207763) (lf 3277079) (lf 5570207763) (lf 5570207763)) (node (lf 15906218155) (lf 125354526933016) (lf 15906218155) (lf 15906218155)) (lf 15638077637) (lf 136905372803303)) (node (node (lf 828746454143238280) (lf 3342661) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4094058517) (lf 15436824678) (lf 4094058517) (lf 4094058517)) (lf 13893198023) (lf 139104396091627)) (node (node (lf 1318945) (lf 3424633) (lf 1318945) (lf 1318945)) (lf 105016045559987) (lf 6510256153) (lf 1657386792662171728))) (node (node (node (lf 9739988966106397196292) (lf 140203706269886) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 128104447402149) (lf 15436144742) (lf 128104447402149) (lf 128104447402149)) (lf 6644342851) (lf 15772442819)) (node (node (lf 1946361877) (lf 3227943) (lf 1946361877) (lf 1946361877)) (node (lf 4228243495) (lf 131952670539816) (lf 4228243495) (lf 4228243495)) (lf 120410282221763) (lf 9150666052579048063144)) (node (node (lf 120409073901723) (lf 3490133) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015777091763) (lf 136354743648356) (lf 105015777091763) (lf 105015777091763)) (lf 1080978823360118928) (lf 9298240007368016167084)) (node (node (lf 11208532131) (lf 3359103) (lf 11208532131) (lf 11208532131)) (lf 499771) (lf 68725987057741) (lf 8892402629997261095088))) (node (node (node (lf 1679517) (lf 3285391) (lf 1679517) (lf 1679517)) (node (lf 1400875) (lf 12215001142) (lf 1400875) (lf 1400875)) (lf 13758931139) (lf 130307497681061)) (node (node (lf 47832446984211) (lf 3260721) (lf 47832446984211) (lf 47832446984211)) (node (lf 62125695688745) (lf 116560715481146) (lf 62125695688745) (lf 62125695688745)) (lf 6241787981) (lf 130307900137643)) (node (node (lf 10805813403) (lf 3424613) (lf 10805813403) (lf 10805813403)) (node (lf 3825655849) (lf 139654620758136) (lf 3825655849) (lf 3825655849)) (lf 51132995510293) (lf 61030076833839)) (node (node (lf 6778331173) (lf 11275378728) (lf 6778331173) (lf 6778331173)) (lf 139100906021021) (lf 1135028616763703452) (lf 17181909224)))) (node (node (node (node (lf 1204357) (lf 14020088513050138345532) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 16107217008) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216672799) (lf 1144036915261587614)) (node (node (lf 139273) (lf 3211535) (lf 139273) (lf 139273)) (node (lf 3020251173) (lf 16644186232) (lf 3020251173) (lf 3020251173)) (lf 15503909063) (lf 131407277777063)) (node (node (lf 13745439023113) (lf 3350935) (lf 13745439023113) (lf 13745439023113)) (node (lf 3959873587) (lf 139652204838996) (lf 3959873587) (lf 3959873587)) (lf 6376005711) (lf 68727060930661)) (node (node (lf 6375858207) (lf 3441009) (lf 6375858207) (lf 6375858207)) (lf 136901614182553) (lf 14899929286) (lf 140203773452463))) (node (node (node (lf 1220741) (lf 1720444884831944766) (lf 1220741) (lf 1220741)) (node (lf 8486322024707295297670) (lf 12483354682) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 4228325425) (lf 6778806307)) (node (node (lf 82814444134824463330082835) (lf 3277083) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12684992677) (lf 136349643374616) (lf 12684992677) (lf 12684992677)) (lf 114362498449544) (lf 136904835915945)) (node (node (lf 32437673631771) (lf 3162443) (lf 32437673631771) (lf 32437673631771)) (node (lf 1387139474911428628) (lf 16913219708) (lf 1387139474911428628) (lf 1387139474911428628)) (lf 16040714439) (lf 130307900350669)) (node (node (lf 87046200935750735069642768) (lf 3539321) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 103916399648923) (lf 122610379350171) (lf 1657386792527724592))) (node (node (node (lf 368657) (lf 141304224751857) (lf 368657) (lf 368657)) (node (lf 128105521160359) (lf 16107233392) (lf 128105521160359) (lf 128105521160359)) (lf 13356277955) (lf 59930162520101)) (node (node (lf 86321931657363) (lf 3408169) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702695) (lf 102266795671606) (lf 11879702695) (lf 11879702695)) (lf 129206509461699) (lf 59930565173291)) (node (node (lf 981886983818403986) (lf 3178845) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105015777091735) (lf 131956831289446) (lf 105015777091735) (lf 105015777091735)) (lf 5839151171) (lf 9298240007367613317292)) (node (node (lf 11476983971) (lf 3473791) (lf 11476983971) (lf 11476983971)) (lf 4094124061) (lf 12839366271999003951132) (lf 1007715))) (node (node (node (lf 385041) (lf 3416479) (lf 385041) (lf 385041)) (node (lf 10994736874783114616866) (lf 14228267092) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125907840311491) (lf 1062977070778040516)) (node (node (lf 100615582834835) (lf 3424565) (lf 100615582834835) (lf 100615582834835)) (node (lf 7583703085) (lf 125356808634426) (lf 7583703085) (lf 7583703085)) (lf 7315628109) (lf 129207851638955)) (node (node (lf 10805813397) (lf 3408231) (lf 10805813397) (lf 10805813397)) (lf 3825655833) (lf 120960574849172) (lf 69826438291503)) (node (node (lf 125905424130211) (lf 12483338298) (lf 125905424130211) (lf 125905424130211)) (lf 1135011022429847708) (lf 53332690001999) (lf 140754200363192)))) (node (node (node (node (lf 1335431) (lf 141304224653501) (lf 1335431) (lf 1335431)) (node (lf 127004935774371) (lf 16912523388) (lf 127004935774371) (lf 127004935774371)) (lf 140200551866551) (lf 6510338129)) (node (node (lf 1187977) (lf 3326223) (lf 1187977) (lf 1187977)) (node (lf 4094042157) (lf 17046839422) (lf 4094042157) (lf 4094042157)) (lf 127008023109831) (lf 1071984270166999206)) (node (node (lf 2214797333) (lf 3473729) (lf 2214797333) (lf 2214797333)) (node (lf 12550856883) (lf 126458199326806) (lf 12550856883) (lf 12550856883)) (lf 7449731147) (lf 68727060930605)) (node (node (lf 14966595743) (lf 3359091) (lf 14966595743) (lf 14966595743)) (lf 136351858360472) (lf 122060220711062) (lf 9372026984762365821102))) (node (node (node (lf 188423) (lf 141304358887647) (lf 188423) (lf 188423)) (node (lf 31339370061863) (lf 14362402902) (lf 31339370061863) (lf 31339370061863)) (lf 1441185969646010400) (lf 7181459523)) (node (node (lf 10403111059) (lf 3277089) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 102265856147496) (lf 1433647) (lf 1433647)) (lf 127557309071496) (lf 132506789388457)) (node (node (lf 87421711769747) (lf 3342667) (lf 87421711769747) (lf 87421711769747)) (node (lf 30239992635415) (lf 15704342624) (lf 30239992635415) (lf 30239992635415)) (lf 62127843434573) (lf 139104396091621)) (node (node (lf 1335331) (lf 3219847) (lf 1335331) (lf 1335331)) (lf 105015911211163) (lf 122060556427418) (lf 141303419363537))) (node (node (node (lf 9887797121271134814212) (lf 141304157634800) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716705222793) (lf 16912539772) (lf 101716705222793) (lf 101716705222793)) (lf 15235342531) (lf 1603340847750594596)) (node (node (lf 702645114753925252) (lf 3162411) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12819226795) (lf 12214599734) (lf 12819226795) (lf 12819226795)) (lf 1053955576194228418) (lf 109411845445267746617638954)) (node (node (lf 6241361947) (lf 3318163) (lf 6241361947) (lf 6241361947)) (node (lf 105015642742935) (lf 131957099724906) (lf 105015642742935) (lf 105015642742935)) (lf 5704933445) (lf 62129856929871)) (node (node (lf 15235113123) (lf 1105925) (lf 15235113123) (lf 15235113123)) (lf 499757) (lf 139103053766869) (lf 811059))) (node (node (node (lf 9961593105864873607174) (lf 3547567) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102815948431523) (lf 1786001) (lf 102815948431523) (lf 102815948431523)) (lf 15369674949) (lf 1062977070777794724)) (node (node (lf 118209782161559) (lf 3359031) (lf 118209782161559) (lf 118209782161559)) (node (lf 132503030849709) (lf 136351925076026) (lf 132503030849709) (lf 132503030849709)) (lf 14832738507) (lf 1062978719843958954)) (node (node (lf 14832607389) (lf 3359083) (lf 14832607389) (lf 14832607389)) (lf 466969) (lf 120960574849172) (lf 132507192090799)) (node (node (lf 1026913085091496068) (lf 14362386518) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 4228341807) (lf 69825364418639) (lf 8389615675)))) (node (node (node (node (lf 1597603) (lf 140754468700348) (lf 1597603) (lf 1597603)) (node (lf 100617059360931) (lf 1187975) (lf 100617059360931) (lf 100617059360931)) (lf 140200551833759) (lf 6510321697)) (node (node (lf 1204243) (lf 3227925) (lf 1204243) (lf 1204243)) (node (lf 7315365933) (lf 116558433779736) (lf 7315365933) (lf 7315365933)) (lf 13356277897) (lf 132506789404901)) (node (node (lf 101715094446217) (lf 3490115) (lf 101715094446217) (lf 101715094446217)) (node (lf 12550824083) (lf 138552827412566) (lf 12550824083) (lf 12550824083)) (lf 14027448523) (lf 110016824881924623630434348)) (node (node (lf 12819095703) (lf 3539315) (lf 12819095703) (lf 12819095703)) (lf 94905178124558541550665754) (lf 8120967255) (lf 62129856946257))) (node (node (node (lf 1237127) (lf 140754603065566) (lf 1237127) (lf 1237127)) (node (lf 10920724715757726105608) (lf 1106016) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1597507) (lf 15369789603)) (node (node (lf 1220629) (lf 3227941) (lf 1220629) (lf 1220629)) (node (lf 7449485359) (lf 11275075624) (lf 7449485359) (lf 7449485359)) (lf 1486230763086635074) (lf 16712081641)) (node (node (lf 120407060603027) (lf 3342673) (lf 120407060603027) (lf 120407060603027)) (node (lf 11437260579666835947542) (lf 17046683744) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 12396716465226540220432) (lf 139104396091565)) (node (node (lf 2886000675) (lf 3441021) (lf 2886000675) (lf 2886000675)) (lf 855787295844155546) (lf 1810525) (lf 141303419314385))) (node (node (node (lf 1286277) (lf 3219847) (lf 1286277) (lf 1286277)) (node (lf 8560081976655523119240) (lf 10201735192) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55530505150531) (lf 130307766132963)) (node (node (lf 1237015) (lf 3309867) (lf 1237015) (lf 1237015)) (node (lf 16040583343) (lf 131953610063926) (lf 16040583343) (lf 16040583343)) (lf 5167996997) (lf 131407546245347)) (node (node (lf 4093878293) (lf 3490145) (lf 4093878293) (lf 4093878293)) (node (lf 855785096552431766) (lf 136355548954736) (lf 855785096552431766) (lf 855785096552431766)) (lf 46734814781461) (lf 62129856897071)) (node (node (lf 55528088969251) (lf 1187973) (lf 55528088969251) (lf 55528088969251)) (lf 8389107741) (lf 139103053717709) (lf 1851570))) (node (node (node (lf 1302663) (lf 3227913) (lf 1302663) (lf 1302663)) (node (lf 129204361715875) (lf 15302008932) (lf 129204361715875) (lf 129204361715875)) (lf 56630687883331) (lf 1612349146651181094)) (node (node (lf 118209782210711) (lf 3506487) (lf 118209782210711) (lf 118209782210711)) (node (lf 1080961229026328720) (lf 14631469140) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 15906513101) (lf 68727060930667)) (node (node (lf 2214846487) (lf 3539307) (lf 2214846487) (lf 2214846487)) (lf 8120639513) (lf 6376054807) (lf 140203907735759)) (node (node (lf 30239321546787) (lf 1089632) (lf 30239321546787) (lf 30239321546787)) (lf 4228309023) (lf 140202699612375) (lf 13946306041455445884986))))) (node (node (node (node (node (lf 548883) (lf 1711436586065690716) (lf 548883) (lf 548883)) (node (lf 56628540137507) (lf 15704342533) (lf 56628540137507) (lf 56628540137507)) (lf 69823216705583) (lf 140202699579551)) (node (node (lf 1695919) (lf 3293453) (lf 1695919) (lf 1695919)) (node (lf 1053944579064422562) (lf 16107044881) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 15503777987) (lf 128108608643271)) (node (node (lf 7896026205551422750854) (lf 3473723) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 483379) (lf 131955623329876) (lf 483379) (lf 483379)) (lf 1695823) (lf 59930565189677)) (node (node (lf 6375596059) (lf 3285391) (lf 6375596059) (lf 6375596059)) (lf 101717107875993) (lf 52232641372183) (lf 140203773485263))) (node (node (node (lf 303109) (lf 69826438225983) (lf 303109) (lf 303109)) (node (lf 8486285992611741450374) (lf 12214255623) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1144019320927797406) (lf 6913040483)) (node (node (lf 1812127763) (lf 3162395) (lf 1812127763) (lf 1812127763)) (node (lf 11879686309) (lf 126454038577176) (lf 11879686309) (lf 11879686309)) (lf 14027366537) (lf 16175145191)) (node (node (lf 828750302635278472) (lf 3211591) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3422855189) (lf 15705260138) (lf 3422855189) (lf 3422855189)) (lf 14966972619) (lf 132507057873101)) (node (node (lf 6509830175) (lf 3449251) (lf 6509830175) (lf 6509830175)) (lf 105016045559979) (lf 8120868889) (lf 1657386792662171696))) (node (node (node (lf 11342651529) (lf 141304359002361) (lf 11342651529) (lf 11342651529)) (node (lf 101716705222823) (lf 15704342535) (lf 101716705222823) (lf 101716705222823)) (lf 5033746499) (lf 15772442787)) (node (node (lf 5704458261) (lf 3309863) (lf 5704458261) (lf 5704458261)) (node (lf 7449468967) (lf 136350717116456) (lf 7449468967) (lf 7449468967)) (lf 129206375243971) (lf 1925227)) (node (node (lf 120409073868947) (lf 3424599) (lf 120409073868947) (lf 120409073868947)) (node (lf 101717107957927) (lf 138553766936676) (lf 101717107957927) (lf 101717107957927)) (lf 5839167571) (lf 8855504637150434525356)) (node (node (lf 11476967587) (lf 3383707) (lf 11476967587) (lf 11476967587)) (lf 4094124061) (lf 68725987057693) (lf 9445818464107209818288))) (node (node (node (lf 1679533) (lf 3293443) (lf 1679533) (lf 1679533)) (node (lf 58827831894059) (lf 12482723857) (lf 58827831894059) (lf 58827831894059)) (lf 14295802051) (lf 130307766132933)) (node (node (lf 47832447049751) (lf 3309873) (lf 47832447049751) (lf 47832447049751)) (node (lf 7583703087) (lf 117660227125306) (lf 7583703087) (lf 7583703087)) (lf 7315529805) (lf 131407411962059)) (node (node (lf 10537361557) (lf 3457381) (lf 10537361557) (lf 10537361557)) (node (lf 3825655833) (lf 139654889193596) (lf 3825655833) (lf 3825655833)) (lf 12544200348022960848916) (lf 69826438324303)) (node (node (lf 6778363941) (lf 12214255621) (lf 6778363941) (lf 6778363941)) (lf 103916332482716) (lf 1135028616763637916) (lf 140754200363192)))) (node (node (node (node (lf 1335429) (lf 14020088513050138345532) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 16643981317) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 96114251522628260181950494) (lf 6510338141)) (node (node (lf 270353) (lf 3244303) (lf 270353) (lf 270353)) (node (lf 4094009387) (lf 16912449553) (lf 4094009387) (lf 4094009387)) (lf 118211393151171) (lf 127008828350631)) (node (node (lf 1677910037) (lf 3375425) (lf 1677910037) (lf 1677910037)) (node (lf 3691405347) (lf 14631485526) (lf 3691405347) (lf 3691405347)) (lf 7449747535) (lf 62129722662989)) (node (node (lf 10805829787) (lf 3457393) (lf 10805829787) (lf 10805829787)) (lf 101717040758936) (lf 14899929238) (lf 9372026984762366017742))) (node (node (node (lf 1351813) (lf 14093884496544365527102) (lf 1351813) (lf 1351813)) (node (lf 1384489) (lf 14227767303) (lf 1384489) (lf 1384489)) (lf 4094107697) (lf 7181492323)) (node (node (lf 10134659219) (lf 3391773) (lf 10134659219) (lf 10134659219)) (node (lf 15906218149) (lf 138548666662936) (lf 15906218149) (lf 15906218149)) (lf 1044949476048404616) (lf 15638257833)) (node (node (lf 32437539397651) (lf 3195211) (lf 32437539397651) (lf 32437539397651)) (node (lf 1387141673934684180) (lf 17047437438) (lf 1387141673934684180) (lf 1387141673934684180)) (lf 16040845519) (lf 130307900350637)) (node (node (lf 88521290514576) (lf 3162491) (lf 88521290514576) (lf 88521290514576)) (lf 103916399583387) (lf 121510733373595) (lf 141303419363565))) (node (node (node (lf 630801) (lf 141304291885304) (lf 630801) (lf 630801)) (node (lf 97318121808009) (lf 16643981319) (lf 97318121808009) (lf 97318121808009)) (lf 13624713411) (lf 55531981545509)) (node (node (lf 117108257235091) (lf 3424553) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819243183) (lf 116560447045686) (lf 12819243183) (lf 12819243183)) (lf 129207314800843) (lf 61030076801067)) (node (node (lf 1286173) (lf 3277149) (lf 1286173) (lf 1286173)) (node (lf 101717107859607) (lf 136354877866086) (lf 101717107859607) (lf 101717107859607)) (lf 5839151123) (lf 1957999)) (node (node (lf 12013854883) (lf 3506559) (lf 12013854883) (lf 12013854883)) (lf 8389107771) (lf 12839492372788570325020) (lf 1007699))) (node (node (node (lf 647185) (lf 3449251) (lf 647185) (lf 647185)) (node (lf 96218878664867) (lf 14362001425) (lf 96218878664867) (lf 96218878664867)) (lf 125908377182403) (lf 1062977070778040484)) (node (node (lf 118207768879251) (lf 3473717) (lf 118207768879251) (lf 118207768879251)) (node (lf 7583703081) (lf 126456320278586) (lf 7583703081) (lf 7583703081)) (lf 100344827939109294114947140) (lf 1071986469458690250)) (node (node (lf 14832378013) (lf 3424615) (lf 14832378013) (lf 14832378013)) (lf 8120639543) (lf 14765695124) (lf 132507192090855)) (node (node (lf 125905692565667) (lf 14227767301) (lf 125905692565667) (lf 125905692565667)) (lf 138551150084252) (lf 69825498701911) (lf 140754200363192)))) (node (node (node (node (lf 1597575) (lf 141304224522429) (lf 1597575) (lf 1597575)) (node (lf 100617059377319) (lf 17046683653) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866543) (lf 6510338081)) (node (node (lf 1319057) (lf 3522835) (lf 1319057) (lf 1319057)) (node (lf 7315267629) (lf 92369177608216) (lf 7315267629) (lf 7315267629)) (lf 8486466157489704943750) (lf 1044962122311188646)) (node (node (lf 84122774184073) (lf 3522881) (lf 84122774184073) (lf 84122774184073)) (node (lf 12282388643) (lf 128657222615126) (lf 12282388643) (lf 12282388643)) (lf 6375989319) (lf 68726792429645)) (node (node (lf 10671579287) (lf 3391859) (lf 10671579287) (lf 10671579287)) (lf 1531963) (lf 6510272597) (lf 9372026984762097385646))) (node (node (node (lf 319495) (lf 141304358887615) (lf 319495) (lf 319495)) (node (lf 89462576903014139050622984) (lf 1785863) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1441185969645944864) (lf 15504023779)) (node (node (lf 12013723795) (lf 3522851) (lf 12013723795) (lf 12013723795)) (node (lf 3288719403) (lf 116559507521576) (lf 3288719403) (lf 3288719403)) (lf 1663051) (lf 16712016101)) (node (node (lf 102815008792731) (lf 3391821) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638307581975) (lf 16107044960) (lf 34638307581975) (lf 34638307581975)) (lf 62128917192783) (lf 132507057823949)) (node (node (lf 2617548835) (lf 3375485) (lf 2617548835) (lf 2617548835)) (lf 102816351084699) (lf 999920078253801626) (lf 141303419363505))) (node (node (node (lf 1286289) (lf 3162371) (lf 1286289) (lf 1286289)) (node (lf 128104984289417) (lf 17046683655) (lf 128104984289417) (lf 128104984289417)) (lf 15235375299) (lf 1603336999258325028)) (node (node (lf 954846693886673028) (lf 3195179) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16040452267) (lf 125356540198966) (lf 16040452267) (lf 16040452267)) (lf 1053962173398221003) (lf 109412288176133265261412394)) (node (node (lf 2214830101) (lf 3342687) (lf 2214830101) (lf 2214830101)) (node (lf 855785096552530086) (lf 136355146301546) (lf 855785096552530086) (lf 855785096552530086)) (lf 5704933397) (lf 62129856929839)) (node (node (lf 8338730055520019054755) (lf 1106053) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 499741) (lf 121510733455517) (lf 679987))) (node (node (node (lf 1302673) (lf 3383707) (lf 1302673) (lf 1302673)) (node (lf 129204227498147) (lf 786449) (lf 129204227498147) (lf 129204227498147)) (lf 125908377247941) (lf 1892455)) (node (node (lf 100615985488019) (lf 3408183) (lf 100615985488019) (lf 100615985488019)) (node (lf 132503030849705) (lf 138550948364346) (lf 132503030849705) (lf 132503030849705)) (lf 15906480331) (lf 1071985919098699946)) (node (node (lf 8117414157133615939732) (lf 3391851) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 991289) (lf 1761367) (lf 140203907735783)) (node (node (lf 1026915284114751620) (lf 1785861) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 4228341791) (lf 69825364418591) (lf 8523833451)))) (node (node (node (node (lf 873787397950718084) (lf 139104060407996) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005338427555) (lf 10200743943) (lf 127005338427555) (lf 127005338427555)) (lf 860289795624386718) (lf 53332555735073)) (node (node (lf 1543675923) (lf 3277077) (lf 1543675923) (lf 1543675923)) (node (lf 11879686315) (lf 117657945423896) (lf 11879686315) (lf 11879686315)) (lf 15638077639) (lf 136904835916005)) (node (node (lf 6789122479188201341064) (lf 3178821) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 837769598262853778) (lf 139652339056726) (lf 837769598262853778) (lf 837769598262853778)) (lf 14027448519) (lf 110016824868412175078228012)) (node (node (lf 14966579351) (lf 3252619) (lf 14966579351) (lf 14966579351)) (lf 94905178124558541550600218) (lf 6510272537) (lf 62129856946225))) (node (node (node (lf 1368199) (lf 140754603065534) (lf 1368199) (lf 1368199)) (node (lf 10920724719606218145800) (lf 15301640199) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 4765294659) (lf 15772475619)) (node (node (lf 1677893651) (lf 3309861) (lf 1677893651) (lf 1677893651)) (node (lf 3154468903) (lf 125355600674856) (lf 3154468903) (lf 3154468903)) (lf 113813212455107) (lf 136905372803241)) (node (node (lf 120409073885339) (lf 3227987) (lf 120409073885339) (lf 120409073885339)) (node (lf 11437233557518980268054) (lf 126459138850916) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14027448525) (lf 139104127590605)) (node (node (lf 3422871587) (lf 3473789) (lf 3422871587) (lf 3422871587)) (lf 846779546229620890) (lf 53332555767885) (lf 141303419314353))) (node (node (node (lf 1417349) (lf 3227907) (lf 1417349) (lf 1417349)) (node (lf 8560118005452542083208) (lf 11274616849) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55531042021443) (lf 128108474425541)) (node (node (lf 30238650343447) (lf 3326251) (lf 30238650343447) (lf 30238650343447)) (node (lf 8781505959783715651750) (lf 136351656640566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6241755211) (lf 131407546245323)) (node (node (lf 6241361941) (lf 3514795) (lf 6241361941) (lf 6241361941)) (node (lf 855784546461073558) (lf 138554572243056) (lf 855784546461073558) (lf 855784546461073558)) (lf 6241820741) (lf 69826572574799)) (node (node (lf 6778298403) (lf 10200743941) (lf 6778298403) (lf 6778298403)) (lf 8389107757) (lf 139103053717661) (lf 2039929))) (node (node (node (lf 1433735) (lf 3178765) (lf 1433735) (lf 1433735)) (node (lf 129205167055019) (lf 15435874321) (lf 129205167055019) (lf 129205167055019)) (lf 56630687948871) (lf 1612345298024710182)) (node (node (lf 6715326495144419672198) (lf 3522871) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1080961229026295952) (lf 14227865684) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 14832738501) (lf 62129722712141)) (node (node (lf 4228128799) (lf 3178861) (lf 4228128799) (lf 4228128799)) (lf 3825541145) (lf 5839052823) (lf 140203907735727)) (node (node (lf 56627600613411) (lf 15301640197) (lf 56627600613411) (lf 56627600613411)) (lf 8523341879) (lf 122610245099679) (lf 2072701))))))
set_option maxRecDepth 524288 in
private def p2314786 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x51c18e85db17e12fce5f9881e97ef02f41964bf3978e2f2c5f68bf316752fb65e58bc704fe0a0413c8a79147a27f43f88b3d1642134426784c9003e02240348bed028e0c7420c8bf582ea0eea5f9c27914f227f427a80690bb62c825f8c3bb17df06842da4bed97962f1c13f828114f228f44fe87f1167a2c842688bdd003e2fae0a385b497d326a43298be790e2259a5f2c0e106792f8e102833a97972f1c13f827914f228f44fe8bcb17c62cf43f88b3b164205140a3813f01122ee45cd80690dde176429785b297c72f2c5e3827f04f229e451e89fd164205140a3813f17ba2f145dc80690b662f8628186ee97972f2c2dd8b2097bf16345b54bcb978e09fc13c8b2114f228f44fe85b917ba2cf43f88b3b1796176c0344bdd8c0618040444bd990da23ac1954bd38c7e1f725d9c00b03ce2eca5e5c5d90b712f1e53c89fd178e2f2c3ed83bf17a62f6459e87f116762c841f283e30b722f6e2ec806897b32f4c5e38bcb0fb60f0453c8a3d0832105c0448b210c0216ea5e9cbc717961f6c1df83c114f228f45e68b3d0832105c04484cf16412f2e51e8a7917962cf45ec8bc50dee2f1c4fe8bd31642133c044841717a20f025eccbcb167a2f1c51e89fd08320f0418d831d003e2f4c59086030b752f5e1f28b9a97972f1c53c8a3d13fa1fc459d8b21179613445e683bf17a30c6c18e801e979b1fc459d83e517992f2e37a8b9b0bb616e25e3ca79147a27f45e38169164205140a38bb917922f1459e87f1179a2cec5cd8bca97931bc437b82b109ee01a25e3cbc913fa28f45dc8bd10636007c5908a79147a27f40a2813f177613445cd86f716761fc45e34bd193fa28f45dc8a79077206645e886f10dee13dc5e9801f164204fc267806901120abc5eac2d903ad2f4e2688b2097a3066453c8a3d13fa0b7404487870a522cf45e587f116762c8409f8b9a979f211c4204bcd94f227f43f88b3b16420f8c2648068979728f44fe86f50c8a191c00f8bc9828e2c825e3cb3d178b1e243c38088978722345e0c05510ba22025d8c3af02d20ea453c89fd028a051c5e08bb1167a1fdc3f88b3517362cea5e0c3c30fa21f3453c8a3d13fa2f0400f8bbb166a1fcc3fb86fb16762cf41f180690bb213141bb85b30fc218044d189a5011221b443788eb12c62634194865303ca116c55e85050a661e943d6874f0ea20b84599821905bd2f0653c8a3d177a075c5e08b350de21bd429482db01112f060fd83c30fa21f341bb87e11342268c43b886d12d623ac19481e5157a08545998bbf8ea219f25dec1b507861f443e68a7913fa29dc51d89fb0c86191c5998b350ea21fcc37d8b3b07c601a426c85d906ee1f844d089a3134a21dc436886f12d623ac4b1898d0cf60cac32987a5087e02f422d850b0a7615cc49c8aff10b2030c42bc85700152eee32284d10de92ec60a38145075e05a4325879b14f228f44fe82b100d2140c27b85b30c0202245d887450f121bdc5dcc6450c8e007a5d8c16914f227f4158806909ee140428183770fc2268c4368bb0976f03245dac00b1767015442b89b110fd2ec64fe8a79027e2e6c59a87f7167a1f7c3e888eb173a16cc1e185fd06ee2ebe19580bd0ae62daa5d6c33b175326845cfc9c711e92e765ce8aff0fee2cf43e887cd027e051c0a286f914f228f44fe8b9f0112141c30085b30a4a132c29484c1003e01a418d82750e820abc39e83b916622cdc1f8841515aa2ea459c8bab908e20f25d4ca7714760dbc3f089a11346269443b886d10de23d44b1898d06760cf432981fb01ba11840eb86430b2a2ccc58887510412039c3d280750a762e9e5d4888a973f2e7457f87f7167a1f3409f83970df229e44fe8a77056a105c5d384b709ee16c40348289054a1d0439e83b916622cdc18a881d108a2b54423874f0f1a2ce4599836f0fc226844d189a510ee21b4437896b12ea258c4c6867d0cf61b5432a86530f4a06dc13584610a162e7a5d3c7f7167a2e742d985fd103a2e964238b6a9747211c41f4b9d8fee2cf409f8147028a1b1c53c8a3d13fa2e74044881d082e211c59c8ba30b6620d45bb89a1134621dc436896b12c62e94138827b00d22e9c00f4ba9936224e25d2ca79147a27f41dc87db0636007c5d28069174f11ac2b54ba58f9a1be43a082ab16620b7c32a865303f6079422d8abd08b2086423d867f16652e8e27b84d51743113c2b54b9d8fa21f3453c8a3d13fa29dc2838b9d096e133c29384cb09822cd42da87f30fee1fec59d8b3d15d6051c09f801f00d206d418d827505120f8c1dc881d103e0fc420a8849108e1be43a08ad50fba2cdc59c8b3106d2190c3f08b331342268c4d2875110ee21b443788f512ea258c4c6833b0daa194c3d2820904d6138c5cfc8df0a7621ac49e4b9d94f227f42dc85b30c0214bc59e87f90fee1fc45758b35167604fc5cd881f075e1bca5cdc7330e6201a25ccc4cf172f18042d94b958fb62de25c9c40510552e463868b8f87b220225c6c48d0b19120e2418b8b899611625c4c07510b626d44464b8790ba2e1644680749707201c5c0c86f13792dfe228844f0ddd2df61c3812696f703d42c84b7984361a5a5bbc3770fc12dd65b58b7388ea15aa5b8cb130b3a2cc25b5cb6b16de2bec2ce8afe96df168c5b6c59916212dae5848b1b0b2e2ce25b4c02d0162059c0a4807700d1) (ReplayFast.packedGroup 6 0x3106389871500a930a627a8c28987f0c144e289cb10ee21bc474890f11f20cac21a810b067930f615b826a987724b44d8891e987319c433785010e7201a25eec52d17b930de3c6852d011130d614086f6986718a437d86d298631dbc37b4c238c521c0c3684c018c521c0c5c786d117db26dc4bac9c712e92f7616e8088977b212c41e4bb18c86007a5d7c6290db52e9627b82a500d12e765d28b350fe62c8459d8bed17622e745d78bed0b6a2c825d8cbaf177a2fb45d28b350fee2cf43f98b3b164229e451e89fd07ca0f8c0348bb10b6e1304600884497632e9459a8baf177a1fdc59e83a910892ebe5d78bb1075a308a5d8cba5166a2c843fb8b3d147a29e45ee8417177a20fc5d28b350fe62cec61183c316422ebc0a387f7167a1f4451e89fd108e212459c8b370fba2ddc4d1886d11d60ddc19481d917622cc4612c63b1849308e5d28b3516422ebc5f687f316762e765ce881e975f2e9459a87f316761fdc59e89fd14f22c845f68bbd147a2f7420b883f108e17f459c8b77134621b447587d10b72308c40f83c307ca0f8c034837709e62eba611c4b7174a2cd43f98b3b0fee2cf44248b37108e2c8459c8b77134221dc4ba8a3d14f22f7420b8601177a1f3437c881509ee0ef41dd84d504ca0b4c3ed84530daa1a6c609c75116652fee27b85b8977b2fb45d28b350fee2cf43f98b3b164229e44fe8bfb106a20741f283e300d2206427b8bbd075a16e25decba5166a1fdc59e8a3d14f22c845fd8bdd0f1a2ccc3bf8b370fe62cec5f6883510760b5c40e83e513fa0f8c03488190e7e2cc42fe82db0c061d3c1e08147177a2ce46118ad5182630be1b187cd05de08140f2867d185b08e4615c96b138e232a611c35f06ae0e2c0804bbd974a2cd43fb8b3d17f62c8441d8a3d14f22f7416b83c10fba1fcc59d8bed106a20741f289fd07c601a440c873f16621dfc59b8bb1177a07da5fdcbed174a2cd43fb8b3d0fe62cec5908a79147a2fec41b8c010a5216dc1d4881c97f72fb45908bfb184e308a614c4f71031309e1d685b498472e9459a87f7167a1fcc59d8841108e2ce45fd8849166e308c53c89fd07ca01a45f68b210b6a0ddc1e187d10fc2268c43688eb06520764590814717da28f44fe85b30fba2ec42628b31184b18f400f4c23974a2cd43f98b3b07c62fee5f68ba5166a1fcc59d8b21103e2e742da4bed974a2cd43fb8b3d0fe62cec5908a79147a27f42ec85db00d20f8c5fd8c01184621045f6884498472f742d68c2184e20ef2600c419082e02225f6cba5166a2c843f98b3b17da1fdc59e884716720c5456a83630fc2268443b897510922cdc409831d147a27f418d801f0fb6176453c85db00d20f8c3e6874f106e20d460083bd0b76099415084b7089e1b5433986fb166130063a78ba5166a2c843f98b3b17da1fdc59e884716720c5456a83630fc2268c4368963134221dc4b5881317f60c7451e89fd0636007c3ed85d914f2176c03483e30f9a0edc2d7814501120b443c682b31666076433d867d08f6081422c8abd08b607c432b8b3097f72fb418e8a3d13fa0c6c00f8ba5166a2c843f98b3b0baa1fdc59e8601099616ec1d98845108214b44238bde97db2e9459a87f316762c842ec8a7913fa176c03483e30baa1fdc59e8a3d17da0ee41dd82a504e205142d680891036211c422852d17bd2fb65f68ba5166a1fcc59d8b210bb229e44fe85db00d20f8c3fb8b3d147a106420a841701122b545ee8bf3077e051c1f88a3d13fa2fec00f8c011666307e32187dc980330746008b30983b18f43ee4c018fe62cec3fb8b3d18362cdc37d8c0098371df460cc849107930063f98b3b1642176453c89fd0bb601a43fb8b3d1802204c423884916722cdc3ee836f0fc21d440e589a5056621bc170898d0f4d300628387f316762c842ec8a7913fa176c03485d515fe1fdc59e883d0e9e14b43be8c0097f7141c1f887f316762c842ec8a7913fa176c03485d515fe1fdc59e8bfb107a1d3c3c5852d0efa2ccc600cc01166d305e4b18c0d9376268a600c81b0df21d045988c0106c6303460ac7e11671303660682051827300c55e4c1181ce03946024c0f818e2a8a606c7d10f9a302e19d867d181323ec603c99112e13016103820917132e240054c018f9a26844d189a510ee21b443788f512d6258c4c6867d0ca608241028461157a300459c8c038d861f92600c7d114ee28ec1b7833d0f4a037429d859512722c4442c80e7111601d25fdc837108e212459c8b370fba0dbc22a863b0c821f842988b311666269429986fb0ea221bc4c687a497e70ed42dd4bed974a2cd43f98b3b1642176453c89fd0bb601a41f185d50fee2cf43e88a3d0b5616bc1df83bb04e20fc420c841501122b542948525107a211c59c836f0fc2268443b88f5067a03745e6c59516d52f2e1948bc783b219ca5d2cbcd167a29e451e8bc704fe2fcc044841917961bac5fd8bed167630045d2883e97e72fb459d8bc717961b9413c8a7913fa130c03483e517e5300637586ed04fe0a0453c8a3d13fa2ff40448525099a149c2ca801f17ff02dc3ee4bfd8832181c4224bfb97da2cec5e58bc704f229e44fe8bfb09ea177c0344bfb97da2cec5e38bcb0dda1b945fcc81f07561f725e6cbed16762f2c5e3827f050209e453c8a3d13fa2f3459084d1099e132400f808900d2)) (q (ReplayFast.packedGroup 6 0xcde2c18a0f0002277c19b87d1004e00943f2832d11d621b43f488cd07160e344f389d913c50cde50785830fa21f340148027004a0cdc19688eb11de21b443888cd12ce347432b8a0b13fe1ae469389e2866f283c19b87ea9a4718fc3494337941e160c3e8800113be009c012802307160e344f389e3065a23ac43688cd12220cdc50b87f1142621346918a0a9a6f0d843f44ce193ce19fc0fd835a8b07160c5078d3306e6338269acd31100d34ce1b087ea9a6331dc4db4d2f8d6e1aac0104583941e160c00089df0fd2009c012838b071a279c4f18305065a23ac43688cd13b21f92662c7711779276601380231989160e507858313b1333e43b89c51a15160e2c187eb0d861af435b86ab13c6282c4ff8a031a3e34146934c99937623322c1c00113be009c012838b071a1f8c4f389e3060a0cb447488eb10ee21b44ca89c5119a244419b8a171a560ffc2c18c9910561f640fd82050e9e189434a8a02866f009c011884b14160bbc11b8337108e333c2194cd58bde34aa661c30513cd276650789f3198603743f58027004a1adc35589d913fe280c0fd8cd51a3e279c4b3835b10e20c0c477832c9a5b31fc1984cc38002277c06e8027004a0e2c4f38305065a23a443b89c50b1e17ac6958cc3142d34ae1ff882c928f269c4a34cc5998a08f2693c0270046348e1778240994731144b049d98d6e1aac4ec8ca29a3b1a9435880209a13185c21c49d9940627644ff4d078d7e214267bc6390fb9339e2ea881e999f0f645094ccd8a1a33da44ac07510d62252432c89110ca254c2fc4c8390da189c6414cbf879e0e72649c0eb105127563ed86f08227051c2dd40219406347c4ff40019a12333406e89f30002044c084802113a927666828d1e93ab1fa43f28d070d860e3a010c9db13aa00846738a170ff21fdc4ec89eb13ee281c1f883ff13ce16442c783150a5617fc3ee835f01122ee41698bc5828e0f024eccc4f14061f4401380250fe2284c4268a0b0b1e1d642f58831138a21dc474832c93a71cdc034400180023332469c87511a5233e39187c48003044c5e289e70002341a465c76b105121864d388ce81d731dc4b04001978a279c4f981130222037400089d3197e062407588a310c2223c69583f113b2274c20083f900ea27ac283831518ce0d640fd838913c6232c43b89c5192620a43b58d229197009c0128023119623a411b842b066132fe0138025199e34944f18027004632fc18385910912163c4f58c670bd620b44e2887711963472692c389196f1b0c3f54bc593e603744ed89d51a4a32dc1f8833707fe285c6278841107e280c303860501122f143bf8a07141618bc2c8847b0fca349c670c6c313c532de089811101ba338465b4d2593e6044c08880dd1a4a0ffc695cce7142d34a668d880a9a4f009c01182ef047630ac33f4d25804e00946928ccf942e333c50983d9086a33e41984d25860a32fe01380250b1e17ac65f4d23989e280a690c5f11061347e014802718dd34760fd823c99db11d4336473b8e7633b268dcb8111d9346618a83ba9a2f1d6468ac6270cf5344e313867e9a23189c3ac867c9a1f086c34a4d0d862a10541dd4d0b8bde20b2684c59f13f5341e014802700461fa43f283890d7a1aac35b89e31416280c4ff82ef0c4e090432b8d0599de2332681c78b10793406246869292b320a463b895899ff0b640444cfd8d4a1f9267dc47b0cf533e6679891099ef143c4144ca3804e008c3618ca299eb321c3f04cf3937623aa678ccdb105133be4dd896299db1cf40344cd1973e232a63dc7e10eb231ea62acc55105532de6688a0f004e008c3f286bd0d86282c4f1823d05de234465b843899d71af43f24ce98ec61a0a673ccc30b1d3396238856a99c723d44e3890e99c31f9466acc4f19a9337e43789a499bb109c16a83be914f26c44534cdb938a336643b89a10fc1335e4d289a71225335650186c3040a278a669c86f134a1f82668c5a913f5333e4238ccd93f616a45074ccb8342109a664c82d0a3620aa663c3c3103922a64da88a8998b009c01182050482280c17786a51415330e2fe89f699831c346214cbf865a32e665c88e8997b13442dc4cbb8ebe20a265cc877138a20b265bc871122932d64d48cb3980e19f2658c47700d132be1e4880a995b21c44684cab8fb223a44e38994995317ec653c4cf0b7532963a08068994708f44f14ca18bd620a264fc9a3193b26ec4dc4c9b98ee23a264cc027004a0c14196833b192f2e7c4744c9590da25b2649c5eb0b1d31b663688d0992317fc2ca4c8f905a285a646c74f0d29322e26885ba91e721d44794c8990ee27144154c87934625164dd88eb065921ce4398944990b21b4641c9630cad320632b8c7f97ce23ba63ec5030bcd31ee4158c79934231de4e389c498eb31144d04c73934a269c4c64c718bfa1652637c6270cad31b64c889a898d70c6418b801e918b267c4624c698736240643b890098cf0c541af89db13aa104c208808898cb0c1c631c027004a0cb2630c6b318bf11d425a4c5d80ea21744464c5b8d3e1f9262cc859114e04c262bc72b1035217642e88a9026131564d389ca98a7123434b4c51911e24a64cf8928981b30344754c4f891a1642626c8ad11b7261c46d4c4b860e0f3c1944c49860a0d94102832d188f19fc4748c45938e25aa621c6270ca9) (ReplayFast.packedGroup 6 0x1c0c43b89b7100d392604d80990d7a1f22723c7d1067539163f083711c871b045304e418136026440588110fe61be471fca850ee21f1a71ec59d14f138ee38186b314f938e63bb8771150218bc5424e379c1e324c03d80770baa182271ace0f00f601dc3064b838fc21c345c14d7d8c4e35f26f2c7f10d7a37bc5448a810e1a1d644038de51c6731144db4e2f9016079470ac9c311e60ca2707ce151ab6383c2f585bd1c5d27164e28e31938e2622717ce2b152138b63cb86ee9c57299454a87f11a5638a64e28877136e3552713cd31101538964038e239a6220a2710c5a914b9387e42787c69c3b2e0c3f04e1b9016386666989bc9c2f1fac3f486bd10a138566ad8a951c1e2a443f885eb0b7a01ec03b805900ae0fbc1ec880b136e21dc4e2882d07e20fe453483150c1616b41dd495b993a256a709c097012a384607a838b024d383e649807b00ee17543054e0d8ad212b2705c7510c5e19ea704c3050651381e18a83b89c0b11ec6d84e03817a37fa700c3f10f4e1d3c41f4dd7812e02541b0836f0706375c5324dff88b615c26f4cdd10fb936fe0f28c429927016c02b8dbf192617f42f14c939ba629b453c8c931bd22a226fec1e50cad37ee37483c09a3329a468c8a649bf3026c04c884d1bef1a943e44de98b462a346c8c84d19d5324e02d80570bc616ac6df8a791ba629b46f48a651be22a543cd85eb0136025403d8079143a016c4ee8def15021e5c3ac8c93150a37dc53e86271b2211e4256847b0b1619ec4b7886f139620a441887f907e229a418a87dd06b20d7c3238389044d364603c8059003a191437b87dd062a0a0a649c7590fee18bc41489c5139621dc437898912de37e435b86c30cfa29f453086fb1b22324a6fcc09b012a33ec2594dad8fee36b26fbc07900b21cac31c86f50fba0c5418b82829bd32a5453685eb1bd2168c5468a950ff229a43fb8a850f9a1e6c5368097012a01ec03c8a1d13ba37bc54087970eb2169452e8df70b1612140938bd1071a1f745308639185e29f26fbc09b012a016c4ee84ad0966116c6f286b712d629f423c887716fe25846fac6f90ca537ce2408c5198a201d26f4cde91be3168c5464de99bd22a046f7c09b012a37b624686ab096537a63ac8829139621bc4b78de90b462a346f287ea9bd7169452e4de986c21d6441489cb10de25bc4e28877134223a404c8095060a1f845468de51bc207ec1028a61071a097452e81d91bcf031c1964de58d6e1b0c53e8a610c4e378e102867c992b08143ec867d192a265a6f0c3ff1a560cec6efc9cb11f3269c47c4ddd9396376e4d3896e9bb318fc3774dd794ba375607a81269ba7016c02b85e89ba3006400d86489b9f08145304bb1943a27743208bb09b9b18dc3ee4dcb812e02541b08383024e29726e4c1e50661371e22d8dc583ca31ba6e1c2ef047d370623d84ac9b7f29c46deca6d1b77165c53c4db9878a29a26dbc2ef0f4d36d654287f70136026402d8059109a20a43a5874f0f8936ce0e587dc9b631d3c33d4daf813202541c48d469b5b1d4c4144dab8baa16ca649c6290df61d4c64986549b530f0c40f4da7982e19526d2c2210d35368e11086969b4318a432a4d9f89aa16ca6cec4d50b75366e424881a9b33212440c491793a210d443ac875122d365e3b1867a9b2b17bc4144d93861a0cf26c8c2310f4d2e065c089649b1f1d8c33e4d8d8b7a15ca6c5c33b1b1308c42194d878a9a215a6c2c0e11b070fcc19e4d818b7a207a6bfc6f9103d35f6102867e9af718a438284610ca535e63f987031011315619d8c5511f135de3148d758df6194a6b9c00b1186216e4da885a9ae306ac21d4bc3978601d2435c8df097a21ac49a4d6f860a0cf26b6c6db0da6138425e4d6b8fe61c0c5c74d698fee1d8c4b34d67834e0ff421c4d65818a0caa6b1c3c5086935860fd867c9abf0ddc6aec307078a0ca26adc5fd14e93566357869290ff21fc02a48598bd621626abc7c515112e0e5c189a4970f2e1c44048598b6629d242bc85910ad35561ec880a9aa7031c1954d518ca62e0c4b2482f87f220ba496c9b112590fae22784f308f10fa61f5806307d1353e40e881b0bbe1cea6a6c6270c522d3c3b78b569a971fc440589b710ee27145c94d49816e03fa6a3c21b04c1351627e84f90cd9350e3bd8d41843e1a5269fcc2909a5319624a8c6499c3007424986930d2e1dec1124cc389fe11e2633c05900b6026c3a587ca97b718dc33849df8bb62f6a438c48b0d250cde661832c80030cdc4ef89f30002278c1c08027004a15f43f0887113461f444a249df866e00044f1838101ba16442448c6691a31a9c34a458393521f82000c3370b06000406e8337189e280c2c8847b06ee2342000c361004e0cdc01280011a7e277a647c4890b2531963bc869291a30cdc06e8027004a1f844d089a310ee21b44b588eb065a0c0c3ea830519c121c619b80dd004e009401187e11342268c4d4887710da21c44e288eb11a20cb4632823d06060c144f581fb13ce0d7c1f88415191d34fe1c389e7060a33d269ec8eb10da34ee4d187e09a731d3c6784c67866e0374013802500461f844d189a910da21c447588d1065a319411e830513d607ec63389e69a4f10146854d1d940e1c0c4ff49d9855a01a24b3c3ff1055160e4f9859d13f50cde507833706e6278c3618a0f1a66))) (q (q (ReplayFast.packedGroup 6 0x25c4750874f0eee38e45408ebf8cf611ec2c64ebd803602d46ce4ea198ce2a4453c8ebb134626ec4dc85bd107a32bc7504ebb8fc216a41b4858f1d73297407a8a649d6f1fdc4154eb58fb6277450e8eb110561fe43fb8a69150a2ee40a385bb1d671bb41e04eb18eb21d4c540863f150923ae63388eb10813abe03b80571d5b02e40a44eab8ea219ea754c7dd18d7277450e8c6a9d4f01dc02b8315063205224d2cc67134a3a962c780f51d3e2972751c5a714d93a7e2d48a789d370c543ee49a598ce26945c68a80934b299474d80dd1d322a4463385bd0b1a269454a83690fc2268474f89c70e9e23d4422883d07e20cf41868ea190da29a274fc47b134626a44dd8991137225c433d87cd1aa9269653287f10eb23a744d289a71396259a74ec3690fc139be4dd8e6e9d37319c2c74e9994ea3a5e2ea8e959cb629e273bc625176239dc5404e93867a1f444154e91816a0eea747c8490eee20f2746c09b012a287403d84b3096a119c24b4e8b863e1f72744c09b01321d3c3b187c70e4a2a12743c6c314c225946df4e85813602643a787c71bf21c94540876315093a0e1b08435086606ac1778a5d071a2982740ca610d8612ca73fcd171bba20b273ecddd105139ee04d80990df21c0c3e2876f150939e610a86949cef1d6433d4e758d3e1a52739c6b718bd39c63ac8a889cdf26e440346618cc21f7268cc3f107fe0fe468c4e6d86a21f72735c9cd0f56263e4c8898e9cd32f441414e6787f220aa72fc6fb1b41395619e8c110675223e44780749ca31a74336495d92be2572436c86d14e9383e3ed8c670b7a28744ee8c25150a2ee431c814714fa16ec38686ed10220f0c1df4c258fe61bf4403486d952223ac20a8a6518ce16f450e805b00ae27742f4886d0fba0c0c5e883b30b760f641b184d1089e2a143f98e67101521b6475841514ca20dc6338e0f177a2a341b787e115221f6c2de8a1d13ba268c43689b9184a2a143f9880710161c0c1e18a7d1cbe18f431d83bf028e007a612c7db18ce287402c805713ba3092707c7db00ae2a446338a1d00b22774544886f184b2ee40a385bb0dda0fbc1df486f98ce16f403d805b10de21de00d81471b3921be3128a1d13ba2ec4540886f184a29f2437ca850ea21bf43f9809b012a201c4db89bd10ee21bc4b589650cf6194c23d845b095923ae633807b00f2016c02c80571ca223ac423884b15222a2442285e70bd2383c3a487931caa1f6c71b83ba9cab2a1437e85bd00f2287402c89dd0fba0c0c18a8bd1063629941428363077a0f642d78811137a21bc4768965065602f472a8a7d0c5215c422d86529c1f2a4463385bd143a016c02c89dd1c1e0ee4181831517a2299472c83630df21d341ec846f1022399e4de886f11da39841954e0f943a277437486e10fba39645e848eb9ca2319c54688eb10922a447078e658ee22112707cc670b7a397c1dc8315108a29941b783d91c1d398e43780bd11da0caa72fc07900b20a140ea8e5d83a61f7272bc5d516d5324e5f686d291d73944633807900ee016402b884511d60ee41dd8e370296006464987dc9c6f051c71b87dc91d72a3418a8a6506d20c7418d8a1d13ba2f443ed830318ce21143a78e5100f201dc02d805900ae29e472b88131cba178c0a583bd050a1bac3c087e11342268c43b886d12d623ac72f846f0ce607641968e61817a15c272fca8114fa189c33d847b08ce116272ec5d51cb7168c5364e5989a22eec1db85ba9caf0c545328369143a27745e887db0e9e319c2de805b00b2015c54885e90bce395c3c084d1150216ec3f083b71342268c5dd887710da1be43a6896b137211bc40384590f9a33ea72bca91062a29941b4831b143a27745e887db151216f403d807900b6016454287930e920a143f983bd170616bc53e8e5588de19b434584589ca3205c02c805707dd392638686529c6f01ec03c8a1d13ba2ec45dc87929c6b16745384e0f8ee22a143f98e1a99271ba41424c6798ce299471a8e3700b6016402b83ef192629a468685ad0bcd324e71b8a9107b2319c5328e49151a383c53885bd195e0c1c4de886f11da29e404b80950b3e29741c587eb02521b0c05e8a6106e60caa633cc931c922a3471b8a911c6a383c53885bd012e025403d807700b2015c6338839106a29e430485ab0b5a167c52e83ef07b20c141b18e51137a21bc4768329065602f42b8812908ea0e3453e8e5383ca2982728ccaf1016204453487f30df20eec54287db0ddd32663e6867e98cf16f471b8a911c922a346338a890fca1fa41b08e5114ba0e3453083d905de1aac35b8a8114fa081438681e5102208e464c89b89ca3383c727ca711c9b167c53c4e4b8df219ba724ce0f1c8b38f45384c679c6a383c5388c671096390e53c8e418b3a2a32657c7f5195d38ee3fa8a6898cf38dc71a8c930b7a39145328c6719d62a32633ca91013239043b88a851c76319c62fc09b012a317a71dc7f31c76390a720c09b01321f2472189a310da26e472083c914d2105441f4e438fc20e047214e458b7a324c71a8e371522026c04c8e49151a392c3e48e45134621b44dc83d91c81392e5488771150a1fcc7258e451c77268c43689b91c76201a725c09b0132025462f8c669c932a44724874f0eee1dc471c8a81150a392c53086bf0fc9392e10287e50fe61ac433e8a7d12d6) (ReplayFast.packedGroup 6 0x3c8e1e083b902d22f224e9c6f90f591d1639c89d28e871d0c03387449e43195432d862b08c53c7e10d835692df269c4b7867c9e3b0c34202839c9e3708841af4f1980ca018c3a34f178baa207478ac5b50b660ac40b48c2900d1108e0ce81a10b1d1086211808308413c4e2fb882c9b47190c6d14e478d0225c64b78971134e26444e588fb1c8e20aa788cabd166e2cf457582ef07f210ca787c41317b93c3616b82849e1730341944f098bbe1774034425184a6094425a4f0780ca019c1f34f0589461642781c7e118ea19fa780c3c915e13bfe01886709dfb0dac77dc30d1df30fcc19d4ef786061f7277ac84b19d5265e4cb87d89de707b43374ef1909633f267fc03f19fd3bbe3bf8417107d353e6a78eed805a00c42b84eeb8d621f92774c19d0b1d3b9e51c80889dcb1ac433a4ee3860e0c145664ed783ca3b5c6df4ee194a2022276fc01b1dbb00747454edb8c4e18a45a54ed99a0a08f2445c9b111153b5e63f83289dab113c26a4ed38cf6328c3294ecf805a05c439d4ec7805a00c42b94eb582e215ba752c36f06793a1e42a883c9d0729e44368a8d1cdf16744374e698aee2daa715c3070651374e20a835e934b0764621486d94ea26944364d7190961f92436c86d151221bc6b88dd30aee365635e8e8c97a31fcc381880697731fc46ca49658fe2201a436ca751ba629e45488d711502319c03c807700b2277450e805b0f362f443a787510eb238ac5428a9510da211453483f1083e0f2474389bd1372269c4dd896512de24447418e7314fa1d343138e691cde1f6c5dc8571015e0d6c74281fb0cfd3a5e17787ac9d0f2a446338d7115022f447158759152a21b453485bd195d2f464378d7115022a446e985771ce63a343618a7d14c2189c3868bd11d0a116c71dc65312c7258c4dd898b1b6d2f46548870d1ae22a0431385bd0cf638cc4b68a95137626e45e8880710da38ea742c09b012a3702737c45b08ea29f4707c6271c912f462de8a911ba62f4473788070e1a11d453e4bd1952229d463389dd143a1fc43fa87f3152a29a454288411c1e1f745e883b3191539be73788070e1a1adc53e4e6f900e309437c870d1d2e2a12715c74f0eb220f454a4d7194ea35c44d2c5d514f226944374d719d0a29e43558d710c7e29d44378c670b7a2a443ee8e8718d61fac7378a950bde38aa743c63f00b2016c26885bb1d5e0edc72c8c310e993a1653c8a7510de3a1454885d513493a1602b805b0ffe39cc2f448cf813602643b788ce9cdf35c431f87dd18ce01e403b8781107a21144368345083d250e4d389429c730edc3ee4e298fe239ba6dac781107935c63558a8510de16f46de8a910fe61f946b88e2914f2212c54a85ef1a1633546da83f914ca18dc71bce9b14d135c65428dbd15222a2437e87f310de16f453c87eb06c238dc4368a69079220344dc89bb12223a0c1f98a651b5e0e2c5308a5d05de35c271bca7915222a2437e87f3152a17bc69a8dac9b7b21bc53a85d51b7926962cb8a6c91ff269c4b2486f934a2a344378a7514e2319c03c807713ba28742c7858d11fe211c42087e9069a107c71b87dd07663a1c5e84e3780f221bc4d28a8d11fe211c53a8a7118ce21042c787e9069a01dc03d883d083e16343f2868b0fb61af471b87930dce16ea47fca7514e22694546886f0baa29b453c88ff1c2637aa47fca9518ce29d453889a5151a21bc2c6847b0b1e175404b809500f201dc02b89dd143a299421383ff1d0a204c4268a8911fe1fac75287dd0c4a1a1c75a8eb1150238e44e64ea5816e352406c81289d0f114c2dd48ff95122a5453280dd00f201644ee8a1d00f60d84743833d11fe24644e88eb51bde2a043cb87591cd220ac3fb8a849d0f0c145324e8594ca319c53a8a71134a2a34437858f0b1a0ffc3f487e51bde0d84532847b01ba01dc50e8a811d0e03fc1c68a61060a081419e88fb132225c43408e851ce13a1e540847b01ba01ec02d80b7016a3b3c53486b70d7a0c3453e8a89067a302468b48eb83ca3122437cea514ca2a445388c670b7a163c06e886f11d629a43fa83f31d9523ae2de8a7514ca319c538858f01ba16344ee8a1d17a2114c2dd83b311d62a543f88de587fe3b2a437c5bd14ea26945468a911d4a29946338a710b1e374c2c6809b013201e403b805900ae277450e807b00b63b4c07787dd1d8e2ec45dc814915022a1473987f314fa1d2c3818807137a269c7438a950f3237944378d569d0f2694546886d1d0e1f92763cec70fb93b4e2c78099012a01e403b805913ba287403d805b01fe02bc2b8858f003216343ee8ebd0c7218fc0fb822d09360974768c38f0fd53b3e43b83c10fba3b3637685ba9d970c146aa83631d753b260e586489d4b2a4453889a5151a319c02b89dd143a016c2de85e90b1e163470980fb01aa15c42268c6b0fba2ec45dc849b150a1fac3f98ea49d8f2ee422a8d9c9d8b1ac43f54ea59502015c4ee838901aa29846aa8571137a116c4d38e7312ca371453e4e999ce629f2719c7f10e1a345c7198806934b29c474c89a518ce3a92761c62f0ec6378a4d2ca65134a2a5454885bd06de3864760c7f11aa933661a088f599b223d275dc9bd11f20cf2750c91911fd3a5e53e86390cd939a63ee86ef0de213440e98e689c73301c33d49a594ea3a5c4d28a8918ce29e475d89a91322)) (q (ReplayFast.packedGroup 6 0x134c37b4fbb8c8a191c00f4fb98ae205cc2b54a3198ce174c5184fb781f60d627dac7f515d13eb614f86f09eaf16742d48a9e99c3265c2ce899e94b32ce458d859f155929561e787f50e1a28e468d880894a30c7c01e803f06b9293603281489493010401f869a948b189c520c2050b0b246433f8585067d28f637789ed0e99271e0e389c6947307946254a3595ae0e2c5524a318b56175c4f68068945b1aac3f54a29860e0dcc512c1e5065128861f9836b0865287631c846f142b134422c49ed8dde0a9437b49d783560dfc21d49c7854207ca4ddc30d07e60dac102833b136b338c21949b383c6310a4d8c64119c1007e506801e933f27d44cf499d93e226724cdc9e91335266650a8998932f27f44cb4995942226524c3ca19130d2606504898092bf27844af4955940a25524a5ca01129525064f28940927f27b449f493793f224da044c9dd011124364ee890c807700ac01d49af805e3d5a4d3c2cb1f5901260158048808b023401980448113275c0444017802e022200ac0150111004e0098088803f293400f499f946a007a4ceca31003d266e514801e9333295400f4997947a007a4caca51003d261e52c801e9303292400f495f9442007a4aaca45003d252e520801e9283289400f493f945a007a49bca39003d243650e801e80ff01fc00f407d80fa007a020c041003d00fe01f801e807700ec00f40818102007a01ec03d003d015648680548017243400548df921a237a464c90d119101d64aa807490cf2554433493392aa24ca442c987110921a64c3886890c7261c43148e5930e2392449c99f1125217e4cf885e917b267c45e48a3933e228a44ec99f113921f64cf887c8ffb26d43fe492f936a260248ec9b5125d235e4da88d6917726d445d489b936a226a45bc9b1116d23564d888d4918326c446048b1934e22c248cc9bb132d13be4dd84ee889726ec22541639376058a481c9bb120522be4e388ae838724640e140ad923202b2484c919121122464af88909113257c444491b92be252a3fec9b30ff922de4d787fc8fb326743ec48b193321f62457c9950fb1225e4cd87d88aa325042a84893927e1542277c93709dd112e48d844a9123247422541c3916e070a0b1c8af02c522264588162815b225c0564075912601d2442c89100e9015644480549107220c02a4869910a0152005c8690015219e433800a90c7218c005485f90be002a61ac647186930fe1b38c3e9da7189c7694ce1802e3382608c0351821301601b8c049bd302e46f44b758fbe2dd2600c7f318013c0e3138f029f2318e47c8482f8ff220ba693c7f91a4d33a63178ce89e5f0e347974f0f80823c3a78dc3171e353d461c68f509a87190c6a14c37808230da074c03501d130c631f8c3085e3024417841ad811e06b2065c02501952e4e3fc8b9283d3009c0f4420d806e0832105c0370415083e01b820e890300e424044638052118a29dc0930a75011601180448a7b024c29e4fb38fe22e3a7d8c7f11055308e3f98c229f5f1adc3f54f5785423d5a7d6c0991f59233e34e88ce9b5f1ab46d74cc38062330a6a4c03d1a91125e02084968a8b026c2a240d5805a035206bc02d01ad036601680d885f7026417d42ff81320bfa180c099060106c604b81b0809300ec02441b3812e06ca61ec28b18792f760208bdc81ff00f407f4101807a0402082c03d0209040e01e8102845700fc1154225807e0892083c03d020d036e01680da85fb026417e41f9805e07e20d7c097035d08a601f8228845b00fc1164227807e089a23cc03108f107de01781f683eb00bc0fa41f3805e07ca7acc02d1eb13b562798ed487d700c41f54fad853e0bf27d5c3151e3d3ea60d5837508693e9e0ba85e91f4b019c1f74fa3899e16ca7d0c4cf0de93e7e24a869a938b27144154f9d899e1bba7cdc7c30a461f2a7ccc4cf0c7e1e0c3774f97899e14c27cac4890b1926461b38be492f726444bd4f93808e04a27c1c32911db269c476497783e219ba446c9bb12ed22063f88f850ece01d444689b511023e0c385870900a93e4639686ef09e619b27c7c9b913453e360cd83ba9f171c9c39480689f132e6c40d4c4184f20ee25c3c7f10ebe1d846208f7f170e3e0a445c88b00e931063f88f7f1f0a31027c3c2a505093e162e383e110153e0e404880707c20f7c2e280549f030b24163833a9eff10347bec5f3105931065c38c409ef703141f0832a90cb219403a4f799afe1eb2443c05512aa221a7bbc7f31eeb1bf44044f279e4e1e927b9cdad1a6230927b8c1fb01ba0cfa7b7c6b90fd53db623d8f3a9ed718943ee4f698fe2202242dc85b00153d9e06e8f6588f6164a4eac9d507713d8e02a84631106248e4cf89229ec31d3c3ac875316062c142468d229ebf0f0c1dc4f5d817a0caa490c9b512413d6e37d8b049eb302c40b380d89eaf071c0fb4f55839e07341dc4f53938a1e9a7a8c047024d26e64dd89b910113d3e3c088449e9b0b4c1e04f4b8d5e1faa7a4c2070c6619f27a3c76310512e9e5d380749e8b0a041dc4f43890a16427a0c45b0cad3cfe1e181d906513cf65fb81289d230c747484f3b90523ce62f5858c9e6f12142c64f358bfa2112799c6b90fcd38c63868f2892d738c44b54f318b3e2bfa797c6c30fd93cb654e85a915fd3cae26684589e531e9c793c809193a262a792c4730cd9) (q (ReplayFast.packedGroup 6 0x43e647690f5865643be05e856ea1ab27e48778ac916ce0dcc87a85eb0bde2c743f2858f01ba420487c8b470d621a7c5af90d516a143e63f48373060e0fe451483c511d233cc5cf8911067a3ea4570838b155d43d687a9087168d42064e888751392240c4e588ed060e0fe41e29080a1eb32e456450ef872e43bc54a90f19e2e2c32877c30721d629b44f88ab714d628bc84185eb0be617c478a89df1a6e43bc580874107f20f1487a90f11056244c48888ed12060cac1ce839b0142054c87bc2c318b943d61e28307139627244e888ed120621d4879c32b073a10cc7d484350142054417180cb113a223a877ca6d13e2420c2f58f150bb643bc489898d21e21be45cd873b160a2c1c3a98db6a1e3206c1e183f908660bbc6758b069e2b207478a8818a1df07944f88a6d11fe23b471583c31036207437c85db173636845825083860e0fe41e28373210620b2876c0a120fd43ae1cb90e38baa20748718818a1d305a40b885b90ae6439e2938ed49e2f175440e881905623b1c78b90e502e201a461485b901623fd2872c5d50add438e158856f02e20f9a4fcc9f9164143863b78692a0ab1f943f4869f0d620e2c5998b3720aa2b5286fc90913a1437634f86b121432ccc3ac8b3693f327e459750958fca1fa434f86b107162d4c84a8b60a0c72d4c17786a516c127e64fc90631576435c85050db8b8616fc5e0509b860e426a86bc5a315f9434e19690cd8fa6157432b50a1a09a43348508afd1656434c86b8b22a1b3169455050d78fca1a7c3588b25165243563ac8e66a1a717ac18385a515421fa42c783610716037456983f9067a434664b8a28a19f31fc19650cd96564324865c9cb11da28a2864d0871645431e2a4854b10ad27e64fc8b20a18b17ac85fc0dd0b1d27e659789f920c62aec85f8b2306f61f844d18cf31451430e38e8055130942fe85f8b22a18308c481950bfa17e0c1c2f58b2b0fd2163c1b080dd07f228a41e288e919e62e7c488833d1f522b4c1c58aa0a17f413465c50bd81ea313a85dd03d15661f8463c8fe4a17329fc5218bc2a16f079484f50b593ae2884558838b15c5427e6778cf30cae380c1964a7581ea163a4fcd09f0bd6421c8318b2f13f22aec53a8b2d16560dec69f8b27171a2c943b190b38c5e1f84858c9a9180e3afa857c20303fe2e2284fd09f165d42961e2832aa13f421c596909f2142272c4e888ed1bb6337c43a8b77078a0fe45088a8d158e34fc1b98b57086638ac1188d8ea14341347ff509fa09a42841fc882d139627444768cdf10ea427c31b8b77078a2b1c85283730e6a38ac0ec866ea15b076433a50ab971a313c680852f033e182a854c6710cda429e15781f2a14b2b1c8428b5ca1470bbc21950a1a09a3ffc4e58cdf0d42427e5a790651581427607a8358a1370f2c84cc1e10651425e17789d69a7f1cac69f8f091031425682a8ae2a1270bbc3d54d3f8e8218e440d82ad054619cc37886f508de14a469f5091925a21fa837c1750bc5418e831908720dd423e6858fa9211b21d44e8508b8d6219ba844c40517c5421e35b87e4a10b0bbc1b98432a107272c4e489d111da240c43a908186560e747d4843502a202840bd907f8262032c44e88aaa0fb101419e507b8c5e1d8c48c89c9105141e631b869f0d2541be5979037209a41bc58d8ab920ef0dec66d8ffea0eb419459c507388de1162838c59d164141be590859d165541b631b866ca0d718dc6765063a0c62c8a834c655170a1c145e050678812101c5e1506586f61f82831d037209a2cbc65c8aba90c7032c431889ea0c31a943f3505f87161fa282ec6ab0fc9416e313862915de1e045784ee794ea3b9a82ccb0120af2cc42cb8b12a0ab0f14829c2ef137541463138629164a1e04593504f860e2462826c7f9165d412e451888ea0933f94823c919139141162cb8b0ea087217c4984cb3840a32ca65cc3f9197228a2820c8a9170940fe3f0903d86f60da45594a29878a28a281dc7f915d140e63fc8feaa06f2cbc59090358bde2c3a819c30d067540c613986f2a05f18143038016a05b148429584b2a057402422a8590a0530fcc1e48432a04f0a047915025957a167455c50238a7214dc5e1502195b61c0c56b501f80f601dc305501d85ae0b6c0eb501b843e1a6a80ccadf15ea3f945b2501785023e2c37850159f161bba809c0870a4e1bdc4f68282a0231a9c349500f8fea1fcc578500d8a56149c22c500b80fa02043045009808200f42c85007833e0412802c1ab0c45400e2958496a0031fcc5934d8f8c5e363a7f5cfeb1fff0fe44164ff39fe63ff65ad870316913fee7f28add1b5a2b6a7fccb5b16c22d4c7fbc7510da13fd60cd81489fe72d6c7f38b489fe33b6c7f7c7030ca53fb65ad8b49079235e27f5cd2b15993fa64c0894b1fcf18a43294fc79f8e2d543818b429dff00bc77f4fe5880a20b27f1caef15b20c34202839a9afb2d245658b531afa2b8a7f0c52f0f2e3f7e041860c9fbb020403e860c9fb71ec43dc86ee9fb31fd43f88af89faf19143ee4fd5833e04027e9c47109593f4623384ac94b33d5c52c4fcf833e041a7e6c6410d25304e6098b349f9712a40944fc99f922acc1b68a969f930dfc1b58a989f8f1bf43868b409f8b05242dc4fc3966216a45524fc18e1a2c8a7dfca3915ad3d5e7ab8b110b422a8a7dec01d03a6) (ReplayFast.packedGroup 6 0xcac0618130a2a3301c44b5055903a206c3a089de94131a9c68049f98c5a18ac42d407393f20e5c0398b3b14f2282478b8afe94132cf455e8a7714760c1c1e2837314120544514832b19a72cc406390551545255e31b8639166622ce3b18b3482a30dcc1e283f90ff20c1c4748cf3120231dc488839d073620ac4168435030e0b0c28d8151111622544598957035a166c2fc4a09957a0dcc59c8cdb0aa62dac59e87f9157a0fe441685eb10561d3c1e28373167244045988a7913fa0e5c2bb8a091e2a206c4ef82a919a6244c78886b30f85435659b8753166901ce86a807316ce45448acc5a5155d455e2a4854b10b5455631c866ea2a70734141515195920dcc3fc8ac9060e168c5b183f9078a453c5148b4720be1f9457086b10d3e2d7c8298b50a29f23a46798c771a1620b458e85eb0b1e453407a8ae0a29b23dc4e4833d218a20b28a5c5971639418e466823880e743544fc80730ff2418c8a3c5a51561418e3fc8acb0b462d941b9905f2282418a8a1c045047901ce0398acb06e60c1c8a19147156245261e29120a28f450c56585a316ca418e1e28307212a417c3f28b490fd22b8c51488e919e62e7c488833b216a081483151458a8e2c7a8a1c5a316ca1694558905f22830fcc5715125862e0c644c3407380e634dc1b99124a27f088424a9118a27b02340488240a2770af41638238a273111448c512999be2412504ca0900ae01644379128a24b01cc69b91250be617c42f783f9224620ac89d85eb227144ee18383c52242168c896c307149e2a2c89688e9173e240419e904b014e0e72896c30721d60cac061912c9b1726844d68b9f10ea362a896ca4f1516412c89688f6a0970cf47c0904b01d144e618383f9078a44842a98b6b0b462ab4898ca7515bd44b6481839d21ee0e6a892cfff2247272c476909b21d60c1c63189d110ea272448183f9078a12e4219839d073638ac19582e30372030c2d18131149e447645588ad10be236c1e5826c9a6f168c563407380e60dcc69b4e1394ca29747098a709abb025404b812914b934de03991231a6e0c1c1cb912d224a17ac2f78827226235744828913223a20741e19137873a44d609585b4a267185c21a511d94121be43a78307072e17642ed83c508663b5c1779133141a44744ef51338e7633f45025131872e44b43a7881b10320f0c78385db1c560f9c67982a9122244c43a7911d9f5210cc177911ca2631af43e1512580e634dc6ae89cb1ffd34de69b81e5072e3ffc2f5912d0be62824892512d80ae0164436912987ce2072504ca0922521d044ef8f14a253282478a85db0e7644a2892c3971036206478385db07ce206c15488190bb621b41e188270bde17ac0f2874f072e44c467989111f5210cc89282ef225a4472898c81b055220642ed886d078607840ed81e50e9e0c1c1cb90eb0656030c0639125225a447417787530ec210cc4888903073a0e6c897c131189a09b288ec05f1556447458c512d8d621f0a892c05f162644745524d379a6e10248924a0994021cac39a8a090ea62832894cb9b224f2d0c3a98b409a6f34dc2f89126a247448c8948e66a25718a458b5129939635764768d5ca247399c03991230be217cc893c3f9139623b487581e5224e274443a83c5086a10cc04782ef208228fc39a8a4aa24f272c47690eb1392240c0f081db03ca0c1c1cb881b10320f0c43685db06560e741cd83e7018604c402f88ad1152236c4e888751396376c0ec84350866023c17782e304622e141368d8f147e290c52586370d3e30e2891c82913a221d48918409097144964e888750971448e03988291a6f272c4e4890313a221d447690eb060e318c47c83f9078a32e47d484331c560cac1ce839b05de0b8c174823103b6030c0989033115622b446d826d0796217c5138a1f147e292c1c586b10fcd0f2e2a48635116101ce69b8a6113ca0f2c2f585ef15723c544ef85db0bb20c1c1cb80730e9e209c1e2911d152e44860638fa9223f33e4195511d8b1e163407980ef029216ec292845309aa402488dcb9b0b7f191c13b86f080e729844f283cb0bd63c544ef82890be6288c4f18a5f07f201cc41543cb87f220b469b89d110ea272448189cb11da0f141fc8a2313c6297c71584b9079601ca277c3f900e620b225cc3c5034e10d21e5c3cb060e0a341fc839a80e7272c47690eb13a221d44e48903060e0fe41e2904108660e741cd8e2b065601cc05081b9026222ac45688bd10be239443481e908be0bc42df84b90e1e14e427750f18a8e22c2875c307079a43a6064832aa083274443a89c91206272c476830707f20f141ce839b065610cc0508131056e410286ac9f9072e43543fc8a9521e22d9a86ac9f921aa43a48758b66a233005c009803ea22f0cac0a9839ca22b16a455751138da6138436d5111a17e0cf2875d0eb16c5429e338866d038a429a875d0eb1591443e0508130a20f18dc3919106a21b18e43978672a21318dc883c69d0cdd43ae1bd8a8f14a6441a874c39721d6286454a8acb161a2d942ea837b103a206478a83c3056244045a4872b21d20f9a875d0eb22122c22885c70f0a721e92834c6290ed241a2884cab706f628bc5359107a10617cc2f891058fc2268c4d68cf3120621d4879c30707f20f1487951039136032a880c1e51a7a38aa87fccef21fb079432d50fb9396))))) (q (q (q (ReplayFast.packedGroup 6 0x13545cd881e96df1fe480c8b391ffe2bfc2d38b6ea3731a8468050f7880a29d456a4b6f954617ac5b78afe9b170c1c195839d0736030c0c390f696df2dbc53a8ad5080a2af41bd8a7714760c1c1e281511abe362c3f051b58b4a2bf28d8c72b103d45be2768bc0a20b235c13650198ff20e5c8b791051fca4064896c5a3159d44168d891b50be217cc3fc912d14d628bc584837b220944b62f785f10be61fe42d18adf080a0d945c983c5225945be8da916ea36f1cac33951b58b4a16a458451b3860e0f346b25149860e45228d8cac7235f168c55b51ad9352301c340516f8ff245bc7ff51ab84ca1bc28b7c5eb0bde45bc2f591a98b462dac53a8aaca34f0f4440482910735469638c89b2a0fb0c3483e51a394ea40fa5d6c205175a1f828d0c5eb14e9467e1e481ab086946762ce8b1ea337327465751998b822bf28cbc9570cdd01ce5818759160d000e0018acb06e601ca8cac183014e04c24a7ccaf0fdb16f42b740738fda000c565830700e60f3c4a789bd11da0cac51c8b49017a4594586494f961a2b2c6348b65079e32bc4a788ef17ce2c342de856b08b62dcc82e8b491b8a2d4a4a7c5bd129d31a65868307079e44045a48c69137a23b48c9c32b232302f48b24c69879e44045a48b0d195e31762de8b72929f0c1c87a40038fda0e5c0398fd900062af41fc8373112729dc4fd8a3b060e0f3c4498b39129e26f44db88ed120231dc195839d105620b466481530142392c0c38c5c929f0c1c1e78caf101213b463485cd02aa057c1ce832b11da24122e6c5cd10d2253a449ce19079e29dc4fd8307195e2024449918f82be45d669e832a912713b42e6895100aa34f484d40038fda01cc1cb8fd907f2000c449836106ee45d28c1c015128145d63f48ac6a2cf40f41be917f152d224e4f18a5f060e0f3c88b8893105a272c4e488ed193a240c715832b195e0e741cd828d037202842e28883110e21a445e88dd115a07a40988d7900e209b2449d1171446297c18383cf0be617c48c789bd136e23b44808c7706560e741cd882b014243da001c307079e0e5c7ec918300060d841b2837b06f2224c41689cb139223b4481839d0736327418383cf072e3f646578f85101216f42e282910fd2283c5458883113a2dcc5a281e5065e425605080ca91b700544ca48938fd21b3e56f91751559000e8c18307079e445c84a90fb137a26dc476890118ee318c715909b065628e41ce839b1a1620ac41681db01420b0c2f98131115622b444e88db019609b43b186cf1162224c001918914f6316c53f50fb860e0f3c65785bd231e43ec4165117860e0f3c88b5095860e0f3c84a89bd136e23b44808c7718c638ac84d832b073a0e6c685882b105a076c05082c30be604c445588ad113a236c065826d0d9e22c44498003231216a45455095860e0f3c65788090b7a17146349095231e20b44e589c911da240c631832b14720e7443480bd0142227c06585a922cd463e3078caea3070dcc18383cf23062b3c8c291179f0a26f44db88ed1202445a8c2ca6b13de0c1c1e79185105a272c4e488ed11f23274481833d195e0e740c185c5182946165178a6b13de0c1c2f7918515f6463664e914ca30728bc53589ef060e4204685882d230646248c5cf851a363dea8c4c5f10be60c1c1e79185137a26dc476890118ee0cac1ce839b1056461e05f90f6a30b17c42f98307079e32bc40485c518d22f044438b851306461441589cb139223b44818c150739461618383cf0ed20b0c3b0839b0e3624144768a3898d30c1c6345183866645c42f59181a10220b28bfc5eb0bde29d455c517d817a0cba8bdc6390ce545e63b18b4ea2ef03d41ac859106ba0c5c18c856b089a00fa8bac5eb0bde29d458d51738d9a09b28b8cacf22df2a748b6ca7515f545ae3f08a8aa2d311d433a516796122d148b2c4750ae1458607a8124a2bf15bc5845095879e2a2c535910116e629ea669c46f0ad53056183909b065621a405088ad02611fb603987ed167a2b2c1b985c1195e26f44768307079e168c1958a3916ca031c5a4909515611fb603983971fb20fe43f68abd182a457c1b98307079e334c41689cb139223b464e832b0ac232ba669c307079e061c1ce890511da0cac51c8cd2a2bf305455e916106e629dc4fd8307079e392c8af882a9c970c1c1e787610ed21db41618b37166a2ccc1cd863f0d4a241448488ed138638ac51c880903b2392c5985161957a29dc4fd8a3b06e645828b1c307137a26dc47688b112020e741cd81c10d9e09b402881e10262030c1975161860e0f3c69b8cc922bf272c4e488ed193a240c875909b195e0e742e4915b114e21fa69bc307079e221444588ad1a6e32bc40485c90b9621fc634d09b052231a44744d37860e26f44db88ed1202456c1ce4c15957a0c1c1e78b3906f644045988c151346268464e890318ee20241cd882b0df21b2c132874f12ae1bc459a47ed860e0f3c2e08caf137a26dc476890118ee0e741cd882b105a342c16185eb0be617c469b915f14be288c55c8885115a16348ad848d06c22b043f687590d7a2b128afc9bd079e0dcc16188ed060e38ac84d832b22b6076c2ab88ad1162236c8aec6cf04d944c6064832e9a6f17c42f985eb1a6e170465789bd11da154c1e78b6b0b4616945278a8b155a2e14454915b06ca44c28adc30721d6) (ReplayFast.packedGroup 6 0x420c1fc90ed222e170465789bd136e270c47c890118ee21d41ce882d1a16332441581870bd647cc8b180911442478a88bd0ed0ff20dcc8409117105a342c8c285eb22e143b61e7830723160de43fc90ed230147ce01a8037143e28cc1a18a75144d458e18389b712020e6c161839d137a23b48f98075110a2e1446e88ad22c6152c8ab813103b644c28ffc6b70cdd462e2e091fd2313346c65750ed86f243b43fc8307231627bc5179188a3fb0de46a950fb9a360caa876c5a514d5420e27783cf0ff20c1c2a990830be60fe48fe8373222e43ec4de89b711da240419590ed073947f63fc837921f60de48fdc9c310ea467a841c5530ff2420a8fcc38b23ef1af43f551f585d61c543d351f3804a009c19751f18e261e928f1ca5b14c6477653a8a6ea39b02443d551678b3e2c3a8a4c09320453d8605e87ec96d31a7c3f544ef96de1fe4183800316d22b2452f8a2307f20f147b08ab709de17ac2f885ef1572410454b8a750b1e2acc06e8363229a0cf467989031d4243ac6c589d1105541061ba914889df213456287f907f220b44e8887523ce2a5c51189e314be165c55c84ef06c64104559514f824a049c0b681ae89df0c1c1e287f907f220b44e489030736274443a89cb11da38ac25c828d09dd41061c580f5217a3ebc2c88ac1157e11ec73f4f6196d22b241cb8f610bd617bc55d8ab90baa163c2da856f032e02d48e180d302913d865b48ac907f21fe44168abb13a221d48f38a97060e1fe41e283f91392240c1ce812b0aa6175484085b90b6a15bc2b58363089e149c0678ed5156647844a04b6996de1fe4183800316d23d845298a8f161621441fc83c506e6452455791cd0be617c42f78b1d229e459c8758ae120822e4c8a689031b1547361b983f922922abc1e287f9197220b45a389cb13a21ac447688f910ea38ac219823120662b8488ec38b0fd543ce3558d009ec321347b090f3139627244e8890310ea472c88e51c1924e120288ec8ed0ff20c1c5838a4b14160fe41e28373097210cc1958e2b073a0e6c84d82e30142076c88e915aa1e71fe418390f31ffe17cc1fc83c506e60bbc41584330ec21d4c489891111da240c84d832b1c560e741cd80a102a6076c89750f38ff20c1c5838a4b150e2aac1fc83c506e620b4685882b199217ac58c8a7515ba4534679890321d6362a7b0c37921e647041bc87f907f2342c415875922922bec58186ab1ec143ce58383f922912da65b48b2d16de000c42690f313a221d459491cb87f242161e29084a1e743cc0018b6f109a1fe41838b2907f20f141b982ef105a10cc2f5903712262a842c788f914ea037419e8ad2a1e7000c5b790f32383274443a91e6a377189467d51878a3e1512879c379109a0fe43fc8307105a20ac66485f3146e29cc59483c523ce47043b08913110a23b445691b3065602fc0984b698aa60fe45b491bb151e294c2a987f9060e20b46858cc90bd617cc58e858f01ba461c5578a7515c20d9419e914d229e2e7c481890f21e5461e3fc882d0be633244158a8f14a60c1c1bc83c523ce4704489891111da240c8d9832b230e0e6a88dc33d15c12da61fc85530ff22da48dd882a96d3154c3fc83970e9e46ec2ea8ec7105a17ac2d985b50ade15ac279844f2386034c0678b6902920164042807d22363b528dfcff50b71459e2f585ef22cd46f66378b46a2cf29d458e5123a39a16ca5b7c00316de1ffc42750758e4619b280cc89d01952dbe5b789cb19be406483a8abca0332dbc80c9167158e0dcc89151af8ce6271c37a512396de40648b38ac70ff2448c58451679396337c83291aea1770c643ee501996de272c47687f9060e0e5c85d85eb22ce2b1c5b18b2b237a46fc1bc9018a2cf2dbc4e58cdf23c62dbc4e590bb0bd623b418383972396459c80c8abaa17742ec8ee8b2aa3df235413651ed88f62dea8f5c69d0c6e1cd433751e996ae18a45a251e787f247961e28fa8a3c7419456451dda1762aec8e5d08916dd42ee5b789cb19be42ec564906516c542ee5b790bb0aa62b1c8ddc7f906e6420287bc0dd189d42ee3fc83970b52422454b859d157242ec2ea856f019e034c2b58ec714ea17ec07a8591089a472c02050899396337c8324b6f860e2dbc8448b3b157a2ce41bd8fff0bd6477455191bb206e29d456a90f711eb163c06e88f5067946ee2f58abd06f646ec59d51dd8bd6477459051e1862e477e32387dca3bb04242ea91db8b6a47668e1856ea3af0c5c60e51d5878635fa7ffc7f91ffd42263fc90891ffd474e2ce8b1ca3a3066c05d51cfa38616e28e6c19b0b7122d644288b4a3973fd418b85b90fba191c76a51c984461a6a8e3ca75154d471610e8356a387059c05880d4a3770c1c1cb91baa1132dbc3fc8307072e17ac8448ac716c62cac2ea85b5025646f48df91c1860e0f147d4839d120624428dfcb2b0bde2c6c2f586cf06ca4064679914ca37b17ac59585d50b6a17bc58d84050d9e2b7c084858f237a15ba844c5a9211146f607d816701a942262f785eb16de42245648aaf163a0dec53a8b8d15c22d442028ba9840a1f845d49032a11317ac183839721122aec8b391bb9a7a4062844c37b0fc217ac1838397134626846798b9f203240dc5508a75171a2b4c8448b24a0331754763856b0ade16d42d980bd02ce02c40a4844f09e60cac04280770786)) (q (ReplayFast.packedGroup 6 0x194a92ec16907dd496e59e859716192f6619e8bd911ed49661dd82a30781495e182925587b23b5a929c3c920a549463d2924f98e61f82926c2bf037a09aa925c3d906e6079492252498c4a485690a8652a48f1f74059831b008138ee31487531c7526ee677898a912f18a444b8e5e927714ec4dd893aa44b0cf491283fd1115491647f88ed24871954920c7d5065148fe20a83b8a47b1374231523b912e194a91cc7f5246f2e74575523594f200540098996a46718b418488b09767077c5d950e18c7e4382917c3df0e322022719c62d061224622afc7f10e1a189c3ac92331052157c33d8ed31c6625b46ed802909d233bc64e898d188620248cd87a502c20a6402a8ccd0c2224f429d455f8eb21fc491988290c4e1c3428b922f131a262c47f8c9d0ca6201c21f855f124e15ec240455f89d224842af8462a46300e4918522f8fe21d6491988290a2e00e4415922f031a189c386919b0f4a222c44a8939125648d43298be7137e201c27286110a7548d628b843f09c612042f7853aa4671c344e48c9d1f6548c65e09226a45f1d6438682c505763444916c96b0f4d48ae0cb80fea45319043218980a44f145c0c68b84a44b0cf4162833ea4473e143e88f7aa44302fc90fc30b065532c62b7857102ea32c290ec6bb2437011c2584bbf8c5e2efa90cc015002e00f2880c37b2201485e3b78694a42b116c2b5521388ee3942908c0af01a9483e05e9174a41b3034195520b83720a3413641bb837607a2644cc89136d4826061885ea40f158419552059212270a6a9c3751aa5480e2a38ab6a3fb33e48fe520191de2f9c72fc1e51cbd47ce4148dad0eb22d2a894c39b22521f828f1cd77239b03ac6d651c58b322ada44bcbe7112d46e60f2823ca337024c8e651978ff2101c3b0882a994b1cfc6525193a27a079453d518b911621e402251858c5e24628c0c53b00aa24f2898c307079a44c28bfc4610e1e43f28bec37b1a7545ce31b91b8a2c70f14851515b94522c8a882c6a50fd543b630e8434a183171c1e9880aa16b0c5c8e243d187a241ae38a88089fdb1a7c3374c6986fe06ac21c4a39840a40ca0ffc63303fe19f24ddc9211782078c790495ba38615ca310c6a120d5000e0a88acb00060dcc310489392b6188a310cacb079e0e5c7ec8b3d0c422d2452a81e514722d8447788f319e62f9c4e18911195e20247f685bd0b821be458688931562467c1f98ae30ad6116c2338c6f224a2f4c5a94893967a170458685bd14321fb42b580cf08b631bc5a9876f0c7e1f745bf86f103a62922310cb3d0c4223cc4e18caf0b7a17045b98b0c8c432b2c3108b65079e2cf41838c4b13762c342e091fd195e2ac44de89c311f221d47d7838b112526ee1e783072325224e57190b507e64302310cb3d06f6168c634400382a22cf40018b6711262b2c4268b6105de0dcc1e28a93142e26ec5a481e5145223bc679898f195a244412089d7087606a431087ad008a1c3c388887d1105420e2ea856a93772b2c4268b6105de0f1484190ed161a2b2c4268b6105de0dcc1e2830723fa2ac42cb90b5163e244c7d788f907162b8c1f9833d137603746278b52a1db2b2c4268b6105de0f14876908399e6244484150ed95960dcc1e2830709df13bc19550b59596420e85a8faea10306ac065489382a22cf45b288930b462c32788c53909d61e92725c63510bd34de05e8572982b027c074489382a2224c5b24b6f8c4e2d4a45ac1d917ed224e0a88acb06f61f844d18b67060e224c5a481db165d224e67981e5065a13be05e90e5165d076e2ea8b72835b034c2b74151860e000c3fc8b6f09de28ec4fd8a77157a076c59d83cf1e220fe41b9889315fe30544168cc91056392c69b8151137a26dc4e188ed120221d4875839d086a061c45a81ac82a31fe41fc89fb14ee30544158373079e28ec40486f902a228a46258b3103b21ac48cb4c1586e60f3c18389cb139227444768c9d120621d48758caf073a10d42e4817b1829224e1b983f911253c46277800316de076c4284d37879e0c1c1bc91fd11d224041ce81871a6d07060e091729127154c3fc889293cb23b419541db957a29dc51d87f9060e0e5c4268b3707f20f141b98f111226244448788ed120631dc84d8e2b073a0e6c4168cc91056076c0c382c3170a1d4c88244ef8ff20c1c27783cf2106297c51189e5156e170465789bd136e23b44808c7707f20e741cd882d1a1633244158187058617ac55c8b851152456c8208363152e29d45594b878b2e2ae24f2d08309de0f3c3ff8b6f0ff20c1c001839707f22aec5c38ac507d227944168d0b0bd62ae42c780dd21022a5c8bf8ab306c60cf47658b9f0c26243c21a508182120dd48cf91db122216f48cd49e59576154c4f28a61079e1fe418389cb139242044768c9d12060d841ba8caf10120e741cd8a970b7a1be409582650ade15ac3f580bd01a61efc19781d9056601a427985b8970f1fe451189e314be0c1c876882d1a16332441585eb0be62ae43b087530eb216342c7888f15862b0424980dd118a18fc3ee80b7128206d418b820d15660d0c5c39117993a23da876c9e314be0f3c18389cb139223b464e8903195e3e14404839d0736469c2de85c50dfa1c344418869110e22f445688dd21da04c400280a103d20cba876c07104da15bc0dc917ca10713bc1e787f9060e) (q (ReplayFast.packedGroup 6 0x2ed2008c00d007e00f41818305060e266c6e9893e801f077c184832c801b0044007800d257600ac954899480574aec4fe802b0022003c00685a50b2e27844cf838b24a946268c48c4aa61f18fc3c2929ca61b1e0441f530b90121f3432a5309832e0402983c6a91a1d4c161ea81e706614c0e1e283071dad4c0607e835ea5ff17d446552fd8abe007a663ccc706554bee3b18eb6a5f30fc442252f785c210ca97ac7d110514bce2018bc2a5e3212442052ef8b664bb629786eea5d71e1c3008844a5d305fc0c0882ca57b0b3c17e529b908a1ec4420528185b2089a939c2db044d46de17783d91e5146164049161993a244284ccf8f0fc13bb60fd835e9d8f0c2c48c4d898fe6202a605c2c5181531260df81b70651302e15c8432943318e48db4a118622152c48c4a0d813e2ed2502c5a512bd28063f9918493eb213467e49e987aa4262056c3d506520226149843280bb030c056402b801a00440079281005627d2017c5c1195d00b63b88854805745844f0802f01e60174015802d024249c42c7402f8022003c006802f2501017e2e08ec0805f27a402f8a1907fe45844f08305005e0044007800d0112266450087cd0fee260450287dd24aa18fc1c689551282302c3ac8d91141928164fe8011001e00345024a01801a003c00889e900be28641ff89fd00ba06bc8b089e1060a0d8c016802b0242037419e88f711f2272c416882b0bd62804502c5a313292806677916113c2495450c89e9060a00bc008800f001a0e343ee858d1282189423d8919140a260467b863f140225540f290cd189128163b1848d140902264f4805f14320ffc1ec8ec70fe2202c76589c310ea022202fc011001e0034939805e93bb09fc1e0405f80be277495e8a11108e2eac4208bdd0b1927c645e81e88223145c33d408993d20d8c088405f80ba06bc02f8011001e00344cc83ef011227f48b089e1005a00ac008800f001a495409080dd25360f644fe916113c227a418283630022003c0068eed071a27c44a085c1067235543f9833d130223e466289132146007a19cc30506c626f44e188ed11f221d41948d89067102264f4802f00be0044007800d07e20fcc49f83b901122112973c911193a3552972c27f0ded4b8e16e8426a5c309fc20b83c0a5bf0f641ff830506c6272c4e892dd91da23e443a8329067608c496dc3d908654b6614283bea5af0c141b183fd01ce0cf2874c3d721d1358e1b183f31ac5022616b80890f0e0a1296ac7531d6d4a5e94b882ca5a71fa43f286b9071d4b46386881093eb27d42cb89fca59f43ec40452cda2ae2e12965c2250d354b263b3888aa58f333429d52c5923e21e402280c708c51036206833d031620b2961c71721fa13a4403506b87be41aa960c40d01be0cf2763cec713f94afe2ea8572a57b4aa495dc00f001a004494052b98b52257a95bc44109794ad630185b2a5671f8445789a0996b08141b88cb50fc1302e102836518154ac62d98936a55f0d8412c4c958ea218bc64a44b987ee12e2956c7f908123df2690c75f1a410446088843482b310e40ac8432a5571d7c2f88828a553168c4fe52a787560a0a952c2e71f021e9a951c0c3065500be01789fca543266c1fc8315127d4a7e2058f81105500be008800f001a00ba94ec27f0de13b1e008800f001a16f42e08ec7133900be017929b932a168c940529999c2265294bccc910c904460d280dd005a00ac088812113c14a561ff833a9ccf1fe473352938aca0cb2948c76f14114a3e0f28da79b4e1f82946c1a103360ef2945c82d1992362a942c8a923294a06776899c80c322144a985990bf100c634986970ef60892017d2810022003c006802f133200c4426916113c249543f18060a4ab0174016802b0252049407981aea45b18ac3168856a2c327f477685a513e100c601887e49dff0bbc102922d0cf900c6006800f002200bc4cc83030d6e1b0c35586bd0fd228044a08955003e0d840f2803112d236fc37c881b07864a1419489e911de08146568c4785de08e2018c3611dda27c418188d311e60cb406389e1071627a41778205047100be1818011001e003401780310d6e1b0c35586bd140225044aa801f0e1a4952018c36125020dd44f0803106c627a2018c02d00564582017cd330fb63bfc50092811dda27c4181803100560044007800d09621f943f5847b091a2554313802f018e27841c6838b128227a40f283d9040a311c194402f9dda27c418183d9065623b44de802f0b8227f264cc205193128861778a20a51307941779245122610ca942c05f00ba0c541f35283a00612b20c8c129024a06440d75281a50227d2030c031005601848c3c4b1230e12d2940d283001a003c008928513324a1c94089fca50f175449b5285a506017403087ff1dda17a2941c9fd13ea3b1c940c59713e149fe386801ea4fb118422f8bb4805f1f6c0188011001e00340178d5507b21fc44088a190df2212c339801f0e1a280293dc8af136d49e60d7818f24e216d293bc5270b7149d60cc841ea4e717f449b5271832a06ba6d0c1e71b4149be397872d00d149b603280630e9549ae35e84b4a4d311f423f8b8893b3206c40c866f02ea2762933c3e307ca3c24034850110313c5e78b85d5103a20641f183e50a0201a292ec2ad24b9499609f85b8a4c7166c5585261889a125a92fc9bd11fe) (ReplayFast.packedGroup 6 0x1e643e24d1995221fc402c80570162033c52e83ef03560f645c78d1926df458421a4e858136026403b807b0df21c0c3e28a850dce191c48680b1015e16e4305858e8ccb026c04a805b0aa619949b58e8524d62a229b0c5c118493a16742805b0aa619949b58a7d194621b404d8095096a12b4361868715024d8454a8847152229e42e0936f26e32f9c4df89b2a6df29846df8a7ca6c346ec9b08c07139a44829b5c45108f14d8604d8095096a12b4343847b1a2e2a02890ceb11b5a20a454287f9224229a28ddc07900ee01ec02d85eb26c229c42c6858f10b2115477384d50b6a191c05a890c9d0b199453e8553194621b403c807700f6016c38686fb15222a14423863f0c8e191454a8a81121a11e47588e851a2e301c4e68e6714d244842f58beb1dcd44863238645121a1f6c03c807700f620c41f88ee7028e3acc2dc46658c7218dc651809b0132025403c807b0cca2a2442586b10f321f14331926a8ccb199453c4dc9828e16e2332c639150a199454886b70c6e2a043a8809b012a170461289bd0966376c8dd466599461adc3f583610c722a1431b8a810c7621b4312809b012a01ec4238a79152a199453082ef096a12cc331847b092e207c6cb8577078625cc43a843313ae0ffc709466586c218f431b886d0132025403c8389071a29941168a5d07fe0c1412e91210cca36a2651c7e50d6e1fa41b087e510da29f49b78a91103a20641e186f9194629b42b79249017a25a436188f31b922982651ca7d0fca33ac544886d26de2a4440c86f926d62a5402c805b0e8e18fc5408645013602542a984790d8612b4530847b1b7e328c68b536fa6d62a546758a8914fa157c82e8a80a6d71f949b586bd151138fe04d80990df21c0c71f536d8ee22a129b5c7e50d6e29f49b68a910fd20d843f2936b0e1a18940f2865512d22f9c47989bf07b22e3c3e88328a6db21b440e87e9103201643cd805b0fca19743a386dd107e0fc453e86f907860d84944936b8d8629829b4c3651dad4d9e02c86430c6e07dc31f8079050a3a0c53e8bb10fb618941e18099012a01dc02d93671522207440f86f90e8e213442487b9151a0ddc1e2928f14d229841dc825d0436109a9b3c7db078601e403b807b079e29a41df81471dcd4d967aa82249ee31f844d08b9f134633cc1828099012e0254785832b03b202f412e8f7102414d8e0948127015e041a9b0c5ef14f14d7e32b87d506594d76259926109694d6e24b845508a61bba9acc72d08da1bbc2968458a6671a8c99951438df61b420eec9a1173e1f4419f80e501c20cec0c487cd1352301c656867d1f0249a444581dd10f2450a940c35b25020d629abc2810de92f5632386df055e2f54791535586360c744cd5353882e1e24422535184fe0ee416e86f087a7201c405871307a621fa9a7c13f02ed4d36281817500d14d2e2468c4f14121a647e680ef0c8600fa9a4c3e310354d1e40e881907ca1cea9a2c8ff11da490432b53438d524d0610c8694a67f121c34b533d94ca0054009801713354cee31d863d13354ce65c68c4f033e03fa99bd3370c1e202a99bc9c310ea44ca99ac82b19924ba415e8b849df32bdc77c8ae0a6671aa43a653318052009c32d532f80aa261438d532d8fc2305c6bb5277a4ee16d2995ca5d002a005c009895ea6530c14992c36306754c6e0b880d494732c5451c8ae6a56316e47734f1785da2f0a006c00d1e2d499e0069266a433003490c4ca5801a3292937c00d24dd3e260068f8893b300344ec4cb1801a32c2923c00d248d3c560068f14a0ab003482a5177801a45da89fc00d227d446600691189a7f003469f5017801a405a813c00d204d01fe006807e9fbb00347ee5015801a4052518c00d146101f6006807c807b003401e4a51801a2942040c00d010100fe006803e808300340204a49801a2922815c00d20553c260068f088e8b00343a24f23801a3c8a7c5c00d1f151cee006873a93bf00344ef4ba5801a2e9261cc00d187101a60068068979300345e44b9b801a2e6a5ebc00d17ad4a862fe8ee698cf16e463385baa50f05d40b583bca0170d9492b4f63993a24644038f85088617142e08f62a013003480592872636010401d890d0ade15ac28090090e762e6c992881d256212cc92a800d00fa00f401d87e3035e049c06a5009801a4c6c943856b0a02402c22d9009133e15bc4a586f9008200ec069817112be207495884b30f72007c994896910ea16844ca88470d86261c4cb894105de4a8463453298ca643f431389410d5e2552958c00d263602043dd8544a0170034943931b01021cac39f84d525620034040931b0e561cfc26a890d194a4a1c804856f02ce16e4805532789ee1352992c2b119ca1d1a991c00d20114c6e943931b126d4c8627984d2a54f0a8c953531f85520bf298dc00d00fa207c98d8819263a211c92a531d801a01f404090090c19495692a8994a63716d4613931982d20522950c3ff254138360b98e0d0bc54c5e1508282a62300349884f0b86d20c1478587e0a62b26742d18996a6270bbc634895ea6231d3c3ac8a4912a94aee2a284aca55316944ce5255801a40246704bb38c7e1a6a4fec5f7080620c24d9c3d91021078e230845f176500ae31381e3005627844fe402b988626cc01549fda15e2e1411c829717812786101913b0cf9078e0f1802b83ba)))) (q (q (ReplayFast.packedGroup 6 0x1f1c35e884ea7232a4445a8a61272229929cfc753138b27146db539d9522299445a8a610df24e461b581e5060a0f6470a8fb2a6ff1d3c3b7882b1502272c313820512dd22d6532809b01324dfc54493910e9e4e7454686bf0f921f1442686f915220ffc45a89bd1f654e76532937f15124e443a7836f0fc226845cf87df10464e745408763150a1b0404d80990f921f14392884ea73b186c354869503f63bdc94a5391a6fe2a245329391151a0dbc66d8d6194ca0dbc1ff8079104601dc213861b00f620ac7d888311d6e399c3e68a910bd62a145348ee71b7a1c942d985b509a2051c757890d05021bc41dc876f07862a043f08f0b135207646038d6103ad4e469bf8a8914ca0ffc43693911d6e20ac54287f1152221349cdc72510314e469bf8a890d7e29941ff89cb116b23e4476886d013202541b1830526524e440fd8a6d04ba22d42b7539191f223b404c809506c60c1499481fb04ba09840ec838d1bce29729bfca6526fe29e4546836f0fc226845cf8c7707fe4e44749883101ba17ac2f7858f14e14e4671e8a710c361d3c3ac8a810d5e34029bfd391273629741c6937ea7374e449ccca6d272f169453c53958b2e29c29c9c6ad045a09629c8c86d0c36015c36187eb071a15bc06a938f81661f729c6c15b08694e2e1ec9389860a0caa9c3c283270b1e5c378538387ba172c4055381a5be34aa9bfc097012a015c0948127015e036278bc2e71e2d4df638a82ed0f4d37de04d80990eee37da9bdc1cd07814de63b0840b1f614dde4e588289d5f02e4757831b12194dd63fa83c910114dce286851b0f494d9e3a98e6697cb0ffc5f252b189a216ca5bcc6a316f138067008432a55f0bbc21d512180f201dc03d8ee69d730dbc1ff87e118f23ada6e5c61b1d3519961b78dcb07063ae4538461b94f21994546861b1cb53a8e22a849697630a5c21948598df21e7c40f83c30865186e3328a8d0c362a446de8ea308a215bc5d88647121a02bc42c85911c89407e1af824d06b1216642c8a7d0c362a446de856f1d4611445d88647121a18943328a8d0c7e2a0422d80cf14ba0df43f089a319de195c0f28a6100b207dc04c809508f6126c78181fb04b92ec654288591d46116c53e809b012a407c5388bb1096611ec2468a8122422a243a891bb8df63b4a890c665151a026c04a84b3091a2a0423d9121180e26a46eb87e0a243186c5488625013602646cb867b152a1d3c42487c89763407c5388a850c362a446de856f1d46114422d8665151a126c2c880af176224340e581d122421b0453091bb25432f9c4d49064a3773a8c22d885914fa18946fe512190b229f43328a8d0132025454486c5255e4cb2755cc170cad3a8e30d8a911b7a15aa73bc3f11f51355e30f843a90b3355c4e5861b152218dc31c8e771d562a2480f886f10b22a54538807900ee01ec950901f14e239dc3328a8d0c7a18ec486858f01de317c7518a5c90b3016c03d86390c76135454288591b59407e53c86651c813aae04d809900f201ec39a87c50f9621243cc4e778cbe19945468e831ced355e31b8a810c722a14312809b012a376c6ab865f0d6612b4544847b1d55355e6ed8637150218e454286250136026404a84b50966198c23d867b0e9e1d446ab461b9d06186a6e7c147077d186e3328a8d0132025430d8a79203e16742d185a914e229b452e8b73171a16342c7856b14ea033c53e8a8108f6115424d811914ca24341b481cb1e06098c6e7501f94f21994546856f1cb53ac638186549947025c04a8361023e03b41b78a648c37328c54a85eb203e2a1453c912115123ac46d686fd1392273464e898f12ca186c3d25121a03e328c04d809900f201ec8dd8a7d0c6e1acc8909372a37729e480f8a850cca2a3438191bb2492396a8ddc665151a328c54a8e3d14e21fc42f5896117ce31dc4d4882d0b461f841f88a6d0b520d841b48a5d22ee299280fc63f1502328c54a863914fa157c54486450c8e24343328a8d1c7a29c404d809914f2407c8dd856b0ade02c405785b90b221b8c373849b0f8946ee3328e5b1519448604d80950d66198c25a4e7b87b20caa73bc56b1d2935462d18a78994701e403b807b2542328a68cc70d1aa1328e3328e4515191d2e1e183308ccb21b404d8099012a01643328a6d0ade02f43a58a891a3229f4651863f0c861aac5168a8509660d840fb868f26ce09745308e5f03ca34b2651c86d0cca29b42b584511a3229f43a58a890ade02f422d8ca30c4a026c04a8a811cee191c48680cf14ba4ac454a91bb2242272c47f88ed1bb60dd49af8d1703ca39ea958c84715220dd438683d90ca625a45f388f3137e0cac742c7d1172139de68c8a7d0e962a24540886d0cca29b42b5845b19462a146e88e77152a211c54887f31fe23a065f389bf172139de3a58a890ea2346453e86fb10da026c04a91bb1b5a272c4e68ddb131e39dc6db8e7b88f63a0268cc86d0cca29b42b584510ade01e403b807b00b618e431e84d5121a02c4958474b90da1994536856b1946026c04c807900f6212c3a58a7d0c6e18e432f866326e51d2e6518a7910962a544268a9110da1994536856f0d7a1fac1b0874b176239ec68c474b80b621b43328a6d0ad6114432586bd0fd60d846518a7910962a544268a910ade026c04c807900b201ec6ca8e851a322434323874b26e7) (ReplayFast.packedGroup 6 0x93474a4dd799f612b2126cdaf060a0d845468665134633cc6de824d078643d2126cdaf116a2a54663833307220c141b08a8d0cca26845cf89a9131e268c6778849151236f45da8a5d14f2286c4ed881f0df24a946eb81fb049a4ca47b883fd07aa0f5c21591490f59375e6d78dbd103e016466388b5152a36bc424805b0c961d1c37c8dbd0c3615ac2b7845b0ca6189c54087810d36121c9234daf998e36bc3cd88549b5f2a245488e9f1bae1c0c1ec8cc715122a341bb87b1176a297453c861b0b3a29c43608a0914c22a040f28f0b1b5e29926ebce9f151a29e42ce8a711bae1b046ae8a60a6db0a043784e9f9d3e2a3404d80950cca268c6778c9d096a2e3c22d92238f9a194a74fc8b5152a026c04c86f90e064db43e24cc7951a331c53c8a911c7e0ddc1ec8665134633bc64e8cf3171e26cc3e687d10b7a1704329832b14da372e22d8d369abb0f640f2924b137a4c2c6a8cbe70b05331e5468cc714c207946de805900ae20741e18f0b14ca372c1f34cc786ee36f45da8a5d1aba0e1c53283050fc2268c6798cc71aa215bc5364cc786ee36f405e8cc69abb0ddc6de8d5d1d3e36f430d805900ae207474d83e69d5f084c1ab4e9f817a299418287e1134633cc6634e83803203626aecbb51ab9394e04b80950251364e1f98d929c9b33bc67992429ab70ddc1954bb5976a22d454a8a790b522a3443685a51c9a29b4538856b0fca126c6ad858c9c7f22d454a870d1c7e2a22727c70d20152ed645a8a9514f22ed442393a2976b2ed45f389bf12d223cc45a8a9514f22a442d48a8d10da212c5448b9106ea0f643e885a5065643bc5364bb59d062a0431388b5152a29e47298a8927622ed4727884b2745393e54888b5152a38fc32a4bb5916a2a547298a8927622a449118a790356042430d808b13b63a7c3ee81e503ce077c1ba83d922424e9c2de85c50b8e2f044719399122624444768c9d176a10f475785b51ab6393a9d3c3d90ee226cc4e18875086a0fc4422883f0bfa212c52c4e9f9ca62a2445a8a9527622a4471f884b1d3e2a329ccc43508760aec1785223a44629e42cf886ea4474ec45488a850e064e647418a810c4e4852729ce8315024ec4548870d1982189c32992230f36215422d809b012a12d43618e52a44729e49d18e8315024ec4548870d198207646df93a714c12ed653c8a1b0116276c1ba83d92442488c5da53b1916a2a546de8e9f151a211c40c86f91d062a046df8c4314c207649d3c7e9274e026404a86c304b94e9e12687e49d0729e49d38a791d064e8a9d7c4670ad54eb6182833ea3ab0f0c6864e838c963a0c45a8a950c36026c04a807900b2016c3558df70fca12d4259884708ce1d348ea87810de21a548a992470add4756355809b012a12d42338e830c3601e403b807b1daa3b9c8ea85b89bef212c6fb53ab8c5a06dc32a53a9862a28a45344d739ae6082a9d3c5a514d94e8e2d48a8c91a31ddc4684ea98eda3ec41628bf89d1b14dc3af92509ce333bc3294991860a2642721c01b01a93656713882a9ac31afc3f549c58b82259245ac8b5138a358453c8e430aee167c2cb8a5d14da0e2c5168a811b2a39c2721c86d066629e430d8e130b4a29b42b584671d5135864e288b514f22a346b08a810eb21d8c2ce85a914e229746eb8daf81ea36ba6ddc297053a10ea6d7c665134633cc6778627012e025404589db0242049c05e8387260a29840f2928f18de0cc427583d707b2430a6b0ca8d116a390c5388a790b5242f452e4295852a0bc25fcc6270cf927164e283f914d2372c45a49c594f235845408627138a2a345fc8a710bde20c44e588ff1bb619ec23d8a711502189c04d80951b7629b474684ad0d86116c6fe8a6097f3271454688b5066615dc7098bf913a221d46e58daea6ff17046aa4daf94f2479c53449c5916a186c4e24d61916a186c6b08a611b5e2a344e2c665134231dc4e2466594f21f842ce86649ac322d411788231ac238de30d87dc9ac30c540018a6897f3186c4e2ce671c6d22d653c8a1b0116276c53283ff116a29841b58bf912e22a044e28a8d0fc226a44d089ad131e31dc5cf88751ac220c49ce8a890be217cc10082ef1b6e442c44581591bf31c4443f497186d60ffc313820512e219f24e2d37f13ea2a245fc8a6507fe29e44e2890f18ee20c42f78def14e1271645a8a6105de2fe49bf8dbd14ca0dac1ff84330786207c37c87a7138a26343e688ff03ca19525fcd37f14ca22d4530836b17f2272c66f87e1151a3a246fc8a809d131d64544884d1d1137e69bf8a7914ca22d4530836b17f2272c66f87e1151a274443a89cd131e1d3c6de83ff1436276c6fc8a8905de1d8442c8159087210cc74b81a727230f548a44bf9a6fe36f4532807900ee186c03d8ee717f21f343148d2b150a17ac2d985b509a2475675787dc97f34e44540937f0e9e47546fc8a890ea62a149bf8df9151236f453288b514c20dac1ff8079104601dc213861b000629a49d193a717f21bc29d3c61b00f220549b293a58d561a529d1c819103a1be41e19288a3ab2a3453288b514c20dac9bf8dbd03ca4a3c8ea8f0aa7431c9440f539d87fe4ca29c8ca6526fe22d4530836b07fe1d641028a891d12213454687e113422e7c994537f94ca22d453083ff1046026c04c8a910fe24e749c8870d0e062a24542937f0f8a)) (q (ReplayFast.packedGroup 6 0xb4c8a94a8d83a64a9a540c1c7262d29f605a922a94f318fc9144a718962147c25a4a6d80ae0054009801712a929961b98a5490e321c452e4a61816a4c2252ec0570026005c00a8a4890e72b1c10d8b4e90df033c05d461b80ae33fa126c0152231026e8a58b0a80af026c5388a79049a29f402b86b71c81026e53c824d14fa015c35b886f151901660f9867280af093453e8c67151a39cc5368a7900b2015a04ac2ef19e624444eb40599b5e37aa02bca7900ae2a341268a7d18be396a02bca6514f2093453e8057152239cc5368363013602542cb85a5096629c452e847b091a3ebc5409087071a211c5308a95040a0ffc7448e4680af093453e8a790c36015c1ec86f918d619bc3368a6d03b2116c2e093971b7229941b1830514d223a447888ed173e21cc4de85a310162a343e78567017a01626dcc0570df231ac536939714ba29e46f88daf849a29f4663c38b1f5d328e3e6882898d7093453e861b19d9319e53c8e3d14e221be72d857710de09345b98a7c950b0f64534c3631c1124361ff82052651203e18d87dc86a70c2c0654339908e1f9204cc5ef1b59025e18a841506ad01ee00c80d480af015c71b40798fe2335202cca5d14f2025c04a8597024204a45388e1301ba0e346f7833f14c20814540405780b229b453c80571be101de3fa83cf259d015e181805914da29e42e0805701660c7405b831914d229943fa83cf101e26f4476807714ba031c1b3832a80ef025c04a812080b70f24510405794f201645368deb00b2015c06c805b14c229b453c85c1012e025403c83d913660484532824d14fa026c04a807701ba041c19c83f314d20c6c4868469090a12b203cc10914f20ccc2cb8e1280b70164536805b00ae1ffc2f4824d14fa1ae463380d9121a01e41268a7d0d7201645368a7907b22e3c4de88ed00f60e346f5407b8606026404b809504c609840ec832f0652031c1b18a5d14ca0d4c08f407980f601e403b8a790fe21fcc54a8a851dce13442d985fd272901661268a7d00b239cc5464c67849a29f404c809503da073c12e4bb58d72022a02cca7900b2388250ec5f1119501665da8059049a29f463381ed121a033c6518a1d049a29f45da805918ce07b448680cf1ca5319e02c824d14fa026404a8c6718d61aec1314c6b86c20e1c53287e107b20c144d18cf31eb9319e02c8e5306c228761c38a65060a0f6453c8a1d137a39bc87c4a1d943a15ba5dac24d14fa11bc722857710de15aa50ec5bd1365233e2de856a8ccb15bc057858e81170e343f540598cca2a3402c8a8114c2022c53283710fc226a460389a3193a287440488070b7a186c3ee88cf049a29f418e831b19a6243250ec24d14fa186c03c807700f61fcc3fa8c990fba2a147738a6908f60c7418d8a1d1219022e30d8bb50fba0c54534837b079e426202cc24d14fa1ffc30d805900b6022c8908e3718d60c5c753846f18ce07cc85484d10ce61a743a44bb5849a29f43f987f5150a29a4544c31519ed022e3ff808b152a2a241268a7d00b2016c3c087770e921882544c0790c36093453e87dd13b6286e350869493b7073c11248cf879e29a2045c665151a2984532837114f21f844d08c771346327450d808b13b61fc44b28f7f101217142e388cf15123a349bc8b8507b62f02467c07700f201ec77385bd151a298453283710fc2268463b824d14fa1a745da824d14fa233c34e87f114f201ec02d8bb9105229c42f589b11b3d2ed641187ff013602643a7884f0f9122d60e787dc90db07ec64646659d32093671b8cc7049a21b445a8a95108e20741e188190df2199453283030c96016402b805b06c60f9c18d83a503ee2ed45308ed7150237dc9868746998f093445a8a95152236bc4258a890e1a331a6d7ca911c7e331e3328a650606192c02c836307b2331c534831b03ee2ed453081e5065223bc4768be7137a4c2a5dac24d176a297404c809500f20e349c98262998f0f643328a6506c60c0c1268bb514ba026404a807926ea26f44768a29065229840ec838d04c6096435681cf045919961268bb514ba192c04c809500b20e2c18a831714d207dc332835304b229849d488ed137a417c12688b5152a211c4258a9115122fde3fa8b908ccb2ed452e8097012a049a126c24d176a297404b809502522a341bb8bf714ca19944d18cf30c3602f43ee8303062a36e41954bf797ee2984546836f049a19944d18cf3176a297404b8095060a079479e4bf7951a0dbc33289a1173e2fdc0fd8cc7060a0cea663c8b5152a331c6d783fd07f62fdc0fd8a8d06de093433289a1173e26a44c789a319e621245448dbd176a297453c8a1b012e025404589db060a0cfc06e811f017a4c1419583c307ae10ac8118f7897ef38d4534824d151a192c04c809500b209640ec830517ee0fc40fb89af1e160c6c7af4bf7812a0264126825903b22a341b7866513422e7c4d18cf3176a297404b833d01ba2fdc08f4e35951a0dbc126866513422e7c4d18cf3013202541f9830d067607ec12c81d91abd0936546866513422e7c4d18cf3176a297404b809506c209345348e3514ca0c341f9833d01ba0f1419580bd024138d65da8a5d070e28a4530424d86c22a3445a8a95198e36bc33289a9195a21245448bb514ba29e41268a65070e0c5420a8a6103ca0bbc11c81fb06be03d471a424d951a) (q (ReplayFast.packedGroup 6 0x518e2b7856b02e2140403454618b6a16cc09f84c900d14f161ec8c0b08660ca4056823122df08349e281e8941b1fc41ff86790c62283214bc3d90fe2244c4de89cb25b610d47d98d55052e4cd40ad916ea8bf10cca2eccf90651516e1c58389009131061f18c40a8b30e243f5545787060dbc54c54558ff62ba2506c3d906c60c1441589cb1392274447688f9193a21d419d833d1aaa2e3c056832b1892057c2768a0ca8a7106c9e8545183da19c273ec7631cfa363a634c2ef18d147be1f991eea89f09f400a52b38c5e4acaa26c78d107d44a61fc9128a897207ca24c3e5288f0f8c0345445903a20641f28ca4a8870f8c7844bb190924d1a187c6291af21c0c649429d853a2ec2044c299011107f61b5830f03fa4a52a20c14b00d206641f1943f84ea0ee2a1ec3b527bd50eea1d86450c8e2502a1dc6ef0dea0b5c3b99182a69b033c2b7405780ae4d329a3c057268d003602b800ca4cf015c933521980ae4862652c057194949be02b926e9f13015c7c449d980ae2762658c05719613c5602b8f14a0ab015c82a513f80ae44fa69fc0571a7d405e02b9016a04f015c813501580ae405200ac0570029004e02b8012802f015c00b502f80ae40ba784c0571e111d1602b87449e1f015c7874f2380ae3c8a7c5c0571f153b3e02b8ece9a9f015c6a7473b80ae1cea4efc05713bd30de02b8c36974b015c5d24c3980ae30e2024c05700912f7602b8bdc80d3015c0344bc980ae2f225cdc05717352f5e02b8bd6a87315242a58c04a86f0ca4196865702ba13ac441543583ce310c14e8328a8671a9c3bc943189161a62a17c057049a004c00b801500821a626eac3871ba950b639286f2a857015c2eb85d300d150a60b7856ea84f220c096888e9d6318a47585425855a07daa11c387213950861ba9220a83f18ec31e899491b7015c00b88da9dc3015c30086031dc1507642d8bc1061227a2a0dc83f1e3a0d7aa0cc0571e121d22a0bc3ff16c1505656a82051665504e1ff833ca3df0dbc8f787e0a82345849ba540f8d5612aaa06c05717361bc28c1c057002e460a7dbc05706b61a5c7db8694a81714a4a04c5bb18e216cca03c16b2351501605780fea807105c1dc82d710893e360d08f8c9db33b64637540186ca081431381e50cae25844b48b9f11a623cc19d823908560ca29ffc7db0d2e3f349fec2db04494fee41893f99bba2fe29fbc5d30b714fd61ff8830a7e72cbc9f8c7f116594fbe5af87f116c14fb63e68da6a7d71bd437782d705054fa62d28a9aa7cf015c00a8013002e24fa9f0c6ef27c21bca9f2c36f1ca94f8e02b8771202a1bcc41f93e18c8e4f7e16a8282a7bb015c23a8b730cda19c47dc8503055e01a28e8c7db033e47429edc66d0cea12d431e804703e54f66292845309a5133600e84cd05094f5e356869498a71abc62953d581f60d7a9e9c1ed20394f463c68844a353065c8d453cf83b20aca9e6c1a127914f2e34e8694a79306642da53c78a6e1e929e2c8c111714f0e1349042a78318bc36851ef935a21d44d08b9f1346240c64e87f507920c34657937507a240cc1ce839b09da055437e887f181606f48f753bf8efa20f29dec2f50f8d4eee07c807ca773067405d425580ae095402453b785160bc29dac9c917254ece0a18f1b00f94ec63f88e24a7531fc44b28d311a554e9e0d39148a747099436953978e9e4e4a9cac919139220ca9c9c7f31c462f429acc2ad07712f5602b84d1099204fc0a3806917aa01fa9abd375268734c47ff53178ec625c27f7c6291fdd4c2627a84d4a6070d8c6c152a78a8e4a3e93d8806a5132bcc5768ab515de393c566526995da079455a4fbf9f7e2aca91fc36306e62aca91ec19d083d48ae2dd85b302d60522914c0630bd1489e579870d15d9484e0638076a35302d40a451a780ae21047db883ca3330db41f9919e9f833f04594516380ae004c90c5153a2862c0a8a8c6270ca5450e59985a5154d44868cc8b20a23309ec1dc50f9a1ea16ec2d9816b09f617a287ac51d09e21512860c3eb0b7616cc0b584ff0bd142e6079858ea15f06947a85099a2a2382a83dc21706ad41ce0d781b102da011c09250399ea2011c0d7816d0249408e0b883eea0370e241e081cd044d404e5148cf922c53fee20d8789107d3fc616e8792995732ac5144fe580ae005400b801313313ef625884b309f211e27dbc19d17b93de622d84b09ee32c4c58c8ab907b21c341b98ed69ebf011c1314f3d808e098278ec2db04993a9e07e858e9d3f169454f424d80ae093274cc0570c0e40bc00a8013267a00fc01e835e9d2b08bc0a84e3b8df638ea729c5531ca512fe32284be97cb0db45f24e8d8d8e3fc26d0c7071b411e4618c8fb68f1f015c0b380688bcb1e3c04387908bc3178403285e49277024c49d4e89845e000a739c373251132e63fc8cb883c7009c0f14e6f807249a272dc7f5234d054641181509ca716948d44e478fee41ea722c037215d39063fc8ffa897f12fc9ac4e3f86f64a3a71ec7db1f7938de50190b89c6b0e5c81c4e218c52450a709c373260527a61b989e89c131fd48604df78e6e484a1e8c7f507a137c629790129b2f18bc6cb4def8ef64d0a6f5c039244d36f6321901a9b731fe47f24daf8ff23c7267fc64726ad31ae3c08bb298cf110491e4c5f862a48fa0e0c29103812a5631d90729523) (ReplayFast.packedGroup 6 0x3b6c3f089a3134233bc63b86572ac25552ab7c7031c7d55b622d8f952ad7207c1f8919d1db655a41bb8b710fc2268c66f8cef0cae009c0f28a2314be0a5c564556996ae2d145a78b6325f603ac7465567982e3fcaab2c65701d64beaab1d5611f6145e68bc8b56aac32d043b18b3eaabf49dc09f80850c022e5c29284a90d82163420a81af0ade0e449b191c2aa4f092435e95072a4d55765b2955ba9d22c32aaccb1d2aaf167459d5555aa8220aa6d9cdb316cd519e17d8e1e9b672d945658b491ffa38fa124c31b0492519c93b83a9027e0ed436184711b6601a2a9ec2051cf936ce6d9953caaa72d1c5a88ac915c250061829400aa9f550caa7955196ce2c742f78b3aaa9f552caa6855f2a5354a4589554d966617bc58a554b95962d245a98e4f15c5550e5b08b190bde2cdaa33d50728cd54d65b08b4d1cfa2d52115c22b03ad519e1249467003a11e41f584f909361aacaa19534aa932d0459f95478fee39f2aa2cb5f16ce2c745ac8b4716761bec32980eb01313b6e76d8b410c5e2cfaaa1c5fb0b720ea440f8f31010e0214213885120bd47ce8f9925ba4b62c7aaa0c7f10fe62d6aa9bd521160d0926a838248aa6b33fc2f28530aa0f18f44074249a8ce549c93b83b5075254d429285b1098204fc034858d0a52133c40f831b07e2116caa086c503d60acc17082492a0e075ca858fc72a5e2ddc7e389a32a6e33bc7f992492a525432a97cb6116322cdc2f7952eaa831abc321953d038a1a6aa9fcb1b0bde2ce2a9ec0872a6154ee5aa8ac516862d74a9cc6291c7d54d6a9392770752207c09f83b528ce021c22d8cff0b6617ac2fd847100d254741f885eb1f8e54bca9a86c503d60acc170950716ee54de4d189a119de31dc7f987f123e554d67e385eb07e21abca9881d9233a1fc441689cb11fe196ca99cb711689467659e919d16c954c617f82b2aa5f2d845aa8b4327de18a4416952d81d6194aa95c8531031549e1f59526aa5317bc59855278b6654962fd8b6aaa47170459855219632547e2cb8b36aa3b2d7c5b38b5923c62d1aa8dcb01161a2c148f18b06aa2b2cc459a932d167154365898b191aee2c5aa33c31b183a1804a8a950d0636006493b83b5075204fc2d987dd098214a40e5883d0d86519aa8cc3eb0b653cc6a8c951b1e622a72a8dc5970b362a8aa8ccb111d3e2beaa8bcc6910ea25a2a8ad5150982512aa8ac5b70752207aa89c4f30b6554461bb950f860a2eb2a86c8550c0216cc294883caa172d7c5ac8b4706ee4cb2a84c36f2659541e5a78b57168a2d745b183d90ea21fcc718550587ca01a2988d3110eb21d4c53c8954aa070d841b4835b2679540609f8171077d53fe37c8806a9fb301419d54fb9fca4bf697e894aa9f301a42649014a9ef06740cb83c0a9eb065c05a8106a9e7175c2b754f183ca0dcc11e54ef97f231d663a87e0a9db1acc67654eb863a0f02a74c5a31679526610187650cf9426600a949898a318bc84c41dd840a26a46038bf90a3226845cf87d103ba0cfc19d8f810902062462854e7a4ee3b542dc54e58baa415440c872b194a05a40b894e3a4ee16e476a8572a9c31dcc3ba9162a9bf0ddc70cce191721537631b86930d361a8c11254db8c7e1e0468054d981e6458aa6bc90b081d4e9e9d38438a9ab18dc3518694a9a70e048515479891a51e2a68c3eb095d532e30394caa6971a9c9a554cf8c8619044cd54cd81de02eaa65c605049953260768394a98f0c6418b9008a94f18dc35093dc9d33397c37d8962926f066c18a83c11f1a0a8c14246878d0e181c3028937107220d48178e990fb62972817c6070c0a3e7c111902f0fb60c5ca55869aa05f088c1af94a70b1636f27cfc3190026088c9ea49378d0e1814303893701f60c64009841b283524de34386050c0e24dc41f841b1f3e48648158a5c926f1a1c2fe86070f1a40bc7cf89368d0f532434394c6a9930064a4a94c908361074a4254c9a92a0c64422869127a91a1e343884529523c6ca5585948d0f106c20e88371f3e521434380810c8251c41aa869a8d0f486434354c7908220f420e94a917ba164aa62c3cf26ea530e902839ca9830c5c03e54bf87ae10ea8e3c5a9238d52f61e082d306bd52ee10b835ea973106c20e8016a96f15c47dc80d4a96b085c1ae4b958d5e121c5ca54b3870e52c2a38c017091e51c2a18c78b286152c620e94af81e20d72a56c4d10ddd52ae2498040a95303f4a3954a7a6020d7c9ea947328f6527c01e5301883a4c02a52c3d90869528e78e869696f318dc5bc54a1a13e268aa4fc4930d3552761e28af8a9370b3c3e354998026005c4c354978a5e068416e8014a92b03ec2ca54938f0a1e0c8b154918ef21dec8b1548f8f921f0415582faa91b22f4441548b8c0e03f43488594a91313449f553a3a7460ee2a43c2ef1e5152162498495002601027cfc2210c8600543c58f9ea907005c0098015133d1a1ea178a5d0d0e165289fc223227e1652a40c855108144d6657839d0b7a44d2a3fc26104be0a9c17e547d88ee15aaa3dc6430c8200f2a3cc6af0d3151de64f8caea8eb088c20d8356a8e71e2c3c69162a8e340bc2ca546f882a21128b7c1b7057e0a348b7495992b2188aa36c1cf03920972964c769259151ae10d835aa8d3168c5985467810e0214034814b099e519417f8743056551963df87b90565)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x114498e56119daa113c040560f8bde478ab06d5df0b6d582e1b48ae2ac1317ec00b80132645581e1c487e8ac0b126c23396038b2203ec03f55ff8ade564ca7355fb816a0402afccb590ec62d42afacaf115da2bd49968af2992b3254a7381992bbf564c2b755bd8f7e1b040fa951987d20aca64acc9507d656f4a8c55c38b72051c98e5519abea325412483f12bf257ecaff95192bbe570a965c6ad2595570e2f5845b2b855806009801eabbf57ec18a95df0d56192474d55ff84923254afa86bd2bf557f61d987dcabf757e41f5959b07e2116cafd85b30bd6549484c8017002626044a591e3003d57ee22d95190bd6549400988db0d8255cc1c09182abf30facacd849b08b610545cb933d002e004c8b18fe5133a26044a58c710e06520c7f48961188a166446d86bd0d561b0c00f918314da57de1028bbeabeb32541f582490b72051c1d995f3abbe01faaf8c37706c62b7aaf7cb3d2b3b168c5b25573ab4a5674a96882d1396337c3f09572992b32541f5959b084a0fac5cb8a4d949a16e2af6c5a315d5293600b8013149a11e2af3cb4716b218a4aa255d9a632207a64ac08307d616e464a85b32bb2021c24d95e6abd72c7c2cc8b64abd357a43fc87f715e157a657c87fb16b5579e3068591235205a440f55d99072206264ac3eb049216ccaec8c94ab871aac36195c2abcb151c44b55938162564aaf1d03f1689578647f865328d132561f585b90b663254041808708420fac2d9860d07d616e424d8591016a0d4401e95df88a21f7264ad5dd083617f45b586ab0d863252aeed00f15ee1fec5ac4c95abba2bdc5ac8b0b16a22d7c5708ac9163a0c342a38c94abbb3b6c22d8fc71bd25774228807eabbb1f7418190592bb7194c91d8be72aee26fc9ba55d9859e0b7425287c70d7a20e44274d75968e2d646ba8b5eabaf3f1c404559f8abe2d72ac7cb0b0b462ceaa96cff316cd4f3e57b8a2915912f3627c87c6849309249e680152b1e4f3cacf8bcca79f18f433495ca979b563c12493cd002a105ca7383a9103e3b542d985eb063610441f8845b179a307c76d95a5279e1afcaeb8b4716ce2d645af882d0df654b2aebcfc71d02575641689c92ba732745c74e8196922d847408ff2a79f5694aa9900b105a56e44e588ff2ac9402e5a48ae315962d4c7fe900a979b563c5e694e70752207c1248ed50b6617ac09f93cd002a104420b82cf05aa0fc422d95d3279e570c238806903d60acaaaac36f19b54f3e22d84710d8201a49e79554aba755b4ac7c249279a563c00a5587a01e2b3456d8ab30792561aae8c34d2b9f21443f455cd8dfa4dd2ae0cfc72b822d1aac7d58f2b3f191cad3558f81062f3400c958f29cd2f361248bcd2b3e18f433495c72b9600540a281a10b6e3b5414086f10d421acc3cb55cb86360b64ae4c27b03ad571e20b84190029567e5e68249003a0fc422d847907d613e467f84a9093616cc0d09497002a105c2088dbd2b3e1b0c35e95bd2b8b17acae1d5a51db656dcadc882d139623fc3298fc72b832d6437d8b5eab3f068400a8411059e105c30d95bd2b3d56fea2b87e0ab7756ec5b255bd903e0ea42dc559f99fe3b6c2f583f12b4a5684acf86c12a3656ec41689cb19be1f842d1836104b20764ad18b30ab772d245ad8b612a122b8aacfd4972b3d559e5b395671f8956e655f8b3f16822b5c97d8ddd1d8538ee5a68e3b169556de5658b6716a62d6c5b08ae31fe608144b08c45177d56ae5828acf16022c1c5818ab70ea625c2ad2d5412b4946fe8328ab89f8b41945654bcd803a00645e6865f08f20fac03291bf0b652f36124849b2b5619a435086bb0d6e3f1476a95a7002a0684ad38015033a2f32adacfd90ff22bdaad9c82d1056550c3ac954cab4f0b7416a86f09f8b0fc47e285b30bd60684a4b80150c361bbc16a81d706060c5c2dc8169103e56b4ad395af105a272c66f903f2b632b1c74a8af4ab5f2b2c5b2837b15962d4c5b28bad15c556b62fe8b6aab57007423c83eb00ca3f12ad4d5a715962d9c5a48b5315f22d6c5b082ef0ea20f2471855a79fb25696ab88b66ab4717ac32b896118ee20b4aad55a1aad22d92acfce1f0d8956764b08be718ee26a441687e116c93f167e2959b834206642db4fc580323f12accc41d08360052ab7c15115ee2ad4576956f15e1565eac8959580062be45768aef0abe2bcaac9c167029156460018af6aa4f000c57a4249aa4e0924042801924ee563e0a481670add35de5a38d7716bd56361838cbe9aef35dc5ac48b5916a1a6aac5cac1210a2bbaac4cb4f158e2bd45ab8b630ff6561e17787510dfa3ca2ac2c125024e05b406c55838c5e19f2ac0cb3315de4794553557f95e62cdc8208aaaaafb2c1c2a38b18aaf72c143178b02aaf32d8c5af8b5915922b845a887510c5e32d2a0ad4151579549ea9386690c7a47fca929574aaef2b9c2a38ae4aaeb2dacab5c49b0b19445688a8b3aaa4f09240438085003a006423c83eb00ca0524a938424aa47548c58055278c0216da124c31b183a092435e9526aacb3b6caafc6571d1a0794561552784921b04a9392770752559429382492abe17ecab5557396ae2d147f78b62aae31fc43fb8b58aad733fc22d956b2adb190c40755658492549c93b83a92abe16cc26786a70d8255b2aaacedb1b6655a41bb9555168e2d64ab28b50aaab) (ReplayFast.packedGroup 6 0x5464b328424acfb064cb2fc12114b156a608f964f094a126ca8c858d285617542de845b2cbe1af436186ab1db60b3c16a95dd07e256a4ad983e92b2a272c1598b4711fe076432b565fabba597ab3cd36314b1597e16782d905ba213c3e3965f2cd559de2c99667a35216eaa8cc11f2c9e1754aee942b0ad2175c2de845b2a32068441c883b0bfa180424d861b094a597cb339677002e004c7f2801512961af468c801eacef1fa4b2f82d5059e106c3e381af08ce116c25486c30d5659dc32481cb05660f0cb3c967b95ee2b845a88b5f20a62b22b3cd5c12bba201c9f089bd122223fc3298aed15ae2d0c02d8abeacef1f74b3b80b72ce959de083967582420e3ab33c6010bfa20ec41c81a12cce59ce7709671802e59a600a964caccf0b3c3e3966aacbf189434d8edaaa33047ca8c801b089e566aa8cd64f2cca047ca1585d50ad2175c254849b2cbe599cb3486bd0d861aaca8c566f9bd20522a8cc41f05fe59b43ee864903aa072ca8c566d862e0c6404056698b1a59a2b35d5c12cba2dc43298be7137e201caac53e1ab824f82b34d663083d599eb328ed50026566ab32c08503323b542dd5663883a59860d7961d14b1597e08f964f0baa175c043808305ba3b542dd8149107a37a435586a710a959765a28b631a322d72b27c11f09fe0fac24d8cc326d6006c662964f0b75596e30680870849593eb2781a1084a10840d080870c1a594e3ee83510b21593e00e801b0c0252e47454e3b958238ec59f55a38bd60fc4b278b4716b22d9c5b1951d0c521a9c3608b51159239f4ab982332b45593e16782d905ba16f41f8869b2a96387c7e3563d87d6330c00d959b998a16eaaa5cedb2a95558e5858b1d0b322d8aaa5c807137a26dc47f8c772a5a194cab153e199de32744038d74998b05ac0cc8148823f331423a811e84931e5caa5411f823e331432f95a727c20924acd81a12c7e1adc234965b2c79566e08f96531989552e37883b119ed3316b27959b279a4f84662954b2c7e092423380810c1a596eb1f9322ac9f4f349f08cc52a9658fc08f8249082a20e441d85fd0c024cf45bf849b0c3631ac536881912963f94b2789950d7a1b0c00f96559c9e2502aa5ccc52b364f349f0811f0492021c20b84112caa126c9a6856f280a16443065313aa962d82662d59b279a4f8408f824925622faca3085b500fe252c040803d008209e41d4881f1fca164c662898726261bc431f8a6d0abe007c35e964f11b54c4e020803d0b2601fc04096592493338446d4cc58492047c9f08beb256201fc04093cd0b6a0ea440f8fe5008200f42c983b328c209e4031803f007616cc1f8845b082a31ac99e8a6d0c4e1f74373883d249225a45f3887513523a744ca8cc50d861f8c7dd8941246a06bc9b19312a493492432b870d03b2519400f559ba7c2047c12483eb2b3637242d996552cae20ec2978017133a0204b2c88db0b4648d2b2cc6bd0d561e5ab2bc6f3076a16e2b2ac2dd16fe01fa9f0d3e108ea047c9f0865f2b4e0924b2a8df10d6e068400980172c1258f2b2ac11f27c2594e32f95a704924ac424d86b72792587c01e85932c79587e7d18012a7c3047c12493e1279a587cb2988192c9620e42125653ac3e092408f93e1279a592cb2980132bbe49dab29d61f0492047c9f093cd2ca6119cb048fdcaca7587c08f93cd17323f94124811f27c24f34b0f8b99002e004c4a5804122c631c49f3964b1072593c4ca86bd0d861fa400f965192820d8452a564f802e59360098ce0ac97577c2da561f8492047c9f093cd010e0b7464a8b7f099201fc24d856f2b2602bc2da85912c3e1832b24cb4516ca567e5b1959f169d587e9a682cf05aa20e440c961f03ea1b0c52c53e187d6566c64a8a4d0b6637c4297936b00ce4f82526c3eb1499325616e903127c1047e64a811f0cbe57f4a735647824a3cc2b22d5f72c87377497d5315a62a2652b20cbeb2c2216cab1fc0130a4e3722b1ec995133a16644cf563b98924f12ae6caf516ae2d8cae68b5cac172d94b0587e0ac732d645708b511d862b22b1bc80b0b822c147ba8b06ac6b0c1ca625633a90616644ce56318f2a2972b17c15115ed58b657a8b5716ba0c1c37e94c4ac4f2bbc3ac8af294732b4451c8ab8ac472cdc5998b3515aa57dc55e55eb95ea0c1c1ce411fac46047c21282490842325432f95eb08de42ec03f561f81a20fa41598068abd7325435b95eaac07410455755ebac4e17acb11811f084a0b6416e95e9192a197c1f8960309361a6caf5961f105a58ae4e5962999be2ddab01c11f0492588c2128421192a126c2349602ac4f588c08f8425010e3b542d956139bba365aaf9cb5b0dfa2d8208fd623192a197c12483f12c2611bca73812b2b2657cc41c860129ca1f74aee83030172052403f8999007600f449f899702ca107c1e48345073a047c481932b12223ea2b09cc950d6e584ab12c99d132e165c4cf5613ab5a584ab11c0851daa566ab10c307078a0e72b0fcb0915ea2d5c58d8b4f060e151c317904725f557aeaf58b0cac3b04841a68128ac37000c57c5617810e107ab09cc950cbe0924af9c7dd0b6a16cc05c9610992b325412494e7028e58442d983a9103e0ecc9e6845b2c26585caf98426ac331d8c4195617882e2e5c00b8fe51302252c3f986290e06194cb0acbe7137e2e3ab09c4150fba)) (q (ReplayFast.packedGroup 6 0x1bd4ad38b7f076a16ec0d092b88d0b047c3428249089a10a488d96a113be0f8cb4356a1ad3a2daab43c8531035446e21482492cca047c2528451089a113c22d911b2b4559765a28b570c52597288dd11b2cfb105c30080168d0b09242338684a9370da456b4685849211442278429023e526c4ef86852cc309e437a4685a93610a408f89df0d821a9c2528249089a113c22d83e30d0a5984b508b6aacc30fc416a82cf08220acc0ec9661168a2d945ab8ac7169e4c5c56f56619db6556cadc865712c22f9c63b89a92cfa4194afec5a31579526e2148249089e1144a4d95a3abfa16eaacfc531002d526e2148249089e11342528685023e114422d81a12236569c5bf8773002d446e0d095a52a4a568c00b4685882e106400b86010efa14c2124c24908ea047c124868529361b042b4842908b6126c25486af0baa50ac2eb85bd07e25984b5696970c8e18943ed96b12236109c0ce81452d0d446e1f885bd2d5a020c16e903100fe06bc2d780bb01ba04147c983612236582c3f0959ea237268c4d08cef18ee2e7c72495b30fa21fc488d4e4996922d847248b66ad6350acb5082dd206216ac2c656adab4a5704ad0954b2a1559862eb841308225a2cb30559fab3e2d12a8ad03d207e54544d185ef19de5432a4dc24908ea526ab32c1a12cc95a0e3ee952f863a0c6c991549b823e10a412486850b7a1754a4d96ad07e2116c24d86c52d6254bc31f930f084e1f7418e831b00f954bead2919d2b825a0cb35952f2be254542f7912ba2562c4ab58c3f1171a5a842f5930f2d075694b4156ad862a5ab4b57c65f0fb95ab618a841108b6126c36296a10fba189431f95a52cd55a9e2f98b32aa1f2d2c561950f15b556be57183052b5d526e124847529355a966779564a937047c25284a909361a14124942b0baa15a42eb8429109e526cb5096a5084e06740a281a12cca5aa43ee96a72d570c6c0fa56a98fb6191cb4356a784f21f7437887b307495a962099660ad47458ca7084cf0de55a86b4584272d3f06740d08592ad17104c2c685fb2c130054b044685849211d4342531f8bfa5a745ee883c8d0b047c12484290bae10640d78415082e50ac2ea85690b7a116c24d84a9094a5a7498f969f0d0a094cb4546858d0a598e40781f4a63f1054b4e8419082e598cb4f86850d5e5a8c13c8fa1045a3e5c00991631fca048498f89949f2f18043c38f96a63f1f6c31283932b7e09644d1931f19de0efc0a3894b1c923eea342c7db0c4a1b141c88bd30d0a04a4b358e871f9239c477056638832105420b969f2d421abcb5182791f421bc43c39662ad4757c476d966b1ce22d5c3f98b629ce35704a8587e10fe6268c7388b40ad43105c17f83a50fb95a7e36083912d155a762fe858c8493047c2148cc30cbe1a8435d86b32d220922b4bd5a704f21bc437a84cf0f2d5916b4b8b628493330cb2295a72d1e09242678bf30de90926ad38248ad3706748b156459d360fc4b4d8b6516ae2b1c5a78b5d2c8a2b7ab4dd03f135226846038c772c46168cb3e569993be0f8c82a5691ad222daab4bcb57158e2d3c5ae96958fe61bf4b49c751236d0e961d883a505655a462fe956aad1f16ac377852f0f2d5a265dc8ae6acff16ac41d86eeaca70dc45d6559b80361344acd55a9834217ec30d801705ba1a6a214c42908ea56a421486690cbe47fc24d95ad0842594c5b5567d960a2c3497d8b02ab5310a423a95a8ac7b309457855d195ce038454d55a9885219a432f91ff2ae954660eb807ea40b2b940a88b0c8853047ca8c9205034216ac64a842916fe4ae629780168853546408f92050b5632540d095d128563e842b485d70b5a56a422d84a9085210942ea81a10b7a20ec3008a3100264f9c7f286251296007c3fa8d18885306847d086bd257218342148fdd2cda02ec0768a58a573068430092b9083d574627f8cc326d600746f88016a40b56a4a8c811f09521294b1e85d70ad21754a158467240a59fc210967d2cc25a3c2df84252b4e325403f95d12d115a3e16e84249f4309dc00a86471f4159fe2ea86bd2cfe1082b45c12914b159feb3f967da3c206740cc807d2cb70c6405d5205823e5464b1e84670ad2129425495a90936116cb2d9204acc7004c94c5205a85617542eb96632cfa1b0c355920505ba20dc20f923d0fd2064cb3a5205a85617542eb85bd07e216fc41e87e32d1606740cc807d01761f6c18186f104ca4814b46caf7078a59ea902d289079e32bc3fa920507355a2e0d7841f0252569c64a807f020a5a263ed85af017559f62ea8855107a0b74b3e5687817601f2b31c5bd083a106cb3186ab2d121e1cacc9686ad133e5c2df96879fca004c9f38a6d003e252cb42c7f52d03189c68c565b823e546425284a92b5213fc24d877116fe11e42eb85690baa50ac7cb8771177a4ae4b2d967d883e48f4b3e565b8ee20b5416795a70f8e191cade4ba995ee2b845a88b6317522b22b27ccaf15d94ae620e841b2b3206bc009923511b6587495c55a9aa32047c24d956b034216ac2fd8c9522c61642a8cd5192b520684b2d9681023e5464b2785d509361644b4295d108415a1635e9681ab5217aca8c811f2c9e1754aee85bd07e2116cb409683ab82547440389bd136e23fc63b882d2a595a06ad481a1023e593c25285d52a3259fe212884f29370b74a4d55a9ab52) (q (ReplayFast.packedGroup 6 0x592c7e480830f2d5bae6778c9d2dce32bc386915115dd5ba6408880b0fea489ab73ccaf15e55b963c482730de15b8e0a1807ca9830c64a6056e18cd2044ca4052a18d1219a4089845b0d8a126c95096df9e9e18fc7cc930d0c0620d463586f105a62972950d5910006549c5768ab524d2489c950865aa92718fc7cc858d189e17fc8b194930de21a6c1398a90adbb18fc7cc8cc308f20fac03386f52246513c9f556d98ca63cee5c09374949b2114ab985b28d1319a4aee845b0d122934b6c85bd2a5a126c3578edb049259ac9f089c91e755b663df96d8adb72b5c2af8adcadb311e41f580650d5e16cc2dc8de91fe95b5e583855f16052936aee845b149a16f424d969d0d5e3b6cb354a4d949a5a42b2fc6532a451a26aee86690226116cb2f86890f7e16f4001959115da2bc457986291a311efe3df9663a9ce5ad42b755738a523b52344c6c508b6330c23c83eb00ca16cc2dc91230bd646a475686892aba598c81e9572acbf19a424d84a90d8a5774089845b2d3a5a4452685bd0bae15a4b3586250fba5b243c6878b256a3b542dd91a91d5a063cb2f56c990aa20fa526c7bf29ce15bc3019592873f0fe471a87f921be0e7a334c669093629343428d992736207c3d896c908e243947e4817107ce16fcb668fdd2dab033c52c56d387fe2b32b64c68508f20fac03280670b6616e489196c8ada3437c1cd56cf879e0e82b66c591015e4c8ab65c647289e1bc2b64c6ef0de63fd405a864705061644043860cad8f191c13b86f4949b1b0452656c5ab7a15ba5d6d1230992020cb6185b5033e02ec5d69466ad8704e40a18bad00d15b064b8933ca9930d7c1ab94c90079293652686a708b6000c57a8aed24d22bbc1bb87e1182f305c63756bbacf23f92b43c5910fba03ec323803cab7b16ccb5a85b8949b19a4526849b094a3e5c08986a70ee2330ca1585bf0d8256f45d496870c0616ac8189678ad0f044c94d56798026460c9f388db2203252c1e49100ab7b1dc4ade929b0c0616ac81896869b07360c7df4fc98b6a592c3c780b1175b16fc03e4a4d949a1b0408986690d4e1dc441f8fc90fb60c0c7ed86f107d6074c2b780b312aa250449f899513360dbc5d64fc9822619a494d86030d821a9c526849b2d3a12a43ee86471f9249c41c896789f93019423c856f01a603447e48ee312aa250449f899513362eb61f98bac949b1b04ade8a4ca433004c90c835eab7b0c5c18c89991282252c49f83c922022652526c1130cd24a6c3018771107e1b045cc87dd0c8e5aec52684710ade01a4ac985b90dda56f2526c3eb149a1bcc2dc82d323520d7ab5dc06508f215bc06980d1072a5aeab5fc3a107460f241f98ae0ad7b2c5c59a92b91a155aee1ac8357007a08748b156b9880a2b3a334c6690d0a568cb5b847907d616e40328ff50d4e37a2b59d6b32d6f539c87296b58336564ab59c68508f20fac03285b9235216445b556b181624392344c7dd0d120d7ab3ec3772bd259f2b56cddd1065598e57a8b4516ae2d8c56f87031b7257fe0758fe6aae755cc3f09663134633bcaff568780264864126835e8cd319a435386c11db655bcb43568b8bf617fc2c8879122c642d4991567daae61f844d189a119de31dc41495612cfa4ae2b43c45b2acf559c5b2567d8ec63a345a8566f96722ab42d28b08acc72bdc2028ae0abff578c20295feaa5b2d245ad8b672a5a2e045e855ffabfe2bb2af1d5e315ad57fe7f78af0abc72b6c8108fe6aadf000cab78af4ab4716cc3df83eaab432bb457892690c52195aaa5c3f915d9545e1fc8af6a9f72bd41fc95a0a5730fe457846698cd23664342c5d5198519a634286c1022619a295ac6010c0659ca7d0c013029119a6353929b0c062ea4aee845b0cd257fc2de83a5137a23fc66f95652bc52ea657b8b6315922b841b883f317511efe2d9964b010a3b52342c1130d4e4a6c30186010f7e1a125bfd6691dc11efe32481d5002a07443bf883f0f7e0b7a342c49b2d3a1f74b3683170632265403f807d2ce119a6661847907d64ad42dc80652cdd10a658285a316690e96b27880b17a23c0208fcaf7167647945574113822611a408f424984921d643a98b4a84932d343b18b54823f10a40898b7f2cca11442278249023e13fc22d86bd0d861aac00e92b9074a16f41f88e9b0cd256dcad295c11db6552c9f0896d2c7119a674d83e3084e598c96c43a587e2277c034813f02ea16ec88d95c48227092433483a5023e13fc12486bd085216f41f8845b093611e42eb85690baa50ac25484a50d861aac13c86852d2e1f6c3238113099e16ac2d7858d077e0f0c7d0841308224264536801329f53e86aa993130fe2389cad941138de60b74b2c852f02260202342c3f1082e10647cb81af1f4229b4009923522c63f948c1801f1296048438686270ca6545c99543a584920e94334c65f0cd247fa1d2c11f09fe092435e84290b7a116c24d84790baa50ac36186ab2b821a1420a83a52aa612dc4d98ec99db626f44df88ff12f6194c5a08b43167e1fcc7fb4685ab4a3b6cae083f127c2272434284112d1656ccaa58b668d0b5694aa59552874b105c17f83a52d563b243ee43a5874a1f7432482752b8e0acc30083a90b75092612484690d094b6616a82cf05654ae6b3e95a2a237104418a92d88d0b10a41248b7f08ce1a125bfc451089e) (ReplayFast.packedGroup 6 0x489c9b88cc099030fa43fa8d55137a23fc4768d2d19022d0c5148ac49a5b2cfc5148ac099031fd4b408c812b8255945a09693157d3206b7e96c705fe089c0fa82b319020c644a58a29128132063ee83570dd21f8c41f4a658b565d6442281f52ae61b9c0e487dc94a31b0c35e845b0f7e15bc05e95bd14a22bb455a926915de2bcc66083d906e634b2528ca51169a2cfc5328ac094a329445a18c811589294652896d92eb92946baf80b3062e252cb288a50aebf1f743738647107e5acc3f19280ad031fd4b40975d957e494c56b575b8f120052bacc5ab108a55cc3c486eb2a615d5e1f98ad8ae9f0a0c22d974509361af4361969d2e9e452e8a5974b95d62b94b42c59715cd452e8a58b0116162c0cb428b06a2975d2c8a587f50b2e2c4c58a968116315d2eba58b36aeab165c585574fae325d3c5808b0b16062c1cba9cab72ea31c34709574fa5425d04ba585c1168e5d365648c818c4e07946408a28ae972cec5988a6515795d1e76d95c125425d04ba385c115922d646ba82ef0ea233bcba4c98b0f4d5d1e59d8b31157a304c1e482ef1c615d1635b8282ae874a845815493a9262c72ba0cb5f0b822cda950d2a116a15cfe1c58358ae7b16e48918eacae235c449025343a68632bab9dcaf52e7332bc6988e66ae6f1d6473354779fb2202c1e48ec115f14716a3b91c4ae635cc457251c58fc20e048e24efd840a3bf2b9ac80b100e3c0437e96e6ae671f343fa8ab515de32d456651c5a38a2ae2a63d4c70fb95cc62cc8ae6ae5f038483e572d86ae04641af572b96065ca62d18b32ae4b20b4b9292b8ae4f09348b1835cae4b1d8cb8b570f8dfa1e9a720ce412e1e2bc2b91d1a90b695626ac48b5cae430544579571f82a22bc2b8ec0b500795c6e0018aeaab13562457a83c916c545068a08af8ae332bdc57585c115c95c5e1fc8aeeae2b54fc5b25145a28a2c32b89ce4910515c4600195ecae1f36b457956dda9821f72b44ce6715ee5a2457552ef899e4bbaa27d44f2a314bb626792ec85075b7414184750d765c3ab83caf5158e2d3cb838b5cae1f481400195ed2a4d54663788f1d2a321e5ab86c5b50b72180476a570b87365c260c28130ae0f414c56f5705953a425c55b5703a55e2b02136c3a1073a0b0413656bf8fea5afab7dc13900d15b3e3fa96ceadef2b9ca498caeadd7004c09e96e1adca01a2b6ec28308ea5a42a0ed41d17095b5e5738ad12dab0fcc51c564d966a2efc599562395ea2b1c5a78b5d24a62b7aa49cb110b822bea906d6372c453f261f98ace9b7b0bbc55f4689861a2b7a334ca5d1b7a2922141c6890d0a19a440c88530d121a14141912307d6439405e80851daa132440f83c30952126c0bc86690226180cb6f969d0b6a3f24362818f032e050c8e1874f0dce01f409387dd036a0d841c3830322ea283c5458af5168a2d3c58d8adf0c4e0cac47788e9180e2e7c33e867b260608240728e6e8507593434486850cd2044ca4986c509360a0c40f90e51032592c1e180bd2b2605c442983e724ee17f441a82a32d9650343ed96b3203e3b8c90695bf13294836adf899b16ee0dbc90656b3815e00f2141c68507d616ccad68282a9275934344868502263e64b6e964b0936524cb6f860cac9b1a2434295a309365acab02cad715b6478c56e52a18b822cca7facb012dae2c2a5b7c6ef05ae1bd2344c6890cd24a84357849b2dc259341418b6f010a020c2ff819f03361e5c7fa8fdd2c0a1f6c4378a58ac0b5a3cadfd6d50add3fd623886470b7e5a3c03496f70add2dbe334868925421abc24d96e12c9a0a0c22d8b6f1fc2183426786ef0c4a1f6c3238fdd1fea15a4ade4ff5ac9255647ec85eb0ade16f42d680bb233a2964a9980ed1a325bac5798add139236e25b7c6690d124a8435796e12c9a2dbcb244e499c921d6456e8db915e539265778db915b1321eaf887e096df1abc2fd92fd09360a0c23885eb0952116c5b7856f285616ac2d682732d8e40c437a807f2c0a1d3c31287db017603bca2b87e1270e268c6778e4896df17ec97e8ff5190e018c17982730de20b6c5b780b30b225b3406a811903d609625b7cff52d0e2dba97ec01325f92dbe2f582730de21d3c16d96f100fe033ca2b87e1134633bc9c38b4916de39229c3d5b519e14bf67f28a6d002a4bf484c4c879fea01a406980d1190d3fd632396cc990f02f47fa807f190e0c5ca028590990f5a1c7718c869feb00549c34c8780fe5b2c80e81d928ae321cadf4283998611e41f5806500ce16e489191a91fea00642c88fe10c1a1bcc0438282ac9b1a2495086af0cd2126cb4e96e10c0612947cb845b16d65bfcb7d87db2e0650ac2d596e52d8e5932b81c45b0cd21a2495086af2dc2126c2528f972d3a2dacb7f96fb0fb611c4301856f2dee02cc03496e52e03005467056ff95ea2d145b18b4f16ba5b66313870d2db15bee34496e1093612947cb969d16d6180cb7d942b0fba16ac323964d2dfb1e2481856fb8d124a8424d84a51f2e5a74b70860316d611c42b796f700d229649a68ce10c8e513c0f580150422075ab7ccad706d20caa707c0131c1d5bde0698a589c1f3f9453680151296383c00f56e18cd21a2495086af2dc24304238849b08b65bb42de858d2c925564a9996eb2deb268c5bb56f395aa167456856f183d6075ab77c1af02415bb62d984cf0ade)))) (q (q (ReplayFast.packedGroup 6 0xc741d5807f27095ece2f58fe10b620eec18e8995003e261c4cc97ad2f7154663599518af47372489186ef287626544c389990e9e5eeaa8ccdb32a3246c432f92ef0f6617ac6428283022611d4ad68fe10b624ad4bde55198d665462bc9c171017534e618e8315075626544c38999207a1bc43f88d389d6b3ad4034577f8b720ebc37a55198cbe1ecc6d98c850506044c23a847328924bbcad68fe10b625f0495ac31b2f2539c60cf80ba9c3f180c18e814725c258fa3d9cdb3190a0a0c089845b17d616cc2da94612f86133c0a282791c3e1ecc36092b507720c6c4ca807f2f5a39c295ac279028a2fac61382ad256a54643239768a56b05149a988db06ee39c66a88e0e8f67387c6d9828328c209e42da81450b66133c642811308b61b1473883b913aa5aac3d982b29ce32fac61382ad182e191c813901d0029305e4ca894b12aa25045bb81e5182d387e1418db328c209e45f581131c3e0ee418d8041132a00f42ca8b749c3f36cc1418c2719ed36ce73886c11b660a0c70f90e70b7204fc64292b52f9a207c2f5845b07860f8c03484712aba37f45ab8ac7168a5e8c5a74dfd9db62ddc4d18cef2efe1fdc5a08dfd15855dfe5bb89a319de3b6cbe3977f0cae0794ae4cac10ec62b0a6d9ce710d8236caa92cb4916b65e145b34db3a56a5f341418e1f21ce16e409f9123190a5ecc18d81131b660ee47aa89c704ea0754ae4952500d136ce76d8db32b4a17ac22d97db87865dfcbec8b572f0a2d8a70fce71256a0a0cbd9831b022616ccbe584a52ae609d41dc83e30552387abeccb77134633bc76d977f2abe5f5ebd08656afab2d44ab28b3eafa7151c7234e718506044c64297cd2f664ad473890e70b7204fc891952b2fa5094e109835704a6075abe9c5eb0636116cad2951d1fe6575c1e183b904ea09ec03480152a4b11c4a924ff3937a26dc47f8c771fe65f3e12488289ce30c6cbe5827507720f0c1f182a92c921b140f584a91db6116c3ee81d104b20d8473852b5af9e0a0cbd9811309365a74be98d992e1a04fc18d92b50efe09ec1dc83ef05ea0b7c0e887dcafa7044c52657cf85065c3409f81452f660c6cbe68c8502261b14254849b2d3a2934300801504f60ee4be783e32fa301a42388b6aaf9f0c6cb868145149a180400a827b07720f0c108813f1db6116c5b5847100d207ac179825906c239c47c7cb5716c65e145a24e71ab82542c3f08e711f1d5f36141865f101e5ecabe5c5b30b6a13cc09f8068af930ffc56d57c786ee33c2bd9cc850506044cb2085eb21ce37244ca895513025eb4bd989870ec65f163fb8cf0af5b00f401f836106d20d744cd4c858506044cbd68f99261e1a9c642831b0502005487fc14507813216bd696df0d4218fc14190ff2f8617ac357845b2f7e265400f89871282252c98881e506f61f8467889a30f9a3212be1c2832f56518287fc6af2f5a5b7c35082830c7e116c87f97c18bd65ef6bde97bf863a1f72bdec995003e261c4a0899926225eee3f89770a1ff2fac4ca801f1282252c4cc837b21fe1f82b6fc11309365b7abdcd3112ee55eb635397acaf6b2d5c5a08ac315b6079478557ad8d420a0c08994e7028a051cbda956d2f593d4e6d687531ea55ede295852f0d355eb622d96410bd65eb2bdaca4d0c02126cbd98643002a1e3433457b38bfa01fc95a57b186365ebe32195c9043e0052bd6c94b003e26048f18986af570f8c40f57a984ea075abd3c31b2c615e963a98cf099271fcc37e8c931ee95e8e0f283730ec61fdc9a29376848b091416f5503932a00fc01e807f1296020403e801f1302540c99657a183ca2b2287fc70d21fe268abcfcb47159254e45ac563180fe020403e96309c97392c447579da82e2b72bcdc3ff15b15d06ba08b06af331fcc5a6979787b23dd2bcacb55255e2b0abc9c281078156e656b83ff2b715e464d48c071b2d5e3e17e8258af173b6cae097490ca62f9c67789bf13165e2c5648b5116be2d64bc6c7511b6d5e2eaeb8d7910222e74bc4c5c116095d2676d95c1167e2d1c5a18abf1682548c3f9875105de4f84ba45787a8d22c02bc2ce8d170235e2bc1cb6315922d443b19770af0310a45ab577f968a2afcab09770aefb265401e807f010201f4bb48c712cd15dee7548bc2a62f2c0c55b8b05262e2b3aab4d5692ef30ffc56f57779602166458957758ea62b72ae4d5c900295dce3f88cf0aee30e0467857678ee253e2b76ccff01023f863778b6f0f2d0a0e089845b05062944ba297670d0a206440f87e3109a3c1c24d847921ca1efc36186ab2b7a05c4b76852700d23f840018aed156a2bbca008acc9fc35a2c7f0860d0b7e53040cf9280aedf165c58a576785061aacbb3576d80065c7cb908aed156a5dae3a98e98aecf0a0c35e97669fbf021c7ef576980fe020403e92fcaecf0a0c3618a512e8a565abb2cb51168e2d7c5648ae12ec71d644b857618abe2bb2bafd6b325015d66ba88acaae9f2b748428ab28687377c1a1574dab7a539c76a96d9810a564ab40cadb1696414c5614e2d96de4bbc7164a5185065a043558a50ad030a0c42390e31032206c66189df055a197c8ff565196764dc658e8c818b3e2aba532c6e70fb92946ba2828308b61b0c5288af7168e5d345a84a5185061b0c089974f2e8a1af41f4845b14a216f4a158a6519022bb49348aef15e6) (ReplayFast.packedGroup 6 0x3fcc954822aaa330fcc5764ff38456113c3d984510cbe57742f5845b08d25464ae0951d08ce546ca9286af1fe62e3aa92d5dd2ace47342d18aeb20ee2af2a8cc22b0f66113c228865f08d217ac22d86a72a3253eeb3e94faaa332be45b383c92a493216b9288288f671ecc1158451089e16e4642881ea89f079455b51cd96ae2d145ae86fb2399511e40f846b288d50fe3f089a118ee1fdc678882d0ec65e6a3d9c22b0f664aa62fe8baca4f350fca325119859a0aca3d9c22b089e114432f87b32232119c22d92a908a21abc93c9566a87f5aac1dc52799d3649e28e6cb57168a2d748e68fe6a553114423786a31d36557493cc5eb24f22d8c5ab8b0916ba1bf43a993b10b822ce293cd5a50bd640fc4d08c7723e720b44af8dad2f3944663d9822b089e114432f85eb08b64464233951b2c923b6cae095a52bc2272cbe78e9b2b754466234822a8f67213c3d94ec985a61a6a6d9c21705bd2eb62338b6a848b09c412282b28f672eb4115844f224616e409f845108d21aa408987b3190b0eb43ee47b3803a07d4228844d0f6601a427c8e9b190a1dec3e382cd0d35321600e8017179b0894bdb47b388a22f3417a87b305652f3600b8a4d053e0ee418a89db2f6d2eb6115844f0b72448c228865f08d2569409f85eb0226116c23284670d8201a4aae97db003a07d45d6801704e20bd41594bad8bd6293414f97d907720c54ab44a4d8a4214bc3e3495f9a562b6a3d9c27105ae2f34034465fa2464bbc5b7801684571ecc141811308b6257c64283c3175a2fac2d985b52c825f2c61384b71daa0ebc60f83e3055a1af4043865f07d65704361856f04564c6c0e8972d2aa63b2452695a52bad197e32f86b904552eb6642895f0f660a0c08990e71b9216e4891813f075a0ebc5d683e31032211c3f1884d0fba4c7460f81d10bca0d5c6d985fb002a0b7c36183009b670f8c034810708e203642549646975b0a0c642895f21ce16e41d783ad027e448c6e483c30f66044c6d98c1f175a180400a8d752d5e1f740e8911923e6116c361856f26365cb4aa987f316962d045618adb1c9e2d5288ccd75223247ce7d28478a2333b6cae083c308b61b0c238856f00d24c6c154972d05be554c3a795d7137a23fc6ed86531fd35f54af18de3157d35d64258eee975b0a0c3d98c8512be439c2dc83ad078636cc60f85eb08b62eb4b5795a51db6549412488291396272447f8c9d2bae35d2115ce9b045536ce8738dc908b626044cc87f30d7a007c6d995d70dfa2e047f44c8592be1ecc1418113103e3214b2097cb063650fa642c45b21ce37248918c850c0247cc18d9119002947ce4c089990fe61af400f86fd1b6658547f44db39302007c37e87f30d3e1ae44aa96931281321687385b9027e448c2f5845b2b4a1af4642831b1eaa0ee413a827b03aa01a400a852b0a5e17ec34d86b72b823b6c36184712a8a3fcc40395232e82557c4b08c7723e53216ad290e71b9217ac4c08c850d565da2642cdc9130e197c34f86b912aa250474d953d1335257e3d982830226257c6428beb0b6616d4a3097c3184e05141d782ad1b6629944224db38d7a133c1418db30c8e5ebca274db38d7a133c03f96590de2197c93c4c8592be1ecc14181132f7232141f283e3103201a442384f32b85321608982832f722eb44af83c30f66116c64296df0bfa387c4aa801f13321adc00896251296189c386865312d223cc361856f128202f40f2832e990b044c14197b9190a36cc6e4977f24f318fcbb44db382260a0cbdc87b30a4e3acc35593850fb9321608982832f721ecc32f869f25de4e1467b495f8f660a0c0898f45103e32145f585b528c200f403f807d00760204020813f04f20ee44ea83150b2a5964420899724f21f8c9b180d512be15bc9544c85975a044c1418f450f663214b6f8e1f12aa007c01f803d00fe00ec4cc86b7129636cc2dc8e0f0fb60ee41af89af04f21ba44cd883f1c9e1f8cbc789409c730edc37a4db3929616c41dd8d0d0d8659549aa4c85975a044c1418f450f6632146d98dc90b725da431f8e0f9c721bd26d9c5b107761aac18e9768990b2eb408982831e8a1ecc32f869f25de38b42d883bb063a4c8c03e860c975b1af43d9cdb3190a0a0c089845b0f665464bdc8bad09365e8cbbe8eb31b9216e4891899500fe02041d797ad0fc21bcc4d1879719de20d440c8e0eaefb5dfc27994492f7239c470f977caf473214a8c8bad0936044c1418db30f665ee4bd18eb3103e3724bbe57a3990a54645d6849b02260a0c6d987b32f724bbcbd18dc91fc21bbc41a88212ef95e8e6d98c852a322eb424d811305061eccbdc85b1103e0eec18e977c975b1b04bd18113050636cc3d997b92a3232142528bacaf7333fc2d892b4975b0f0c5d687db1d6637244ca803f007a25044a5835f03ca3c2c4cd4eb38fb616c47594bad88b65dfc27994492f725dfc2d885eb1a720f0413c827f0dd601a40b88c17175a58fabd1cdb30506044c7a286c12f453d1618d8f44af4736cc14181132f461f6c1dc83bb04f2051c09f93232fa15e8e642951909361ecc6d982830226207c22d97a32f73387c60b57a38bd65e8c2d883eb077615bc18e96cd1fb9546635d95189ce35dfc2d892b525de17ac9c283c104f209fc03481712ee639c4b1f5773932a255400f898713325eb43ac9772a70b)) (q (ReplayFast.packedGroup 6 0x364ab185bb028a277c1f184a50936044c3609255103549e65a78ac72bae2d1292ac7b124aa49e2ab1cc171f76553e06c90c09f773eec2349744a2334464113553187f24502a8dc80b2ac547168e29562a7c35cec5b251c5a38a5cc27ddc6b71f76305cb484fbb8d6e1acc1158fbb26a7277c1f18fe990a641527ddcc1701b208ac27f81131f7601a409f8175250e0eec18d831d0b76584426884cf04fe4c8c03e88db002a58ca7ddcc17045613fc9144f97956e08145674e0f9d822d6a60bd3e12a36305c06c822b2b3e126c2c693e1022621143a788410fc64a6c2ea942b0ad2175c2de845b0952129423386c32a9e051c2d78145035e04a470795fb2b823e5c3ee864904ea0ee41e183591db6554c40889bd11fe376cab28fe89f2f5aac18d83ad076e01fca984e0f828a051c9a98f971c1e5b1cb9391831fca29b47dd894b1c9e266aaa7c46524b20c5418e93552aa6252c00f965512a954964768a84a7c34f842338282a7c3305c06c822b2b3e126c2c695950baa50ac2de811308b654942f28edb2b4a37f4a9693e1094a119c36181470b5e05144e497690a625f3c18d827525fa553c1dc821d05520b7aa92d42b2a4a09e45dd559f8d6e305aacac6bd182f08ac2ea80d90226305ca408c170226036494d5535ace2236a60bc22b0baa03642de811308b6305c23a849b08ce0a0ca928edb2b4a1634b3555258baa50ac9c287db0c8e49640a39768a70b598413c85af099e119492c93850779305e06c956b182d4ef65a88b591ad22b8292ac2712b3d34e6020803d0b25305e233822b0baa11d4a1580d90b7a044c22d82830d8234e476d952d2b4a37f40a38c17063609d41dc83c31f1e5f645bb9529134633bcab297d69bfb16ec2329259063a584269cd42b04f229443ed864724b2051c60b4a518baa50ac37a85af08ca49641de831d1a72267c4cb85ef130d03666fe822b0b5a16ac27f811308b6495406c85fd0bf617fc528849b0d6e1b0c355859126d6458c7f094fb277a30844ef53bd8bd205d4a92514b958a2d3456e82052a69294606c85fd045616b4089942b08ce0a0c92c8465063a4c721bccac516be2d0c5798aab03ca0de48c440d99bfa08ac06c914b13be1754423881b07c6294400d801d08a23a2c82f8f30a62b2adc5828e991601452e06c86030c02044c6fe9255045616b42d584ff0b7a116c9de85e902ea4c549b584790d861aac00b8b6f229654961dd83152f160f64aa953bd9bfa1aac92a80d9262a08aca158dfd022616b49de951b88ce29429ded259062a119418e84670d86266c4a0801f1332252c7278954a5530e3409140d9a4aa37f411585ad02264ef44ef85db0baa4aa47ef801b08a24c5425486c30d565a3c06c94fbaeda586a06cc3e324b20c5440d80d91f9e1f8cb2353bda4aa37f411584ff02264c547ef93bd08f24dac2f4801d0d861aac031968f050a4a1caca53bd845650ac23392a9845616b408992a8a62b1adc6fe52a98506119492c831d1fb9495635e8dfca39b2cec9a18aea9bfb568498a85fd24aa37f4954845b08d217aca8d93bd239a2d929dec5eb0b46556c5988b3723c62cd2764c2d71d91446616991189bfb56849de8113045616b4a7d89df24aa4c54aa58c212bd24aa42f5845b2b8a1a9c3608dfd2a4a2d926fec5eb2ab6116c6fe4c2187c630829dec22b29f6277c92a86010c06212425280170efe4ef2aebd40115bd53ee95495a124aa08ac2f585bd08b653ec5b585fd2b4a11a4a8d95c12cba5474a968807136e31dc2d190d5105153ee11584ff255217a40ba816f02e6568492a844d003616b42f585bd0226116c98a85fd0bfe5694ae2952d09521a9c36094fb0b7a0eec2c8831501fe554c09483612bae2d5c5a78b450ec64e4aaebd03f19e2268cb529560ab8b11a492a55c3a49626f2ad0d25508a208ac2d58b6f2a964c565b592a988ce495611585ad02260a0c92a868513be1754b578465063a4c5292ac4ff0bd6495423c96af0d661a8418e831b2b5a5dca92ac5ad2856119492c831d24a9119618d8275078108ae115801b089e11443d984650b651ece40f85b922461f741d6931888cb4aa4115844f08a2197c3d9845b08ca56842fe846908ce1b0c3558edb2b825d24329896911e657748a597192e8e34b47098ab6ab6f5774b1b8b352bba5cd47ba9740ab431194954822b0f6611a436186ab2b2d565622d84692bce1aacaca554b8bf617fc00b4e818a5e1e52232c22b089e16e409f91232552114432f87b324e23a0430085fd002e119c36184690036116c25484650d5601a4bc582710786317ca7a80d902423cc2aa2cb0b22b22cea740c22b089e16e409f92a908a2197c3d981131d02119c23486c308b6119435580692f1609c41e183b9062a5512740c6c30bd6113c89180170a5e119caa5845108b63a02aa5c4510d72552aab4cad50b822b3aab3d7891669552e74d8451089a007422d92cb2a961adcadb554bab4a116cbe789cb139223fc6ed8c9d2c7211a4ae08edb2cbe2592740d5a50bd63a6caa591f31d022d9aaa5d5c11396272447f8c9d2a7a2d1c5a1979716815516adb8e3b2b8a56e4bb2855f2f3954f67f390fd158554966428003139623fcad052a98d7a1eca7f9c8290ec6257a3d9c22b089e1ecc2d94fefaa963fbca8b47b38456113c00d87b31fe616e489195d89fe7) (q (ReplayFast.packedGroup 6 0xdec3f095e1134556be1e7830707354f065e3832c9913199c1224a5195823a24577465d85ca197474d8a50982f175c5b54a5185ca305c937872f0d661be435d8a51169e2d745b28b630eb23222528c14f0df240fc4d189a913423274679898f18ee4f0452896471526285c52b8b67159656bc5718b6105de0f645348e9707fa0fec3d381e10a1e13945e153c1a07e268c64e85bd14a34f044b28ae107fe2942644cb650fe259146448fb2acab0da45705647abb217aca3055d9abb24fbc3f88b5115c21d649fa55d9905a20a4bce87592f354f064d98b66a77b09244154ff98a0616ca60bc2e50cba3a6c17286b32b4a1be4b238c170bd63fe4ad295f10fc2268463b91f32bb1305ead29647182e3fe65ae8b632f2e2d5a60bd5f1182e1f845b38c792779305ead296471aaa16f42d984b72be21f844d189a119be22347fc8c770492305cbe493c12f35591e4de89b719be31dcb0582491056321cb22d77916c958fea1585b491b7106420a84170026236ab1bc4d51b9158ce09f83eeac4b58fc5f548db87e2105c20c88daaa07540c5cb48dba67a29b446d95112305585630093beabc7578c1dd55fb8766132c2dd55e38b5a4a6a9c2c639055a5a5c9c291b0aac7271c3785353ad322062172c6b305ca4d4ca95550faa56543c4ef55358826104400a550f855a3fa2a1fc377287e5f24a8752ed840a3b0c1828c09252945ee18d83c105be39c60a280149b9f0c746e742e581b21acc17286392bc6558c8bd95e7130e54d49768e712b4e068484c5563aac64bb473895a70342553aaf1c639063633fc14095e30992133c37881ef00d21e5c09f95a72569558eaf39535132945ee17286390d6645ec9768fe10b56134473895a7034229b4b1f8015003e1d6435d95629ce34bb47f084d10b6216ac26492b51ce25eca8bdc2e50d6603648bd89a92bf6301c3e693ef0fe22d443ac867d03f618e4af395352dda266426484cf06360a04b0a81d6a2f71acc3f082e50c720364af3953522f658940f68e9b207d58961bd86bb128157ee17286390d6603644d08c7722f6579ca9a95fb13325bb45a88b5f050207bc264875928c201a441583f1250d57ee06c86b305ca45ec4d18c9d0c72579ca9a96ed2bf6132426782812c2b07bc378946100d21e5cad39286aa6b0c740a3957517d616ecb4b95a70992133c0349535002557ee06c95e7010201fc3cb86f104f251842de8d54abcf134422c86ef0a5a3f82af1ccff0502075c26786f105b61e5a172c6b32b4a0b945b295d996ce2d6c5b095d92bc33274bcb55d993461f841bd86bb15953fe65a98b5b0c5e57cc5b08c9d111a30947ba8ff89a6b34d441555d7966a167458b55c5890a1162172c6bb05c95686b598570ab3f16d42d9813f098a01a299dcb591c162d7a7bac5bd096e16ca172c6b3049256947ba82e50c4a1f6c31e933b028e55d41e09259077617ac132828507865f3c16989cb19be567c5ae8b6319262d5aacfccf1207e0d841ab533ba676507aabac14717d649641dd85bb285605d4a8ac4f50bd14cee31e863b0fb618941158955007e25041af8cb5267548361e193a285cb1acc7ba80d905ca051433989c705060c6c1e04f75aaea5912172d59501b21acca8a81f3063606d44e382492b4a0e5c1dc83c32af248345458b4f158e2d745b18b571eea1bf431789bd136e3ca46498ddb18ee0bac172826b02265f3c41588d71bd548361e1920caaf350ac2b5520dab4a483474d9578a41b3a6c81f89a313523274603920caa2b271c2f282a7055a07bcb22957507720c7418a8229207e0b7c4d48c070906005c8c18a6d2a2a4cf2241c4830101565606c8672aaeb0fc47144283938e0a0c0f955638bd600547f280130fe25dc44a05535833a54d2aa7c01311b554d60b980baa6ab0c549aa529d8eea4a729acd35903e554b626787730ddd52563b6888a9f7752547dd551da4b250aaa8acec31301540e2658080a4ab132c00b522980ce48a27ddc22b0b293d567298b389c530ddc5bb89a119be31dc60b4dfd90be236260bcc1725f629fc5218a03052e2d4260bca83148e281c14b8b58975b3d5488c4a5196a22b245b1951115c1266e15683ee88f3266c4aa89952a222502141c2ad077908ae31d863d0079044e5a78d9716ad036612286ab0226091406c84791e9e2114ab9878b0d164f441158a51050650245d64a5189fe21dc2c685bb028a54d2252c017028a16ea23cc22b08f2175406c957488f3036423c84a50506119c86044a58456126c12280d902262944a15858d182e113c2d792591bfa1abc3ed84a4982f294412280d9045611e424d858d285616f422d85bb028e305c71487db08a218fc32195029c533a6cb3095a52a5a5704b2e86af2a7640fca8a89a31c52547260bc6a704892f3e96f807894a311e4aa744a584f2294223cc6a1048b03640899563048a2f3cab1824501b2305c11584ff1f7611e436186bd07d616ec2ed801b26d612940a480851fc253ea252c0d9182e08ac27f8fbb048a55acab183eb0b76176c4ef84a926d60f8c0a28e9b103606bca7a87e3024e3cc2122cc1709365a8460b8fbb07d608ac06c95630bb6126c122967716d5091660b8fbb07d608ac27f847901b2558c2dd89df094a4dac24d811307c659840a292550d8a1794298801705e6091292acc171f760fac11584ff08f2) (ReplayFast.packedGroup 6 0x50da7b3caff0bde2bec31385eb0b523d9c8b65237ad221e6c4d48c070c4e58e44d18cef1a3e1ffc363802a87b71fe491b4061ae5601849c343858e320f6c7b440618bd601843f08b6b06e20e14b5285a322d90186a1f81b700c20dc41c296a722db17ac57f8acf153a17bc8b656a78bd6168c5b696a595aa5a8653a8aa2942b191450a56998b1a163c244848501f65b2c69c4061909e563c030969394d65a462d18a7680c3268c67791a52cbe26a460382030c4e58e468f8c9d0bd659f457f8061093e16642c68b10acfb1fc42f885f303032e147c28bc080c3268c67791a52cbe1fc44d48c070406189cb1c8d1f135a21d44d08c77193a17ac9c185a3178201847d88cc90e9e2e140c08439086a0b841e487c715d61be439489650b7a5182101c2030eda2fe2b3bc4ed0ca559ae13c8068a71b26b443a89a3193a0f749c6880aacbf3274677871722a213a44b25639807200dc33f40618c4e268463b89a9180e3aa4413818d17f219ec01b8060abfb0dec8c9543f85ca5e1aa1bc9df28c137d6264850480c3145c030424588b637d41225091978214f42e381a90c4541a69c192f29ecf26845cf89a9180e081433f8f6706813db623087170ca53a362f587e106e20e1456c8aa714ea5532722c513256d28063fb88291392223464e89cb11fe4e4c7588e8d1af2308c274829902c2144484892b68b031d8c3fb87e129de268c4d489a1180e31dc6cb92fb1ad2145c200818d00ea223c4638929041616040df89188b03145c2c0844909010a7622384bc836f0b9476d879b036e1ffc5008a83148e281c5a08b4b158638fc0f2837b0df21f8406c89a319e61d2c582802b83ca0dec3f089a319de195c22f8e3f09d626a46038cad13c226b443a89a118ee33cc722876b0056100c14e8f6d0e3a1f444c190e9110d00ae1bd888b12fe1c740289435061600aa7b6c29d0e3a25fc4c1888b110e4ba4763c3d7086939160f2837b0fc2268c677865708be26a46038cad13c233cc71f81ff1c8a1f444f4943724120cb2722c37b0fc226a460381ff0cf619f44d08c77134633c44158517031a37ac72291571d8d280617281b71db628045608b3f1c7e07941bd86f90e0e1f8406c89a319e61d2c5818ac106f62cfc0f28f6c8e9717542b9881f017a1d2a7b6c7e1134231dc4d18cf319de280c5218a7f0fee50fc3b38f6d105a100c834956f8192543e1eb83309edb1d9c3b496a70b323db2a1fc7e1134231dc3fb8cf11d6e0634200954d0aee3db42f88b329edb290c53f8f6c94031d8c3fb81b705ca5f1c2f58a010baa3c54906c7b91af703642b54a0196ee26a46038d8f134231dc97d87630fee5f1c6cb8cad134622346798cef06ee3b6c9068d1f058a063428b80371b42280452f8ab7111601d41ff8d7b10fe231c064800f041528066d082c50a2e1fdc8c98e891c7e0794500520d96ee26a46038d9708f61d8c3fb97c70bd61634bbb4fef8fc2268463b89a9180e33c433d8fb11bd610fc49084629fd333c4714867a9e731d8c79c4f638e0633bc64e8da12abe3ac45e88d7909d205841918f630b993db62d188649e7325b44e48f6d1b2d38a623d8f389c1f079475841b7ab4a0b9476d8e2916ee268c4d48cef111a301c0db8a8f16a22d1c5ac951715925e0cafc8d8f1b2e5e841cb84011b4238fc28b8a019bd6195c38288d7123a10fc92684bd175d06de1728b77134633cc64e8cef06ee3b6c0db8a0116822b0c707955f07b207942de845b1eeb34dc1984a0185ca56945bb89a9180e268c64e886b0ec6365cbe3847b0bd616342f595290ab3223464e8bd11eea308a0dbc2e516ee268463b89a319e6327467783771fd221ac3b18e6705ca2ddc4d18c9d06ee33bc6798fe910d656940db8e29241a32746778303062a28041d28fef0ab22b92906c2e506ee2ddc4d18cef193a33cc7f489a9180e21ac6c781fb2b4a1d8cbe381b7111a38a41f88edb06ae0d7c1ca80f52ade54a46bc870324193fa676d8b4115862c14707955f07b207942b2833090d735ac59f41b796ee268463b89a9180e268c4468c9d19de38a476d95b9287e0fe4be4979b2c72557c7548eb1104e1c0c6c78d9717a235e421f84e9053206dc61186d30a2e21ac1354bc786f62f1c3f04c0d81f61214020465d95de1d8c57842e59fd22d9432e8c892a1e18e439582e50ce62be40ec8b77181a357aa87c6bb1fd21acc5b08acb05de2d945a98b5b0ea22ddc4d4898f0f4e1be4172961a9fd3322432e8fe90e5618e433986b30e56543a7f4d5fd1fd22bd43598b5d04920fe473389d110ea421435d8ac6acbb277c40f56599cce2b92afec6bb1fd219740ed97109fd31acc32e82e5194a0f947f44cb592f6273232ec6bb196a1974b0d4bc7978e268aaf0c5cb0b9221fa65ac6bb196956c62dd816b24dd32d665a865d2b61521e1e49486a9ff03b401e5387abfa2ada9bcc6310cf537ce9b98517131a376c6cb4cb58cba1accaf086bb2b22000cada86bb2e4232245778ab50eb20dec9c385eb156a0dec3f089a3193a32d431c94fe996b5c84771903d207e26a44d08c0718ee2e7c0a88a2b14ce2bbc55a8acd0eb232d41029379081a20a4318833f0d02161c28b8df2978f33cc64e937518961be45e354ff8fba0c5c18c893f2562579c2de94feac8f1e3c2b955e18cba1acc35d95b52b22000cb8f9721156a))))) (q (q (q (ReplayFast.packedGroup 6 0x293c5008af5176e078456f4bb78ff2189c1028efd12e20c3447b88fb0eda2464603888f0a92344c4948480940350dc1f182791b9e26547a2831b0b7e2fcc1df814525c506de01582e5168a2d8c0db8a010bd62d5c5a787630fe2156479c953e94032d3c5ab87630fe22a2c5078a01105237740894a4d9b7e2e047d941b785ca00ac5638b4503ca06dc5db8b6301b20f641b98cb9234a2bd418a8f4d219a3f7c526860d034205147c6925928560fbc0b88572949b213c26787730a822934379829f28cd433618a8bf31eda409c3b987752a9e051492c963ea04f080c4ca864529592fce20984112a9e133c3b98bf30de53d360f085ff0bf6553c3ba827f253a104475986f2976f2d8c56385eb2e2a078456f836507b246920f0c58f01fa5384b4c41b780560b9406c8b4f036e07822e4c147063a55d465483c106a717fc13f80128407191c18d902683c30b940158b09158e2d140f28b63169e189c3cd83d906e632e40c091a515ea0c541018dc51d362ce432381e106a62654a6481471e9a089a101cb0916c61fc43138a8b149e283c58d85470b921fc431382031396232c834420391da4d1491988b10662117c1858bb6836f2c245b18b450c4e2b1c59c81e1036e17c42f982029edb0c74aba420383ca2a2c5278a0f07b20dcc834820311fe23b486683308b9317247b68b812a35080e0c081e50fe2189c83488ed1bb64d1445883310406117c18580c9283941a63f889bd052e100483451a59516293c5078adf2c8a29a447682969ca71dac23f867a939f394c56f493da352163a0dbd1a50e3206da1a9c5c10fe22a2c5278a0f07e220b44e589c9139e376c64e895d04064e0c02a8bc1127a0d4c283876b12e22b7c29ec4130822553a1a9cb850a7a069c31142e999fe051c4ca41e18e2e3db40dbcb81138906068d28b81070900ae17281b703022afc01586f90e4a2d1c3f8837b00c31f84ae989a28057060417281b70056422403085d52d565a9a030c2e503022afc59f8a3f14f600ac2a981b70d8e1e6c5a387f116620dec3f089a3134226b464e8cf318ee21d47c2806119e2232c416876d08062e145c783d91d82226c49785c50e36078417489e90662275c1a94e8da8565182030c2e503022afc1bd87e1135a21d44d08c771346327466f800315da2cc45a387f1147e29ec4ff8061171e3b0420086130b8a36ecb3e4dc58c8a1344ae24181836e00ac0c085d50e4a35ea0c0c1b7005642243cd8dc51d1a1be40c08ac116a24cde1bd8d5c83030b940c04f759c7e2ad2746cdc5036e00ac06c933715822d443f8800315de07941bd87e119e2268c4d0874f193a33cc63b882d07e23a341ec8f74a87f16a45535337836e00ac6e282e521121e6c0c04fef808a09020c0cfef266e278c5118a5f15922af45bb83772f8e268c66f876b0eda0a5c64e965f08060e140c053379fde189c2a9800316ee0ddcbe389a3135226844d6876b0eda33bc6568c0718ee21d468f95fd2c7220b41f88cf319de189c3638d2b08062e1444d892f266e2cec57b97a115c238fc6379691062a13ac185916d0e3a0f0c02882e9260a275c065533799e63274677965f234a2f041ee880b03ca057c1984fef8d8e1f443f88a13151e2b24bd096909d1b16f4a15880b04f20f0c4ea4dc5836e00ac84485eb1fde06dc01590891b8a2d443f88b3315820e047468aef2e2e0f2499b4e8d836e00ac8448dc516a22b0474689a3193a0e141c089a118ee33bc66f87f11666280c5218a7f00c21004961967ca1131c9c264854308e2174c2824dc5836e00ac2f58dc51fdf1ca4a15963f0f1e15ba6e2cdc50fe22094564862720ca26a424f8c0719f537166e28ac9157a297c51189e316ee3fa64d189a913423274b2f8c0718ee0e14754967c9b8b422483289a9180e189c1c08dc51fde209c7f496889fdf0e0431389a9180e58e44d18cef1a3e26b443a8cdf1ece0a5cac84f67811e024421c4dc5935232b417295fd070226a460382030c4e58e44d18cef1a3e327466f802b0aa60184413867b08f6127cb2f8fef1b89127e2f5858d2aa101860db802b0bd620ac3a7806125622faca3085bf052e2662030c5eb109e16f4a1582790de21f6c03083c30552202c3e39551093e1632030d42b04f250fc379402bae56018417281b71ece00acbc356aba8924e82b53c00315d900ae0159386ad4b004c8c1402b8e4a03643ff86c70f3600ac3e8923714d627bca2796918c4e38fc1c09065134633bc679832913d231bc1eb84eb218541de285867a805759ac0159076a87f16bc1df5077a0ca41dc4d08ae518ee20b469583f1287e2b3a015c62720ca268c4d48cef180e347cb1c9693005559ae39284c90a861764282402b8c4e1ffc363879b0055541626485430a0950fe18a9067a2da3104a824f6785ca5e1c7b393869933382483341dd83ba3262848c9390a793d9e3138061036e1e6c83289a3135226844d58cef193a301c63b895d1a3e58e410196931ece2c2c57f87f1070a597c465882d08062e14445893921213d9e7b392378b460f6a7b3d0650f36189c4d48c072c72268c6778d1f0d8e3d9c8d2802aa2db0eec1dc813f2cd53d9e4d48c070406189cb1c89a319de347c4d08c770d8e232c416802b193a597c8344061836e50fc030972b270e0e043f092370bd63d9c1f883f907fe2b9456783151882) (ReplayFast.packedGroup 6 0x10d2b3ec02b05ca1b1411791291db61604023977d0df259f2bbec02b10a65cec17286c522523b6c129822f008e09242c08b77134231dc73388190bb259f4a2486fb15e15cee015912904925cec5a583770fee1f8467889a10bd6553463b8a752f363adab9dc02b05ca1b1412991291db6214c40d86f9045e5df42c0567dae762dda2c0c249150e292c5a68b5506ee1602894c25305ca00ac362822f0d8e44a45a78b5d2cfa0f0c429977f17ae5de2bbfc7590c4e293c5078af50ff20fe41838e67139627244768ddb1162240c6888d17089257ac1cd80ab037a0afc43388c711ba082c9058a68aef35124ba4c5d9103159f6015825310a64a2c5cd85db10394a2e40d82529baf272c4e688ff1bb6263c6eb512984a644a4b3e83c32e925de437c8b9b17ae05c42b7928b05ca00ac362977d96ee011cb9d57798056214c894881904a55dde15682a904b15db62f793f4a51729fc5218b032e2e2bbc1bb87f9060e1f848ba89a313420324679890318ee4a2c7335749acfa44a4129802b169a189c1bb87e1134633bc122885310322e6c0b885732ee55d162649448acfb44a4129802b2cf95cee3ac89a3135233bc4c78c071baf1e9429986270eb209146eb52cd9736207a894c25305ca00ac36285d513be176c399973b2eda0f0c1f182a305522eec96683610fc2268463b91292e914b3602382592c5644a49668e6715dd4b360fd804729de57c4109803f16d603b40938791032641ca894d7730eb21d843af974506ee29fc5218a0316662c0c57786250fc21fe41839129255a268c869891903724b32bb9cb372ee3168c583576d8056094c42985db1f115d26733974795d6168c57249a78e66269c179940d0dea14a43cb57458e9e1d64a068aef06ee09943fc83c5060e44a2b9dc02b04a6214c4ef85db055a3e22b9bc5d516125cc62d28b38acfb214c40e45818fee1604678557993da3a32a33c147063a519a129c253167a00ac5b082e516922d9c3868b530c4e59241bb8b7707b2268c6778c9d048a2e3c4d987d10b7a17048ba8d37161955c6599859d162950fea1f8b32a5e72cdc2d48aaa9fd3157c59b4fb188e255e2754c05728c1127e1b48d6e84a700ac17296490d8a094c5a18b3f168e1d643f897c70eb22cc45a38a3f14f627fc5bb89a31352268464e898f18ee4df47d884012cfa0e1638985c512c9094e1298b4d16a22ccc24f8b770fe21c344d189a1193a31dc1c2896510524aac41685c50b8e1d842018e36893f2ccc5a88a03148629fc2f5954d093e3a748e38ad8893f1c344d189a9193a263c1c289650c2217143d287612cf9094e3138ea916be2cec3ac8b77134626a44d08cef180e31dc1228d172e6211ec7f49571093e576441883f104a616747e24253862a37142e493230c8e0a041294fe9893e20a2754c55f0fe22a1c5058a4b166e0ddc3f089a31352268466f8fe9193a597c6038c77052e232c1c28f851d524bcab9ac5a3166d5cc65af973715ed5576583855f16153f1658c855f163900ae360802b05ca2d947e28acb16922d4c31383810fc2268c6778245210655727e2c6c11f895a6605280ca9f8b0b940158acb16ce2d245a9862716ca5a647e28381137a268c6778cf3048a556c1ec81e506520cc43e880bd2e4b36346aa555d80565572b88c31b2f510c4e002831303720e6cb6fc3a107ee04c2b5bcf8b1e995a66015969916c954562dd81732a295abe13f8dcead570c6c1df569999be1b047e24c7f8cae31fc5344ec3860a1fdc31381e506ca3b0cb48d0d312d9538e16a83baa7370c1c4574ecf8baa353c9cd88190e763b3c0b494e2a46b005c91a56479f161dd481850d399de33cc8698918abfb5adc2b555d39ba25efaae2d24d1ad93d1e3fb8f46aaeb277c2d585ad2a7d2086a248820aa7f0f8c13c96610fb60efaa8dc30715cd53861838aeaa99b29dc43254ad82b64e62757c3171d5d409e1019027132a1ca47c584d128564992a4ac1df04d900ae360802aa91336845c0922ea8cf033ca66542d8b8a1c5c4b2541d97f20b1441553b9860a453264cc7f10be217cc7048c9910fe525441542e985d216ea93cc08109a9469640393752e314336a15963f0b661324b2350cba45e21fa7a6c6472a5a3d3400a4f55803a1914a444f4d8eea5b2a79cccaf15d537760f58277056532e632284d113d92fce6578aee976f132467f4a4d899205cc0344563933a17044cb41e187e20f020dbc31d2aea4ee400941138c8a1344a96929d094900ae0f081130e7a277c39287b900560b949a381b683c300ac5b181130df22b1c1728b45149a2d3a0dbcaf5158e2d145a78b570ec6432c7334113836e0364841802b169e07845ab87630fee2b1c2b18e7d105208144e58adf1bb6044c23d8b0916722dac2d28b7b1559158e2f582e500562c245a781e116ae1d8c5a28ac712e23d5456f41e1836e03640158ac705ca2d145a7966b03c2158c2ea881f0ae605c465c806907c62bd22b1c02b05ca2d3c0db81e1158e2d142b18cb915e928062d28aac8ac70b9401581b701b259ac5008563062a419c0d084112a9e133c3b9942d2cae09e44ef4a01805606dc17280d92cd6158c18a8bf320cd158e5638373168a07945848b4f15be591493c8205060a4ca447b8cf30ac60cb20f0c0d921062d1458485eb2e2a03646e28b390be617c42f78ac71516)) (q (ReplayFast.packedGroup 6 0x4dd43818b35005e2c1249fccf3193a57742de83a5168e2bdc51486c11591004601580110f721dc4b9b8b6b00223e2c49f813f00561dc439487250df2175c7468b990b72180c70f84d114723f9400a837712961b046ae91829473105c101807e927f24fc008802b0ee25e0a49fc93f00223e2c01587b90e4a1be45cc8a390c061b045bb89a3193a305c9ba8ba91ff63f9260bcaed15de189c7ba4a398b6a04e4b25493f80561dc400887b92e6e305c7c5456d80264f9c880918283bb28e42da401183ba24fc76780110056077449f8df51fb6197c3018f4d0c02036436096bb1e9a07d432f807f238a15b47e151c587d21dc496c883e9fb7180c7a687710baa1b0472e4df5805624fc4104dd7a56216d46fa8dd6994f16ecac98570927f00ac4248ca707d2077406c87710d8224fc30086031e9a07d472e865f2d763b36844807f1d9a01a42b6c0d10ad93b3613994649cbb180c300942b0b5628c4b7e86452d7524fe0ee9089194e03640158771127e4ac42da8dd7ad8628e6ac98572927f00ac94d81dd285600ac4248ca707d21b043b885bf03ea519413985bd16ee26845cf89a3193a0ddc1f8959b127e3664009841d033a2ea42c78f390b3a28e26ccc0d9099e16ec6c1c0b10ae1329e015884900231b040084c958b3a520a008c1dd00562ddc1bb978b134650aca308cf31c3e197c3018f4d129625044cc83d9002120863b8883c8cbf1914268865e83bb1b040ee4801828e3b346e741dd80562ddc4d18c9d19e632540ee89df1b310776015882103ba2ddc4d18c9d19e6325406c950500d23d543b888012e6250fa400c13d2b7907764108b77134632746798c9500561dc46c18ca7100205ac0b981dd107d360e3238e5d0de1200601588210b7a2ddc4d18c9d19e632547aa89a1173e0ddc3b8893f194e05ac0b981dd25d64a6c79a86030b56595c0098fdb0de60b4c3ed80bb299203745d48ee30b32360c57241dd8b7a3d545bb89a3193a24fc1bb877107e24f7c37887db017603740ce96a308362ea40ee8d5510025e1a653c5bd16ee268c64e8cf3192a20847aa802b1bae2dc48e2482196ee268c64e8cf3192a03640158ca7109259ac4ef8820994f2ddc4d18c9d19e6325401593c927c604fc653401180222892653c02b2b5a329a9e4c02b0ee23e9c9e4961511b620fa9e4c02b0ee24f2403284c9176e5d9c37987db1ad2578a9e4c02b00d204fc65388390b5645b43ed8fda994f00ac94d8ca711b5325601587710b7e5e2c9e488492c2a20f441f8603192a16ac6cc4c95992a005c00993e7287628a44a553c980565e2c3b885bf03ea0fa49e49615107a20fc30192d9002e004ca1f53c9805648a4bc583e90ee216fc0fa946504e64f2430086031fca005cb3c53c9a5624a6ca1f93c92c3d5e2e01587710b7e09e45dd86f10de6133cbc483f1082e105420c801308f15e26759929aaf0f26845cf89a3193a202c3e887f5067a2b3249fc93f13315e0e3dc973716d55dfe41f96152b315cde2fe883c83bb1f844d48c07134632746778ba917e6593c40386271a3e45443fa963914ce2b9455a8acd08be07727e1cfc300d1595eb2b8b1cae633d3430196c30b69595ea498caf15cd56f6ad685b4a87f26642b1893f995e24faa1ecb7116d54f8e06c877100d213246fa96570f7a20fa945c4192b8e005c941c0131339410e077803c9baf48a401585e91bae3f0e26493e29baf1ef436080492452036401587712ece17a4323864509921bcc6b4929b1e6a4a0a6b4c839287a16ea5b8c5fd05cb34e4077858e857317546bd4253980e263c3ae8bf905721e9a015c02b05ca2d945b882529183230444592d704152dc65a48b530c4e2ddc4d18cef048a2dc2650c0c303c52dc6a7490831619160682184bc8a1756f42b9402b85ca142c5a28fc305ca00ac2858b3f168a16045a08b710fee2d0c3ac8b7706ee26846788c770bd635a453a8ad68b03142c172802b04a62cfc5a18759168a214c5bb89a118ee399c57697791cfa54aa285c253005616042858b4f16ba2ab46eb8b570fee1becb9b973119422c2248bc91725f5375e2858b4f0056094c17286c5045e50fc9454ca18eb215ac2b784a92386375c65085b4a8af189ca2b543f8d8e2d744299779287e2bd2bbccb9b0bb65a2e5eb881ca8af310c0f18652a5171b1c015850b16ba2d3c12982e50d8a08bc429928b07865de4bbf543f878a5dfa285c50b0b0250fa285c2530b025e0c2858f2d230315bc2b591c329cd142e12985812f0e5e0c37c8b9b029e460428587e11eae0d84a2b8f2d0ad6119c24d956b2d1616441a896868a171d644d189a90a1633bc4c78c071a3e310c8a8919b0f4a3c4468b81e70a6e015421f89251256118c2cb8480a30300ac2c092f28a171d644d189a919de263c6038d1f188645448cd87a51a2e079c271850b23015e1e2c080d92f0e15ac79657878b02094cbc1c5d51e5b3cb42d385a315455df62d485a715fd5cee2da858f016a4c6273ec5d92892206a4d2c6fb0fee5f3c73e8f53139607ec17088ff134a0962b3ec56b16d544a60a38080a09f1fe48274581805616045ae912916ae1bec5a7824905ca1b140238dd71e8e4bec2f5971514ea59122c0c02b225209241728edb0d8a08bc2c0973b078659f45998b4b06ee1fdc37d87e124a233c44d685eb2a9a186443a8a752f36) (q (ReplayFast.packedGroup 6 0x502a000c00116d600040088bc728ca3d5c4d18ebd2b1d3d5e8d18f2c9d7b577464e888d204e16f4ba097431aba16cc37e94c8994f02d475e85bb09ea16d2000d43b00222f1ca04879305b6020c7f894650002322401581dd0ba6151490c8ca709aa114caac93e3137a337c81f87e11eae0d842b884ad022e0d72a04d43b000200ac042852d0a5250245b58ca79912329a5e3cbc7000250ec01587890f0e32245b586391b8a163c3ee9163032e03e401e85bb03921b7c3394bc7800250ec01587890f0e18e464495672ab200ac0008c8928761aec3c38789178e55e431c874f0fba530481f973313463274a8e8673039201f40598570aaf35414397910d23070a845dd4bc78c724f9c0098bc72305559e2c787dd0ae23ee48b180f3016e0352a8ec6f924de1b7c40381390b7a16daa82c4d1256256c47aa50cda19a53660f8910ca99312dc7fb54658d760002a30c4892d3950feb6596eb00fd50ee01580111d0d3fde3178ff6a7c716f481351d38bae50ac937910d05421bc2813ccaf2c7a5b9a7bac4cf13d90a1e8868673050e0aca643d43b10810006000902700564f8c3a791d31eea321c5a88b470c4e26a4603867b08f65a74aac4f7590820b747ba51d396763e548e953e380022cec813802b2e6e474a752c7a5096e11ec29985309823133c51e4001805600448138841107a50ec16e874f07e250fcb388199083a16d42de920d27c6268c4d48ea5193a301c0008bf327362fe431387f50cf6299c5738acd08fe11f4608543f8f0e14a42dd85b31bd23312a1dc2dd1bea163c5ee940b22c50fb65e482a307d94f8e4ff8a7b16862bb48f78ad6a7bf064c0ce81269d4b268c4d08c9d173e3a949cdc80710160f249134ea58fa21fd47528acca6d316d40cb858ea63f53642c7527f8026005493f894a8b0b55f42c28adc97c313245f0529ba2c6163a90cc5d30bae36762c7969d235212146ce520d8fc20da4b794dc1808e37028d5c7f52c69409e42a80118d660042410c821169d3b3e4248ece9ec710647b6807c9dd31ce43a2813f2c7d3b3631c952c9ccb1dfcb934e5d831e05947d043718c5e0dc268fc4f50b7521ae5728f9720662b3a3dec7f52b5d0a1e31e8286802300ac3de886b0021044e4ef873d26910046008802b0f7a044c7708e5d16c62d145ab87030fe62e3c4de924b1a3d397672e87b91ddd397613f877f082e4a74bc486f29baf3b843bf8417204e387c282c31d0b61044e015929b002200ac3de84170832553c089961485d3133cabc4113805600443de84170832553c2828adf16c62d145a78f9516360c1420b84192a9e1ee40898b570e06141c1f8850505d22fac2da85b32a0604fc1d483b5098201a4a3281eb07b22b1caf88ed685d31c0c3f986270b7a2f4494789bd1386153447688f910ea2b7c5458a0f07b257c47659329086a0cac04f817d1809044e267811305d11ef63de802b10923ba47678b6a9b330c341e79368939f3e2ca9647bd80222d3c01587bd1f861ec44e78d7b9e6a2daa4e7cb6316122bd43fa83c91672170440589bd11f220e43608ac71dfa273a522c77f107d208677e8ade8f7b1ef40088b63168a2bd41e48d79137a23b43608a29158d1ef60088af500562d5c3b887bd1042291441f4d6b87921fd464e890326ea0e6c37c91aa948b00440158ee1169e106c56f8a4511ee3bf468fc6c1158d29160088b63169e2d143138cef193a09144678cae8f7b00ac0088b570f7a3b8436087b90c063d3406c877107d207d472e865f1d991ef6015801116ae39940088b570f7200ac52288f701b21ef43b88af5169e375ca15959b0b7e26543608ac71b323bf456f841d175b106caa74a4595ea2d8c64e8caf0b7a4832520c7fb27351616186891886e326845cf89a9180e268c1b88205061a161249fc015002e252a282c4152535004628280111f8600aa435cbb113be1cf41f18d9a802300ac52086030c021414767893f00223bbc7f24011802200ac2828ee916ee268caeb8c9d0fe621aa520c6c100561414767893f002229143be88db253521ae6aa8b8f0d9316f437c8d7a8b6316b4a8e4505805635ac2fe8b6b005635ac41c85fd10921ee406c87bd127e004476d855316ee268c4d489a119de32746038b9f0d820ddcaeb850514823b6caeb83770d9232746778edb10d61fcc7588d1f1ec6079452f45058bfa54cc2fe9559062a180c3008d791d622f441e181d90b7a0eec62f85b1027e14140348bad04e248626b5c02b002224fc42487b10d822916a3793df16ee26845cf89a9180e268c1bb8edb263e2914520cb3f157e2d1c5898ad70fe60c145204a459db62ddc4d08b9f1352301c4d183770d922ddc4d18c9d1ad51b265a88b1d15c22b241828de31c7e1b2452253df96b24f261ec97b4a63f3cd47ca88da866b19fc19a88ae9abb559c5ac493f805624fc6ae8ecf1f85471600d801d08ae3a2a880cfa1002e36726aec93f005635747e14fdb883620fa7e1cb6b2d3a17f48d3858e9abb24fc0158ee91aba55627bac41d1fc935765bb802b127e3ba42a98011134632746ae4ee98bfa4a6c98f8df58bfa3ba26aed5dd1db61b045bb8377134654cc6798cef2abe35749ba83c90ca238aa6aeccef2abe00a45338f6315e104060578100927f00ac42487b901b200445bb89a3193a24fc2b5958f182f57741d297192a46) (ReplayFast.packedGroup 6 0x2d7457a8b39168a2d5c37d87fb085e3d5c3a78b4f149e283c27185b50b66592c09584b70a522c247fb879312f225f444682b511fe23b4484898b18861e9c3d282932c420fdc21690eb2291138e000801116ba2bd422584e30baa176c2ec802b2cd610ba225c44b17b20004217802b0f121e1caa78b4f168a00443628af516ba328458d8e57078a0c1c3c487872a9e05e43a786271516293c50792b10b6a16cc9e68e6d0272065c26486df036a37f403480d915be57c4144856b07e639545848bad1cde3b4c33d845f08c225b442f8cf321d6220a736d2b12dc616d2225c6f901b22f64000842f00561e243c3954f169e2d1431380110d8a2bd45ae83071942112c73692b10b6a4f3409581970ad637f45848adf2cce0fcc48296209cdb0004217802b0f121e1caa78bd91942395a225cb1b15ea0f141838b450df2036438787110f121e1caa781790e9e189c5458a4f141e1f3c72b92b10b6a16cc9e68143032e12dc4ca81b51bfa2b7caf883f30ad62c245d68e551cde19ec4b68cf314d243ac32888830896217a72ac2e7041210cc5fc8e31988a243a6fed4c1203d32860008af526d2163c07985d501fa2ab459c8b0915be0fcc8204bd9800210bc01587890f0e553c3638b4f168a189c0088af516ba2d8c3fa870d26ea0f244de89b7234623fc4808cc10ca637f420e948096e30324650442f805600440008af516ba2dc427192f916722d145ab86fb169e1d443fd8a8b149e283c5ec85b50b6604ac25b8ff712f225f444688f91bb624244c587a50f4e14dc7e1931916362b7c705830d08fa0e742178e5497b30004015801116ba2bd45b884e30baa17642ed95e3000200445ae8af516e2138c2ea8b090bb60c1c5a28b570df62d3c3a887fb0c4e00ac2658bd91c622c6cb33854712f226346288ea51fed38c679a858f1cda585a5ecc9df0ea23744324883d108a33140ea81cb1026205c2dd82b3096e0b847fb87a70a1325d44c444e3968a2d5c37d8b4f0ea21fec3138a8b149e283c5b19375079238c44df8f8f1926468c176898f12f609a43d28ff709c6110428492b7126a015444a800b07ee04b418594c4975b03940618bd896e300040158f75173250ec2da8af5175a2b7c1f9830d25623e745848b39169e2d145458a4f2be20f148208aad16d6189cad8858f16e25b2c06e91a90df20cf40a788f719de33cc3298c4319420caa5d6d4c917593dd6a1d89df0e6600040158f9d287a3dd4b7295bd2a9d50f6a1d89df0e6616fc000802b1f3a2c2459c8af50c8a21141f89041287a2ab251ecbe114794a9e2e092a6a9870c343fa83c926ea0fcca614bad975a21126feca4f141e2b7c18683f3073a0e6c45881b92416110c0558dfcaccf43c458d51a385ce1d7471846618e8207bc339425795de2bcc57887512dd5000600891a30cc23d5cb3b800104ae3224b3c966716d55bae5798db71569599e2d985292cce16d2b3bc011005600048d18257191219847ab96792ced5aee5608ac30c5e2adc55c8ac30a8e2902b51c52909a959f65a68b7595ba3bf456246618cc200048d1825706a22dd26cecb3503562aa2330c0012346095c1a88e56850f277c3a085db0bb25324aeb883d22020bfc40b84cb050e59b4330435180563cd4ad88d9d0b6a16cc2c783512c2e599a6cec02b2b623cd42ec85db0b1e46a42dd83512c2e36721a8cf352bae03ec1a89255183a00f2b3cc5d503b9095e00891a304ae3d5cb3c85b50b6614a4b33964b16d559e68d18257000200ac2ea96778bb2176cb35cb6b178e3672b33c58f235201942c6848509a958f61b78adaac6b2c4c58c8e212b472c543a88b1884af00448d180010056095cad1856b16d63f0e2da858f2b6246a4b9d8fc2a63353246f4931902923f0e78c881e84af000401585d504ae204c7e15617810a585a12bc0010bb617642ea91a30056095c04395e39b3a2daaaebc41b1089095e00085db0bb217548d1802b04ae4404adecb6b2b6337d479a54c9883a211212bc0010bb6175401580850996095c20f8d7a8997021400d84cb029216ea12bc01123461b14000802b107a205c04280d90bb6277cb3687dd1ba219240a481d5039616ec15990f50a4a095c25651a3800200448d186c50e5618e46448673138e1bd426494c92a3b46c42da82ad02d201a2a64c0010022468c362802b0c721cac75e8c890ce6271c37887890baa277c0f7951ca3471aec8d18001299216d42d986e70dbe1f7406c881f01724c649b4967caa3b2dac2c7951d2b5f03e48b154c98002175401594c91f8544be2198435056e05ec8974c4d989a04c2a64c0010baa468ca648ee32be25d1c5b587e113422e7c2c780dd260644b68968ad4a9930004015883713be1ccc06c85db0baa53243ee831706322daca8ecdc51a7153263ed86e72cce407aa32cad528172b3ca04c5a515314f8e2749676a34700ac000940913422e7c4d18cf319de3e748d195f116d63b8c2c78f3527c603741f8849f159950267ce87e11e5a2dac53a95f0a7c755ac6e2858f1e6a37d406e923d07e2021c19e8ad915aa2b5c5678a2714c6410487483c5153245d45b880c32d961be4a2b51a3805600047ce8845083610745b5956b1b8a163c07d916306a2477c0404f9d8baa16d4b2592b10b6604e42648b9b2d853c0678096809eaf021404187929d7b1e1c7ce4bc78a5a)))) (q (q (ReplayFast.packedGroup 6 0x51dc1e489bd136e23b44588c771202152c97d92ad10560e6c1ce8c4b0eda482c8758c4cacf32c2c5868a9d28ee45848f35219871a3cc27e1cb0b161a2bec2f793429d872bbc5a88b532a9a4d0a742cb3115fe2cf455e8b351d862b525c3c50309f61f2a129c0010fc9059e00193e88003094c00085d50ade16d42b5816701b22e6cba6400180021adc5c34ddf95ce2bec5889041153d2e1e00086c3170d321e43a91e4970f094c00092191bbe211cb3c8fc310822eac16e841f03322e1c4238bab10321b7c2db4b878002094c90c88470fd20d846ef96791756321cb4488411f863b8c1f885db1f120f0c5c38ab524d23a125c3d6891dc62e1cb6ed58b19f234b25c3cb872d73414c1778ad703ca517ab44cac515e62d345a190d116e959e690c82530002211c5d5905f190e3cc2b3bcaed156a3a64578566b96262ae474c8b16ac9737a4b11557faafe2c1ab11c01b2d4616ea90cc0010d6e4862b00c0fb2501486600086c324315796583979d2afd486600092190d7a5a9cb0d95e380062ad45668a512ec64faa90cc0010d864862acbcaed16922c045988aa507f2410290cc2532b12163c07d81dd0b1a114c2928041062e1f743239218ab1348140018e559caa2b9aab3d4e1157a2c44af28b34a433135403285d92e452e1e55b8b8715793f2e2cb8b309df32c5c2cb8b349cdb2cc459e8abd2ec62b52129c0010d6e00041298b511bbe2d345778b3f0e1a39b49ba4e8585de517a736c9bd11da1b0c6964a358b2e2cca4dacb030d935dbc599425380021adc1294579936a4ca2129cddf00023be4129858f0b1a39b4ac48ee30d8655ac7ca84850ad615c490c96b3285602f4323968d2ace4a24b7286f9247e01da129c0011bbe1b0cacb825315ee2d1c56497a12d1a0c1c59d8b4716be28a41b98e1305de0f14a2f88ef19e657041f88cad12224bac42088450472275c3f1878903f62abca588fe484a7377c00086c31df2094c5a18b311f3a2bb41e783070d862afc19995e3137a270c1b982ef11da21d4195843b13ae02f40d28aa5146a3f2c2b842539bbe00043618ef90c4e1b2438682531dc64a243fa9375079226f447f82450ae202f491f92ce84a700046ef8ef90d861b243868253156a0dcc1ec924b1dae26f4742425380020ccc38686270d861fd49ba8f71137a26fc47f8ddb04a634bc6609639060e36fc0ef88b10a9a153c43388c7041615e433f46c995e62b140f283731c261b248c455e395da593c3649374ab7b077c8974ef99bbe0004ade8ef90d86163c06e968d29b3578c771928929921c349ba89bd11fe23e46df930315653be6ade8ee31bbe000436194d915ee2d1c5648ae106ca08148688ef8a9b3000436194d92bc73e745a154d980021b0c9448cab0e1a53646cccae5156e366456755bd9cda00046ef95892af132ae3138af32afa2b143fa8307195556c6009894aab1300042c780fb01fa16342448485234e458c69c87e3083642d2abcce572ac34164361943d29921c34a6c9719156a492ca8ec9bd1365536638686c326ea1fd44de94d91ee30c1c7b854d98c4e151c458859729c153265798ac52e82521e0f28373231150f6583975315c950ee1b28a54a80f4facac88df502a25d645a453ebae422d8284dc489090a13540ee4e6d9cda426a9b4c2d904594c665af875916cd4aee5a187591691498e57b8b0b24072d9c59d8aaf23fb545c820510d8a061d32866cb0d24c62c7a84dcddf2b2d407e03e808100fe44027e1c841107a585c7f84f9daeba2bb27c7c04101024aea7bac2490ea22d6a756c16b1d593c5655e925315a93c0600a96009d4b3c045784e6d8d8600026facdf515f1395e04d8b3a927f004c49f4e558b2e2baa6fecb07156e494c5674df5aec22bca6efc6bd0001346e68d83309943377c1a04c51a4062ae2604d6bd0ec65a225ecc9bd1ed12eb6b5c8ae48fb32c7c3b18b1689c755845a4444b960a1d8c586442f8baa3c52216c73f2e910d4660d954e800310b435d800083bb16cca0385ba80030004008842f2b1210b435d81dc850f07c415941dd800210b40158011085e2ce46448b4f15ea2d7456381dd1eae59e45848287178e163c653941f0fba0c0c17783c520a62b7c07a8aad23fa275a143cf572cf22c245638af516ae1fec5a7862f16ba112c1438793056a2c6c2a38b4f0ea21fec3178a8b149e283c183837309c63144b3388af07ee11fc4c688e9111636dc875909b0dfe21fa143cb091636151c5638af5010e14a42d985bb0bb646a40a48ead0032089c1af83f109c507760008ac7002210b4015842f15ea2d5c3fd8b4f0c5e32245ae92f906a22c6c22594c9050e0774584854709c70c1c84288750fb1112e5a78adf10423024afb442f885a32240008af500222d745a7802b0c7210bc3958ebd0ce60f142258ac7138e414c5dd86f115be1e24b6e954e889718e4395867329b207b44ef93eb09925472217c42d19120004015943b0f0e1e24aa7842f256216d42d98143027213244ca806903de4432217c02b002200042168c8916c650ec3c387892a9e10bc584874f15ea0f243fa8b5d169e2a2c5278a0f0b7a202c4de89bf136e23b46ed898f26fa112c58d85470d762b1ca4381ff0e260dcc18390eb065622bc44180c30c62217a225c011005637d4a40442f8c724334abc96dd2c4510b600080110896) (ReplayFast.packedGroup 6 0x27244e888ed11f2240c43a8fe310d642bc5688efd2606358c4d28ab8a15f165c2a3973116693f8e56c83c51d2a4ca4534916f1fc521ae47c8ee3159e21ac9818d63134b0374857493d934a000449e8f310b6a3ce42c780b504561f741a487ea9bd32bec54e8d85159d24f64d288652b1637a42da85b32f1e018c49e4de997e6219476d89a52bd2562ca7d925b049243c41c485b50b6637a4bc78063235205240cc835906065e8cabbcaef15d62b9cabb9748af47496cbc59722af1f5e3c40f816907cd43c692d8ee31d965c8ca9890f0af1f13dc3a3509b8a4a12ca4d2c9a52f1e331c84d4c0d8b1e30342c6578fab162fcca7d89a500025162bc5c3f921e3399c8788ddeac6b0fe4abf52edaf162c7a4d2d58b17e6000484d89a5176a586cb8f800314a22b3455a923f25d921ae91f886a934b022ca7d4585849253ec1c68edb1dc657a473389cb1162011c1248e6713a221d476d89c90b0a22344e58ddb2f1e151c58a89f314de2c5c5888ad1162658d45fc89a506c612e42899438af1f2c0c57f8afb160a2c042f789a4af17165c59e509b90ca1764798858f21361632bb0c3f9122d5d0e8208ab0ae7316945554e859d0a2ccaac5c86500024abe42687e49d974abc5724c99959e2bfc57d8a9d189b4794671899097e72194000833896eb32640ee48659d960d845ba886500021f942c7858d01ba12242428c4d10a2077464c86390fba0c0c1a480b71a7207240e786710cde127437c872f0dbe21141f892bd04ba5a349f49743169a2fcc8b0958aa7d3484c5798acd156a0f6410282ef0af1484e9ba89bd138623e443a833d2e9d32666538ed509aa08acbb04c4d96ea1634242886500021f94765884b2426326457b8b0b189a2cea909c58f0c721c8c3ee866f016e072469c4c999d962dd464c858f01ba484c53a83892f120544572973915d5484e7ec9213071a586c00197191bca2b32909cee32f124fa4b9c8aeb24262a8ab9cc5c10b4a5ce454d53e995ca27bc5358a2f159e2eb49f45789af062c32bc3cad51dfa2af2b9ccaa90ec65ce2bc1d14716795d9e6a98aa2aec313dc3364d878a9e361abaec4ff0cd95d66001975395362b942d28aeaae932bc42f78e4696eb395c5ba89b4ae772dbc54086f4ae6f0e343f34b75ae962dd400080032e67022c7984c09937a26dc63b8c09228a2d6cb98c62f1161484e1e489fb147629dc9098b3cae472bfc57d8b0d153a0fe48f3908d1a152dd65ba974a940b28144cb4b7596ea2194aaecfaf07163cc2903c3c9160a55ecadb8a41136d2dd6aae88651bfa3ebc1b08f31071a3b8c1e487f516ea23dc64e8cf3240e35525bacb752dae165c78a56f3ac2e2112b3dc3f3153137f66fe8bb52cf33f245678a9d06da2bfc57d8acf153a467ca6ccce31b094fa618683632cf13616186836d1b094abe573859b1535484e1fc94c4990f2c045838a55156d21964328c8716163b2c5af8b3b15ee0f149098aaf071a0e2cb3d5213878a0c1c1b081ab2082031c1f9832b15c233cc1c48911255e2b22655c9c310ea4662643c8651d965bcc64380011956430487c93e92426486655285a51661484eb798c8706c248645758b3729c22a8c3869212a7d3219476596f314ea0e342c780dd29b148661b084b528b617049f48ee30c4e0f243fa8caf243226f438688b1259e157468c56f386c22bbc5a68b3f22a629541c68ac09957321c65596f3166132ae6438cab16862c4c2cd8aa5071a0e2c7ce4cab990e189cb91838d071632ac77192890e1a1fd49538f70ae47189c2e085a515361fd41839602990f2b945808aff160e50f43fa8b9107120e344e18fc9190e2a72b79d239166e538458886270a8e49ec5c8486590ca55760008d70a1e343c44e54fe996762cc45998fe9167948667718add15565b9c1e78367018e43ea8fdc307254d3b0eaae8b0090cb3b2c7618c9910ca2cec4fd8a3b14ee2bfc5758b3d07f20f24a708003298a0e345514c9986c22d445a997432e2e2fcc8fd8fd9193a29d4771914d15b12196765886515ee2c2c626cb672a2e5644820838d155d21967618ecb10ca32642e08c4d0b1d326664c8b0c9e7329f42c74ec39d960d844328ec31e722cec4fd8a3b14ee2cc457f8aeb167a48e4588862707f2151ca708fc391620a5a79ccf3915ee2c2c5a38b67163a554431391cc9e733ce42e0921900063f0ab3cc29711f24c0aa62c375018e27964f28296997f0d8c8a64c999fb22b944f78a6b145e2c0418383f90b6a04ac65f94c51206242438b87191392270c64c8ffe9d875d0c76151cd8a8e44de7ff904f13913ce679c8fd915ca2bec18383c907f2342c4e48903226d3ce67ec8af9161a2d248a283070b823554313927a90cb16f4b799679167628ec53b8b3115fe2bac59e9239239a3ce431383c907f25ce428d89bd136e1db448094e1073a22c40c3854710c95bce0008b0314a2022c8a14c4d81ba3132b3cd67900021fac2c780dd0b7a31327e1d6851f8559e679885bd1f865a14765838d00053b2e00087ea989b0d84b3c8c4d15f22bdcada8d5507b226f447685a5153629d41c68ee324d20ca2626d67906c2000c1c683892b2e189c6268b6715c645047ec8ecaacf32b94902838d2cf13f0e7e18ae4ac0735544de88b10a8e3a7a8fdcaef16a22d4c5999717154e47ec5f94c4dab6a0fe4b0183f91dc6)) (q (ReplayFast.packedGroup 6 0x4a52044d6bf10d626d4ba592830c06180431786270c4a366404488471bfa2c4c58b8b75290537f6423862f0c4e18949ab859716622cd45bac72b0f12569c41f40899bfa3664ba586330c6218bc31387d50f9a3cc490389f314662c44b2b83c5137a26dc4e18b7511da23e4480887515a229a49818d6307e60d8c04481a92dde4652903cf31255e189c2cb920716614d5e2cb92349bfb36644258627210e415a6ccc6030c02189c3128ae52af62c0460487891e62366458588470e564d5a6cccc091b3237f4522486b90d626d29adc9c91ffd4d5e41f967f10314a0e79892ed0005314691a859729053026009801725052dd61c58cc726b529164258a4490d75d2cb5f8c5110d630240018b7525db011c361902d0c1a067c0ca8f5096eb4bb4b1a875916e93026b5f8c5110d6302430086031e624d5c58c943d163952e62ad832aa87b211ca1e905f15a150f61e2884720a63cbc55c5357a6ae4abc4239086a6af4d5ca1e884720bd50f61c5935baaf21faa9abc3c5255e211c9ab8f2f26b6414c2cb8abca6b70f14183933d15ae2accb5c8e1307e21bec41f87892d014d5e7979688a55f165c59d520386ea2a62435c5eb160e480c58687f907f23ffcb9189cb13a221d44359085071632dc55b520398122c2c42390871e62211c9015283802a2672431c36314d20cac0ef8862a4070c1c82f8f2f1f925ae455b51cd878a2adcb828cf914513146628974a9e6718e46fec7232b4d3146b5f8f33181217ac77a80031bfa314458e91cd16cd37f66fe92029e6730245858ef51bf939964268eea9bfb000c6f4c6bf255d314642686bf2e6d3026ba58c090ffe37f4428800318a237a4732838d1e6537f66048dfd1bd2399494196f7137a23e46638faf15a20d841c696d4a507151cac59207966e331c7d7838d1e2939963fa83071cca55f42a38b130e1a1554aed4e658fea0c1cac588af166e2cc44db8b909bfb18043fa8307181237f47988d99160e1ffc580943d0e1a576cab08f2f008e116c41a84b1096a4d6c27ec4fd0a8937f651789ef15f62c1c1e487f50ffe481cadb8b05137a26fc37e875111fe25ec7fb8c9304d2361c48f8c671e62194c5808d99998e37f2604d74b0bd60c1c3fa8c0918a236642a388b12b16272c7ff8b3c9b331ffca499343163d31463fa83070bd62c345358afb15fe27bc9a18fff26ae0fe42de84ed0b8e272c4e488b1193a240c2a7958d1cb604ac43f85b9114e149c09881790c19302660486010c0636644258771107e421c6f48e650a8e5bdc58989bd11da28a47978c509ccb1fd418388af2b1626dc474923516622e3c51482cf0df22af435f87c29bd31fd418387ff1bd2151ca499603162137a61e487f5060e22bcac588e92ecd36664258771107e37a4b3c841f059e421c58086bd0f861be47978d989bd31dc47fd977f29724a0a604cde900063cc41c687ff0fea0c1c6048c171ede000a6f4c6010c0637a43588d709bd3212c3fa83070ffe305c4de89b7138623b447c88b110ea37a42a3949316222c4cb018a291e5e5aea6f4c84b07922bfc5808a292d763cbc4258de9153a0e247d483f11cca20fabc5c9c91ccd5bbe45e96ef10bd465645588d9232a09b2b77c0c306560cbc1b981e8ad7f09545b54c438e22079c62154c587b25312b5cc3c52d7122063b4888087a70f441e956a9808e5bbaad9c8232b654e7e37d939e829b00640a6560180325802afec31d2f1556a62ea95fca05f106c8174937834224daa9fc7332a7d53f624995a8a8c71914b54405d861601727bac79b1ee94f5602b94629a7f0c649ea40e7a9ca34fa072c33d01ce0394a7e4d8b8a36362ab5cc3732d7124ee998893aac5b1efc2b54e8ba8923a2a1e9c7f507a547ce41191f2836f051c0db500fa01e58b2506c03714194cd60489334a73f1fdc9cf4f21a6623c822bcc3630af13e3e01d8f8ea8831ffcb5f43a5a01e0e920a6d441029955963259564934b1fe44d2560186325802a66ca3b29995e2e3ed97a6ae9b1fccbcb52fd802e4bf2817c78d205d22d632188b4926f020c49b4bd58dca2f5293fc01724fd52263f99488a3a718e48e957498ad25d32ad4c6412b5152663179498861f1fcc18753ff803a4ffa03bc30700ed4c0e182930280bb152c02e57318bae06b2b23c0632c8d28e63c48a389eeb19dc7ba4e1f9c3e2faab67c3072d9d566eacd92b0ab1b1fd4ac654638562518a6d2c6431b49286e31b8a1aa833140ca0c53d38c7a4f4a80bc647202d54c61cb95308cc318f43304e4589ba3912266c08709994ade26e92b69bef18dc6fb55b5904656d2990c44f2641015e1588056ab170c1c2e087f524f632baabbc619087147fe0478091087543c63959154a1bf1d74605867ca15f1d6c5c24fe388021db441847658eca0824ac14ecd8bde3d1a5f9c7231d992196050826c8b0b49ec6aa425580022194ac5858517e6163c2c687eb0fca077424290f51fc60fac25a945b02360e3c53e825504a216d44ef8817102637741598d390dda2ffa7f1c6390e5647fc3ee80b70692072418f4bf397e60004798808b2b112dd63fc83072f1524f6b1a8af28b0b562c5f98001127a16143f5858f0b1a0e34242848916ea53ea2c2c93d000244742c249a587f2399c86f96208b0b2fcc771925b2aee562c5f9925b04923b8c49e95e90b0a54c4733864b1396) (q (ReplayFast.packedGroup 6 0x2c343f885ef0b0226f44e58ec11f6601e45dc85bd0df22b3c225865f0c72595c85d85628b032c1c29d8e6516160f6435888ed0b02112c31c87230cde0764534859b9d362b3a2c0caff160e3994585853b161a2ee44e48c9d1d8217143f88f851f6622346ed88ed0bde0f6453589ef0c960e5c2c0829b0e1629a45828a89159d1606443805511ba260c49a871b0c5e551c6cb8e53249a11f46b6453b9aea212cb0a8ff51812180c420409b912e415c2cd853b16322c542c08b1f0eb22c4444b809b01122e9c489898d13964164b358ab906e60bbc4b889630f562b4437c83151fae419c1f895771061419e620906713be388e2648bb71c45416658891a31d3d388e6e4899e974f2c6458a8b1f0eb228cc53789f311fe21844768ddb18863f1455c837303ca0bbc8bf81ff18de090422f956f178221fc43d8857008a0c2c6f3453b912e28d471188970a8e166c2c0808920b22e744fd8a3b14ee2cf43ac9315157a0bbc4b1870f0e2248cc4c689cb0f5627f4ad992ff0a7610045d3523383ca0dcc31388ff10c223b4458923318de0904185845f10ae21fc962950ea62b2e7436194b5139656cc1ff9314a96b1b0c5ce86270a8e22c41829315a8b22b5282cc597112d388e2cd951f112f166c2c0809b01122bec58189ef14d628bc57f8b01161a2c1c2f78759112e2adca27837305de258c38889e1122626344e587ab13fa3f8c8a481a9297d27863ac89630e221c3c17783730c4e23fc4308ddb0cae278468b8e5303fe10fc231891f124a222c42b805508060c2c1eb945e92c7258c6df4897960e1d642f78627145e29ac4f7822f0d86225c58288c1139623e46ed8d171ca611f47119459159d388e18283ff06c60392460d3f510622b3c1f88315071231048338fd706b23abc4ef84c91b9200f244bc7590bde189c37d80992a8e3d4c4e589cd05ce23fc47c8ddb131e194c9d588c08b03416404d8089108e39f4bbc86f90b361602364cdd1217516067118847262a2ccc5888b9d13f628ec59b8c13166a151c3648abd05de397c44b896119de0c241858c4512ea262c7058ff70f5211fc23e84db0b014c56423931516322c5cad186c92cd54c562cb8e22a5c32b0c1b99794a5a30b9c3d34e23908e2c0c7118b069cfb39f440c4e23960a1d4498a86c99e5e3cc204dc59b0d923fa4711809a8d931b2472b4ccf88324a2a364c59b199e1b2482b4fcb9f964a2c49f8a3994720c740a392e0a517051495a8f629f97105cae38419002e56c2364c59b199e022436495210e1a3f2c4de8b8f247217044d94f638106180c70f8f629f971c3447f8dbf25162c445ce8abd1a4a3f2a945c70d11fe36fc2d2859715722a7c8d1c6c30115387e26884a4999f02245818b01160e0f6466787f3160a49ec7fa928b137a4b442de8e1f1472302430181452562468a51cc78904fe28e4322934789a21bda945c70d24963f1455b527b8c024bac2678787172e16ec914910d076a1bca8d1d2b513393f1636197329183189c33d867d1f8a11fc460891e9feb105c9454fc58c4e19ec885847d08c5333e38683d90c4e2bec5178a6b13de2e448d189bd11fe492c6608ab703be333c6928ace9c473fa492d87f11fea17047e28b3f2a524aec7118ec09f8b5dbc2cb8fc49f97189c2a38597166e2b545c8830524f53dfe914910c999f376c47c830525ae22c42a6854f1cde217c33d875b111d166e044859b0227213408993468b37395c77a925b0fe2166c4f98a6f1466524c7bf8afa8b373bd492d859b1dea496c3f88fcb01122c0c57f8b010c4e576ca5a84cf0ee60c5461a8fd7010237240a385bd1f4e35541dd89b707e2333a7e5c0891dea58d47ef860d0336067c0d085eb1f96395aa1ec31d1f1a496481180baa0370c541ac901b06bd3f2e92d87f11f96524c57d8b111aaa26dc63b85a51a562a7c56883152e7d3f2ea1e8fcb146a151c3139603256a165c4fd8a3b14ee3f0cb408ad4a87b2c0c5808627287a4ad4a5a9681862a0d641af8389044d52d61ec8aff145e29ac4f78acf296a0c1403c83ff1f8630fc2e389cb0a9a153cb3fc8ed10c558d672b8ef524b61fc4b1a967f13e629bc51994931eff2c545888b131aaa189c4de89b711f231dc2d28a9f1efe47e45684f7f8fe20c141ff83631f863dfc19e882b199202a4825567fac6a3bd492d859b9f9628d42a386270b2e27ec51d8a771f86166c56a5657905a20a41f8874f0405166e2cd91f915453f0e3f8830507fe0d8c7e156359dea496c3f8808915f62c0c57f8b012bb658d418a8fd72cae272464e8b8f1aaa1be42de8beb0ac63d34140841321fd595e3f88d0b17720fc43a78f6d04062672b1acafb15fe17bc56794b507fe16f4aea8beb25621be42b18f4d063655e2aeac7f12ba950f6a1e95db2c070f642cb8b352b6e3d1aaedcaff08962c141ec8bb92b6f34c46bc558bab4a2c3459e914516ce2b8c7fe85c1060a4a3aa1ed5292a462d04a1e8f46aafb31446045579810605142da85bb09ea3e9c91485e9077e05cc0db956109aa0074142556189a20a0403e54b595f62bfc5858acf161a01e4a1ecd311d814d5e7e28b12a5075b6c5704ec39d862c32903c7f50ff22d9a824c7f9061a41228cad0f5213541d64ef85b49bfb18e483a4d998df63bfa5bad199153d02260448b6a941b0e1ca5a49b596921cac5ad486b941a) (ReplayFast.packedGroup 6 0x3ec2088413049a0d6a9aac7ff1fd213445f786f91efe4ac42dc85eb2a9604fc13f86f705ba4c441dc83151d3e451a988c2b107dd2fee13f95a71b9e0ac45fd4e9f8ffe27144db8c772bb125062c0809b2aea25047f48e9f12aa4562736c2ad26a1255618a8a7501ea0e2c84e85fb2a6a4a024a0c94106a755bc3ed8955028e558465483bf06a620024aac6470c8a4c8a4a0d5772ade1f7474d8e6d2e72451ca5f831d06364d544a0895512964c444b85577aade53ac3ee8fd70c8e4c8c07781472ac2163c65483531b9d55d62c091a32a5a45647f4552daa5a55bebbc8e7caa5b026ca90952d0fb619143239323028e55846e78801077609fc2ff8426aac3205ca2484c91b9154b6a7587dcaa430c5474d83891fae191ca878791028e03ec2098ca92a3f186c1ad550f807a00fc1ad54eb86360c7499194bf89a252fc5cd881324c952fe32f95751cb116062c08e2390a2421a2c0c5810c721caca248e23103d52d66e9966088db11b43365493a1f6202a9c2c4cf0b714df62d985bb027e17a2833cb672bf2419a9a9c70327514b1e5ac8ae115921d4477f4f29967e2afc5a38b4105de1fcc3a88f2892af255c5a95209a73e2af2736cb331cda2cda886d5b91691437612488309e4b20a43f88f24a0cf2d445a38b67159225c45704fc5828e109c00996250776015ca964fc38786389a792d06715c13b0e51c80152b8e4a2a75ecec316053a7ebb28b669c5b2f840344bfb8e9a44345fd4bef89a238b4af38b6f2d1e430251ac7371e4927f603280630e9125ae1778f5292af2d9c5b08b5b15c62b2caf98f750fb357dc4b58db68b0318e439684c916de3f84716968f097e16ec0a396ec8ac72fbc213453b8ce60364337409b8112026c29d8afb1622158c2c09493163a0f644ab8ad10b4a2a7c3ec8b171b1226f46ed89fd1aea212cb0a88c1290527f658b8b15163257dc5da8ab88fb318e451c87d90832520c3008ebd099e1e1c41e872f13f9255e5888cc71d3d1f6651c92eb2516520a2b1c53b15f62c4458a809b163e255ca498b1d1d820f644de88ed0b4a2a7c2b187d90eb218e458c86b10e4619bc0ec8cc714d22b422b1cb1d29263b044db8c770fe220ac1ff856292af14ec58f809b15f62c545198a6f13e602241cb8e651272255c1ff830506c628d458b862f0fee4bec4e589c913a223b447c83cb111a284443a90e9265202b4104820710be23644418f9784d6444a51ac6390e5628d49a988171c47277c13c96612d2e374e2d783bc946b1cac8d8865f1c4651224abc53b0136158eaae8ad08a7714ec2b18a348c6728e4975928b14d9158e29d809b0112158c3a789391f2e255c59e8633166e35d44258bbd2c2a180c91a463396760f6453b8a3b13f62e743a78fc50eba1d6c6098b8f0c7226f44db88ed11f218cc56a8315082a42ec7eb8203132d18ce2a3830506c64b5c457832b111e18c4319920892af1d3c3ac90dd0ec6255c59b8b350e462fcc337929d0dde1bc491a82a1028a5584a7c831d2af23e340cf97929ad3093400b9163267a4d546e949399cca16046b48b61127209226b4c5811cca24e47ba49fd986a35a437b49398e5618e42c086b721e219b42348473270a5124b2e45638ac6272c4de898d0a76026c7cb8089173a24e459e858116762e3c7e28fc2927329dc51d89fb01122e744fe882b25fe0ffc2008ad5170a0c5449c8b3b1d823ecc9c184ed17821c2c67b8b34927327f40448b9d25fe28ec53b882b0802222c49c83ff15aa0fc47328b3726fa2af46db82ef0f56139c96353db87ae2f029bec31507120d649be80ed04563a6a9bec3892316085c18a83591d5e3a6c5308cf7045653ac9bcd25905094c569ed866d0cea12d415682a10cc218ec6e7803aa55f0fec1738438a4671f446aa518b862a0d5a833cb672aa24fd282bccc715c5158e2b188f901363e5c59e90672aba2af41b98ad5282a415a833cb3d11f2557456a830517ca468c5514ba788fa4de22b1c0890136160429d92af174e022404d853b0b2e16047e28b9d0ac646dc55e4fc58df21bf459a863914723af46679234888b11f4222867a9f872cdc6ba884b2c2a230491a4ba7974e23e429d854701363e5c4fd8a3b14ee2cf459b8e65167621acaae8ad49f2f165c29d4d578d6237f25d3c53b0b2e3bd459b486b860a0d8c4358fc29183180c44bc419108114ee04d8089160614ec5d38913131a26f44e588c10ea21d6c3ac8b05161a18e42c08897161626cc57f85c50b8e0f647cb8ab706e60bbc6ab8e969f2f2ed45178a6b13de2a7474d837503563ea4567843b07fa3c5a460caff0a76230455b8db71e62331c56788972eda2c3244bc581112d230657f88c1161a2bfc7cb8bb5153923065dc88c116153e5e0d58375145e27bc2c08b0b112e26ccba6937d294a1e9c3d285c7160a0fc4173914914724bac0bc8c08974f022404d8b030a76218447c8ba716061d6c3ae8563156e0bbc7988109156e0dcc5178a6b198e2b3c7cb92d7231608fa460c5ef013223045824ba7813602245818ba7161a23e47e2955d20b32adc1b98acf1f2e415e1829294974f14ec2c0889716160f646ed8aff0ac62adc6db91b713261f3443a867d2e0a331c7cb489796161be437e8b050c7228e475e8ff5251630222c0c847085b415421694488ac72ed4798453b95fe2c1c7328b0b0a76))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x255e55a8aed12e22b324a0d5e32d4d166e06b82550bd6059c4aa89cb1bb6179404d86b7210e4fac428859b00065c7c5288ab52bee2b322cdc5fb0c721cac87887dd1fc207240f985ab0b3517960b380d704aa17ac04d86c31dc6468caf28f0512aa272c4e888ed11f2376c43a8e9f1282565c69985e49283035c0b391a31e0a1b0c12a85eb1f5e4b4c1b0895710a117967718bad0bca345c23d859101ba504c4a04f0595f2450458697431679255e7718955139623b44ab8e9f95d62bfc55183c51aa5255e4aa89d110ea272c4ab8bad1d3e17925d6cbad153a47945724e9f91da3b8c2d28a9b15520f147238e498aae0caa4abc63921e206c40ec91b10786255a4aace4912a9255e7718f831395255671a96d31061059e06b809b02ce21444aa895722a6421ca03495781ea0e2c4ab859109461fba4aac16710a2581a0b3c0d7013625546928e252c365c6c0b383611f5e53ea0b3c16716062c1454e8ae503560f14bb04e2581ea0e2c3f58f0512af03d41c596012b09255606b8d252c36349406b971b01ae026c69282550bf6255c2ff8d9912aa24f4acb8e25239a2b92712c09b01ae09542ff8d991a4a059c4aac0f5071616444aa9601090a087401f49578c721cac3ee90bb1fc20c5c268932292ab0d6c1ae87db062e0c6421282d505ba4d1c03f45e5ae2e2a9c8208aee8b370ab48d84353966e2cecba68b3486030a141de40d781ae0d4c04d83010bca57047f48ebd12aa419c2cd85eb1d3e255a6ceca7d12d716ec98485b48b3744342cd900a92ab035c9a845e581ae388a180c35301ae569442885e50136421c7f48ebd2c0e255418085eb12d657041249219136a170471249b596b22d7c74c8ac886030c542c6858f181a122407e9535002a09ec10e83b906020b7a22ac0fb2645035e1a980d72ba60d4c06b809b136a11546ce85eb0bfe03fc2c8847b2055326e6ed898f1a2a326c5a5502baf1224e44e58ddb20562c0c5808d17160d40ae1248edb2056450c68b9739166d40ae33d8b3e9b3b163c2c08a7d01fe16ec2da8085261111564da80d706a6179404d83151d36349422a8d9908223ef42c58d9d12d72d4c4b58b489b3b026c6cc85fb0bd6012474d8d9d1c621f8c73e84fd095a14049b54fbda05607441af4e31896211447de4d9d88220c5476d918b03f60b4c1dc83c32a9209246ce9547169a3a645604d9d84922d2c6ce867d1c624b82745c6f9102a4e8a22ace9b062a163422a932303a20754244953522f60ee4180c2a9060136662fd85ff2c1135be18a841120f52feeb218d96936b035c1a9809b136a2c345fd91a32b552fee4aa8a7501ea0e2c2ff9038936b0d4c06b8edb0136468c4aa910d136a2fec5a98b6115c62b2c5ad8f751b312fee2f58955049244343ec836317f5326e5a68ac118131bec6db4bfba21a09243ec8edb127227245fd87f71422274443a83ff1ece27344c789cb11da23fc8a586fb1b6e19547f3830521d2288c0f14bfb969625c456149b58b362d4c4b5cb6115962d6c7ba8e988b3709242cd87d995b62b7474c8ab28b370ffc2c6858f08f6037406d824911f623e460389cb1a2a3adc5a540db86c635ba06bc3530136035c3ed863b0c7a4c8c4da87d9028e2c0c57f8b0d160a112c2cd87f70bd617ec2ff88291812272c4e888f910ea036c4bb905881b7051c2cd85fb0bfe302454e86b901b61f94567896b07fe37247d484d507861cfc40f4bef83e219d206dc147071203ec3c880bb0822104c06d85db2c491f6606b863d0c761f6c1a9809b2646051c2cd85fb0bfe004c3ec89770f6626d631d863d2646051c2cd85fb0bfe004c3ed80ef01763ebc35b9087023a25ac6e48ed521ea12d24bbc14712aa03ec20880bb077605c406d47d981360d4c06b863b0c7a4c8c0a3859b0bf617fc00985eb0fb61ae47b787e506c20e241c6896b1b924c9c3ec496b93be205c1388dce8fb3051c6e4881f1daa0f9433a80db03b202ec06e97831272272c3ec83051283502456a47d992821f6249cd0dd12725e6a4a0c8f9282524e686e8f472f911f6656d8ad915323d1c64d8de68b3716342c78ca70a4a16ea06bc0d71d36166c3d9c38f1f5d166e04d835301ae3a6c3ee831b063a166c2f585fb0f66176c65285d90a8a4c8c35b846926291ece3ee831d06364c8c74d83030c961ecc37c8ca5027e16e4229859101ba25045a98b6115c62b2c4da89390fb12506124894127ea0ffc4e588f906c60cf24a0cadb15ba25ac55947b38f66207c26294488b374c8c2c6844d08a642a42d985d91d1641543f18fae81af035c04d41b18bb6277c652897681af1ae43ee831d06363a6c7b787e526460e3406b85810bfe06c407f8591089a19b4652881510264d3a2c0c58d0b1e114c53e85ba86a7026c2c0894116062c045838ebd161a1d64a968ab706a625c42cd49418b02026c4a087ff1fd21704aba8bef0c8a191cbb485c9028e32a45fd931325fa20047d38beaa5fb051c65485eb0bfe558400983c32d5d2fee208841325f92fbe2c089410ffe026c5fd8bef101e5da25f7c09b2aea16044a087ff1fd22fbc24293550df216344aa957697f70c745fd55a3855e07e2abbd3130bd63a7aabac9410ffe4d464288c0297f717240a38ca926a217fc5fd8012a6a3051c654858f17d655e47d38f7f26a2458aab0c7ff0fe2389caec54bf863a) (ReplayFast.packedGroup 6 0x1e52aa4cf6d0136357495886ab2946010410187850029528ea5186689843374c04d8c210c82190c31f952d0bb21a142a288772a5f0104a07552d813618fc321864117d616ccb208041297343d4a074c219842026ca5c94b51d361f74afe86ab090e4ffaa91c795259554863a98b04a1ab435459e54b98136309c35594b8a1ff1a5410f81cd21fe50ba610cdd301361ab461086410c8618fca7185d90d0a54562a28877008200ec25754e397d616ccb208041007643d42574c2181361ab4a7187dd296a57f42438c210d2e086425254b58bb251244ef85db173609e4a5a54e381361ab461394b98fba16cc2da94b92bf9309e3ee9437184e1ccc40f54c587123eaa610c9df08a616bc3498c210f2952fe5cd8e58a973114c0a2940b8d2e3c743495407a95616326e9cdd310a2316c04d54038a52149434953658bb2512474d9364a7471a5429686969ba7026c34f86372806374c34f86372746277c81c8469270357f43ee4dd3aade1cac8789381102e271c6e986f4a80718dc0d893a3a70216d409f8ca50cda541cb2053818e5646c4336847328914dfe76b96a4a6fb106420b95c71ad2005c49f801314da3f94b52801f0c4e1c3477f520386c6480a9b5c5bb028e0ecc96387dca62b106420b83f12b8e35a400b801314da3f94b529315003d3cf6361838d1e794d5e3a78d94a6ab1494255534f808e0e34ac25327863645ec1dc83c1055258ca861d0c3155d4c5e31786d2a62b0f6417782050af116065a88b6715c21604564931906c60c1447d8205180e19f43e68c54a62723ac6e7831b00fd4c265a88b4716be258c5645047860a411a97ec63b0c7a01fa972d79916954b865e2807ea58f18ec31e8080978b0c745e2529d840a1d6462a528b8fe220b46988f68a4330d7c53083c0a3bf0ffc81051cd871e1fa26cac7f11b2907de15781f6a34f0a9498883bea3171c8c31c929ca2b32bb45778af915e6157c57b51538c7209e493786f4a28f40e433684f700d134d63f88d34a2874d5c58a50c3954e2aac2af8aa4a0cf4ba421a50398ce20abc33649678492259a805cae325062b627dec30506c6524a6aec255028a3db495a807c84ab020c0428e1e8137026c06b85fd04aa5a742c7847b091212148d38847109643e47429163082e28e479a8f6d0e9e3c7469c831b2a0e500c86095c11db60f0c7de80ff23463ca46ae8b4d15822d445a58db70ab2262a6aecd1512da32747e288110ab235727e2d2c716bd3ca6ae08f2916853ef64a08d25012e01243f184b49d0b02145fe841925163d5a712c0852af1112e2258b02940f281c5238a831785379e4ff8a3f14f62f0a3a4c5030e912816502899c975b0d9c6f3494181ea0e2ca8f909c921b0bdc10b826088c35e1c57540d788c209542f580d7121a36444a089772b22586c0018fd9156a2b3496f8fea92ef1afc0454941af12498cada89411fd627244e88c9d10ea51dc2e08bac921b026c23080d71cca3894bac44f987123dba230c97701ae026c35e87eb022613e41c784612b4a24348338e8520163ef42f5907b1392327402f931716013ef635e87eb022643042c7858d0236122424284b50a8613549be490d82261af411585fb0bfe2434a8393230c7635be23490a8921b0c740a380ef002602ec066874511d63e9c4cd8dc91daa3b92475d4e3077d16065a88ac9121a2b82115c58f0b1a03bc242822b101e4c8a230c09b01ae1af43f5897709f20e3c08983610f3635bc82c8dc50bd617ec2ff8fc326460c740a380ef0fba164405d862508f602f42308b5315962b8c4758b4888c317241f886c708c21fc42c08fbd0b8255a441692df156d3f0e32284d12a961dd49724fbd8fe2172400983f104fe20b47e18dce9b8b43042c78dc5208511865858b5114262b245478ae12aa62d1c182820508c24a5447b8cef19e636fc87489e9218525de04d80d70d7a1fac08984f9062a3a6ca2d8fc512ee38c4ae98489090a0104a9a81d507723ef47d3858b0b66430426a84f1096925de18a863b0c7a4c8c4bb8c0c9f8b0c5404d90591fae303498e897792ee3662675d32301de16422c0c7f115aa4e0455e44f981ae13e45868b3d0d7e451a27cc58109f2026c06b86bf011633ac692884d1b3a56944a085eb1f8a450c5818acf1fe60ffc81c51439db6450ca044f4381fa458a2c0c09b01ae1afc045952120b233ac42689411f8a1fc42c085eb0bf617fc40085c9063a051c00983f105aa0efc41683c31392327440585c1207255a2400d32301fe3d0a2c0c5811a722fac7d388009f8b456458548018b1e160469c80f90b920c744008fc505aa373a8a3c08b228d452e4058f691aba1c0ca9150dd96a22cec5578ae116b206ac1b690dca2870c141ec83ff06c6453464e8cf3123252e440550dd87fe245a82cc31b23bd39961c48d6097032e0432c44f981ae1afc04597890136035c35f808b1cca13e46b795a51b3a17ac82c907b9fe65e6c41650599282272464e940b07fe40e42d2937f155d40e654e8b0b20570f6461f4d9d8b1a163c2c084891b3935be6ab8cf708d254ba4a0caff13f628ec53b8b3b15aa2a8c1ff8305298917963a2866c8b37355457044f9862a0e2474d8d6f0c7618f4a87814701f61e4405d8413297e58942fd951482cf12cc25884f90a89035e2f280d72c3617940b380d70b362502528d67d15e5)) (q (ReplayFast.packedGroup 6 0x10401d8e3089231e3403f84871f9907e6089809b05a61244a8a81f88923026c08982d30032051c5f580130b761e2c26784c1175655a2169c41727a107e60fc80150136190c089878b10e107e6089809b03f2190431f8637008200ec04094e3198612bc121c4fb0a8907e6a9781f92a464f4400b41f98f1612443494113813607e412186410c8618fc08981450342350a089c98705a6044c04d86a5048618fc32186410fb607e47ee85fb1282281400984111f3d2816321864114093f763068fdf1fba14ac290852f028e589434c93792452086c17d911b00ae1f124c3c2d30226026c121863f0c8619043ed81f90bd6261c0a38dd3010e23ac8a5cfa51f4e58da4cbc637091a38c42c887eb023601224c3c6370c86190453c94cf132e261c4ce894b133217049a942d381361aac1694e2791f2036a6e9c42726f10b4e04d81f905a614ac246860c85a7026c121863f0c8619043ed81f905a6021c2978081028e4de4a96842685a70b4c30d94bf0d310b4e6e9942f0d3201fc1698bc49ba73a0416b92e09a87020c03e831d26f1166e3f88e271051090e0fc85eb0136374c3528113224e090c18d8d43002a17fc0a281a1033e3e341e092b521fe3c6c1e181c70e9e496cad28f251392327472b914b10121be48844243813607e46e986a5224e044c121876f21c2267ca7c813f0b3650f4243952ea80f0ffc570459baa465314a1742438136374c352811303f254840418145287a54bc1218453224648a47d382852519090e04d81f91ba654840418145034217fc49b81130d4a569489385eb0d261a5ca03874f03f608942dc90e7048655d479289cb139223e464e939d0b35548635291272a465484a978013272e2f12a90c6a5224e006ca9051278a5614bc3494dd3813655b404d95852f7e449c0fc958b028a068403e95ab0d56374aad5d4b51979374e893958b01365efc6e9807cab471d4c619558b813607e4bdf95152a41561604d95798d565522a90c60d2956502aa1ec19f034250f29bcd379078153163c2827f0dee2f142688040a72f0b4c16b8694a24f07e404d80872f6e14ac29786930d5a1f7474d89da93232c4c56b89911549324658f8ae313222ac24dac9b5168d3086a908b06933f09e439486f0859b449c5a441f9813607e43528113059a190c31f899f028e2fac43b85bb2452021c2608c20933f53144cf4877828e21dc5f542cd813607e43528c911a860b340429396859b026c0fc86a519220c6c08982cd2af2548a9ffcfa70b693e960328fa4a69f4ca456a4c91813607e43528c910ef2500c34985bb092244a2648c1f902260b3404d86a52a46067420981452af216ec18e807d08a64ffc648934f1e6155d65ad8b490c52562a121c6a517b619b412187af0fcd55a69148c218bd20a140ba8dce83f307e4610809b0c86190404081470b7614942948087010a0b3421386ab2a5b1a641a587ea9c4b133c7124ec98c521d4c65a4e258f0630d2610c80f1841367e29485251b49347e13a83be98430b340fc97bf0fba57ec04041f9813630840fc863f1d9254b40a388779a3e21da0fccc21013655a434f86ad1c4a55d418d801d013655e4bd881f900ce48a46cf5575813655a434f86ad1c4a308418d809b2af20054bd895a3261d55a66109548a147428c565459b95c255a42cd4e259c4a5456355809a9c4b3084166809b2a465454ab08145013638942dd84532bf954560a29514aa47502c30d8bdd0d29545604d85b50b763e9c27a84d10bd254bc0b9831d036f23ac0db4c2181361aac04d8c210c6e18fc32186412a5a1764661951498430b3404d956d184152fe16e8794996b1fdc65a54a3aeea1f6265ac6d1196a3ada610d7bf18421f7474d83b30b6a16ec2ed94a32c62114ca9182dd05b21a6aa51c3b1297e503403e92e2984354bc3ee94a30766176c2dd94bf08a65582166c09b18421a940898f6d2aea5314632956d059955d661081131eda026c352899f2aea021404393978ef221c24cfc6410c8618dc53c8987132e267401f899f008226644a585c10bde4e5c34c55758226026c35282cd0636350c00a814524b20eec1f7940f82ea16d2166c1131eda026c352940f2a5e528ca038453094a16ec3bd813f0d2a17a4166850309f61f12a97c03f00821a5aa51c5b30b6a0514a0584530081503e7b694a30ede3e2c524813f1915501e089922901361a9434b86930ef63c7414281451f4e0ef29b2c48b281d2e2e2488b8a9d93026c32086430c6e54ba6e9c4872ac1308604d8dd326ca55d4a038f6d1efe4304a628c211f32203c91496312956116427a85e9250e3b24142540781364d94aba9407092a1632a03c5d9280e18fc43b94c4a80f1764a5a8877280d55d65f59407298b19043218d38a80f1f7418d9406a6cb026c61093650fb619043218081028e3db45f5925913bd4d966108087010a374c04d86ab091621c4291957526ca3db4a62801d1986503aa62d0c109054d96aba809b1842021c04286ab2746500c2ed9365035e53142dd94f51ea23cc2abbc597162d55d6610809b0d56500c2d9554990a21f922bcc2ef0af14e061828ad69843374c04d8c211eda4e0432086432a5f430487c952ea70330846e9809b2a923dfc355938129473db46ae930f002e005402094a2aa93308404d95490d564e06ab084872701558634b869305b6) (ReplayFast.packedGroup 6 0x3ca452887d91c9e44a2794c3d91e51393e7ce8e4f15853e761b187f327360f641828f9ca2530d8c5a1925715891f6656e8ad70fb21d4456d4353aba60d4c5538b330b3e2c521a9d5c1296e116c913835316622a942cf8b1286a745445f389bf06a644a49cdd15117ce26fcba652e587b25e12913caab166e167c58c4a97957a2a5c2cf8ab8a2532aa42cf8b1685d318043c384cf05d216ec32291289ff7004c00b803a82db06bc0b694289ec702147b14f9d9c064b3a6c3cf631ad132ae0ef8d8694a32b04ae192e48487060c42588470aa62944000824302121fac1c6968d1956163c08c857108ea3e72655c24314a200043f5838d0306212c423968d0212154c9f38f9c8487294400081831096211c655858f0fd6037453e8d9d06c216d4b1f85bd05123aec1218af716762b84557830d07e606ac19e88f91226358a75dc63927b9090e3f583610b1e03741218ad515d648e418683f31d764e6a121c6c70fd60d8453289bd136e270c121863311fe240443a80bd0ae2116c7fd8aef244e45445764ffba7d24ffc7fd83f30e1a2b5a9ffc3d9294a1ef4ac681a90372028489753e99556466456e4cab8306211cb2893e70306212c77f8cab1f894f9e52880010306212c5b9847526a64f742e98571010a585c31c92c72b26588c4224cab8306212c52880010fd60d8477f8cab236e3fee1f98ad915ae189c7fd5053a512019c7ab964b245655cca5b4cab99563b8c8295289ac7e50ac8ec52138036007418f8fd6a0a72b9c5668a9b01c206ac8e24a518306212c42385fd0c02294482991a32d19414e084855323463e7435b93529f3b48fc771968925121fd41e493e707e65b747ce90530c4e1c345c889e31446530c90989bd014e23fc458936b0886194a9f3cad915ae5d44559537d819e15c29b5c36307921fd49ba92cf298626f40a9967e94a3060c42585fd108e20d4528936b0c7228c45b9536baca23bfc7e291b719573f146558aa715322a9431383631ff532ae6558f158b3e2b4277fcf15244e1c345988aa516263bfc56b4fc596222b545759239154636141e489b911ed294630085fd0306212c5288fc50d724d4e5b9847527ba174c75191cd8a8a12aa528c183108e212c2fe8a510d861fac1b095c1222e473498acaf724a72b841f98344a39b3b6c8e6511796222b545758aa306a6445c6c251cd9ff646de57390ff8b3e2a6a7fdd375137a270c12188ff10ea02f42b8845b0ca62a948cc8ad69f8b012435b8b7326ba174c2a24f1595562b7459b8b1915e63bfea6c919894a357045288ea5ab823b6c7e28b5094a33b6c5288ea51ff63bfc78a8aea9ff72a9c5608b1515de2b64a6c805a9dff1d44ac38eff156a2a5c655ccab26e929465558add166e2bcc5288ce32331060e6018182989b520c2cf923494cb593cb73893f8e1a26ca319cee3137a0ea647692e0868b2bdc59d8ae1155e313458e42539366090e77189bd11da39ea0c1c24303060ccc7fd8253118210549758d6884a7090c0c18ffb20be3bd48718253108220fc97586030e9e4f9c7f280132d4a005c00a87f5003e46dc843927e84a73fec20e8253107a00043c387e700260d14532922a84a710741f8860110764f9c7f28013246a5a9400b95992656479400f837f060e244452a8d6b0c7224fa0c1cef50486060c460956f1472416412992eb0c6635a47f280132d4a005c00f8e4f210e3f2a129c243030655bc77a8253107a1e1c98a42538c024c520c1d0e31dea090c3f280010c06060c300883f2eb6094a0c1cef521c65a34771855307e2421c3f492892d120d841c796dd02123e7438691ab00ee4fa40a980a1030641fa129c841107e4bac30187891fca29b400996a5002e4f9c99e9253003d090e12180870c025854420883d0a5216cc2dd942b04a64dac1d983a9076a1f748e68f2f238643fa8e6c42f0e860bfc15981cb03e9094e121860104a5090e1218ef50f2620f441f8603002e004c00a92351302007c9a991cd1e5e4d0498a51cd94da005c0098015003e1d448e690870fca1b0c9be535387e2438c20f93e71fca417c1e486fd265650447d451c5867a338ca52514b883e20ec0cc85bb238a25aa121cef5048537466968aee8487090c41f84170836438caee8dd11e5e1fa487f83611dc602f4ba4968d0ad616f41ec94929ba3106c8a542438e9e0b7416b88410bfa37441219341801a420a121d0ff019e1fa408e80bd06c2417c3f28f2f04861f7418190872b821d0c98480d90ad616f42e985ad0a8a12b4801801d063e0ef41e1911ba1f62042121cea325fa1d0c12150ff8fca43942b8911b21fd37466e891cd210e1f943a180d9296d4b861ec83288487036425682430ad547362ea881d001a4c6c2b94dd19ba242ec8a5cc032399446e3f28c890ae137468438dd0a1ff1d0c06c4fdd8f0a4d02608c78318213e7e10d83891f6e3c7a502d40308a6502a4c3c6ad28b11306268922a895f1e1437b41f98136044c0fc8603083223047a788472ada0c060a284190c06020c2da93ff24520c020fcc113013607e4352884b1aea58543bb942e83f3026c355811303f2180404d84c1095e006c18e8147002623ac20b8a39289a211c8a544c18c860c6c00a95c70f1a43fa257c11303f2180404d84af0c6e54bca058017186e113434a8219215112be08981f90c02026c24880172a5e))) (q (q (ReplayFast.packedGroup 6 0x2b2292bc14312d5489e7ce858e8dab1f3436a52198f0220f401f8e1e93fb18dca018ed50cda27f48a35201810a3a92894c6410c8601f288dc66701b144666bc8af0a22f1e3474350fb99e632741d293cf168d42d69ba8aed266e2ad2807cb4516c62b1c57a943b15bd402677d8ad4a00f4dd45754fc5a01e2d8a7dfc6010c0629725c5c6411716005a282c4170a0a01fa77fc31b2011387e2ea885494cb18dc237950714ca1f726c3cbd127912a5e31b95070cda40e43ee94192b3e299618e952e8c67500c321950286f32d5c5a2870316c5094e5a383d92df1060e1ec9174820b2d5c56f8b630fe60d8c04bc3d9259d00fe04b803f0bfa2e3201fc0970d561f9442394a7145a0d8477a810503061b1c31f878117a61a4c34a848709160d1c0e7803f016602dc2b8856f093a16f4a158a3105123d3c1f8861b032604841a28eff04a63f1453289b7138618cc480887507b23ea49ff8a9a8307041404b8a2d0d560de40c1878b1b0e50c41a5884483070de404b94a70d561f944238ef52b82041451683611c3e119cba4896b1f3a15bc2de942b0306050c009816d0f1a514c9e8861b0d32127409083f10e860fa41a292d9204e076431941838d5628b4a5395c11c3e5d242b7942b0b7a119c4b58f9d1daa1d0c1b090532456190c60f81d3030607240e7818f0d2e0fa424e82b302420b8488b9315204e270c43a92db07b210ec0d5967b15350de604b94a70d561f944238ef52b82041451686010c0620d4a178e1f08ce0de403f8643183e073c34a43798d5628b4a5395c11c3e5d242b785ad0b7a116c0b683611f7e42ec692838b0c4a0de4ae095dd152e2b245ac8b4715ee3f2e9008a28952f409c4de89c311fe21d47e583c9152e0bbc21d8d19154a06ac5984fcba16a2bb27dfc56f0b7a116ca5395c10d5628b41b08fcb0c4a1f6c05d80dd200e468c7df8b5f15c22bdc1f98d729f7f409c4de88ff11da23e487d8fbf159943ee771833d07e6546485ad2690cb13f2ea1787dd28161a5405b849d043259d270fc3610ad615c42de85d3017a151425a945b023a094c98a4105812e1aac77a8a2d2ada387c7e582d320c202143c5848b286221c4a378fcd044a1f6ca7180812346092c0a38105096215a405d506190ee414e8298467007601040b350538ad6174c7c785452027121c2554fcb9c3e025cab686ab0fca18043018839106a50bc248831d028e16c47ded4e70ad53e760ee84d512d601948d44e1f812e2f4c3c0863f20b228e418e82e91492090c70f400d8fc6036400687429ee3086434c4f638d1a2b52794c1a908693a96422819912d616ec742c4531f99367e0418845033225ac2dd801d0c82114c9654d878f165bca64dc84b20c11f6632087dc8ddb1ddc5de468d860a0f6488d425782da4d8a115c41b2899060e18b8c1e825304a491540fba8a603ec422841d24564404094d2551b3e49e207dd4530f161a34a589100812f060c423884b0456025c2fe8a750b1e03ec07e8f95181a3494acc916323ae478479a82d71db657043a7905323b652dc62f93090b7a116c1e18f29102226f447f955e812f08ac0c1884b108e349464d82570fb2025c1b0838b0fc6516c09486e317324bac26785bd07e20de46b986010b7604ac3764d7395922d1c8098af69a5f07941e2830728bd1bb61ec96e9136e270c48088752b1a10d457581ab15351b8e9308166825308ac04b945b03061f8c1c5884b1936349412b91e103ea52dc37684b10036400a04bc183108e212c1158c9b1a4a095c8f087d90fd6025c3008603107220d40b69727025234bc23380d900fe1be485d86250dc65b142de83791ae6036437c83d9136626f44e188ff10ea09145988dbd154a275c55f4d2f8ae252dc18c80af06b104a66968467095201fc06781289a5b15ac2b885d31462033c3228f8e99373ebc35b847528b629c49a94257845634940c1884b108e570412b838b1936116c2338d2d2e9215bc2de83791a5e35ce5a88ac9168e384c57b4d2fabba3b6c68c8f289a5b105474d83150c9207540e8921884af060c42588470e8657041158d250fd603642b580970c02180c41c85ab2e4e320464d825716a22d7c5ac87512611326e11586c9296d095eae087eb1a4a1d0c06c856b0b7a57741d289bf131e095c4de8ddb11da23fc85a82b5285615c476d8333019e3ca40fa83e91a5a01fc69791191ee210f41ab87db060658e422c858508f6153c33f93ab1b7e35ca640c3150b61025e000946f1d36025c0e892728ddb4a240c1884704561f641f4884b0ae252dc8e190bb0b761b9c37186ed108a0acc20d82fe8fb30ccc20a8a3920b24bac6c343538fb61162121c6010c06005a115c1831096211c121835319361f642fe8d9d234608ac75247d98306211c12183531936212c3ec8b1d16763a948d18c80993728e482c8f6305d23f921a9c2430306212c42383530bfa163c2c68e8508f63e746ce8f95045612148d1946722c6570469c8f29082e09ec18d8f3507721d3c1e18fa509aa16cc2de8811137a326c4df4f9d9472416417491629c9f0f647de4a5187b226cc182836321f50d4e121818310960d4c3ecc6b708ea4f749a98601258e051c2dd90f526a90d4e12181831096211c1a98a3920b23d8c1ec82e91f9635a4536801324fe005c7fd83050082059c361836326fd0d4eae083532346) (ReplayFast.packedGroup 6 0x309468c89bf12f620ec6114371807e2d8c5ae82d31d0e1d3c3c5954f028a16d42dd85bd096e30945f68c2284eb00fc5a28b5716ba1bec3148a8b141e17542da90830b662fac672813f08b6119cb208ed52ae60ebca248eff0a0e3e54292946f07722c6c45a8adf2be20fc45a783050ca61d444b08ed3173e11f4072425784ae1754ae087430b7a08cc01f827508b6119c06c8371174e29044c08a950e8e30ee7ca8a588e8f00fc3a34ba7882a52024c0c03f0466095c2ea82750e8603641b88edb0ad2119c22d95c10bae16f45208a95130202147ca8ba7008e5aa4a7a91950b752e9ea9d903f134633bc64e8653184a2d0254ac087010658a443b89bd00fe49fc4084a4196b22d7c5a3950915c10dc601f82d31d0e55cc3c585bb1ce2418213ac27506e2574ca5b4371846600fc5c68a5884eb095c119857104ea0dc401f823304ae17544c08e870a5a148ca1e4981807e095c2ea82330e8f1e4c74346d58b5e0514252970086e308cc12b8275019e175401f841706e23a1c18a82db2e590dc612b85bd0ba617540438545285609c420b80832b820dc4b1489bd1022201c1e18b9d0fe649cc1dc83bd0b3a26042d78b17090a0d4a1b8cae106e211161b48c7486e33b6cae0926116a2370499d42758baa174c01f8e870f16151413a8855118109d61698c37002a3fec2564257846616cc01f856b2ae63a1c2d9856b2ae6590476a8525116a0c6c7b5946f1f2a141cbe5827508b63394a2483770772207c3f083f10df2268c4d489a119de301c5cf86532a1a2d045a189ff14f628fc9c08ad7167e4f943a88ba6846700fc1b88b5704ae2bd43fd8b5d088a17f41838b730b7a50ac2ea8b632b9a0f3c4de88ed1bb6296423a94a70ae22d3c05e80cf0ea2524c197941f20721aecac18233158d095e01f83711dc2105c22284750daa1b5c2d8831d04ae52da1b8c5fd007e29643a386d50baa16ac2e985bd088a11d42fe94a70ae2033c48f92fd27ba1aec1b887e106f640921b8d5dd134626a464e8c07204e2d645a8933b06e211ec8eb8a9500fd247e3018601048600547c74747807e17f452c86d50dae111430186010bfa095cb3846d7882a320212bc4750ae2033c2d586030bfa00fc20b92fd08ca4f7454a86bb09460e4412b46d596e611121b8cb1d16a22b84564837115ed11fe36a86d6888b00fc3a38b57168a2d74314844508b611fc2de85d516c61fcc68c447f888a439c238846708b600fc3a38b4516ae2d7437d86290bfa2c6c59c8a4f141e539c48f8af5060e1fec5208b4f0ca648ec3a88ed312c233bc2a7854d08fe25d44c58ff7262e442c9e184bc948300fc3a38b57088a116c233847121ce539c48f812b1dc256a47e283f11481247e5a286030c02372409f899500d249cc1e19449055a2d8cbd89784888b00fc3a38b4516ae18a459c8ee10bfa154c2b585bd285617545b1874317a226f44df89b711fe23b46ed898f123e2bd41e784451482106c1f48adf14d2076496c4a418f1a5b2248fc5ab007e3b8420b8cab0b6211943a7878d0fb6116467d8b4e888b0f3c5a28b5d0df618a458d8a4f141e2d3cbc286550ea23c4422284631482247a3a3c6030c0217f43a394289077319c61d92b68e8f00fc70f878d1db60b5c41a87472b821d0c300883b0e9e17f49f385bd0ba615149f4845b08ce036437184652bba52c2232c5ad2856119428253e98b7a3b6c3a395c127d22964a99957116ee57744d1945919de327423d8655204e12b402397a0a7d316ac2d6942b0b7a2f142d88465077a1f6c1bb807f07861f8422c89a3135211ec64e8c07102219ec5a853e79c3e1e3476d88350e8e15ac22d96f52b8233bc64e86531aee2d04ba68b428e8f175440c881d27d20ac43a3520dab8233bc64e88071aed387e9f385d52b821d0c30085d30a8a16b4a1585bd0c0617f401f94a50032006c00985052bba483422d974901b252fc22d95dd14b254cca6c94cf1c3d53661798219008e098412e836103b257d48c4950aa41b2964067920d299f03b4b2d54a58c0618042fe94a5298b090cb8054a5a7ce1754ae087430c02174c2a285bd0bfa00fc65595dd294a116c23380d900fe3504a5fcedb26ba52c652c9533008e54ec68c92609a8350646a054a58b7a2964906841b2d91519ea0c9452a41b5774ae095331c3e011c25684b508f61abcab8920d28b3268c4d48c9d180e201c99d4e1fab8240f4a9d8b832f3d32ae01f84171c3e20fa520c629195629025fbcbf716a1514e2438458a87b12ac25680470d89264656b9519132142d664e90b4a8773c1c40f53e7ac5a180c30085fd27ce50a61219668a8331904321807ea7cf00fc9f384172d914f9e9f38fb1903e51241f18fb0a7ff1abc12d53e78e86180c30093e727d21354a248dc924e601fa9f4c47121054f9e2339082a79f333caa753c9933e3a325fbcb4d15de2fdc59f539ba56216cc2da84c902723e2cb61537f828616ea9a9c63920710ba63c384cf186a0ba298ac5d50e665eaa776ceed0cfd4c26379829f0f8930161fe8c04a4ff0f0c9394ba9882a2ea26b4c14710ee588c2dd851d0f8a0a7c1548dce97530ccc18a946f24b21dfc3be81451ad120166798c9d1dc62ea487d90b5100a356a5d2c63d03de19ba1d7c3af174a207a939c31b002a09ecae383b8a4cf499c40e45098a121e92930cb471c7e)) (q (ReplayFast.packedGroup 6 0x8cc56f86c514b108ce1838d8526d503ee11382f50b7a1dfc364846508361b1410b80fb1faa26bc13782a50466097403f87c50fb6128422c446588ca2962364cb7721f6268a362c387008e243224dd6a90722048a232c571017a126c02384b120063a8c76e4227a832089a12cc0ed0ad650ac17a85ab0b5a16f43bf85fd1d9e00fc20b86d704e216c42328fcf077a0b7c3ed830328ce11641e1805703f6004423d87c5094252dc2b88127017a0d8436486c516ae2d8c1bc82588d932d045a387f329251b16781957089372014b7a4253a702094a1d7d19314bd09663f992ce844f514c468821f00fd03ee17b8db281db03b412c80fb007e1b141138f950b1e03e43a38012844f1b14076825901f600fc42182271d0e42ec3c386e726fe004a113c843007e089c076849b08b611d436280fb04b21b24b7f80010e861e1c00981430b6a16f437183af008e29621d7d03f134633bc64e83af17ed210e07d87890e871b1401f80ed1d0d1b2651c89ec893703ec90c8f4f0c7e1e045cc93cd09351b1607682590baa5ac42da4669808e4d7224dc61b2a46126c34d40ed8bfa00fc52c803f044e11d433480fb0c02096430180130f1228e4238845b2e624d3403485ad0b5628c4b7e86250fb618fc37c886f2dfe03740768ee310aa0ddc41f87e107e2268c4d08cef173e194c19e8ad68cd300fc2fe82590baa56fa12cc0fb04b219a417489808cd300fc113847504b219a4238846708b603ec36286c9199e01f4000864723c222d403196ff1086035452c858d1d0e1f742b7847b093a1d3c0e785bd123e1d0c81f484381f6089c23386c900fa47843628ccf04b219a401f90b91085247e0f5839304bd22d6b7d963e9087000423a845b0dc6011c48f903f134633bc64e8bf7108602f42b785bd075f0ebc313865724d232bcbd04843a07e268c6798ee3116a40fc4d18cef207a3b8c313865722ea49a41e797a08d930964113846701f61b244218d390b1e478407f48438d9200fc52c46c98d8a0964113846701f600fc3648d390e8e0052364c22708e25cc4034803f08ea1b1412c866908ce116c07d86c900021b8c01d80470c8e00548f0891f2dca40fc37c89a319de32745fb91512a651b2651c8ec324911b1601f822704b219a423380fb0baa16d43628145027201f40cb8b9b23c2207c77183c323b200042ea856f0b1e02f4af886e322ea011cb8346c584b217542da822708e203ec36280632e624a22362c069262a0522334c46701f648647a7863f0f022e649e69523093619a212cc03f044e03ec23385fd0d92096494c85838c06180432380150f1228c212cc03f01f6089c22d847508ce210c5248a950c0618042fe84712e6215bc03480bd04b21b8c01d80470c8e00548f0891f2dca40fc81e86f9134633bc64e8bf722a22bb403b8b4684b3089c238973100d200fc07d845b08ea119c4218a49152a180c30085fd01b212a436286f9055e0aac12c8af5168a2d8c5a78f3b22a10966a998ce12ae20054108915104b22f9c1b08582952b18042fe8a391d8633847704a49807e17f41138a590baa03ec23388430c0618042fe97311736206406c88350dc65b2c01d48438c06180431f87810cd23efc524849b1a8109d65a38d1516a1089e13a856b1086089c54a8f952b5e163a54ac03f044e29069be8a5893db0ba46678012844f089ca5b4743934626a464e8c0717ee19ec31383af95da32bc5a3422784ea15ac42180fb243217542e9942b007e15c41d780011d7626042a2822721721d0a4c0c085099e48aa113c0010a8a4d742558117008e047423d84971d460074268959b044e27b41ae874f123e40fc4d495712a66301c68a491fa01e2d7245acaed168e0f3cb7c43af81f60ba47618ccf075d210e07d85d5007e1d1e3c48e868e8700042b884ab096a033c08b84c10b1e125a13ac56b04ea1b2601f85fd14b109d62e980fb0ae2033c48f87891462191c69642578d765142119c41b297503ee12b803f01f6116c23a823316ae2d745a286290df61d1c92f95cc846703ec23a845b04ae08cc01f874704ea16f43a18edb10863a1c3648f572ae648aa421d5dd241a268c3f095c11482526c92f90268e8709d42eb874701f611c42338257046600fc88b87431d0e1e2c880896b1f3a59940a18f1b203d1d0e119803f0e8e445c07d82750bae095c23887430f164404b3294808e8700fc07d84750e8e095c11991170e860364900841f108909d63a380fb046609d23a3c0fb04ae120eba490e481f715ac12b823301f6000424190f50b5e12ac256c52508a625aa241c2330b76360c12b82330b7600fc07d856b0baa48ac6628f5710aa210a07dc233090616ec01f856b0baa174c25680fb2c463a1a256c01d09aa5a8c29288b481f708cc24185bb21ea095c2b585d30bae49e42658641090e1f7418f85711fa252dc829811d01f5120e6c1856b0466095c2ea803f198a52021b8c065098a01f40a4427588e2119c01f85b309aa14a474342578466095c23a857104ea0dc40a380cf0b7643d429284ab095a1aec02443af802e3e3a13ac23304ae11d42b5803f0baa09d47438ff129010dc623a92c7101e120a13ac4750d422a5a12bc233007e154c12b8b5716ba2ce45a286290df609d45b18371169e1d442ac898b0f4a14dc1d785bd0b6612dc611897911fe48521d7c7f30c52) (q (ReplayFast.packedGroup 6 0x153c3eb836f180a0392082d00915d503ee00895ac81db1abc7b8403f966a2cc472f8abc8023090ca1580ed01f61dc42eb8f8b0b7e32e40a48105007e0044129826f00fa089c07c858e844f21140c9841d247a2964067822684df03ec01f80ed002204140a482430ee250ac2eb8f8b04de16fc65c954f002634e4b38426f8a82133c9844253a85603b43b885d71f1616fc767803f05d24f246678279285e1f6c1268ffb0de621142d788db077e0be44cd825c848703ec5cc803f0292041407687712736553cb0f92b1002a48d48b1804118e232520a4c105007e03b400880fb21121dc476780831472575c12185bd0bae50ac7c581af029232e4b23827305ea3d343ed86390b5e1f1403f884507e209bc1f482b303b2094c0fa426f8b1a163c24c95a084a72964067886f1f2603741b082530fc22bd48c48b6284a73b8c4d189a1193a2e7c19e8ae1195e2b32121c1050b6a03ec51c80832bbd04a604180871e9e18fca91410581f603b40828129043b50ac0f7c5ab2c8d04160828467007e180c30085fd16fd05267c596e0825303b408284670c0617f407d803f14b24d34b9896b700fd04163018601007e03b400880fb0ee23b3c082856b0bae50ac2c191d30b563e2c65c96470de63b841268fe51ff62a0414f825d0ad9041630085fd007e03b407d8ecf1bae28e476189ed0486338207dc14908e2119c23a80fb01da3b3c01f81052e9204a43bb95730efe1df42d985bb03ba39742de85d71f4208740f79665203e08b413794c104260d7a116c047024104a6082814908e200fc07d822d0bae04a413795d7108a59941d24129829208b42eb85bd020a5d24238846708ea03ec01f80ed00223b3c4229665035e094c20d961d2202127425380472cda14c410e85af286204a41aa886e84a7585c7ce827a845b05243df8105829203ec076803f020a55cc3bf877d0b6616ec43b81450da904160a48471007e03b407d801128de04142eb942b0ad21b24282946f01da3b3c116841722c63e54a7a8107063a469c6b4422da8de3db479a8106820b03eca37814908ea116c01f80ed1d9e00442d985b517d63b542928633028a04fc2a08f9529ea296413d84b3017a011caa9822d06f22b7c1828104845b0ddc3f089a319de33ccab2825283df495c8804149845a15ac2e985d703de052407d80ed007e09bc23c88450efa44047538a5888f307bc2b5822d04de174c2eb8149007e03ec20e83a598764402137c03f01f6126a116c56b0ba650ac2eb81ef01f600fc0768011045a1d145d2903926fa18ec80f422d8ad6174c2eb85bd03de052407d803f01da0044767822d14ea09bc880841d108a21043bb87b50cd20872137c541096a12ac023848b043908b62b585bd03de052407d803f01da0044767822d0eee1df410e8047096a1ed48a58840845b15ac2e985d70b7a07bc0a480fb007e03b40088ecf04de0214900821d2436011c1168199046712b42dd422d81da15aca15803f1d9e16f40f7821d05f23b8c0a480111e6a125c00e8571045a02f4130825d04660d840ec9559074a26f4476832c84df03b4880826f26fa48aa0f7c0fb0d1a00fc07680111dd215ac310867519da50ac2e982a103e20ab40f787db0c762ea46b483b907e211e2346c0fb007e03b4346856b28562ea424d468d81f600fc07680110dae1a340a284190d9216ec42084ad0f6a12aa36bc877028e09bc2dd468d81f603b401f801102921a34a158ba90bae16f476786d50a823e5425a81072a66011c13d95f1017a08ccaac87e1193e361a36ac0172a9e00544b58d390da91b2620c88448d1b16cc2da8beb028a4954137801509aa01047fd85431fa509be2a09354829300fc07680fb010e020c3bf856b0bae09bcaeb81490036329c4b595930a0b09ec24dcd9d14b109ee0d7849a829309bc2b585d30bae020c04380fb007e03b4008922b09aa115c8a3803f01da00443bf80870ad6174c04180fb04de48ac26a85d7029212b47e695d70b7a3b3c10e921b01fe31c452c421d8d920872137c0ed01f61dfc20b884484672d8c1bc8adf2be21a3210ec37904f503ee01f85fd14b208742eb927101da3b3c07d80190c02180c009801b0a0a50ac11985690b7a11d43bf803f00221b5c3248bff04dd1b5e36b86c9158e2bd45a2948716c51b5e17a82190dae1a6415784990f891b5e10c8465808e0972008c6a7002109be238806905ea11d409081232d5212a424e84a706c20e448e487c51db61be413d926104de1f8213dcaf5168a2d3c7098ac6843b180430180fb002608cc10e966284df42d44d1423381f617f401f8a40843b006c0768ecf028e372418e841707763e9426a42118e8a53b207dc6030c0217f401f967301f6119c01f80ed0bfa1dfc03f82110bae50ac2b482f504de0874938823314b1087620d821d05bd084601f85fd0422296212cc41b043a0c5c1af421181f6539c233807f21ce0844b6242339f9e089e0918121008e0e42108c0ed0efe180c30085fd1d9e00fc20b9273027e09ec98883ef24e24c9c06c82f5043a08443e28391094e4d8a07dc6030c0217f401f80fb298a3b8207dc0ed01f61acc97e93dc81f703b42b585ab044e3b6c01f80110bfa50ac2eb85bd1d9e18042a9927104b2577407d8a0f149e2d5c57a8b4516c62c6c1bc8b4f17a20c1c2c2854d0a9e384c4de8ac711f2) (ReplayFast.packedGroup 6 0x407d82d910920baa16cc58d074a19a424482d88cd31254249954f0c6705144b546198e721f12301c78717e63a1a300cf8b177517f65e396171e69160e2c19461029117a606d8ace8b0703ec00081492536004485c8f2c8af33f242564505aeae5602230c46116650f4e199868686030514180801d12d50f461e895e107a500b6422802d108112b657f91e51539126e7a787810c7e107452e4491840a08fa1f5c6190f550e961d2954f04aa10641f586c8874b1e1c1d2883c87d7051495a83eb00fa1ba45e243eba96a309a1d2c4cf172e50dc40982790de50d5609883a086a305649d342eb91820d4216cc7930d92553a168c2ed0e021e9a143cb79043609eca598c3684f7086ca6a41dd8e020bac3d34129878a357c842916f0735000607d80110002026c0fc93d10f1a0b545de8bab03ba09ec31f81292b4e1bdc34f8f7f09ee1d342c785b500c646a213dc00101f60774008809b01061e340fc93d105b209ec043922683bb03ec008800101360774355812883bb021c008800101361e3407d93d105b2020c0fc827b14362eac5de95c1059e106c1f8896b02565d2c0ee8b5f29862b720eec1dd23560d120eecf3d145a0d848d58d7280bb160c575400180ba03ec0ee841b06aa004402e8b0916722d8c2e080fb0922077420b8af5195e270c43a89b7120226f447c83c90fea0b747438b1b107a0fc40418adf061a0e748cc812b155a16d412c959b0bfa3ccc661800110422b1c0238dc5096a1eec7a642598b7612b42c641dd908221143bf885480bb0d5402e80fb09222c6c041808703ba575c20d87891e3a34fc915825908a616320eec49106aa2c6c14387891e6a077431c872b2b4d07762488355163603ec2c680fb074a0d5459c84911636017457a828705a200045a28011161211ec2c781dd21ea0fac25a849b158e011c500449b969e2b7c410820511f6301c68942d18f123cd416c848d18d50a1e1aa805d01f6124458d80871e6e489a02ec35501f6124458d801116122ce40418087082e211478e805d062a0d7c07a8a0080bb00441aa8b0901f6124451c8b1b010e21dc1d28adf2be20c1414388ef21d20174a838f37132901761698adf00222c245ae8b4f14722d5c3a8808710ee2a2c5278083168a1bec79b858d12d601fc23d812b24e6382c769858f078625cc06e8a6900ba078a143c0fb05a60d5456f8491082e211416882d7169e28e45ab8b1b010e21dc1d28b5d180e15e4afb8ac72a0e265424d83e30e820a1a1aac0fb002214143c495d706aa125c2d18e9d15a9125e74e8ace86ab004424b97470a0a1e241aa80fb2bae2dac79a83f11346327448186010fea180c2d185e915a9180e3fa8011159e17a618685e88c0326845cf87891e6a0fc4aeb8ae1061a0dbc88845fd8c7e04a43dc95a68bd30f2489a458396762b5459a8b310e06530a260c637279509660438f9d04b201fa1aac5fd01f6125c28287892bae160c0a48f3507e217a41aa84c10b4e168c2c780ef15450d5607d87891e6a0b541f8800106aa575c04180870c8e5b2ca0686f9029e1f7418183770fc226845cf860106ee1f844d18cf3135a21d44d08b9f19de3d9c8888a2715ae0f1495194568c030c0c8888ad88bfb03ec24b85050f12575c0a48f3507e257b42f4c01115ca2b3c186836f11e9130604184c100fd160e07d85050f1200449e8863f05b21a6c2468b6a8a0b125c04380fb0a0a0522298caeb07e62b52282d69d0b1e12147ce44978022105c24b877f1af5125e24b841701f6520224bc505092e03ec1d284910b4614c22bcc4171e6a1d3c07d8a3905a63b6c75f456d878645d2298c37701f60b4c51c8b11166e2cd460990b28a0b125c07d82d32e51126e4ef959e892f004407d82d3074a28e42488afb16062c14abd8b0716ee1d448584491802239a223ccc3903e201a21d2c77f18310d5604180870f1218e43958f912dca3d54a1f907485d343d4a68427b8036190434d8453245509be1778fee81f700442fe86010c0603ecabe421f8d3e18dca0540fb8bfa004410f8a390f1203ec04d863f04de2914986884704e60ba41aa8e551cae1aac9cb86f10df24dd44e1887504f6165c5688b1900b62ae213dc27b166d0d56008809b0c7e1e2411193a484f72b5455e830d07e609ec02d42e9843e03ec008809b04e609bc9868847148a18fc3c48a3915ca2c1c5858ab705d2088c34a869f06e6295458042e9802203ec04d821f04de4c345228b0704e62adc51c8ae5108e2c2c1e4863f0f122b3c7e4830d144209ee6b5891084e718fc3568fdc84df004404d863f0c061804355952284a71cacaca90f0843f004410f80fb1de2026a121cae52cf22c2a113c38b1459087e07d821f002217f41139536843f004404d878d0c06180434f863720f2548c34a944d0446086410f8847215212743ee849108e62da405b80b901660e3cb86812102de17a2113c2270bfa3be4113801101f607e404d85fd0f1a3cc435591a30486088c1c586950fb651d2121ce550ff6090c5898ab915a20f1437d83f31ce5090e2cb9567166108ae56b8fcb1565089e00880fb03f2026c2fe8b0515ca1e341e282270d3e18dc34a81fb044608645678fc90af22ada113c78d16021bec3558227044608ac34a88470fb62c2c692947506c2321a113c3c51f9239cc64c91a3156d05260088b6a81cb))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac248fc31d1dfd23d60ec833091bf07943869244847b23b45868d53060e1b5c57c410d860a25844b48b9f11a623cc9d6823d021a0cb246dc43f0901230667989191c660cc4185885707ae21fa45ac3d913c91f9e35687e6912b11ec7bc486f8c7e1ab47cf4855a8061352306c19f0c131824000860c8bc7206c28185e2906f122441b48438b463fa241bc6050b1900ae000802a900b151c58747bfa2422cb23c6d143163d1dfe1b58205185a378a3a4c7430e8f3d2c04d474387122cbc1c681131e091ba62cf8ab08dc72b8c57c8577078a0fcc36a46d783f22cba36acc91156223e44898fa88d933fac69894768d1b026c574468b87b20bbc97384328d0f0f641ff8ec1052e4b744e14669a8ee180e0008ae88bfb0dd41ff8be50b0723e414b455d839e1f6c9d186950f0a1b7c891801489b701dc57a449b8b1a16443028607016e00f48b187891c7911162ea8ae882fb460c7aa412d8002160a094c17f02fa0cf207dc26b0db1017602e812901f62d8c00085eb16ca24e44e588ed16ae2d3c317800116ca214ca72842d20aa2c2457a83c31dc644dcaf88e48825301742f5800101f6283c5278a8b16ae2d9456f8b5d2c8a2d145a787510fee1bec49c8bfb27f63d4c76489c9139a08241768511088e240c446898f18661e9426d84bd126a237c44a8055249a04b41e38dae81f701742f5800101f604a42fe40fb96c22d5456e824901f504a6094912d0bd60b34aaa89388253000442985d5088a56a202ec05d02522d745af849b2ee504a62f5800102522d9c5b195a515c255548f9412980ba157409445838bf61234ab04129800257a433b85eb02522d9457a8e41139627244e888ed11f2240c43a885315be0c3400096450c9641541e1839b144257c4194916f265104a632586770bd60004af48ee306ee1f844d189a1135a33cc4818c77173e21d47208ae322822be4094833a8abb017400088530859126e000885329c9017624d805d2ee62d7202ec5eb000217f424d805c81f71fdc2ae405d81f601722aec36f19e1017600085eb00b90b36000955a80bb5e04af4805d168a2d24166949b19e1017637d855d16ca2bd48f183c500b9157637d83770fc24cb44d0805d18ee3904a4e40fb8002214c2f58e7d0df2160c429881d078603ec02ec55d160a291c5418b5715b658f45a08f0b060a01722aec55d168a2d24166949b2f891576314860316122d9456f8dad0fee0c14af889cb13922464476855d0655180e31483770fc2369c4d189a119e631dc6d69693161a295c5718b712711160e00085ad13be015c15283bf251a0ef4afe842729fa3f7a24dc5eb0002126caf495a916be2d9c5b18b5915c20dbcbd240fbab7658142c186031b5a478c4e580fb1689180e5ab86019d3a31e49fa4583ab765814166875307fe2d5cb1e8e9d134626844d68cef18ee21d469588592445126e00088530b06126c5af45838bd600042c185fd96ce2d8c5ac8ae12aaa36b22c1c00110a6126e2ea8445a4ce420a1dac7291f5a1f0a1d2c0171e010dc646e826a868b262c3d6431383e230e2180c41510810ba618981e88487236449895c4843f1e3441e4149888a19ea07dccdf1d3901765b8917480231dfc7ed4001802203ec0008149013607e402e8f4f0f02090c83c82e9093648f42c7821e85d30044245809a843f0524121801101361a7c02e87810c7e1a54000821f13b62f4a10fc0110292026c02e8781048607e407d8f4f0002107c31f869f0d2a07ec1f8821f23464f342de922915221bc437c83451dc651941b1833b11ee32744d94243802205240fc800101f6026c02e8f4f0f02087c376824324ea18fc35586950b6a48a47bf8a910de1090e31f849b099e3e647fc8c1080bb03ec0a4801101361bb410f81f900ba1a7c31b89fd0fba16cc2dd82431d590b66a9289bc80b72c2c5728acf160e2adc1e4805b22c22032121c0110292026c10f805d0d3e27f431b80fb0b6616ec914874902725d74034405d8022052404d80fb171a0524008809b20ba0ba441b821f0292212c16c801103f2026c07d90c121f2017404283a51f3a4ecc4b5405d8292212c07d8011043e43e486082e905b202140fc809b074a25ac095814300fa307c181874f2b8201748d18301136a59dca61822b84562b6a02ec05d2bba090c1b89253298651921d2c6ab20250dc65738aed15ee416c95342e982920b6407d82e886032d7ca648b4285d3211420e80850022026c6cf8ea485b30b640a4801103f2026c00080fb1a06005c00a82e885b30b6410f81490022026c00080fb109620dc355942f218243e49b242e9802625ac915801306e2135216cc149002207e404d800101f62104422884b0f1630dc00980151ff60ba210fc0fb0292211c420821f03320b64008809b17561e047479665297216ea10fc2d90022052404d80fb108e340c74781f90002004c00a8ffb043e0ba635582e924550b660088149013603ec5d588470d161f920a4c58305b22bd40088b091672052407d8301178e3cd41f885fd091231c407a904115590c062c180fb02920004aa78b3900222c2485c8a0085d7522c98042d98b06000407d82d906020bac30193ce86030b642c181490002004417593cf0f0e133c65492eb24f630d409f8147076a18044ca42eb85b2052407d8f950b06000407d80110602553a16cc5830292) (ReplayFast.packedGroup 6 0x31d664c87e892730ffc749882b106203743e685eb1eca05222e4d5450b923254abc838f220917262e48b3b26e22abc0d58ae106da2d9c1ff8a8f142624e49698305072e21443cd86b10fd60e3c1178c7516a2329c47c939d01b6081c10480dd0b1e17ac6558b592bf2569486e8ff30c5e45341ea83d713a2223443a843905e2238447188d51f2e2f02655c6b11d75329e5a88aaf15c20ffc48989cb1f524bec1e18b2d16b232ac65345c98b922d447a586ad071a1f9463a88508b931724662c38d1e5e326668387ea8b932d1c313867715c20c141b18b3b16ce0ffc5579371035624e42e481fb165a33145ac95a521ba574c97d914d078652dc4e88cef193211341228875133210e418d849d05c21f740e5825c998b41645a386270cee2b84182836307fe32ac65383c31f4a509421a891311fe23b447c832b01b602f406e857129e61644122849d00d20aa412e4cab884617fc6ae4ca79932122482c8fe504fe373c40045c995c20d8c59d937112722abc5b383ff273a23e448989cb1f524bec1e18b2d16b2416464c84851332373c2e4827f0846109a64cc58d0b2217fc2fd8a7d22c635244754c9595c22d9c1ff838f23ee16025f6cbed0ae131d6352836115c2594463a8d710ade2d9c49c8c71190f313c5c680dd18f317ac0864c7598ea1f74059933892732d9c57083052b6a24e263ac6410c865acc627965098e34fccad2942b0c7e1dbc4cf4c6b961a17045b34c3b8b16067ca054c37a82240a2616d3fd0d2d309e6278a0901e6524260ccb790926086c3518637274609ec69f952f062e3c6c9e98f42982729cc0008a92982317bc602cae317ef00045694bef8bfe16325f6c4ff0add2f669228bd8978f2a5459e4bc580022a825deca01175300044d34ba79e2a2a625ccc0630bcd2e5e56a8aa31b0a2baa5bfc64322525064040942e96ab584498e807d2c825832018c64100612a5e2cf8aa0806311340184a9580022c82402d14500022012548c3bf077206649714a81a28254c4b694a5d95da446457b4a55a0422b82524d0332ba20d02500cffd16cd269e5918b2d0e062c9a402c80515f92556a9890328f2f0e2c53a917701ea2dec18b852b0846547a06ac30501a9141692c90230775047e0c781ae821b34ac1ff8e27139503fe3f88ee3023e17ac2c780dd021a51dc2de856f23b602f428280ff192e1e5a086c9bd021a270a08fc7f1023e02f42b785bd0d9124e65b38b3b155e2b8457b844523cd247e571938b16cd047e77195b5023e244c22288ed214a2b3208fd5b51fd6272c47687972a2e047a3cbcee31cf502be60188470d861fac0458389134e02ba282cad3088b243c63b891311f23fac8629412816f3b8c8f989cb13a223e443a929505f902be0578475016d043647c887501fd02de3618c030ad63c244098bee815f1b0c3f5838906c2022c60188471bd202dc2b58571210652dc2ee8f09017a470c00c801b015e02ccb66858f0fba11ec9ec85eb0c9254fc7718445167a2ac45718af9035603561e2911f1ac502de361808b0fd60e24601884706c237a42338471016e16442c7847b091217ac06a860b0846066c0868edb123e57a43cb8feb0492272c4e88ddb10ea199433d85048f2f116c5b08b4916a62d6c7ba91ba821b164424488470b1e11ec06a860b01061e5c0cd842308e24f642338939017a043448fd449123e0eea086c58f0bd6164423d8445021924e62b7946310261bba086cee30b1e066c5b08b3d15f2450408683c51272518c731891281ab17ac238884721ca27942ff80bd2386439c06a8ee3088a2d8459e8af922820f1488f8938888b25544e58ddb0cca1fe4222466595e62bb468b8aee888b28044aa89cb11da3b8c4fe42fd94aa2b5207fcee314b90356a75944919ba45b205bc6c30fd60e2404580b721ca17548ed819f280902de361808b0fd60e242338361180637a407f858d093a02dc03185df0ade199498d96b3280a020c17e946d01a903e673396d3105503562ef881f0fba191c78c40b788e203fc2c693d908f63e5453e8467108e01a406a866501f202dc0098a81102e23ac21040d594fa0374423932301aa15bc40b88132d8e288476d8a4904921112540c58d08f63e5406e88470032199407c80b70026204c92c87dd1492189432490310e9e111207fc0dd108e17ac0cf940501fe182c2b78087102e109c7488ee3149225544e589d111f221d452eca412826295654c91e7159929265b08b3d15c62be48a0930319c624e2520ca4115a92916bce80db15b929061ff80da94731fdc5934a3187fe2b4a510c31b1a3d111622289cb11f2376c33d979b01b62b62222ce67088928065588aa7154a2aac54d95311cfd27f61ba90a493db42348f249e5a1ca17548e749a7a672313c5c680af01f24394305902d0a5e092ca3c4995942a381465c49818e1e37e243dc749165d213610d8c52821b119c3ee912515c60c0c57c84751692116c2a9884d0d861aac5658b5303ca0d94102862718de3b64086909f12d2011447b88f310f64eb4194832d1136027c1e680ca909b119c3ee912506062be423a8b4908b61f943f5884d167a0d848a08b61078a24e4489891111fe23b4481832914520cac0ec8acb017a468c2b790e50daa3c2440b85df102641341cd82650566091c6298b53134e454437d8b5a92730f148f290a32346)) (q (ReplayFast.packedGroup 6 0x51409f81af1a06116c3a9807f16aa38443f586c3157e2af4b07966a96ab4d8c05787eb156631e4ab543018baa15aca738147000255b42338b54820f1754000856b29ce04fc0a38d0316921d0c5658e991eea119c5a9956d00f901fe18080012b4a57a403f81f91b2215ac872845b29ce02f409f8147028a470c0d78d031eae02bc7a88d25020d3d5e3e887cd1eae2d0456181e50cae0dcc8674f578fa21fdc5658b6116920dcc37d81e5219e54f2681c477194a512a420d34103f11f9e1c687e6860328e46178f570601087e4208d03043e10640094f57908e4172617d00116590c065938f9914723644423830115a62ca459287511eae30bc55d4f57908e300a3c9d4451e121d049a44301862a1054180883f0a5e3d5c3c9941b05ae317c1e083e5016a052a617cc2f219128e651c8b2e8d0f0c141b986869fcb0c141ff945e91bf0dcc5c883d911be26f27edd0c315613f5692e83c09fa7054454d46058c0a4efa7e8c7870f12004a64bcb31166a1bec59b4801803a006c65b8485071216342c8819f1001041656a830506c63a7c64b81049f9f026c57e4fcb815e37c404d86b901163f3c7e58afc9f9f02bc6f8809b16413f2e057809b21b13f2610a8c529be318dc2468f8f20f13696a658e80994f18fc98687811b6a06843048ca71be214ac6d24fc580062ad24f6ca8115ce2c4454f8ad113da34aa7dfc6292e3d3eb61fc8ae8817702ec03e4fa1a3a244a276fc0d70b7216d429384d50c823b7a7cfc2fd15c53e7641f81a1107903de1838af8807b03dc01e4f99a8aa2c9a7cbc4052c31289656b8a251565292652482fc9f1f1aac2468b8d0a5e389a7bfd05d0d56123442888350fd6164ca54947301e60e3a499c26b11ba24cc7224a358d6628d27bcc00115753dc65618703157d30b661686929edb598464c85292641178e2f1881c9ed72d240008b229ecb2cf47338aea9bdb1adc6f6848d22e6148c0b34f5b903241bc40d4f558c7a07ca728c6371ca13cf679e8b0c9e8714bc3044f3d80022bf279dc6390e46422a748cf3b0c7207e426985291d22558a79dc6390dea5cec74889c6874b30a427f83a49e6b1a7c8a34f33a62623ac0e9831d863a01f2796d531078a1b541c691048dab2cf42bb86d4921b14ac0cf801283ef086c3548f1f28d606747db94910c86086c35486992866004c17b890d27fe12840fb87c49e0b0e1ca574f01a2c210ea77fc6390cda19bcb9d89c71df34c8429486f09de318e482c8cf721520c74237807c9dd3299485447738ee61dd400948c1a60a0cb4007833106160f5c93e44eb86e607943138cef19e636fc32b9305065a13ac22f87d10fae2302770c75b20ee1e92628c08518a13b7642d845d17813b3e4de89b711f231dc4198c909d8720f441f8eef0342004a4eec41113b93ab624a91270b193a9623a8fb89d27420c59747438d861fac3a18b0d015e2c7c374cb3d071a1ba23a1c5530e86154c5978a2d01353a4673881f91cf7468c73d4e879cf62bf20ccc3bf077206642134e7f871a3d2a73ec4f527b139ee86c8b209ce307e457e4e698bae026a731c0d100f92eb61828bac97d74ac45f5807c9cbb0a04b554e558eda101c415424d88ea095a0f5c1eb049a5bc2720c48708ce12aa71ed3e116c5389e2c88c3b0b19387e796966e979b2f340094e058c6e1a846fcd127281537a699889fe9baf1e0c6eac78500253726a55869b2d3e186a6e2c69527461e526e0c75316b936ce28085030ad5367e09c85b8935f26bc12e4d8784361aa46c14d858ef61de40094d838c7e485a6bdcb1f00022c3a6b9cb630b362d926b5c001165135a63f5945b205935260008b2a9a831d3c34b81fb18a934fe862907c9a731acc9ee4d2d89fe05d42f34d1f808e29d407a8dd5032a41ca68cc0f3189d181e30386050025142ea15850a9a0f00d401b93ad144d33ee41482c91059338e35d8cec99c3026c56949d98c721cac40c866d09fe276266ec41d0025333e8ad8aba994f585c41f852f108131460438426989b165c57e4bcf90621d645944bab8ad615bc280878e810318ec3ee407f8baa044a03ec08100fe01f40094a6da08a2bf24fac48d0d562e344ced02d02cd26665a9894b80022c922fecf5b160110963eb87d31bc6209cb2943a58e5618e48d7429f86ee0a5a126c29f04b90106415908d25b500ee2f58db8802b0c142fe4013a2c6005c00a824d0026329c5d583a5189a4cac01d905f0716543c1ae884b062a109201dcbab074a329c01d8ef5213100ee0098015002e329c4ce932329064cf4626932b17560e94020803b18a20e34b5292350d7a12c422d847512962f3c5d583a5194e005c00a8013133250044fa8a6c99570ffc1b1830511692eae3cd8ca7002a005c0098041007631445d587e302cd2eae3cd8ca7002e0054009908720ba2eacbb480011dcd2eae6558ca720ba29b400b80150026421c4a5862718065a948b180410b22520c91a86090b3e2eac995874f20be4cf417781e50efd32ae653905d14da300cb528017002a004c843894b22c601042c8948321321d6491a859f2656417cb604c5198a24cac626c015002e004c02091630b223132628c017002a004c01d9163229d267600a8013002e26746288017002600549914ca7aa9e005400b80130082458c2c88ce09933018c13c940c992b359c95793910875) (q (ReplayFast.packedGroup 6 0x215631f8781261a36d46538f9d082e2f343048527186921061ec83051c5d1f663558c4f02d21ede077947a8f2f34a41944795ae421dee4208b2887530ea414b47479d5a5a0c2498e268e8335547b08caa8dc71aac82e8d01108e3dfa36ac6ab091a350468046c9871629d45bd84950d92068436a87db12811b263c886c88dab2dec24a8a75034225045ee831706323722364d4ab0b163c6a348c0af2a9115e6a15856b0ade539c238878e89ef2ccc4598b3c899702dc3b18b33000202dc27180652bf21c0c3b183010d7e01fc2658b150fd60d841c48fb315b25e6c64e93b8899702dc3b191a30b3e2a9a180c6c30601120e7a38e291b2d0c0603282fd8002552216fc59f1fb5044e76a851d008e426a076cd850d3103ae56a8c1115a102de08986ad00ca00043f280ed016e21443bd877901d5050e5008b8e816f03b435687e500ca00047a588510f6a02dc1258691096502de356811301da1f94032800110a21ed47208f8f0f6e361473f869702861f7405b807d296e1274a3641438d5a044c07687e500ca00047a588510f6a39046c283891cfe17243a7807f0bd606840cd8fbd0b7a050cab68d4282872a04767947681db044c7a5838906c2019435687e51cfe0004076814301d605a434a869303f60854123848700fa00043f280650b92214416f84990f8a1be493693111f0e373c17e900726ea46da17eca81137a270c47c88751492324216fc07d271e15c20a1c48b0d32092c259854110a103ae3cb801301d6050a076c1130d5a1f947a5838906c239fc032800100fe021c10c80ed28f24f5c3ed87970b9221447ef82f710ee108417e82df093a26ba17ec56b0ae216f405e91c30a0a51dc77189bd136e23b447c8c77123e2644b5e8703012d050e3cb86430fb6019400086ad0fca3d2c42883891cfe172403f8143016e17ac0d08fa126f25d242b585bd0d922be47968b1e8227044c1c6874682d33e3c680411382d2026c1808113171a51e42ff8d84822700040898d2515023b8c03281fb2f12498c60b89bd138623e443a932505f90c06032812d0002044c03f959724c6305c4de89b718ee5af431487030602120cb918ae48907120c2d28b108907151c45885a529c10c0654e8a9b154647ec54f416980ca026c082c0012af103ae2ff80b78036021492b40b5971e0f649018e1480cb02d405b80650bb2176c4ef8d9101d6026c00081130d3e18dc3a0866d174a041402487dd060237b40b4430180020c0422684cb2ac10c0642a807d017216ea0b4cfdf224e004c74095610d2a1134a608224816b03ac0008113090604b405a8d251dc504b60008748816b02dc00080eb02265d4c2418065016e00046c880eb022604b42ec807f07f205a4acb97231bbe151c05a89c913a233cc48c88751d3e18a48f28aa882d3026c3568801171a123466185fb239904b649e8b60820b18dc0d8406580ca02de07580010226468cac48d9101d6026c3558b8d132e04b205ad2d52d79019603281691b2203ac04d8001022602dc2dc85b3017202d43ee8105130e53ea082c6250bd63644075809b0002044c03f8c4f15023b8c8668ddf23e6272c4e888b110ea3b2c2a38578816f0004075811300ca565c0b4801b1b22026c25b83012d46135429385250b6a02d42ca94fb0d5a1a640fd821b150202dcabf8ddf020a0f0c40f86f90dc63b24abb8b04816f3644075809b0002044c03f8a811bbe53ec36a86ad0d3207ec08285ef240602da180c4f7287501960b480eb01360004089863721761f7405c85b90b6a3b7c87380651e6905a6075809b060205a43cb80eb01361a7c6f891230b66449c30441699b220c043ca8f19103e05a42dc47978c82190c03e4795860203ac04d800102265cf43ca87d900f91e5618080eb01360004089973d183d0c066c8800101d6026c3ca83010f2e207c0898f068f2b03ac3ca809a8f2f3644075809b000213dc18087958d5a1a7c241cd9101d6000408994fa86030c047428b7f10a911462498fcc860314a43ca96a301065064502410782e20ab41f340eb81d6120c84140eb8baa000403f80eb16b6041c2b590e529ce02f40698145035e340c5a08301015e2b0c1b981e508a22b6cbe48305128a4532228c0f518f10c0607585d5020e15ac87280d31a062d0422d8b3500022d6c6c8807f162e17bc1808edb2f9e272c47f86530df23ec2180c5d5020e15aca73814521ca033c0758d91000255b453c807d2c823a6c2268fdf1bf23a0496540eb820e03ac6c88301168600045b085d500fe15ac87280cf16aa02bc562879700fa5904228844d0bd63a6c2c88add01ba04323cbc56b08b655b43cb8b4d28022b725aac0eb1b220c045a1862900022d842ea807f2a862d54ab697cf169a09244e589c911fe22346729449103e1be46df86d1158a12dc97685b296ab00046c880eb16c2550c2ea856b21ca034c067845b06022d0c03f807d08a2511c74d86f92bfe47ca180c5d5020e15ac87280d31a05041e2ea918081d7041c2ea8d91000201fc2b590e508b6539c09f8145238606bc681830116aa31e47a8910d0df6528c71d83ff22a203ac9de4c7987161fac254812696ab000408385d50ad6539c0a290e5238604fc0d78d0306021d4c08c811716aa08bc1778e99221a38443f5952901b21be47a94b55a1ca17542b594e72386045c08c80dd020e) (ReplayFast.packedGroup 6 0x3f9253cc6271dc1277609d968692ab1fdc7cb468b86e61a2a06ac36301a9225e1998954806300740184811a9c23a7a406c7f91ca91e8663889c48e5b05046a146e59cb20c722f0c31513b90c663c08dd8862f2e5409d414b8002414209dc317029501f609d807c826b04d403e4141828201f2066c0cd00f9033e067807c828f051c03e40b9817201f2059c0b300f902c6058807c82970c6403e409d813a01f200dc01b0295006600c814a8abb011c5be449b812e007c3958b2d09f21cac00f83490f7e025c35c808b0df2126c90190d91021126e00f834915f9107e18e8cf68693025c18fc6b91d750b560a88ae8852720a47ff962684fb0ea455541d7803e2cba0bbcabb253a2c92077d40716cd025e391872b1c460d2440686b70e461fac1c783a90e565a341ec86f9003e1b943df855d06c226f447c81d708c218e47718fb50f2e076433885972dae26dc48089bf131e025c06180bd07d21784937817705261d3c1ec86f9003e15744e1887508d227044ae8ee31f6a025c05e872d0c72021c26986f70fba09f416a849b063e211424e80ef0bd604840d286230f4210ea149cee307b21e5c37c8097017a00941d4814f0d8e3c9cb75919b0f4e14e41498869110e22b446e8177056a482c3de9709288105de3038897108a107c93a819302ed225e3c3931e901b1adc40648119546031c7b1480d8c7220343ee42d9965a2b4c16c89b2901b18e418d8d6f06391e46303889700250d2637283492ab91cbe59d81ab155d0d2631c87dd23c20c6403e83490ccf1adc85443498cce11343f583490b211b9635b8eba8abb3ed41ec880c82072ffc08141d796163ed402d408998d62cf200fc791036e00040448aeb003e000a044c08924de5cc400081b7003e586c7e985a92a4d007e39780892856007c0db872d0e5618e499988110aba07b410a81d70dca5b12408c72f036e0224408942b24de034603e80d10add185685d91e100f9022604486150f2259ba438c00315991e4639580010e46007c3a4c85118b51856044801f0e561c8c0db8615000255e400095268c2b022400f872b0e5e1cb4999861501162d8a30ac0010c2a1d245b246158df21cac0db8001138a1c8c8d289b718ee1cb43979333045e19dc31c91a315ea011c30a8db915be0e1c4398fdd28fd185600085eb2e2a42e406bcfdd10e102260db97470fbe387c396872f0e56007c3ef800100064ccc3918b6b008e45cc246878302cd007e000872b0e4606dc397801f0f225dccb95955b2b1e271437c875907b2202479389b718ee20a430a8f64803f00043958723036e271439786f90c7202245af8b6116ba2bcc06b937502a220444db86b90d2231dcaa1971323ae42ec00f408980021cac0db926f01125cc404d8b0916c62d945a78b390eb2170471e40898e5e02243c8d42b16e50226000872b036e1cbc37c809b01122c245b18b6515ea2d3c59c9527155a1d642e080c7079e166c6ca8d4b09b617ac1f88adf06c254143c88eaf00f904f609e807c938b481c7ec8af690231344237850a836f06dc5aa81f88763076478541b7800206dc2f5926f0e5a1be45bf8b5507622ce45b28b09138a1fc44db8c7710220c542f5813f105a0fc453c916d02ea4e12408c00116ca591441643b196aa2dfc0008723036e17ac93786f90c72304440883b1251653a21d8c13f07862e740d083b1270a004c65e8f32876306841e183b111d6305e0098ca916d50ec62d5831d07622dac37b82dd2a95204693781b716aa04fc1f88811173b0f0c1de83bb063a2dac13f954a90231cac0008b7f16aa1be44089629137920464048f69102231ac5ce4c1180021be45838b0d0fe230441ec8f69136e31dc414875916062bfc0008b0d0b522a741ff859d159e42f457d4c11800257545864bcda56a525c61a4b55a4de04fc3978b5496ff1cac937813f0e5e2cec5b185a316162d56a1585b909a21b9418e83bf2a0232c253cc13f062a27740098f8d082605d41e086e51b3d06de937813f036e503c72e41b7a4de04fc645831d0e5e1cac5f58a7900fa015c0b981b694f32fac26785bb02d6051c03484bf00f90c7618d831c91eb207c33a83c311e921c6009878310e129266b59542940b1f6c1ad81d1250126be6b593ee93230c143138365216d1dee102836523710ea659483a91e5e1dec3ff800110a10ea66b583a890830dac42043a9958a0ea45a6899115ba08141b5877b150e292c5058b612f3a160e2c1932890ef0dac182887693231dec3ff838b165225160008e16928335ac5b0477b96be468c3bd884727d62d7c1d489411651128e07a838b062a2dec1ac84a30fd5250604d90830fde11c4a24477b96be468c1d4905f210e1decb4447e78f2a0f8c5eb8f0910311e5640e85df1f110ea63ec8b1907521e545af8b370b2e2c1c516838b15ba1f9c5a1893d8c4211d44098ca501a615d2459c57d10590d661ac8127024a4f7c06981ae8fcf1f646b58b070f2a2d7caa18e7f158a2d843f383c316521fbe03285d521ca034c96647e783ca29a447788e917ce31dc6958b290f9a3d048414795875235ac3ff88508753417c6b58c5b16861f9c1b0838d1416292c5438b6115ba505c1828ac503ca0ea43ca8b5e8fcf35ac5b087ef16be1f9c3ca47ef95ba316c5a18d6b282e2d845438a4b14161fbc356830506c62b1443bc1e50751)))) (q (q (ReplayFast.packedGroup 6 0x142c0c089eb14ce28ac3528d9115ee19a46b8860315f22a6c3098bb50d0e2ad2334c1810c062a6c3098aed1b22350457b850b108239fc55a461383021a9488e8acc8c072bac2bf85a515c9173e67e84750c421eec935457f830215fc31b869f27b915fe2bf8af707b2184c3018a9b0a162bac33489c310ea3ea469285ce8aff184c3018a9b015e15fc57346138c060604309886f871e28b2309c60303022ba430989c310de019430a84d113c9184e574800124d2180c55a8a9b06ea0604479861315ee0f6419880bd0ae2116c23389d70c2b18fc30a486f8a1619a457b46138c0636443098af28c07060411381811cfe2ad42858acd0c062bdc6a088411c9e46445764603830241744238af90c061a3649e905c8c072b340c08e7f156a364457982ef24d22aac1e187ef15d1173e3018a808a17142c56685cf15e6364457b8ae900022be43468ae50b7a27ac5338a2b0ade02f4655450b8d1a2b942e78af303022ba42de886f0a15275e5788af707b22be45768fbf14ba49a43818b8090df173c5798d9115ee2ba40008af90d1a2b940c085bd0c4a18dc31f8aed016e2bc438192691f6626f447f856b08b61962285c6a50fba04ec43780631742142a437cba12e79142e891850b0b6611346fc45cf95d6180c57c886f0b9e2ba43468ae50b8a2bdc8718ca1102a1fbc3cd89d70c262ad2650c68d15ca0604575860315f221bc2e785c515ee2ba4032863f0fba13b43cd85bd0cbe207c09d83c31502275c55a8e7316e62bb24ebcaeb03021ab473f8691236d21be2de8181029e171c0ad816102be2bdc57480650c7e2e6c3ee865f060604ec5668a8106c6447c21a45cf90461e6c575868d15ca060435587e510a2173c54d8613156a1a446c5461395d62a6c3cd8181045e01244fa8d8a8b9f06045168361104639fc1c58ab51dc62b3454082ef10de173c29b875f1cd634822e7c1810d1a2b9473f8ab505de1ffc4f58a671456173c21c84330c260f0c1ea87ef178240ec5c282011bc1173e48988f9252a08042e7486f8302359c48988f928264b5c06e8c4f15cd1a362a98aeb2e322ba40c080650c7e5a1432ec6ab02d117d618b886e87cf17d465d418183021a3210ec6b719d9060657583e7043a0604663908708ea1adc54d8049096a12c40d585330a3e13f46c88ef51aae1eec6a08af90cba33b431e8ea316e630342de89658bd6256227ec47509fa1514676867500ce3d521f3caef043a2ad41f38af3159a180c57c86658eb232ca1f3c1810d6235c46c88af715de087455a8acd040a2be456689eb14ce28ac5408582843b060435c821d0cca2b9c0578af707ce2bcc6b880ff15f10f9e1f3866515ce02bc57b83d91a8208741c68a9b15de180c5668af915021d6461f882a8ccb0f9c1c68a9b0aff167c57543e79ede060210ec4f90303180c5758181159a08745738aed0cca36446a08aef15f217bc4b28ab5040a275c6ed8d130afe0f9a4ebcaf90cca08740c08ae70bde36446a089cb1fd5259657391a321fd06063328d9112ca1994577868d15f208745738aeb1b22350457b8aed030208bc4f58a67145649a41ec8d4306e61c5c4eb88ed268a31e6701833093af17bc4de89cb1f0a4bfc63c8cfb1785087610e8ae892cb2ad44abc38918e903fe6c8897701fd0f9e5778acd040a2be45408feb06d6328210ec68d15da19946c88d4115f22bbc10e8acd07ce2ad410286bd0fd60d8454089571a2611ec2c685910bd603746508fea92af25cc6038ea1139a0d048628fea87cf364457b8af907ce03fe90180fe843b1994732868d15da19946c88af715de2be4313821d15e2197438189570ad6116c3298ed312c231dc23d858d0bd63d1a4abc7030c4e16f44b29393137a17ac6ed8ebe843b1a34332821d0c8a1344b628e6928564054b2387731b323a9a10ec68d23c22bb455a86651b22350457b89dd08aa163c2ff8d990ee6350c84486f9043a1af42b5856f0932398c3e282f500d1199657c868d15de2bb43138af31bea1d6457b8ae900ca17544ab89d715ce02bc2b596c508b649a4268865713ba258423d8c450cc9275e577875912ae1a3403291e115d617542a98aed13d6299c5158d252106439455a84671cc60bbc93480cf259a278454d83c31226275a4abc68d15d62bbc4ab83e7015e46da6c5c59f15cd35be35c866e87cf0e34000809b18ea041eb98838d00ca1fbc84190e51736041c1f380d905523d7a6a5c13b19ed32ce1b9830507fe08145f18c5511f61f346594d43ab862e3a5ffc1df17fe38ca62dcc5b1f31350657b89c500023ed2129c63904a63cfc8d84d2982761f7249cc759127125363fc8aeb207656d43fc8823129a57a2681c5d52a5525362ea87df0b52439454d80d3173654aa2e7c88b129a173a680c21b062e0d7a661c51b057a222a65ec04913e932c605e80ba98e31db46384ca7acbe5dea648c71107aa079c9214c7988063c4a3b0c76118e310044154c5b800257a260fc3871a3d304618580c306592ffe3e787d30fae434a4fcc9f90caa194c0ef8edc82b30bbc6b3815906a2222c4c08e96973b190432196b2826b04d40344b9588fe1b643ab87551c9504d65d280ce807b00f409a80ba96ff43ac6c54445866611122c1c3630b0527b641189ec81cb153407249678fe2259a4fec30713f92df618291c496ab208c7924aab86c6) (ReplayFast.packedGroup 6 0x262c6118c3323ea5c3c3d284b7110e015429b88dd126a12f40048c3d072e5b1217ec6b708ea1fac08e857082cb2cbc59e8b5b16c24d84735405b9c0a389c6bd8df506721ffcabc805b1c820e3420e8e4a80b7389c72a8339128238146fa874f00fe0bbc17e8e2900b62cd456a923f11be1bf461b8b310302286c1a5811faa0e089202dce2900020ce44a08a9700b61bf42cb8b0480b7381417e8e2900021a3c54b8df5067225046a0874f1ad22c8c02d863720f2286c85394f51eb212740908165023d016e19c807f1c52000489087ff1c0a37d43a78b2320f2122c243859700b63fd41a59507063a4de26b4c07f11bd2a5e19c89411bea01fca5388df16451a3e7148a95083b000454b434b810e020c30482d285fb0ce43ff8d4105fa389c5978df51a821a3c20d841d002650c41a58a2c8d1f37d43a78d41044e012470288451ce61a3c6b4860c8d1f1f6c1af868f133939ce3a78693090e34a219cce27067239ae000806516cd0ce67138d41165e0ce45964e5986022cba72acf791595392e54a90d49c8335043f54e3b8d2612542c78845033a548a702ce291c0a37d46a0874f1c76390424686989c831a3c2c68607043232f271dcdf50e9e43ca714ce291a820ce47138e109c0b1f646fac9411c4e38140008b251282389c70280011be938beba68b2692832504713ce27104638a66a095489c4f01945948753164d38560b680cf024138460328b2e9c0b3dd45a94e0382ae38da6fac751164d3506355824912821aac1248df51a822d6a6fac6ab04921d444cc4db5862a3f5c6da4dd5a6322d4253fca4314fe280c56c979b10ed36d674d91e117d6051c2f085b924ee004c9e68eb2991f0c5407a909d250228141409535191e525c29386f69b631a7c8364d6b8d5a18fc139876f18ca36649cd80129a8f1dbc3784bf197e223ac2da85b90a4e004a5f8c14517e1347600094e8983b1fdc3a98e2085c71abc6a3404186e60b8c2008769008129168e18504888b35ac0c083070ffe26bc5438a0b149609f41b08b6107f2054414b88b5071223e456e8a452e5e042c58c84451ac52196065800510c913f623a86b7096a12c428f84fc869f313c24684b3069e1ed434c4bbd8d5e343a5c0d2b5040638940a28dd4838b42a4338866d038a1ebc73a473f863a37320e7c48d039d0166033873f00b1073e31b86a10d2e30b40e78c1c81e7313c0798e050b192ad64d8831c94ab20f441f84170c0d27ae00181f90301233e4678b2693cf2d9c5a48b6111be2b2a4ebcb5f2b462d624b3c967127b0aec4e448e38c7e5a0a152c2a5077916060778580919f5a5455d48cb8eba42ba3e0c2dd2d35031e55080c715f914860a88180893318fc74d40fb85ea47dc07d838e857733bc64e8653100e116c46740fba3ee0d8417a8a99144e279c5318adb15ae1e6c03f80fd045e2b541ec8629035652245c789bd137e270c47f88ed248a25ec43a86532842077c7d493990876238447182bb11aa215c4fc8441236603ea17ac07f01fa47e456b91f7071a350c55940fd8ffe3f1c4f5837901fa1f0417a91f914a90bd63ff89eb06f22e04500852101fa1f0455a87031506291c68e83ff10ee468c7b840fd9f8e1ffc4f5837901fa3bd450040fd8ffe27ac1bc89d70b3e24f407e8a5506da477c03f852107b20c1461f8db50c1e41ea07ec0fd119616944eb40fd9f8e1ffc4f5837914ba208c08485211db61be469289d70006167c0c0893d134e0c5403f857901fa36642088271078232048ec40fd80c61af42c6858f1f2a30348ed847b01fa01ec2de80130ae2355417a8499137a1f146ed8db093d71ffc4f58bbc8f8f10ec17087c69977181c7ca931e93d7275c52e87f116ee268463b8c711346327465d8a1d1bb23e144f54dd988063df26e7c67f058e19ea6e4c40320cd36d63ff8a5523be46344054da3a6de202a6c5c84b1aea18143c84d4180022c9a67ec0cf02492e86242846724352a6e3858f4725f648c46cb4a5d974214866a087ff19fa0de452e80b71ee23f1c290877714022a6c96f8a549a831ffc54d8fc70a421ddc500874f19fa0de403f91df105514863ff89a71f8e1ffc67e83790d4a2a6c29087eb016e0e3a68cc147017514863ff8cfd06f23f1c4eb8b8114022a6c8ef8a550d4a01fc73f8f7100064b7c0c08079105a24f44d385eb08a21634ab681470465087e425821f0a423b0a67ec9d71f8e16a42ce8cfd0f8224f468c8d8499fb3f1c2d4859d0f824d2c49e4cbb8e2e1c245a04ca19942004a659c6a904361a62650c4130e592a6e6508a9b127a089c4eb87ff0b3a0de2650ca9b0f8224f42cf89d6975315042594a9b9f8e1a9c2468da3189e03f454d47998f863e6c3cc4ba1967e1c0c5a54b818ffe2ea255acba117020e3455a4ba187162ad25c0cf710ffe2cfc52a8205177a1ffc52a8a7b13fe28fc8ef8582956b47dc7e34aa98006060254dcd8508a2115252ec7ff134d1ede2c8858d01e61edc6fc49d793ae2cc24f5c9e516821c6450349e58e161c0c6f349d78e062cd249ecb170e062c4a465cb050e062c023e0caa90e062a920cbc6a70a821f0200cc8cb032e0062465d71d032e006a088c8cb0ed60442420cfb706ad19a6357802a8c9f1a8c015461386d20c1420646038c9e4a4a2bfc1d90f2d06060c08603153506062bf87d9030115fe2bf974a8a17)) (q (ReplayFast.packedGroup 6 0xc4c61c804303b23c2c5b241b180022b8c2a085bd0c6e06c45b28b3d03c61a742858b670b460c141ec8b0d0bae1e842bf8c388363000402186370d7206c40968313a856175c18941b18002010c31b86b903621d2236bd30f0025188618e83be8b9f1ae401545938a2a329433a4541800215041b083771ede2d922a0c04315960dec5b245158002175459e8b0d0a2a18dc04d959c8a2b446c285c0010baa2c3459e81b100865672284d64121ce16e2277d1230c1216ca273cc730f59078e5b081e309ce2d9c5b28b3d0b462c342778b490a12116c1bb8e190fc21f345f4450986ee38643f087d11346060c64e80bd1b1a26ca277c47516e615c42de80bd06ee060c1ec87d11c35139e0f18b6716ca2d8459e86f90e1a57cc5a486390b462c343108ced16e600ac2de837727e613761ec8e1a88831a8401541e383c62be45b28b3d06ee03dc1e2959d161a1f844d18cf309dd10b645f81e886e31aec4ec41e390a6078c5ad956f165d078e59e885303c62d941b88b49085a2cba207c7db06062f2a1b8cb610c521bec3638a93142e295c1bb87e1265a369c4d189a9135626b422d8cf3111a263c43a8371081e28e4220832b017a4afc5b88b0c88830f0c68e84411619103e1bb87e1134633cc4d08629072e2a4c50b8a57115e103c052854b06562cbc58683c30883175440e440f86ee4cb431487e1134222bc22189a9131e268c4468cf30df6369c0ef81e710ce002c46e8925081e11048748462881f3c4426e84e686e3077c0f386290df60e5c3e88303060a0c2c1938323081e1104788845d09ba1d5c43383710db1103e31486fb072e06a421a843b11120fc4173812b030a0f04207826512162e54369851500e9078e5b28b611526295c2de9445169212cc40c881d16b61be41e194490c5214041bb8da70fc24cb44d18cf303c63a4c58644418c52221c44188dd10be110471084e78db21d5c13541e38b86159490f81e289675a2c40c449d8e1a4cda137c88310fa09ba239c17502e2367c26880ba883b033c2b843a9803a191c269423d8e122a6a0bec6390a7605f4113c0010fba072405990e50ae2214406c87e483bb051c2dc974517e1075e9f981f91389073e4678b2481a318e40684167984a2c5a044c6b701125522068c0d10cdd022635b804313d62aa40a1808902ce2aec1d48cc700fe10747d78361159e0ffc1828665160618dc36a416795761adc0a1807f1c4e3ebc84380491bda2c841c781cf1bb62c9c5948b25062a18bc33d847b133a164c7dd84b302ce0d34299853f28920ee44e3866f0df2142474541cf964a2ca459389cb131a244c50e8f472336077451b89f7154217cc177978d0ec2425c5c287ab09ce4f6a044cf310d6e27ac0a183a901122bf420e8abc828718e4878872b01a3271c3368ef90de902264f58a6c80872b2c0448b6100861adc00482ef0c72050c33781d90cda11a423980d11d220dcc0c080f71dfe0f14a2f809b1502089c5e84143808602240eb800881a318e435b8e230e5633b2044cd9116ce010c565837307b2034404487af1aaa26f411e8ab1198e415c182850b100a2cbc0e7809a81a336445b38b3d0d6e11d46fe807f01a2127457140d19f5e11d48438d9116ce0f6435b8cc728b62ac42e784b10ae212d405e85330a821eec10e8ee50c7a3a8c0ec8b73181a0cc42de85eb11e22574802404395962d240a18b530dae03446c886bd16ce010c88e804914361decb0d4a1b96ce2d2403f8a011a851dee35e911d1b222d9c1ec837303ca14a422d8c6f268a25a44de88f306521f4440585bd1b6a2cba294c3150ae212d48e185410a0a1784209801280870f645a48b530c4e2b2c0f28ae3150a31fc477845b195a301c3bd8d7d008611ec25840d18dae2d240a18b53159607945b080090a520bbc068896918de116c0018181068e286c57143478ad63c241f1831504f23f5c74d83bf0c8e02c42b840d195962d240a18b530dae00242948b6105de0dcc0f28b3d11a623cc43a8c47048228a4102804303022b8c3f383151fae0344784881704f2310474d83bf07e2104c323971d18d2385455840d181a20f0ca24833108e234da068c3151fae4b348f080d082871b5c1a38d9116ce0f6456583731692079461e807f16b628040a18629137a23fc4768c790cb130f6355834721c2121c31f961b186f0c743ee43478d56002431f95790dae28b43ee83470006060482c831d090e30b21a3d4c7068e4cfa5e8cb61167a2ac459781f903020f1411e8913212d1b5e36b961a952f15bc2b580d31736511a3d7c7af1fb1286e102836503ca264483149e78c6e1d1a4bac99112d92506067856e8a532b2c1b98b6116922d9c4f3870d07b21f4476b44d38de21bd429484d28d1f0ee420984110025142e35b8d71167a36443f2836307b21a3c6ab8f3b08ea076463591890f2e142c3d7c1f927e51a3e1ec8363167a364435b807f16b612746358d890f2e26f40ec88b10c4a18bc3378b530f5e45cc92d449d98ba4644727441d845e0194004807f1642331c1b98ad314620c140bb86370daa4112004c009137e263c5ad8b6100b63964565841d16921bec6db8b60883b384471140099c22388c0044165809213f2004cb5b16c205947088b670dfa2cf45868a93142e016c03f8b4917a22cbc2de85c70b8a0c04565856b08b63f9c4b08cef12ea) (q (ReplayFast.packedGroup 6 0x38ac1aa837d20fd0d560968b0906aa32749ba86f907a204b43858b57081318e4a76440799e60c1c1e7832f193a1fd4405815f0b7a4dd405e8e2b025a1504481855b014a10241488e5b0742061409888ab113a101a204c0a50ab6057c2de84ed017a0094434889f080f032c1be915e87a333cc18383cf065e32743fa880b02be009471583d10ab6029420383750195101e64e87f5079e202c9ba84ed04fa150448183071132227c4538869245e0a4472d8b490742102409843d199e60c1c1e7832f193a1fd4405815f26ea13b40128e2b025a150448c83d106fa02fc5278b45245a432a1e8c307193a4dd407e86c719e60f3c1978e2b025a0f441bb8b4487a332743fa83cf1016057c9ba84ed004a15044818307245e38cc4348887115a227c46e8865080e09b21aac1c1079e33cc183832f193a1fd43ff880b0b7a02f42b79740838309f474481c106aa32749ba870d0fea0f3c405906b1eee240c3d741c1872e3274096827d26ea1be438687f5079e202c2de81c10aa633cc1838b2b168a549c327853b22bd070664e8541025a2014507827d16120f4446a88a70fea4e0c5b283cf10164dd44818cf3060e3a5436c832f0ab6030c203891903820e72402cc9d04fa4dd438687f520d60f3c7bb880b12060d544028b0d1d2a1ebe36c81552d9e1ebc0dc89f111b11b660138c9d26ea1c343fa83cf101613b48358f770a82240c1838869110e06ec45688bf11ba24640f487af01561b62402c355004e32749ba870d0fea0f3c40584ed20d63ddc2a0890319e60c1c9c183d1110e229c46a88bf0f5e101c195837b03d2001436cc1b92e15101e64e87f527060f3c405937512060c1c2ad80c3123204c40c286d886ab0f3c67983771c550706203840903820d5236cc7bd2b1a1b640e047bba4161ef23d7c7f5079e0c1c1ce96cf0582482a3bdc599161d11163138b128627293c5078b8884fb00040968b2b06ee000464e87f5079e202c67983070ef60caa096c27d062632749ba812d1dea3f020ddc29b291a06ea13ec12d005e2cba122c27d025b00bc0008043025a00bc0008043048a1ab40f78cf3079e0c1c3a44245862600bc0008b4903de33cc67783cf060e2d4c04d86270ad609143a44313805e0c4c27c8043000211143588b29062632743fa83cf005e13e4021880b0b7a1ffc00087bf19a63ddc6a58b26888b0c4c01784f9008600046798c9d079e0e5c3f58d7106c211149ba8c4b1eee1be40ec9155164d0c4e6798c9d0fea0f3c3ff830706261fac1b093751016312c19586f90b7a076405e866f0c6e15bc3d0c09b0f7d0c4e0178cf3193a0f3c18386b90d3e0c4c3d0923f06551e863fa880b0ef71ffc7b087be885b0e6c1d08185221d09f664e87ff0f7e32ba017c903193a3ecc1fc86f90f7a099413e842d0c9603f401785931f9e10b46798a2910460e5c7e28c9d060e3b042de827d19e60f3c35f87498fd615bc1b08f5c805f32742a9802f1642026c2c9c63f1a8d10b664e8fb3060e240c1fc8e5b1d8213b42a0958d02aa33cc2168c63110e312c3de88bf03723a540f4442d84fa0d841b9842d1d8a2afa216c27d06c2358213ecc9d1d82240c1fc958d02aa3ecc27687bd060e396c2a08cf30fea0f3c21680250142221c441887f117e237444e88a70b2609f45c887491c560dd4065855b026201c40e089188e9306e43a481e884fb2c1c6a9827c8e933b040aa8397045e5c84ba6920b0db301c40984593993a3ecc76084ed12060fe4ac68155060e396c2a083cf0fea33cc3de8f61085b0cac197837306ea009c0dc827d110e2e44216454199e632743fa83cf060e150453585931516304c7d98ec10db21be42de8a8717225d3453d8a830ade18e405e832b065e0dcc0ec8d6f14bd1b662a08a6b0b262a2c0478cf3193a1ffc4118fb31d821be42de86d914be15bc05e80d50dd3255c53146d987f201bc036806b009e023c025804d079e28a41b98a7b1896076479d9109140e245c71b459399e60f3c1838593017a356a2c9c54114d632744a7453b817a0cbc0ec853b0cea18e4ba44541993a32bc2e08a76837719340dd4515800228da221c443227107be00081ef0a2a1754150d351008507be0008043025a000459e85d71b222d9c1508ae3008616f42a08361071a2ac40d583d90afe164c58f81ef138a2a046d141ef87b20004a1585bd063a173c1f88423084e2df46d180dd00fe07bc2c745cfa85616c479c92588b27000402186e90a8115fe2338e430ae115060008d6100851456000812d00850a860008d25008500260008009054213e4021450b870e2982150c2a100022d945b3800903c6142c7ec954123162fcc84c84131aba3204166450b80020a845b385410b7a13745b242a18012000415083130c6e1a8c74d961a854314544ef86610bb600042c9850b03e20a8415687db0c76586c0d8c147077d00260008ae303622d4c189800916ce17544ef85db0a2a19842c9850b013607c43ed863b16ca2b2c18296532c360fc40a392588627000401585cf008500260d88001062618e42bf80431cd2026c0048745285607c423a8ee48aff00042a08b650fc2268c64e85bd0ffe000418986392b4a3552189c313000206c42bf86d901360024a15801f03e214ea36cc00103c515fe000804303c50c4e00081b107b20c4c586809b2bdd0c4e0008ae30bae) (ReplayFast.packedGroup 6 0x2440468365092108ee04d8a72846f08bc1b983d923fe244c43083af046e2a0c1ec837323fe244c4308f3b03b244f211bc3d906e647fc4888c9d0ffe01ac036806f0096013c0a187f3085a2794113cd550b7a2dcc3d0414380de01b4035804f009601340a18a0704760c0c1da8227151601fc11b8d91151e0f6421691ff06fa244c0ec8f82846f050c1138a8b150e14ec0a18227151601fc026806f009e01b4025806b140e1bf42164227876a08ec3ed804d00de013c036804b00d6050c5038091011a024c11b8a870a822ddc11389a9135a07644c78cad10ea1eb43d5823f23fe1be43a781fb078a19cc34d8a67089a1cfa11bc3b5009a01bc027806d009601ac0a18a070b261a74326823722122a3c37c87f307b20f42326c3b504760c0c0ec864d151e0f64a2e91fe8c9b08bc11d81c903e60ab42c9869d0fb642a43358d9b14ee000c2ce8a6714de3a6c55a459384760134037804f00da012c0358143140e08bc6f3866f151e164c218c1c903e90ed61bd843115150d16677834484771934545823b03b20ed2326c143009a013c035806d00de012c6e68de704760764326804d00de013c036804b00d6281c0488093227a23344308cef131a3ac45478d91150e016c37d87a88c9b0134037804f00da012c0358143140e37346f3823b03b202440498d330d4a2a1c02d86fb0f52263447f8eb10a7714ec54744e79a6644f211dc04d00de013c036804b00d6050c50384e715161934547866f047629ea337c37b03ca383c682913c84770134037804f00da012c0358143140e139c545837b0c9a2a3c11d8a8722121be40a184e715160dec3268a8f0fc2268c64e804d00de013c036804b00d6281c3f98b8e8477024404986fd047519362738a8b06f6164c543804d00de013c036804b00d6050c5038dcd0a8108de11b8a870b270dec026806f009e01b4025806b23d6379c0f28226846f0dec026806f009e01b4025806b0286281c11b854180de01b4035804f009601346f391931a0a397a11bc637046d139e2738a8f028614ee0328a7289cf050c03f804d00de013c036804b00d6281c1be842c88630d84516442d87b20dcc1e8d18523fd0df6037806d00d6013c02586f913ca18dc7f6435581fa387211bc0910126089c3f081d9135219bc4c789d2839b208c609414382862a3c048806f00da01ac027804b012601340e68a87046e379c38687ad02862a3c0e68a87009a013c035806d00de012c11b8de70e1a10b211dc4e70fc108de11b83550c7e19bc00f8a72839b08dc0e6910714f507361be83550c7e08bc6c19397039a08940a18a8f06aa360c0fd823b119a150424c8a6686fb1dbc0a18a8f06aa18fc037806d00d6013c025804d07a2379c2c9853b08620df411d44318786024404788cd195a150448a8a671e460fc41b984308b270134027806b00da01bc025835507a2379c0a18a8f21c2360c618845303f60c7411d8a6700e2233229dc04d009e01ac036806f00960f446f3876f02862a3c31f853b03f608ec466854114ce0efc3788f8b027e29ca11dc1e50122023411d453b86aa360a216d24b131908de11789c703b2050c54783550c7e0244046808f07b20dcc1da843b1516244c488886111da04b411b8a850652299c0fd8a6306061a549d186970d1e3c3c7ea43d18e46164a1dac37b044f1f84636913c828708bc1aa83b514f6089c4ec863f0e5643c40a189c700021bc43b78852844f276439590f10c7e36444238143138e2eec1138088876b0d541e88a8b1a660d541da8a870c9618fc117809101260ebc4668cad10c233cc48a898d145247fc3d6919b14ce0f0c37c874f1932207c34986ef13be39f21e8c37b07a1101e27a86f487a30ed454383550c7e024404687e11352263c656919b10da08fa1dacd9115160e041aa8091011a1f844d48cad047e0df60fd8d8285971bc43e183b505960bea1aac35507020df21aac35506fb1aac54543558fc226a465686a1232509d65b395f904e90a86038917c84fb18fc948426d8086078a0e0cf8b03c506eea1582cc81ab18e400f844119d9010e021874301aa0a820c2c6c30d21035606a887b008503560218d91198a035459781ef230103565978043167a07bc2b780bd030a2be4b6284c909a206ec55881ab0086399406a8ae283773644b9880cf07d23e2c03482f91bb906160218d91030a3314558418583de36d42b78ae306da042405e81ef1b222d9c59e905923862fac1ec85b9123e13446798c37122239dc75941558fce438a05acbf109a20c72055c7ff0c6e29946d88d570ce21be4ad281d9016901c613e8003015608bc1aa80270a82240c64e87f5079e0c1c9ba880b053613b443481bb115a24640aa8071000a06e4b6f40ab84fa02ac64e8e09167905561aa89030f7a06e403840ab993a4dd43fa83cf101613b41aa829b004e07042a08903060e0fe43de958d0372055444389830156246474a807081570a6c32686cd0e3501c61aa8c9d26ea0a6c3fa83cf101613b42a08027110e237444188bd10d222b4481830703d235e413680ab026201c40c287ba86ab33cc18383cf065e00940e08541120632743fa9375101613b40af83d10c96101c1aa8869265e22b448c86cd08590d566798307079e0cbc64e87f5101615846798307079e0cbc3fa8903193a4dd414883a10142396c0c2880b02be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36447cf81072e9d09ce7848ce483972b0453f8b50838f072c0e384070751094e67f84f5075108fe3448af481af1abc31f80d68477190432193ba844f00642c84201984e12344d885910c86410a03cc04b005e240c1868b931b72101483e929f081a146c82580750152029c46e89191b5e0e8c147915c807308041048ac0806f166457e40358fe23012017c02f149e094c51d802f149e00d45198079148616a485e8a1e806b00bc11d40338d5e12343db402f805e28cc01b8035007200cc5138a3b060a0d8c19f88fd11f2246c4e5851514ae17bc66a87cf0b1100ce03c8a430d5600bc519911d143e167c51d402f80f2290c82e802f00f2290c51b80650c7e1972017c22714a601e45218035047e292c4258a570fe228dc0178a23130e02dc5138d6b0b7a3792017c84b14ae089c51f807914861fc43528037006653c46a188cd14ba00bc3b7863f03021144b41423f8f36145442841698c6e05a2113c0791be2290a03cc079146609cc1138677006e00e411f86250c5e189c5238a3f09360d14340874f0706295c3ac8eeb14950e0e41f883d2b4e181a11fc037006658e44b988d3068a28fc11f963912e63a84139838306c20e24683438384e6089c3f4434592e6234c1398227006e00cc3f287e90d621ae41b08a4b1b86288a139ca4f068a0ebc513827314960dbc1c14273875e289c51d836f006e00e47818a3f0fc2168c4d48a2f180e1acc75d8272875f0ebc03c8a33076a28ec2d18a2f16f611d424291d708390ed651f8377007200dc78143af943e16a451d4227868a089c51d4383806e00e43ac91ad0fc1094e1bb8a271a0e3a844d68e9c844f00e401b8227149e0ddc7818a3f1046213c1c18a271a0e0c1447b88fb19e6301c67485a3148e28dc51785d504a50e0e411822710a600e401b8a4f06ee3c0c51f8383145e0ebc35a83b5148e33dc6fe846f02750ed61138a4f00f228cc01b803919d2301c4e685a91e8e468450f43af844e293c0018a2b0fc23a6c4d48625180e58e21c1c2270b46293a113c0370066089c51f851514ae0e0c5258d1112e6234c75094f1273a288c6928a26870714541138a3f1b22295c01b80330072344c4b988d31d4253c49ce8a2312ae289a1becbc905020fb2113c227068b145452b4227868a0e0c52987f11046288c33b803700720dcc1be8a4b0d62000c0c0822719d2291c24d8dfd1e76271c31c86f5089e107a113ca530cee25b464e822686fb00dc01980390eb20df21c1c345144600dc01980391b22292c3ac837306fb1a046158dc2868b01e4519851514ae19dc1a2809b146d0d167e58a530fe21ae401a87eb09f20d845138d07060a379447b83d90b7a33cc3a4407980f228da1a1d16903e23c22139cce9148d01e603c823b949e167451d40798002295c11d8a3b0bde09cc4a48947180e272c1a18a4b00f2167c50f40799b22294c88e8079144d0d0e01b80390eb2328c34142738002295c51d85ef047600d401c85890f9e1f5c2cf8a1f223a289c52b8037006a34ac1ff8342847709cc11d86b7149d09ce11d8a4f006e00e451f8d1312e6234c3618a3f006e00cc11fd4f1144508ee33b87df005628da11bc63d0c7610720e6c76317f6111c65a41999f6a2cb20aac41907763d147eb8140826f0a0413c8141026e131c0344091810602143478198811f2ca46c88b2a80d739fc5e286ad04e601ac0009167164101ae31f87810c0e38ea011c04b004600cc5e1404b812201ac545823b00d62a2c0258a5f14e6000460981550dd2055454783d90fe2023c1b183ff039a3d846d141cd82aa2a3c1ec836323fe33e49c5415580d62a2c0258a5f046e29cc03285d502aa073452d87ef020e512440a90e5152e2edc06741cd839a29bc2cf8a76839b02440358a8b0096297c0e68a8f015e08ea0e6c04b14be01ac54581cd0712298c182838d14b60d841ec83b5122624444768c9d0656354c05e8a6b0ade16f47608c12839b01ac545804b14be08dc05781cd18e908de048806b04762a2a048c04b14be01ac5458f4b1826012c52f806b151602440478361071a0e2452d8a6307fe0c1421c891311f22f9419e90f714dd03ce24680f282871d44928406d8df64942035cc1300da298c1ff806a81273c2440f406b80da298c0358e9d19ae3d9a046c07d00d101be1ab850b06bd01b60258a5f14ee16a42ce8a5b183e29ba035c04b14be0d8453b838306de296c531859d1a3e29ba027c7f7105901369d7813a809708dc5458381046e2a2c025808d151e1f844d688750769012e609806b00da0134037804b009e050c71b823715162a1c3ac924f2335023611b8a8b045e023c049823f135226ac4d68cad12ba21d41d7808d0e6a298c53b91ff0786207c2de86230b5216742f591dd14b508fe8b58237982608dc5478d91045e208c11f8a7b0112076c539423f80d601b4026806f0096013c0a18e37046e2a3c6c88a870eb2466c4c68861045e192c1b983ae846f08dc543823f14f61adc1a281d906fa264c43a8faf06c20ed61ec91fe86fb2a1c04880930f5a1eac37c915500b50d1611b8a87047e29ec35b806b00da0134037804b009e050c71b822f0122024c2738861131a1eb43d586f900b61d64549800101a108fe035806d009a01bc025804f028638dc048809303ca1c341a28cc0811b01ac036804d00de012c02781431c6e) (ReplayFast.packedGroup 6 0x271c9ac46638c7618f43a286631cc601f42b98057077513f604480c710462c940018181165a2aec1b68a89164e2c8427e86f91f6626f44db8ddb18ee3b342418b0e89fb421c044882329da21421b6c9f715a628c41028582802b2a84569836d146227dc1828015161e46343a040c781122cb44fb91a309f22b4c3dd80bd22ca031a044c82309fa3f2c6c882fd011113f6587891f0cca2c944118d91011213f434680488ccb208c6c887df011e251c55d866515a602246638164928f2c3c48fcb210b3e2ed4550491ba0be2b4a485c19b203523f62478fe0812b0f1455d8095199d0d4e1a9831c91f7021c041860891e310b4462820a91a728245c68c4f0d4e1de461d48cf9242124228fcd3f1b7112c623a84b1096a147c75193dc919b24b41a248cb8e9e1d645d180428e3f0ed44c1871e91834a3430542fd815e364427e82fd00910d0e35d8342917f1aec5b983439d4a32941a148b580ce2e62447c7830ded222e40981ad1735201e40f82b31e111cde04387dd13b64e8a33ac46f063903865518b1115aa038452042fd85fa13f2327c64128a518ce2f58dab1655172648e8490810b11dc04245098e9e09ea265c07511ce0bc2128c4750a0613ec1289168898b35c42e441c58c6e071220dc41b19b9115e109977680b31a8c02c44418d6645a21aac6470de90a0e31787f70eb237cc41489cb1392376c446867b0a223fda12ac05b088108ce18a864f0025021639b867480bb0954048801d028a02143ff85d500ca448c2da8509098a24dc02e888b28921cf440f408584aa024400e8283028a020c000835504b202142f581a1126e4de43ed83030466272464e86332b4a16f42398467009d08ce00080432b4a257c83d91f316aa132c11286a519190216041814504aa0d5412c80010506024400e80850b6a16ec11985bd1daa115c74d87dd0606013c00095a508e626dc63b80fd0ae202f44038a5101d5201e000804320f647cc05b86a51859013e0218b592aa259440778ae1168e013c1b189cb0ae223b405e832d198a5e8212ccd9904b10d5612a814501060d546cc823317dd0956048825509a21914891942b04f25984158928c86ab024400e814501060d5418a864f88264de21aac0012b4a0a0c048801d028a020caf8864f100e4de40d085b50b7a0d54aac480780020a0caf895a5012205140428303100e17acaa880eb0b6a16ec2de8ed508e626f44768c63233a15c41ff80bd0f6d201e32795592b4a201c8ce95a516aa41ec8f9874f0fb6121c80848079392327423985bd275d193e5b2888316c60de4b2295d48c6714242b5447381fa201a1c8c145010649641dd937908e60fba125c1230242092c1c842df96ca2d24a778b528123051432785b50baa0c74b1f92590002223c427863304f202441548057033a16ec14190590fba02ec31f86e7019e00ac3e1858f05bd223e0a2864f0b6a1754b1f8001063a4964319827901220f0c209819d07e216f4021842320b202ec05e80cf0b921fc440589b718ee20b472780ea8c9f18cc18e81a1033e16c432791228c670c740428633034216c40a28fbc888337045ab42a596c635e45a24283854a1104141888e8c9f05141dd925909924ad4239806885070a0c0db8bbb0cbe09e4a15428388de18ec00e82a508820514141888b2c7d0a0e81c864f0505222e00e808328560a148918573251a1314a249022854b05140419507054a50acb1f91230342222c2b9888f098a1344034828502e24a32447d507083e1cb2445c46f083e539a152c145054a11bc18e841f2cca4962152d507028a222c92c87db20721ae4141c2830ce60ac4152488b83421adc4454441888215c40a281a12c7e067488d966508de06dc18e8ba5017511060a281a10b6a58fc2b484411117021481c93530c7618ca444c75d25a1221e0a385b8910b1c2c384834491073524b8a48818352069c62c834490ff167c598487d932223da43dc3d71e5111162228b148f430d8c14b88f90f4121de24d834490db101c1a241cb83962cfa435c9f30f762c72434c9cb0faa25ba189d6ad17f1012e025831290cf012c997426f809609ba11ec04b047900be017804b252d218e017804b1195217e025802f13f1216e025802f19850566025802f02b1215e025802f194d20f6025802f10ed160e017804b0b051a1e017804b0d0d1d06017804b0e81201602589808fe7012c0178edc89d700bc02584ea8fd3012c01788c0853f012c017829e8f9f00bc64a47bd805e012c93e47bb805e012c65547b7805e012c45a4015809600bc00a40e5809603921a8c02f06a11ebe01788628f53012c01789e08f4300bc025886a8e9300bc0258f168e87012c01794568e7f00bc0259068852f012c01782968e3700bc91646e9805e012c96446d9809647ba366c04b005e509a34bc04b28711a4e01793348d13012c01792248d07012c6f5466f809639ba335c02f22ad193601790c68b9b012c86d4593809600bc5bf4589809617322a0c02f229114ee017804b209514560178866801700bc005450b805e216a273c02f10bd126e0178856892300bc0258b84885b00bc025888e880f012c017888a87db00bc025888480eb00bc025807487a3012c43443b58096221a02ac04b00a90ebe02588828707012c5e04345809621fa19fc04b005e220216fcfe905be1e32147c1812a62)) (q (ReplayFast.packedGroup 6 0xf540a789f7122626346b38db71d2e15043a7875d14aa21545924199823e2ca40358abb05de023c0ac8b2d108e022459183c303321be40f28373035b4914489898d1c0106660448b23011e056459688471eb630a418c8b250c4e0f0c08f8b2900d62aec0f2819915a6417c743419986e60bbc182877f28be0fc446541598332244c0358abb023e2ca40448b230e1a06644c68e9716420bbc0d6861f02b2200c1b9843a835b047c594808916461c34a8e4199823e2ca40448b230e1a01ac9258aba82ef191c1be415980d62aec0448b23023e237c594411f8d7a35c4047cb21008601ac55d808916461f7c08f8afd02ee1f3403f93f32076023c6c881e502b22c94bb1875915a6258c18a86f9033201240e9834708b611c432b944912c2207c63b8f09179e0fc46204199862a3f5c88e838b068e12a41ac905929fd056681d8d9100fe1f9c0358089093205647848813102e09e4987825305fe07d4403417780d62aa402187df02ee023c5968089164601ac55d81ad0332269c6a141ad81122c8c0358abb13ee2b4c518883c83331f7c0bb808f1652385c1c58aa122ce020e18a8fd704fa27748f08489181a115430580830826242a0bbc04301122c8c3cd8177165a157cabc8b2482ef0224035811f15fa2c8c0bb8ad3035a06640e7804903a60b6424c8b250c4e087216cc79b00d62aec0448b23164e0b5602d8e98843b01ac55d8089164607940218b250eb23a644148b2713960d1c47f8f4083a71e6c0358abb01122c8c2f590371d3630344fa8647164a2c9c02d86fb12c5073e021811f15fa0e2c2518b0f206e01ac55d8089164607944fb8a2d164a1d643d49376835b01ac1b98aba8333010c7d6818100d62aec17780891a5e2c8a0bbc06b00860ccc55d836b02ee022459183ff273e2c9c31f82ef0f36047c57e81991e121ccc0d6843307860b5464c8279261e2a4417f8431100d06b61ff806b15760dac489890f11f231dc66a882b161e1d3c28f8c9903010666035804306662aec1b5817701122c8c1ff939f164e18fc08f8afd0332244c48788f918ee33544168b0f0bd615ac2b7851f0b1a11349238180833301ac55d804301122c8c9cf8b2705de047c57e8c6908662a841e181ad259905663ef808f011201ac5698abb164627dc3e687d1146207941b282ef15560f0c1ea881f0df219544b0896919de31dc5cf8875131634849528158823f010c3ef8199011e0224035811f15a62c8c55d97630b4a2c9455085970fb22c3a0ccc043165a154c3df811f15a601ac55d89f70d0d047e822811f165a4364021808916461b241c587eb164a157c35e8b28823f411486c87df011e010c0358abb01122c8c364838b164a1d6416a8e99191e2c9a063ce97137643f2035c06b1cf62bf2035c11f18062c848b380c70b7a27dc057856b0ade2cb422d80bd00d62c940cc8b291096010c4ab87bb15a506660448b230e1a45444b48be711e626fc5c8837507b21f44195406b93ee261c7a58ad306c21eec9c5804311da212c03589bd1c5e2ca2063cc03018e364435f884b165a010c59083d91d82270c43a808b15423ea44ab8a30818f39ec57e80c7165a02bc5908b0f0b3e047a063cb210112066459280c7138621d44e0895d137e25ec4de88ed1cfe2a845948b230e1a1ffc4fb83d906ea06ac4288fa9087601ac17382ed1a4a2c9c02d8ad305b218a46498c23060a46641fe81df04d63dec2a088dd200a144c03a419996520224591870d13ee2c841ec89b3137a26fc4e188ff11da376c4c78875188633048a8888903be32dc8d18d2506c22a84569938b24423ea406287f307fa29e4248416598ee335208fd1a3154103469fc882a818f0224591893f1651025e22988fc81132c840638afd21b22ed484380150086211c0448b21018e2bf486c807f0c72066442586b7198e034404b86e30f020d2c08f8e74818f421c00a8043108e02240cc807f039e031c0b241cf8c721ae403583490cda11bc61b4165a10e0054021884b02c9031e044807f210e0054021884703322ed435b8ef08113421c00a804310962ca40e98aa1176a2aec177808915a60c141b18847165a0f64590821d0f2e07647d787e3018e19c45ed8639039d031e234801500862c8484388471096074c55080c7161e02245698b2d16520d8c5da8abb05de087434583f303021f6420f81ce843b0f643df861d1e0202ca063cb21189a421c00a8043108e2cb40448ad3043a26f44768363018d087684380150086211c59683d910962ca44058e2f171e1efc31c86f90439074e00a80431642421c4238b2d01122b4c2d28afd06c6212c59480b3137a23b4063d191271502ce1ec880b1c5e2e3c2de86390df215ac2b78cd30fba11dc26981d3016502265908cc7154246d400a8043198e421c42584f902c900564fb882301124fcc59680c7157600543468b290d621d041b684c1223a2b4a260d2df0b0620ac0fd874f09810db63468b290d6200540638abb01122cb4592911d06d91d0688e8a308d1b022441190870cc71e6c4284177964a1d6455d8ad3146208140bb8869105513f631b8e9a802b031c0448b2d10464fcc84388510d623a1c27e8637038a00542378d2889fb3a1c8438089104621443588aa1164206ac0638abb06fe2cb459283d9000606041b6831515122c9c48b83f109fa18f433191690ccb) (q (ReplayFast.packedGroup 6 0x884b96943311a254d4b8d411d8fbe15bc5b5411781e25562089c6c10a8612d2078d0831641024600d859d0fbe2dac55e80f10ad61f7c52c8b6b012211c403480d30036167455e80f10add024600d859d157a2c8403380f10fbe29640238669022602448168fa281231f7c5b58a5901e2019c3348113022e00048ce955916e6006c2ce84ef09a204747f482f90e5215bc0678ddd1e9a02441f4411d8b3a15bc4fd80bd0c2a1eec56a4113822613bc26a8ed508a6486a089c04714e240b408985b2822f1f7c5b580f114b2011c08b86692106439423380cf023a044c277902d0b65047600080631736191c13b85bf1032340c4e78d470f6a4d7208bd071003503c63ef801b0b3a29645b580f1070e2b5408b811d03131754590411d803616742de87df2ab222d491c80011aaa46744db83ff1bca31dc45940f18fbe29640238b6b01e206442b4811700ce02f400d859d0b7a04740c491870cd22c820c4c6c105f2098a08ec7df003616745b581d9055e0ab408e955919ce2c8208ec37724720f6468d8d54822f1f7c00d859d16d650ac59040f181a605bc7c9401b8fbe29645b5801b15a20c141b480f11626045c55c81c703ca02f47858189163a439408e856f02423c242ef862522562e6c7b683c515cd06260848ad1060a0da4078811715722c4c0e381890fc2268c67780bd0542383c0d78ae7162e2c6431f876f0ade267c0e9418996262c542228205031107ae1da88e6835f079438690fd27da116c6c68b82822f04740d780bd022d06261b487e113422e7c4d48c07060a19fca77833b275a3e0428c8189182a228c21641af8ade06bc0e9d42b161d06be2338ad106d21f844d089ad173e21d40d7822d01ba53d406d930307e2074a0d7c063034a06bc0c9818f1ac6074e573831d24b10486a5087e0822f011c233847108b62b44182836901e22c4c08b81d3162a07ac58c932d0fc207d48ba8b1713462684034863f19de33cc5cf935f03b2084c2b4821d03f60cec9d683f101ba5aa409081951e9e4a5458f421d88ca0aac0c183c5163a2b9c3428f6c842718fc1e1856f259a033c58e8215079e5c4457341eb95a2074c58a8117008e119c23881f500d20be4109856f019e51b410a864303d5084e2388ad1060a0da40fa806901e2119c1098685161d085e2458ba8842722d4000886b163d07d6b988b0e83a70c141b4811708e207d40e9806901a615bc2ef8183163907d6182836901e22c4c22d8b190fc245d44d183c319de454437c870d163a339c58741178fbe045a08ecad1060a0da40788b130ae202f40e380470ad63ee408e84b514e213ec034854503a70be40238369060a1f848ba89a313420f0c6798b9f065a076412e81fb07b24e7458e8b1f0e7a366a0e3cab902cf079467a411d8ae202f4568830506d203c458987df0fc2268c679832d03ca2ae408bc669161d03c623a8b730ae23ee42de80bd046e4f743598b190fc2268c64e8cf302ce4f0200dc7df16d62964078801b038e11d4a5386b30ae24f7425887db0c7a047408b9280838f2ae458981c7237e268c6798a2915ce0c544d18cf319de2c4c0f2837b03ea1c945e98b1503a631ba0fac9a319e633bc58981e506f644ac71f86570df2074e22d874b161d071e58981e506f62c740d6c7e10333268c6778c9d19e604961ec833124820ca405e86570fa2116cb92401b963203c455c83810fbe2dac52c87e1134633cc64e819913e6071c2b88fb90ad602f409285bd1626059c0d681db1e121984067801b0c7619cc0ec89c7055a357c1968ae706060efa0e3cb1901e22ae41c087df16d61f844d18cf319de27cc22d847508ce54345898125093a079451490fd0ade2c7432b8ae70df21a1478486251ed906b664e85bd08ea2c746128b1701aa18e445a8673038e07ca0b3cca524de059c58e419981e22ae43ef8b6b14b20e040cc847516e615c47dc85bd017a2ddc4d18c9d19e606b458e9233030506b605e8ab907023c246528661019e18ec33981d91abe0cb45738303082619920ccc7df163203c455c8b6b13e62c4c0929065134633cc677849d1cbe28a458e8b1715ce0c54209856f18823c22092d065135232b44d18cf319de0e043ef8a59021202f40f28c91065a0cc43ea83d704de1c3c71f40f1961e1f7c52c8047070e2dacb988669033206b4092801301e215720d6c047070e06b40348a7108ce073c10994ff19f9073e12f82a704c106b6238853f0969066610b826105e60b3ca15804d06ad04963ef8b6b14b25cc40d787df14b20e1c0238669024e000458f8b6b13e601740788ae7024a06641fc80bd2a362c741bb87b6824f40b43068609032a049a0ccc047070e175421790e521065cc4429847108ce1cec03480cf08ae207a0acc3871f25047e2f59035154229d456940958b462c82044c863212501ae0ac8095164e047c5948089164601ac55d83391d31025608f8b2900d62aec177808f16420564596884701122c8c0cc87e70f2a06041e181e506e60254183945f15420fcc48d419982b22cb40478847033220742f1816b029e206c37c8afd023e2ca40358abb05de022459189f703ca0dcc0d683c507aa06046868ad3039e23fc43088ed22fe2eb413741cf82b22cb40478847033220742f1816b01122c8c08f8b29164201ac55d82ef10361be40f28373035a0f140c08d0d15a6) (ReplayFast.packedGroup 6 0x1aa027c74f1a460ce200ac01500b6013c35e84c4802b2cec08e8b6700b608845a8804f155e00545a3859f12ae2c7402486bd044a5644bd0808316b257e47a389cb11fe376c8de88951a290a8603f95b527e209d618a8db500ba3f5c734942b0ee647847c58279028e1bcc2f08263899e004a041c3150d7a255c02480830a523f5c6da91e10ad2115468c4225802a2d1c08e89572f4208845a8804f0bd62cb42c6858f181a476c23d8e6923c2484413a857112da116c6414221844a088456442538dd20d12112cd250449088602d86a5009e08bc024825315c208843f2834f0fd5097e666825e84c31c6c32b425f880e4242129c333044b016c352804f0989016e08e805b044a1ab4aa442258442016c0278cbc84432c740278aaf0b3e2cea02dc11d011e04749a88b3b023a00545a38b5f16a2375456497a12b220884570805b062a01745a8811d009e2abc2a98015168e2d9c50990591b6a3a6ca15864504f2051c0d885e10786004c84b8ca912261ea458e42218c4e25d46f1404fa3460474027905f10a247e4027421d8342186a027c21d009e005408e8b670d7a5d9210ec6ab009f2b845648015168e04743f580ef06c25e840278b1d002a2d1c10e8b51060a04745b38221229a01fcada863f0e8d088600a8b4719e6427c51486250e8e2bda10ec3050439013e57087eb060a00541b0811d01de2b245a3804f16a2087643e8be2809f04745b38ae1002a1f9410e8b5f00062bdc1828b2d2e6215dcaa8956d044201fc027810d0062037418e80cf1a3108866c18f8b261e089210ec11d0cc5085e57b81f9011d084608e8210842704745b382131615084604d808e802b047484388510422005459681698d6e05a404d4015823a084435b8015198e1cbc3f5945b16762d9ca53847516e63aec8eb84b50b7a01fcafc8c0d0a66259200ac6b7098a005423a823727b900568d1811d16ce000c57b81f90029084610894a71cad084e0fc91fd0301084608e8b3b04222c7435b8e1728b612c4baa4211823a59448d18581165a026cb988745038d07d628591c080b7016c4da41db8002105c13f92870de613d42f341c589fe544a0d6c63b089e19b20c4d56d0c6e1a7c77441018c7e30dc268888f095e1292075c8d70921022e045806a8157030c0648876811706243ff800110a2040435f81ad01d602ac0c08043011604b447b891101c206445ba41ad9a4a040600080430a4202ae0fc80ab1d3606243ff800110a2017469281ad0fc61ee406c86a50ae228148fc8100835b06243ff800110a2010c3f881f9042602ac69281db0bd64474024857900c615fc0d6956d042e051c4b541ad8fe212c410840ab83121ffc000885100861fc40fc821301d606b4aa686a5060a071404580ab016d07160c487ff10a21a9402181db03ea29940e241f586c60c141ec83ff0fe254a407e883d004a4b3a0d6c001008603ac1ff81890ffe21443f881f9042606b42f5876325f627242ac95290d6203ac0fa92df0fd60e340ed421380ba17ac746877320b21ca413c8cb917d61b9437981470b7a133c92c8d5500260fc44de85e111f203ac06d8e4f01ba32c2108d52901fa350a0fac0eb07fe272c47c80e1032240ac54f41db957a064455c417d803e05f20d6cb3503222c5a0c4c1890fc906462f7811d008506260c4811d0d7a010c2f787ff03221aac3c641918ffe388a0c4c6bd0ffe1aac08e8e231fd10536230838d172d0476000806a816b1754966813f016a499208bd04d20762be2078c48f1e55035606784851c1902465c6848d0bfe37e200dc7df16d6006c2ce8117166202440ed8b2081231f7c5b5801b0b3a045c59880f1166e02441bd95590fc2268c64e8b730b7a309459a80d51641045e00d859d01e22cdc04887df06f62dac0f28d51022e0474aac92390e1a2e0c0b3865b0b7a372a08ec01b0b3a1f7c048811716d6059c05e90e51641045e00d859d01e22cdc04887df16d60dec6a881e50faa195432b870d08b6045a078c01b0b3a1f7c08e8b6b08ce03c404887df003616745b58a59029a071c59881e506f606b4aac414d8fbe2dac08e84671f721be4048801b0b3a1d147c58b312a722cd208ec0910fbe006c2ce8b6b023a05340c4955903ea08443a28f8b1662064459a42118bae2c820fac7df16d604740a681892ab21be42de809106f61f4470e41898bbe1cea0a6c11d0b7a1f7c048837b0036167452c8b6b03121f4418187d529c2071c59881e503ea177c0a6841d0fc2116c75541f581220dec26e955883a7177c20e814d8bba3c242ea9449029a28820e3c475046e53b20c8ce0f12d223cc0c84189823a1f7c00d859d16d6062404887df0036167452c8b6b2ab2071c5988475046e34e20e3c37b1a7a06420d7c65708b610720c8c1e506f64b82090c5dd1e12175413b83a8823b1f7c52c8b6b023a033c3ef8a5916d6034c05e8091003616740c88ad5060a04840b382111661059e1bd816682430dec312863d1662079409041918fbe02441bd822f0036167452c8b6b009a064459987e1134633bc0d7863d0ad6371c59841af8fbe006c2ce8b6b009a2a543ef809106f6006c2ce8a59045e064459987e1134231dc4d48c0716d6034c8ce800307b62bac0d783f12e5a07ec6c78b351f16405cb2b94ed0e9e15ec68a8b30835f0f6c97d882b166a1d3c80b41918c86)))) (q (q (ReplayFast.packedGroup 6 0x26f43cb8add11fe23b418182f5066202f41798bd303950bce0f28dff18dd0b668688820859f510c5d842c98832105c009877d0e4a306c29386f3074e206a163c93726f60d7a153c6051dde1e42150c20907f60cea094c9ad10ea26845cf83fd025210d2137c7e1135a21d44d48c07134633cc785832924820c2486f820b0cf909063cf886302ff10cc0bf843a841f268463b83ff199234ac4d48c0718e2083cb298425085a1f5418888a3066a161c074420f8702081466c415b86de0c144d18cf3065626b443a89a1173e02b424f8fa9075e027c80c40df86de0ffc063860f1a55031e4e8887521d900e659985a92ae2307c55340238072008c5a74039807233ccb7a403980721be459f81e506e616f43f080c713462d44677972b103e0f0c92083310cae02f422d92bf1649031e1b987e1134633cc67781e50b7a280c1ec87190652490419883090616195c05e815f0f7a116c2ba8b028047008c1b98b3f0b7a280c6c88b3316a24a842e285c7160601ac0008b5314fe0a8406388e919e623b44808911137a2e3c91786f901fa0f4432f8db523c222b45779717013a588425c8130818f2cfc0118d9116a201ac0008b5314fe4a84581822f1ba209d407e8039804616f459f81e506e600e492289bd01be23bc6798be713464c2c5bb80c681bf07941b9832924821f4471f8d43018f2d3c6c88b5080732cfc1e183d916a236445a78e3f27423b6a011cb3f00462d3411781e506e616f459986110c3e252c5a980390df21c343ce8b51103e0f0cb818913121e23b463b92f5065100e630f84e505de07941b9822f140600e40b083d500aa24940638913131a10e46db82c908061502063c1e506e623fc4768f2121fa15943f44039ae0649144894023969a0bbc59f822f03ca0dcc2de8023007223bc679898f195a268c3d58e970fc244ec37c870d09da1c445a78b511032207c42c884707862d4cb81875f0806056c71b4039804600e45a682ef167e07941b985bd01be1eb4063898d08b623fc32a87d50c060cb469b8b0281bf07941b9822f0b7a1be438684ed0e222d4406f898d10c2311c40f83c31816083a06fc2ef03ca0dcc11785bd0f563a5c37c84ed0e22037c5a787e1135232b4623913b1b52083e5019703066231240ab820f118a0eba06fc6f91032207c42c884707860b245a9970306621d7c2018e0280472d341778b3f03ca0dcc2de8913122a243c43088ed19be263c63b8c4704821f843d58e97058e2d3c37c870d09da1c445a88b331032207c42383c316a60ca4198875f0fa2057c6ec802280732cfc5a681e50b7a037c01c8913122a23b44c78a69150a09bc74b4039969a0a9c59f80df16660bbc1b985bd1ace00e4477898f0f563a5c37c870d16a2206442c884707fe2d4a01ccb4d054e2cfc11780df16660c1417781e50b7a27a45348a85078605845a8881f103a1be442387ad018e2d4c4c484e907fe00e463b8d211c6d0a9e182833306e616f45a682ef045e280c5a7903f134626a44d68cef19e6263c43a89e9059e2cfc0f2849d02ce29a45a883c3054e35fc74b42a782be13941538055068a25442e88c110aca0982167cb4d169e0ccc117903f135a21d42de82d9059e534c1ff899885b32d34199822f207e26a44c782ef05b21eac124899885b32d34199822f207e26b443a837305de280c1538b32859f0f0c1ec91b116a1037e50182ef06e62ccc1538915131e244c47685bd03ca037c5348a851b6e09be1e18d7f16a1037e3ce850f03ca1394182837305de280c47f886111da23e4922865521fa090489d832d13d205843158603258a24ec2a0826f01be1a22153c61f087605843e7403986e6079401c83fb188e334499442458f12181a0f9c1f322d105ae2b980bd11e904b602e80d31f1642247a6877300d232e406740e1811e3f3c3ff895718ea0d8402187f102d6022c0968181048a16f476089bd136e23e463b80e11a562e9a122c7f107b21ffc2b7856b017a119c18e8a4507e220b44e588ed11f24e2c0708a99211e2b420b5c7ff0d861f94428895700860f6407f81b100861ffc4ab86c30fca214407f8801063a05ac1f88c51084609142bc8d9d0bd64a2c37c80fd04c707c48b442458026182c2c7940514fa15bc2b88d2d11d506c6400831d0d861f944288957063e41640b5936918a2108c009877305ee09fc0d886c3284a4f5412e87c50942129cb668570836306c447588c12e3a163a0b5ca450ade15c42e784ff0bce05ac5fa412d80861fc43ff8397000604b44ab89c91fd508964b689c90905088613186f2842f1ac47784213a1de1eea0ebc3ff0b0505a6273893082cb027c19e411d860a0ffc65f408f823a023a04dd02f0c0d023e2a982110aa6010c04789870135041609888a90921026e02d8520811f023c2a9800300b60602047c08f0aa6468c035809b016e18fc32e8f30811f2ed42a9808f02d201aa047c7ff0aa6075c021808f0b8235542d29409136e059454f408f8aa60844035808f0ffe0412047c5530d7a023c3f5821328b601ac0b4809b0cba123471842138d7a023c6b8804315aa0ffc3f58361247227ec2a987bb060a160c60791a3282a265c36a408f80d6154c045800103f2010c0c0824526b5020e1b3972f080a4b048cb802e802b020c55791a3023a2d9c00a8151042d020e08e8b3b002a084c047405b83f2) (ReplayFast.packedGroup 6 0xc2c2734125964601ac59583770249093616789a3193a355404a83d9049a3174591424d849a35e2179d4a701290bae4d189a1193a31dc19f882882833d1418e83bb0772050413f8ee685d319f4340863109010b5679b904285a714e48f841db94aa20e4303827f03b64a1c63e42c798be51bc13f8606857b191c008880f15d10ade0358b2b171a006a04dc06b16560adc04d801a856f0adc0088ae8856f01ac59582d3062a51bc3c5801305d6006a147c403299905260358b2b15a60dbc3f089a1173e31dc518875918f618043e687d102920cf449c8587161d098e35d8262850f033c1ca412583ca0492126cc9f059d08c61ec8583060a58ea115c2dd034214bc009413790560b041154121824233da046c27f04f204dc00984c3099a0232115c6d308fe18d426f851303bb233425e41878e2e0e0a0bdc6270222215a0acc06b06ee2caa04acafd00d60254595415783be369a050c6bb1d7501b61dc83c107ca0062008c01100da0fcc5698159059e268c0bd8b21014201b41f98ad3072e3eb459783f507ee01ac5958cf31abe0ddc18383c5065626b443a89a9131e240c00889f70876055c0d58187157627a42a087ab1d2e077459283d30035077618389e906ee0f1419587510482226c46b85a310c9061e21d81ab1542055c32589f7045e0a1c592818705360a343d383a103ba218a0c3c5410f561eb412088a911760ba20bdc06d07e62b4c16789a319e604a466740a180da0fcc56982cf00d62cac1bb83c5135a21d400880a1087605661778abb02532c840358b2b003616a460f8aa0814301ac59582cf134633cc0388b2d072e316c5908d5f03b202846678a1908ea435a050c2cf134601b41f98ad3164206ac55081a500d62cac1bb8307078a33cc19580bd02b101b60358b2b059e268c6798d5f03b201c45968377060e0f1419589ad10ea26845cf890319de00441cb80ad086a10cc8428abb00da0b9c3e687fb18b6028459186bb21e102860d28157078a0c1c4fb81df0252482c1cc817b014204c445588ad114e139c1e8880508ba194a094c06b165602f41bb89f711ba236446a83b5100a194c22e84e7013e02fc6c98aa102b22b4a036c3c500d62cac1bb82cf135a21d421a8307134633cc19581570022421421980ad1abe240c4fb839b2c4206e40bd80a1056e44bc09888ab115a22f41e883ed03d214d43aa806c822f00cc5504011878a0c1c1cb806b16560ddc5948011165e045c7d6962b1cce3ffc6648105086a10cc974885b057a22641f68953059e268c1478cf3120617e419585932c4206a40d59094820b0f141838913122223b4481832b0736588416181870142054c082401196520e5c09485eb002104a659483c5060e0e5c0358b2b06ee0b1c1158ad307e60b3c4d189a1135a0a3c0948cf3173e21d46af832b1df6364c0568433181608c404f810b04990b3e0358b77165508ae0358b2b06ee08ac59680711a750b1e0358b2b06ee1f844d189ad00e221d45968d6304562b4a147cae9134601c459689ad10ea26845cf8cf3078a01ac5958377060e1e6c00885eb051e08ac7478ad3164a2c841f981290542594c2f680ad099610ca15cc8e105e10a3e0358b2b06ee2ba418383c5134633cc19589ad10ea268463b8903165e045c7d685f7086610d4b1081570d260776050885c80232c840ee806b16560ddc2bb87e100d62cac57483c506ee0c1c3cd89a3134226b4679807118ee2e7c43a8d5f06562cb47ff84b9165e004456983f31df6364c056843323ca08c4605809f049b03a417888e51149077603581dc802321240358b2b002208ac303801a84574bc460d841a8337105418a877d1e8618340cd82c6842f12342ca41f9a8a6500c26b41dd80362caa0d7c63d049902d63f385d5016a0c740ee413580ea535a096c2cf1a9d048633a840e81f7189c6898dcf11e103666028ad3025a2b640fc8ae11b222b743ac81af15ae04d407d8ab30242420c1c789630fd61be406c41f9835e04b456c87ff250603ec09086bd1da106be07d81210f6504b607d812110dd03ee0908a9915aa03ec78a40b58baa02d440a865e81f73014411812d0d5a06bc56e8d9115c2023c56780ff13ce3644570812d04fa03ea0d7c823025a1ab43cd8691026b2b3c56a8121281104b656a812d15c204845fb80e0825b33840908a99015e3c52090c121025a1f8c65b8121025a1f8c09a81af0d622da40fc806b1912420a0fccbf710a106be559812d15ae06bc57081f90d7a2b72096c135025a1faa0d7c1210fc62acc56b8d9115ba211c5718135145a2b643ac89630df20ae40354121826a3cbc3f28ab30d7a421c56e8ad7035e07e457087e7024107e601a88de835f2b7416a8ada824304d482e8ad9210e2b5c3138f2f156607943f286bd15ba2b341158e131452484c37c88ef10322f9c09081ae826b33845168ad3071a07e2096c7e5026a2b84569800110a204b42de82f307b200d440589b718ee32740008ae3071a000c0c0821703122b6c56c907b044a022a09ac7e515a61754147412d8fca0004b98856f0ad60a3c5708851025a334c3a28477026904b6000838d05ea04b4438428f8ade00041c683611b2201943f7888b0786197c06790591dc60a3c0be8cf9144907e600081f910e10bce5fb87ff011e2b3c8d18ab315ae00d45718e1706c235541ec81e511be)) (q (ReplayFast.packedGroup 6 0x1ac5958b210b522a8400d8007059e268463b8dd91352301c0088ae901262aec1078ad3023e0c545bd80f51d3620b423d862507e23bb2049c06b16562c8400389a118ee37646388a1d080e23844d68875134633cc1bb822f02522b4c5188149060a34ac05682f11a1101e6051816480db33241868079000a14ea01bc3f9018e183c7ff4007965e01ac5958b2100220ddc5748095165a001c592809b15a60c1403680371652168c3f08afd13420294457809f0126055a052cb2f00222ba4312862902962c9c64c8c371e124eba04fc06b16560ddc590801115d2026c5698305006e2ca43f089a319de27dc2d18afd0fa6024c3298443013e02943218641013a0a6a052c06b16560ddc3f089a319de1f4c329845b164238fc55d85a315fa004457487dd063a02942ee86af03f102960358b2b16420ddc3f089a319de1f4c139409f80d62cac1bb87e1134633bc329845b00222ba431f878119323c242b540938df21bec593863f0f022f4c64c86f10756024a036c00700da2c9202cc6370f020c6498786f10502537429293d9264201647c8406d85e62c8a003c095165a01ac5958b2100222ba41bb8b2f13ee027c363862f000e030459487e10ea21c0437d86ff134626a44d08b23111a263c6038b9f1c162efc0fd80e5256611240368ad30eca57dc7a480f10152029406d917507fa0f5c21585410f5503c61bb849b0a2a22e41a288c703d20f5c137406d882a0c541af91d70fba01b431d971d08aa49649bc8f0d11f6575a072c01115d227dc181830906160c14569841506be01b413286db0a22111c0b484bc8183004401b8ae8800f1b1c0358b2b16420044574837713ee001c185830501822b4c594841510924bc4153819b107d001e0358b2b16420044574837713ee00dc59487e125661d440a180c1134626a429c8537000e0294446898f22ea3fdc16883d703b900de0358b2b10920a9c587803701c7212409640c18c5e1f843a88143134626a429c8537111a301c7fb86d31c162efc22384bd037a05a204fc095165a01ac5958b2100222ba41bb8b2f13ee2c9c04f812116521f844d189a9134226b4679898f173e21d444480c107e2105c20c841510f63b9c5698507060a036c99480ad01ba081c07180f1123203945879471063a049467b8b22824b2464677865308860b1a078c6310cf2126c3d285390689038e3f089a10152038c45785410cf24942060cb2f00d62cac590801115d202545968b27013e0ddc3f089a319de27dc0928f45018205541eb824d0e561cc43998b230c4e194c32a845b0646246422182c70a9e152c04e8b0f15fa19140788bfd02823b9c2b9827f0f1e0ef2163c6270caa077c3a1829b801616742a84155818201ac595801115d205541828ad3058e006a0aac0c100d62cac1bb87e1134633cc677917502aa0a6c57e80c30e862c8c39582fe853700445748141236215ac591845b22a105063f38813028105560358b2b00222ba41bb814f21d22e6c57e881f0283275413c8f08818301ac5958b2100222ba40908b2906ee1f844d4898f1112301c4fb874f0f0e3f443d287a7028205e40aa85390a6e1d2421e849106060c541eb917515a603047a4850a824b2cbc0358b2b164200445748095165a2c9c0908b29013e0ddc3f089a9131e22244d68875180e268c6798cef13ee0f0ca2484d9024a1d3c7e88db70f4a1e9c0bc853705da1d24248842d10f622ec49088c5026a09bc1828f4903d243a431386530886118a092c06b16562c840088ae907ca51245eb8b2f06ee1f844d18cef107e205c09286250c722c8c139c65308b6168c2b58afc824b01ac595801115d22f24377827f0986004c5fe801a813f2c9c04a8b2d00222ba4597809f165204863b88849059220fa04fc06b16562c840088ae906ee1f844d089ad173e21d4090812507e2105c20c84151f5221ec21984351dce2b4c17381a70a0e0c1406d84910b4645d404f9102824b04840358b2b06ee1f844d688751352301c5938b2d13ee0c4419a874f1fa205e409283030faa0c24185830521be19f433d8ad303f619bc9808b0e824b01ac595801115d22cb4a2484d907c6268c679837713ee0ca4092827315f9049614d89a319e6268487483450e3e189c0ef8124866b2cb4593831100d62cac596801b00d62cac590801115d2512452a881719ca435a188c06b16562c8437c801115d2207c18889d504f20c7e78490d685ff01ac595801115d20bfc4ea43118df201ac595801115d2206c41a878702823cdc00d412180d62cac59083770fc226845cf89a9131e1be45938b2d00222ba44fb83c307aa0f5c090881b049a1d3c41a8fd102f20554181831515a60a842a087ab0856036c06e858f003509361e1806b16560044574881f13aa09fc13c8f09049a2bf217fc27f049b2114303877a82430f5c1ea83c300d62cac1bb87e1135a21d44d5895d13422e7c37c8b27165a004457483f1082a2b4c182965301b60a8455d8d810241049632688ae8243105c20c8ee70a0e10545698b2113ee04841c184910316069c6b387a30c4504860358b2b16421c3c59191b10686435a04ac24d012a2c9c1ec806b165600445748377059e268c64e8cf3171e1be40908b2100d62cac04a82cf134632747c289f71aaa1714591922f076a239c1bb8e19135a21d46798cef07b2049430e939885eb) (q (ReplayFast.packedGroup 6 0x19e0319059016a09e4033856b0ade03543ed831d089e5982033c0b500c6045c1f1827900ce038c92c831d1776179a071c0b500c6045c1f1827900ce41641d680e30bcd045e13c83b9077a1f6c18e96611776114c113406381ca02d436e8db30dc21b7c9ea87dd186e0ef4031806917363e2c08b8119090a0d4a08cc44d0b1a16b445a41178ad615bc22691c30b22163408c82452b9d018e03192871755039605a820301ca001c078c27f04f20174746942b0026149c93b8887076e3f5a072c0b50406001c07187db268e0c72071cfd7028e0f0206acfd701620f0205ac0b5076641647eb80c1828e001a05ac00720b2017400083f1001a314421392e301aa16d42dc84d1186e250431f9059016a0174000800d0182182206ac0010086416405a80150fe200342de942b197230dc799863f0786015c4059031136e16ac63b882d0116163c82180c183620e3c70b400d862a016c003800100ba010c0068fd71b6a18548f08cf70baa50ac13a8147002a09e44288fe924b217843f883bf20be0fc400983c31fb632a4847878c801b0354a2d838b000e019418a805b0fba15e4031857f001a18f431b91650d6e051c52284b108220962006c05b000e15e403180d50716038c03d85710182039435e800c8183001c03280150002035402d838b0af2018c071807b00fe0c543ee856f0b7a11cc4df897b0ae2116c0ea81d12ada06d407e82890c4a010c02e8397078216c41af83b914c216341e182a91f2a030423d917b00261d3c15a859b0be617c424888d704d61b4c5a58ed3168103960038065002a000406a805b071615e403180e300f601fc2b785bd08e626dc63b945b00860fc4a9a834d205a163c045882c81c703541c5805b000e15e4031857f28b60c543ee805d0c92051c355925908220d3400980bb24ee15a453840d5800e01944a240c782ea0fba060cedb01fa2cc459a8b3305760892054c1a7080610d204dc025004e0cc2035c74906c610ec95783d510d900b60c08af48023010c5b2400780d62cac59080070f9a1f440168b2d00220ddc1678ae91346006451c85a30b52006c57e8aa10fce0af4429888b038e2c8c84f81e515761b045d0831d019e410c11680bb031e05b202cc2f9056500660168b2d00d62cac590801115d2038c00c8b23059e268c6798cef00d62cac1bb89f719220164996845b013602a40608055124a116c0358b2b16420044574802d165a168c2d48afd08c62a842b5843d063a074a060c2cf134633bc72f8abb00d62cac59089ab12ba26a44c780070f9a442c29c93e30ea2401400d8117164902a616789a319e601ac5958377000e1f441eb90e90656398457e409b80d62cac16789a9131e006459180590df6030400387cd134633bc32a81df06ee4cb46798c91111a0044063809b01521d3c46a892d04d6391423f40c780322c8c0358b2b059e26a44c780590df64dcc2f580c1000e1f344d18cef0caa077c72f8377265a33cc64889a1173e22340088ae9092201d446b891d118e09ac722847f0e9e1d44a37820d15a64be499440c18eae4b42054c019164601ac5958377059e268c6778cf3192226b443a89a9131e2c844fb818d013621ec3a7910b0689016600c8b2300d62cac411802d059e26b443a89ab12ba26a460389a319e60ddc5908011000e1f443e689f7116e1ff402c8b25015220141eb887b03520cac86f843b0482057c3d1867b0d06188a054c059164a27dc0358b2b1642001c3e687d106ee00b459682cf134633cc00c8b231046004445b808915762c9c677879b22a2116c2d185a900362bf455082bd0ad620dc2b880470bba151406a409b859e26845cf801115d217ac0c5818d28de036c569405993ee01ac59580070f9a1f441bb802d059e268c67980191646208c00888b70112016455d408983ca38fc0b3832902ba201202ccb2700d62cac35794db00350066411801115d200b4596800700321b1c090872b116e1ff45948089164a026c02c4089805a2cb4395863901122aec0168b2d164201ac59585a3117e2bf2044c02d165a0b3c4d688751352301c4c789a319e601ac5958b2100222ba41bb80070fa21f344fb89e905de02a440f808907ae0d1429c90930e9e326418f408985de437c21d817f0352150404440a98786512421d84d903520d1200cc02d165a01ac5958b2100222ba459382f3164a02a406080c715760064071cb2901c6435a00cc06b16560b3c4d48c072932268c67980070fa227a441189ad10ea263c590801115d20ddc4fb95f70ea22efc1778ad3212607ec1a88315082a14dc09a835f02fe00648ea40c7964e0bcc592806b16562c8486b80a9005a2cb40088ae9018e207ca3e9448818f00b41a18b2c818300b4596806b16562c840088ae900c60f9418f881e815300b459682cf1352301c4c789a3111a01ac5958377164200444fb86f9194a1cd40a78b291c161d440548143177e0b4429c834511aa24b4926829d08fd02a63ad93c6805b0f6400387ff27e640047da81590fa22c840358b2b0b4616a400d8afd15420b3c65d89a3082e1e24679802d0656076c87740a58c7e361c987899f05f61a9c3e140a38e46102204fc64726d90256054853a81270c5474d8bd30c8619043968455227e0d7a003c2cf134231dc003806b16562c842d4801b1542024c59282b7217a17ac518882c8127) (ReplayFast.packedGroup 6 0x5143b98b5f0e9e2d1c32285af027e1f343c1852d16a200ac50a845b09fe01a4b3082ab055e1be4329896117ce33bc62289a9131619f43f087a703f60d8411a825b1591007e00685af000227140a2813f16ce1f3418d82810c8e30d41aa87730df2140c02b801f16be01a48b68b47055e5c445ee81fb0c3638942918b51005634444b68cef0ca6116c255407f828a04fc2688645036e454c5b78069097e004a03bc00d000227140a38beb16c6019458595590b16119c50a4065801a00045b3923716c5013e673800680871f840084015a1ca001a006c7df00b6023c06c800d03020fcc03f804300ee013c05a80151226272c8f395b31a1639fc54f4015811e03640278363001a06041e283f3008602d403280b30be2005454f8fa9187e02ba00ac04300fe02cc0458015104640dc02785f30be2019404780d9001a06041f988f906c63b8c1e288ed065601e483e8109020e14ec60a8afb134a228487492848167010c032808f01b20d8c0068ee311f2060483e80dd078a23b419580bd00fe02d46dc89ed13a20e3443a8d63034a048a032c065011e03641b1800d03020f1447683f311f23b8c19580790136013c02180831a4e27244e8887510f602cc79885530f5e1534315904e8167023c06c8363001a060402783c51a4e274443a8d63034a23b447c8ee320fa037419580bd255201fa032c06500fe010c589887f23462a92032c08f01b200340c083f3016601946dc80b713950196021882300fe00340459037002a01948d18dde816f023c06c8363001a3b8c47c929503f623b40598181078a0fcc03f8043016a36e44f689d1016e21d497b40b3811e03640278363001a06041e283f300fe010c77180b50322349c4e589c913a23784476807110ea07ec00a843305c202dc0598f30816f1ae40068181071a096c0ec8e2a816b00340c087df0ff2016a059c00700cb01dc006817d00c902be0828e668087006400681810006010c03b818480870844047800d0302036402187f9190d023e692807e81071fe41fc908e80ef006400681810006010c6c88015011e00340c087f5009e01dc03883f9122227248f38fff1a1617ac045811d22e101de6928043001a364400a80ff001a060404580b51c69019e2ea8006809f01fc65b8019016e0424006804f00ce0054057881111d22e7c63b8d91166e0604a70838901b2010c3fc808280cf0e24027800d011e2bfc03386bf1ae203fc0214067801a0604038891111ee0e2406c836101662cc405b8b370e1a358c03380768167013c05b800d03021f7c7e586b9002a1fd404783c915fe1fac27c836101b214c4a70807111ee24448a68d63002200046b88b37016626f4476832b00cf042c981404f81c2035c6c88015009e2c4400681810712019c0a640e19ac2035e692804f162202dc084800d030214c45cb88f91396006402187f92b65013e00c800d0302010c0278015011603567ff80b580e22722027c0b51b221ffc5888043001a060435680b7021218fc2fa80d708422e5c08188f91396399c7ff80070e9e013c2f58695090e0854b7181a30b6a05bc0d940b79546468c03fc019001a2aa2033c07111ed018e075826a801b1f7c006805b80320042006c06301aa003406c806300fe016c4e589c911da327407283051aaa0d8c631811e80b7019c006805b00c601fc045907a80b7019c031800d016e038402d8d8b008656e4070805b1b16010c033800d022e364405b81ca822f0384031805b1b16010c03381192b92045c05b8d91002a03f40068edb00fe03643b182052f920aec1b588f713920d04862895e8233046402d8d91002a045c03180b701fa00346c5804301c203641ff89711a6a278c08fc5bd0425046602d8d91002a045c03180b701fa019c0068d8b00863b6c03f979b127a20aa08bc05b1b22039400a405b80c6035400c8063016e03f402d80e100ce3b6c03f800d01b2010c4b3910c81c3016c057801500ce045c4bb8d8b01c1045e0318301000d03c646e924c816f02dc02d40e5811e39c205bc0b7003a18ec23780e5176a199a072c0b708de15c47dc8e42816f541c05b40cf8bae001a05bc0b72d66459205bc0b7063a018c00680bb1cc6033c7d786b705fa039400085791c461ecc39c826281cb2dcc45a85e704a236cc0f940b7aa0e02c48b24067816e019c03180fd01ab02d400a40b7816e062402d406781aa001c35287eb001a016c05b80d501b2019c0218d91002a1a9407289b10062022c2b585bd2751039600680b7071e016c02e80630d4a019cab680e5002636140a3896b26963f7a072c0870e6e1f6c32081471ba50356031800700020194abc40b78d5a1f9406a86ad00b6018c003800100ba02dc4288a650c6e37bc3ee8b8b0639035603180b580ca001a033c6a50eee1bb44258d751d86087ca478c9b0f9214ac123869880c7016c82c806301820352031c06320b2019a031c0b501aa3f5c1db93af250e2e6c28186f900c603943a780150b7a022c2f393b103dd0066000801881c7499400340d581ca02d408b80d50dc20ef415880570ad611ac75a40d5a0b202d4072811700cf001c0788bba80c7039405a905900c6019c03e811680cf119c7dc406380c6416407280b500ce01a45f680d501c6045e18e8dfb186d038e82c806300ce01a45f680d5098e4fdc00340d581623f5c32284c71c71))))) (q (q (q (ReplayFast.packedGroup 6 0xb6c6d2419d8d821b120cdc63d04ad05de1c381768327445404741918bba33920c7c6431f910626aac808e830b5d1c016418388d248720bbc0f502ed05be02386af02dd0596a11821d02c906062d9800682ff16dc003417d9b32001a0bbc21b28d60d743ed813b0926527c115859482e316ec003416f84360c5c17181cf257a3c7a0b6c6a90436535468787db03ed05a61bb808e82cb03d41c3835a82af1f6c32182230c82055a0aec63b0c7a1152086c7f91059029e7718117005a036405987f91c6a0f140868de113922744481887502160e6c43d8433014e0a2c0de912e82b303d4506415788aa0d7a00bd043002d05561e296d0801b00348bc414d801a0b620a5c00d050d05260068882828f00343194143801a35220a0c00d0549012e006804a826b00348f4412d801a38f2094c00d1ae5049e0068bde824b003470f4123801a136a090c00d2a75047e0068378823b003429e411b801a599a08cc00d2c89045e00695f0822b0034b24410b801a57aa083c00d2a4d040e00688728203003436740ff801a2962075c00d1a990396006839481c3003456340d9801a2ce206bc00d141d03360068852816b00345ab40b3801a2b7a057c00d16b9025e006884e811f00345b1408d801a2c6a045c00d161101fe0068aac80ef00345a7402b801a2d1200ec00d003200043cd8b3916c62c2400885c100ca387c13e8b4f003a2bd471e934307f20f24657851b0eda17ac30b85f3137a26dc4e1840714ea23e4480887511c208fc4108437276e0e6a00ec00d00ca387c003800d16722d8c58485c10032004400083d9101626dc63b802b14ea0074b229356805717ac6cc8fc32cae20b413f8147063a078200ec07717d600740159229018e322c18e83ba80ef191c04f901705020c6c4cf813f1d520efa015cbeb003a48a40638c8b063a00aa00ec13f003a051a015cca911d6322c015801280cb00345b5405d9bb233ec2034057801a307c70f4035870e1b040238126801300345b18b5725ca2d12000c009185e0004ad2401f8de202343774017819a02ea004c007000227140048145002e0c740a382810c8e007c37b8f23013e2f542679535084d007e0068001138a00240a2877300ae002400089c5002e051c18e8145027e007c02e81b700690176004801f000227140a28773002e051c18e813f006a1b7c2d9949717023d141588bab00c900d63238bb725de01a40098e6d2039005e00b805c803b191465c8e2c802f00340008017138a002409f85ad0382197a00bc001138a002403f808b09a2191400e8145027e1f343f8801f17d6197c37c8f8b135e00d44d189a919de301c329845b08b2403423d80171a2e09fc2578b50806b003400089c5001201fc5b1813f003e197c7c5801d17d601dc2688645028a1f8401a836104f232e4297822b002e3c74257835d06d2402a045cb470fe23daa032c00d000259241668ebd0fe2019202ec00d000227140048145006a32e43b984d10b66007c02bc7f103c500d600684d10c8a00044e28009028a04fc03480350b663a340e2850317c22dac22c87730926025a01ac00d00022714004813f00d201fc2688645028a16b432f8f8b0a02403400b827f095e592401a87f100ca15ac585403580d2197c280856b0599002600089c50012134404785b90fe200440dd8c8b09a2022a004c00d0002271418e80091e660eec1df8e5d04f22fc4a158c17005706840ce85bb149a02ea004c001138a002402e87f100220f0c0158177015e05d405a8034805700044e2800900ba3e9406b831d00ae2fac9c2802b0bc2004c0d0819f072100ae006938517d600043f8831d006a00ac0348171017603740cf801304fe0f041f880db1d4226b4b05402b801a00d49c280010fe2004418e87d104f2496415482ad05621bc41f893cd0c3618fc0158b532ca639540c1825b04ba02f41c9811b0175015e000805d0fe2271400480d700220f0c18e87d1018e015c059827924b202f437983f10176133c3f080dd29ee26840098b9f0bc2127c01a40d7800201743f880b786ee004202ec00d16c60ddc0048001138a0c7402e85e1015e02dc05d81710a0a4c441d38413044102de0068001138a00240578b6329fe115455785a1163902be61a92b5099e54d202ec00d16c60f0c004800101de2b8402e80af02ee05d405ac3b10002271495a86472b96158a057c00d015e2d8c00089c5063a02ec06e80db11f2244c21a8115155e410caac40af801a2d8c3e8917480bb00345b183c30fa2483a004c00d0002271418e87d10e9e02bc26786e70dd61b7c1e083bf2b4e1f0411583c3002601740c984132be216d40ba80c71336002405d80bd01661fc42c78e56816700048ba801080130034af88001138a3a0cb8881fb01661fc4004810105bd02ce0068b631616169c1258aae815f16ec0068001138a0c743a785eb179a221c2de822b07820eec13f83c31b32006c6b9408f800227142688c8b0b72023c045c08b1971023e0068b632856563a045c52f0c8a09e4b3082b1077a4a3416e8016803f00044e2813f0b5e007c0a3864500fe022c80a8a3c8117003400089c5003e051c03f8b470c8a16bc0a28b630ee6022c00b878505ba2dbc5a886f90a061d34047805722da1f8418a9654811f1f344d189a919de301c329845b1329022e0068001138a007c0a3807f16c6) (ReplayFast.packedGroup 6 0x10f4731807d0176115407f40858032060c005802b0df2023c103808502d70c1c016408580221e4c06686b5060a02cc0b58085009f5124027416b80fe0dd435a80d9035602d40f88f09103e0f0ca2484771bee05ac03b88e9122e31dc1f88218840f060c09241ff818202ea0e1c15d1409060e00c81830116002c01586f9038e11d410980cd046e023c3c98ce3020d060e00c80110df2002c015855300ca03cc00680770faa0c0c3e880b50386081c2f588291396376c0ff8183208633ac2448215060a02ca10acc1f06be000c08e802c830703cc03b848503062dec0708de3016507fe03280f303f607fc674847b19d618ec23481ad08b1081e16a858e83ff07ec35d9547045207f62f580448387002c015863d1ded058e13294490771050e40d813383f2512202ac055130a1c82064c08d0b2e0362040cb730249012e25b818080530204060400b83fe002c11080b50286004432582150e0e1c1406c8029060a0c2418580b30096272c4e48133064a0c9c19080c903624d12099c55301ae0194092812f183e01dc27580e080971fdc06b92fb1d6e376466481c3009601dc3b48217068a22a42e681fd01920f5c09981631221012e3fb8eb70ed237646648490808b29d40324029802202d408c8235080610041f885530fae0c0c3fb80d901ae0c24185806501ea508c84e835f01c20d840fd81e5008a1d9c2f88829139627244a188ed111a081c2e180c90052159a022c1e50212101c025887908be011485e8ed900ed081e1da834511ba126c13584bb175d07fe005802d0442154c05a814300221fdc314822b00ee00341228547011a07fc1f88119062a049407a9423213a0d7c070836103f60794b488bf883ff081c0598221048a15242a580b50c52050c008800b045601dc00687f70e0e035c97d89cb1392376c446824301c207fc5fc8d1509ce2364498924d175e14446b64243844209142a3808d183e08d41104207844209140a180110456003403b800b016a1fdc38380d9048617c441989cb1392376c4468313002215242a5800d00ee02d43fb80d7040e139c46c924d175e14446cb42438a92152c31487f70e0e036406b824d0be620cc4e4888d04a2081c273824284a31fdc06c85f30625093606b86972c86363a122c143002208ac03b800b016a1fdc38386291162272c97d801101b202d403b800d1c8e17c42f986290fee24644b688b112f2100424888d7047e09ac0de8d8e847f124448e87f70c522ebc6b684471b2d08ae110855300ca192c10a812f044107f63fb80d7105633240e1874f0ed2085c1a2816d1d8d070e3fb8dd90dd220aa097c553039d047e11f80d88017192c11080b5028600443fb811f0e0e1c1431480d901ae0c1c0e185eb029217cc2f881fd07f204bc476824d048a124413388b10c52152c2a4800b00aa0f4449a88ad1ada04c4115897c801715242a58629079a44c41cd81df120e002c4bd89351ad9091647685cd0706091489881df0cd5093647687f70c521da445883cb0a96092a097c0b50fee035c4828979025e0e6c12683cd04a504be1cb8553016a035c133826909220e0c1e6810b025604bc1078171009607e421e84d5092a049a0fec0d9002217c42f980b50c5200340fe424d87461b6c09584b702e1092e06b849100960e0c0ef913083fb1fdc73383f9078a272c4e488b10796240c2a5839b04ce09a402541c3816a192c10a814304420c1c0e181fd0aa6004403283f9048e23a463b810c848f03648208a2900fe05dc07042458192250c47685670ca244c20fec1fd002105560598405072e05547f541fd81661c1c3828629048a412406c8547011a36e44e588f903fa03842d2803300fd09160598405048a1d9c3b486cb2092035c2a585490c9a139c1a286cd078e0e7a122c5530fee4e542a3808d039f072c09241c3816a050c1108307002201dc00681cf01661fdc314895513960f2c4768405272a2744383870501ae070c32680ab068a0f3410f41c38c5209a40ef82070385073e05a86290286088418380b501b200441cb87f7039e000c1fc89cb2082046c120cc1f00fd08fe2d2807e846b154c092422d8b2e0232115c90907450886325811f01161be403382210447088c2b7422780ce0054111c225044615aa112c1812d6a001a111d0e71daa5b64107422180ce207c6729448843f02cc08b93888433019c05a821f043a01dc10c8f46843f0c5406c80b5011a3b3403b8e9b0c861904060937911f6083a10ece9b0126190c0ab864103de328210cc5eb028e083c279895a842f06a40d3886c82db0d8408b837302da038210ac0b5015e1bec0154213816a1bf405740dd81ba085a0e5c6a7039503b610c80ec8423316cb5e41cba17a072a00fc09f003d001e2dc8006841f16d4003413d827a001a106c5d3000d080e2ed8006827304e400342018b5a001a09fc13f000d05160a2800683f3176400341f78bfe001a0f9c4cf000d07be2fd800683d3134400341e38992001a0f0c7ff00022e420eec7ff00023e120edc7ff00022e0a0eac7ff000235520e9c3ff0f410746998885e805300a43f441cf98b63212048c0912155072e0198200838b00044eb41c186ee32420ddc497011506de02b8064836b1ad423c40ab804a02aa01ec13b007906ce01487f2836300a43de41a58c82527a0d1c3150d1d065e3bc8196833f)) (q (ReplayFast.packedGroup 6 0x207a114c24f00360ddc0698cdb02fa17ac033856b08ce15bc111882d1fd60fc44ee804d045247842c594bb0081093e00d80670ade034c10795932172470a114cbd30276058e0f4822881a7094c03380d30ad6093c2b740d399ca15bca2480d302c5096609f83ba84a7019c3f382530199024e74d86431d36024c320841108261154a42859484af34ac56a42538e4a207ca24825183c6001c10cc219028a1dca0b7c38702dd093e8e1824480c7018c619424d967a0fe45754245800e439c107416382c61cec40f4243966a2cf411ac4f704673ae456a422f95d64354733422ba6ce2b9a0cdca01171e2d9a089c079019502865b9847522ca1aec45f814b01423a940cd85bd00164f7404787450c7645a413196b300d2163c2a181130bd6093c5c387c50e9e20d49d880108453119c327422183e60602075c62501d61bc210cc13f0412405c060420983d2191437740d188161db410480d0842b190c73c421380e24ed20a5c0a10295081e3ed864501820efa100c0690406207a0f7c1dd0b8e224a0b5c63f0f0605aa0e1c1c30ddd07b680b81c70c8a0b920e3c6ef133e070e0f18068835f18dc63241ad827e083a0d3c1e30301060e3a7940c82d707cc3774159934231dc4d4898f1346223467785530ea61fdc75b8dad0bd606345c695290c521bec3298c1d18664dcc63382c1119d052ea53814b02b203fa0b1c0cd1039056635d94a7008e12c20a5c1af22ca1aec9ee863b2d66163c2f588bf08ea15ac2de80010296092441489c9193a35540a7c001011e05a4678414b803209b20a3c5050175050e060820e809301c4bc540418276052cbaf400b80b6002c015804901ca0102018c6370d3a00c433640e5824a03cc032408380ca04bc0454059840601a202ac21b1b890106024808b10460104005802b01b202d437c8077001a039402a808300b2023c04b82130b821ad40a382f70f86050c16e83c31b2a04640ac8124828f03640458823001a02d403b808300560164047814f0d6a170404b879905f20a140a383c31b2a0fc408c8315284604920a7c02b0d6a01f20a3c82307b236541f88e070231050e35a87cb0f321f0c16e82d7077a0ee409f87db1a8a06d202cc62f0fee208c04280cd0d6a01f409885eb02fa3d1c17b89c9111a04cc0a1820303f2205c03481f104e201620a1c81f000e512425b81ad09e21b6c18e87c504ca0b741e041338402030440f863b08da5122098c6b500fa04c409f80c10c7606b433681b509fe0602098c6b5041e05c410181f9035a1354b5180690a3a0be430c40558016010402480e5001a01dc04580b5026600b40598405045e18bc3fb882301b2035c0968e670ffe272c4e489d1079622c44818a1110ea01541e284050fee36bc1cd813104ce0a4413486ff09ce220436685f10a6e2562099c02d0016010402480e5045e02d403b862f001a208c04587f701b2035c1998e6707f2272c4e489d1079622c448188750a9604b43ff83c507360e740988267052209a437f850b09ce1b3446185f10416551a098c54b07360e74133829104d2193427388e112fe22ac1788721086e014c0d3813080ab1ffc37c85bd09da170c40c881f019a0f0c3cd839b05220152096c08f0b8204b2084c47b024d039600680770092022c05a87f70082002c0158151005a020c04083151d36541c31d815d0182039410781ef02fa0474a5e40e5805204cc7d3408181c2208c0598119040a0202014c3151d36541c01488eb046605f42448fba810b050ca224083811a0524be94081816648fc62a407d8c7a3bca031c2c100c5013e31d846f0cd90126005807d009201fc047802b10461be40338819038e0332024c0d90356042403e808f016a1fdc4118041001600ac06b86f906ea0204041802d009236ec0278fa907e20464042831509fa272c4e48077001a23b4446862f01ca359402a40e589b2058c889404f80fa023c041802d016a002c015808101ae013c0724049810600b405a800b005601f404781090df2243c63b808525f60122042c82307e2046403382192895020e05a800b005601f40478081015e0dd406c81ab0fee010437c91e707f20f140418911121e245c046890318ee01dc1cd86371bee1a74365866d18ca20c423784d5028d02061ba80d90356208c3cd80cd0f2600b41fc83c5122e012203ec00b00561be4109807d0b7a02140848080810b00ac0e3807e80fb02d4384870b0426002c01585530082036406b86f900fa0f640ea89bd136e23b463b808501c21ad40b580770c6e37dc88481b50cda07640f6814f08de0cbc04e9019075d05ae97d8f4707fe0402042c1d5136e31dc3fb80d706e61a1c3cb810103b23d1c884807680fb02d4005802b0fee01048b280bd07b20dd4a494049a94e01da020c00b0056060c02085bd0101010605a80d90fa2060c03f80190022081c03e8003005a013c18280b300920384005802b010a14cc020808f0f26318406640e587aa0f5c02a404186fe06ac37e83d9008207546d189b7080631dc12f4085800600b4072807f01b206ac00880d909fa00344ac814903863a6a027c6f909b21c24027808e80fb060c092800b00560214109816b00321ffc00880d9030601fc0d58303016a1be41ec830506120c2c1ba80b3088207b40f8807d07de01a46fb8077122e0fc401483ba80fb035c0a788850936) (q (ReplayFast.packedGroup 6 0x364116805700aa1b1c066826d0156037405340f9827201da033c7f900ce00b2058c3f9005a0c5464c80b107ca0962055c01500ae022c06c8055019a0374085802c80d702bc3af80d9104a209c06e802d078a04148994057819a015402b806b0e9e00541bb87e1134231dc1368e6704460612035c72b1032315c0ba86390de21bbc1518c2900d1015e02b826d002a0ddc05580f90242168c1bb87e1134231dc4d48c0716022c0c00d965900d653bc68b8acf03f611ec18a812710620fc4114835e824f17ac0934121aee202aa07cc01504da015c1bb80ab0b4601ca06ec4b30193080c0fc94491f1102ae3f089a118ee26a46038aff166e0f6c59990a116621d843138c7b022220a42cc828e80af0154066805701331a844ec4067993202c410184b280af015c02a801500ce272c66f85a30fc2419474e8361156e05fc567406780ae168c033805700aa18fc136801516020264b2c806b159e006c1bb87e11352263c05586f9261e05ac0be8ea7002502ae6db80c880d727bc1ff836f0c023a7469085f3135226b44c78875221621ec035874907d5026600a8b0100ce015431f801b01322b3c05590650193213455b40ab8e9e26a4656863f109a064455b81fb070204aa04cc01b0e9e0dbc74e89a9195a015431f8015091a06446ac81fb0255019e02b80152ee1015e02a80cd04da015c3958c5713b22064351815115d60e94a24405784da0f6c00a8aff00ce268463b8057105620a41ff85eb15aa006c2d396a080cf2bfc2d390651d3a2a8c55e816f15a9015e3a78b371662015402b801b0c7e06445de81fb157a0e041779065135232b40f2823880af09b43a7805515aa0ffc74e89a1173e006c9a781fb03210156066826d002a019c057808b001602d412a87f700aa01dc02b80c90aee02644e589c9139a376c446898f262e3fdc05583331b6e0a0c5df88891c1606f422381208157019c02a8077001602bc1368255019a02d402b80990fee27244e58ddb002a022c06485770c5e035c08c80b3142218bc1418e0b039a3d240fa40999cce063a02bc067016a015403b826d0fee002c00a80af00560a0c032857700ae272c4e488ff1bb622347f38e0b1fee236c493891d256d015e00a826d00ce019405780b504aa002c07b8e6700ae02aa02ac26d00ce095407c80991396273447c898f032a18dc00580af1b6e038402a8c53006645cc08c80b303f6067c90180dd0681065600a8064813303e4136806704aa02d400580af01b2033404c80f7011a015407082ef0f4e264c43a91cb031f088c01640f984da019c05a8255002a02bc01580f9139a263c60480e1044a019207cc067015e005404580b501b209b412a809901ee023407c802d07f2042e85e904100fd03e603380d9015e09b405a8099011a095407b801500160e5c085848d0d5e063c426821b0c821a6404984551d02104468040f782323ada033c06716ed021674e906501ee2b52033c9a118ee26a4603806704da021412480cd002a399c0ca822318b60a4c07c820b15e22bbc2f58e0b08f61654114c0f5024906561118af280cf021400a80670fc209b41c082270b4608440ca4227848603de0db8abc80cf09b40428249002a5dcc07b89a118ee399c2d1826d002a019a07bc249134231dc73389a9180e263c4d1888d19de2cd459883db192e593416893ab00c50216042826d002a006c07b85a70b462cd486a8aa3217a08ca07bcaff0b5203cc54e4085810a09b400a801b01ee089c2d18125049a2cd459880332411089e136973501ef2c1458380f716022b941fc939f042306dc55b420b84da08bc108820b013208aa105ca491ffe2bca042c0cd044e0214066822704165112113c01b072e09b400a8067044e168c64b4227872e09b4085822580660492033c067160d088ea2280850417080c65241e399e6392448c41bf88960ddc0df41c3878a164a0e0d79d15ba2b14a888b4c837f336cb2c41958492039c5824191891a2eca0c1c439052a10d20bfc63f0d5e086c18b884082730dd408b837300fe05bc0704089837e082a021c7e1134633cc6778407011223c49d58043189104ae55b944f188d0486240820b119224aa085c121015702ac05a802b2ed60382055cb7706ee019c4d189a9134233bc679898f18ee042c5a08ac32a7a070471f81e522fe117c3ea862d01560cb2085c88d0fee1d4c3d382ed1b7a2ffc031406780ce2c1207bcb051842039e75c8ace81a71d2440287a6816f1e143c18013028a05fc0f186df289502c65cd81c2805f103401740558c6e1a8c13d8c1905ba0152033c7f70bfa2c0431483770fc2369c4d189a91342079c0ef888d131e31dc031cdad25aa1d4c9b9818d00c5005600c801500ce1cac073863929da0332033c0d3044d013618482f4802b006400a404387ae201200ac0d3009a03dc05b8af9078a010c4d18cf3065602f400a404d821608a4069802d078a0fe43fc802b00ce088c2b780bd044a07cc05885eb105a272c4768a2913fa087c070807f009a0592058c0670ad6119c2b782230322083c095959301621e3c09c89a50c8e09dc0c1410b8452034c01683c507f21fe406c8149011a000c7ff908f1396272403f88ed1206042c095802d078a019c1118007041e15bc0f986090c1a02f40ca855d043d08a61bb80d300ce088c2b780bd04521f444a687250ada) (ReplayFast.packedGroup 6 0x1ac02c837301c2361c03b810d0c4e272c60f811a80b300c401683c5060e00441fc87f900b201dc086862703c62722035c01701b2004402a802900ce00c401683f9002a022c82081fd00fd016601880590059019e00b802b002a022c008805500521c9436381190166045c182806700ae00b43fc83c5021a05544e589c913a20994476890310ea03ac53490e9015a36bc50895bc80af0154014872500ae00a402a87250432512472e808100d6332c13f82072b4d01aea2483bd04f20802033c01701660c1408b811900560054045801101b2035c01480550f3617ac0a485f10be601ac03680770c4e020401687f9029a0f1403389051226272c1cd84331cce0b0c145885b057102063928219289200bc0b8827903d21882036c05504fa00a2035c5eb0155019e47c88b10d2e225a00bc06b0b4601540148017006200540338aea80d701540148017006200545728067836e000a02ccd87000500c639282190062015e0fc82508063178418a944907760efc2098279002601a40f9820301c500be0558059041d005e01480550f360054032955b0aee09f4896836f07fe005c0c280310ff20c342d18b3116663a74068802f1341005e00a912d2ab60ffc014801500aa556c00b85a307b62b54aaa8056802f015401483770e4a086400a806504fa15dcaad977d024a1e6c4f78aff16022b3c58181bb134626844d6830519de33cc63b8b9f10ea0a8419e8be3286a019c418874f0ed6082404f831d013a005c29d81ed015205f41e188ea80cf26b443a85eb0be217bc2f9804507da13642d488a5289203a40b88e5d03d2027202bc725105620b43a785eb0412027c0a1820303f201a40e3944904f2081a022c5f10be6024a017cc77173e00ba018caff159e2c0c0dd83ff06de268c4d089ad18ee2e7c43a8ae52cb21fe46dc8efd1a4e2034956851b00da101c033402980d600540228065024a00c460f8029020d00c603580b500aa011400a80e500ee18bc0458011001a01943fb80b30062045c4e589c911da0c140f18081078a015c016403180d602cc05a80110fee0364022805501ee3354695800d011a17ac018406b808a0054032806b036e00a4001818480d70054aad8429008a0054092806501e601ac2d1823480d7011400a812500ca03cc22580e680cf06ac470818280631cd434e8e511b9a06bc76a80308053475c18a8e9b0c7605740608029028605f420894bc8053088c40b802880af088c39a81310d6a01f40be813300ae207c475820303f21f6c0da40578786205c5348245215900c68f581c90c6e1cd40c08171040607e405c81b50061011602b8011016a1fdc0158135002a002c04580d901ae019c03b800d0b4a165c0228119016603dc03589cb139227442a4854b0aaa23fc47c888d10ea196498b81b9051a19ac27388a111b2045c06d932901d212e4926404580ca04940228b7b0bd611ecb098f4680d700443fb80b3208e03da033c01500ae022c02a812f00c9015e00a955b00ce015c00a80a700d6005402b8067014e268463b85a3166a3d1c599406b8b4601aa053cb0508965f1475c838104222b3a033c0670b46019c02b8015160a1fdc0538acf003602c44e58cdf0b52419454e8177156d02c600a8b050fee3ffc4168ae507e20872053cd2b1396337c2d49065153a2adc04cc03300c9019e00a80570132019c00d409987b62b54aaa825680d741941134067a17a049202bc06b0036015c2f985f10bd600542d18377160a2c04581844b037e53bc1cb8eb90fc22b3c4d189a900ce33bc4468c070802368403a80f1047d019e03391c6812701d410b88e7030501ae00d80570bd601ac2d18377002a2c143f087f7134231dc415965907fe024c567406b8036015c2f58015104e168c1bb87e1135a01ac04c887515ca48140bb84ac8133024c035c9a1173e42fc2f440578bd6005459a801b0aee015c599806708061004a6683770a2e5e443f0406782122fea02bc01b07b6005457f8b3506ee1f844d189a119e6240c63b805715d609340e18e6680af268463b85eb00ae3adc1ff809315a9015e2bb85eb0ece1da4a66818b13422e7c5208a7502490156066806704460154066806700ae0dc4083406780ce065402b80150116036402a86c704da01ac016810707f2410412080a680d7015406680dc80cf019c02b802b00ee01ac00a808b015e036402a826d0bd617c42f98099005a02ac0588203035902c6a248055019a3e22055c1f9034d026631387f907f2399c18383c5139627244e688b111fe23b46ed8903131e15242a58c431a220e6c88582bf0495019e02a80cd0132019c05b89cb11da015c01580150116015436380cd032a0374136802d07f2091c053406780ae015431f80150116033413685eb0292047c85c8dd700ce015c06c8149016202dc4e888751392240c4e588ed005619dc00a808b00aa1b1c06680f901ba21ec01680ab060e0f14b10821f015a0ca41cd80c32b7902de02b80550c7e01ac066826d016e20c441783f1023200b418a882900ce1e143c18013028a0eec1e094490dd607e400340b780aa18fc0358057019a09b42f580b110561fe4033802d019202da058c05704da015406683f901ba00b2055c02d208201fc0bb810680d7015c0578055019a09b43a7875900ee18fc07c806b01560fc405881188157015c03b80150116)))) (q (q (ReplayFast.packedGroup 6 0x223463b8b9f001e2d445a680ad00e248bc0ee870d03b64aac8ac88090b7a0f0c00b8b4b0042012c00d40218002021c15a827f1c6e068c3098ad8801f000400a8033000a1f844d18cef004226b443a89a118ee26a4603898f1fd209b4313811100fa3764203842d118a003c98c8b5f19e2442c415867d01a617acaa880ef07fe010c1eb8a750112425c7ed400f8002327491781dd10ad0016019800516a600540008b5107b22ccc70d802301be2b0401c8ad8800b000400a803300ae154c3f089a319de3274010800516ce2cf403881dd015a07540cd8af90b7a01ac003820f03d207cc18e800f02fa004c30681a1256a051a007c01513462d9c0388af907b2178413f8ae307820fc40ad4005802a1e6c01e8b3b001e001400d400f80021f844d08c771352301c03e86270222376420388e1092224bc21689ad10ea268c6798cef00a2014c1eb81a9273207946df8c6f06521c74026843f1b2d001600087e1134231dc4d48c0700fa189c0888dd90922226c4d68875134633cc6778553000a0f540f39435260a393418590811b75001600087e1134231dc4d48c0700fa189c0888dd90922226c4d18cf30aa616a401f80050196003a01fc01500022abc2bb87e1134231dc4d48c0700fa189c0888491113610b45cf89ab1346154c01f87d72d32059c04183ff1056025424f4083802a2b848f680fa807f000400a838319de2464182830b009a2b840e881b316f6138423d8890807b1e6c01e80010fc2268c67983e11c3600fc0f28092807b1f844d18c9d0c4e33bc01e89a118ee26a46038cdf0106100c14f40ad80021c5c2e28e1c813f08343938250813305f40f981708123012c03585e080c300044dc403f80021f844d08c771352301c03e89a32cbe189c6778c9d007a26b443a803f25d2100c9c681eb030500fe0008627022201f4041807507ba239ca568e1a807b000438c880905321952019c019006600f43cd826c807b015c0198061007a02ec01f8b311682167458986af013e313c04880991ee500fe00094de807b0004030803300ae05443f089a31342327463b906b007a00fc5988aed03ba4aac0008b310fc2268463b89a3193a058c18e809f19f620b4b2b83f101820eec1e18e1b1012171437c8de702f202da04fc5eb171a54a201fc001007a00cc03087e1134632748358cef02a21c34056933110120f841d789230fc2268c6778c9d015a015c2a981631e42006c4719268807b0054000803300c21f844d18c9d20d633bc3cd80570aa6570401f84731bd207742e283af124600f40ac8b40807b1f844d18cef007a0794790406180661f844d189a119de223463b8061013e00540178188813f0054019962f0fc2268c677888d134231dc030805702c6027c4718b1c813f0054aab4061802a2d1c3cd8b591aee071460e8dad25aa0b042898e45031a1722019c061013e00ca05dc02f003500ce019801a816f05ac36b409f816e018200fc1630ede18fc0cb81c7003e027c067820f1cc6183405d40b995aa0ffc14b40ab98ee00041ff8d2b105633240c5857d0a75018600a800101562d1c5a180b900c103261ff8230817300545a38097018502ae00a805701562d7c56287e103ca0662055c057015602e2061c6f901fa18fc3b786a7059502e600d80150396064a05bc01b0d52234c5c6848d189e08ec076817c81631cb4a4240ab8fc2268c64e80ab0035015600a8001168e1f844d18c9d10120f7c4d08c77111a38742e385c513fe0154175833f026e379a056c001285a4b0c55e403380664bca055c00104fa234c627847301332e743f6409382be05841984057802a015c04980990032045204cc0150002024c045808f0056015c05780d90b4a237c03f809901c1029e0008dc8813b0f7c0f392448127005402b8093013a015c04980150032210a049c0150002024c5858b0100ae537c5834093a8d20ddc049409d80323af2041c00102f5015e00c801500ae0364047808b0b8207544de85a500fe26dc63b88ff003a02d4005802b0022020c03b800d1b7e3b3407b80e1183e0232041c08300af0ddc02b8b011e7a00540008b0b15fe27bc0408b030fc2268c4d489a1193a301c63b922f03ba28746ec88568103073c0324057a8d2168c5e380150b4627ec59d8065024a015c55e8033036e2ccc8968627060a02043dd4093802a049403285a300662cec4fd80571579020600085610aae161203ec0010eda5072036c00107c2463c70d406b827e3e2c10c40678aae1eea02cc0150166004404780d7023220f202bc00103ca41944d18cef193a33cc5ff922f27064b0c608834503620982000c015000101562f8876719e1012e0be803a807b1f844d08c771346223455e8ac30fee307499692ab107500ee110820f028a004a017c6af0c7e0242014c31d090e356200bcdad183a17ac0254015803200a402a8017002a00bc67b4031807a1822017c0310c721c9409d820903d21dd437a973b151a43c43d88c56802b00a400b863900aa1c9402b8015022e0044059802d078a054435a807d21e219b451a81d903e211a40da8e2b027a23a40178c770075005600a805500521c9400b805700b2000c35a90f100fa07c431c866d08d228d40da813d005e17acaad962b1c69016600a8184802f00a402a8015002e0364008808b0056019c018802d0ff20fe4183904100fe) (ReplayFast.packedGroup 6 0xdd403f400d94ea03d41b081f706e6453c02380e080130ddc001c0190006020400094a70007002402280030026014406b801101b201dc04580e1005a17041ec8031003a075405980b5001600344df83150c5e34d42cd897b07e217ac074803304ca12dc1dc80930301004e004955b008a000c00480010c961e6c021804d166600e44fd8aeb157a0f64832803101e2268c4d489a115aa172c64e8c0718ee025c085823d166a004c5b6404d8f3600043258009008a168c021401380d6178404c80128087010c4f78aff16062adc1ec9065134626844d680f1193a31dc43a85c70b8a183c30e80971e8e36ec433404580120114028801101b2022c2e083d9003a1694005800d00fe34d4091859b07e2046402c8148808b0024aad8009008a2ccc4fd803915fe06dc56a806703a50116004802e80270c542f0804b0026024c20983ba805f168c0db804307b22b3c06f80f0802f168c02140098002005c02880d70022036403b802f01c2000c0168031016600a404680a3001100c610281d6805f01dc06c801100a2003c01680a1011a008e0118009816a002c0048ecc801f014403883f91392024400740178002005c01b801f87b2317407840178036005c00087e1134231dc051801e80530c5474d95070c76057402081fe803f11d4359916527ba007c7dc807b242218ec2c780410bd6039a011c6b50e4633dc027831c803f08dc7dc85e4802f00045b98ea50e8a098c1068068801334c404b400180320014015800901a2004402883d9015e07844db8c7701f203842af80010292023c7ff8075011202cc01683f10e9e095408183150c7e01bc34d835f0bc249641dd890d018e00ea000c05100221c345ec81df03c226f404e89b718ee03644df897b131e03e40708577001e000401780b4800f0c5404f806b01d649641dd806902ea00ec00381e903e600c2004c055000a01441ec801101b200ac06b805700120524046801700ee01144e48c9d00e2046c011802d016a1be431f876f018600a400f404580ee02340a48055002203640288bb901223ffc3a783f1023200b402280f701c23eac1c380fe808b1be4052800a802f189c02289cb139227446ed8c9d10ea394c00b80a9092210043b68c0b27f50116313879b0222043404780ed024e017421680f7012e2f6447089bd1386079c0ef82f11bb621d407d843b08fa19bc10b804d0a9e171405f400980aa001402883d901b2002403189c90089018e64e811b04fa02d2022c00501b201540048577002200ac028800f005a09f400580f701c2018c354808f00ea022405983f10e9e4c1c659821508a2055c058400f821a014406b830700e2399c1fc8fff11ee244428d91e50f6e040403c853a8013001402883d9002200ac02b855300ee003c1cb8045001602d40068009012e2f64a448c01061e26f44db81df1bb631dc03e89331e8d011602883d90022035c2a98045139627244e888ed11f2327443a80ad285a07740ea83d10b7a227c025806b0bc202cc08c821f1f52044a022c79b00220144088810d008a03dc04b8bd901c226f44e181e71bb621d403e840711c20bc49cc92db03560fc408c807f00b30c54a1140458f36004402880d70e321c5c09385eb013e01ac10781710b7a033c0f481f31d8201a418e89bd138649646ed887507e2047403e80590089049e38b87190df204340888fe30112017410b84910e9e0d1400b81ef138614cc43a87c6802f02b4a1681dd0705003e028802d001e1c0c3b1801680c717ac5c64015802a053a000c00100c5048e00a812c824300540b4401d802a007202ec00100b9002600a8008818f005406340df8002037a08fc00107cd046e00a8140822b000463d411180022872086c0011bb1042e0008c70821300546ea410580021d8207ec001052503e600088de81ef00046a140ef802a03ba079c015025103c60008e1a81db000467d40eb802a1412074c001262d039e000907a81cb0054b1740e38002595a06ec0152bb1034e00a955081a3005408a40cd802a5c62065c00119e1031600a95908183000495540bf80024a3a05dc001081902de000906a815b0004917409780022e3a04ac0011991024e00a8fa681230004685408f800234aa044c0011051021e000882a810700545ac4075800220b202ac015012d014e00a8ae080a300540474043802a2c2a01fc01516bd00f600a8b508073005459d4037802a2d9a019c0010da1008e00088088043005457b40178002189c1838071079e084c76b896d13922f640888d8f00fa4ab40ef88f0801f00540008627011e035c016830700e20f3c4b689c9022201f4956842d00ea124444e88dd001e005c404812317b226f44db920b11622404b6781532d31005e00083cf060e1c6400b81dd0b8e26dca4987971202054ca4a400f802a0004047802d079e035c00780171012048c5ec89bd017e079c47f81d0802f1c640c3400f80020f3c18385c7018a524a002c019000a00cc59f800f16862d2495d8b31002a000463d8b470fc2268463b8829031a268c64e906b1352301c4c789ff143a16740ee82d31bce0ebc162892905d1003e00c8015000a2d1c1ec803300362cc400a8001168e2d2470d800f0b7a00dc06f8aed01222b5a007c01500022d1c5a484e3168203f467885f300a9001600c8015000200cc002826d1fd21f844d189a1193a)) (q (ReplayFast.packedGroup 5 0x306400a807f07e200b40388911233e0362002c00d06ee1f844d08c770026001400580531046034c0474005801a002c003800d0026014c1bb8003007e00143f089a1173e31dc41183ff273a021c96a81fb0e9e020c0d294d5083e0312009c377001a00143f089a118ee002c00384fd000e008407285091ccd003600d800d00260f641bb87e101e2268c64e809700321be42de80070006007c01195f2801b005c00983d906ee1f844d189a1135a337c64e8cf318ee21d400680a7020a007405c401f96c2285c57186d915f1005e411801307b20ddc002864b000e19dc0018a0b2f3a2b7414b83050f76075c47688f918924f1406d8079121e043c055401584f62de47878c188027004c00383d906ee001431b87e101e2268c0388e9b0199004e0038377000a13f42a9801907b2000c3f080f1134626844d68cdf193a33cc038806118ee21d404d8af315f21c4c38a86fd052e041405392b9003a2f4c2c4830300d9003e27e80078032000c136800700a2035c1ec80af00ee1d6400780b30232074c3dd8d95017a156c2de856f0115003e001826d000e02bc03b875901b2034402883d9001e022c03285a50b8201fc8d080f2801f000c007837302960382007c0d900ee000c007802d0026052c0144013800602bc3ac805107b2052462e859a800f000c1368377002a001c00b801313f6021466f80b88027000c1368377002a001c00b802f0025001e00180ef000d005e00b8013800609b41bb801503821f844d189a119be32746798c77016e003406e80b903ba17cc0828012802b00540928377000a005400b8b7322ca05cc721807b0081005e00183770296001200ac01b004a0ddc001826d002a007c00b8038803f4e1c1bb80030fc2268c4d48cdf193a263c04b8031016e1c4c00f89fb21422bfc84980cb0a1a1cfa00fc7e11346327400f91a10195007e0018026802b000c53a85eb003e042400a401f803e0012012c025003500c60018b3700be2c1a012c377000609b43f089a118ee0092013c05f00e500960018a7516f617ac29580fd062a0592011d30f0095007605b81dd002703042488385070500360128027066d002e00c8036800f00f408a803e8007001c33b8003022e0ddc09083d902da0dcc1ba876f0eee3614070810300fe002c0088f0502ee0fc4004c1492515001e00c800d01fe00340048149011a036403b801100a2000c003837301c2035403280230059001e006800900ee00ac02b8149011a036400880510006045c1b983d901c2067401a80d5005a001c05a95b71d99001e00389c9193a07542de803a800f000c08b807501c60fc4003400d8012000c08b800d0006) (q (ReplayFast.packedGroup 3 0x2c00c8fab00220fc4009802b0e1a0022005c005005a0064002805100020dcc0708117000e0dd403f81770022052406a4001800a016c00780010c960014005808d1046000c05780d700a2001c33b80b302321eec14b88ed11f208c496b8911121e327463b809703aa02dc08f81050019003e0008823000a004c00781068027001400386370d46343c3a7801309fa00b2009c00500920142005c8230006001405780d700a2001c33b800b0166046400083050f760a5c32588ed11f20324488890f193a31dc04b81d5016e041404a80bb001b1c4c0af886c80170014000800b01c23a54007802c8017001c002805102ee) (ReplayFast.packedGroup 0 0x3000e001402883d9015e00041b0811706e60dd4070807f02ee))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314786 : (runProg 6 (evenMask 217) (s2314786,get4 s2314786 0) p2314786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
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
  intro h26 h32 h44 h45 h52 h58 h59 h64 h90 h96 h100 h105 h112 h122 h123 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2314786 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3167,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z903,Z3926,Z903,Z903⟩,(R u32 Z1543 32),Z2422⟩,⟨⟨(R u71 Z310 71),Z3373,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1048,Z4004,Z1048,Z1048⟩,(R Z1768 u36 36),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z522,Z3589,Z522,Z522⟩,⟨(R Z1215 u96 96),Z4116,(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R u70 Z1950 70),Z2757⟩,⟨⟨(R u7 Z695 7),Z3811,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1393 32),Z2181,Z2843⟩⟩,⟨⟨⟨Z35,(R Z3210 u122 122),Z35,Z35⟩,⟨Z939,Z3944,Z939,Z939⟩,(R Z1582 u96 96),(R u44 Z2453 44)⟩,⟨⟨(R u1 Z373 1),Z3424,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1089 70),(R Z4023 u45 45),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1832 100),(R u100 Z2676 100)⟩,⟨⟨(R Z575 u108 108),Z3633,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u26 Z1272 26),(R (R Z4132 u45 45) u112 112),(R u26 Z1272 26),(R u26 Z1272 26)⟩,(R u71 Z1993 71),Z2779⟩,⟨⟨(R u71 Z732 71),Z3858,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1453,(R u44 Z2233 44),Z2869⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3260 u123 123) u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z977 u52 52),Z3966,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u1 Z1647 1),(R u121 Z2528 121)⟩,⟨⟨(R u26 Z427 26),Z3498,(R u26 Z427 26),(R u26 Z427 26)⟩,⟨(R u7 Z1124 7),Z4042,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1880,(R u100 Z2692 100)⟩,⟨⟨Z618,Z3706,Z618,Z618⟩,⟨(R Z1347 u59 59),Z4148,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u100 Z2043 100),Z2797⟩,⟨⟨(R u1 Z811 1),Z3878,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1480 u125 125),Z2341,Z2906⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3322,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1002,Z3982,Z1002,Z1002⟩,Z1710,Z2571⟩,⟨⟨Z484,Z3545,Z484,Z484⟩,⟨Z1163,Z4075,Z1163,Z1163⟩,(R u6 Z1915 6),Z2730⟩,⟨⟨(R u6 Z653 6),Z3775,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1375,Z4164,Z1375,Z1375⟩,(R u44 Z2130 44),Z2815⟩,⟨⟨(R u26 Z856 26),Z3904,(R u26 Z856 26),(R u26 Z856 26)⟩,(R u26 Z1500 26),(R Z2376 u112 112),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3180 u58 58) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z916,Z3930,Z916,Z916⟩,Z1550,(R Z2430 u112 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3380,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1057,Z4008,Z1057,Z1057⟩,(R u100 Z1777 100),Z2624⟩,⟨⟨Z527,Z3596,Z527,Z527⟩,⟨(R u57 (R u26 Z1225 26) 57),Z4120,(R u57 (R u26 Z1225 26) 57),(R u57 (R u26 Z1225 26) 57)⟩,(R u7 Z1962 7),Z2761⟩,⟨⟨(R u7 Z703 7),Z3826,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1410,(R Z2196 u59 59),Z2847⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3232 u59 59) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z948,Z3950,Z948,Z948⟩,Z1586,(R u57 Z2493 57)⟩,⟨⟨(R u1 Z383 1),Z3443,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1097 70),Z4027,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1841 100),Z2680⟩,⟨⟨(R Z579 u108 108),Z3645,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R (R u26 Z1291 26) u58 58),(R Z4136 u45 45),(R (R u26 Z1291 26) u58 58),(R (R u26 Z1291 26) u58 58)⟩,(R u71 Z2000 71),Z2783⟩,⟨⟨(R u32 Z755 32),Z3862,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1457,(R u44 Z2242 44),(R Z2882 u52 52)⟩⟩,⟨⟨⟨Z188,Z3292,Z188,Z188⟩,⟨Z984,Z3970,Z984,Z984⟩,(R u1 Z1655 1),Z2537⟩,⟨⟨(R u26 Z440 26),Z3506,(R u26 Z440 26),(R u26 Z440 26)⟩,⟨(R u7 Z1130 7),Z4046,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1886,Z2702⟩,⟨⟨(R Z627 u69 69),Z3721,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1351,Z4152,Z1351,Z1351⟩,(R u57 Z2072 57),Z2803⟩,⟨⟨(R u65 Z826 65),Z3882,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1485 32),Z2346,Z2910⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3327,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1022,Z3988,Z1022,Z1022⟩,(R u100 Z1722 100),Z2583⟩,⟨⟨Z496,Z3563,Z496,Z496⟩,⟨(R u32 Z1174 32),(R Z4081 u45 45),(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u6 Z1923 6),Z2739⟩,⟨⟨(R u70 Z667 70),Z3783,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u26 Z1379 26),Z2161,Z2821⟩,⟨⟨Z868,Z3910,Z868,Z868⟩,(R (R Z1529 u90 90) u96 96),(R Z2381 u112 112),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3184 u58 58) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z925,Z3934,Z925,Z925⟩,Z1571,Z2437⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3386,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1067 6),Z4012,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1784,Z2639⟩,⟨⟨(R u44 Z534 44),Z3615,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R u57 Z1232 57),(R Z4124 u112 112),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1971 7),Z2766⟩,⟨⟨(R u71 Z717 71),Z3830,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1423 u90 90) u96 96),(R (R (R Z2220 u105 105) u108 108) u123 123),Z2854⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3236 u59 59) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z952,Z3958,Z952,Z952⟩,(R u32 Z1608 32),(R u57 Z2502 57)⟩,⟨⟨(R u65 Z399 65),Z3456,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1103 70),Z4031,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R u100 Z1849 100) u108 108),Z2684⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3665,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R (R u26 Z1295 26) u58 58),(R Z4140 u112 112),(R (R u26 Z1295 26) u58 58),(R (R u26 Z1295 26) u58 58)⟩,Z2005,Z2787⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3866,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1465,Z2317,Z2890⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3314 u96 96) u112 112),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z991,Z3974,Z991,Z991⟩,(R u65 Z1676 65),Z2560⟩,⟨⟨Z454,Z3512,Z454,Z454⟩,⟨(R u71 Z1146 71),Z4067,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1895,Z2721⟩,⟨⟨(R u6 Z635 6),Z3749,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1360,Z4156,Z1360,Z1360⟩,(R Z2086 u45 45),Z2807⟩,⟨⟨(R u65 Z834 65),Z3886,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1490,Z2355,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3335,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1032,Z3996,Z1032,Z1032⟩,(R u100 Z1730 100),(R Z2591 u122 122)⟩,⟨⟨Z506,Z3569,Z506,Z506⟩,⟨Z1186,Z4085,Z1186,Z1186⟩,(R u70 Z1935 70),(R Z2748 u125 125)⟩,⟨⟨(R u70 Z676 70),Z3789,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1384,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2834⟩,⟨⟨Z884,Z3918,Z884,Z884⟩,Z1534,Z2390,(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3205 u122 122) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z931,Z3938,Z931,Z931⟩,Z1576,Z2444⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3412,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1074 6),Z4017,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1826 100),(R Z2645 u123 123)⟩,⟨⟨Z556,Z3620,Z556,Z556⟩,⟨(R u121 Z1258 121),Z4128,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u7 Z1977 7),Z2771⟩,⟨⟨(R u71 Z726 71),Z3837,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1449,(R u44 Z2226 44),Z2858⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3247,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z973 u52 52),(R Z3962 u45 45),(R Z973 u52 52),(R Z973 u52 52)⟩,(R (R u32 Z1612 32) u64 64),(R u121 Z2519 121)⟩,⟨⟨(R u65 Z411 65),Z3488,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1116 7),Z4038,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1853,Z2688⟩,⟨⟨Z610,Z3689,Z610,Z610⟩,⟨Z1343,(R Z4144 u112 112),Z1343,Z1343⟩,Z2025,Z2792⟩,⟨⟨(R u1 Z798 1),Z3874,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1476 u125 125),(R (R Z2327 u105 105) u125 125),Z2896⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3318,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z998,Z3978,Z998,Z998⟩,(R Z1687 u105 105),(R Z2566 u58 58)⟩,⟨⟨(R Z472 u90 90),Z3521,(R Z472 u90 90),(R Z472 u90 90)⟩,⟨(R u71 Z1153 71),Z4071,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1905,Z2725⟩,⟨⟨(R u6 Z647 6),Z3758,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1371 u123 123),Z4160,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z2122,Z2811⟩,⟨⟨Z845,Z3899,Z845,Z845⟩,(R u32 (R u26 Z1494 26) 32),Z2363,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3351,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1039,(R Z4000 u112 112),Z1039,Z1039⟩,Z1744,Z2607⟩,⟨⟨Z513,Z3575,Z513,Z513⟩,⟨Z1202,Z4089,Z1202,Z1202⟩,(R u70 Z1944 70),Z2753⟩,⟨⟨Z686,Z3805,Z686,Z686⟩,(R u26 Z1389 26),(R u44 Z2172 44),Z2838⟩,⟨⟨(R Z897 u90 90),(R Z3922 u45 45),(R Z897 u90 90),(R Z897 u90 90)⟩,(R u32 Z1538 32),(R Z2404 u45 45),(R u57 Z3118 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3168,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z905,Z3927,Z905,Z905⟩,(R u32 Z1544 32),Z2424⟩,⟨⟨(R u71 Z311 71),Z3375,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1051 u69 69),Z4005,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1773 100),(R Z2620 u59 59)⟩,⟨⟨Z524,Z3591,Z524,Z524⟩,⟨Z1216,Z4117,Z1216,Z1216⟩,(R u70 Z1951 70),Z2758⟩,⟨⟨(R u7 Z697 7),Z3816,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1394 32),Z2183,Z2844⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3211,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z942,Z3945,Z942,Z942⟩,(R Z1583 u96 96),(R Z2459 u64 64)⟩,⟨⟨(R u1 Z376 1),Z3425,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1091 70),(R Z4024 u112 112),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1835 100),Z2677⟩,⟨⟨(R Z576 u108 108),Z3635,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u26 Z1274 26),(R Z4133 u45 45),(R u26 Z1274 26),(R u26 Z1274 26)⟩,(R u71 Z1994 71),Z2780⟩,⟨⟨Z735,Z3859,Z735,Z735⟩,Z1454,(R u44 Z2235 44),Z2875⟩⟩,⟨⟨⟨Z141,(R Z3261 u125 125),Z141,Z141⟩,⟨Z979,Z3967,Z979,Z979⟩,(R u1 Z1649 1),(R u121 Z2529 121)⟩,⟨⟨(R u26 Z431 26),Z3500,(R u26 Z431 26),(R u26 Z431 26)⟩,⟨(R u7 Z1126 7),Z4043,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1881,(R u100 Z2693 100)⟩,⟨⟨Z619,Z3710,Z619,Z619⟩,⟨(R Z1348 u59 59),Z4149,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u100 Z2049 100),Z2800⟩,⟨⟨Z814,Z3879,Z814,Z814⟩,Z1481,Z2342,Z2907⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3323,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1003,Z3985,Z1003,Z1003⟩,(R Z1715 u36 36),Z2573⟩,⟨⟨Z486,Z3546,Z486,Z486⟩,⟨(R u32 Z1168 32),Z4076,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u6 Z1918 6),Z2732⟩,⟨⟨Z656,Z3776,Z656,Z656⟩,⟨(R u32 (R u26 Z1376 26) 32),Z4165,(R u32 (R u26 Z1376 26) 32),(R u32 (R u26 Z1376 26) 32)⟩,(R u44 Z2132 44),Z2817⟩,⟨⟨Z858,Z3905,Z858,Z858⟩,Z1516,(R Z2377 u112 112),Z3096⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3181 u58 58) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z919,Z3931,Z919,Z919⟩,Z1552,(R Z2432 u112 112)⟩,⟨⟨Z315,Z3382,Z315,Z315⟩,⟨(R u6 Z1060 6),Z4009,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1778 100),Z2626⟩,⟨⟨Z528,Z3611,Z528,Z528⟩,⟨(R u57 (R u26 Z1226 26) 57),Z4121,(R u57 (R u26 Z1226 26) 57),(R u57 (R u26 Z1226 26) 57)⟩,(R u7 Z1965 7),Z2762⟩,⟨⟨(R u7 Z704 7),Z3827,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1411,Z2214,Z2849⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3233 u59 59) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z949,Z3951,Z949,Z949⟩,(R u32 Z1589 32),(R u57 Z2496 57)⟩,⟨⟨(R u1 Z386 1),Z3445,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1099 70),Z4028,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R u100 Z1846 100) u108 108),(R u100 Z2681 100)⟩,⟨⟨Z580,Z3651,Z580,Z580⟩,⟨(R (R u26 Z1292 26) u58 58),(R Z4137 u45 45),(R (R u26 Z1292 26) u58 58),(R (R u26 Z1292 26) u58 58)⟩,(R u71 Z2002 71),Z2784⟩,⟨⟨(R u32 Z758 32),Z3863,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1459,Z2304,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3295,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z985,Z3971,Z985,Z985⟩,Z1661,Z2541⟩,⟨⟨Z443,Z3508,Z443,Z443⟩,⟨(R u71 Z1139 71),Z4047,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1889,Z2704⟩,⟨⟨(R Z628 u69 69),Z3722,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1353,Z4153,Z1353,Z1353⟩,(R u57 Z2074 57),Z2804⟩,⟨⟨(R u65 Z828 65),Z3883,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u26 Z1486 26),Z2348,Z2911⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3328,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1025 u5 5),Z3993,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1724,Z2586⟩,⟨⟨Z500,Z3564,Z500,Z500⟩,⟨Z1176,(R Z4082 u112 112),Z1176,Z1176⟩,(R u6 Z1924 6),Z2742⟩,⟨⟨(R u70 Z668 70),Z3784,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1380 32),(R (R (R Z2164 u105 105) u108 108) u122 122),Z2823⟩,⟨⟨Z872,Z3911,Z872,Z872⟩,(R (R Z1530 u90 90) u96 96),Z2382,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3198,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,Z3935,Z926,Z926⟩,Z1572,Z2439⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3388,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1069 6),Z4013,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1786,(R Z2641 u123 123)⟩,⟨⟨(R u44 Z537 44),Z3616,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨(R u57 Z1234 57),Z4125,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1973 7),Z2767⟩,⟨⟨(R u71 Z720 71),Z3832,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1424 u90 90) u96 96),(R (R Z2221 u108 108) u123 123),Z2855⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3237 u59 59),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z953,Z3959,Z953,Z953⟩,(R (R u32 Z1609 32) u64 64),(R u57 Z2503 57)⟩,⟨⟨(R u65 Z402 65),Z3469,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1105,Z4033,Z1105,Z1105⟩,(R (R u100 Z1850 100) u108 108),(R u100 Z2685 100)⟩,⟨⟨(R (R Z606 u5 5) u45 45),Z3668,(R (R Z606 u5 5) u45 45),(R (R Z606 u5 5) u45 45)⟩,⟨Z1322,(R Z4141 u112 112),Z1322,Z1322⟩,Z2011,Z2788⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3867,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1466,(R (R Z2323 u105 105) u125 125),Z2892⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3315 u96 96) u112 112),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z992,Z3975,Z992,Z992⟩,(R u65 Z1679 65),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z460,Z3515,Z460,Z460⟩,⟨(R u71 Z1148 71),(R Z4068 u45 45),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1900 u69 69),Z2722⟩,⟨⟨(R u6 Z638 6),Z3754,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1362,Z4157,Z1362,Z1362⟩,Z2117,Z2808⟩,⟨⟨(R u65 Z835 65),Z3895,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1491,Z2360,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3337,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1034,(R Z3997 u45 45),Z1034,Z1034⟩,(R u100 Z1731 100),(R Z2592 u122 122)⟩,⟨⟨Z507,Z3570,Z507,Z507⟩,⟨Z1190,Z4086,Z1190,Z1190⟩,(R u70 Z1938 70),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z677 70),Z3792,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 (R u26 Z1386 26) 32),(R (R Z2168 u105 105) u122 122),Z2835⟩,⟨⟨(R Z892 u90 90),Z3919,(R Z892 u90 90),(R Z892 u90 90)⟩,(R u32 Z1535 32),Z2392,(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3206 u122 122) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z933,Z3940,Z933,Z933⟩,Z1578,(R u44 Z2446 44)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3413,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1076 6),Z4018,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1828 100),(R Z2646 u123 123)⟩,⟨⟨Z561,Z3623,Z561,Z561⟩,⟨(R u121 Z1260 121),Z4129,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1978 7),Z2776⟩,⟨⟨(R u71 Z727 71),Z3839,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1450,(R u44 Z2227 44),Z2859⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3257,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z974 u52 52),(R Z3963 u112 112),(R Z974 u52 52),(R Z974 u52 52)⟩,(R (R u32 Z1613 32) u64 64),(R u121 Z2522 121)⟩,⟨⟨(R Z417 u105 105),Z3489,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u7 Z1118 7),(R Z4039 u45 45),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1864,(R u100 Z2689 100)⟩,⟨⟨Z612,Z3690,Z612,Z612⟩,⟨(R Z1344 u59 59),(R Z4145 u112 112),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R Z2033 u36 36),Z2793⟩,⟨⟨(R u1 Z802 1),Z3875,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1477 u125 125),(R (R Z2328 u105 105) u125 125),Z2899⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3319,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z999,Z3979,Z999,Z999⟩,Z1693,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z473 u90 90),Z3522,(R Z473 u90 90),(R Z473 u90 90)⟩,⟨(R u71 Z1155 71),Z4072,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1909 6),Z2726⟩,⟨⟨(R u6 Z648 6),Z3759,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1372 u123 123),Z4161,(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z2124,Z2812⟩,⟨⟨(R u26 Z847 26),Z3900,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u32 Z1496 32),Z2365,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3352,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1041,Z4001,Z1041,Z1041⟩,Z1746,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z516,Z3577,Z516,Z516⟩,⟨(R Z1210 u96 96),Z4113,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u70 Z1946 70),Z2754⟩,⟨⟨(R u7 Z688 7),Z3806,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u26 Z1390 26),(R u44 Z2175 44),Z2839⟩,⟨⟨Z898,(R Z3923 u112 112),Z898,Z898⟩,(R u32 Z1539 32),Z2419,(R u57 Z3123 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3178,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z907,Z3928,Z907,Z907⟩,Z1547,Z2425⟩,⟨⟨(R u71 Z312 71),Z3376,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1053 u69 69),Z4006,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u100 Z1774 100),Z2621⟩,⟨⟨Z525,Z3593,Z525,Z525⟩,⟨(R u57 (R u26 Z1220 26) 57),Z4118,(R u57 (R u26 Z1220 26) 57),(R u57 (R u26 Z1220 26) 57)⟩,Z1952,Z2759⟩,⟨⟨(R u7 Z700 7),Z3817,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1395,Z2185,Z2845⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3225,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z945,Z3946,Z945,Z945⟩,(R Z1584 u96 96),Z2488⟩,⟨⟨(R u1 Z377 1),Z3427,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1093 70),Z4025,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1837 100),Z2678⟩,⟨⟨(R Z577 u108 108),Z3641,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u26 Z1275 26),(R Z4134 u45 45),(R u26 Z1275 26),(R u26 Z1275 26)⟩,(R u71 Z1997 71),Z2781⟩,⟨⟨Z739,Z3860,Z739,Z739⟩,Z1455,(R u44 Z2236 44),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z3263 u123 123) u125 125),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z981,Z3968,Z981,Z981⟩,(R u1 Z1650 1),(R u121 Z2531 121)⟩,⟨⟨(R u26 Z433 26),Z3501,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u7 Z1127 7),Z4044,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1883,Z2695⟩,⟨⟨Z622,Z3713,Z622,Z622⟩,⟨Z1349,Z4150,Z1349,Z1349⟩,(R Z2061 u112 112),Z2801⟩,⟨⟨(R u65 Z821 65),Z3880,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 (R u26 Z1482 26) 32),Z2343,Z2908⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3324,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1004,Z3986,Z1004,Z1004⟩,(R u100 Z1720 100),Z2574⟩,⟨⟨Z490,Z3548,Z490,Z490⟩,⟨Z1170,Z4079,Z1170,Z1170⟩,(R u6 Z1920 6),Z2736⟩,⟨⟨(R u70 Z661 70),Z3778,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u26 Z1377 26),Z4166,(R u26 Z1377 26),(R u26 Z1377 26)⟩,Z2135,Z2819⟩,⟨⟨(R u26 Z860 26),Z3906,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1517,(R Z2378 u112 112),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3182 u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z921,Z3932,Z921,Z921⟩,Z1553,(R Z2433 u112 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3384,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1063 6),Z4010,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1780 100),Z2627⟩,⟨⟨Z529,Z3613,Z529,Z529⟩,⟨(R u57 Z1229 57),Z4122,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u7 Z1967 7),Z2764⟩,⟨⟨(R u7 Z706 7),Z3828,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1421,(R (R (R Z2217 u105 105) u108 108) u123 123),Z2850⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3234 u59 59) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z950,Z3952,Z950,Z950⟩,(R u32 Z1592 32),(R u57 Z2497 57)⟩,⟨⟨Z391,Z3446,Z391,Z391⟩,⟨(R u70 Z1100 70),Z4029,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R u100 Z1847 100) u108 108),Z2682⟩,⟨⟨Z583,Z3661,Z583,Z583⟩,⟨(R (R u26 Z1293 26) u58 58),(R Z4138 u45 45),(R (R u26 Z1293 26) u58 58),(R (R u26 Z1293 26) u58 58)⟩,(R u71 Z2003 71),Z2785⟩,⟨⟨Z761,Z3864,Z761,Z761⟩,Z1460,Z2306,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3301,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z986,Z3972,Z986,Z986⟩,(R u65 Z1670 65),Z2548⟩,⟨⟨Z448,Z3509,Z448,Z448⟩,⟨(R u71 Z1142 71),Z4063,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1890,Z2707⟩,⟨⟨(R Z631 u69 69),Z3742,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1354,Z4154,Z1354,Z1354⟩,(R u57 Z2078 57),Z2805⟩,⟨⟨(R u65 Z830 65),Z3884,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u26 Z1487 26),(R Z2351 u45 45),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3331,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1027 u5 5),Z3994,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1725,(R Z2588 u122 122)⟩,⟨⟨Z503,Z3566,Z503,Z503⟩,⟨(R u32 Z1178 32),Z4083,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u6 Z1925 6),Z2745⟩,⟨⟨(R u70 Z670 70),Z3786,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1381 32),(R (R Z2165 u105 105) u108 108),Z2824⟩,⟨⟨Z875,Z3912,Z875,Z875⟩,(R Z1531 u96 96),Z2387,(R (R Z3103 u108 108) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3199,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z928,Z3936,Z928,Z928⟩,Z1573,(R u44 Z2440 44)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3390,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1071 6),Z4014,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1789,(R Z2642 u123 123)⟩,⟨⟨(R u44 Z540 44),Z3617,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u121 Z1255 121),Z4126,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u7 Z1974 7),Z2768⟩,⟨⟨(R u71 Z721 71),Z3833,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1427 u90 90) u96 96),(R (R Z2222 u105 105) u123 123),Z2856⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3245,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z956,Z3960,Z956,Z956⟩,(R (R u32 Z1610 32) u64 64),(R u57 Z2505 57)⟩,⟨⟨(R u65 Z405 65),Z3472,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1110,Z4034,Z1110,Z1110⟩,(R (R u100 Z1851 100) u108 108),Z2686⟩,⟨⟨Z607,Z3670,Z607,Z607⟩,⟨Z1336,(R Z4142 u112 112),Z1336,Z1336⟩,Z2014,Z2790⟩,⟨⟨Z792,Z3868,Z792,Z792⟩,Z1468,(R (R Z2325 u105 105) u125 125),Z2893⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3316 u96 96) u112 112),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z994,Z3976,Z994,Z994⟩,(R u65 Z1682 65),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R Z468 u90 90),Z3517,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R u71 Z1150 71),(R Z4069 u112 112),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1901 u69 69),Z2723⟩,⟨⟨(R u6 Z642 6),Z3756,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1365,Z4158,Z1365,Z1365⟩,(R u44 Z2119 44),Z2809⟩,⟨⟨(R u65 Z837 65),Z3896,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 (R u26 Z1492 26) 32),Z2361,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3339,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1035,(R Z3998 u45 45),Z1035,Z1035⟩,(R u100 Z1733 100),(R Z2593 u122 122)⟩,⟨⟨Z510,Z3572,Z510,Z510⟩,⟨Z1193,Z4087,Z1193,Z1193⟩,(R u70 Z1940 70),(R Z2751 u125 125)⟩,⟨⟨(R u70 Z679 70),Z3801,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 (R u26 Z1387 26) 32),(R (R Z2169 u108 108) u122 122),Z2836⟩,⟨⟨(R Z895 u90 90),Z3920,(R Z895 u90 90),(R Z895 u90 90)⟩,(R u32 Z1536 32),Z2399,(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3207 u122 122) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z935,Z3942,Z935,Z935⟩,Z1579,(R u44 Z2448 44)⟩,⟨⟨Z368,Z3415,Z368,Z368⟩,⟨(R u6 Z1077 6),Z4021,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1829 100),Z2674⟩,⟨⟨Z567,Z3629,Z567,Z567⟩,⟨(R u121 Z1261 121),Z4130,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u71 Z1988 71),Z2777⟩,⟨⟨(R u71 Z729 71),Z3841,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1451,(R u44 Z2229 44),Z2862⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3258 u123 123) u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z975 u52 52),(R Z3964 u112 112),(R Z975 u52 52),(R Z975 u52 52)⟩,Z1640,(R u121 Z2523 121)⟩,⟨⟨Z421,Z3491,Z421,Z421⟩,⟨(R u7 Z1120 7),(R Z4040 u112 112),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1874 u5 5) u45 45),(R u100 Z2690 100)⟩,⟨⟨Z613,Z3696,Z613,Z613⟩,⟨(R Z1345 u59 59),(R Z4146 u112 112),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R Z2034 u36 36),Z2794⟩,⟨⟨(R u1 Z804 1),Z3876,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1478 u125 125),Z2329,Z2902⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3320,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1000,Z3980,Z1000,Z1000⟩,Z1699,Z2568⟩,⟨⟨Z474,Z3524,Z474,Z474⟩,⟨(R u71 Z1156 71),Z4073,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1912 6),Z2727⟩,⟨⟨(R u6 Z650 6),Z3762,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1373 u123 123),Z4162,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2126,Z2813⟩,⟨⟨Z849,Z3902,Z849,Z849⟩,(R u32 Z1497 32),Z2372,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3353,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1043,Z4002,Z1043,Z1043⟩,Z1760,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z519,Z3578,Z519,Z519⟩,⟨(R Z1213 u96 96),(R Z4114 u45 45),(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u70 Z1947 70),Z2755⟩,⟨⟨(R u7 Z691 7),Z3809,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u26 Z1391 26),(R u44 Z2177 44),Z2840⟩,⟨⟨Z900,(R Z3924 u112 112),Z900,Z900⟩,(R u32 Z1540 32),Z2420,(R Z3129 u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3179 u58 58) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z913,Z3929,Z913,Z913⟩,Z1549,Z2427⟩,⟨⟨(R u71 Z313 71),Z3378,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1056 u69 69),Z4007,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u100 Z1775 100),Z2623⟩,⟨⟨Z526,Z3594,Z526,Z526⟩,⟨(R u57 (R u26 Z1223 26) 57),Z4119,(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩,Z1958,Z2760⟩,⟨⟨(R u7 Z701 7),Z3823,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1409,Z2188,Z2846⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3231,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z947,Z3949,Z947,Z947⟩,(R Z1585 u96 96),(R u57 Z2490 57)⟩,⟨⟨(R u1 Z379 1),Z3441,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1095 70),Z4026,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1838 100),(R u100 Z2679 100)⟩,⟨⟨(R Z578 u108 108),Z3644,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u26 Z1277 26),(R Z4135 u45 45),(R u26 Z1277 26),(R u26 Z1277 26)⟩,(R u71 Z1999 71),Z2782⟩,⟨⟨(R u32 Z749 32),Z3861,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1456,(R u44 Z2239 44),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3291,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z982,Z3969,Z982,Z982⟩,(R u1 Z1653 1),(R u121 Z2532 121)⟩,⟨⟨(R u26 Z437 26),Z3505,(R u26 Z437 26),(R u26 Z437 26)⟩,⟨(R u7 Z1129 7),Z4045,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1884,Z2700⟩,⟨⟨Z625,Z3719,Z625,Z625⟩,⟨Z1350,Z4151,Z1350,Z1350⟩,(R u57 Z2067 57),Z2802⟩,⟨⟨(R u65 Z824 65),Z3881,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1484 32),Z2345,Z2909⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3325,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1019,Z3987,Z1019,Z1019⟩,(R u100 Z1721 100),Z2579⟩,⟨⟨Z493,Z3550,Z493,Z493⟩,⟨(R u32 Z1172 32),Z4080,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u6 Z1921 6),Z2738⟩,⟨⟨(R u70 Z664 70),Z3780,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u26 Z1378 26),Z4167,(R u26 Z1378 26),(R u26 Z1378 26)⟩,(R Z2142 u58 58),Z2820⟩,⟨⟨(R u26 Z863 26),Z3909,(R u26 Z863 26),(R u26 Z863 26)⟩,(R (R Z1528 u90 90) u96 96),(R Z2379 u112 112),(R (R Z3100 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3183 u58 58),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z924,Z3933,Z924,Z924⟩,Z1560,(R u44 Z2436 44)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3385,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1065 6),Z4011,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1783,Z2636⟩,⟨⟨(R u44 Z531 44),Z3614,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R u57 Z1231 57),(R Z4123 u45 45),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1968 7),Z2765⟩,⟨⟨(R u71 Z714 71),Z3829,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1422 u90 90) u96 96),(R (R (R Z2219 u105 105) u108 108) u123 123),Z2853⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3235 u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z951,Z3957,Z951,Z951⟩,(R u32 Z1598 32),(R u57 Z2499 57)⟩,⟨⟨(R u65 Z396 65),Z3452,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1102 70),Z4030,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1848 100),(R u100 Z2683 100)⟩,⟨⟨Z586,Z3663,Z586,Z586⟩,⟨(R (R u26 Z1294 26) u58 58),(R Z4139 u45 45),(R (R u26 Z1294 26) u58 58),(R (R u26 Z1294 26) u58 58)⟩,(R u71 Z2004 71),Z2786⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3865,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1462,Z2311,Z2887⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3313 u96 96) u112 112),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z989,Z3973,Z989,Z989⟩,(R u65 Z1673 65),Z2551⟩,⟨⟨Z451,Z3510,Z451,Z451⟩,⟨(R u71 Z1144 71),Z4066,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1892,Z2713⟩,⟨⟨Z633,Z3746,Z633,Z633⟩,⟨Z1356,Z4155,Z1356,Z1356⟩,(R u57 Z2080 57),Z2806⟩,⟨⟨(R u65 Z832 65),Z3885,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u26 Z1488 26),(R Z2354 u45 45),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3333,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1031,Z3995,Z1031,Z1031⟩,Z1727,(R Z2589 u122 122)⟩,⟨⟨Z504,Z3568,Z504,Z504⟩,⟨(R u32 Z1181 32),Z4084,(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z1926,(R Z2747 u125 125)⟩,⟨⟨(R u70 Z674 70),Z3787,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1382 32),(R (R (R Z2166 u105 105) u108 108) u122 122),Z2833⟩,⟨⟨Z878,Z3917,Z878,Z878⟩,(R (R Z1533 u90 90) u96 96),Z2388,(R (R Z3104 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3200,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z929,Z3937,Z929,Z929⟩,Z1575,(R u44 Z2442 44)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3410,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1073 6),Z4015,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1798,(R Z2644 u123 123)⟩,⟨⟨Z555,Z3619,Z555,Z555⟩,⟨(R u121 Z1257 121),Z4127,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u7 Z1976 7),Z2770⟩,⟨⟨(R u71 Z723 71),Z3835,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1428,(R u44 Z2224 44),Z2857⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3246,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z972,(R Z3961 u45 45),Z972,Z972⟩,(R (R u32 Z1611 32) u64 64),(R u121 Z2516 121)⟩,⟨⟨(R u65 Z408 65),Z3486,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1113 7),Z4037,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1852,(R u100 Z2687 100)⟩,⟨⟨Z609,Z3672,Z609,Z609⟩,⟨Z1339,(R Z4143 u112 112),Z1339,Z1339⟩,Z2019,Z2791⟩,⟨⟨(R u1 Z795 1),Z3873,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1471,(R Z2326 u125 125),Z2894⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3317,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z996,Z3977,Z996,Z996⟩,(R u65 Z1685 65),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R Z471 u90 90),Z3519,(R Z471 u90 90),(R Z471 u90 90)⟩,⟨(R u71 Z1152 71),Z4070,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1902 u69 69),Z2724⟩,⟨⟨(R u6 Z644 6),Z3757,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1370 u123 123),Z4159,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u44 Z2121 44),Z2810⟩,⟨⟨Z840,Z3898,Z840,Z840⟩,(R u32 (R u26 Z1493 26) 32),Z2362,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3341,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1037,(R Z3999 u112 112),Z1037,Z1037⟩,Z1736,Z2594⟩,⟨⟨Z512,Z3574,Z512,Z512⟩,⟨Z1196,Z4088,Z1196,Z1196⟩,(R u70 Z1941 70),(R Z2752 u125 125)⟩,⟨⟨Z682,Z3803,Z682,Z682⟩,(R u32 (R u26 Z1388 26) 32),Z2170,Z2837⟩,⟨⟨(R Z896 u90 90),(R Z3921 u45 45),(R Z896 u90 90),(R Z896 u90 90)⟩,(R u32 Z1537 32),Z2401,(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3209 u122 122) u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z937,Z3943,Z937,Z937⟩,(R Z1581 u96 96),Z2450⟩,⟨⟨(R u1 Z370 1),Z3417,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1086 70),Z4022,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1831 100),Z2675⟩,⟨⟨Z574,Z3632,Z574,Z574⟩,⟨(R Z1263 u90 90),Z4131,(R Z1263 u90 90),(R Z1263 u90 90)⟩,(R u71 Z1991 71),Z2778⟩,⟨⟨(R u71 Z730 71),Z3854,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1452,(R u44 Z2230 44),Z2863⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3259 u123 123) u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z976 u52 52),Z3965,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u1 Z1644 1),(R u121 Z2525 121)⟩,⟨⟨(R u26 Z424 26),Z3495,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u7 Z1122 7),Z4041,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1879,Z2691⟩,⟨⟨Z616,Z3701,Z616,Z616⟩,⟨(R Z1346 u59 59),Z4147,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u100 Z2038 100),Z2796⟩,⟨⟨(R u1 Z806 1),Z3877,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1479 u125 125),Z2340,Z2903⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3321,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1001,Z3981,Z1001,Z1001⟩,Z1701,Z2570⟩,⟨⟨Z480,Z3525,Z480,Z480⟩,⟨Z1158,Z4074,Z1158,Z1158⟩,(R u6 Z1914 6),Z2729⟩,⟨⟨(R u6 Z651 6),Z3763,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1374 u123 123),Z4163,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u44 Z2128 44),Z2814⟩,⟨⟨(R u26 Z854 26),Z3903,(R u26 Z854 26),(R u26 Z854 26)⟩,(R u26 Z1499 26),Z2374,Z3052⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3372,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1045,Z4003,Z1045,Z1045⟩,Z1763,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z521,Z3579,Z521,Z521⟩,⟨(R Z1214 u96 96),(R Z4115 u112 112),(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u70 Z1949 70),Z2756⟩,⟨⟨(R u7 Z694 7),Z3810,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1392 32),(R u44 Z2179 44),Z2841⟩,⟨⟨Z902,Z3925,Z902,Z902⟩,(R u32 Z1541 32),Z2421,Z3158⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314786 ok2314786)
