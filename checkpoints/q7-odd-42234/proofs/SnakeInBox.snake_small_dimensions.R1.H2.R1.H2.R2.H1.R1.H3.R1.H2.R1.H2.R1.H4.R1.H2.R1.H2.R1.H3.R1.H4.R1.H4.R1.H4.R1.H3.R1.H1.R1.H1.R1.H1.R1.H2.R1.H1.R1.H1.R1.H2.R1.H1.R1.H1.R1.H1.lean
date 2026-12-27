import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2438119 : Store4 := (node (node (node (node (node (lf 286739) (lf 12685107381) (lf 1958063) (lf 286739)) (node (lf 120407194837147) (lf 8560262142083443769480) (lf 3227907) (lf 120407194837147)) (node (lf 3557105701) (lf 990910679573217428) (lf 3473749) (lf 3557105701)) (node (lf 11879686313) (lf 1144037465621381278) (lf 109963242962996) (lf 11879686313))) (node (node (lf 13691617436) (lf 1564831) (lf 140753462165680) (lf 13691617436)) (node (lf 6241361941) (lf 5436465227) (lf 3260687) (lf 6241361941)) (node (lf 15503532199) (lf 1794139) (lf 3457383) (lf 15503532199)) (node (lf 12550824099) (lf 9445746396616225063072) (lf 1736788) (lf 12550824099))) (node (node (lf 7748434236364146507923) (lf 13624713411) (lf 25233924152) (lf 7748434236364146507923)) (node (lf 10805829787) (lf 8781650092566125297862) (lf 3195179) (lf 10805829787)) (node (lf 11745468587) (lf 999919527894007962) (lf 3187075) (lf 11745468587)) (node (lf 846776247694688404) (lf 195719646969892) (lf 136354475212896) (lf 846776247694688404))) (node (node (lf 954848893111279762) (lf 116561924391109) (lf 140203773386943) (lf 954848893111279762)) (node (lf 15100813469) (lf 14295916739) (lf 3277117) (lf 15100813469)) (node (lf 7449468971) (lf 123709890928845) (lf 116558433779736) (lf 7449468971)) (node (lf 11584825526706189451290) (lf 16712016041) (lf 11584825526706189451290) (lf 11584825526706189451290)))) (node (node (node (lf 1597587) (lf 103916399665309) (lf 17114718383) (lf 1597587)) (node (lf 120407194820755) (lf 120410282221763) (lf 3514795) (lf 120407194820755)) (node (lf 99517413499043) (lf 136904298930389) (lf 3342685) (lf 99517413499043)) (node (lf 3959857203) (lf 1585320401457250336) (lf 126455917625396) (lf 3959857203))) (node (node (lf 1695903) (lf 12819325087) (lf 140753059315888) (lf 1695903)) (node (lf 14832345243) (lf 6375989319) (lf 3277077) (lf 14832345243)) (node (lf 1035923583082487970) (lf 12765570287955625000986) (lf 3482023) (lf 1035923583082487970)) (node (lf 31339638579221) (lf 811043) (lf 136353669906516) (lf 31339638579221))) (node (node (lf 46731190509587) (lf 1613893) (lf 140754200363224) (lf 46731190509587)) (node (lf 14966579355) (lf 15101206735) (lf 3309873) (lf 14966579355)) (node (lf 12550791339) (lf 6241869909) (lf 3416479) (lf 12550791339)) (node (lf 11946737814) (lf 1612345298024710182) (lf 139654620758136) (lf 11946737814))) (node (node (lf 10671546515) (lf 127007083520195) (lf 17249067257) (lf 10671546515)) (node (lf 2885984291) (lf 1744981) (lf 3227973) (lf 2885984291)) (node (lf 11879702699) (lf 69825498701903) (lf 126454038577176) (lf 11879702699)) (node (lf 105015911211163) (lf 15235375275) (lf 105015911211163) (lf 105015911211163)))) (node (node (node (lf 110512261243017) (lf 1564735) (lf 17114718415) (lf 110512261243017)) (node (lf 981871590655615122) (lf 14698504387) (lf 3195149) (lf 981871590655615122)) (node (lf 98967590576290) (lf 136903762026649) (lf 3408225) (lf 98967590576290)) (node (lf 3959840787) (lf 141302345490593) (lf 1523770) (lf 3959840787))) (node (node (lf 1812111379) (lf 140750240579760) (lf 203416228479026) (lf 1812111379)) (node (lf 14832345237) (lf 14027448519) (lf 3178785) (lf 14832345237)) (node (lf 10920724719606218129416) (lf 122610379350171) (lf 3252619) (lf 10920724719606218129416)) (node (lf 11363464596172608782356) (lf 15504007363) (lf 1884262) (lf 11363464596172608782356))) (node (node (lf 46732801155093) (lf 1459212463588810818) (lf 761917) (lf 46732801155093)) (node (lf 1318945) (lf 1008921229322191048) (lf 3506485) (lf 1318945)) (node (lf 12684992683) (lf 6510321693) (lf 3359103) (lf 12684992683)) (node (lf 66524279119913) (lf 1044962122311188646) (lf 66524279119913) (lf 66524279119913))) (node (node (lf 972865490711134344) (lf 1646665) (lf 17249018081) (lf 972865490711134344)) (node (lf 15235063971) (lf 1531274456545771588) (lf 3457353) (lf 15235063971)) (node (lf 12819226791) (lf 12913153249393756454942) (lf 116559507521576) (lf 12819226791)) (node (lf 846779546229620890) (lf 15168258218) (lf 846779546229620890) (lf 846779546229620890)))) (node (node (node (lf 2195484) (lf 1564859) (lf 16040927409) (lf 2195484)) (node (lf 2214830101) (lf 14027432133) (lf 3326221) (lf 2214830101)) (node (lf 1324114368627269666) (lf 136903761928345) (lf 3391845) (lf 1324114368627269666)) (node (lf 12148170899) (lf 8302034753247350751392) (lf 116561655005256) (lf 12148170899))) (node (node (lf 10134659219) (lf 140750106263712) (lf 15168323762) (lf 10134659219)) (node (lf 6375612447) (lf 16040714443) (lf 3211559) (lf 6375612447)) (node (lf 1044931881915957384) (lf 999920078253867210) (lf 3449251) (lf 1044931881915957384)) (node (lf 103915996881045) (lf 811077) (lf 126458467762266) (lf 103915996881045))) (node (node (lf 117110136283283) (lf 117111747322053) (lf 210015244632158) (lf 117110136283283)) (node (lf 123705863954589) (lf 5704933395) (lf 3277113) (lf 123705863954589)) (node (lf 3288719399) (lf 123709890977997) (lf 3473791) (lf 3288719399)) (node (lf 1405189058262794264) (lf 15638257865) (lf 1405189058262794264) (lf 1405189058262794264))) (node (node (lf 50031738740763) (lf 128107132035269) (lf 3162371) (lf 50031738740763)) (node (lf 1351717) (lf 121510599237829) (lf 3178833) (lf 1351717)) (node (lf 20401496110) (lf 140202833862815) (lf 126455112319016) (lf 20401496110)) (node (lf 4094124085) (lf 1648378493358686254) (lf 4094124085) (lf 4094124085))))) (node (node (node (node (lf 548899) (lf 12685107373) (lf 17114718439) (lf 548899)) (node (lf 120407060603027) (lf 8560262142083443753096) (lf 3350935) (lf 120407060603027)) (node (lf 1315079681179164706) (lf 972894631594852500) (lf 3490133) (lf 1315079681179164706)) (node (lf 1450157) (lf 1843297) (lf 116560312827956) (lf 1450157))) (node (node (lf 385055) (lf 2089151) (lf 130857454665904) (lf 385055)) (node (lf 10805813403) (lf 6376005711) (lf 3293455) (lf 10805813403)) (node (lf 11745419427) (lf 52233044189211) (lf 3162479) (lf 11745419427)) (node (lf 12550824083) (lf 1859683) (lf 119860995244116) (lf 12550824083))) (node (node (lf 1220629) (lf 15235326147) (lf 25233924152) (lf 1220629)) (node (lf 14966595743) (lf 53331750412361) (lf 3244331) (lf 14966595743)) (node (lf 11611234467) (lf 1810525) (lf 3219847) (lf 11611234467)) (node (lf 103366241058964) (lf 1892455) (lf 139653010145376) (lf 103366241058964))) (node (node (lf 954862087519248530) (lf 56629748359235) (lf 140754603065566) (lf 954862087519248530)) (node (lf 15100813465) (lf 14295916691) (lf 3277119) (lf 15100813465)) (node (lf 4228243495) (lf 1008927826794610844) (lf 1245208) (lf 4228243495)) (node (lf 105016045559987) (lf 15638012073) (lf 105016045559987) (lf 105016045559987)))) (node (node (node (lf 1597603) (lf 12685058221) (lf 17114718439) (lf 1597603)) (node (lf 120409073901723) (lf 13758980291) (lf 3547567) (lf 120409073901723)) (node (lf 99517413531813) (lf 123709622493337) (lf 3318163) (lf 99517413531813)) (node (lf 3557187619) (lf 1585320401323032608) (lf 139650057355316) (lf 3557187619))) (node (node (lf 1695919) (lf 17114325167) (lf 811091) (lf 1695919)) (node (lf 10805813397) (lf 7449731143) (lf 3408153) (lf 10805813397)) (node (lf 1384489) (lf 12765561280206010400794) (lf 3359091) (lf 1384489)) (node (lf 33538661834773) (lf 6913024067) (lf 139652204838996) (lf 33538661834773))) (node (node (lf 46732801122323) (lf 4899512387) (lf 17181909224) (lf 46732801122323)) (node (lf 12819095703) (lf 14027432137) (lf 3391797) (lf 12819095703)) (node (lf 12550758563) (lf 6241869853) (lf 3441021) (lf 12550758563)) (node (lf 12752044182) (lf 128108608643239) (lf 12752044182) (lf 12752044182))) (node (node (lf 86871620378770) (lf 127007486189767) (lf 141304358969569) (lf 86871620378770)) (node (lf 6644129827) (lf 51132995624981) (lf 3162439) (lf 6644129827)) (node (lf 11879702695) (lf 69825498701855) (lf 139648178307096) (lf 11879702695)) (node (lf 102816351084699) (lf 15973761226) (lf 102816351084699) (lf 102816351084699)))) (node (node (node (lf 11275534473) (lf 69823216705583) (lf 17114718383) (lf 11275534473)) (node (lf 1286173) (lf 14027432139) (lf 3244301) (lf 1286173)) (node (lf 1368103) (lf 136904298930377) (lf 3440993) (lf 1368103)) (node (lf 1482931) (lf 123709890896033) (lf 123157785346106) (lf 1482931))) (node (node (lf 3422724115) (lf 140750240579744) (lf 1859795) (lf 3422724115)) (node (lf 14832607389) (lf 16040730831) (lf 3277089) (lf 14832607389)) (node (lf 792726454291169416) (lf 121510733373595) (lf 3375481) (lf 792726454291169416)) (node (lf 11363446580124630417428) (lf 15504007331) (lf 2031736) (lf 11363446580124630417428))) (node (node (lf 46732801187861) (lf 112713432342723) (lf 25502122044) (lf 46732801187861)) (node (lf 53328528793625) (lf 1728595) (lf 3522869) (lf 53328528793625)) (node (lf 12685025453) (lf 6241820701) (lf 3383707) (lf 12685025453)) (node (lf 66524279119897) (lf 1071984270166769830) (lf 66524279119897) (lf 66524279119897))) (node (node (lf 972865490711117960) (lf 1477224663142154308) (lf 2105593) (lf 972865490711117960)) (node (lf 11476983971) (lf 1531274456545771540) (lf 3162443) (lf 11476983971)) (node (lf 16040452263) (lf 123710025195727) (lf 1376296) (lf 16040452263)) (node (lf 855786745484361882) (lf 1957999) (lf 855786745484361882) (lf 855786745484361882)))) (node (node (node (lf 1417373) (lf 12819325103) (lf 17248886993) (lf 1417373)) (node (lf 4093911069) (lf 14832738501) (lf 3162383) (lf 4093911069)) (node (lf 96218610196643) (lf 1008925627771322520) (lf 3424613) (lf 96218610196643)) (node (lf 1532083) (lf 9445746397716005191840) (lf 1638472) (lf 1532083))) (node (node (lf 10403094675) (lf 5033730115) (lf 2039929) (lf 10403094675)) (node (lf 4228112411) (lf 14966972615) (lf 3309863) (lf 4228112411)) (node (lf 1044931881915941000) (lf 999920078253867162) (lf 3473785) (lf 1044931881915941000)) (node (lf 103366241173668) (lf 811045) (lf 136354072559706) (lf 103366241173668))) (node (node (lf 99516339658901) (lf 112163609419970) (lf 210015244632126) (lf 99516339658901)) (node (lf 10805829785) (lf 6107586627) (lf 3359035) (lf 10805829785)) (node (lf 4228259887) (lf 123709890977949) (lf 3506559) (lf 4228259887)) (node (lf 1531963) (lf 15638257833) (lf 1531963) (lf 1531963))) (node (node (lf 50031738707987) (lf 128107668906181) (lf 3187075) (lf 50031738707987)) (node (lf 29139809902627) (lf 119311307415701) (lf 3342673) (lf 29139809902627)) (node (lf 11879702697) (lf 140202699612367) (lf 136350717116456) (lf 11879702697)) (node (lf 4094124061) (lf 1958119) (lf 4094124061) (lf 4094124061))))) (node (node (node (node (lf 141841429446674) (lf 12685107357) (lf 16040911055) (lf 141841429446674)) (node (lf 120409073885339) (lf 181424653688898) (lf 3449251) (lf 120409073885339)) (node (lf 95119098552483) (lf 990909030104334484) (lf 3359067) (lf 95119098552483)) (node (lf 1450153) (lf 1585320401457348688) (lf 1474612) (lf 1450153))) (node (node (lf 148439304618014) (lf 17114325167) (lf 140753461969072) (lf 148439304618014)) (node (lf 10537361557) (lf 7449747535) (lf 3326223) (lf 10537361557)) (node (lf 15503515811) (lf 51133398278171) (lf 3285391) (lf 15503515811)) (node (lf 1482805) (lf 843875) (lf 123159530176596) (lf 1482805))) (node (node (lf 29138736029715) (lf 15235342531) (lf 25233924152) (lf 29138736029715)) (node (lf 10671579287) (lf 184723389923400) (lf 3309867) (lf 10671579287)) (node (lf 12550774955) (lf 6510321755) (lf 3375485) (lf 12550774955)) (node (lf 12752142502) (lf 1612349146651181126) (lf 136354877866086) (lf 12752142502))) (node (node (lf 10268893331) (lf 56630151028807) (lf 140754603065534) (lf 10268893331)) (node (lf 1008894837821505688) (lf 14698569923) (lf 3309887) (lf 1008894837821505688)) (node (lf 7449468967) (lf 1826911) (lf 119856968712216) (lf 7449468967)) (node (lf 103916399583387) (lf 1117020816129196200) (lf 103916399583387) (lf 103916399583387)))) (node (node (node (lf 13020446866) (lf 12685058205) (lf 16040911055) (lf 13020446866)) (node (lf 120409073868947) (lf 14698520779) (lf 3383707) (lf 120409073868947)) (node (lf 94569275629730) (lf 136903762026697) (lf 3342687) (lf 94569275629730)) (node (lf 3557187603) (lf 123710025179297) (lf 109963645616186) (lf 3557187603))) (node (node (lf 13825851550) (lf 12685025441) (lf 811059) (lf 13825851550)) (node (lf 12684894365) (lf 7449862223) (lf 3162395) (lf 12684894365)) (node (lf 10920724719606218145828) (lf 12765570287405265141786) (lf 3391859) (lf 10920724719606218145828)) (node (lf 29140480991253) (lf 6913024035) (lf 1785946) (lf 29140480991253))) (node (node (lf 29139004497941) (lf 5704818755) (lf 17181909208) (lf 29139004497941)) (node (lf 14966579351) (lf 15101206733) (lf 3424565) (lf 14966579351)) (node (lf 837765199746654370) (lf 6510321749) (lf 3506557) (lf 837765199746654370)) (node (lf 104465551376534) (lf 1071984270166999238) (lf 104465551376534) (lf 104465551376534))) (node (node (lf 1253401) (lf 113263121064130) (lf 17249067257) (lf 1253401)) (node (lf 11208532131) (lf 46734814781461) (lf 3211591) (lf 11208532131)) (node (lf 12819226795) (lf 69825364451407) (lf 98967321215016) (lf 12819226795)) (node (lf 855787295844221098) (lf 15973761194) (lf 855787295844221098) (lf 855787295844221098)))) (node (node (node (lf 13423018121) (lf 69823216705567) (lf 17248936169) (lf 13423018121)) (node (lf 1946378261) (lf 13758980293) (lf 3260685) (lf 1946378261)) (node (lf 56627600613411) (lf 123709622395033) (lf 3490145) (lf 56627600613411)) (node (lf 12550840499) (lf 123709622460577) (lf 126456320278586) (lf 12550840499))) (node (node (lf 5570207763) (lf 1153025970829394080) (lf 1859763) (lf 5570207763)) (node (lf 1302559) (lf 13893198023) (lf 3178789) (lf 1302559)) (node (lf 1044931881915957412) (lf 122610245001371) (lf 3408249) (lf 1044931881915957412)) (node (lf 11363464594523139899412) (lf 1859779) (lf 2080894) (lf 11363464594523139899412))) (node (node (lf 10182836931263069331474) (lf 117111478853827) (lf 2089087) (lf 10182836931263069331474)) (node (lf 53328528777241) (lf 6107603027) (lf 3178809) (lf 53328528777241)) (node (lf 12684992677) (lf 12839366271999406669852) (lf 3408255) (lf 12684992677)) (node (lf 66524279021593) (lf 1071983720075411622) (lf 66524279021593) (lf 66524279021593))) (node (node (lf 1269787) (lf 128106595147973) (lf 17249018081) (lf 1269787)) (node (lf 15235113123) (lf 1531270608053633044) (lf 3260747) (lf 15235113123)) (node (lf 16040583343) (lf 123710025195679) (lf 119858042454056) (lf 16040583343)) (node (lf 1548349) (lf 69826438291535) (lf 1548349) (lf 1548349)))) (node (node (node (lf 1679517) (lf 12819325087) (lf 17248886961) (lf 1679517)) (node (lf 6241394717) (lf 990906280989769924) (lf 3211535) (lf 6241394717)) (node (lf 11342766243) (lf 1117012018828214424) (lf 3457381) (lf 11342766243)) (node (lf 1466531) (lf 9445746397716005126304) (lf 123158724870216) (lf 1466531))) (node (node (lf 14161191059) (lf 6644392003) (lf 3080313) (lf 14161191059)) (node (lf 6375596059) (lf 16040714439) (lf 3457321) (lf 6375596059)) (node (lf 1400875) (lf 999920078253801626) (lf 3506553) (lf 1400875)) (node (lf 103366241173652) (lf 6644342821) (lf 139652607492186) (lf 103366241173652))) (node (node (lf 117110136316053) (lf 116561655931074) (lf 210015244501054) (lf 117110136316053)) (node (lf 15100813471) (lf 6107586579) (lf 3391803) (lf 15100813471)) (node (lf 7449485359) (lf 121510733455565) (lf 92369177608216) (lf 7449485359)) (node (lf 11584834534455804051498) (lf 128108608430249) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 10404224882845128286226) (lf 128107668971721) (lf 3195139) (lf 10404224882845128286226)) (node (lf 2751766563) (lf 121510330671253) (lf 3391829) (lf 2751766563)) (node (lf 11879702697) (lf 140202699612319) (lf 139649252048936) (lf 11879702697)) (node (lf 4094074909) (lf 2089199) (lf 4094074909) (lf 4094074909))))) (node (node (node (node (lf 1335443) (lf 103916399665325) (lf 16040911023) (lf 1335443)) (node (lf 102815008776339) (lf 120410416455883) (lf 3482023) (lf 102815008776339)) (node (lf 99517145063587) (lf 123709622493385) (lf 3391835) (lf 99517145063587)) (node (lf 1466419) (lf 1585320401457348640) (lf 123157382692916) (lf 1466419))) (node (node (lf 1433759) (lf 12819325103) (lf 1153052362061512880) (lf 1433759)) (node (lf 12684861595) (lf 7449731147) (lf 3227925) (lf 12684861595)) (node (lf 15503581351) (lf 12765570287955625001034) (lf 3309935) (lf 15503581351)) (node (lf 33538930286643) (lf 811075) (lf 126458065109076) (lf 33538930286643))) (node (node (lf 46730922074131) (lf 8338874188302428700867) (lf 141303956185305) (lf 46730922074131)) (node (lf 12819095707) (lf 14027448521) (lf 3211569) (lf 12819095707)) (node (lf 11745452195) (lf 53332555816989) (lf 3391869) (lf 11745452195)) (node (lf 12752142486) (lf 1612349146651181094) (lf 139653412798566) (lf 12752142486))) (node (node (lf 10671562903) (lf 1468216364308684866) (lf 140754602934462) (lf 10671562903)) (node (lf 1335331) (lf 14698569875) (lf 3350935) (lf 1335331)) (node (lf 7449600047) (lf 69825498701915) (lf 123155503644696) (lf 7449600047)) (node (lf 105015911276715) (lf 16040681643) (lf 105015911276715) (lf 105015911276715)))) (node (node (node (lf 40134926082057) (lf 851282596235411612) (lf 16040911023) (lf 40134926082057)) (node (lf 837756402579759250) (lf 14698537163) (lf 3178765) (lf 837756402579759250)) (node (lf 98967322140834) (lf 119311307448473) (lf 3375457) (lf 98967322140834)) (node (lf 3959840803) (lf 123710025113761) (lf 116560715481146) (lf 3959840803))) (node (node (lf 1204243) (lf 104466222547104) (lf 679987) (lf 1204243)) (node (lf 12684861589) (lf 14027448523) (lf 3277083) (lf 12684861589)) (node (lf 10920724715757726105608) (lf 122610379350219) (lf 3424627) (lf 10920724715757726105608)) (node (lf 11363464596172608782372) (lf 1892579) (lf 1835104) (lf 11363464596172608782372))) (node (node (lf 46731190542357) (lf 5704851525) (lf 140754200363224) (lf 46731190542357)) (node (lf 14966841503) (lf 15101206729) (lf 3473717) (lf 14966841503)) (node (lf 11611234469) (lf 53332555767837) (lf 3539325) (lf 11611234469)) (node (lf 31339638497305) (lf 1071984270166999206) (lf 31339638497305) (lf 31339638497305))) (node (node (lf 10330428900450345582600) (lf 126457663250626) (lf 2105599) (lf 10330428900450345582600)) (node (lf 11476967587) (lf 51132995510293) (lf 3227975) (lf 11476967587)) (node (lf 16040452267) (lf 69825364451359) (lf 102265856147496) (lf 16040452267)) (node (lf 855787295844221082) (lf 15973564586) (lf 855787295844221082) (lf 855787295844221082)))) (node (node (node (lf 13423149193) (lf 1432179320012783646) (lf 16040927441) (lf 13423149193)) (node (lf 6241361947) (lf 14832738507) (lf 3293453) (lf 6241361947)) (node (lf 56628003282983) (lf 136904298930329) (lf 3514795) (lf 56628003282983)) (node (lf 12148170915) (lf 9445746397716005191888) (lf 136351925076026) (lf 12148170915))) (node (node (lf 5570256915) (lf 140750240481440) (lf 1728691) (lf 5570256915)) (node (lf 4228128799) (lf 14966972619) (lf 3309861) (lf 4228128799)) (node (lf 1044928033423917192) (lf 120410684874907) (lf 3424633) (lf 1044928033423917192)) (node (lf 11363464596172608667668) (lf 1859747) (lf 123159932829786) (lf 11363464596172608667668))) (node (node (lf 10182981046451145187346) (lf 117111747289283) (lf 69826438225983) (lf 10182981046451145187346)) (node (lf 1297054836638056472) (lf 5704933443) (lf 3211577) (lf 1297054836638056472)) (node (lf 846773498580123812) (lf 123709890978005) (lf 3441023) (lf 846773498580123812)) (node (lf 1405154423310975000) (lf 16712016103) (lf 1405154423310975000) (lf 1405154423310975000))) (node (node (lf 50031738724379) (lf 114912455614601) (lf 2105569) (lf 50031738724379)) (node (lf 8338730055520019054755) (lf 1531274456545656852) (lf 3342667) (lf 8338730055520019054755)) (node (lf 8781505959783715651750) (lf 140202833862863) (lf 123156577386536) (lf 8781505959783715651750)) (node (lf 33539064504349) (lf 69826438291503) (lf 33539064504349) (lf 33539064504349)))) (node (node (node (lf 1679533) (lf 1564847) (lf 140753462165712) (lf 1679533)) (node (lf 4093878293) (lf 1695823) (lf 3244303) (lf 4093878293)) (node (lf 11745435815) (lf 1117015867454455960) (lf 3424615) (lf 11745435815)) (node (lf 1466515) (lf 9445746397715736690848) (lf 126457259802696) (lf 1466515))) (node (node (lf 10403111059) (lf 13356277955) (lf 25233924152) (lf 10403111059)) (node (lf 6375858207) (lf 16040845519) (lf 3162411) (lf 6375858207)) (node (lf 163830319898658) (lf 990912328639266970) (lf 3539321) (lf 163830319898658)) (node (lf 99517749035156) (lf 565285) (lf 126458870415456) (lf 99517749035156))) (node (node (lf 117110136348821) (lf 116561924366530) (lf 141304358756543) (lf 117110136348821)) (node (lf 123705863938201) (lf 14698586323) (lf 3440955) (lf 123705863938201)) (node (lf 4228243499) (lf 121510733455517) (lf 98966247473176) (lf 4228243499)) (node (lf 11584834534455804051482) (lf 16712016073) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 10404368998033204142098) (lf 8560226109437932765320) (lf 3219847) (lf 10404368998033204142098)) (node (lf 3557072931) (lf 990910679573217476) (lf 3424597) (lf 3557072931)) (node (lf 1450159) (lf 1008928926708908190) (lf 102266661453876) (lf 1450159)) (node (lf 1423171021246464028) (lf 1958095) (lf 1423171021246464028) (lf 1423171021246464028))))))
set_option maxRecDepth 524288 in
private def p2438119 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb642f042ed895a16bc109821503f20d34332854b0a8a153427f84cd0c1a1454176851b087606241a7849b0baa13540ec80510ca206d407f86c68a37084c10a86bf0c1a11f2176c34d0cca153428a85450c1a152c266851b042608540c481f9069e175408081b500961b241768430895b12b42bb857b069a148433244ad8426085419086c30b82074422081d1031207e429a84cb094619cc35f81b101f6012c24784ad097e01fc09f81e08d871b0c258c1d10b65035e1c38459070a03441528233046e126c0a984b1041e024c06b46c3869a19942a685150a8a18342a584cd0426085435f847d893a0d3e1b486c28093126c2ea834f0d8e110c178824d091e012423e46c987520e9c23e46c785ae0b6423e4165833a067c006415d82ba059409646c582c21272361c2a307091b061db814307d91afe0c481f700a606c204ac1b1012a077a35ec3f709391aee08086030ce50f361fd83cc869f0d3c24846b983660bb621582ed07811ade16b82d908f10b7616e80048d6b0b6c28245378a6e10fa359c5c50d5a15e2358c21504261272357c435038d1ab60e884408d571aac2d8447f88fe05e2355c3d708951aa603d85d88d4f0c4422646a5894e124a351c1890a091a860ce81288967035c24084b289eb035c14284f509651a7e25880d68bff16d42d783670b5905060a083ee8aa717041a285ba8a93017c10681bc8a87075400781308a83170c1a285bc8187030c072453982960fb2298c2b707d514be1ec83cc8a5b0324047452b876e065c21c452585c20ed421c4507800e0664283450b820217fa283c05909cf06fc0de8155021900662738018804b142c01244958a4a1252240c525090113d629284f4800b14c400244a78a62129a260c543098112fe2a084be886314e421845058a9214b226ec5490a0d128e2a484dc8933154c24c44a18aa61412218c52f086112662958430804b128c01244958942009200cc4990031124e24980188903125400c400589020012340c19d0d011a76147833888530a3c1f842b388420acc214469b851e0ebc20683ea85830a3c16044cd8a721332051c0a304651a660a281ec8d2f0284229449b8936009234ac3510d2707f4229469186d61172347c04d03fa06c2346c0a10361125e00c850b092d1a2e1a285a2872b0e54214447d88fa001223fc01908fe131a317c62f03d913a629884e88d13053c0f64687829607b2342c0c101460392213c477059e109a275c54109d51a0e09081c48d0304940e644638a96144c1a8846308a519fe13682b1057a108a33ec2290bf119ee0df81bb015e018233cc22100ce071a296c52d086119de234867587c2112a24dc5410935148e2a085228ce706240d7467182960fc227fc53909fd156614883ea8a3714e428d45178a2e1562337c46d089919b6239844c8cd710bc1794669882a0faa231c09b070d0fa61f481f28817102c2314667833610e229bc60f08b114a621e863905e1127e24f80248a43186421e44458a7214dc22245178a5214841e245158a2e14520f5c43705220d040f585dc8ccb07e4229466380ba01ca2f3c63708a5147e29c851e8a3b04040d785e70bf9110e28e84428cc30ebc1f5465f84461192242c4850a6d19760fa84528c8319042fe45d18862174422143d5824a0f5232dc1930375196616b82d90bb1195e021863a8cab07d40dd447d8a8611f224ec49d0049123e24780188ca71864220465180a20bca23dc1d3088111e623d84788a3b14f428e82f28a4f00941fc84a30a16149a279c54109e5193e120829504bd193616f833a8c9707d411c4649824204e2323c29b04bd119e11184668c8b0c541cf464384d60f32320c5f3087918fe29a843c8c7b188c21e44f18a5213c231dc193037d18e627e85348c6f18342a2462787fa17d2271c025042e128429284e285470a8c3134635832a18ce10081ba8a1b061411744a58a1a120e0128483094918c60fc81de8c5f10d41f6462d885e0bd2315c3f508b1174e2e984cc8c530e941e4461f8432187a2a8c121079d12362a8848d0a6610f2255c4cb0955140e0b8802c890b121428944898a06114c244854c8c4f0a9422c44cb8a92132a312c2cf07c610a228cc5490a3111261ef84488c47121429b44ad8a8212b2156c45d055a116a310c185046d187e0cd81c6897b0c242264487890e12f230ec25705fd100e20184648c37110c22986198a6a151e2a485468c2f0d9c22e46158326071a309c1850471134e16f83570675122e24584d28c23110c29a8549099606ca28ec4890a05140617a851d0a521402268c5030a2e134227ec54909f9179e2f384ce8c1f14cc306c5530aa1182e1a284528c130e941e046058c0a154226dc48d09b5181e239844a89df14c42774605891a14cc2214603888617c62f884ca8c03064c0e445ff831207e40d745fd849e0f022fdc3170899082e10580208bf30af42fbc175005917d623484628be714642f8c5490a6917be29485208bdb010c17945eb808606ca2f4c08d0675179e243851c8bcb0ebc21c45e387fa11922f0c04b05e5177e0cd81ec893b1274248c01908ff11fc248447988f200122eec3b505220fc22edc0530bb3001400c84790a82123a2ebc195040207ba2e6c4350b99175624e80248ba712142a545d18a56154c29945cf848609041f545cd82420f422e5c05d0605) (ReplayFast.packedGroup 6 0x1116121825a85070174180423f850208fc14142dd8b9e11120b8c1c902e2071a104c2070412008216dc2db05b91b661678307072d0b0e1c283870586026c24e43a1859e11dc1d0454185be150432646c9886e1b2201ec1bf007a19ea36bc14f02991b561278528815702ac11a427f859e0f6413f40fd81fa1762369c0ff031606ca31cc63905e9133e02884ce8da30f8422744bd88ea12f2207c3af081e180a367c0c500d514061ed8550899f093c28084ce8d9b0dbc22e45e388de178a026c1fd009a06da365c16b046d10761a48528845f08cc20e822e8d9307140e4822100d5133e08084cf085a17f2125c24b074e0f02363c2c9083d1b16236844a8d7f0ce435dc2bf07d502e605b80b908b905c60b881288d570634282465f88de197a34fc34908a51a4616a834905e51a361a686648d1705240f9465385520f12224c473089101f6018807c89c30b7c18241ff890213840ff4651893214ca31bc2150d21181608f821f0395180e0a483ec85df0bbc0d945f189fa14141dcc3b905e117860718236896b1adc25a81028ba70e9c1d48478899f040412785fd036610ac26745ab874e0ea42ec422b881208ac232454f849a17622a0c2b7067d09be02e81bc847f08fc137453f83de05440f943cd875e0f3228dc3a90316141228bc045031a06c2287c5490415142603785b289ef0fec1e744f5859a0e8226dc18308491356028847b0be206c2252c0e9027d0dc6252837089a311d422644cf89a20bd2189c47506261132266c131025e05640bc41f7831207dc26a44b986a212c60fd845285430674150405380a616121d6c3ad022a0f1a23ec241088b0a5412d405380a602542be806f08e61722037c1d100dd02560298473012903ae075813e85db0d342d0426587ea099428b862a85a3128428742758a5a0cfa109c23f04ea096a04cc2d10671025604a857b096217042bd81f9031212e42dd855306ce178433282150426152c2a2854d099a183428a81b1088a026204ac0950aee074423e4095812a03ee0e88572812b181407d809505da15d204ac3210d561174156836b088202540fc86c481f7133c1b384b901f61afa25cc4b9012a12e426d44cf88ba12e417680fa89070d1c24144ad833a12ae1db8438890701dc19442d181920cfa150c12303890a4e0c48292847b0fcc11e429383ee1a3211ec13d07d9058610a82130ba9014e029858481af142422e407985260b42029c05301ae15f403c85ab095615f42a084ac80f31504332854d0a2a1514250854b0b7a170c0c4851b05aa073c21885ff064e0ca403b8079047a0e1415084ce81af15cc0b0805303a2073c06b84f50b6e17042b386a70bfe169422e8349090513d62f085bb09ea17fc245853e890718dc33240d782c2073c0e880530312085410980d70b6e17042b386a70bfe16941a482d5090513d6353856481af05840e881cf00a6194410982150422076c24586650a8a1534306851501ad133e27a838681af17fc06b448b869a1a2a241c6650a96151421884a10c1a0c9c22c82a7047a120c27b828482c315cc0b085ae864714d429984a30c1a077c191845c88fb07e435d85c082c3014c23e85e102c111f623e848b0a9e199424ac3450b5911f61098215031207e40d8847d068a0d9c33285450a9a183428a84450cca153428a85450c1a02661a783870936026434f447d892a133a222c5d308f903ee2dd86530c06111407d45e1868a0d9c29fc6650c6e1172284c213042a11f2176c34505d912ae0e881cf0b921a9c2b542ed8ca61992029c0530b6901be0fc86ba80a7014c190853f0aee169403781d1039e170404ec6a70acd01be2d285090b821134353830d0ace167400782ed031219941aa809d01421a3c255806e8a13194c0fc81890cca0d54050860303610d561aa80190a1114fe029853f0bc215ca362c1890a6a14cc251860d03ba1b1422d45e18b4217840e881cf0ca319442d945e1864205860b08095831207e404a44db8642058204ac6950a96151426684db012905860b0845d092a155a2e9c6950ba61a3a0b0c36906d606240fc84910baa058422d85570aaa133425185e103bd1b0e35280568d7f11040c481f90a6a14cc2a384cb0946183434a81df08ba0dac2f0453f8a7e15ca355c213042a06240fc86ab088214d42a384cb09461a5433981b1008a120424784af097e01fc0f080ff027d1aae22085350a6614f42a3860d0a2a1a54151453f80a614fc35585a1039e1942359c421079e0fb40b58183024a0532355c4b10a7f12e424a853e8ca31134259c3110ac50a8e24e8369054612cc1c4453f8a96155c34a86510a7e18ac355453f842608542ea86950921133e2a580fa89730bb424a832101f6122c29f84cf090e07e434a86510aae11641f984df0426085419081890922175431586b3075e0fb409e84b903c11946109821506d2127207dc4df0d2a084c10a818903f219cc2f080fb092e0784262813e8973124424084b9098e1754257862b00fe05e40008101023204b22f0c1890362120401884af00fd014e02985b48a370d34256c66505db12542a5405385da014c2d74161831207e40b081dd09be1256266850a80a70d3433285450c1a11741b4836b08b607e40c484db03ba05840ef854b099a13fc19084ad092a1754257807f00a606d417980e90d8d135602981b4895b)) (q (ReplayFast.packedGroup 6 0x16540e885f284f3050413c821307c6007400f829508c20cfc296803f000e1abc38a474d83f2078213cc71f0cc209e413d85e30e9a09643b283010e660a3c1c084770742136c3a94755876e051c1f6474d84be193c00f833907d60fbc1db814d005605fc3a883808e93020404483cb879600822f9c43f0be61822399c33901920cfa330c47d07ca0fec33043cb8d820032091c1c5001a048c01640c981921d5a0e6c43907960732203c40702fe1d422fbc27b04f20e5a230c47d04b60a6c19c442986ae191a0f1c1e303cf06540f342c187be096a13ac14507e1084e1f1825a828308640a041e78342043a0bac19502e9078e0f381e302ad07a61ad8020833f188c2fb416d83261d220a0c16d033e033c197814103d21d8c2e741e982da067c1978141019e07a41af82fd06ae0a6c124825b04f2033c16083df07c6084c1c0853102ca0e8c27380530b2e1c3c36f421388be118426d41e985361b74298802c833f05b414d821303d209e413a82fd04aa067a160c143005a0edc214419f86be0b7c0cf840107fe0884016419f85821b0439980cb018e00340cf804083d30a6c13082df08fa07a412d45f7887a16ca13ac64f0c8e0b940f4c009068202a4063808e82eb08240e0416d82ea1d540b6874d0ed21d8413a876708fa17dc0f44769844e05b23a6c16d04ea1d2e37185e9001905d60b682750c9e1d3436d874b02ea07a43b1c2bf005907a61f583ef086607a419f417582ea173c006474b86720cf421981e907e11a76173869d00591116063800d05ce0cea0b6c21f04ea1d8c3aa82df0eca1114004802d0a820afc3ab874b02d9111613a87630eaa0b7c222876784aa0032222c47d067e023c00e801b088a1c5216ec4db004105b616e816d04b51d9616f8339067611f43ab874a8ec7193c3a68141005a1d6c19c8531057e1b740b6c01f02d905060ba814102d91d8601682b70db70b9c36d450f8326143c0dd470f8e1e15fa3afc10f02ad1d760c984e68eb70b943acc2e700191d5e01d874e8e8f09e414c82608e0b04240ab42758e8e09d43aa870500591d5606780c70c991d4e07080208e0b0edc382427584ea1d1c3278753019e1c8a3a9c33d01161c8a13ac00b000e1d4c219825f0c9e007413a83388e0b05d438247538e8e193c3a6802d02ea0faa3a8c47708491d3606780c706791d1e10c87470e9a09ec01482df000e1504180874f814a023a3a6c02904321d1c005800704b6007404785408e9709ec1804631831218c231cc63908791d2610581ba8e8f086401480070016097c00e808f04be007c00e864f067a0cfc15f84330e811d161d984388e870d5c23b86d88e83008414683ea8e7f032c06281f28dc70b9437144f588ee13d239ec21f046d1cee16a85ac8c8b0b3c32246a98322126203bc0770d5117361ee82690b9905ee0bd81328397019c0e54739843207ba39bc3d10d0517de15f80cf0bed1cd61108733843e00b2398c405080e00b2397c2910e291cb61d983b10019190e33d8061003604321e7c3cf024e190a158c2b104d91cae0cc8197001903d61f783eb01ea0532106c1210391082e106820a8e4f1c9c19d472985be1934393c339010a1bce146802086db10cc1f5432b820e06ea079c43d0a66183429d85ef0a6a151c2f185b50de6164421d82e305c2003416f85ad086e10cc19580f301da04742b985090b0a06ec0fa836c865710f4299860d0bc616d416f85ad05c610dc0e28211043e088430b845d005a16bc1b282c908ee1b24185832a8bc7088c2f14147828e00b2392c41b07351c8e113802c8e43081410180208de71c9c2da82df0b5a1c8c39085330c1a14ec2f785350a8e10dc219836d03ea07b4108845b07e61c921b6c45306960fb424783f307f6116c22c85b1017e0db437947278e460ff4392c43307d91c8e17182e102960032390c44105c60b8400684370e4216140e88573023a1c8a390c2e305c2003421b87210e4708640e2472181da18d238fc3ff080200b238ec71d076a0edc006471d87d60fc40b783ff00591c6e1ec840504d60f4a1afc35f06ba00822fcc15502210f460e483d10bf20f3a38cc301060a0c1c12d471786ba0cfa38ac3f107d605bc0a6416d87d605b41f74713819a18520b6c3b702da0532388c0b103791b4623986d08e03002403545b7818a16da139c24f04e512fe1f187008657038c1cf40bd897e123a03ec32b064e02f403e42af8196010203cc2af00f10e3e1c7842485770aec281470f820215ba386c01b06c516de01f808e8917122c2d283490b6d1c2e3278341067202a414d83628e13047c0e2470783e603cc094470582da0fb2381c41308c917e606585f88e03004409c44d583a6135204ac1a501291bfe0528020812b115404a4531857e14c2338c3b70ce108ee11d82508daf03bc36b46438c8600b2367c03f0d9d1b860c9867b0dc2001c0b846fd86d218aa37dc05d037d1be623686a68def03bc08646f5808607d40de46f389361bc61fb845b02c60f1e1d283c68ddf064c0e246ed81da0432375c08d0c991ba6003808e8dcf0d4c22946a1838e1a840e5464b8c96114a372c2e5087117a617385e88dc70a4419c460f8c1e116a370c1bf007219ea316c1d309aa014431640d381a60e1a36fc43d0be60f0234bc08d03e106de265854703fa1a5c0db46dd8486097a36dc08d067d) (q (ReplayFast.packedGroup 6 0x1d0414e8433086a0edc1da83430682043421f85330a6a14dc1fa860d0a7a14542a386230792114c2af81f50b0e003401d81c08b9f0f941388049071210fc29b83f5096314cc306845d042214d429e85150a8e188c1e4855f0b0e057424fc593078f1ac41c5c35309610e2602483e503db0b3c15181ed06ea0dcc2468477059e116422e83f304220b74070823704bf05fc01641ed859e0a8c21e85330c1a07b422c415d841606540ae85d683db0fcc12f416383de05760f680850b9d012602485b082b7057422d815b02c604b2151c0db09d901262b9843d078e0f9402481d50b4214ec2f781170a6a14f428a85330c1a151c13885af06d20dac1a6849b0546114c04dc4f901360b141c540498a6a14ec2f781170a7a14542a38271009216941b4836b0baa126c24884f906a20b14229809b0715012613885af0a7617bc08b83a50a6a13f41b4836b00920e2424f43c7887a0f9406d8602822f045c1fb83c68c070b3c27685330c1a0e0c19084ef08b60fcc1b2825f859e11dc26d802101c2097a2e7c1450041172e0a286c109f7177400644ed851a0d6414e43c9874a14d428c853b0bde151c08081fd078212442478493049a13b41e486b70d560012277c3a50a66183429d85ef0de2115c05f83c505520dc20fec1fd0dcd0e2627783c88033006424884fb0baa0b1405c8388833f0b7c183819e8b2f053c37b455f869a14b623180d703fe114a024c36b00910f26001811504ce0f22294c47701c6191226fc3f50d79127639a81c688530164270427b861e09ea20cc065001909ee16f85ca847b188c0fc823c80bf0b7c02f827a87d3020c19d423d89be155c0ee823d08b50e7e0fc818903b90e660e881d50abd0cd6390832f83361ce217ec35f0c990bee2cc834d0b390a6e1148722852f068c34b427d833607c213dc35f0609098604685e90a7e07bc1a0835f03d202cc14b836284bf07a41ce827d0735090e10883f30c1d0906200860283d30d640f44213851e0ffc1f540b78686114c05b8386833f0d5c17f417585fe0c1402e831e82a314fc1af4141803e1c32078c2e5005a022c1a040db82ea0a6c06d825f05ca067c385835b0c9e0d04004826104f61d1c36e80f1011e0304334839e81e305d414d80db04be0b940cf870b06b6008432786dd04e9036e0ba835f0282036c12082430306177433481510461036e0ba835f0536050406d80f10426043e39081450582043c17cc1830e42055a0cfc19f02ea0a6c1ef826105f219b205bc0b70585067e17d824302ea0cbc2e7842902de0fcc016837d06ca16d422c819f0aad0bee0ba814101b6066c19881f3028a0d7c323425d8612080e392839882eb05d4121824102f5051e0be814683cf160c080857082f70b9404c852902de00b20bac25d0282036c0f3820302ea05ea101c671066a046a0bdc20302f60a5621a833507d1080e101829504060cd40cd81f3028a0814010425d81b6050412e82c183421a1a12ec1e702ea036c0a0825d066a07bc141c1a30019097636d80990e39080e19f81e507e1046e0d0811a83cf05d419c82950426036c0ba8727028a050410181ed0c5e079c20c815682f71b6c006417581b60b7c173864f02f5046e0a581f281e3036c0a0819504ba03c414d82fd06be0824344817481e3097416f80db032a046c141827b05f6096c0df8439003e03c41f0810c8507046c12e82df0506050418083df08fa016416086148237036c08d827b08fa1b6c0bd41cd832a0804137417b8ce2003208dc0db04ba0b7c0a0830100be046c29683db0cc1046e06d825d05be0504141830100be046c0bd82950e2e1a1412c83e5040214320bdc1950939046e12e82df0602016414180db032a050408d83d908fa0b040e6411b85be0c0402c82830b2e11f41f2801508c202641b9800d020e00b408d817a8b2f0b7c180805f0a5b065412c849d84121a64010425d81b609740a083e304be007c31a81950dda0712209c6f109390b062cb806a81b719ec06d866f05be104c1ef82c108fa007400f829b06720cfc04c852d0702001c01583ff029a0fba093c127038919ee06d84bd0cdf036c1ef825c888f0c5c26844138282036c33d866f05be11f412d846105360df41bd8733005a0c04209844708c91abe0c9863b087203c4273467b81b60974337c27b0cdd1946033802c807f00fc00645f78b260d342c74597819a031419e456f86ea19343a480c1082a105c1ce4529851e1afa214c28f0d75083e0a9820e87cf0a3c1b9833882bf02ec03f40a783c2077c0af813e8147029c05140ab815e02aa176c2ed0b5d0f2e31c80a10a5109e6328843c837700e40064177869a16fa0b7c3eb02de0fc20a3c11f02ed03de08280f681df042c0dd40db8282092413c8433086e0b7c173864704be0974327801f07b20f8c1f583f10cd21c541fe841907fe03bc0a380db06ea17da06dc56f046e036c33d42798492178c13c829b0852096c10983d90ade0a6c105864706be060c10981410796105411843cb8536191c1af82fd0d820f2c1f6843509cd0f2e0a7816c84f3178c124827901320a34327847d042609ec1ec83cb08320f9c2f9856f0b2e0c022f9c0dd0741165e02f805904160084382800c879709e404c847d07b209ec14682130c9e178c12487490c9a0c041ba856f00be01641e5456f80a6165c2b7870f0afe) (ReplayFast.packedGroup 6 0x694005802507c6020c058c085091a1174108808f830a11dc1058230810b0b3415140838b3210f42ce85350a6614f431185470c1a14542af405b8b62016c2d083a5032a190407c863280b7009400583e3087a14ec299853d0bde183428a80db0de218ac22e821102ba042400dc2fb058a1672005c5b30036036c1b2800b05be0d7c17e8339051a1bfc270400b887a021400d800b06ca00941f1812b0a6a14ec29985470bde183402d80c701620d0c2fb80830a66183429d85ef0a6a151c00683b7011e02d406c836909720d3420985a681b314d419085bf01ce0624277823c818f002c06d8365021207a401080c706ca003404780d90102080c19d84370cf20c7202dc01b010a0d94012805b020a03dc041c2e706760ce404186f281ef0bb429a8547001603dc229408f876e084c047802c81cf14642df859d0b4a00341d2824f01ce17f408184b5096e0f2c24b4105810a006c29a854700160d941a1810508a606640fa810b051a07b2085c19905ce0d0401d81bc8017002c1da872e820b14d42a3834308a6009407bc1f5001a065c19540df813e07fa02dc0db06ca04240f4802100b6031e17383e880b70d940f486e301b6042401083e3001a016c20a8417072e0e7406f831c80b70edc1098197020e0f8c3aa80d904060c7402d81be811f10043aa408988ee184a00dc365010a022406d802501ee193400d803b09c1006e32686e30302006c00f808f0e92031c0608415046d03de1b28085011203dc0128343020a10f429a853b0a66151c2f7860d0163114c085836906d602c433281fb08261622085c5930cca161a058c57f01621652082c43d0a6a151c08583430cba196a07bc2df003e0d5c26986e30ade1d5c38c4089810a0d94082802502821b8c00d80f7001a0b9c19d85b70112181434e40f7876e050c0b280f6820b0414042802500360d9408682e706760f9c2db80890c0a00b2086c3650dc611dc00683b70d82084c20b8401021a0e72082c0250a420412086c0dd005904160c0810503020d0c23b864a820b03741c9871f0ea103c61468670810b0d940788025010a0b7c0248145087a14d42a38105068617a43268339001a022c147814e820b007c22981f5020a0be2058c69508250216012836502ae10f408685330c1a03c404287270162052c3ac40b1886e10cc1f683f107e60cdc22d821103e502161b280f1040e052c0a48759010a0d8c1468208810b02c40428341051e00340d18261055e00b2103c36501e2081c1b1828d0ce20fc42198209811a0d02103c085016609f2078c3b50522084c12080f083db1c44010410d828206043718145003e043207bc11d01ed055e06d810906ca00940ab81e900421b8c2f48727010a10cc21e800d0296046c12183ec82af04240a281810bba04320a7c3b7048200b2086c72102ae041614b81050019042616684ec81af081c0c081450216055a061c3b50ab102fe1db85388137068c1304025804a16ca046c08d001901261af8728804b00941f28049013602fc08485790186014c2c4859503a210fc299860d029d030e2df80db04f615a40ea843f0a6e14cc29e862307e6183428a846308ba08440ae859501ae064c1058343045e1524061820882130f940248025017e04240868576833f1c8410c81e2829f116422e83f30422053a086c271071104261f280490136009406d80bf021210f4029809b04e214d429984cb0c1a116422e83f3042213e4086414f81361c840b182c1086a068c1f58291001904362c38593020207443908163021a061c2f584e0821309c421e853b0bde045c299860d08ba18ac08485330c1a18ac29e85150c46118c00c4109842205742c986b10126143c0108507029e042427d410f86860d7c229814503ea18ba05fc0db033e0f92012c3e50092026c01285b081370a34165825906ba0a72012c573091a10f406d83a507ca01241b28743064214d429d85470bde045c087809b08ae0f1415480bf004a139410b81c106e1026e29a854708b6026c029857f0b261a541b584de8137116c1f9853b0bde045c29a853d0a2a0d941048343055a151c13884530b5e0dac2ea849b01361242087c721021e0fcc22d821103c7066c0b1410f8e420d940f6810d0e52060c0a286c10ebd0436390835f021a043c0c181e284131934371842909c21d243a741ed86ca08240ca810d0dd6172c394410d86660d7a024c3e5009204342d3827103da10f42df81770a6614f4311860d0a2a118c22c845d069e059c00c4333828a0fbc19981f0858b0e1c1c280b909360b12086c04907ca09c408681ed0aee0e2621e853b0a6614f431184630bde183428a86f1096104361c4804907ca09c408685a5087a13e629d85330a7a188c2f7860d0a2a118c08b84b18c5600621e4c62b0d6211720e0c4b90d61043621e81c103a20e2402483e50a6a14cc29e86230a8e183428a80db08b20fcc1e4801d003e0a341658741053a10d41db8343021a157c22986550b0d0f26024838907920f92162c4f905890f26299860d0c5612c20e0c38900920f94138843f0a6e0fcc1fa80db038212c400e801f051a0b2c3a0829d086a0d0c19885330c1a117410885350a7a14542a386230792114c2af81f503de180e2c981fb0d6112c613884b08b9f1c840a4862e83830f9413880490712036c29b83f30b9e007400f828d0596)))) (q (q (ReplayFast.packedGroup 6 0xac400a8173022204da0bdc12107b60f4c38d802d02fa05ec08f420f844e1a2a104c5130a2213fc2a386910dea1a7a0c0c4ff03021682103c3ab0d6900f621b803c81df152410580ee8103020419f42038e42087411a41f382420f6c0f241ed873a0e6c167831c83d309ac29741e5875e13da052c5630ae6166c05285a083770c5400881ba83c703fc00086d3035e027c361416788b2059c22e41bb859e0f8c14041ad830a0f8c21341ab830a11dc3124055861a1122019c54705aa1a7c04f848f090212a401980550356174c2824033806617c2086c4950b5d00e62738039021903de2da80f7034504561eb811483471cec2d040ef81de008206ac34701a9041608282f4833303340c34197830a12fa0c3c37f01ee0e020c0c73b09160bca091c0f902460e8c1e0417b84ee108a0afc15f03c105a623e825b07de0a640b4842282eb08cc107823682e70604211416f833a1d120b6c47d07dd05ae11186a0821f048439b410d8c86139a055c5e708b1026e15c82b5029d0216031807387ae181a038c71f07dd018e039831300e610ec038807308e2018c0ca8201037a086410085d70466038c01d4063843201cc042802b004e018c087861f013601aa042c07308e202140cd85fb0c3e07143678706810b11c41f08085021a0052038c07100c20dcc1ba80ab0b09043e23a84d104320e3411b810f02d600b209dc015027505760bf8420815b05fc10f80ac827311cc33a411f82fa047c09c40f1834212aa072c6010a061852056c237046202b407240b188e605ba039c43b00e6066c10c80b101e2071c239844b089a040c1ef800d00ca0c6a087c19b0389035606a838682070ed437240ab88ea13440c98735038a0e34365802c80e716cc039858508e602ac030810f070219d408184330425043e0678712815701841bd837d08da088c37780ab0059042e27e85470a0a197408540ab82e61192039c5b300e305740b6837306ea00b423a817f043e016c11b406388ea043c071831702ea0f8400b807300e20194016806302fe087c0554085810a1b420bbc3a50b6105b60ae816d0b2105d618c844882db06940b6816082df0f7c225416188e605820b6c37b06fa00b40b1c22508d21c0a0a9c1530849058633a805282bb01842d9408588ee02120abc391071d016e1c8805a82ab033c222415183121d320a7c3b307a9050e16f8716828300c4053412382de1b5c1f8411588ea112a087c475021b0c5c22740a5839e133a042c185027204ec07685f9072a08e2030c0850c0d00ee01d80a500c1042e0c3842f0bda06f202cc059001904260c98027044204a40e2410581f2195a042c5b1010a1642060c2df02050216005808501820b7c31383e10206014a042c1050b22002c1ef808507c204242cd83a507c2042c2b985a10ac616140c481f9039e1472085c3df07c2005c071831700e201cc101806506b6018a084c10302da111c17382e50d9203b40064105801611cc005862707c21644029800b07c20f7c226819302060c6c21982e705ca19e410981930e6a048a081c52b03261abc21c8171076a06ea060c2df06ae134c184825d01820c0204dc2e70135030606087568017002c07bc46f08ce0dec1be802d0812197a073c1d10a150366198815081af0ed4148817a816f087c384408f806a015a005c00b0b69020e08a83ad0c520aac133405f8d6e1aa423c405b82fe10041c740258e42086c11a401b8a32132c35c8504803306b431c400b8b66123402f80190036002c01283e300b610f429a853d0a2a020c2d882df01b605d431585350a8e117405b81c10b21020e2a3845908ba059c047845908ba059c3158082816f164c07b8586811f02dc2df40838686151c05b860308a5016e005845d08b20fcc012821100b5017e246801b0016009421e853501b61174108845907e6151c08782df030a020c1468717053a0fbc0f2841b04610066005802507c6006402f848d0b0216342cf862b0205017e1f1858d0b3e18f42a585570c561174108808f0382167200cc02507c6167c00d800b00be160406b859d087a14d429985470c1a1a542ce862b08b20fdc21e84850031035e042819e81631c840b1405f85be0f8c06b835f00be021406d817480bf008406d805e8037006c2d9405b830a0f8c0428477046e08c407080dd01c6008416e801502aa0b24099811f0059006e005802507c6016c058801b01620e94073826501b2163c2c18103887a03de0c481f90a6a14cc2a384cb09461834332845d02c21ac426080a1012e06d407f80a681b30e94132824f0c8210f429a853309fa151c306845d01b20f1c2bf40e78b1a16642c0843d0a6a14cc2a3860d03fa0f22058c59f0b4e162421e85350a7614cc2a384f10c1a07f422c845d02ce123c29183f905560a94139401b87c602c421e85350a7614cc29e86230bde183428a86f10c56006c2d0860d0a8e13f41d2824f0c8203642af85868163021421e85330c1a02c422e40d983fa03fc24786b70932031e0d682f481630844041c72103c5016e02d800b004a0f8c041859f0b4e165421e85350a6614f42a3860d0a2a116422e821102ce085404781770b7e0b0c229408f810a023a041c05b034a002c1d2808304ca02c421e85350a6614f431185470c1a145422e80c70b4a07042c740c788ba151c2af849e8163002c05880248107) (q (ReplayFast.packedGroup 6 0x3a411c856b0a2e01fc0d582110472061407c813a80ff02cc1ed85bd0b8e081c2ec4077860e0e8203ac5e3001602742e484a30996151c0fc818908a612e404b82930b86077c0e98211047215aa01bc54703f2114c01a84a3073e18c407483250045002e01a854703f2114c005803700ea120426c84a9013a01b426581890a120eec0ec81b10a0a0bac0474075813a128c0fc8189034a076c0498351012e17040ef847701c608440ba40378016128c2a381f90312114c01b8351012e02f40ef85730422061405085ae806f07e401a84a30312120425783bb0a0a047c011800101d207740f0821500fd008e01a81f9092e131424084af09460624053803700fe008c05d813c8017002c03a8095023e151c0fc845309160ba426580770ac9025619080750a8e07e40058453006a13f404a83bf01ae0d34316856681af132c0fc856100ef074c28b8076812b0ba42a3809d001607e4229834301ae01d404a80b30642061401a80f9026a0474017856300ef151c0fc8453006a128c265818903a61a3c240849706aa12bc262847b01fe029c299807f0c1a18da03ac547013a002c0fc8453068600d407c85e3094606242a985c101d61a3434a8497098a01dc2bd83bb030a141409a811d01fe035c053802f00e901de0d2812b00a5002e01a8101013a04fc03b800b0af611dc06d413f80ee002c05e847701b615ca05ec4cb01cd01de1c184cb00ee039c04e80bd0aba047c0598564823f00d42a381f90286114a05ec0350a8e07e422984cb0312074c26a868f017a0d5203bc035013a128c0fc818901d616ec08f857b07b6171407f8207074a141416d80770986029a08fc101006903ae05980ea801711dc164811f0706002c04e8029006a1c7c0808425030a15ea005c29f006a02742a381f908a6002c0a082e9027e15940a1c34b017b02f4249413f8a8e07e422984cb0312074c347843f027e0d520a0c54703f2114c2658189043a074c26a868f087e168c09fc6b10645002e34d800a823f0b2423b83ff083d03ae080857a81b7061439a823701ba06ac0168015023d028623b85e0808b01a40164035899606240fc81b50a8e114c0508673013a011417580350d4a015c0e985b280eb120425785a905a60d0c03a832506aa01fc2dd8383016a0cec2a08186808b132c0c481f9036a151c22980a10a0a036c02285aa81b7062426581f9036a151c0fc84530142128c0c4851b0902125c25784a9098a050405383490a8e07f40fc845309460624175804b0a0a01fc05d839f0c6205f407540bd8a8e07e422984a3031202f406d413d894a0e7a06dc3bb0a0902f619282db01d2054204ec09d09460444234862707fa119410880cf073e04f41f782b702f5027604e85b4815f11940b584110331027604e84bd0179027605e84cb03f202bc23980db0ce6027433a8576813b073c04e40db81f204040ac8576815f151c0fc86950c1602f40578497090211cc26284a901b603e408081590ae9036e17484a3099607e40c48673036a05040e786750ae902be2a381f908a60d0c05e84cb0312076c16f80d7027e06d402183050602036c186825b08fa05a4230801d003e02bc0a18099057e1ba40a6816c827f151c0fc84530686035c05e82df0d2a182c251818901fe125c24084c5095e029c256802f00fe008c10a813f073d05f6011807e817b02f403181db075e0fec23983d70d6502f62a3817d022a02f20bec48b0cc902f60d185a70b7205f425184cb03f20624351851b074e0eec03b80a703ee02f20d1c189074a068c28241598da20f840c28311061a04ea098c34b0c3504be04681f0804b009401640b387b6002a057c099030e0ce2040c3a9031e1262020c75b016602bc04082910081049e0938651038d0136098812f009a056423f419f81ba080a0b1c0590379041628c84fd020a0f020aac1630d5d040e081835d033d040e0cd810305be199c256874b011a083c19f8541005a055414a414180ae00040a0414b875e066c333840f010e19c40a5809b053600b439f8680815b0f5c23980ad02d6189c32f82bf033109d623986a684e70d2c349426785aa0986127841c84670f6c280818504260ec433f421387b6084a118c477083d072e11081ca80670d24019415d88ee1cc4363873102ba00b2062c315074100fe0c9849c801311dc1058233046203840c18020800f00240628006801300fc062800884bb18ac1fa865284870f440e24241849e10ac36f80ff0cb108f621e861903f908e607184770c4105be1de82ee82c7064c0b7843907620162065c0cb00d504462358163022108d607f801b0a3508be1a9804f088502e61b580b9070d034e1b580d2806713f40198690843f087c11082b3005908960c6804b0365006e215842f003505a6200816883d707ac0d0420f8336083a048c5cd02c9021e1708090801b021c006409185c60032017c02f001900260048090800f001c048406b800e01aa10ec5610d3e15920d0c1a10505086e02e863a842f09d41af421382420f4a106c3af0806102c0678531030d019e016806704421a820bec5b905aa169a052c0a50b090106020800c82f700b40c384090be901a6034800c82e7038c23b8238815b009c056413782fe1cf2088c46706ee044201dc03b037904461bc802c80cb04841ed8683041a032c1e887310e5a0ecc1e9806502f6) (ReplayFast.packedGroup 6 0x30200dc01b087a14d40368033014b0fec052807f821e01ac1368165029e01fa052c3fb075e0f6429781e504d204940b2807f818a1792028c0330a69013624784410a6a132c27e80510da61adc17a80ed0275006e02a81f3026a01fc21e85350a76132c2438585003615c42b081e70b32003c026401b826a10f429a801b014901fe1fd807e827b06141ed864882771744117818b031a153a00dc5730202006a09cc0dd044208da093c735024d04d61cc857281570b542d0404b809602ac0d9413385b20b5c29d85ef0a6a146424780fd09d61adc2fe8082818f06342a780c70781022e04580db01d104be06d802c800b062c0024093876a024a094c0cb01d60236046808b0e3d01ce06580ea804701cc0478022806b021c01a808f823a023a091c125011d047e06880ae823704cc09a83e30029045e395832b00b1045621a83b7076a058a089c4370656021a046c06b017e0232035c0cd00d5003620783af017e0fac06880cd01960a6c01687210019043e1d7840d021d044606880d9015d043e06883ea821b01540e985628217035406b802082130a0415e823e820b0b2406c839c82070d9c02140c9815e032407540ff8002164207cc3b3024a090a078c18b03c503b6216816e81d70cfc2d640e9867616b2046c08d0b59039e1ae85ac8117022c2d640e5851216b206dc3750b5903661b985ac81af0d6c2d640d586b216b2069c3570b59034614785ac819f0a1c2d640cd852216b2065c28d0b5903163ad85ac81870b7c2d640838006020a032c16500c902f61ec80bc81230f7404840b1880a07a204bc731012d02be19c85ac815b0cf42d6409d868216b204bc3db04261544122843500c9001e00381ec80e7001c18f4055800e16ca027c00707c9012623780b0801b068400640418292089c0a3402785e20bcc027854e800f001c013807308e619d40244007804e19b405784bd008201cc2398675034a015400385910b5a02b42da8097085616c42d7810d0966030c2b9409780e616c4057802700e602b42da85ad0cda12f4020805504ea11cc33a81a5000e16442d7810d096605dc021809d0a3e10c404b818f0322023c247811308f2098c31440ad815e09d423986750c0e12f405640c384ca010c28f8117018615142a6860d0a2a117406a86b08187001c2c884b90382124422e85d50ab6145406940b18446100a013c0270b4202c41c180c30b6a1be436286770159030e22a80b10706001c0b08590816316bc01384bd0b41015602a80b1004e166202ac0550b35025e0c984e7012e05c205cc3b50e29001e05781030172066c09c8473000d02e60a580af804e1682055c42b077a18e202fc1050102093402f4005831a0012051c16700c502261008195037901ae1da83ea806f01a401f4023810e1874035401781c60c2c01b8663041602240118016812b1a142864085874a0974209407f87b20b3c118406b810e0252031c53d0a2a00e41a784e28087144c2a585570a5900e629e85150a66183405c4031859a0b2439a8008804f009c021803108e217ec33a811505d202bc0c980610c0201fc01c4027804e00ac021803108e217ec33a82e9032603940358038806302142d682d5008611c433a806300620ba4052408585d20212031c447008500c61898042800f086401881c7038a0814003811b041e04a2021c04300c6028c055845f041902ae021846d0086100c03140a38c4e010a031c04308d219dc0518626808716bc2da82e9069a181c09c83d700c616b41b3804300a602aa021c5af0b6a0ba430383d700c616b41b382d5027211cc1a6819304120e1c068813700860184377821108ba155c2aa84ff0772042a021c2e90c0e0f5c03185ad0cb618ec0fa80430d3e06042a540ab85d2164404285ad05aa11cc01881f50d3e02ac2a2860d094211740b38327065202ec15384e2801b00340f740c18ba60f0203cc25107810186076812880830d9431385b5008201cc22a85ff06ca0182020c4550bfe0d94042847300aa0102025c04b0bb5012606080628083010416f804901e21c7c0a280c303d60fbc097807902a50246048810e8167074405940bd84d60b1c14040b382021842057c471022a12f42fd86e0814f1d4416482cd033e00b2018c61f043200c419740a38456044411180ae814300ac0138186813b120c16880d48133033c15d408f833a023a04bc05902121c0204ac059060100d621b80348083010416f8291076a085c04c40418116010417e81a1045214fa020c1a105be033c06680d90132022c0f7853f051a046c020802081270a2c1f5408f8392032c0e2407f8c021bbc2fd80ca80470c3c137872b086e0174011407b81c6031203ac731079d00de1b084f4806b1bec08380868063028c003402384aa0c0a005c3050492048a000c4cb013a178c00585c90002039c2be4001806201d42f1800b006a128c2a381f90312170c3058481077612bc282803700460004074815e8063178c005818500ea02742e480350946062423b803103a615ac11c873504220acc1cf8631016603a42de807b00fd00c62f1800b03f200d404e84cb031206c4047803108ee061403a80ff00fe024c2b5821f0471024e0c4809d0bc600d4005807501fe132c0fc81b1011e00c403f80f903560614036813a811f132c0fc818900ea178c005809d006a128c0ef81510422))) (q (ReplayFast.packedGroup 6 0x17bc30680030092164402b81d5009615e2001c5af004610f4299860d000a188c00180cb0002007c0c986790e3e024c07a802b005d000e00180cd01a200be000873500ce00fc1508418800700040c986790e3e0db4000820b0006032402380af03861bbc0508060804716bc2da805b004610f4017801f019600040c980b7006a0ffc07a402f807a010c0174035811e02e401a4043819a034401ac001032602dc0478045007d00be299860d0c4600d4001c00306860d8c054802f008500d6000804701d61b3c30a40238002064c07780e7004600040c980ef01ce00d40c28259060a018c0dc811b023a017c02c4063800200d40c980ef01ce0964182811700bf0394064405b800604ac00a806d03ae135c21e85350a8e164425c849080af18dc2a384b9013215a2024c57703aa159a007c5bf001e170a01cc155000100762c682670b1d005602d801d002a02ac2d082610b35005600a801d00ae017c00a804900b60f0c21f85af007216d202fc001032615241fd8477002e00c4091840709b61d740a6802100b20a2c1f7405b814a005202bc3fb046500f600080c5020e00f2002c0c30009014e1ec815c806f11dc06e80db000d007600a800107b2064c07c83af079a02c403a8269006d00562f180148033000423b801d01c2035c00481050e690036001800c802b16c400a85b48017000406180d302221cd40c980090002030c07380cb0192002c0df40158b22005421f85350a8e14ec2f785330c1a012c2d78011030a16841c58573000214cc1d28535091e04cc02f4015887e14d400a85330c1a14ec2f7804b018616bc06980470002030c0698111002200240bf80cb005a036c00c404784221cd422e8365023d0106001869f01be1a42013c2d506921a440408047004d0046000803108ee04e438f8424801b0d1408140058002064c256852500b21d72001c1a50003178c02a85850002000c31f847701f6061409c80ff04321c7c002400180aa161400885b5087a14d4000843d0b22003402085ae809f003c026c1fb0696114a025c547097218dc0424039868a14f428a85330c1a0d9c22c816700720d3c29340418a6618341b383450095009610c85de8007000c02a400d8186003200cc0c301a602ba002c4770049000e2f180050b0a16d421f85350002151c299860d0a7617bc00180110de216bc34a808506d614cc306845d00c60d1406180190b2100be1b2809c80330234299860d00c60d0c0398334801b023419a80e70251000e2f185b5000a000c0c28477002210fc29a80190186034c2c28001001a164200cc3a5087e14d42a385330c1a14ec2f7825d002a16141398413016a1c7c00c40258ea2029c16685ce8033061423b85910082029a00ac43f0a66183429d85ef001e07ec098400f874a097420986b10d990036045808d0e3e03a4075815701b2032c0124005801a16c2001c5b50b0a00340088573087e14d429d84870a66183428c8003074a17bc12e84770002151c174810101e61644002804f0b36092c00780d30029003e0808273091e124427984c7050a003c26640058a32040430482490a8e13741748271000a09cc042848f09260dbc27584e908ba020c11d80bb05b60cb200ac08b011a1c7c074842101b2097a002c0d301860c1c17f40038002146417485790b2a04040ad80030186034c04580150e3e167c12581b70922124c26384a7000a02fc0358179016600bc2a18056802b11dc06180d301161b6403b80d900b600b2006c5e3002a0064029804d07f600342c84019809a0044069801907f601fa026c1f3009a16d2007c43f0a6a14642a38273090212bc24984dd099601bc080824b001e001407880b3035e0b6c228807c800710fc29a854704e6125c264849309d212ec299860d0a76121c2658519000501362c283c300220ba421f85350a7614cc28c85470996121c3068273092e124c25d84c909d215cc001c10102b605e40968119000603c41d4854300f1012e0518616802b019400a401987b20c1c03d85f300261cc405e825f084d004602a85a10022012c026809101f6006400ac13d002a04840e580968123178c2c3858b0b020d34127843d0a6a14ec299853d007213f42a385ef0c1a145417b8453069e027c0ff841300a607cc2c4404b8022013402585e30b0e162c2c0834d0882093c36a85350a7614cc29e80390c3610ac16c82d709fa17bc30685150c820bdc1a7809f082603f42c481f30ad901362d085e3002201342c280fb00ca03042e185c701220e9407b827881830134008858501f601942d7834d0b6210f411e853b0a6600e42f7860d01331bf42094091869a06a40d384890cd5019604883b100c901362d085850097110429a84cb009a012c060844080970ea41d3804a809b110429a842f085a0132008c01100a9013628c84fd0a8e08d428281fd018d004600885a08037023419740118036161400880198b620e9421e823d0a6a006428d82410b3500462c2804d0132006c008409981f614a40dd8197013208e2060c535046a0062008c43f0a6a08d40608011074a0062008c315059e15e41f18011021206b2026c5850036043421e8535047a08d400c842b085a0e942f8804d0ad1006611e848f0d6e09e40c6854f00321b7a028c0510879006e02a801b0b41030608086ad0a6a14642a384cb046a07f4112848f0a9e) (q (ReplayFast.packedGroup 4 0x2c01285970025000600085a1000e000c0ed843d001214d2000c003000a00340058185001e00540008019002e095c1458093048e19f41978011012900060898000803304540004017822e000200ac0890001004e32d8000801f03bc000400d832a0002005c2010001002627e85470081001e00080030402006a002c0010006073410085a100da014400d40038bc600140018015000e07cc00681230026002421e85350a6613f4052800b003a07540138570801300040298029044200fc004806904a609a413f400d800a001c036800b005d001e2da800303e600540038049087a003c0524007800a000c036843d0a6a188c0528033001a1692002c00303e6001409180870071001600081f30326049c33c805d04361d742cb809b00e1000e0018005002a007c00380230b61000e0008003000e01b400b800b80a21682003c003087a14d428c800b002200040178019032611dc0bf81830056042c0108007006e08b401680cf007602b2017c001006211dc071813700560e7406a810b0416060c0b9402b81b204ba011c591087a14d429d85330a8e17bc306804e803f15f40ea856a800b06140088003800a000a007c6230019001621e85350a7614cc31185ef0c1a001400685b4800b151c2c9804d001d000e2da8023002a10f429a853b0a66) (ReplayFast.packedGroup 0 0x2a80010006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438119 : (runProg 5 (evenMask 217) (s2438119,get4 s2438119 0) p2438119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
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
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h43 h44 h52 h54 h58 h59 h61 h64 h91 h92 h96 h107 h114 h122 h123 h125 h126
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u50 := (R (R (R Z4125 u43 43) u107 107) u114 114)
  have u62 := (R (R (R Z4130 u43 43) u107 107) u126 126)
  have u53 := (R u62 (R u54 (R u50 Z2758 50) 54) 62)
  have u56 := (R u62 (R u54 (R u50 Z2764 50) 54) 62)
  have u38 := (R u62 (R u54 (R u50 Z2770 50) 54) 62)
  have u22 := (R u62 (R u54 (R u50 Z2771 50) 54) 62)
  have u117 := (R (R (R Z4127 u43 43) u53 53) u107 107)
  have u120 := (R (R (R Z4128 u43 43) u56 56) u107 107)
  have good : Claims4 f s2438119 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u96 Z1508 96),(R u120 (R u117 Z2836 117) 120),(R u1 Z15 1)⟩,⟨Z610,Z1850,Z3321,Z610⟩,⟨(R u50 Z860 50),(R Z2166 u122 122),Z3712,(R u50 Z860 50)⟩,⟨(R u120 Z1202 120),(R Z2433 u107 107),Z4051,(R u120 Z1202 120)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u96 (R u91 Z1566 91) 96),(R u120 (R Z2907 u118 118) 120),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u6 Z651 6),(R u7 Z1962 7),Z3386,(R u6 Z651 6)⟩,⟨(R u91 Z933 91),Z2276,Z3789,(R u91 Z933 91)⟩,⟨(R u121 Z1260 121),Z2487,(R (R Z4113 u43 43) u107 107),(R u121 Z1260 121)⟩⟩,⟨⟨Z417,(R u65 Z1673 65),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z417⟩,⟨(R u71 Z714 71),Z2005,Z3519,(R u71 Z714 71)⟩,⟨(R u117 Z1034 117),(R Z2328 u125 125),Z3866,(R u117 Z1034 117)⟩,⟨(R Z1320 u122 122),(R (R (R u50 Z2565 50) u52 52) u58 58),Z4144,(R Z1320 u122 122)⟩⟩,⟨⟨(R Z469 u66 66),(R (R Z1745 u66 66) u114 114),Z3257,(R Z469 u66 66)⟩,⟨(R u96 Z781 96),(R u121 Z2098 121),Z3602,(R u96 Z781 96)⟩,⟨(R u7 Z1126 7),Z2366,Z4021,(R u7 Z1126 7)⟩,⟨(R Z1453 u61 61),(R u120 Z2691 120),(R Z1453 u61 61),(R Z1453 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1513,(R u120 Z2841 120),(R u65 Z32 65)⟩,⟨Z619,Z1883,Z3337,Z619⟩,⟨Z876,Z2261,Z3749,Z876⟩,⟨(R u57 Z1223 57),(R (R Z2460 u44 44) u64 64),Z4057,(R u57 Z1223 57)⟩⟩,⟨⟨(R u71 Z312 71),(R u91 Z1572 91),(R u120 (R Z2911 u118 118) 120),(R u71 Z312 71)⟩,⟨(R u70 Z668 70),(R u7 Z1976 7),Z3417,(R u70 Z668 70)⟩,⟨(R Z947 u67 67),(R Z2299 u61 61),Z3830,(R Z947 u67 67)⟩,⟨Z1272,(R u57 (R u50 Z2497 50) 57),Z4120,Z1272⟩⟩,⟨⟨Z428,Z1693,(R (R Z3099 u122 122) u123 123),Z428⟩,⟨(R u71 Z727 71),(R u120 Z2045 120),Z3550,(R u71 Z727 71)⟩,⟨(R u117 Z1045 117),(R u62 Z2335 62),Z3875,(R u117 Z1045 117)⟩,⟨(R (R (R u91 Z1372 91) u92 92) u123 123),(R (R Z2618 u52 52) u59 59),Z4166,(R (R (R u91 Z1372 91) u92 92) u123 123)⟩⟩,⟨⟨(R u91 Z512 91),Z1775,(R u120 Z3295 120),(R u91 Z512 91)⟩,⟨(R u1 Z798 1),Z2117,Z3635,(R u1 Z798 1)⟩,⟨(R u71 Z1139 71),Z2390,Z4026,(R u71 Z1139 71)⟩,⟨Z1468,(R u117 Z2745 117),Z1468,Z1468⟩⟩⟩,⟨⟨⟨Z187,Z1534,(R u117 Z2846 117),Z187⟩,⟨(R Z628 u69 69),(R u117 Z1895 117),Z3373,(R Z628 u69 69)⟩,⟨(R (R Z896 u66 66) u114 114),Z2265,Z3759,(R (R Z896 u66 66) u114 114)⟩,⟨(R u57 Z1235 57),Z2471,(R (R Z4080 u43 43) u107 107),(R u57 Z1235 57)⟩⟩,⟨⟨(R u1 Z373 1),(R u96 (R Z1635 u92 92) 96),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u1 Z373 1)⟩,⟨(R u70 Z677 70),(R u71 Z1991 71),Z3469,(R u70 Z677 70)⟩,⟨(R Z977 u52 52),Z2306,Z3854,(R Z977 u52 52)⟩,⟨(R Z1292 u58 58),(R u121 Z2528 121),(R (R Z4126 u43 43) u107 107),(R Z1292 u58 58)⟩⟩,⟨⟨Z437,(R (R Z1715 u2 2) u38 38),(R u62 (R u54 Z3178 54) 62),Z437⟩,⟨Z739,(R Z2059 u72 72),Z3569,Z739⟩,⟨(R u70 Z1091 70),(R u62 Z2345 62),Z3880,(R u70 Z1091 70)⟩,⟨Z1390,(R Z2644 u123 123),Z1390,Z1390⟩⟩,⟨⟨(R Z578 u92 92),Z1799,(R u120 Z3307 120),(R Z578 u92 92)⟩,⟨(R u65 Z828 65),(R (R Z2138 u44 44) u58 58),Z3656,(R u65 Z828 65)⟩,⟨(R u71 Z1153 71),(R Z2404 u43 43),Z4037,(R u71 Z1153 71)⟩,⟨(R Z1479 u125 125),(R (R (R u117 Z2751 117) u118 118) u125 125),(R Z1479 u125 125),(R Z1479 u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8) u22 22) u38 38),(R u96 (R u91 Z1561 91) 96),(R u120 Z2892 120),(R (R (R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8) u22 22) u38 38)⟩,⟨(R u6 Z644 6),(R u70 Z1944 70),Z3380,(R u6 Z644 6)⟩,⟨(R (R Z924 u3 3) u27 27),Z2269,Z3776,(R (R Z924 u3 3) u27 27)⟩,⟨(R u121 Z1252 121),Z2483,Z4102,(R u121 Z1252 121)⟩⟩,⟨⟨(R u65 Z396 65),(R u96 (R Z1639 u92 92) 96),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u65 Z396 65)⟩,⟨(R u7 Z695 7),(R u71 Z2000 71),Z3500,(R u7 Z695 7)⟩,⟨(R Z1002 u92 92),(R Z2323 u125 125),Z3861,(R Z1002 u92 92)⟩,⟨Z1312,(R u54 (R u50 Z2547 50) 54),Z4134,Z1312⟩⟩,⟨⟨Z457,Z1730,(R (R (R Z3232 u59 59) u61 61) u64 64),Z457⟩,⟨Z769,(R u57 Z2074 57),Z3585,Z769⟩,⟨(R u7 Z1116 7),Z2357,Z3884,(R u7 Z1116 7)⟩,⟨(R (R Z1400 u27 27) u32 32),(R u120 Z2679 120),(R (R Z1400 u27 27) u32 32),(R (R Z1400 u27 27) u32 32)⟩⟩,⟨⟨Z596,Z1837,Z3317,Z596⟩,⟨Z845,Z2154,Z3689,Z845⟩,⟨(R (R (R (R Z1187 u8 8) u22 22) u32 32) u56 56),Z2418,Z4042,(R (R (R (R Z1187 u8 8) u22 22) u32 32) u56 56)⟩,⟨(R u62 Z1488 62),(R (R Z2829 u53 53) u56 56),(R u62 Z1488 62),(R u62 Z1488 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u96 Z1509 96),(R u120 Z2837 120),(R u1 Z17 1)⟩,⟨Z613,Z1851,Z3328,Z613⟩,⟨(R (R Z866 u2 2) u22 22),(R Z2167 u122 122),Z3713,(R (R Z866 u2 2) u22 22)⟩,⟨(R u120 (R u96 Z1204 96) 120),Z2435,Z4052,(R u120 (R u96 Z1204 96) 120)⟩⟩,⟨⟨(R u7 Z295 7),(R u96 (R u91 Z1567 91) 96),(R u120 (R Z2908 u118 118) 120),(R u7 Z295 7)⟩,⟨(R u70 Z661 70),(R u7 Z1967 7),Z3388,(R u70 Z661 70)⟩,⟨(R u91 Z935 91),Z2280,Z3818,(R u91 Z935 91)⟩,⟨(R u121 Z1261 121),Z2488,Z4114,(R u121 Z1261 121)⟩⟩,⟨⟨Z421,(R u65 Z1676 65),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z421⟩,⟨(R u71 Z721 71),Z2016,Z3521,(R u71 Z721 71)⟩,⟨(R u117 Z1037 117),Z2329,Z3868,(R u117 Z1037 117)⟩,⟨(R (R Z1321 u92 92) u122 122),Z2594,Z4146,(R (R Z1321 u92 92) u122 122)⟩⟩,⟨⟨(R Z472 u66 66),Z1749,(R (R Z3258 u123 123) u125 125),(R Z472 u66 66)⟩,⟨(R u96 Z784 96),(R u121 Z2100 121),Z3610,(R u96 Z784 96)⟩,⟨(R u7 Z1127 7),(R Z2381 u126 126),(R (R Z4022 u43 43) u107 107),(R u7 Z1127 7)⟩,⟨Z1455,(R u120 Z2692 120),Z1455,Z1455⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u96 Z1518 96),(R u117 Z2843 117),(R u65 Z33 65)⟩,⟨Z622,(R u117 Z1884 117),Z3339,Z622⟩,⟨Z882,Z2262,Z3756,Z882⟩,⟨(R u57 Z1225 57),(R (R Z2461 u44 44) u64 64),Z4062,(R u57 Z1225 57)⟩⟩,⟨⟨(R u71 Z313 71),(R u91 Z1578 91),(R u57 Z2926 57),(R u71 Z313 71)⟩,⟨(R u70 Z670 70),(R u7 Z1977 7),Z3433,(R u70 Z670 70)⟩,⟨Z951,(R Z2301 u61 61),Z3833,Z951⟩,⟨Z1275,(R u57 Z2502 57),Z4122,Z1275⟩⟩,⟨⟨Z431,(R u50 Z1696 50),(R (R (R Z3100 u92 92) u122 122) u123 123),Z431⟩,⟨(R u71 Z729 71),(R u120 Z2049 120),Z3564,(R u71 Z729 71)⟩,⟨(R u117 Z1048 117),(R u62 Z2339 62),Z3876,(R u117 Z1048 117)⟩,⟨(R (R (R u91 Z1373 91) u92 92) u123 123),Z2624,(R (R (R u91 Z1373 91) u92 92) u123 123),(R (R (R u91 Z1373 91) u92 92) u123 123)⟩⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z1778,Z3296,(R (R Z522 u67 67) u107 107)⟩,⟨(R u1 Z811 1),Z2124,Z3642,(R u1 Z811 1)⟩,⟨(R u71 Z1142 71),Z2392,Z4031,(R u71 Z1142 71)⟩,⟨Z1471,(R (R (R u117 Z2747 117) u118 118) u125 125),Z1471,Z1471⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1549,(R u117 Z2847 117),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z633,(R u70 Z1935 70),Z3375,Z633⟩,⟨Z898,Z2266,Z3760,Z898⟩,⟨(R u121 (R u91 Z1246 91) 121),Z2476,Z4082,(R u121 (R u91 Z1246 91) 121)⟩⟩,⟨⟨(R u1 Z376 1),(R u96 (R Z1636 u92 92) 96),(R u121 Z2942 121),(R u1 Z376 1)⟩,⟨(R u70 Z679 70),(R u71 Z1994 71),Z3472,(R u70 Z679 70)⟩,⟨(R Z998 u92 92),Z2311,Z3858,(R Z998 u92 92)⟩,⟨(R Z1293 u58 58),(R u121 Z2529 121),(R (R Z4129 u43 43) u107 107),(R Z1293 u58 58)⟩⟩,⟨⟨Z440,Z1720,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),Z440⟩,⟨Z746,Z2064,Z3570,Z746⟩,⟨(R u70 Z1097 70),(R u62 Z2348 62),Z3881,(R u70 Z1097 70)⟩,⟨Z1391,(R Z2645 u123 123),Z1391,Z1391⟩⟩,⟨⟨(R Z579 u92 92),(R (R Z1820 u44 44) u52 52),(R u120 (R u96 Z3308 96) 120),(R Z579 u92 92)⟩,⟨(R u65 Z830 65),(R (R Z2140 u44 44) u58 58),Z3661,(R u65 Z830 65)⟩,⟨(R u71 Z1155 71),Z2410,(R (R Z4038 u43 43) u107 107),(R u71 Z1155 71)⟩,⟨(R Z1480 u125 125),Z2806,(R Z1480 u125 125),(R Z1480 u125 125)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u96 Z1562 96),(R u120 Z2902 120),(R u70 Z277 70)⟩,⟨(R u6 Z647 6),(R u70 Z1949 70),Z3382,(R u6 Z647 6)⟩,⟨Z925,(R Z2271 u107 107),Z3778,Z925⟩,⟨(R u121 (R u91 Z1255 91) 121),Z2484,(R (R Z4103 u43 43) u107 107),(R u121 (R u91 Z1255 91) 121)⟩⟩,⟨⟨(R u65 Z399 65),(R u1 Z1647 1),Z3052,(R u65 Z399 65)⟩,⟨(R u7 Z700 7),(R u71 Z2002 71),Z3505,(R u7 Z700 7)⟩,⟨(R Z1003 u92 92),(R Z2325 u125 125),Z3862,(R Z1003 u92 92)⟩,⟨(R (R Z1317 u92 92) u122 122),(R u54 (R u50 Z2548 50) 54),Z4137,(R (R Z1317 u92 92) u122 122)⟩⟩,⟨⟨Z459,(R (R Z1742 u66 66) u114 114),(R (R (R Z3233 u59 59) u61 61) u64 64),Z459⟩,⟨(R u96 Z771 96),(R u57 Z2081 57),Z3589,(R u96 Z771 96)⟩,⟨(R u7 Z1118 7),Z2359,Z3885,(R u7 Z1118 7)⟩,⟨Z1428,(R u120 Z2680 120),Z1428,Z1428⟩⟩,⟨⟨Z599,Z1839,Z3318,Z599⟩,⟨Z847,Z2158,Z3696,Z847⟩,⟨(R u96 Z1194 96),Z2422,Z4045,(R u96 Z1194 96)⟩,⟨(R u62 Z1491 62),(R u120 (R u117 Z2833 117) 120),(R u62 Z1491 62),(R u62 Z1491 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u96 Z1510 96),(R u120 Z2838 120),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z616,(R (R (R Z1875 u5 5) u38 38) u53 53),Z3333,Z616⟩,⟨Z872,(R Z2168 u122 122),Z3733,Z872⟩,⟨(R u120 (R u96 Z1207 96) 120),(R (R Z2456 u44 44) u64 64),(R (R Z4053 u43 43) u107 107),(R u120 (R u96 Z1207 96) 120)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u96 Z1569 96),(R u120 (R Z2909 u118 118) 120),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u70 Z664 70),(R u7 Z1968 7),Z3390,(R u70 Z664 70)⟩,⟨(R u91 Z939 91),Z2283,Z3823,(R u91 Z939 91)⟩,⟨Z1269,(R u57 (R u50 Z2490 50) 57),Z4115,Z1269⟩⟩,⟨⟨Z424,(R u65 Z1682 65),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z424⟩,⟨(R u71 Z723 71),(R (R (R Z2034 u8 8) u38 38) u56 56),Z3524,(R u71 Z723 71)⟩,⟨(R u117 Z1039 117),(R u62 Z2332 62),Z3873,(R u117 Z1039 117)⟩,⟨(R (R (R u91 Z1370 91) u92 92) u123 123),(R (R Z2615 u52 52) u59 59),Z4155,(R (R (R u91 Z1370 91) u92 92) u123 123)⟩⟩,⟨⟨(R u91 Z503 91),Z1752,(R (R Z3259 u123 123) u125 125),(R u91 Z503 91)⟩,⟨(R Z787 u72 72),(R u121 Z2107 121),Z3611,(R Z787 u72 72)⟩,⟨(R u7 Z1129 7),Z2382,Z4023,(R u7 Z1129 7)⟩,⟨Z1462,(R Z2697 u114 114),Z1462,Z1462⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u96 Z1519 96),(R u117 Z2844 117),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z625,(R u117 Z1886 117),Z3341,Z625⟩,⟨(R (R Z894 u66 66) u114 114),Z2263,Z3757,(R (R Z894 u66 66) u114 114)⟩,⟨(R u57 Z1226 57),Z2468,Z4078,(R u57 Z1226 57)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u96 Z1627 96),(R u57 Z2927 57),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u70 Z673 70),(R u7 Z1978 7),Z3441,(R u70 Z673 70)⟩,⟨(R Z973 u52 52),(R Z2302 u61 61),Z3835,(R Z973 u52 52)⟩,⟨Z1277,(R u57 Z2503 57),(R (R Z4123 u43 43) u107 107),Z1277⟩⟩,⟨⟨Z433,(R u50 Z1701 50),(R (R (R Z3101 u92 92) u122 122) u123 123),Z433⟩,⟨(R u71 Z730 71),(R u120 Z2051 120),Z3566,(R u71 Z730 71)⟩,⟨(R Z1051 u69 69),(R u62 Z2341 62),Z3878,(R Z1051 u69 69)⟩,⟨(R (R u91 Z1374 91) u123 123),(R Z2641 u123 123),(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩⟩,⟨⟨Z527,(R (R Z1794 u67 67) u107 107),(R u96 Z3297 96),Z527⟩,⟨(R u65 Z821 65),Z2126,Z3644,(R u65 Z821 65)⟩,⟨(R u71 Z1150 71),Z2396,Z4032,(R u71 Z1150 71)⟩,⟨(R Z1476 u125 125),(R (R (R u117 Z2748 117) u118 118) u125 125),(R Z1476 u125 125),(R Z1476 u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1550,(R u120 Z2890 120),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u6 Z638 6),(R u70 Z1938 70),Z3376,(R u6 Z638 6)⟩,⟨Z902,Z2267,Z3762,Z902⟩,⟨(R u121 Z1249 121),Z2479,Z4084,(R u121 Z1249 121)⟩⟩,⟨⟨(R u1 Z377 1),(R u96 Z1637 96),(R u121 Z2943 121),(R u1 Z377 1)⟩,⟨Z686,(R u71 Z1997 71),Z3488,Z686⟩,⟨(R Z999 u92 92),Z2317,Z3859,(R Z999 u92 92)⟩,⟨(R Z1294 u58 58),(R u121 (R u117 Z2531 117) 121),(R (R Z4131 u43 43) u107 107),(R Z1294 u58 58)⟩⟩,⟨⟨(R Z442 u2 2),Z1721,Z3211,(R Z442 u2 2)⟩,⟨Z752,(R u57 Z2070 57),Z3581,Z752⟩,⟨(R u70 Z1100 70),(R Z2351 u38 38),Z3882,(R u70 Z1100 70)⟩,⟨Z1395,(R Z2646 u123 123),Z1395,Z1395⟩⟩,⟨⟨Z580,Z1828,(R u96 Z3309 96),Z580⟩,⟨(R u65 Z837 65),(R (R Z2141 u44 44) u58 58),Z3666,(R u65 Z837 65)⟩,⟨(R u71 Z1156 71),Z2412,Z4039,(R u71 Z1156 71)⟩,⟨Z1481,Z2823,Z1481,Z1481⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u96 Z1563 96),(R u120 Z2903 120),(R u70 Z278 70)⟩,⟨(R u6 Z648 6),(R Z1952 u118 118),Z3384,(R u6 Z648 6)⟩,⟨(R u91 Z926 91),(R Z2273 u107 107),Z3780,(R u91 Z926 91)⟩,⟨(R u121 (R u91 Z1257 91) 121),Z2485,Z4105,(R u121 (R u91 Z1257 91) 121)⟩⟩,⟨⟨(R u65 Z403 65),(R u1 Z1659 1),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u65 Z403 65)⟩,⟨(R u7 Z701 7),(R u71 Z2003 71),Z3512,(R u7 Z701 7)⟩,⟨Z1004,(R Z2326 u125 125),Z3863,Z1004⟩,⟨(R (R Z1318 u92 92) u122 122),(R u50 Z2551 50),Z4139,(R (R Z1318 u92 92) u122 122)⟩⟩,⟨⟨Z463,(R (R Z1743 u66 66) u114 114),(R (R (R Z3234 u59 59) u61 61) u64 64),Z463⟩,⟨(R u96 Z775 96),(R u57 Z2083 57),Z3591,(R u96 Z775 96)⟩,⟨(R u7 Z1120 7),Z2360,Z4015,(R u7 Z1120 7)⟩,⟨(R Z1450 u61 61),Z2683,(R Z1450 u61 61),(R Z1450 u61 61)⟩⟩,⟨⟨(R Z601 u5 5),Z1842,Z3319,(R Z601 u5 5)⟩,⟨(R u50 Z849 50),Z2161,Z3708,(R u50 Z849 50)⟩,⟨(R u120 Z1196 120),Z2424,Z4047,(R u120 Z1196 120)⟩,⟨(R u62 Z1500 62),(R u120 (R u117 Z2834 117) 120),(R u62 Z1500 62),(R u62 Z1500 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1512,(R u120 Z2839 120),(R u65 Z31 65)⟩,⟨Z618,Z1880,Z3335,Z618⟩,⟨Z873,Z2260,Z3735,Z873⟩,⟨Z1216,(R (R Z2458 u44 44) u64 64),Z4055,Z1216⟩⟩,⟨⟨(R u71 Z311 71),(R u91 Z1571 91),(R u120 Z2910 120),(R u71 Z311 71)⟩,⟨(R u70 Z667 70),(R u7 Z1974 7),Z3415,(R u70 Z667 70)⟩,⟨(R u91 Z942 91),(R Z2297 u61 61),Z3824,(R u91 Z942 91)⟩,⟨Z1270,(R u57 (R u50 Z2496 50) 57),Z4117,Z1270⟩⟩,⟨⟨Z425,Z1687,Z3095,Z425⟩,⟨(R u71 Z726 71),(R u120 Z2043 120),Z3546,(R u71 Z726 71)⟩,⟨(R u117 Z1043 117),Z2333,Z3874,(R u117 Z1043 117)⟩,⟨(R (R (R u91 Z1371 91) u92 92) u123 123),(R (R Z2616 u52 52) u59 59),Z4157,(R (R (R u91 Z1371 91) u92 92) u123 123)⟩⟩,⟨⟨(R u91 Z506 91),(R (R Z1768 u3 3) u43 43),(R (R Z3260 u123 123) u125 125),(R u91 Z506 91)⟩,⟨Z792,(R u121 Z2109 121),Z3613,Z792⟩,⟨(R u7 Z1130 7),Z2385,Z4024,(R u7 Z1130 7)⟩,⟨Z1465,(R u117 Z2742 117),Z1465,Z1465⟩⟩⟩,⟨⟨⟨Z161,(R Z1532 u126 126),(R u117 Z2845 117),Z161⟩,⟨(R Z627 u69 69),(R u117 Z1892 117),Z3372,(R Z627 u69 69)⟩,⟨(R (R Z895 u66 66) u114 114),Z2264,Z3758,(R (R Z895 u66 66) u114 114)⟩,⟨(R u57 Z1234 57),Z2470,Z4079,(R u57 Z1234 57)⟩⟩,⟨⟨Z368,(R u96 (R Z1634 u92 92) 96),(R u57 Z2928 57),Z368⟩,⟨(R u70 Z676 70),(R u71 Z1988 71),Z3446,(R u70 Z676 70)⟩,⟨(R Z975 u52 52),Z2304,Z3837,(R Z975 u52 52)⟩,⟨(R Z1291 u58 58),(R u121 (R u117 Z2525 117) 121),(R (R Z4124 u43 43) u107 107),(R Z1291 u58 58)⟩⟩,⟨⟨Z434,(R u50 Z1707 50),(R (R Z3104 u92 92) u122 122),Z434⟩,⟨(R u71 Z732 71),(R u120 Z2054 120),Z3568,(R u71 Z732 71)⟩,⟨(R u70 Z1089 70),Z2342,Z3879,(R u70 Z1089 70)⟩,⟨Z1389,(R Z2642 u123 123),Z1389,Z1389⟩⟩,⟨⟨(R Z553 u44 44),(R (R Z1798 u67 67) u107 107),(R u120 (R u96 Z3299 96) 120),(R Z553 u44 44)⟩,⟨(R u65 Z824 65),Z2135,Z3645,(R u65 Z824 65)⟩,⟨(R u71 Z1152 71),Z2398,Z4034,(R u71 Z1152 71)⟩,⟨(R Z1477 u125 125),(R (R (R u117 Z2750 117) u118 118) u125 125),(R Z1477 u125 125),(R Z1477 u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z1555 u27 27) u32 32),(R u120 Z2891 120),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u6 Z642 6),(R u70 Z1940 70),Z3378,(R u6 Z642 6)⟩,⟨Z905,Z2268,Z3763,Z905⟩,⟨(R u121 Z1251 121),Z2482,Z4087,(R u121 Z1251 121)⟩⟩,⟨⟨(R u1 Z386 1),(R u96 (R Z1638 u92 92) 96),(R u121 Z2944 121),(R u1 Z386 1)⟩,⟨(R u7 Z694 7),(R u71 Z1999 71),Z3495,(R u7 Z694 7)⟩,⟨(R Z1001 u92 92),Z2320,Z3860,(R Z1001 u92 92)⟩,⟨(R Z1295 u58 58),(R u121 (R u117 Z2532 117) 121),Z4132,(R Z1295 u58 58)⟩⟩,⟨⟨(R Z443 u2 2),Z1724,Z3231,(R Z443 u2 2)⟩,⟨(R (R Z760 u8 8) u32 32),(R u57 Z2072 57),Z3582,(R (R Z760 u8 8) u32 32)⟩,⟨(R Z1105 u118 118),Z2356,Z3883,(R Z1105 u118 118)⟩,⟨(R (R Z1396 u27 27) u32 32),(R u120 Z2678 120),(R (R Z1396 u27 27) u32 32),(R (R Z1396 u27 27) u32 32)⟩⟩,⟨⟨Z590,Z1832,(R u120 (R u96 Z3310 96) 120),Z590⟩,⟨Z840,(R (R Z2143 u44 44) u58 58),Z3670,Z840⟩,⟨Z1158,Z2416,Z4040,Z1158⟩,⟨Z1487,Z2824,Z1487,Z1487⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u96 (R u91 Z1565 91) 96),(R u120 (R Z2906 u118 118) 120),(R u70 Z279 70)⟩,⟨(R u6 Z650 6),Z1958,Z3385,(R u6 Z650 6)⟩,⟨(R u91 Z929 91),(R Z2274 u107 107),Z3787,(R u91 Z929 91)⟩,⟨(R u121 (R u91 Z1258 91) 121),Z2486,Z4107,(R u121 (R u91 Z1258 91) 121)⟩⟩,⟨⟨(R u65 Z405 65),(R u65 Z1670 65),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u65 Z405 65)⟩,⟨(R u7 Z706 7),(R u71 Z2004 71),Z3517,(R u7 Z706 7)⟩,⟨(R (R (R Z1027 u5 5) u22 22) u53 53),(R Z2327 u125 125),Z3864,(R (R (R Z1027 u5 5) u22 22) u53 53)⟩,⟨(R (R Z1319 u92 92) u122 122),(R u54 (R u50 Z2560 50) 54),Z4141,(R (R Z1319 u92 92) u122 122)⟩⟩,⟨⟨Z466,(R (R Z1744 u66 66) u114 114),Z3247,Z466⟩,⟨Z778,(R u121 Z2096 121),Z3593,Z778⟩,⟨(R u7 Z1124 7),Z2362,Z4016,(R u7 Z1124 7)⟩,⟨(R Z1451 u61 61),(R u120 Z2690 120),(R Z1451 u61 61),(R Z1451 u61 61)⟩⟩,⟨⟨(R Z602 u5 5),Z1848,Z3320,(R Z602 u5 5)⟩,⟨(R u50 Z854 50),(R Z2164 u122 122),Z3710,(R u50 Z854 50)⟩,⟨(R u120 (R u96 Z1198 96) 120),(R Z2430 u107 107),Z4049,(R u120 (R u96 Z1198 96) 120)⟩,⟨(R (R Z1502 u22 22) u32 32),(R u120 (R u117 Z2835 117) 120),(R (R Z1502 u22 22) u32 32),(R (R Z1502 u22 22) u32 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2438119 ok2438119)
