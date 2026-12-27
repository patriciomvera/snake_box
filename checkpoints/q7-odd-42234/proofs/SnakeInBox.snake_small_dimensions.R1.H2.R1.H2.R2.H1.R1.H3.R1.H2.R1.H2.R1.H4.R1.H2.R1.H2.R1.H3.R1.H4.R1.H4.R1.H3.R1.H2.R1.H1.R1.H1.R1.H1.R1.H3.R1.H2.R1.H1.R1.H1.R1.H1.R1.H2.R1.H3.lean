import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2209013 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3375433) (lf 286725) (lf 286725)) (node (lf 125906229502117) (lf 117661166649416) (lf 125906229502117) (lf 125906229502117)) (lf 8412634141899923931268) (lf 15369543845)) (node (node (lf 1695903) (lf 3359091) (lf 1695903) (lf 1695903)) (lf 12684992677) (lf 129207314784459) (lf 1067481769849749676)) (node (node (lf 100615582834835) (lf 16912449541) (lf 100615582834835) (lf 100615582834835)) (lf 1396149973036613654) (lf 5839151171) (lf 210015244632126)) (node (node (lf 12684861595) (lf 16912621692) (lf 12684861595) (lf 12684861595)) (lf 1135011022429847708) (lf 999920078253801626) (lf 3195163))) (node (node (node (lf 73733) (lf 3473749) (lf 73733) (lf 73733)) (node (lf 88859811120685952352403462) (lf 119861129461846) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 113812943986883) (lf 131407277777095)) (node (node (lf 5570207763) (lf 3375485) (lf 5570207763) (lf 5570207763)) (lf 11745452199) (lf 13758980293) (lf 69826438291535)) (node (node (lf 13745439023113) (lf 12483354682) (lf 13745439023113) (lf 13745439023113)) (lf 136351858475160) (lf 118761551593620) (lf 3187075)) (node (node (lf 6375596059) (lf 139648178307096) (lf 6375596059) (lf 6375596059)) (lf 96114251522628260181950494) (lf 6376087639) (lf 3506473))) (node (node (node (lf 1630343) (lf 3277151) (lf 1630343) (lf 1630343)) (node (lf 32438747488291) (lf 16913301628) (lf 32438747488291) (lf 32438747488291)) (lf 44535120453641) (lf 136355080077512)) (node (node (lf 29139004497941) (lf 1089543) (lf 29139004497941) (lf 29139004497941)) (lf 3691421747) (lf 6375989323) (lf 7315529777)) (node (node (lf 7969822190145161576584) (lf 16644104312) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916399583387) (lf 122060287959190) (lf 3227913)) (node (node (lf 1318945) (lf 109963242962996) (lf 1318945) (lf 1318945)) (lf 175926021685296) (lf 140202699612375) (lf 3522869))) (node (node (node (lf 1679493) (lf 3359083) (lf 1679493) (lf 1679493)) (lf 1053944579064422562) (lf 128107668906121) (lf 15772246187)) (node (node (lf 7822122132367603810436) (lf 13422362629) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11363464594523139899412) (lf 1712209) (lf 16711884985)) (node (node (lf 120409073901723) (lf 13422960712) (lf 120409073901723) (lf 120409073901723)) (lf 4094074909) (lf 1117012018962530456) (lf 3195157)) (node (node (lf 3422904355) (lf 126456051843126) (lf 3422904355) (lf 3422904355)) (lf 1663171) (lf 23622975520) (lf 3350935)))) (node (node (node (node (lf 9518817198302440767492) (lf 3490121) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1368103) (lf 128656283091016) (lf 1368103) (lf 1368103)) (lf 1630279) (lf 130307497435301)) (node (node (lf 139273) (lf 3506547) (lf 139273) (lf 139273)) (lf 1433647) (lf 981897982156300482) (lf 7449960551)) (node (node (lf 118209782161559) (lf 1187847) (lf 118209782161559) (lf 118209782161559)) (lf 105015642742935) (lf 1744981) (lf 1720444884026638398)) (node (node (lf 14832378013) (lf 98966247473176) (lf 14832378013) (lf 14832378013)) (lf 4228341807) (lf 139103053766869) (lf 3522845))) (node (node (node (lf 1122437) (lf 3408215) (lf 1122437) (lf 1122437)) (node (lf 819750800901554310) (lf 136353804124246) (lf 819750800901554310) (lf 819750800901554310)) (lf 127007486189767) (lf 16040911015)) (node (node (lf 3422773267) (lf 3473789) (lf 3422773267) (lf 3422773267)) (lf 16040452263) (lf 14832771277) (lf 140203773485263)) (node (node (lf 1261025489527668744) (lf 14228185172) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 34638710399003) (lf 52232641470535) (lf 3260675)) (node (node (lf 86441664369572614550798358) (lf 13422362664) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 140200551866543) (lf 6376054863) (lf 3260715))) (node (node (node (lf 79791760533807327459983364) (lf 3408225) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10994520702001000833058) (lf 138553901154406) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1477224663142154248) (lf 61030076604459)) (node (node (lf 83417800140907063963435012) (lf 1089553) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3959873587) (lf 7449862223) (lf 202317522141232)) (node (node (lf 32437673615379) (lf 17046757502) (lf 32437673615379) (lf 32437673615379)) (lf 855787295844155546) (lf 119311441764553) (lf 3244301)) (node (node (lf 2214830105) (lf 15302295604) (lf 2214830105) (lf 2214830105)) (lf 175925887369248) (lf 140202699579599) (lf 3473719))) (node (node (node (lf 918828892453732484) (lf 3506539) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288703013) (lf 8560262138234951729288) (lf 7315742797)) (node (node (lf 30238247673875) (lf 14362001413) (lf 30238247673875) (lf 30238247673875)) (lf 103915996881045) (lf 5436448841) (lf 25502392428)) (node (node (lf 981886983952629915) (lf 14362484822) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723570810909) (lf 52232909905947) (lf 3162391)) (node (node (lf 11476983971) (lf 139650191573046) (lf 11476983971) (lf 11476983971)) (lf 46734412128323) (lf 1876131) (lf 3473729)))) (node (node (node (node (lf 1204359) (lf 3260747) (lf 1204359) (lf 1204359)) (node (lf 56628003282983) (lf 117661971955796) (lf 56628003282983) (lf 56628003282983)) (lf 56630151028807) (lf 196819964190790)) (node (node (lf 1187977) (lf 3408249) (lf 1187977) (lf 1187977)) (lf 3154468903) (lf 5436448843) (lf 8523735143)) (node (node (lf 118209782210711) (lf 10201653272) (lf 118209782210711) (lf 118209782210711)) (lf 855785096552431766) (lf 1531270608053633044) (lf 140203773386943)) (node (node (lf 8117414157133615939732) (lf 116558433779736) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4228309023) (lf 139103053717709) (lf 3309861))) (node (node (node (lf 1105927) (lf 3539287) (lf 1105927) (lf 1105927)) (node (lf 10920688686960707141640) (lf 126458467762266) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 127008023109831) (lf 136904835916005)) (node (node (lf 10403111059) (lf 3383707) (lf 10403111059) (lf 10403111059)) (lf 3288719401) (lf 15906611405) (lf 1144045712696983758)) (node (node (lf 101715094462601) (lf 14630838362) (lf 101715094462601) (lf 101715094462601)) (lf 32439015923739) (lf 12617996332616565440534) (lf 3416479)) (node (node (lf 14966595743) (lf 1867816) (lf 14966595743) (lf 14966595743)) (lf 860289795624386718) (lf 8523603999) (lf 3457327))) (node (node (node (lf 630801) (lf 3514795) (lf 630801) (lf 630801)) (node (lf 102815948431523) (lf 139653681234026) (lf 102815948431523) (lf 102815948431523)) (lf 110514274869385) (lf 1630362445917274154)) (node (node (lf 99516339626131) (lf 327685) (lf 99516339626131) (lf 99516339626131)) (lf 3959840787) (lf 16040730831) (lf 2039929)) (node (node (lf 10404368998033204142098) (lf 1187880) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4094124085) (lf 119311441666201) (lf 3162383)) (node (node (lf 88521290514576) (lf 138550545711156) (lf 88521290514576) (lf 88521290514576)) (lf 5570601027) (lf 1144036915530088606) (lf 3391803))) (node (node (node (lf 9961593105864873607174) (lf 3342703) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7315234853) (lf 58829979623499) (lf 13429788191944845393964)) (node (node (lf 47832447000599) (lf 1867781) (lf 47832447000599) (lf 47832447000599)) (lf 103366241058964) (lf 114912791199888) (lf 208915598770236)) (node (node (lf 1946378261) (lf 1867921) (lf 1946378261) (lf 1946378261)) (lf 139100906021045) (lf 1558295504352788506) (lf 3326231)) (node (node (lf 29139809902627) (lf 119859250413626) (lf 29139809902627) (lf 29139809902627)) (lf 125907571876035) (lf 1925315) (lf 3178821)))) (node (node (node (node (lf 1597587) (lf 3457357) (lf 1597587) (lf 1597587)) (node (lf 56628540137507) (lf 128657088397396) (lf 56628540137507) (lf 56628540137507)) (lf 56630687948871) (lf 1612349146650951718)) (node (node (lf 1204243) (lf 3506553) (lf 1204243) (lf 1204243)) (lf 7449600047) (lf 7315529805) (lf 8523735087)) (node (node (lf 7896026205551489900678) (lf 12080701492) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 136901614297241) (lf 121510330671253) (lf 2081020)) (node (node (lf 4228128799) (lf 126454038577176) (lf 4228128799) (lf 4228128799)) (lf 34638576148527) (lf 1135028616763703452) (lf 3375401))) (node (node (node (lf 581639) (lf 3490139) (lf 581639) (lf 581639)) (node (lf 1333091880732491784) (lf 139652607492186) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 8486466157489704943750) (lf 1117020816129425608)) (node (node (lf 46730922074131) (lf 3506559) (lf 46730922074131) (lf 46730922074131)) (lf 401453) (lf 5436465223) (lf 1144045712428351662)) (node (node (lf 6789122479188201341064) (lf 15436144742) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11584825526706189451290) (lf 122610110881943) (lf 3547567)) (node (node (lf 12819095703) (lf 16912449576) (lf 12819095703) (lf 12819095703)) (lf 1144019320927797406) (lf 69825364418639) (lf 3391797))) (node (node (node (lf 1417361) (lf 3424615) (lf 1417361) (lf 1417361)) (lf 129205167022243) (lf 128107132035269) (lf 130307900137643)) (node (node (lf 117108525703317) (lf 12214255621) (lf 117108525703317) (lf 117108525703317)) (lf 29140480991253) (lf 14966972615) (lf 3080313)) (node (node (lf 120407060603027) (lf 12215001142) (lf 120407060603027) (lf 120407060603027)) (lf 33539064504365) (lf 136903762026649) (lf 3293455)) (node (node (lf 2617548835) (lf 116560447045686) (lf 2617548835) (lf 2617548835)) (lf 13624713411) (lf 23623090256) (lf 3277117))) (node (node (node (lf 1302663) (lf 3457393) (lf 1302663) (lf 1302663)) (lf 12684992683) (lf 12175328513094859710530) (lf 139104127590605)) (node (node (lf 84022336846697872777953286) (lf 15704342533) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 34638307581975) (lf 6107603027) (lf 16980353213)) (node (node (lf 4093878293) (lf 15704662122) (lf 4093878293) (lf 4093878293)) (lf 139100905971869) (lf 121510733373595) (lf 3473689)) (node (node (lf 10773132750418740527108) (lf 136351925076026) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 125907840344261) (lf 15638241477) (lf 3162439))))) (node (node (node (node (node (lf 286739) (lf 3408201) (lf 286739) (lf 286739)) (node (lf 810742502000967812) (lf 119860189937736) (lf 810742502000967812) (lf 810742502000967812)) (lf 8412670170696942895236) (lf 130307766132933)) (node (node (lf 1695919) (lf 3391859) (lf 1695919) (lf 1695919)) (lf 15906218149) (lf 120410416439491) (lf 1135037413930401964)) (node (node (lf 118207768879251) (lf 16912523388) (lf 118207768879251) (lf 118207768879251)) (lf 11437260579116744491030) (lf 5839151123) (lf 210015244501054)) (node (node (lf 14832345243) (lf 17046683665) (lf 14832345243) (lf 14832345243)) (lf 1135011022027194524) (lf 120960977551514) (lf 3244315))) (node (node (node (lf 172037) (lf 3490133) (lf 172037) (lf 172037)) (node (lf 100617059360931) (lf 15302574166) (lf 100617059360931) (lf 100617059360931)) (lf 118210990497987) (lf 131407277777063)) (node (node (lf 1812127763) (lf 3391869) (lf 1812127763) (lf 1812127763)) (lf 12819226795) (lf 14832738507) (lf 69826438291503)) (node (node (lf 1261025489527685140) (lf 13422362631) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 136351858458776) (lf 120960574849172) (lf 3195139)) (node (node (lf 4228112407) (lf 12080021544) (lf 4228112407) (lf 4228112407)) (lf 105015911309487) (lf 6376087631) (lf 3162411))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (node (lf 58827026554915) (lf 17047519358) (lf 58827026554915) (lf 58827026554915)) (lf 1477224663142154308) (lf 1925227)) (node (node (lf 46731190542357) (lf 1106053) (lf 46731190542357) (lf 46731190542357)) (lf 3959857203) (lf 7449731147) (lf 202317522370640)) (node (node (lf 7969822190145161560200) (lf 16912449543) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015911211163) (lf 118761685827734) (lf 3260681)) (node (node (lf 2214846489) (lf 116560312827956) (lf 2214846489) (lf 2214846489)) (lf 175926021685280) (lf 122610245099679) (lf 3359031))) (node (node (node (lf 1417373) (lf 3391851) (lf 1417373) (lf 1417373)) (lf 1417261) (lf 8560262142083443769540) (lf 1071986469458493610)) (node (node (lf 7822230220957683957892) (lf 13422862408) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1387141674136010772) (lf 5436465229) (lf 136904835801273)) (node (node (lf 120409073868947) (lf 14227767313) (lf 120409073868947) (lf 120409073868947)) (lf 8389107765) (lf 1117012018962432152) (lf 3227925)) (node (node (lf 11208532131) (lf 128655075131446) (lf 11208532131) (lf 11208532131)) (lf 1613893) (lf 1892581) (lf 3375425)))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 1204357) (lf 1204357)) (node (lf 30239321546787) (lf 136352864600136) (lf 30239321546787) (lf 30239321546787)) (lf 47833655337027) (lf 1062977070777794724)) (node (node (lf 270353) (lf 3539315) (lf 270353) (lf 270353)) (lf 3288719399) (lf 1053955576194228418) (lf 8523735147)) (node (node (lf 100615985488019) (lf 1105937) (lf 100615985488019) (lf 100615985488019)) (lf 104465954168998) (lf 186922681647172) (lf 17114718431)) (node (node (lf 12684861589) (lf 100065759117336) (lf 12684861589) (lf 12684861589)) (lf 4228341791) (lf 121510733455517) (lf 3440927))) (node (node (node (lf 1220741) (lf 3424599) (lf 1220741) (lf 1220741)) (node (lf 1035923583015338118) (lf 138552827412566) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 127008023060679) (lf 15503777959)) (node (node (lf 82814444134824463330082835) (lf 3506557) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040583343) (lf 15906513101) (lf 140203773485231)) (node (node (lf 84122774184073) (lf 14362001415) (lf 84122774184073) (lf 84122774184073)) (lf 33539064487979) (lf 52232641470487) (lf 3293443)) (node (node (lf 10805829787) (lf 14227767336) (lf 10805829787) (lf 10805829787)) (lf 140200551866527) (lf 8523604055) (lf 3391789))) (node (node (node (lf 79791760605864921497911300) (lf 3440993) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10994736874783114616866) (lf 139653412798566) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1477224663142137864) (lf 1630363545496281162)) (node (node (lf 83418980732527781374738436) (lf 1187973) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3691405347) (lf 14027448523) (lf 202317387923504)) (node (node (lf 50031738740763) (lf 10200743953) (lf 50031738740763) (lf 50031738740763)) (lf 103366643761306) (lf 136903762043093) (lf 3260685)) (node (node (lf 2214830105) (lf 126455917625396) (lf 2214830105) (lf 2214830105)) (lf 1597507) (lf 140202699579551) (lf 3506487))) (node (node (node (lf 385055) (lf 3539307) (lf 385055) (lf 385055)) (lf 4094042157) (lf 8560262142083443769480) (lf 7315742765)) (node (node (lf 47830433718291) (lf 14362386518) (lf 47830433718291) (lf 47830433718291)) (lf 103366442524836) (lf 5436448841) (lf 208915598770236)) (node (node (lf 981886983818403986) (lf 14630469649) (lf 981886983818403986) (lf 981886983818403986)) (lf 95509714816837451367415836) (lf 52232909840411) (lf 3211543)) (node (node (lf 1368227) (lf 109963645616186) (lf 1368227) (lf 1368227)) (lf 46734412161093) (lf 1925351) (lf 3506497)))) (node (node (node (node (lf 1335431) (lf 3342667) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 119860995244116) (lf 56628540153895) (lf 56628540153895)) (lf 56630687899719) (lf 196819964190758)) (node (node (lf 1319057) (lf 3424633) (lf 1319057) (lf 1319057)) (lf 7449468971) (lf 5167996997) (lf 7449927759)) (node (node (lf 6715326495144419672198) (lf 327687) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 104465886920854) (lf 186922681532436) (lf 140203706269886)) (node (node (lf 1302559) (lf 117657945423896) (lf 1302559) (lf 1302559)) (lf 8523341879) (lf 139103053717661) (lf 3211559))) (node (node (node (lf 73735) (lf 3359067) (lf 73735) (lf 73735)) (node (lf 1333091880732508196) (lf 128657491050586) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 7896134315035445444742) (lf 128108608659657)) (node (node (lf 84672462880915) (lf 3408255) (lf 84672462880915) (lf 84672462880915)) (lf 401455) (lf 8707854109071898132676) (lf 1144045712696983726)) (node (node (lf 119309428007063) (lf 1867783) (lf 119309428007063) (lf 119309428007063)) (lf 94902964506261946789871642) (lf 1540282755446358038) (lf 3449251)) (node (node (lf 10671579287) (lf 15435874344) (lf 10671579287) (lf 10671579287)) (lf 1144019321196298414) (lf 52232909938767) (lf 3195187))) (node (node (node (lf 630829) (lf 3539297) (lf 630829) (lf 630829)) (node (lf 129205167038635) (lf 138555109113976) (lf 129205167038635) (lf 129205167038635)) (lf 119311039013063) (lf 1630363545428901930)) (node (node (lf 117108525670547) (lf 1089576) (lf 117108525670547) (lf 117108525670547)) (lf 92484965266054652776169490) (lf 13893198023) (lf 3080313)) (node (node (lf 10404369013426501156891) (lf 12080021521) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4094124077) (lf 136903762043033) (lf 3211535)) (node (node (lf 88521290481808) (lf 139650057355316) (lf 88521290481808) (lf 88521290481808)) (lf 5033746499) (lf 1144036915530023070) (lf 3440955))) (node (node (node (lf 1302673) (lf 3375473) (lf 1302673) (lf 1302673)) (lf 7315365933) (lf 58829979639883) (lf 139104127639781)) (node (node (lf 47830836371475) (lf 1867909) (lf 47830836371475) (lf 47830836371475)) (lf 846777897163456660) (lf 114912791167120) (lf 208915598770236)) (node (node (lf 4093878299) (lf 15435874321) (lf 4093878299) (lf 4093878299)) (lf 139100906021037) (lf 12765570287405265141786) (lf 3375385)) (node (node (lf 29140078338083) (lf 15302344762) (lf 29140078338083) (lf 29140078338083)) (lf 117111747289283) (lf 1925283) (lf 3195205)))) (node (node (node (node (lf 1597603) (lf 3375445) (lf 1597603) (lf 1597603)) (node (lf 56628540203047) (lf 136353669906516) (lf 56628540203047) (lf 56628540203047)) (lf 98530627489893313900199942) (lf 16040927463)) (node (node (lf 1543675923) (lf 3539321) (lf 1543675923) (lf 1543675923)) (lf 91277957943850287122169894) (lf 7315497029) (lf 69826438324327)) (node (node (lf 7896026205551422750854) (lf 12214255623) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136901614280857) (lf 120960776315076) (lf 2081016)) (node (node (lf 6375612447) (lf 128653061865496) (lf 6375612447) (lf 6375612447)) (lf 34638576148511) (lf 1135028616763637916) (lf 3408169))) (node (node (node (lf 1122439) (lf 3539291) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 15436906598) (lf 1400875) (lf 1400875)) (lf 1646665) (lf 136355080093924)) (node (node (lf 29139004465171) (lf 3539327) (lf 29139004465171) (lf 29139004465171)) (lf 401449) (lf 6376005711) (lf 7449976913)) (node (node (lf 7969714099905612644488) (lf 15704342535) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11584834533905444192282) (lf 119311441649815) (lf 3383707)) (node (node (lf 14966579351) (lf 17046683688) (lf 14966579351) (lf 14966579351)) (lf 4228358193) (lf 69825364418591) (lf 3424565))) (node (node (node (lf 1679505) (lf 3457383) (lf 1679505) (lf 1679505)) (lf 837765199746654370) (lf 128107668906181) (lf 16040943819)) (node (node (lf 117110136316053) (lf 12214902838) (lf 117110136316053) (lf 117110136316053)) (lf 1387141674136125476) (lf 16040714439) (lf 3080313)) (node (node (lf 120409073885339) (lf 12482723857) (lf 120409073885339) (lf 120409073885339)) (lf 33539064504349) (lf 136903761928345) (lf 3326223)) (node (node (lf 2885984291) (lf 117659958689846) (lf 2885984291) (lf 2885984291)) (lf 1614019) (lf 23623090208) (lf 3309885))) (node (node (node (lf 1433735) (lf 3482023) (lf 1433735) (lf 1433735)) (lf 15906218155) (lf 120410416455883) (lf 139104127590573)) (node (node (lf 84023517438318590189256710) (lf 15704563818) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1396149973036711974) (lf 5704933443) (lf 139104060407996)) (node (node (lf 10478020867438799962132) (lf 16643981329) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 851282596235411612) (lf 122610245001371) (lf 3490073)) (node (node (lf 99517413499043) (lf 138550948364346) (lf 99517413499043) (lf 99517413499043)) (lf 125908377215173) (lf 15638241445) (lf 3211591))))) (node (node (node (node (node (lf 548883) (lf 3424585) (lf 548883) (lf 548883)) (node (lf 1026915284114751620) (lf 15302459464) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 8412670172895966150788) (lf 130307766132901)) (node (node (lf 927837191354318982) (lf 3424627) (lf 927837191354318982) (lf 927837191354318982)) (lf 15906349229) (lf 129207314800843) (lf 1135037413527748780)) (node (node (lf 100615985504407) (lf 17046683653) (lf 100615985504407) (lf 100615985504407)) (lf 105015777091751) (lf 6107586627) (lf 1720444884026638398)) (node (node (lf 10805813397) (lf 17046839422) (lf 10805813397) (lf 10805813397)) (lf 1564735) (lf 122060489179290) (lf 3277083))) (node (node (node (lf 303109) (lf 3539285) (lf 303109) (lf 303109)) (node (lf 127005875298467) (lf 126458199326806) (lf 127005875298467) (lf 127005875298467)) (lf 127007083520195) (lf 128108608413863)) (node (node (lf 3422740499) (lf 3416479) (lf 3422740499) (lf 3422740499)) (lf 16040452267) (lf 15906480331) (lf 110621361574202983892762670)) (node (node (lf 1261021641035644936) (lf 13422878792) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1531963) (lf 990910679573102740) (lf 3219847)) (node (node (lf 6375596055) (lf 12214255656) (lf 6375596055) (lf 6375596055)) (lf 105015911309471) (lf 8523604059) (lf 3195179))) (node (node (node (lf 40134926082057) (lf 3342687) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827831894059) (lf 128658296356966) (lf 58827831894059) (lf 58827831894059)) (lf 12101424440460528091144) (lf 61030211084363)) (node (node (lf 46732801155093) (lf 139269) (lf 46732801155093) (lf 46732801155093)) (lf 3557187619) (lf 6375989319) (lf 202317522370608)) (node (node (lf 1269787) (lf 16912539772) (lf 1269787) (lf 1269787)) (lf 104466222637226) (lf 999917878962077846) (lf 3178765)) (node (node (lf 2214846489) (lf 117659824472116) (lf 2214846489) (lf 2214846489)) (lf 1441185969645944864) (lf 140202699612367) (lf 3408183))) (node (node (node (lf 1679517) (lf 3441003) (lf 1679517) (lf 1679517)) (lf 3288703019) (lf 7969930299079227113608) (lf 1941613)) (node (node (lf 7822230220957885309060) (lf 14227767301) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 103916265447589) (lf 5436465225) (lf 136904768684216)) (node (node (lf 837756402579759250) (lf 14228267092) (lf 837756402579759250) (lf 837756402579759250)) (lf 8389107757) (lf 1117012018828214424) (lf 3277077)) (node (node (lf 11476967587) (lf 136351656640566) (lf 11476967587) (lf 11476967587)) (lf 42336097181763) (lf 1925349) (lf 3408193)))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 1335429) (lf 1335429)) (node (lf 56627600613411) (lf 138551887888456) (lf 56627600613411) (lf 56627600613411)) (lf 56629748359235) (lf 1892455)) (node (node (lf 401425) (lf 3252619) (lf 401425) (lf 401425)) (lf 4228259887) (lf 1053962173263995074) (lf 7449960527)) (node (node (lf 118208171532435) (lf 1187975) (lf 118208171532435) (lf 118208171532435)) (lf 104465954168982) (lf 186922681647124) (lf 17114718399)) (node (node (lf 14832345237) (lf 102264782405656) (lf 14832345237) (lf 14832345237)) (lf 8523341883) (lf 139103053766861) (lf 3178789))) (node (node (node (lf 1351813) (lf 3473751) (lf 1351813) (lf 1351813)) (node (lf 1035927981061849222) (lf 139652339056726) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 118211393151171) (lf 131407143297191)) (node (node (lf 10134659219) (lf 3539325) (lf 10134659219) (lf 10134659219)) (lf 8781505959783715651750) (lf 14832738501) (lf 140203773452495)) (node (node (lf 101715094462613) (lf 14362402902) (lf 101715094462613) (lf 101715094462613)) (lf 34638576115755) (lf 52232641372183) (lf 3326211)) (node (node (lf 10805829783) (lf 14362001448) (lf 10805829783) (lf 10805829783)) (lf 140200551833775) (lf 6376054815) (lf 3440941))) (node (node (node (lf 684626317392527492) (lf 3473761) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 102816082665643) (lf 136355146301546) (lf 102816082665643) (lf 102816082665643)) (lf 119310502125765) (lf 1630363545496281130)) (node (node (lf 99516071190675) (lf 10200743941) (lf 99516071190675) (lf 99516071190675)) (lf 3691405331) (lf 14027448519) (lf 679987)) (node (node (lf 50031738707987) (lf 10201735192) (lf 50031738707987) (lf 50031738707987)) (lf 104466155389082) (lf 119311441764505) (lf 3293453)) (node (node (lf 270365) (lf 128654940913716) (lf 270365) (lf 270365)) (lf 4765294659) (lf 1144036915530088654) (lf 3522871))) (node (node (node (lf 647199) (lf 3309933) (lf 647199) (lf 647199)) (lf 7315267629) (lf 8560262142083443753096) (lf 8389501005)) (node (node (lf 30238650343447) (lf 14630469637) (lf 30238650343447) (lf 30238650343447)) (lf 103366442524820) (lf 663629) (lf 25502392380)) (node (node (lf 1286173) (lf 14630920282) (lf 1286173) (lf 1286173)) (lf 103916399665325) (lf 1558297154224275530) (lf 3227927)) (node (node (lf 1400995) (lf 116560715481146) (lf 1400995) (lf 1400995)) (lf 11953832472922519257092) (lf 1892547) (lf 3522881)))) (node (node (node (node (lf 1597575) (lf 3375437) (lf 1597575) (lf 1597575)) (node (lf 30239724199971) (lf 15302557780) (lf 30239724199971) (lf 30239724199971)) (lf 47834057990211) (lf 196819494158374)) (node (node (lf 1450129) (lf 3449251) (lf 1450129) (lf 1450129)) (lf 4228243495) (lf 7315497035) (lf 7449927727)) (node (node (lf 7895918115861830975622) (lf 1105960) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101717107974297) (lf 121510599237829) (lf 17114833145)) (node (node (lf 2214846491) (lf 119856968712216) (lf 2214846491) (lf 2214846491)) (lf 8523341871) (lf 1135028616763703500) (lf 3227943))) (node (node (node (lf 188423) (lf 3391835) (lf 188423) (lf 188423)) (node (lf 1333088032240467976) (lf 136354072559706) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 8486430125394151096454) (lf 136904835915977)) (node (node (lf 1220629) (lf 3441023) (lf 1220629) (lf 1220629)) (lf 3288703017) (lf 1695823) (lf 1076488969238724782)) (node (node (lf 101715094446217) (lf 1867911) (lf 101715094446217) (lf 101715094446217)) (lf 11584834534455804051498) (lf 1540278906820018198) (lf 3482023)) (node (node (lf 12819095707) (lf 15704342568) (lf 12819095707) (lf 12819095707)) (lf 1144019321196298398) (lf 69825364451415) (lf 3277107))) (node (node (node (lf 9887797121271134814212) (lf 3359079) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 102816082649251) (lf 139654620758136) (lf 102816082649251) (lf 102816082649251)) (lf 128107668906183) (lf 15906726091)) (node (node (lf 117110136283283) (lf 12080021509) (lf 117110136283283) (lf 117110136283283)) (lf 1482805) (lf 14966972619) (lf 3080313)) (node (node (lf 120407194837147) (lf 12080783412) (lf 120407194837147) (lf 120407194837147)) (lf 4094124061) (lf 136903762026697) (lf 3244303)) (node (node (lf 88521156264080) (lf 102266795671606) (lf 88521156264080) (lf 88521156264080)) (lf 5570617411) (lf 1144036915261587614) (lf 3522875))) (node (node (node (lf 1433745) (lf 3408241) (lf 1433745) (lf 1433745)) (lf 90673421238059478307651620) (lf 58829979607107) (lf 139104127639757)) (node (node (lf 47832446984211) (lf 15435874309) (lf 47832446984211) (lf 47832446984211)) (lf 1499191) (lf 114912656949392) (lf 16980484317)) (node (node (lf 2214830101) (lf 15436226662) (lf 2214830101) (lf 2214830101)) (lf 139100906021021) (lf 122610379350219) (lf 3408153)) (node (node (lf 29140078370853) (lf 126456320278586) (lf 29140078370853) (lf 29140078370853)) (lf 125908377182403) (lf 1053968771944300706) (lf 3227973)))) (node (node (node (node (lf 873787397950718084) (lf 3391829) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88858040197222780681601030) (lf 138552693194836) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 98531217785703672605851654) (lf 15638257863)) (node (node (lf 1812111379) (lf 3187075) (lf 1812111379) (lf 1812111379)) (lf 11879702695) (lf 12249124497688531386436) (lf 61030076833871)) (node (node (lf 1253401) (lf 12214919222) (lf 1253401) (lf 1253401)) (lf 101717040857240) (lf 990910679573102740) (lf 2064632)) (node (node (lf 2080595991) (lf 136349643374616) (lf 2080595991) (lf 2080595991)) (lf 69823216705591) (lf 1135028616360984732) (lf 3424553))) (node (node (node (lf 1237127) (lf 3211615) (lf 1237127) (lf 1237127)) (node (lf 58827026571307) (lf 15705342058) (lf 58827026571307) (lf 58827026571307)) (lf 44535120453701) (lf 128108541542600)) (node (node (lf 46731190509587) (lf 57349) (lf 46731190509587) (lf 46731190509587)) (lf 11879694480) (lf 7449747535) (lf 7449976881)) (node (node (lf 7969822190145161576596) (lf 15704580202) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105016045559979) (lf 122609976533143) (lf 3178761)) (node (node (lf 14966841503) (lf 100067638165556) (lf 14966841503) (lf 14966841503)) (lf 4228358177) (lf 105785658223678075989245982) (lf 3473717))) (node (node (node (lf 1286277) (lf 3506535) (lf 1286277) (lf 1286277)) (lf 1053937981860438178) (lf 128106595131529) (lf 16040943787)) (node (node (lf 117110136348821) (lf 12482723845) (lf 117110136348821) (lf 117110136348821)) (lf 1387141674136125460) (lf 16040845519) (lf 16712016089)) (node (node (lf 102815008776339) (lf 12483436602) (lf 102815008776339) (lf 102815008776339)) (lf 68723570860085) (lf 1117012018962530504) (lf 3522835)) (node (node (lf 2886000675) (lf 119858981978166) (lf 2886000675) (lf 2886000675)) (lf 13624729795) (lf 193520355377184) (lf 3277119))) (node (node (node (lf 1695879) (lf 3506545) (lf 1695879) (lf 1695879)) (lf 11879686309) (lf 129206509478091) (lf 1135037413930598604)) (node (node (lf 84023517546408279781031942) (lf 16643981317) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1396149973036711958) (lf 5704933395) (lf 2089087)) (node (node (lf 10805813403) (lf 16644186232) (lf 10805813403) (lf 10805813403)) (lf 1135011022429913260) (lf 122060556427466) (lf 3522841)) (node (node (lf 125905692565667) (lf 139650460008506) (lf 125905692565667) (lf 125905692565667)) (lf 125908377247941) (lf 15906676933) (lf 3227975))))) (node (node (node (node (node (lf 548899) (lf 3457353) (lf 548899) (lf 548899)) (node (lf 1026919682161262724) (lf 126457259802696) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 8412670172896167501956) (lf 128108474179749)) (node (node (lf 1187857) (lf 3473779) (lf 1187857) (lf 1187857)) (lf 8707709976289488486564) (lf 129207314768067) (lf 1957999)) (node (node (lf 118208171548823) (lf 17046741118) (lf 118208171548823) (lf 118208171548823)) (lf 105015777091735) (lf 6107586579) (lf 1720444884026638398)) (node (node (lf 12684894365) (lf 10200875032) (lf 12684894365) (lf 12684894365)) (lf 4228341815) (lf 121510733455565) (lf 3391773))) (node (node (node (lf 565253) (lf 3359063) (lf 565253) (lf 565253)) (node (lf 127005875364007) (lf 128657222615126) (lf 127005875364007) (lf 127005875364007)) (lf 118211393167559) (lf 16040911047)) (node (node (lf 5570224147) (lf 3441021) (lf 5570224147) (lf 5570224147)) (lf 12819226791) (lf 14027432133) (lf 140203773485287)) (node (node (lf 1261025489527685128) (lf 14227767303) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 34638710399027) (lf 1761367) (lf 3227907)) (node (node (lf 6375858207) (lf 12482723880) (lf 6375858207) (lf 6375858207)) (lf 140200551866551) (lf 6376087583) (lf 3244331))) (node (node (node (lf 79790579942186610048679940) (lf 3375457) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 58827831861283) (lf 136354877866086) (lf 58827831861283) (lf 58827831861283)) (lf 1477220814650114056) (lf 61030211084331)) (node (node (lf 46732801187861) (lf 1187845) (lf 46732801187861) (lf 46732801187861)) (lf 3557187603) (lf 7449731143) (lf 1657385143260282928)) (node (node (lf 50031738724379) (lf 17046683655) (lf 50031738724379) (lf 50031738724379)) (lf 104466222637210) (lf 122060220711062) (lf 3195149)) (node (node (lf 270367) (lf 119858847760436) (lf 270367) (lf 270367)) (lf 175926021586976) (lf 140202699612319) (lf 3424567))) (node (node (node (lf 1679533) (lf 3457387) (lf 1679533) (lf 1679533)) (lf 3020251173) (lf 8560226109437932765320) (lf 8389501035)) (node (node (lf 1237015) (lf 14228168788) (lf 1237015) (lf 1237015)) (lf 103916265447573) (lf 663631) (lf 2072701)) (node (node (lf 981871590655615122) (lf 14362001425) (lf 981871590655615122) (lf 981871590655615122)) (lf 8389107741) (lf 1794139) (lf 3326229)) (node (node (lf 1351843) (lf 138550679928886) (lf 1351843) (lf 1351843)) (lf 46734143692867) (lf 1876163) (lf 3440961)))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 1597573) (lf 1597573)) (node (lf 30239724216359) (lf 139651399532616) (lf 30239724216359) (lf 30239724216359)) (lf 47834058006599) (lf 61029808136231)) (node (node (lf 663569) (lf 3375481) (lf 663569) (lf 663569)) (lf 7449485359) (lf 1679437) (lf 7449960495)) (node (node (lf 118209782145171) (lf 10200743943) (lf 118209782145171) (lf 118209782145171)) (lf 101167352037526) (lf 1531270608053633044) (lf 17114587327)) (node (node (lf 14832607389) (lf 109961363914776) (lf 14832607389) (lf 14832607389)) (lf 4228309039) (lf 139103053766813) (lf 3227941))) (node (node (node (lf 1613957) (lf 3490135) (lf 1613957) (lf 1613957)) (node (lf 26940786663461) (lf 15302606938) (lf 26940786663461) (lf 26940786663461)) (lf 127008023044291) (lf 1071984270166769830)) (node (node (lf 10403094675) (lf 3359103) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 15906480325) (lf 140203773452463)) (node (node (lf 119307280507029) (lf 14630469639) (lf 119307280507029) (lf 119307280507029)) (lf 34638576115739) (lf 1540282755446358086) (lf 3350935)) (node (node (lf 12819112095) (lf 14630469672) (lf 12819112095) (lf 12819112095)) (lf 140200551833759) (lf 8523604047) (lf 3522861))) (node (node (node (lf 900799099506311300) (lf 3490145) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 129204361732267) (lf 138554169589866) (lf 129204361732267) (lf 129204361732267)) (lf 128106595147973) (lf 13355938164705535279146)) (node (node (lf 117108257235091) (lf 10201636888) (lf 117108257235091) (lf 117108257235091)) (lf 3959840803) (lf 14966989007) (lf 24830951474)) (node (node (lf 10404224882845128286226) (lf 327697) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1548349) (lf 136903762043081) (lf 3326221)) (node (node (lf 270361) (lf 136351522422836) (lf 270361) (lf 270361)) (lf 5033730115) (lf 1004422578034032798) (lf 3359035))) (node (node (node (lf 647215) (lf 3285391) (lf 647215) (lf 647215)) (lf 4094009381) (lf 1663051) (lf 8389500973)) (node (node (lf 47830836387863) (lf 14630821978) (lf 47830836387863) (lf 47830836387863)) (lf 101167217803412) (lf 663625) (lf 208915598770236)) (node (node (lf 2214830107) (lf 1867793) (lf 2214830107) (lf 2214830107)) (lf 103916399665309) (lf 1558297154224275482) (lf 3277079)) (node (node (lf 1351717) (lf 117660227125306) (lf 1351717) (lf 1351717)) (lf 117111478853827) (lf 1892515) (lf 3547567)))) (node (node (node (node (lf 1335443) (lf 3440973) (lf 1335443) (lf 1335443)) (node (lf 56628003266595) (lf 126458065109076) (lf 56628003266595) (lf 56628003266595)) (lf 56630687883331) (lf 1612349146650951718)) (node (node (lf 1712273) (lf 3473785) (lf 1712273) (lf 1712273)) (lf 7449468967) (lf 5436448837) (lf 8523735119)) (node (node (lf 7896026202252887867526) (lf 12080021511) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 136901614297269) (lf 121510599237781) (lf 17047716088)) (node (node (lf 2214846487) (lf 15302066200) (lf 2214846487) (lf 2214846487)) (lf 8523341855) (lf 995415378645057692) (lf 3309863))) (node (node (node (lf 319495) (lf 3440987) (lf 319495) (lf 319495)) (node (lf 1333091880732508168) (lf 138553095848026) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 8486466154191170060422) (lf 136904835899593)) (node (node (lf 29138736029715) (lf 3473791) (lf 29138736029715) (lf 29138736029715)) (lf 3288703017) (lf 5436465227) (lf 1144045712696787118)) (node (node (lf 119309428007061) (lf 15435874311) (lf 119309428007061) (lf 119309428007061)) (lf 11584834534455804051482) (lf 1540282755446259734) (lf 3514795)) (node (node (lf 14966579355) (lf 16643981352) (lf 14966579355) (lf 14966579355)) (lf 1144019321196232862) (lf 52232909938719) (lf 3375413))) (node (node (node (lf 1286289) (lf 3408231) (lf 1286289) (lf 1286289)) (node (lf 129205167055019) (lf 139654889193596) (lf 129205167055019) (lf 129205167055019)) (lf 128106595147913) (lf 15906726059)) (node (node (lf 99516339658901) (lf 12080685108) (lf 99516339658901) (lf 99516339658901)) (lf 33538661834773) (lf 16040714443) (lf 3080313)) (node (node (lf 102814874558611) (lf 12214255633) (lf 102814874558611) (lf 102814874558611)) (lf 8389107771) (lf 119311307448473) (lf 3260687)) (node (node (lf 1335331) (lf 109963377180726) (lf 1335331) (lf 1335331)) (lf 13356277955) (lf 6376005665) (lf 3195197))) (node (node (node (lf 1695889) (lf 3441009) (lf 1695889) (lf 1695889)) (lf 11611234469) (lf 12175256455500821782594) (lf 139104127639725)) (node (node (lf 47832447049751) (lf 15436128358) (lf 47832447049751) (lf 47832447049751)) (lf 30239992635415) (lf 5839167571) (lf 16980484285)) (node (node (lf 4093911069) (lf 15704342545) (lf 4093911069) (lf 4093911069)) (lf 139100905971885) (lf 122610379350171) (lf 3424537)) (node (node (lf 10773096719422698307588) (lf 128655343566906) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 117111747322053) (lf 15906709733) (lf 3342661)))) (node (node (node (node (lf 1089541) (lf 3424597) (lf 1089541) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 139652204838996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 98531217821735768159698950) (lf 15638257831)) (node (node (lf 3422724115) (lf 3219847) (lf 3422724115) (lf 3422724115)) (lf 12819243183) (lf 14027432139) (lf 61030076833839)) (node (node (lf 18143619768341) (lf 12482723847) (lf 18143619768341) (lf 18143619768341)) (lf 136351858475188) (lf 120960776315028) (lf 3162371)) (node (node (lf 4228112411) (lf 138548666662936) (lf 4228112411) (lf 4228112411)) (lf 69823216672799) (lf 1826911) (lf 3457321))) (node (node (node (lf 1368199) (lf 3244383) (lf 1368199) (lf 1368199)) (node (lf 58827831877675) (lf 16644866168) (lf 58827831877675) (lf 58827831877675)) (lf 40136939708425) (lf 136355080093896)) (node (node (lf 46732801122323) (lf 1105925) (lf 46732801122323) (lf 46732801122323)) (lf 11879678096) (lf 5302214727) (lf 7449747505)) (node (node (lf 7969822186296669536392) (lf 16643981319) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105016045559963) (lf 122060287959238) (lf 3211529)) (node (node (lf 8191210140627843104918) (lf 102266661453876) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4228259873) (lf 122610245099727) (lf 3506485))) (node (node (node (lf 1417349) (lf 3539303) (lf 1417349) (lf 1417349)) (lf 1053944578930204834) (lf 128107132035209) (lf 131407411765419)) (node (node (lf 6641530511650192507012) (lf 12483338298) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1387137825643986964) (lf 8781650092566125297862) (lf 16712016057)) (node (node (lf 120407194820755) (lf 13422362641) (lf 120407194820755) (lf 120407194820755)) (lf 4094074925) (lf 977398781112287384) (lf 3178773)) (node (node (lf 3422871587) (lf 15302311990) (lf 3422871587) (lf 3422871587)) (lf 1630403) (lf 193520355377184) (lf 3309887))) (node (node (node (lf 1433759) (lf 3539313) (lf 1433759) (lf 1433759)) (lf 12685025453) (lf 120410282221763) (lf 1135037413930598572)) (node (node (lf 87421443301523) (lf 16644087928) (lf 87421443301523) (lf 87421443301523)) (lf 1396146124410372118) (lf 6107619411) (lf 210015244632158)) (node (node (lf 10537361557) (lf 16912449553) (lf 10537361557) (lf 10537361557)) (lf 1135011022429913244) (lf 122060556427418) (lf 3162395)) (node (node (lf 125906229436579) (lf 116561655005256) (lf 125906229436579) (lf 125906229436579)) (lf 7822338331541218279556) (lf 15906676901) (lf 3342663))))))
set_option maxRecDepth 524288 in
private def p2209013 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b92118c8fd088e111446a8001119a009401182310ab2156c47288e1163a2d4456e88230e62240439b88490e2a1efc48282e309de1e742d583bd0bbd08c611888d90a56111446a86e510061c5448280e7004a0084186830f070a08245ba88d111c21cd411a4231888a2354012802304612cc6452879a8a57111446a8001119a0094011831911b208c646882c105be1edc3dc873b0e622204457879b0fca08c44828b790a561b3a118c02500420aec11882f90e2a2cc41e04b5f8b562de2223c8fd088a235400088cd01ce23a42a98b7d088d200e56e8900888f111c4728b510e62200c01380210dca2dd45af4b51804e009401187b9103a2d9a56ec36316a1111e01380250046008455b85430dca102426c8b7511c2111c40187310f720b7c56e82c111b12b7656d88dd15ba0c325a8c02500462d425bec001119a154c22288d501ce0094011831911b20b0416f87b70f761cec39988af114e15042cf8b79120a1c544808b7b86c61bb25bcc3930e052dde20985ab16e72d14574cacb0a5d202644a882a8c4b22c441344458c4a111436e8001119a0c6c07388c7117e0094010801f11a20aec11c879b0e62207458e88e501b604fc5ba804e888b0004466831b004e008437285590ab623944708b1d09de207439888031092111429685d88f3b15644728b1d15162d12312c8e90002233407388c7004a0084312890516e623945a1881d0e621e6c468875b857608e2312c8e90002233418d85530dca039c3ad88d9162a2afc1c28b7511c22ba4312475b81ce0094010839311a20aec11c87990f361e743d0873b0e621ccc39b88af103a1f9c40487030eb60f1a5bac63711e12dce18d855301b62adc09e851f0b9606240e84b718dfa1c625b7c1c102811f763ab886f0fb91f5e44f87d696db104c3084b6381aa058c0594b3186c62402000c001166223f225ec4bb09792d76013802116b92d0e01380230a251d6e01380230042167c2eb851311ca15042a3854908122d0a397c0710e5e1d6a59ec707078e1afc2ef4b2386ba0cda58fc4ef0bbd1e7e42a88b1100100065b180f101de039c000477989fe16842b74735804e00843cc87a10e761cdc45788090e0614b42234001839e008401181290ef21cd43cf87770e66212c3b9873b115e23640128b1f11aa2cf41b189010e2a24142d587030bbe1bfc1ca83bb09ce1a440008b22963f00940108abf04122c7a5b5c1630b092da640e88a510912ba6013802109de2ba25b3c2df0d9a143a5b2c3d708692d8e47480e7004e008c01081cf02521dd43bb87310e6620744258b63156e144c4724b638b3e176a5b0c6a10dfd2d7e4708b5d89de112a5adc3170dc92d660b1834c96af22543ce4b55837a2d4e15383b68c4b23d4312854296a30b8c5a7c6ed14bb29743dd4b4d94ba207a5a5c6910c212d263488612968f0e9c1a34b458b561c0a5a1c44511c12cc60e7802300422cc25a0c6ff167f2b8c4234b3d804a008c010812905c62ccc3ba4b3b854e021259cc5e1166f1ccc4254a8b951622ba59acb330fc912f625e86fe966722943dc4b318dae04a4597c8990ef721443bd4b2d8f862cae45887e296531ccc449477f913a1dfa593c70309921c023a9c07102a21d4c3c0c89f0f012b9636b8ae50e052c9639d88af0e052c8e11888d096430dc41a34b1f846a234258ec02700462c5a58dc897153e184a58cc3fd00d12c5e27b850e962b0c5c1864b1386ae1bb2588c7350f3d2c3e2df84850b092c3633d806896172244584c8a511452c1e39888a30dd92c162a586e49587009c0118ac296071cc442b4b018b4a1c0a57fc59f0a812bf655282da8f831ce43e04af995f2207257dc73b115e1c0257cc73115ef224436b4af595ca1b5a579c73710452bc64118aef90a21efa576c80315d7229440e4ae98d22112c3808ae310012b9e34886db0e022b964478ae3916222ba570cab9111d2b7e449889510ed23162e08546917b10443084221900e21ec44b4001918a000445e807104421d543cac88d0f291f3e39d87ce95bb231c45f83a50746021256dc2c315b3009401182de95af10ac5604ad584722b3e567879e95a70fec2364ad18e6e2022567c735112e1b6a566c4190a5e13243084acb9056225445a4ac98eaa2b1e44687fc8b6713fc2d984190a5d2b162048610958713e42874ac18a92150a552c6d9154a1ee255fc317061d2af6215854f0a851ea63c2886f0f512aee3db8ab99162215255bc54b0a812ad61e7849308ee0fb4405889d0fe12ace450886191622182558c5ef00392abe252827b00d12ab62f38aa8955708cc42a88b10f312aa62f4801c954f09341a44aa5914a2242551c0f701ea299a550c7c9153f21ec42d4a9d816a143254dc3ab0b961c4a54cc18f068d2a5e1a38a95837a15fa549c1630afd2a4607882fc951f084c17d4a8d8a6614344138a8b8e76206a544c58d00d12a1e1ba8a728e8f1d4c392c0550e4a1d1a542c6890c251c7e38f8008950717c42f9801c9503002402a871f113a1d1253fc6d905f629f64478a7b91621f0a53cc8270e76223c3694a77881214ba53ac8550c2129ce33b867500d129c62428a6f8b8a15f2536c39d0e0129ae1b186ea94d310ac29f4a678432086c532c00900e21c8c44f875294c71d4c0384a61816a02ca52fc6e914bb1ccc4534a5b8212150a52cc0db0a41) (q (ReplayFast.packedGroup 6 0x1cc486859f0aba31146248c6f12fa30d44ac8733062e31ec3878b1518f2045442480d50e620bb44518c7498cb197412e4733986a25646248c6500b6016402b895507061ccc4ae8b470aee166a399cc6513020d8c61a895918de25f42ae859f16260b0c45188a70e621ccc42487bb012602442ec85db09de073c4b0894d0aaa0c64635c143016a0b7261ac55d18de25f46328c49188a25a42cf807700e61c3c2e78577130230d463c88490e62228c6354c7b8126024418d855918b531e604980910bb2176c27781cf12c225342aa831b18b530d64c08097012602444aa8363058230d437688a11146229c39d87310e66209c42487bb0bb2176c16e84ef039e02d44b0894d0aaa11ac09d840901ce14da61ac363186a25425a7cb4f05b530d661a897112c218c44ba821308261bb4631861498ef073c6028c670bb531d61a78c650dda2602623cc47027531ce1ae86ec98df2c2c6374c7180b6015c2cd4c6f98ca2604374866712e231b62f2897898d72c4c4ae834718d30d3c3764c678c4a211a632cc450aba01dc03985890b9d318e55c88a098c301cc486812d015a044a62fc8af18bb22c44394c5b81b6050a62cc4450dd9315e3488c38988b3114624cc490e3130b6616897898ab176c3768c5396122122628c09301220424627c319028131262ae807700e616242e94c4580ae016c2e0859b0b3e1c544be8b3712c23114624855d0a92025c04980910282050c29e8c478a321192622c55d0b3e015c02d85c10b361c544be8b3712c2152404b8091188e311436a888f0e7621546278ac108ca043c1fd8ab10c75313e204842b12ea18ec2f28c4d92f2312e3448610988f157404b80910a92311c2364c458aba015c02d85c10b361c544be859f0daa224c399884b184225842a4859f00ae016c2e0859b0e2a25f46228c4998222532622c59f0aba015c02d85c10b361c544be86d511261ccc4258c2112c2025c0488c4508ca311e1fd8970988b024c048853d186204ea621c2c105b51cde39b884e988303541784c3f82122e0261ec3bd0bb530c618f80db0641157602d80570aba30c42e08596987719741a64c3995ea1bfa619c34712b930c64c2855d0b3e30c44b08c3312fa1b4c447873b115e2ffc4bc85eb130a167c4ba86910dfd30ce4c2859f0a9e30a46198974986f216439988b50dfd30ce34886ff116a1ccc42c8c33186b18dc4b84c33812e0244562846a98633084423873b115e30be6178bff12f130be37f8691185b17ac4ba4ac9959201c259bcc21166e1b4a615c73b115e2de2614c097012210ac31a854f08d5309e2a786e4984b073c2ed4c238426184a610c4ef0bb12c0e10986cf0c262c0c4414c1f87262de417d8c1d916a1f1e44a87c6983722d45c8c89510b11b665c886d89833016c02b859c8abb01dc03985d500b6015c2ae859c982f0d4419b473797ca1cdc43e4c0b905e21443e5455d80e601dc2e785771816167c2ae4c15802e00642fa4bf790522294441455d8aba2fda609c21312a1303e1ef83db08cd15764b289690da2157436b86d109ee025c048890d1196223c448873b0e62209c40e85330a5e2fe428580e7081202d41f180b308ce2ac4607801d0bce18ea607c5e912e12ac648688cb0bda2ac2605c96512d2303c4be8c0b0b3e024c0488c11129a04ec5fdc0b517f530460e786d70bb62cde59b8892981f01dc039805b00ae175438a859c981b0aec11b4c0b92ca167c03b807300b6015c2ea859d17ee039c4b484f714f214ca546c4f715193026312888e980f02d406282ed12a93016078853298070aec3624c0189ee142a5ffc68b0dfd2ff6204846697f71b4c4488731103a2fe627b850c8e8b015423b880b0e892fde38a897c97eb073c58f4bf3891616125f8c38d16011fb60e783c28e731ce43f64bef8d3618425f6c68b17d716ac37f46f189ee14345a686f097d3073c4a64be789de1b0a5f2c4ef0d952f8e34d861297c3073c5efc2bb07912f7611783c097b7036c1784bd98a021c7a5ebc0f117ab0e1c17e4bd38cca1bea5e8c2130c292f3e27d84fd150129f653e82fc979b02d41774bcb8f8622c43b94bc985921b3a5e3c34f05d52f161c28312978700243c98723913e1c8a5e0c1cf07912efe06081cb02452ef60e687478e8e01c2137c26f04d309a41e04bbb881214d25dcc0f10a692ede137826907912ed63cf84429767104c27786c310e629d64588a7497630b0417e4baf8ca6193424a8476975b071c1c883c6962f031458b4bab839e177a5d4c35107852e9e0e78126974b0b0c1a882da97471d1402a4b978b3e16945cb4ba186c62e7e3768b0b96161b5a5cec73111462dea5cdc4f7173303142864b978afa25b2390c731114629aa38fc7210e3d2e56209852e97232e4444c4b9391562e46579850c971f031416e4b8d88ce25825c5c23f048e15bc2b68147029a11d42388a808e0b0e34382480b913a202a1bfc3d9094210121bec37f00c60df25c4c4ad07fd2e1e2568404970b01140944b83945a152c50f4b318b0a15f42a380b10b1e0592544c58f15111ee659887b8970315342a14b7f96521b4a403c87b100d2df657c8b1c96cf16842ed4b5184120bea56ec39d16892b5614783c690072bac448452b846214ac468479d87261c0239ac3fb0a4114ae012802105762b52223c6e9088b2b8c45042358aa6) (ReplayFast.packedGroup 6 0x232c4868c12988f05dc2ed4c458d36308a616c8a70f8e0bf259cc7ef0f992ac644a88b50e01197e32f8968955b2a7c3084aa9919624345544893803202c45f947c3962630b232fc65f0f8615244b084ef0a9a25343698b391125216e425873a8cbf2ab434b855d00ea01cc03b805b0cbe216c6228c490761216e32f8c19155a1b4c44b887b10b617ac4ba89590aba311c2a384091561311e465890d15061a5c2ae807500e602c42c283b10cc21be41a5465f955a25643698893112a22d432f855d187226143898cab12e130e653c870095cf19841a64a798d2229e232fc65f15cd304e0f68a8304b92b9e1c989849563304c30a4aad8f8615743fe86d3112e224c43d889510b61f9c42588cb121a2ac42a3810f15592ac64ba890d00ee102429d83df0c2a184421a82090aa20c4c4a68385039e1784427c6bf078d088611084428ffb178c4b847c38aba232c48687fd13021f0c2a0810f0da6224445288a318f22a0c4bc47c38ffa26043e189750da6224445288a318f217ac4bc47c392b2213c07387fd0aba14fc55889850daa223c57388b10d0e1f0c389838505fa0b24616cc7512b92b9e2048959112e21ec42d8c130c2d2ac64ac86910da6224c44a88b50f39213e2ae85408ffb15742a087fd130a1574369889710f6216c427810f0a7e10245588b4b12e9213e3fe89850da6224c44a88b5109e1c045738a798d1630b2427c39312b12076039890d022602c41a347fd8aba1a5c2c489650da6224c44a884b111e22c43e187e7112e21ec42d8891114a207429f854101ce1ff4084810312b2213c17e865f870a0e1c32f895c909f232c48686cd05820b24286895512ba02d41b882f107be079c00e47fd80e6243403b805b129a1ff40898019016216142458409039e17842778961085625d432d86110e261afc1c283c68ffb1024465890d021e073c2f084ef12c210ac4ba8a8318991d56277873b839e178234bc05700b6165c646896d012e024c048884f12fa1a5c4b484ff0b422cdc3698c8b12c2223c4a688b1104e14bc299840901ce311a34bc55d191a29e4465805b0a7e150434b897514d210bc2008521015a2ac234bc55d191a25b4638884f12fa1a5c4c2853f08121504465890d0daa225c43d885b0c221a1c344871312f21be439d810f15051a5e2d2869718ae25d234bc5a5166e25843068a6912d213fc2d28b371212021c61c86d30d321a5c4488893111e229444a88b1106a212c45a88270bb61c0c0cc80710eaa22343fe852f0ada0f4c20e4c33882630be297861118532a7c4164be990f21fa253bcc950781213e6388a79191a25b42ae80571196016c37c8715130a16944278969156e32d465c853f081229dc4ba8c29085e100429080ad025a318418b80de94ef2d2c60d8702909f31c44b68715130a169437c8c8d09fe213c61788b5116622bc44a88a5116220ac41a87e30ade05146198c2112c229dc04b809301221194235851912a20aec1e386df02862fa2617c96d0b4a30ba427c4ff0b4a212442788a510a220d445c856f168a05146194cb9996a14fc372840912da169438188b5112a21645a5861d12e9329e65388a694f3015c02d8a790b3532de5858b12994f2254415852e991f18dc5694c33870a0e346194a79994e2584647897d191a25b42ae80970122015c465890d00b6165c1fd8465081232dc4b484ff0b4229e42974cb787f6108c2a08521015a2aa2653cc8f12fa1be46558c8d12da157402b805b196e165c65387130a82320c4a681090e7532de647871a996b0e140398057071a25741a3816701621502569c09701222b4a647c96d0bca25e464786370c6225844ba89510d1213bc38a89850b4a1bfc15d8cb3916e32c6364887990f621e2647c5e512f232344b6855d00ae016c38a89850b2e169464785e307f6243403b897516ca14fc5ff8cb112d1323e38a80970122243403b846d0bc6179c4b084350a7e323c4b44cb1916a0f8c1fd889512c22014657c413195b13bc2214cab80ea01dc2f285e30d6932a636988030a15329e6498968994b13fc2d08ca388263084577cc670a5d208e4118aef05b932861c68700993f1a442098ae90dfd32760788c050726302c17e4c9b85fa2a8c17d4c998eaa01c264bcb0b18f1325615d8950991b25b402b805b0b2e166c646854d0aae15644b4896112fa324e2d08b369923212c6104c8d991a25f42aa854b12c225a438a8c8f930a168427f84ef0bb2212c427889510a220ac45c852f17fe104c6164c8d929a1b6c64589690a92320c4b04c8b912622544258c898b423092643c5a51849321659f85da99071b6c44984ef1673073c59c4c818bc231fe428884e8e7725641c2855d0dae223c39d87c3104e31fc4b4854101ce0bf4160895519021484178860112e13206039890d01b603540894c7f812e024c04884ff0b423044299852f166e25340738409188e258263ec5a1182131d602d805718ea166a63cc6670dd131d66328c6f8bca25c2632c55d00ee016c6228c498032058c5f94c45921a232c556caad12e130d6232896095672acc32647318e6230d2399c32105d9197e32f855d00ea01cc02c80570e260d141a3873302ce005c632473382c61cca61ac8a30dd1197e37c855d00ee016c02b859b0e261ccc00c81630b0a0d3432f848a8e6701dc03a890d11962ac454186b48abb))) (q (ReplayFast.packedGroup 6 0x1c63ac80708e971d5c03840558e9e01523a4c74900a91cb63a5805480131cb4004472b8e560022394c72900111c9e3938008954700d45514a67806e299a628c68916d903ee01a80fa8197008c06541f9804a07e20fbc02503ed03f601a80fc81f300d407c421f806e087a10ec0370439106e01c841a883f00e420f441d807210721f6c02707d92ad60138ab48093008402440478042011a025c0210095032601180c8971318dc6134b878aa631425b2c04116c913d60178b8889e700bc5c344f1812e13ca21cc041087110ce0208432886f010421b4435808210d2201c02f0805013e01d804e857f025c27a42bd812e13c206fc02b01bd038601580e081c700ac0714095812a0af20e9c095057d024e04981d2809b00ec02641d581260752089c03d0225045601e8114823300f408c4117807a045a114c03f0451046e01e811a87ff00bc1ff40e5805603920e8c09303a108b601f822c845700fc1154405805e1012200c02f0801101e0178406840b00b41024207805a081a101c02d0405337e0158cde94ef128453b437f805e0dfa5ddc30105fa08243668bbb0c5d340e0c7859d1a03019c1c14cff890a15f267ec2fb183a1c0267dc48509bd219e43d88668cb319642c147bb912a1eea67cc5b51425218e452886299ef0fe43054cf5836e0d1a679c25306891d463a8807099e309ec12e436986d21bb2677c299052e0bea1cfc39f0b621c0a676c0c106d20b723a6c05510861d32675cb7f10ed33a633386ea98170b0407882ff181614da65eccbd0d85339e5ff844518f11f763ee80708e471c8c00447f5911a1fd2672c28d05160bea671c257068933863668c048fe7227c3f94cdf815e05fc0714cdd83d20d1266dc5e50bd209741a24cd998be1b1266bc0f1132133565658c0499a709dc1a24cd18d0e1c4a667c2190c2533362d28ccb8d361bfa664c2590689331e3338a18998b167c29f4cc38b821c4a570cae10da53176361885598ba2152660c4ff142532fe3628cbd8dd632ee58488748cff01c43a8873c8cfb19f4033867e8ff322743fc4859912a21643094cb9844a0c4a595c06500c61a021dac1b9037a2ada1d9c3b500fe0eca413cb2b104d311e453884b188e1bb240ec81d0e012ac65588858996b0a9412e4c958b2616440344c8f8b52177c25c852e98f70194033837a98db0c640848c6d18eb0504637c4570a8531b60c281d103621502632c1bd076d315e27786890cce1b0a626c6d515c2185261cc2ef05d6062c0704c3586ae27da60cc2c9180f0e1c17d488391061b3a415c2131056184259dc03f16752fde015802f0a412f2616182c113a92bbe2a5851e955b25040424aa98372151a541cbc917ee30123a8c89d0ea129de1ec848a92bb28d42aa8a02915f1b3c5fb852e914707d41af82c505b5207e03880f90eae21bc3b747fd870a1c4a3bbc2c305b515761d3831287e31ff44ba83f1103e015c34b855d0b12259427b88cb00b61c544c285ab0d2230bc55683db08090fc640f80570d2e15742c4896509ee1ff44ba8527012e0244486807707e2258420988a3130a1ddc2d58aee91471c542ae481f8aba1c5440f482b95420bea40fc0570aba1a5c2c4896509ee232c02d89850b561b7445188b5115e2aa444a88b107c60f6c1ff881f1056211c289855b0a66176c08f894c91471ff44ba869117d6015a3e1c2c1152115764c087fd12ea157454186870d22261463a871312ba0e141ab87c3114622943f28a76971b0aec36547c38f862602541c98112e22a0c42b88a5114631e46364a838ffa25d402b8a8316da2582541cc19150625c2556c097012210242098c3487e318dc236846b07e210e2554c097012222d44578895116220ac423852f184210245c64a838aaa323a53cc895103d297e2858a5f103d1f36361873110e91dde4c285ab1841015e4b4855d0d2e015c63787770bce25c23bbc54700ee016c4498aa912e1197e1b882ec80af25a432f897d00ae153c486807707be1ff421a40578cbe25f4541871512d2157432f897d0d2e15043e6810f150614fc2c4896518a225344c280e70df2073c02b8385060e301c61c8123116a016644a877680af01cc02b88cb121a01dc02d8059189a0d140b247cd930a15744b4865f12fa2a0c29f84090a8201d4039895907720e4c37c87cd0dca187461c8a7912ea207655688b68f9b26144ac80e7103a1f3417e481d92b20b04164895512ba0c6c40e47cd8f9a1fbc45d8c3895072a0c32f897d12d2015c02d854b0b392a0e34b865f12fa315c2ae89690a82306463d853f00e6015c465890d00ee016c64a8103189a2a0c6328164992b150403988cb121a01dc02d8113015a14842a080190a7e224c2f28401089e0c743724c7b8d2e306432f897d0aba25a42a08c5700ea01cc486807700b631ec4a68113016232544c288930b0a196c3898c75076132562a080b112b201dc02d8cb5070a0e7464a895c996b150405880e71302256437e807500e601dc02d83b9039e32544ae835705920f0c59682fc992b31241a68c8d8cc21612616c2c1185a2dea645c1e70be931c61b180c516f6229c44a881f0f760b74630c6cd0a19315e4b4865f12fa157402b805b0b3a152c55b810f0d2e25a42ae853f00e6015c465890d00ee016c63a8165189b2a0c1ef8bf2900b22544024c138a9229a202cc07500b2) (q (ReplayFast.packedGroup 6 0x22843dd87cf15c60b7419b83350e0202dc3a94df7915637d663f85da9be7026c28185329be313942ef4def8a9615644c94ded8046008400081249bd727644c88ddb142137a61fd851a9bcf1ddc1ac81f11501379628180a30a65378e1fa851a9bc30b0c6efc7ad114d377606382e09bb7154c6bf4dd985860d6c16e80bf02a1375e27e80bf0a19375654f878a95d316e45748b60897b16bc25e4dd38d22272a6e8c1cf1311373e2d58daa9b9b13ec27e87229b97153c2a04dc98ea232643938db31745371e3e288b305fa1c0c0738afe9b8b03d438f4dc386a22cd26e0c4f7145936fe1c389e89b7b208c5fc4dbb8aa210ac2a14db9844a10c46ce428f851e0a5c1194db78dae2244575875119322e8c6d987271b6b13f405f86d89b6713ec1f4850a9a6f0bf46778d3701f512f625e85d8970f02fc28747a992b225345c38968849705443d4824a9b631a2c51e4daf8a9e11b26d6c4fb0f592cd606287ed166a0b726d1c38d1b461c0a6d5c4f70a6536a61a88da7838e0f0a6d2c0f1130d368e45a87bb06b622cc3e882c3071a0d4419b83350eee0b7404e81db0f1f05443c1878f03ed368627b87ac86b70b0c1ad8d9f818e0b726cec015002200fa6cdc2dd02e20cda6ccc64d092a194a3d2c7810f4a092c19c809d02a1365e022844a9ab722ec39c88b30fa222d43dd82c3071a0d446ad475385261d4a6acc09d1ab1365626a8a769b27084c60f4d918f6a22ea1acc2c306b1363e0f881f5179d363627d84fd0e3d362e2cf80e7156d362628387269b0f25cc49b87469b0b01145d34d83978222fc4d0831913d136062a68d7f821215026bec505102935ee108820d14c935e62a6851a89d313a42ec4d7782120c321acc3591aeb07d416d4d7385761b226b8c4ef141135be2778d5c9adb13dc6994d6b98fe17625a0c691168230826b4c3ed01921d9c3fb4d6798ce30826b2c4f7193d358e56586fe9ac31ce445d4d5f85760f026aec6310c6e281a6adc2dd066e1fb41e1816f013a06546acc15101961d8c3c14d57873a0bf26aac69b102a22cc37f4d538ebe032a6a8c2bb17c9353e3358ba29a9b19ac3924d4b859234ca6a4c0e70619351e0a68a809a8b13bc2244d43811e022c2ef4d4194461684517496d92da00540088013105d227615d889c9a7f0fb400487f69a7b0b0c40a4d3b8faa21845c5864c9a73065c051816f029d34de3b68c989a6b2514699c815116534c601c84bf083a00243ff4d2f938e16844e24d2d942616845084d2b94f220da694c78114c5349e27f85329a4b34942d285ab1441349651685a11471348e16482fa849f093c3314d218b92172c00a4d1f899e13642354d1d9a220f7c2a14d1b870e0d5c1e04d1989da139c3a34d1793ee34561c383369a2703c429b4d11808200f42a14d0f9332315c4c74d0d83760462278c4cf09e1342e26c843892932524684c38d0e05341e344864a9a0b06dc0b2494996f227524a2c39d0e05250627780450891174603f85d48b9b174404085cc927b01f403c85d4927306ec08a493583ce0baa498c091009d24b63338a3c925314840c6851a924b043c186490d802e2432490cc731391247652e86ea923301940b2489f83ca227a48ac989063226f2488c9df0632265a486c0d512170bbc17682810409240e24384810aea100428d48ef8aaa232e31a86e49187155c372810918da2b0409f84510a4122fe1c383c091631554452c6370dc9227e13b8202913b0b241c3821305f6225659683c0911b084c11b8c0500910076475801c9117239c445488991b62222443c903110d221647f88849107241c441488191f6220243dc8e310f521be46b886e90a3233c428484391ee210a41cc8f3107120d646988349067237c419482f91de20ba042c8cb010920664658818902f232440b403b805200ea018c8c100611f8600f87e0809f00a4027404d80520132024c0890091011e044804680970224025404980660122023c033008d012e019804a810b230c0424015802a0212009c013010900460088084803b24b400e488b92520072444c91d0039221e4a2801c910b250400e488392920072440c93d003921ee492801c90df246400e485192220072421c939003920e649a801c906b245400e483392420072417c93100392066486801c902f242c00e407b80f6007203cc07900390106020801c807f00fc00e403b80760072018c03100391f8645f801c80fb01f400e403d807a007202ac7e100a900263f080088ee31f843b847678fc21d9a038c84300e11cae421872a8e9721bc3a5472d90de1cb2394c86f0e51204643788108e8721bc3a14727911a1c9a3c7c88d0f1d1db6446876c8ec722343b14741911a1d023aec89f0eb9203644f880c8f4b227c3d24761913e1d823d1c89d0f451da644e87688f5b22543d64815914a220a3acc8a50eb105ee452817a8fdf229441a47d1914a1f423d5c8b10f551f56458883284eb1fbc13a474f8fde1d3a055c7ef01551ed63f787d48efb1fbc3be47b390a220e23d8c851105d1e2643d8788853721ec14d46cf91161b3a3d7c8890d9d1eb644286ce8f572204367478b910e1b3a24ec81509391e2640c849c8f0f205c24e42d38f6a0b4a3aec7b305a50a6e3d8829a84eb1ebc13a47598f5609d23abc7ad04e906a63c581a882f71e1c0bd474f8f1205ea055c75d0155) (ReplayFast.packedGroup 6 0x8dc1078211122a232c4e54e19839e0f1a703c2131a45083610686129c071a2c34889cd0bd6272a700c3d9094210026c7c57f1b07388c291404f809e32b637387188f7b073c1b4cdf718e5066e2aa8734809f092c52b871b1486363c2cf89bb05760d444c18947120a0b0c02787bd0f6e1efc599887914f6189457987e5117e2f041e48d83078227a44d081c1039a066c1c482931262283c7278be51a4a28b42d48e0919321db41b48a1f1bae32b460080f907d614d4392843f1c0d0da62cf832506d215642c4857f019e03640a081b302c9013e4dd83510eee07c416182dd016a0d646c7859f06d2287c1ad8b8f017e268402787e70fc61f1c6fc8cad89ee28b42a98ddb0a8227a40738bd4809f26ec15d8983128e24141e483c1009e066c2eb83890ab6154c5078a2d0b5238246e487250e4620841f5840b1c050da62cf89bb05760da42c48d250a9614fc027852108121f9c1f183fb100a32b45074d8f9b1e290a6fec7410e91368e2c4851a9b1f26ec15d83511b46287c6c787b7166618943f288bf17820f246c189e9134207041498931141e393c51684f70a5e104c2f18a4a9b1f368c50f89bb06b60d4416182dd0eee2e3c4d08d8f016a0aec3d588470fc63084027855b141d363e05a89bb05760d444c18947120a13dc6c78a2d09da154c2ec8dfb009d37ae1c4838b14c9013e4c28bc10792360c4d081c102860a4c0274da393760aec1a88deb0f6e2ccc31287e5117e2f041e48d8313d226840e0855905261b944988a0f0c62050452580e70212368c5164deb8a1226ec15d83511306251c48282c305ba02d41b48589147237ac0e68d5b079237ee39c88529bd70d6415d83511bd637e442387e30bb2176c1e084e709da071c1c487469bf30b0c3d54deb86a21ddc0f882c305ba0aec28385051bce1ca427687650bb2032c429873917810da615d85230a3e15644d08bc10fce20141b44de18bb2066c2f04ddd89da126c3614dd9816a2a926e6c40b1b8d356e0e685da9ab30fec52ec5490a35246e04d80fa86d30f8c1fd8e3f141d0b862c4851e8527156c452424b8586092c1ae82e1129e244c6ac89ab18e6229c45087bb0f9e2b8c1c68e01066e0cd43818b270e0206841498a630f023762181c4ef13510b86125835d0e360b0c6ac838d1c02246c1b48c73114e228445687c70f9e2b8c39c83370e062d1459387010342167c18182e1011a22fc72b4369923638045098d5b06d21c0c5a28dfd0b3e37aa48dc35d058629747008df91c850c0e01a8037121e24ac1818ddb12350b8616188a10f9e0cd41498337114e1eec170874b14c61e146f084fd1b9a05440f88ddc94bb2e3c52e8c729bf338641618dfb1c02249c6fc4e579296255c6ed89669c93297416e4e1992c6031470c4d5984960d7416185091c9216942d8838d1cae0da463988a711421eec3e782dd1ab20cda72bcc73115a395639c8e129c9314241c68e011c87356c3814dc78a0214ba170c023004a0b826d1c4130a6d307e6108c5318e52dbe6398c530bb1230e0478d188ea718c4372424b8e360b0c125894f12260e341a888c313562dbc2cf85a50b5e16ac4d68dc3130e154c6ed8541134a039c6e382fd16661f4459c835b0ea622ec3804b6f871a0b0c38188b516de26bc27c87ac96df159c1618351071a1c0c45987d1066a22ec39c88b50f761ddc6d482671b45230e38d824b13720c94461859f0b4a16ac4d789ad0b12152c55b857f0a3e06cc0588e2301b20592461c50904961c6c1c6891311a20b0c38188b5116622e445d87bb101231fc39c8e33130e156472489af183e269418c88c3126226a42778b6f135a36046bb81090a860ed47174c1f85860d441c687d1066e05340a38335183e0b740ee8e429187254418c88c3135a394e27f88149c9314242b38d5a92d70c6411a47a589ee14ba125c2c304960e341a882bb07821f9c3f287e30f761f4457182dd0eee0d6419b87030e022c9c0b881f10342169434c868b125e25ac3d28a62849739241254e518ff6106a727c1090aa60502465c55b1195313e0848553189d092e2b382c31a1216c41c6835105761c041e086990d161f9c3f287bb0fa20d6416e8777066e0cd404e817103e2092a726c6f50af929a62a78a6896df13fc29985df01ce2dba725c7d5108d392645d87391c8f0e34722c3511abd390e065875f1afa1c7a720c4cd057938fe2778d969c7b34142c14e3b9262050a71cc5551bd1389e713857c8ec71d8c0654e37818e2fe271ac4ed0bb138ce1c68e3186a21fb2717c4d90ba538b627586690d852f4e1a78bd29c57051c2b74e299c46160a713c1b70b053896111830a9c4705fc05780de9c431f443f24d45807200cc6a289228ea70b0c16e8337066a02fc0d087529c3f19cc37d4e1d8e720f1a70dc38d1b870b0c6e14e19811e022c04485e1025201644254d578592355a70bc4990e8d385607385409c270d5c3f64e1192aa004400a801310dd383e08f85da9c0316947004e0d888a1c0a705c4e5081e1122704c1a70b52298a703c1f506b209b43dc8238954b2a9416e4e05802620d2701c8070885366e009888486d30b0c1ae8369114e22843dd87cf1b3537f66fe8e018e0622cc6ffcb0918e537f649389630ace0b0c2d58c731bf2284458489910aa6371a6fdc36914ba33b26fcc5af0b620b0c1ae8c73114e)))) (q (q (ReplayFast.packedGroup 6 0x184279ec6d50aa2238c2778efe9e77236c1608f3b1e6e0bf279dc7c70fce3c0678083c09e731c5447f4f3785be233c16a802b0052039c09d81390aa60c7a79ac05d03a20b7c46782d500be003c006800b110e0e0c0428f350aa62e844424f3585be233c01580290276039c1b188db0582003c006800b106a0bf43e387e71abd3bd63568ef4810b236c02f800f001a002c1c2838710660d140428712973b2e743f247958f2a087a799c2ab07713cc612b83a906993cbe3d687e69e570d8c1c982c1116a22ec3dd87c70e720b6c17d822f06c60f02794c25d06953b0e160839101ee0bf26cfc3611b3d1bce460801f05f2076437945b98b72103c2974eb9838204ea5d4c3871751021615280850d52097270bc68b0e0133b646d85270582003c006800b01ce046c0d982fd03720e1c5dbc347106521060d6811a8de7102c39142df801e003400582df110a073c36b889b0e721bcc76183c68de7002c006800f0de6221c16f88850dae226463f81cf18221784420888b1e3620bc2d0801d17ee152427788e29083236c1c788c911820e44007800d00160b7c4428c11039e1b5c44c8c7f0bc212ec3a58841072622445758f29173213e42de4aff8b423012379c00f001a002c16f888511b61b5c44d8739113231fc4488b331612073c160836319da0b6c3f68bb7071e0e440e788c91182007c60886f30bc212ec70b42df91b60b04007800d00160b7c4438d1315fe222a689c363018a3c9257fc8db15fe0e441c7800b001a003c16f888706c6073c5fb8eb90aaa23ac4718d1310963bca6f8c5a91be1344e07882c11192230400f87bb0f8e202405b82db05fe102c0ec87231c12298c2078d1295ff002c006800f05be221c1b181cf11b60b0459a83c311161f9c75c87c7152223aa16fc00b001e0034795801d05be153c4718f2d1d72239c06281cf001e0034005883505762e141e3877b0fd50b7e46d800b001e0034795801d1d72239c79682c1166a0d841af8715120e03140e78f2f01ce03b407482df15fe176a16fc8db05822324460801f1096211c4298a790f761f1c571873905be0bec59383c703b20acc6e44f2d9e5a236a797c00b001e0034795801d1d72239c06281cf11b60b04091877314f60bf4796c3931d953cae46d82c1001e00340058f2911163c6c41784ff0b4232747654f2991b603c40e780c502461dd45758b9a9e4f0d7c0d34823818a208c5cd4f2585ba1eec791c8a716f504960928bcb05fd302e2098c0a9e430bfc53d88469e3f02740a74f1d85420972604c6d7181214d278dc02f00563bb23ecc72d0fb13c6659c82fe9d1313e47444f1781ee14ca78ac5470a9210d2744c0c51d113c4e36a8f118f56223a77dc00f001a002c27c84f71df52c6e1098b1b0da92c0e3448b029e1f2324460801f039a071c68c4f0d8b3e1c4a6d4c38b1b5105de1e38177078133be1598cef0d913c2e24b8c009e133c1c1e1817517f13c1e0bc8bf89e0b15442a04f0397a60f02780c2bb11a53bfe44c8c7f112e21e436483bf0bc13bf60e385da9df700742e0882e9df30d5c3754ef78b42308277ac6af01093bce27785e09de3222c777c54d17ed3bb62c485229dd70e4c17d4ee98dae2212773c0e7038204e2772c1cf1dc70f0c770cb7f0fcd3b7e56887ea9dbb017401580291db7050c09f810703a13b6615d82329daf0aec10982329dab0d8c16e491d923a0b7245fc2bb117d3b4e0a1813f035a0742651c4f7194539062348e4108d93b460e78b9b1d9f2da42ed4ecd8e2a221a765c715120d3b260e783630bc2314c3794ec7915631fc6124ec59c063082761c2bb10693b0609c86e102753afe0e085da9d7b13542c14ebb836a0ec275cc54b17ed3ade0d881d09d6b16ac4a44eb386363ac606d82ec9d5f0d3c178479f8f3e1122756c21301e2104c0228bb9105a20c4588877d167208dc09383bf06013aae20b841914c93aa61bb837900d13a9e59c86ce9d4b0f5c21c4ea3868e09e41a64ea186ae227274fcceb0d853a7614881dd04913a6e1a3834b054633c20e4c36703920f2274cc2fd1d020e443a84e97862e2afc18580ad074a045274ac3a706893a4e1d781149d230b1440a4e8f862e0c2a0d3c039034d3a362a5853e834f1c940d34e8b90aa1b12744c35d15e30b74578850c9d0f172435687129d0b06cc0894e838bda17bc44041a7898a069c5314e8185fa0a5417f440b8a02102c29a40b7816e0b1c16e4b198a3e14840c78b189cff0fdc52e4e7d8026005401e4e7b8a021c8a73cc02b005e149273bc54309b22d9273ac4f90add39ce0628aa49ce31df44184e6f91421f542b64e6d8f6a22b2735c14d028e032a734caf30f5d399e15983c09ccb13dc4d54e63889e0f5c2004e6197222db272fc6ff17fe1a445224e5d811e02343644b0d8cf22c3272dc039006a14d272cc7510e7a012272bc8b316122c4a6d3cda714c5393e33686e89c7f0adc365411f901229e46d5811f17f1380e62986e8809f013c4e989a30e360e3415d8e3f0b3e16ac4e28e4f138213bc7018cb399661c02701ce0313a5393e2a7853f081210ac4e586911039390e45a8b91169538fe1c68703116e21e44d182bb1c7e13bc70186c89c7f0e3438188bb0e72268c15d83c7038e0f041a983551c32262445b8879116a2d5c4a9891711aa270470186c909da3464392873f0092) (q (ReplayFast.packedGroup 6 0xb7c46782d5005600a4007800d001608bc419800308161bcc1d5879499a30aec647c4ef0d911bce16a800b001e003411788330006102c16f88cf005600a47608c8f0de62ce444d800b001e0034117883305aa06cc76e4c8f85aa002c007800d045e20cc001840b010a0b7c467802b00521e5608d8ec08de70b54005800f001a08bc419800308160b7c467802b00523b04001808511d60b5402f805d1e6a33b2205c05f00ba07440d781ab1e71000e005800f001a08bc419808511d60b7c46782d500be01740158029110a1b5c4478899113629ec63f873900061d0c1c2840b11161bcc09d81c103a206ac2ed8ecd068d1bce001800b001e0034205888b1cf2221404288eb0dae223c53d82d500be017467686f90705102e005800f001a08bc44288db010a23ac36b888f14f6226c39c80030e86323c312889116662bac16088c91182007c27b8d9f0f2a0bfc6d58535081638245fc80bf18021bcc1f58f2705b51e5604288eb0016003c006822f1066221446d86d7111e29ec44d873900061d0c44c8c7f05be233c015802901ce0be409d87951d7d1d0e46d82df119e0b0402e802b00520bf407387430275323e46d82df119e0b040158029071e339474083c711a7039c75c400391b60214475800f001a002c44286d7113231fc447862514f60b7c46782c105aa000c47388d3063e323c668838f041e0bea668c8db0582021447586d711222ccc5e18d9f111e29ec761889918fe2bac005800f001a08bc41988c91182007c5318db70e4a082c78582fb05fe1e542ec4c8f89ee00ac01485a9191e3b9c6d54bc386be35d2417c3a90689087e20a8bc3043d09a61af826905b51e561c286d7112e2a7c02f800f001a002c2cf85a10a5a20bc3ca88f70e263bd435786a702c209741a6479599a21862205c8db0582021447586d711222ccc6cf84f7111e29ec761889b0c4a2bac46488c1003e0bfc6d585350b4238242d487811932054c56380ab18020f34533841c815702fc055400391b60214475800f001a002c44286d7111e29ec761862505be233c16088c91182155c4718cef071e102c68c80030a0603d417f85330a6a16a420987951931346636b889918fe225c4038891166623244608e0b0e7e34645314e0b8a121d8477981cd077a032c16e440b91b6002c007800d19de0e3c04288eb110a1b5c4478a7b1d86226463f862505be233c16a88c9118200ac014831f08163824531840f1be23b9c29b440b85aa0c7c005800f001a08bc4198cef070a142404288eb110a1b5c44c8c7f05be233c02f805d005600a43b0840b01ce382c09c81d103560d1c6ad8ecd8706168478d882e8817002c007800d11b6021447588850dae223c3128a7b0582230400f82ff0816082c39185030a6616844178f1b0e39382e46d808511d61b5c4488b330016003c006822f10660b7c46782c100ba00ac01480e701ea04e406581d103560b741a7834699df236c007800d0016221436b889b0e72223c53d82df119e0b0416a805d005600a417e80e7063e04e43a1c1c103a206bc0d58bb6873f0d840e68ee2845f236c04288eb05be233c16088c91182003c006800b070e0d441cf888b19de15642ab888511c61b5c7718891112e223c44d81cd038e2ccc4038a7b0e721ddc16e8d2305fa0f0404d822f19ca032c3af87650ea21d0c68cc0471c1533be005800f001a0e7c5fb888a873f0214475839f0dae23fc46d82c1001e00340058ecd09ee2ea66ef8c72873f236c1a8889116661ddc1c3888f14f6348c44d8739078208bc469408585be233c46d800f001a002c7788553110a1b5c44d8739010a237c1c383511752070479d4085810a0e7c0d582df119e3bc42a98085020e0b5401580291e790e7e16f88cf010a3bbc4738ef119de0eac1cf890699df021403f88db00be00341a6834704ba0d3c68c839319de241a68cc2df119e236c160800f001a002c7788553110a1b5c44d8739111e29ec5db82fd03823cda677c2df119e02140838eef11ce236c160800f001a002c7788553110a1b5c4488b331b3e226c39c888f14f6225c54f88790aa2238c0c985cb0e2606fc34386a70382210c2778bb70792333c6778d189de30b7c4678085020e0174015802902763adc2a04edd80be0174007800d00160d1c1c187151dd12ede46d800f001a002c1e18ba9069e2eda69bc54d0a41021616f88cf001e003400580851de10e7e46d839305be0e7a042c8db010a241c1c982df073e236c0428907072601740e882df119e0b0401580290276039c17e87c7116a1c04483800f001a002c3458b2791021794479439f8a4e233c16088c91182003c006800b0aa6221436b8db5111e2b8c53d839f0e022c9c69b408585be233c042800b001e003446d82c11dba154c2a6888511ce1b5c77d8f109dbb0b7c467805d03a200bc0158029027614840738edd11cd3ce61a38f358e2a0e0a76ec0851df63b72796c25706993b76005800f001a236c16087ad114e2dec3678815110e2ce444882fd1e5a3ba2042cf3500ba074476e834f010a3cfc79c4f419bfa011a79fc6d105be233c46d82c105aa00ac01486d7111e29ec17e80e71e7b0c7c09c4edd9e6a01740e882df119e0b54007800d00163cec1c28f2d0e2622143438f3d063e3b7268cc6d5113231fc44b8a9f1192230400f83bf057234646db85df098a) (ReplayFast.packedGroup 6 0xd127aec30f11ce0c327acc2ef05d6062c7ac4f5b85d60dbe1b6836f00d13d66142806890e31cbc4384f57863601327aac55f009a119a7a9c5e513bd3d462e1815f0afd3d3e2a5851a9b1314146c44f4d8f0a053a7a5c9590026004400a88889e93179c2f488889e8f27ec60389e69e8b017416587269e87035406e81669d7b3af42bf4f3f818e356c5b48bf8902311e440887849e7b253400980150022214279dc2c105f53ce62768cee9e6f06e408a4f278316037a78dc68913993c4670382fb05fa084c07889989e1f268c4e589bd113a26fa703ca251c0e27ba780c45b09e93aa615c87469b8f0f346e3400380063aa273ec0031cf92c360018b0c9633000c58c4db9800636e26cec0031b3901ee001807a927b000c49e4079800601e201ec003007901f6001807c807f000c01f4d1180063442020c003008134760018d1c992b000c64a4c39800630e2544c00315112abe0018aae80d3000c0344a73800629ca543c003150d3bee16087aa9deb1fc41f64ef1831e060c1a44eef895e1002774c68918652ed62098bb518953b9e2da86fe9dbb155c06f4ecb80063b2a766c4a109113b2e2a58d109d8306040b24ebf95ea2212757c261050d39e613b825a9c17060c0b34afd85822bf26bac6731071354610282f09a3316ec1cb870699df16ac2ec4ced8a6a1314299428f84220a3c3094ce5800600fc01e82c1058622242ae883291e703c409148039006143a001c00311e52fde0d9811497bb104c5ddc4ff0b4214ba5dbc4350a8d2c9e1048b0781ce0c4a3eec7dd07412b5607785b71b552af627c8ca8920f0d9c37648ff818a007a47dc111062523ae144822a80bf13fc02f48e38d361c023cac4e108cd017e2da8532805f344c3668b98805b16d4381402b89fe1684299402989ee2052007c4f70a69003635485c50e25002e0828322800700b401780290c1619942f288fb001e002c00685e310861a2441a82bb00061b12014c00d005223fc2f1863711c6003c00588350bca23ec421868909de0aec3648003801a002c007802911fe00ac43785e300be0e142f288fb10861a24001887310fe2b8c39c8e4510660e9c3ca48e7854e08aa02fc05f0bca23ec01488ff005e003c006800b005a210c34488eb0c1619944738209001e002c00688430d1220d415d86c510ee2e445f18eca91cf0034005800f005621bc001830b06260c640738851106a0aec362887700b2241c5fb88e6920f003c006800b174e011443d855511cf239c47bc1cf018a048a475c05f0bca23ec007800b001a210c01488ff0c6e20d4471800300c20aec10486890e2a241c2778be30f4321543644085970a1dec3d0405f801e002c006802911fe017c3188843106a221c042802b10de179447d88df8d121a0a46dc2a904551a0e15d8363197d00ae001802b005a0c5c17740618dbe0c2a02fc05f005e0184016860b0bca1a0a46bcb090fc9230636d889b0e72357a014c0290bc623da379c6db112e21e46a84029801e003400588350da2000c017802b005200b430682bb0daa225c44d8879153e1ce437986650c16179431f88fb0d1219ac36486110c26138420482090422119446b834f05e221bc460830b062604cc19148d79e1e0f22379c00f001a002c41a82bb0daa225c2f288790de5233e11583129193042419148c191361ce44478ae311222ccc00183850e02241c1d388df06a22f745d247958e02241a379c8fb0d121b12145c29505150b7e0ef81d905b50a2e14583c080bb0b3427e88148007003c006800b00ba221400186d711361ce4379834f1e01000e005800f001a236c1c3883300060b7c46b4085801e003400580848e871b041e4405d80ba000c46b802b005a1b8417745b98f8e20245dd405d80160034007800311ae236c02e82c910660b7e2dc82df110d1bce00188d7005600b417845b9805600b4205c37105e10b7e005800f001a000c46b802b005a0b7c00188d7005600b475786ec80bb000c46b88db0056003c006800b005a01741c3883305e20d3c1b888870dda000c46b800b001e0034015802d05bf0bc41a782ef114e22b459487390dae23fc18d883517c22142042c667164d017600188d70056003c006800b005a01743e38b390fce226c36b808480bb003c006800b00ba1f9c5948ee900ba236c17d82fd01ce000c46b802b001e0034005802d05de0c6c41a8851042603c447b801d157a238c3f5822f98fe1d520d5cb070fc9021647f82ef05e20c6c1a787ed10a1017646d82fd01ce000c46b802b0052003c006800b005a0bc41a783c3038204ec0e78850803f13e4286400391b6000c4838393003e017467288bb0e721d0a02ec08511d6000c483879511b5007e04288eb0006241c2d588db07260b7c46782c1119223040158029003e08bc37986d711fe15642ad88e711c613dc02e87c50f961f1c5758b330f6231fc3f388b51e1236ac2dc84e904d21c1c07380f70e4a04e453181c115a9017646d82c105be233c1178003120e102c1c9805d005600a417e80e7027207040e881ab19ca22ec39c8bb699cb236c04288eb00062d7c48346f391b6000c48380850de623aa3cac7c7116a2d7a379c88f15c62d7a205c6f3035e0b7c4678029005606e420546f3810a0b7c467805d005600a400581d10236102e09d8139045f1b8446d8003120e0e4c6774003810a))) (q (ReplayFast.packedGroup 6 0x3c7a808c10d00f103fe07f8078a01f21e4362500d809e26fa615cc2b0dd1402e27b84f9138a17044e35009838e230a803c54f1309401640a88b30e11400e1f18a5ea0031a6c5584fff9a1226fa7fec9bf059226f27fdc4a309153fe62d085d89fef13dc7facddf0dd13c3e4df83571e1d3fce0dc83b09fe316142be818302c93fbe031859c9fdb02c40b24feb937a26244df8fe9870e384a7f3cb7b13913f9602b80111cf93f8e4e5802f13313c6e78d89ca9fc3127c2c2857d030612a42ce449f8996127c15e4fdf86fe16142be8183095a16726eacdd518953f760e78ecf17313f6e0c583829fb30d340f4822a9faf13dc45786cf0832105c59c8c9a9fab0aac35a4fd380ae004c00a8011110d3f46234846b094e10127e7c2a91b393f3668989929b3b015c6ce46b380ae172c690801300223d2c01f803d0625092e16a824a8d63015c0bf80688b331ac404186b28b2b165403285989f971bf40274eab80723aaa125c6fd049535ee01b8d7a9d130b0c7444d8791ea361a698c3d31a61261626989849edb17f47b64e7983ca39e2742c0b11d093a0e2f58e829f9311a4266846c9f8f015c0098011002a210a5fbc0b117ed2cee02b8b3a9b3b004c6ce4fc58dfa1c6a7e1c5ab1da13f06091877d10493efe18c82929f7b0f8c305498181e2073c2d589811b9d3eee00b81ff18712ef60e38bbc9f73154c7dbc31b0dc93ed6022823898bb13bc3448c5d18a13ece53a88731ae53ec61d3830a9f5f042418a830e9f5b005c06f4fab869e357a1e2cc39078a005c7ae491d86ba24727d4c357117d3e9e2d78b60985730ac4504fa586ba1baa7d1c3931e753c6678c885e9f43320443e4f9f971a1c8639088749f3b21e45c64f9b86ae3be47ccc8d7117d3e5e0f282049f2b0dc437d47d98fb20daa7c9c67f008d3e462ab851e9f1f02d41794f8d81b6148a7c5cf0d0bb53e1e00b8f869f130f2436085e09f0f078c61c487185820bfa352c8710d493e1605a834f05d93e0e40a88289f031edc16d4f7d8032037a754cc1b0e0d32ae70185da992f09b413983c8972f1c9439f8048967b169437f4ad383c60812558c39304262ac43094a918b4a2de24c2c3dd086926061c9883110121ce442588b5167925f61b1897985820b724bac4f7195125c61f5850a92d30c64372496585663aa24b0c66f05721b124a8cabf077116ee07785bb0a6525360ff82f08eb701143ad4909879a14d2463c0c516f62d3400f47a987262a423a1c4870af91a5e3a185de87e30b245ea43c585de02b461c409787be10d2048c6bd0789021e1ef843880ef0c3c18681eb11cd01d613683c080e7199435e86fb069e0f0202bc05712e1016e5708c5080af325c45a80870d2e015c02d898512d2212c1f8897d012e024403a807300ee1ea42cf85c1184230444b68961129a1544569846d12ca0f8c55e47a98d2e25a42f189750bca25e434483f112fa1ea429f840910332b8430847a9992e22d43d489810bc61794043869700ae016c4c28cab0e260e144b4897512f21a2442587e707e225f42f485e71032025c04880771efa1b4c4a68897039e2a7c2f083c30c2213bc1a7840912c21bec2fe846680b7016c03b85e50bce122c4bc8b9717fd1a5e2f185e700ee149c21c85e5010e0fc44be897512f2025c04886d31122225c5758a9f18a2258423383e307f630044b2408787e225f42f18975192e1b4c44b8a9f11222bac43b85e90bce206404c85e512f21ea44c08909118e1a24308808700ae1a5c62884170b1225946008ddd07da25443f8820d0e3d021e043895092b3167c61040878f5226042fb86fb069e178c4ba83f112fa325c3698897153e17944bc86890c26082430887e70bd2179c40c80991212021c4638b1b041a08444ac82bb07920f040cc83851d560c4c08789689eff058c1a54af995f2007a7bec55102062eda7b2c523019e158a64bc3f116fe25f23d4c97107e225f42f28c9712f10fc67b289710bc625d42f289791efa258431b80970122179c03b87a90a9e10e423385fd0d120f8c4b483f11c72259427b855b129a297c4c087150df626141a786ff1176254439c8be094bf199c52f4f658f523df44b0854f12d2016c03b89710bca179c24583f100ea01cc2cf85a11ec93df64b885e512f2178c4ba8f7d130a1c547b989809efb13bc4b885e312ea17944bc868900b601dc2f3848b07e22e5c37f8f7b9ad622e27bcc8d707853dde2e985409eeb073c64247a98f5225c25e3c3db080925560b185828f5317944bc87a9130225542f189750d12025c0488f7318f22584453846b17222b123d4c9550bca25e42f189750bce0fc404b809100ee1c544c2895105762f1c4b0846d08d617f420484390df62fbc293834f10be1ce41e08bc107261ea25e3c4ef0bc625d42f289790d1217a42f388190132242404388c705761b2443b887317222b8c5f7861317fe103420885b11af525562f189750bca25e434483f10bee18dc4b0895112aa260437d834f057613bc364887710fe2e4439c861318a22f0410987a892ab25442fd86df0bc625d42f289790d12199c15d8683197e2f1c4aa4f7398ae21d45848c789ee331fc6104f6f87b610027b6c3db1ddd3dae27f8d3300593da6165820b1dd50b4e39482d29ecf050c0a080ad02353d962be896c9ec7036c28f4f6188d63a942364f5f86e2) (q (ReplayFast.packedGroup 6 0x44e64d88a3b147a277c4718c1b188944de50c89d9142e40044d54e3d8036005c2fc840506fe019471e857ca26b1c0c3808691221944ce3878580a2632694841898aa25f06f40da8580a25b0ebc1d68012a257020404183b6a253013c4f9511382fe0592846c081211a020c88983b6a24f272c4e289d320564472891c04f13f5444e889908d0102005c2e2857d1d7a11ec0b2817f2246449622d851e96470b0c5915123803617a42004bb589de2ed2890cc51223f215462b511d939627144e68c511381444e2f49112a23726cc4fa8e45139532fe15d86890cce32fa401c8030da5038e09f8141030a038a88cc9ef09ee27b288bc45b089e14fa889d08d0106020400d8017080a0dfc0328165076e17142c0510b88262fba882c701147a1a6c51d508d8bd244142f78ebd067e056c1a1908d2226167c2df85f3222e0fdc88551179486397c45a8b91147a288c51d911598a22812889cebd067e056c1a1857d08f6442e03481e722154446521910f8b56288a886c5ab1449442e0418095050d44162f491049dd33ba45165109949628944d98a4513322fb46b09082a20f40ac6284d0f9a1e266a774ca0f14a23ba45255105a11a0dfc8824c37947a30dc51d51058b060cfc37d8718a20716ac514508d8bd2171488180171d7a0d0c19f815b0afa11ec0f3908ca207440c23d907aa2071604880c33f0df543fe4eb89e318ae278287ec2c1160543ee1ba8068a1f31a443458e83108543de53382faa0330dbc80c439b836602c408d439987320e6c53150f590c6215a879c5e30a86150426c8096a1e307142ed81a5024d43be108869f0c2542a600990a8a1db3af453b8582a1d7376429150e99802142c27c8a20a1cf0b443d550e58d4e1c4a871c10d0a8d43862a68f629e8307340e78f40a1bf1f7c1d050dd81b634da804d009078d33ae6758be4a1b718bc2f18640a1b3040c2a34d47828e351a86bc37f08cd433e2e590cea1ab304c56b85cb0b923f92869d0971189434608180b2a19f17246ce50cd82020c8a865c6670d052b7e50084ef0db62b7c6b950b5836e0d3467a827904b942c646b8e44a12325044cf46b38c5a172438786b31cfb089c858462d9cfa005c3c8862d075a0ebc850462d8f221c4c31690229cfb39f43899091197242d42a350c9807e0c4a73ec3ad075e1c342f78e7d218f17b403e4e7d9cfa4272862c35d1f4a430e73683368eaf1eec3ab50c186ba33a280bc549202d42fe1d683af002942f6290892901bd42ee291812f0a3542e60f68cf0a1671e442e590b2a0cf1ab483350b7875e041418850b5885e0102848c111212142ce3c885c9002142c61899023212d23ee1d788faa1570d8c1e142b5856a42aa767cecf0a1942be2cf90ad98222682855c1bd09ba0aac854c011002a220a15ac4dd037a0aac009426f84de0ad411c4791821e151a0fcc79103f1429e2e581110c5a151a852c3570cce428e15d8cbea14310bc21880110081427e00a80110026007284ed0650c3a151a807c667201d36e61138db90a8d426e04d80fc86ab0d544614ee19dc2420a0d5c3570356384a84ccfe5075a3f3c38950978bde17b401e4c399872425607080630409424e11383ad0615424635686af1fc905f609c817d03a1423e1d38712981313dc6044c3d81ae0bb2585c5ab16161bb436b888f11322b8c63f8c3d16894236041808100d2059c24280950cfa0a1a845c57f0afa056c2408068a1130c64026508786e633ca842c3ad203d30de34d8c3717c5420e15d8e18a1030134232507f8daa22445998ba4a0fb0d2c0da8166a0f71bec83cc37520ef0dcc0345075971a26b2839c4710e8d41c61c989da98630bac61882f080eb09cc03a506f82ce01a40da837320db09441a24f57819e3e4202bc0571ead3d6602b8f589eb7015c7ad4f5580ae3d52001c057000539f602b8e7c961b015c5864b1980ae2c626dcc0571b71004e02b80128023015c008401580ae0052690c0571a4131b602b8c6c992b015c64a4a8980ae2a22557c057155d013602b804c80d3015c0344a7380ae29ca543c057150d382e1a58345036a382a835c4f71e2541a627d84fd14cd29fe1098a7ea0cf10a4317506580ae3674008801500260104317506380ae162c2c38068a0c3036c0c4c1890a3d417e1618f12a0bb179c2f48884a0b70a0c1784d9b80ae00546cd4aad80ae17142e38aac91471c8c4518724a0b312bc2588522a0af14f4686505595722f42829c39305f90dbe02b836ea0a30a04179c18f07010a16142828305e5413e46b8ef8a09b015c31a846708c6156c026504b8a7e151c2a881129c0b015c00a8e04a09332ec361504789ae41162c288c50afa410e0c18feca0831b4c4f2503f8a8240f60568112a0770ea41a282a50e2533d60de8cf489cb10442728448a073005c55f8317015a242a754c6911d522d2281bc5870b0540d61c9870698fb31f4511503380ae004c00880151065096e12d8662a0630e1c64d502f81f203243b0876a84b717cc151825aa05b0634176502b953e22dc3488beaa05316ac64f4c29882631446148536a04f182c101c5e90405409626983dd0911408e0878312a043006408a501f8d5e1c4a7f6c1b31fd9407633389cca03706f40da857ea033056c1a55017884e14fa5b9c4f716e5405627386c2a0270d9478fc2b9078106862b8856d0342) (ReplayFast.packedGroup 6 0xa1c2e2833f0b090a7e151829f050d3ca61d18f2895ef0f6c57b512fa25e288a8e4c8750d8947062d58a26a31f0ee40de918ea33b17cc8ce5169802645a257bc5f9056a47042c48af699f717143548cfa95ef18ec2f58af6a38f170429f51c583723f928e1c66713c5470615a85f909e546d600e91b5110946fe33388de8e2317e43884c0b93aa269c4fe89bf13d627d44f7898d042616ac6054f018a2a3c028decbeb13dd46ee161833aa3732cb484151b79e1e27428dac97511153cae00c84871e5546c645c8c7f236146ce61089fea363013c61089eaa35f287c4e98fdd134146b65008a271ee628928d5d1ab22e61ba28d5cc73235331e44e651a785e20bac18a80e0a343286c4fc8a29139e13dc60082c31cd1466e0c6818f05e146365278a0d14563144524514b93da4464654510585922c0a560c31505dd1c468a582b50e2215d48c4918c8e230ad488285890e320ad48a58711220a0fbc28c845908ba116c56084ad1cc6466c8cf858b0be61b7c8d081b9036a46728d2c9fb13a2468e1a8918a9cdb0d746398e6d066946860e883b10286462403d81190af202ca8cfc5890e3946760598078a3370ebc1d6919b0d5244b48ac519b99f646662f99158a32f2c4c4f94cb7802240cc65b8d9a8e2312b42038e010802162c2c280190e212b068a582b5095a398c8cb81bd0aea16fc8c480151fca10145608400a32f0ad42568e63232e116c29f5197895a101c28a853ea2e302041db514b856a452c8b891958b121c628b8c70f22e1462e4fd89e7149222744dc5171856a45c400c83d91e5545c68a5918f056a418c2c485150a32162c256840108ba113c29f918b0e3a18d48b85193982a05928b8c3b103a202548b885f5182a07ac0f681e7022a0a1c55f837c95ef28fc57b8ae5a2822b928c7c081036a29dc2c2518b856a452c2c4858b010601fc53b858502ca305431a871ca2970ad42568bc6a25f28544ba8a3ea20b0dfc27980191e571c5c2c24ecb859241aa75fc6e9114238f6571910514852b9658486e914811c5e0c18711836a059215ac5f905691c261b782f0856b44bc388901b23162b9479591850e2e38f415a83ef10710ad680d91850b3e0e14700918f0d0e137415a801510f63afc2f58fc70e1222d45c88b6d1d96427a897c70f15c93cae572859f0e22462c38b8e3d070a0aac1d482a30746452c8c78163090238041a5845b06de147c069806906e6290452187031ea6272479589b095cb462c38b8e3d0e862a4c41c4711a3161c5c71e838506fe44bc4aa857d2296463c38884dd002a167c201807d15ca464631a86b8a31f198c1a18582a31717e48c54ebf80223afa8c6c1bd231933fe67f8010a31b1c3c1db518ba31a406c1db87172316406c38791258afa15fc70091132249463671e87172316406c041918907b6380403d845b089e147c88980ad0afe2b0438785d4a3170dfc8979189231615f426e8bc700ce096a8c5c37f1232160a8c4c2ab049e096a75fc8830b3e3afa8c3cc1b11c53a2e8ab82bb0d12199c7454ae5910a2b944414ebf9d7e1c0a8c2c01109aa25528c1ca93215e15f2860c9f9149a294c86089cea303033c28f517f94a2295c5078f731495431616190c4a2fb151c29f85531d09457e2a0915f0a7d45ee34889f49c0f276c70389ac8e2f17e438b517993f2273c1618336a2ef0354069837d050e01a28baca51141e28b4525841309ee1a246174ded9bda23328b9c66713ed305e1618c16a2e304ec1838142a247448c8a3916f049627dc4f58f7313e945be4e589c11ee627328a3c04f13f92b6e56d88dca267020c1d84717a2661c5c71e90ed02c642bc2be901b228e45bc8a583b8a2df0ea4537916d802a20e28a3c3a7228e0f6c765893ca28f167c8a350af94ee0f6403e4717a266406c1c287170df643b41a7911305c2116c36e8e010afa167c38783b7010617542a690af0e0622d445d8b290e721b6c3f6899ca15f42bc52a516b8b02444c28f51698b7e458e00a80111a21457e087842d00811c5e899901b22be0edc8b180830baa1c5c577911321d9458e0418a7722c616028b3c3d7086545960588114a2c744cc03f91130a3e457c36e8716a2bf1c3c8af5161940a277c51e8a3b144630a44cb515fa26643b40da91130afa12841ec9125080145761038286a28b344449e5133a26638f48a283db080618d42fa5145a2ba0dfc1c291450af945761bf912f14de456e00a9159802220e28abc213150944ce899837f1c7a160c0b1914b87b601ea899c37f225e452c1db837f225e29bc8998919802a004448c8404a2ab013c4f651458b3e45128a8c6d3147d452e03f837f0b0645442be870f2296116c041908d0baa150c7f6915383021bea889c0af222545461bf857d0e1e1c628a7c92d0dd5453653c802ea297100c2038019123144ee03280670701423622783d7080538f62f485f31c7a423480d801307520e8c1c2913aa2930d8c4e45147870a451651f86d5111e2c945214e3da11a406c00985e91c79450e5068a4f149228ac4cf8c2913cd32fe4ea89e3134a0d5c65f4c2981e230a271ec5f31c7a01fc8a1845b002e147c88990eca28701fc00d8017080201940b290eca28324b4520513f8dd627cc1ae89c89c7b17a471e513d87520eac0094e3d9c7a42341c2837f0be615f40de801307520e8c89dc5ef1486))))) (q (q (q (ReplayFast.packedGroup 6 0x97c279906d24d6113c1a792690bde167c2fc8a4315ee1bfc4598b09229e2902934cd9512aa49b2836d26b04be0ad4934918320da4992936c86f110e20e444086670c62210c46f8834a4d349b46ca895524d149b60f68344a4d7097c9358a930be649a2935c25f0be617e493382b515ce097a934c5f91071499e4aa883895cf15ec57351858b8e058c798918489e717e4279863aa397472c8a752658afa15fc250815b00d1498e1c989e289e717ac279525f86e61bea73dca630a0639ea279c5f904be43b40b184f299b32ffc3458cd8a213292c8b09108a493292c4dd8a0f145a27a475689a0a3ab26ec87e89e8a05340a45044ab38cce2acc67451b5882e2a025becb7d11c945861c989e09f8303c47e0513986c633a2669d1fd13b52f7e5ef89b488b309641a6444f84be0ad42278459095a1464831893d86de334c3844459a4921b7422785f90a3e035422c84f38bde20e222cc44f0a3e03547b1825f249217e415a84591c0210048c9903709e6458489c893ca2c316fc21a91d51d0a150a89cd24904be113c2fc8f63056a147c22c91931c0213cc2f980d524be2c54780ca4313be0e4c89c44f38b3e147c06a8f63247217148ea88390be6458222cc0dd0bf20fdc1b78069068a094412985f4889f097c15a83e308b212b478084f309ea0dbc303844f0c6e0d141a382f105d6466c0b185770d62038409682510a8a46d28e4c05b1101116612f82b508b225547ca85f90806492431a88390be64722930c689180547268a08a3b136228f434482bb15ca4722924c25f1f2a1c72800ca25135a289c80089daa433285c52f8a44a3ab2c5418b921923a9481e34490a29d7f481c4f2445989420dfc1b78607068a0d1c38481630d62094c12890ae84bf01842fc912908b217e475f825f0df6000c25086df23be492292fd2190229174604185d0a4bb477c28f525b8d222ac292cc2270615495e48c8f5ca4ab27f452589bb113a27a28bad175143d494e4d18c23137949468ef90ed14ee0204889508d93c6291444e89b488b31c64030c25f211a018431886351c02100422c8402a11b1c5412f406184be42342fc80611c02100422cc4ad23be1b7428f40618bf2290412f82b5211a17e422c925120c6494c4f98a3b249e01848a08a3d1362237c4e44061a3de17cc1158060a4a715d4389865b23d5494622d8c8b0a3e27cc51d924f0be6246436f8f5c88b318f452089f308b214649258a3b249f26c4926cea113bd492e18b924985de079c485445988b2113c22d8c8b0a3e33ec2f980d5123220d403d807910862c547508f4aa48f2824922d1571351446e921911a985327ac4fa89ef131a275461489f6a4870e1c4f0508d87c617e4279840508060dfc846845b238e490c50a8a412476229c53c8c011445490e89d806723be0bc40f38d5095db27ac4fa89ed15da27ba920c357248148de4108a79100e229c91d9236a48322744ec523f85e20bac18d80e0a47b084c60c523b8dda0d5c5bd89bea473471c66184db086948de5248a2b195e283291ac35706c626fa919d18d24631bb43748667186948be6b08ca0a45b357c4d2522b9af61852914c30b025a0c4a913c38d13d54646381922723210c466ce8fe50621489e34d9198a44b1504911c4d90869488633386c4a43f27dc12589cca43b02c401e4dbf9b7e27f290cc1bb2431440e8818a54a43706cc2a35219836616026e0cdc1143d47c68f886fea37b32848de52178b5627ba12fc5f904bd48562bf85830b8a29da909ca25180a2662908cb03130d09b6364826d0d85483e4c88be1135548365ef89b2a4172f7c4d64aed89de104c6008aed0885482663989eea40f275c4f089e300b6276a110c4130441481656c88d4a407104c5e8520193de47fe4ed83871c0d47f64eb8b9513c147ee50b8a11172a27fa8fcc38713b147de15d89b0a3eb0b244f251f38592205212fc71d1d7e097c713808114ee17ac31d51cd81ea3aaa631c5f31231097e12f863a923302b401e425f8bd6097a31cc3211215097e38e8ebf239a097c31c845b23a610141bf8c6284bf1c6c38e8ebf239a0ad42e28a770b06477c12f82e108b6190212fc4051232019c35781d30bde097a8f8c69113ea25144f051ef8d56093a35cc07f0d7147b60af8078a27f45043698891161244fc52051d18e2647ac2be4c8b991643b48e8851ea3d7135c53b51e9872627528f3c543015a34428f2cab11e954336189830b219a00f28f1c543021e47862f9803ca3bf15f48e88582a3bb17cc03c51dba2260bc28ecc38714fd3ff65e48ffca3af289c8c88b44a3ab0c34185803d04463f921cec39d13b1474e87682e123a306dc88951cf844e0c4a420c143121a210409f51cd8afa322c1bf5199871a27d28c9ce01080212b42be5191871a27da75fc58909e532ce0088164991715f4892808114ed318e2c180652325097e12f861f05590ad61ed82b496d732cc57bc6910d162912388d11d18c646a215ac5f919160ad42568af70e220e1473184050802162483184590c6a094c75f85f316d615d42bc8e8d06960d3c5208a4318b244d25b5c6630556464426e8b6b00f93afe1d483ab19f64662645c5f9056a12b457b8711080a10042c490630c6a450475f8c8b148211bc37491cb9152219c51e8d0714753afe8a083851d7e2902645c3a9012a322c2fa8251227a) (q (ReplayFast.packedGroup 6 0x136c82353778162224c2c284a30afd48ce448889716122a7c91953758ac242029b9cc7914894dc695d89f50d1227da9b7c5fb05d54d562f29355050d4db620b8aa2a0630b24818536b835e06e40a053698d6a1c4a5f9d2b9238e3fb42118bf2a24b44949915367943a28ac5cd89d0a6a34d445235365882648f49b1caa117a14d861d5929b00f14d7e0c08380a6bb128c2c2535b93da2b9469189d8a6b32e941ac8da906b607c46db51db8bf6476c2bf53578afe148c0da9112a6474c8c2bf53558bd209829a9c1cd07854d4691e89e4a69f1a1c611534d92e602244af516d802645b29a5c687211d41b68368a04a693006424553479fde18ca9a2c52312160bbc0fd9062a687109c60a904aa683185417b87aaa67f288c4ef932d132d4cbe9978a26a0db28ec50a906d14454cf64ff8a0113824cee27b8df8a673285c5088b6d13fd32ce659801517e54cde16483369cf72ccc16183511b52205416f8e7aa66b17040dc81b5252e1612999ca3b266326c491e89dea65f266c4f1932d839e23ca995c351058643aa94bd2b9252d4ca6584919714814c9e2f9807aa64b29ac4df5323a226148a646c163191a3dfa951c06325454c865158b1313dd4c7e1d5913d002a004444552eba5d6283298ec10300794c6e06c8f909bc31a5435d8de114c54c663668d9ea62b147c98a851aa62f388c28f53159c4643b2989c57f257202c4760531184a63dfa987c16300f94c362d59034a617120483c479d99421e744ea530994e61bea32cc15b0cb24062983c47b08fe10e2982c2bd08c94c0e6bf8faf1aee16fc2e18b3aa1a3058c8684285850a418a980c05d14cd4bfe0c2818705d94bf64c68b13133d032e05080caa5f7155c7b150e79b1a439c38f52f985460d1a97bc0b517f14bd61268344a5e70dcc129834aa5e30d441e052ef93de0b0c4e24089811e02244b384130891434606790d0979f144c28580c7179d3e3e03e848a889707bc7c74047808e112a976cb1313e94bae58989eaa5d32c4c4195019a03201a2973c5c304ae0042845d06321154b961688eaaa5bf022c04683c69c0b004470250fba5be421c87d52e380061bea96fc347068a056c96f52e1811e022c2f052df84a601a296ec039006e185296dca8921154b661ca8700a5af12042594da78e4a1f646d34f9784ee3e5a96ac1cd0bc14b4e262852907aa106a968c51b0a46155c71152cf81ce049a966c10f08460102965c0d50a454b261008a890df54b1e65089bea58b175c1e452c38d12428e1ab90a2a583155c52c52bf820200f295ec2ef0bce17a492b52bb93ea269c58d89d4a573151c22a85409b074abc8318d82a547037495152b782b215fa95ac04f13e94ace11f8ba2a3b30b248ec522b87ce48aa030c60300c14ac638186ff0d224582957d0630afd4ab62458954a51f4a3c53752ab941a104c51552a9874a0e8c0094c45842631141608aa11dd547065718b25221a238c8e052a7869a0ab40b08012a54b3e541008a88a547418c291463382c618cc54952a18afe15f40ad847f00d14a7e6258a4ea53b11bc2be529b82c62a4c75183470b0a418c0c784a30b394a668318edd8a463b7428d4d9b8022366a94bc9850a8d2ede00a8fe5176d4a5628d852301b6158a949c2010e114a463c88eaea51f120c03e5279890600527f7c0671fdd445e2f385e900f6336a757c4070a8d18ce2c284a306de181e1a3834b05460972227ccdd2395101e2f384058bd200f215ac44f095a018415a863124f10ad6202844f095a0f8c38e8589056a101c88b912e856b1c6c20282b500c21c7422786f90b122a24872871323d61ab480f86070c6613d404a801b1d5e4a3600a81610b094a2e6478a0ea513082c6db406180c2113c25685f9178d472e8e5822aa50f000c8d35285871a36fa924c9ad144a308c4ed516589de27fa12fc25f144d453e6e09248a2230dbc91f4ae59356084c4ec425f949a25d450c406184be17e4572806107de18f2572d287080a113c25685f91cc63a3412f82b50e261a1c36f858920c614642c585151ede11741f78ea302c207440a18ae522ca17d41288345069e0c348a78a4095cb058c2f9883884bf2b941ed825e95cb4a1c202844f095a17e47318e8d0b120ad49428a4315ca22cc8888e5ea50b17c49425287a33e113a942d0630be63a8c0b18838a507010401e8544a36346c472f5281949626ec52889e913fa455c550923ca4ff22d445c927d8f8e31fc6109276996332c4426527b93d627b465189f4a4f318d47b7527793d626a4503923d13ad472e15091ca954f0dcc553440587b6113c15a825f095a49d42fc8404a4eb15dc7519062a4df09441a6444f87b6113a936c4dd0d6d49ae191830ca3230e1c4f95077a3221bfa1f9c6fb07e641da934c8f7133148a64e68a1911ee266a8e5c29d050d13ce5ff84f2a0db13dc5ca44f396f2278a227c25f24d641b41a7844f0afa460c932846f0bde0dcc2fc914123962902227d26b09e6097c15a8d9512aa113c38a86dd0dbe17e48a285ef03d60c2c780445b948a29445048a2715ee40ac5b6444f84be41b49358d950b060d040ad8e2712aa13cc22782b524d217bc93685c5002617e40f5845b1a02101222dc34f24de116c1fb851f00d23c9c13f9229055a2904343914fa29e229c5c88a3b24e7277c938cc23136149be6808400a4db) (ReplayFast.packedGroup 6 0x14fc21384231fca4a0c36f83ad1c494ee652093b7942a27cc4e48a23232e0b0c27b8ddea2fb15fc2be898522f94ed63488a428d73020435c5367a6ce267a342c4b10d094e9e8e59189062549368948fd5863e3f549268061274e0c7c36f8fd520c6493403085e50b0e17a495193b101aa179c9d74f2f97223cbc92453b390c6341a9d8c20105dd4ebe03c807d00f632ca927d24f13e54c16020807d26094eb657b868914a14e9e36e851aa57b17ec95e538fa71e0f8485f840516293f5618f924d0c6e4e9c50e8a0d0bca4eac515918d09ee104c42e87b10a6a039c7ea93a9862e17a47ae53a7863e493431b93a727524eae13e831ea7530c7c31b86df272d4e6650c939913fd4e9e2f2924c8f4313bc15d87a10c2d4e8692089eca72f24c49cb939f8d12199c7b989eb214626a29ccd12114214e5e5048a19144e30d427b84130dda35c445388ab14f2202463f8bf90a6a178405a80e7038204e45bf5393a70227da3cfc79f0c214e2e55f8b1504120e148c38a84a70f13bc3e6531397222db450843b3862e4c4a13ec6dd23d908b648c890a821b18f418f854f0a7e108c21392b9237a17cc202810d045a246432d866107660ab40e9827d04fe0bc29c1d0a313554936520924d13e54b0e7b98a3ca49b49348a08a3d258626c28b6c01122d949364f9831f136246f49265241a48226aa5e6c1ef17994dd6596923c9083036c18d855910814d962a591ec9ccb39944d651eda3da15028dec3170be6492c7ae85f112311a6e8eb869b23794c4e6ed83c4a52f0064089439d873a27b28f6c53f130a10128edca090d36283a821ca190d36287a797c7c717223cba7eac9fb141a26e49b289e69e5f2db493b431f863e1c72202c57d2086161218fc31f0c761c6c9c580610c7e1014797904725724ddc82e4f2fa6fe4e8c4db89f9149a430c8ed8fd51f9e41749bb831286b728a427b8a470d1225ec49f88fd05863cbc6ea832d0f560e2c20c88770f6e1d44601835b06b219a45d151db943628a427b89b713f2020c26d84d709a215f42c293750b1e3fb40b2801704563d741898315070a3cbc4e74405863e26dc31f863b0e364e2c4fc8a4d00c21ff42028a2921864e4494b8605264615fc2be8a1b2226132c26984f726ea17ec7978ac1139d3cbe1618f2f1c89430e52389e526a24236550915697e71d0c8f6857e8c0b4e449ca8d9a88ab0b241ab8ef9070e430a196cda114510c7e38e871b271618ec030831f0d0e4dfc9d1863f08aa15fc2be870d09ae3f3c5f993130c0a15f42378145069e06047f6831326e2476c36d91f91122225c8468863153e194c924832d20d54c4e2bf93130c092fce9c5831f26fe1c6c22a857d09ae3f3c38e863b0e1a18fc03093a30d0e1b5c44b889910f21dec5f9938327254dbe60189a697e715f426b857f26fe1a1c95c9313273e039c08486fb0cca300c9b744558c7e1c6c38e938b0c76018418f937f27461a1c544858d0b1e11545f9938727274dc436a8ffd1122225c4478b33153e29ec9029249266e4e5c53d8df920d614048fc939297e71c742c68a8927160c7c9bf863b17e64e1e10083770bce0bc499a91130b094d565d289cc97e71c6c38e938b0c76018418f937f274618fc2c6858f1512098c33d84550dae226c39c8897153e21e44488aeb111e1a1c2f385fb266a16140b2809917e64d5415582a927054d568a585e9012a08ac9aa9383069e46d61c28d5ea29726ac4d6933b13452fce46e891f13ea256c4d389ed13ee26fc4f7914b2732312c1068ddd018e46d222ad37f208e2fcc9d084552521374615d8dd0a6df26ac4d188f7130d4cd626b848a863f1c7438d863b063e4e9c9b793868c0b1bec586860526694dbe2bf81450e260e1480d91daa66f29144f1923d1369476e8ed834f0db6224444d87d10e724dbc99b922ca70f1b54448889b0fa21ce42bf81450e260e149c353a78e3a0c7c2bf81450e3618ec2be9391272a1c4c1c285f70df63b04008847b00061b6c448889b0fa21ce49c353a580ca122a9c3c5f70df60d3c9b783370586357c4d1536f9abe269a99ac17f05e12dfe0e7899a8e2f27d44f589f718a227ba21cc6d316fe225c9be87d3153e305c88e431f8e3a1c6c31d8a890cf64a5c18f83770402179c2f4936f0e260bc41909387019a01e218fc71b0e3a4e2c31d8405252e16242c7858d063e18fc030871b0e2644cc15e84390e2e1614230c5e7091510e638d871300324ddc24584390b0a4dd466f81b502fa0744230813ca52f2a2433d9395012a1be42fd9354880b10142bf857d252e224e0588406880b1c6c99a8cc30b1a163c31f92b91fda16142029133112510169ca810f24f210129d1c58926454e8682388929cf70a2c73d539fa5723fb405880652096108c2454a7d870e29f29cec68914494e664f691190a194e4e50b8a1127264e629cdcb2b0df54e6650b892712c6284464d89d8a26702048995397938641ac4e24893a5722fcc2a8889302254e561d68712a72710646255335a66a330a9c8c3af0e254e3e0408019090605942c24dd1a5e237441e3538d85020604034538b8bca18ea086d2b9271604347f2538b8be200f495c5389870e3d2a9c3c29f07614e1618a8114a707179c2f490cca70330d4846537f810201fc35a537d93ea27ac4f7805b13ed4dee2c285f323d94de658491aaa08f))) (q (ReplayFast.packedGroup 6 0x8049af4911a7561a6c9cf93ab0d3630ac91d88a70bca46b448884f7269f0b0c3d64dc38d364eac9cf869b275617946e1517393b63f361ab889d1359370e91888a727021f1c7b9927698571a6c9d585e527311a6e9d58dc3269e1a6c4fe93c913de16ac4ea8c2b0bca45ca34dc31f269e3edc9a7869b062e44ea34dd3ab1b86179458988a11f9a2b8c164869b13d13ede2ad8fb6a69f370c9d5934f13da27bc4fe89bf247616ac4508ed115c626347df8948a69f370c0274fcd914e2284571869b1b821eb26e1d3ab1b863f347fbc31b05253f3618f93ab27923f8489d86e100ae4f1a6e1cdc313da4eac4df8ff71f7e3f327fbcdc3137e0d8c4f6831f13aa3f847fe8d13131a156c9e389a700860aec1098237112a1e641c28ab9269e1c4a6e1d3ab1b864f247fb8fbf0bca0d5c9bc86ed1092229c53c93b911aa245c4c489c5139a3c6c0e78bf91566091411f85e10bb6030c2d688c2a7930c5c149913a9fef370c9d593c9114a0c647fb53c9a756156c7fbc991018317944e181cf05860d5c49388e514324de433386891566091411f87e5109224746d480c1118617826e1d3ab063e49046e188a51fc24f1c02b85e51ffa4de43e293372402199c7fb53c788d611b475284db278b44cc3894dc3a75649042ad86e11b8644ee89d902da05a15fa9c4c08126fe1c4c0da93c49b870d5c6e183850e264f1c9e493cb001a1aac9c453cb9ffa1bb49bc88a70fca1eec5c78feaa7930e1c4c553c78bca4dfa6e1cffd2476229c45687391fd636846e153c58afe16142518460a7872cb45ebc2c917ad4f0620484e108c54dd69ba9082a77727ec1a893bb133e0c648c553bb86a20b0c9dd53aba75629029ddc0c5039e0b7459987e507920aec4dc53aba7564eec18b93bfa49e28ea9dec8ad0e723fa29ddd3ab063e1b9451d9197114e2e449dd85530ab6288c5028c51147a46f492753bba32e22ac63f88a714f228544cb81cf0bc213bc502913b184e288c5fc857f016a3fbc17982eca05b16147f784a305e640b42ce46eb8dd64ede81588aca7574edc51d8a1527764eac51d8ddb249d4eee50a89f3144627241ab82c31046265c18c924ea7730b0c7e1511f93ea285c4e5911f13314ede9db831f184e47b42a98a15275727cc4e4911f132d4e8616c850ca71b13dc5114e138592384c4c553838ab61b9299cc54f1d0a150299ac7ad1e4534f66848d3d116544ee92d82ed05de44ec9c652b9850201a292dc0af02fe03828b8c3170dca153c8b852178d9a2a7654e82eca2e30bb40c680e100321e440878925086a2afc1539170a2473aac297511f8586344a7e6c98d24762d340174fc3a476229c3d684f71f99228e4f789ed1f86263218fc31f114604342c486dd0a3e15fc28d817f056a29cc9284dc393de28446e18992a14b104c27780450f3d043618f88a30e2a0432371c6e308c92dae60189a284fb006499a8584821b0c7c086863704fa2daa815c739241d3f560878f5c96d718dc5b58fb3a56a451c348804f13de269c4f5841309de3eca787ca7510e61b225b5c63715da17949408e6522c226cc6b782bb16d5399657b8f2f116a13cc65092169c37013c4d389d524b64ad2704c9f31392290c50a8e1b132d381e508902b2671043608691289acb39a4285410d821a28ea663ca051486443c50a8d6514450ece96b92e2821b0c7c451863d021a0ecc66392b90a9e101429f83dd09a6122c032858d1fda15fa1d9c10d063e381c18f83170c7a0ecc95c840503ce0f841164e07a75a27cc5218ca1116a20245c8861304122afc0738a151a97373c511410d863e04348de8cc7998e27f44d3925b13a9331e63589bb1cca26943488d4b194131ae521910f13be0b246c94aed862e4af2451c8a3063e2bb44d98d5d149213bc6358a450cce31e47ce88a898d71794576c8a3147524464e0911d223e2732451c31f122218dc9d588a3141a26e427782bb0bca46345278b910d12245643b86c89147244403088a31faa179448a8aed134e46fc4fb4aed863e24541ae82c30dba148405a8e492475245678d8914954349245508e069577331c9c14915937e268c85289cc91473f5448a91a5063e244431b9123275624547ea8ffd1e1e31ac9d088dd12b627bc48f89a713aa27ac576927b04260fac1f382bb06c636f405f80c7112a0e141c78e090e261c8c45186871576333a44ac8951e7531ae1ae93ab063e4e8463988a711561eec3e38c7f24ee13bc2f081c127722e3c635923d13154ee663988a71cca1eb2635c9310dbe1b7463549159faa0c7c4888637275624544fd8a1d141a28ac4e882c309ee104c9dc90919baa293a76fc2bb133e424476f8bc0922b0c7c4888637122a4e7e4f58f73272f17944fb49159faa0c7c488863727560bd448a93b905860d749cc9397273e46b418c882313354ee62f28910a49b0c340828310922b24c44df89a3138627044e2835709de104c27b82bb1626229c45588ad14f2202463f873917f214d42f08bc1016a039c0e08989122a04e2891cfd5063e244431b9122a147428c4d151238bca448a488ca411faa0c7c31e924d1392493c4f9835d058626c42aa82f5232e229c45682bb0f761ce416e83c9178202d40e089971222148422e8142a507104c8158b4aa347468c4fd524da49a493c520524da49a3f549dc831f27564ae42a7810f0222) (q (ReplayFast.packedGroup 6 0x3066ef923a810b02142f289f3010a0c7c20a85e50f6a228c8de80c123da154c51d86911695228e2a785410dca101402b849f06fe11b23dac0850bca28ec0428e310f6a179466347b5863e10547db8085082a17940608e310da2228c3da89f513de44644c689d50d2216ac66a90348f6b4a143da9135142e289488689e1116a13dc404921291470214449c5e523791ed63488ca1116a1f1c91b8a230d22228a20ac0850bca4de2060c0850bca38c452140859c620c7c06080850aa608d42a0853f23da0c6c21387bf22510216060811d1c620c7c04283190dca156c20a8b171476224c3da4b178bd23d744c1c101080d224e5118e0715ee328445a8b9109ee445481447b593de27dc88389ea8f2b0e346508d91182d10565168a4b128e260c5288a0f0d12104c62884ef22ea1e7c5c885a90b5a21dc94582bb05663e4a042ce31010a4a0457b879513ea23d449b8973142e28948cc910d148a278465084f7059222d445988b910121f4463f8dcf0a5e3ce46ad80f701ea15fc0a2833706760d4c12282470e92361c20a87268f2b0c7c71880c10f2a4a0418d8c448f2b38c42b38ffd0f2a44dc2b38e311f961e567fe8a2d143e292c4fe8905128e260c6e08dbf13d2274c1a88fd71bf21b3c2d485ad10361f8c3da8f091a5103060429171018215fc2be88930a82401c2a340c1a2e20214060831f1d4e462c983931313ea27b44f79119131a27dc4df85ab17da073c0628c9f116a22e44f58a7900b2202463f8b17025214bc2ef83e3008610243ca5307862e1b942bf857d24b6127c17782ed0c02000c9838f54a62738c4027518b9d4e38c48b8808526260c5c2f4857f0bce220c0588f5c9d4f38c4753938313f93a9e71892851d4e44d445d87392316264c84189aca31738c49428ea7226a22d43e3923711761ce427b913105922f5c8c5899899ef1bdc67b80029d4f3a9c5165171810a4de48b8857f24b6492c99c917ca2e34de40429171062e15fc2be925b07c217d40f382eea2e338c48b88af72706328445a87c713be265c5eb8a22a70727bc88c898d13aa27dc2d58cd517d94b3690989e0a46f28444c88bd713b145c651689fd1d4f26846e089e905923a9c5eb513793ea27bc88c92369ccb0ffc37d818106f50ffe2528680810b0304718831f15121be404283ff063644dc11a8e6504020baa732ce6513e544de18d86f915121b9417582ed03f604bc7ae4e6594862bdc65088b5226e399451289e109ee0b243d64e658636290c622d3831cc90ffe04280c10dea1be4544858d063e3114100860b0bce0bac17883ff009a1b8492d8585093e29dc7dac4d308d5311604280c10df238c418f8c4522e24a0457b8fb513ea447e4ea8ab1134d3ed69408af7250a328445d873916963ece4cc908313652d2e65088b918fe22d45c887c7132e073c2f084ef1696102429f854f24ed311637c858f0da2290c7d989f315ee31140fe4fb3862e0bb460a80e0988b288c451cca1117231fc45a8b91101213dc2d58dcf19de350c2ed852f0462139c0e7899913164db430941fd9422264450c85ab1eea2fb2042ce31188a4de40428ddb1f7e3eca042d379188a030437a8a891c620c7c451911f03de07f402789ed137e26344d381cf018a0aec96389eb010a3ed2963c54f0a824b3429f48a3a6262bdc963804f11454c4e50f931313f94de67189128a58f27144c492c70b563dd2989ca2d1342446c4e94c459c62451c90f804f256a26fc4ea8c45134d447e30585e709ea153c2a0853f084e1efa703ca17143e410c7034c6b98d626c2718c71501812cb67188b2d0f85335e3bf81508897335c50840c18182112c88f86e123d944ee50e93bb13a1447e22593ab0a9e150429f84270bca1efe9bb840681830304225831f0dca154c89d40c18182112c9d5831f0dca154c5c4911f13f627444cf8a0d06a20b0c06281cf171e1efc3bd8b851371447e22593ab063e030437285531712447c9c4937910ea4c4c4fb8f7313d54e262f293aaa62745bc1618d131a1d4bb621a88c4818328744f6844b27560c7c37285531322030450b4bd98a062f62639c69126252d366398b4d1735462e8c5899aa46f27dc8c5c5ab1aa940b61c38bd70d371f1c3f390831371112e34d93ab246e112c18b85e70bd240b444380b12751112e34d8a49275648dc18f8a2b25da28744fd89e727120c6c4dc918b057648f4109834f0f8a1f245758b1117f2112c1195389941a287451584f7133e3ab44dc52ed945628744fd93c913ce3f849768ff7133d4bb627b81cf01e22f5c3e287cb15d61dec3d88c01024e14d41f1804317f948de34d89fb13a20b0c50e8a2b09ee29249d5831f27761b9488d899f0ab6424650684130bca4242694cc171b7a0f0405f8d28a2370d4416188229b870e1c1a882c31b7a328c06385a90b5a370c3f383c105720acc531872507d648dc6004dc394f21f1c60083e7193534a60a882b31a511a6e9d5869b142e289497688a7115629e463f8bf9016a370c50384ef0bc2073c4cc911b06364ec4176935f87020604816511b93ea272c16192ed114e36845124dc38d364bb44568739114e1f1c51289f52756370c9e489e117ae3fdc4cc4dc393ea447c7df911a8d371a6c38c4c2b8f8e48f44d64911819a0bb234dc69b27560c7c6e18911062e1b942af85e5271240b48898ac105da) (ReplayFast.packedGroup 6 0x1614302849f1f6906a62f48f5d13060f145fb8201151215fa0a4c689057613dc6178533082e20b44048879153e212c60186c921de08346ad84990cd62e8c461871f038e0e2c0a481a8a18727e42f28a4d218626da5e5c1cf17ae2f2c47945758aea2a2437a91eea26319fc51f4fff8be2021c7e84c6b861a38942f8822c985717cc5f9477786b619fc50d89f91452273c52386e70f622c4c2cf85a90b5a229c455810d14f22e441968c7f18022fe416882c9016a279451f877707c625ec47e8a29143630ac4db8a0b082648aa615c315133a158402681cf08da13842f04777a42e4ec49af467f810a167c1ad867f142e28944fa89cb09ee1ddc2e88a4b18ca342445a88b31012373c0738b1523e627823bbca1713ea02142cf8a250f6240d233fc0850b3e0d6c33f89ef137e44644f68777185617444fe8c650d222c540738d631b9d30ae042859f0b8a171c81983ad162a039c2998715105227ec584889324611dde4ea911913de02142cf89f324f631dc7fb898c8cff0d6c3bb8c2b010a19fc2e88c65009e3a3c0f5822a98570d6c3bb867f010a167c6358a2d13b64ac461588b498d70d6c04287770cfe3ffc27b8ecd0b3e159c63585e52502441c9588b7715d222d445988b911761f1c404886318fe1ce493b93371b9e396c2978d431e7208c420b92b31fee43dc89852b385a20b3c393871f101e356c9598bae98d70d6c3bb867f18d53ffe27b859f13a63ff46998ffe8cff1c5433f5209932e2a0c4ef517395462a1233fc0850b8e17142cf867f22e628ac4e88fd309ee0eb47478b150412039c299882d153e2a144498a4ea2e702142cf85c50b8e19fc8b9932106ae22ac4568c7f0e7226b461082bb14022f044c98fbf144545ce042859f0f6131a65758b09102a31a490b47b189ee2c4c45388ab14f220243d68c7f163a30045fc8e5b1b8e0b441678d5b0bb61c7c0e7875f019119fe8b98a2b12fe250c7e989e709ee0a244dc82bb247a1f243e587c716222a7c3d887e7159a22345d6867ea2e745cc9048a01264249466298c20a41313dc90482c91946275a904c7ab115e228420992eaa2e746dc8b9920906360a4c9275209a412262c7638b12a41313dc16487ab11422c4a0f1c1e304551dde042835b13861ddc90452418bd208aa904c5d118ca287c1c6859f1d5248241048e8ea413287c1c6859f193f2b9475447778eee494258bcc0310aa308a3bbca150bca0d5c9cc86ed24824eda1adcc9f13f248243bb82d5162e2ab41ad92858bca29321adca1b13f20a241ad89b6a413327c51f4d3d82b206425c7cb8f132d327e3bb8c9f144a285c27b89f50b3e482469e8a4aa41328944fa8a1709ee2ea481ac71514913f0e00880152411370e23793b2993f1ddc2cf8fc31b8627bc88c9285253a27f481a831913e60a4c64f89eaa06b1a444ad88dd179227541c99035116a1f1c4048ec305f60bf4297821b0432473294ec71513f54a164f6859f22323f744c64dc385aa013c3bb92851f864a746e190918e2a28aa6e1c4f705864af46e18fbf0e2a42426e1c7151b8544ee4eb889d1351370e16a890112fe44ec4a189e70526370c50652bd8e2a290295bc011002a004c43d529d8eee3f0c94287151456446c4cf52858b3e4a1450f838d1a1222ec39c8e4513554a167e192518e2a2872904c013111547fe3448a189f87167c7e189ef223227b4768927b131a27cc7df8bc926693f0e2cf92851f864a749289209114e22ac3e38c7f184228047df91fea53b4e345d452858b3e4a1450a924122ca2dba945c4ab05794a162cf87bd132149067df92409f870b0c16a8fc2a4a313dc5d452378a02105c457521390ce1e2a25dc4c909761b1a8e9c38b182d4686063850c8eef02144fc82d50eed4266088909882d7005c0b54fd5802e3f5289bc589226d3d060458f409cfb0eb473e50b5837a42d28cec5f12339462e27c857081570b1c05550f785fa03dc07a90f69b4f4b7c6d34ef3839a3bca6c8c08b1b2122365ca888c9a2b1b3468a417da22605f2645cc8b0a35196632c806898db156c636506f80764c12736c2c31cd905ae837816a95d3106457451858b124b428b8c5e3257944de8e98da29e8300847a0509d9fca427285ac07f216938ee1498e3a927b019c49e51238a324942822c5c120892476161891c97ab0b045ea40ab89fa02aa75ac3251d6944562c5931aa21b0c5498151078c1a4eb2814d18515253cae79587429d9b0c9494243d987b23b32803c7251746298c10b871e97530b0c5d44fd79bba0fb27e5c5d7078d3b8e1c581c71dc53ede36988911666226c39c8da9113231fc44b8a9f05860d4455280bf111e24ac4b388e9198e288c2f28a271bf2312c54284fb05be1c8c3fd8a6325a63a9e27385d89cf7022c04683c89c63182c58685e70bd2163c95b8880988b1b5c44d8739112e2a7c4488351124e258c4728a171432312c54284191cf51dde622808519aa1dda703c0c71b7936460e385d7224534a62d68efc842f1a5410b861299ab179451f4cc78d2a0a2c30947b78d26298a3bbc085143628a427b89cf058629345238df90f6e0cb443283510eee07bc51f8cc70cca2c34683858f2539331e042831f0c160f8c8d04c45810a1c725a5c3950d461c1a58bca1b1452273c52a910309ee34f2451cd331a111a7e34f87b58436184a20ac5ab1995)))) (q (q (ReplayFast.packedGroup 6 0x1f9c27b8c0305761b2433888230b7519c627682c106be0d843a6886d160619c22ddc4e709da0aec5d682c11c0e0f041c787510f72230a227cc731185048633f841500a2229c43b87e70da204345bd87151372279c090899f074e0aec6018bc10cca0d3c5a38e9502c62fdc44f8313089e445a20ac051116a16ec02888b510ee10542778beb0d920aec4dd441580a2105445a88a717d62dec52b444586c62f8220ac051016e19fc368810d082a22d498689bb0576251c4828a0f10ee212c3f38c030d9211144d081cf18e6325c7e0444590ee0aec36484e1180619943f38bad0c6e04742ad844507c60fe483c86fb15122d2c13185d718e60f241b088c2969721dc15d86c909da39741098f3f1802206c4108ab914f62c4472c8ccf10e237146764445a04e182c236828104ee17a42f38f7f0075105645a88770fce11145a584150b5626ec4f489a12106300c15d8bc1070a19941a78347068a1bec5fb889f1512113c18944159da222d443b89871342300c20a870724f619944cd838509c2421c87d8a8907f24b5a5a5c8e1124626a4507898f18060aec2d58d191696073c3648f3f192e230a3dccbc30f7233b2639c38f05660f1a2ddcbeb13a502262778088888b2fac0fe412193ce3efc506408992ca1b22028c0b70cfe022402889d309ee20242d58b951382235448b89531722268c0908fa1131104865c8820d0576202427b85ab0a5e105c20c8b951b9e2d5c53c81cf01d616ec6588d7b1a7e08dc090850e83fb283c7df89e880a32e4405b80890cfe2db463981fd088a0142676c73d174601240fa82388dd74d347df895680a32e4496a820d057613dc4048e5b14f22c745ab850b1bae396497586eb0e3e1ca402881c70e7a1dbc02480f9046e33b46bd444598e607f427b88091cb629e458e8b910a16375c72c92eb00a213b46ee844510fa26ec63f8cee98e729e45cd41fd94f207f427b88091cb62c744d0894b130e16ac6c84089816e19fc0448a7918022fe446a89171722201472c89a3041a31cc4c4913116da2702898cb911f433efc9294c73839e02e4375894188262502375c71f0fe234fc7eb84ed1f41022633f8715011225fc48087c713721bac63989e7088a084c07a887098e72e447df8b6d14191bae53c9366811319fc05b8a791bae13dc4048e5b180200bc5a186d1021a2e4440291311cb24af4975843b08260224375861718e6082418c8fb0a5d734fc1068ccf25ab26a47df89a4a57b2e4472c8987041a2db469f4e59882e1842639cb9116da275a375c80909ee14bc2d48535034a29e46eb8b1d1722299c30c4445972208343e382131d86185c79d838f1d5507f60178445134102de33f8a17138602dc3f38877114e22d40fe86910dd6287a0fec9ab0576300c364916503fa3efc4ec8c73261a287a639c715256507f64d582bb0d9213b460189c3241e31cc1af836106c607f450f4c7393861bae38a8a1d256629aa05bc67f13862d5c3e380b7142e1a4450f871525662874349869513560aec50b86eb18e627fc390c72117c931ce08e89ab124e258c21d8fbf13b22b947618e59046d1bae1b186ea816f19fc50b87bb257a287c63989ff0e321b9c2d58b910f8e270c4d582bb041a4b547d18fbf016d3e8e4ec8ae51f4502de2d5896311ca26440e780b706be32c41b081fc996313b465885da816f02dc1e487e315c629d468c8b4b1d554b5615d8cd924cd07f64b188e50e9a21b4338864303f94af695e89c2a5a71b145f483c8a5a313b42ec8c5314d54af638a92b3143a1a0c4d552b3943a199c933c5e5143144c633684ed0e421b0a33fc9c9226219fc37386d1021a28545218a3b11e224cc4b78a23221e4ed479f89b11b2222d493d8bed1a322d2c3838a3d11860e1413190fb151217c424085f324cd364615d8f3f09ee1eec4048b910a5e083420b86ff116e22e445d887918fe1ce436486c51e724a3403a8c9717860e541638d90a51b1d345d1886d0e3e19c41638d54a50b072c2ed527b916a21dc42585df0e0e0efc364522ba5aa1c928adc8f71ce236aa898c7150cfd3f060e78d291186030c7e08bf8a1eb2e3436186891369430e15986c48cff272433f8718888b2dec2228bea8cff19fc52050a587563ed233fc6d1021a159c50a8a2309ee0d8c7ec892d147a29ac52f88a70cfe1bc27ecc6851e6119fe51e9139115222ac43c886718fe34a433f4f318eee3ed48b68cf799ee058c7984fb582c211647064777875244f41d5915a8cff202451d896f11e219fc3d6806f0b520b143bb4e0d80fe171c9b08d35890e4a3267bc5f1264d1a162e2800d090a1aa453785851fde1a1455ac3430cc520361d4931e8eef14bc6f98eaa8cff28f44968c57156a341a302cfd906250d6e160933485cb383453541a985823fd20a4c2c91a69043633f871b0cfe0d6c4e789f9148e24fc4bd88fd1452286c2b39131218626dc086859f155a1c3c14481a9062a267494284f70d12052461780ef01d6106420b8a631d562034123820d21ea2eba0d4c93f12f623f418680e70bca0524526410d8cfe0d6c4e7877714a6291c89890c3136e28a408685e5149a1a240d48315133a013417290a514150b9618a8561149a291c3028cf705ca370e2ff86fa99ef1a2467b86fb05e2199492d8c030b02370c43a46058b1a163c54486f90402469c17880af04fa) (q (ReplayFast.packedGroup 6 0x62c0724dc595121be41268f7e9b7b26f447b898a9b5b24048b089011996498a6ccc53f0a824ddc26985849a3330849238a069a1f21548ab4cef9842275a658c47f20f12fae29f854107ba2f8e742858496ef14fc4c2857c906b32b42f28051106a29025a5cddb02120c646bb85bf25523d7241ac83502c62544587834b25ce323241ac5f30be2344401f88351106210c03e803d00f601e487c86e1061e47924a8c6f920f212044aa48e3807a00fc187474d9cd22e621fcca8b17f101461fc8a2307f21b440868051016e17945138a2b144a46b43338c791fee22a4455899310ce31fc0e78d070bb611bc2cf85e90b0a179c0b1801c87f30fe450a89510e9a0fe44718715151b2a3451d4a9598fe34a24acca4f12b2279a546c9df136229047458a3c92ff45044bf498396fe2f7a4bfca3b136229049038a3c92b31a2458b89b892a31b44086805111c60c5c7d881eb00a21b4408688e3074e2c5407383171f620fe4485822b016a0aa4847859f15191bc63788a4092870b343934905947629049618a0491c71c641fc88e30e9a3c02471c8e300a21b440868371062e24d2471c7190e9a0fe4368810d00a20dc460a85f507be238c0b0815b247e3e5c1028f5f00ce0e1450a89050772020c15e8943121602d45fc881b15c62ae44a88a4b14a227a48ab89ba92a316ac4804943942a13dc18d80570dc21b7c884846b13be290c57b8ab116ee26a2482c3f90e9a1b440868051182a0dc4471815b247e3e5c7af8385142a492c05a8bf91c7a206a480caf70e0d238e303834b00ce018c7cb91108c67058c64686330b091d361fc86d1021a1d3438a8fd88e9b1b4408680510be217cc32c87188ce33e5c10282811efd19661b886592622421c01f807b00f200f44a8465995123e5433a86588c6712041b744ab8b8e4d821fcc6d1021a014405b85e5120a179c2f4867107f218dc48089470956251c2f482ef05d602d4066834f06da238c319859f2286470c27b8bf9103620843128879180a343a338c9050da2043402885e5016e19c450b8a1913b24acc4d5867f8d1219fa1fcc5e90bce1b440868051016e251c1fc84ab86361d340338fef12aa2a4c26a848a87f317a42f386d1021a0bbc1758f5b0dca03341b6855f0c660fe4685860b09563d52338c5e9120a1b4408680510ce2179405b8943128f17a42f38f491102221c41a8e8b1085250e10086d1021a058c31986070b3e171c1a782e90166039c08c8dab1fee20a44168b09153e1bb48c648e391c61bc45068c5d149d2416368810d00a219c42f28317074e3ec458a85e70bd2101c48c8163127a3c741a64901942e4e6450e48e38de229223dcc4f718ed1d3631981631a1a181c17380b28cff455c42a8c028ce30144368810d016e1c621cac31b04930dbc7ad82ed0402035c03440b786e21c542f280b704921bd42c6858f15124a9491f8f5b02c63dfc36f8b21049a463c305424986e23e5458686790cf6056c80c8b211d36095454a83b8816f17941b883170bd20bac9528b0d02b63a6a028c6d1021a19fc0288a11138a02dc38a8a2b06c609244ed85e50dda229c5c88a27144a455c4d642498e2a28ac1d38249144e46b489c8fbf114e45344c9424999ee00347da909e816f01444e28a250cfe1b440868a2d016e1a445158a1116f6229c53c802f1326228457186ff0e02167c1c283932536276c18c8407061902de0288a2d0cfe28444e28a251256259c47486d1021a0c9433880b707260b042f28a2711c622d445988bb0f761f1c6d6886300ba1ce46cf8f3b04d2086c10c87270f4e1d241248d98816f014433f8a250ce228b44e289db0bca289c05b82b3072a238c45b88bb10f21ce46478a011f7e38644c940b79422276c05b85af0b6224ac4b38c990eda1d3453c80591722375c07e88f713260c645f1820913060c3a3a6c5b1125623a43f38877135a0aec36286c90cd6175c4618361241502de66588b918fe30842ed8a01039e3efc4c940518cfe1b4408680b709ee01444e5874d0e2a29241b186ed114e22ac53c8c7f1fc61ee434389011f7e423c4ac8a068f730144368810d0cfe02dc4e5874d0e2a29241b186ed114e13dc3dc890193c221b616087ac8f73272c38a8a4906c625cc49b88f509ee0e9c3dc8a45243244e433388a7115222ac3788a7910f231fc0638fe31f7e281c6948c2109de0fac2d489650d8d1ee667b800d1f6a3f1a3a6ca4b0b5624dc47a85e5148a2fb445a88b914f2202463f8f391802375c6108d6d1b8e02461628d3e80a319fc0288671016e1d3404887b8904736747f2855d1e95024634480910dd61a4c34a868706c63c8c53c87c71012208c047808b1cf637ec2f0482389ee396c7618c0105820d8c6de80bf0046381c64c87f51046167c38983851e7608646e4866f2026235c53548239946371c1f6849b25a1024634486d1021a0244375c5e51399024634986950d121a1c27b8f2314f22014404802f1bae396c37580910a6617942cf908f13c51bae375894a81230d8c40f81c71a52068c424885316121ce40488a6a8f731a242f28a4e8e9b19fc02887190ce31c542f29106882b0d8439241219d460972028c67f082a1c5402888a7024227442f291a88243105438a8051114e21dc0908b7b0b7733444dc4121882a1c5402880b70242229c5bd8901137225fc4a182c110ee) (ReplayFast.packedGroup 6 0x290c80c8bfe861301442f185eb0bde17b457d910d010616fc26e807d02c6048418483b8a21b44c459d910d0c5d44c689890650c5e01ec8a6c2a116b144c693682a516b201ea88fc07f0241316662c86fe824304841a647c39446277c3e18996a22f28b44e989e90f862682821ca15204e2e3a80ccdb1148531260b18c49152534060328d009ff73fbc2ce825d031e3dfa57dcffb00a217bc2f6807d02c6161426984d70bc617ac041808120860ee43c883090c6a290c6d8901886130e143178309016602d45218a15271a28542868db115f6206a888c251069531269ae8c48a21b0aac35b46f18de2288a87cc429209943265008bed1411425600a8013193d415e2f685ef193d410e0288ffb0bda17bc03e816325362a4c7518a88a04f272416089dea033443c5ff4ffb8e323f0402885eb1ff616346248fe29ff701445498fe38bde3f662f688389f83178c0284fb58b0a058c74d4fb397ee0c327d0c4d308c53d5660189b49e4711fc2594f1d842633f2699c2c11a653b462f385e900f53abe4e5913914893a6e2f385e900f939ee109869119f939a611d82ac9c37288c5028a3b13be480c4d84ddb9526095412692a100f502165a585e702c625542458ea3010934d652891d513a52d2e2f485e7080e4322342c2c11e4902de03f80811a690216032838280a3014405b85c1010a1a142a791c70a82109c21187151b9e3f941d48cf72536327c2f4903b069e25fa482c6e5026211b2342cb4b00a202dc2e080850e2a1a1402880b70b82021438a8dcf16962edc67b89049b9f020454d83ab1f6a4dfa342c68512092d2e02880b70b8202142f48dcf0bca014405b85c1010a1c548be8fef1bb609744a38b4b1a063dfa6edc7150b820ea467b929b128d373e2f487150b820e9c94d92910bce01026e2d043142d1d1e47c893b12ee1d1a64fc041007a151a637cc1d12912fbe61292fc8c6717cc02081630c66170c82b801101660b9c5f5d2f906952f8e2a08103080d2d2e2f485e700a237140208eae92d7281c8ed89a91562275a41ac99f11ee27421e2c53f0a822fac2138834872f14fc2a0898517c502de05b83c517de0e5c4fe8dbf149627a44dd937513410e5e1e2839717de02dc042859f23e222d445d87c70e72327c6374397878a02dc1cb85e525010e5e5f7804d078a014405b80850b8616fc2cf91f1116a22dc45c88bb0f8e21e463f873918de25ac2a786370bca0e5c1c6933718ea10245a54c7588d611a425382bc872f1a448198289072d31be8cc8fb297df0f1405b80510aa62fbc4fe9147149627a44dd9255250248f415d8213069e17cc3e48b11153e185411985f1081207bc8f382f097df2fbc0288553078a02dc042859f18de386c18d86e523e222ec39c88b50f8e31d464fc6912662447a1cec39d193d31d68cc89b313c227d415d8d57078e039c0e08c7498df02dc042859f078a47c445a8b9117de3fdc2f2804f243e4ad44d3915713a92fbe0288553078a02dc4b5914725020c6c576c6e50bca18f24b5c3c5016e02142cf927f23e121fe3c681f68a732ec44e143c5816e02142cf805112d614e42a78bef051221fc6378317078a2bb47ea924b03ce4252637d14715ee397c45b88b9117621e463f8739009e0e5e46e891f134e263415d8c032106073c94286c9192e0e5c461487f8a9e042418c823518de376a29cc96b00a202dc04285c30b7e167c73485530a7221fc6e78abe9cd324c44b580b7010a167c0288ddb10fe0c5c5768e3d8c7a1b92576c31715da1b9243fd1b11496287c4dd89a1141e274c8838045039e0314668887f0efa04a2704c9eb19a2269a6edd10d02120c647ea80e29b9f2cec58a496b816e01444b5854f010a17948de8bef1c12153c08483190a860c3c7ea8423044600fa4b5c0b700a217948de863d12d6382205bc0b70e313716028934722f920d674281258b0a3fec2bf40b7906a02dc0288c15024a153c5218a3b0aa637142cf853c9b8b014457b8a3b1362265c5028045039e13bc668879f10ee102402c92cf0a8d34765bf8d710bbd14f651e8997140a073c2778dc483a72dfc6b885e0824b20d405b8f01024a02dc41a859900a2074c5f783a31a3a14f4521805117de167c0268dcf1bb61b7c7034d1d9a3a07ac1894e0788d20f6c7e84ddb87460c2c1048c369b9f2bdc2cf8bff947a28144d88bff1b33317c66841d38a7e0f7c68881eb03da366421392a9254e0d1413f81d29b33150431e8b770dca1be4183834497df16fc2e191689697461c5f74125906a02dc0288b4b1e01039637d84b320f102de41a8051016e179c2f480e51a2204940b18a171386287c8218d990b3e16fc2e186ff1f8622d43e38dcf1f4503962f485e7016e20d402885530a9e376c072858d0b1e2a2427a9079161a3dfc36e82770c1503960b18a9312aa16fc29c848b016601940724ddb9102220c421807d00f601e4428887b176e073c277859f1b8b177c59f8cca824b17a42f380b7106a014468881631b32167c2df85c30022373c6ed831d114a1b946e290f30bee039c37d834f1c0e274c52589e91376283c4d082c10426011406281249c0f36b445a88bb00b21f1c39c8dbd07260f0c17e81cf058226226edc5e70bd234440b18d990b7e170c008810321e602cc5c48637026a37144aa8a77093e36ba6e7c1631696043c1d180b3068e))) (q (q (ReplayFast.packedGroup 6 0x2141c085bb0c7a1b942f98711237a360c03382bf0be210dc67d88391eba1014085865b272a3f92388d1930a2a1d0a2ddc72107890e0617a83a719ee17cc0068a58810b0f1438a85bb010a17a438883170bce238c06a82ef05da080430092a307011c462dd8959010a1c441b191ab115222b443c87391306199c4698a0711bf13bc3d048d391be1a245d989ac810b0f1438a83a711a6058c94d8b470b8a49d404290ed259525661e2855906321b940308521019e234c18f85c50b8e1c3c18885e71c4a01ea469c3a7169516ee1e285bb0e43156418c8e3c8b771c547b084ab878a0c5c60a84ab03d616ea34dc5c50b8e00522ddc22b0552239c7ae89390e2512ae18b8abf1d260c2a1e2c7150d3612ac58b87210b82152c74684090b760f145f189588b7729245278689141a312c5c885ba8e431c5434d84ab162e234c2aa872112b12c5e67b85f3162e38347e948d38e2a12ac44aca0d149246345278b910d1216ee43b85ba89571a6c38a84ab0b82152c55b8dcf16c622541e28be32059225634d84ab0b822adc38a8dcf16c6152c1cb828521a2101c74688d31a6e02d444a4b6399ee17cc7068fe4912b450444a89e113961a161b18684912b2254546c9c9128f0d8c53582c11c9122564eb89bd13c613bc1b1889491a70f5c8c944ab8d362a3425585550e4318dc1fd8fe90b8a3a6c0b18585093e3e82255ca8d0bca2a342558721148a281c757866709de1f2e45488790f432e344d94721951a12ac38887cb06c624c43d085590e42199c5138a09136a104c1098bd10582215c42f8b3316721ce416e82ff17be02d446947219ff60aec46f872114111e864a386670f41251e7fd88df0f4112ae34d85e90e2a0a142f384ab128e04645b14a8d8d361c5454685f31c1a3cc2816c2851ec345244bf4f2f86ca230a706c5c5090a16142f8930e9853004400a803a831307440c28188962f02047064a599c1a208a44ac68919791f2e4eb8c2913b51e864cd89e3144e282475689b48d371c543e5831f0d36156414286e5236e468c3d08ab726ca04b469b83fb277d1e8634d87cb0e2a0a148db91a3277e3cbc1b18a5913de27d44ea89eb134e104c15d8213112a0e1438986870f41296634d8715050a46dc8d193bf1e5e17949c99139114e22a445687c710f21ce493b90ff1f52315c4d9469b8f961c5452c854b156e4d9407383c50bca4efc4fd89e7133e0b241c3869b05f9296638a8a5913f6279c4cf902d1455296652c8b171e5f15543e5831f1c720fec7f485870a42020489985e51d36444c13e8712962f2c5c52c4cbfa55e418c98b4b178aaa1f2c18f8715009a2c5c9e3849f0afa161c15e9133001929667b085e5197e4e4c3448f2f238d1f2e38a85c10b8a171c38587cb14b20a148d24a5994b24efc31b8fe894b329642f289f30ab2240c87290370cca45b42f9824f0be220e48319180a06f240c2cf8ef908aa22ac0a28c7f206e30842f985f11ede21ec8a1c0cf0a412966142859f0e224e4c89c88a724fa22aa142c5591ec6036c18d82850ab20c6c52c82b50dc943964f089d713b63d4c614d1c318ba278a3e5c7150b3e170461485e521ca27ec4f3899f1456073c5eb8df50f9543964f9899714463c644ef4f61a49e32fa614c5c50b82167c38a8c291ec13fa62aa8e3907f6161c04382bd08c53d8638a85c1162d2cb64fd89e7070e2cb2614c04d1ec230a48a190e527021a2465f4f618aaa18dc71c8f610b0e0af278cd3c31fd12c5e8a08b1712b345044ac8a48962f4e4c58b8cbf933226cc51289f513c24f0c7d44b178d1232fc58b89a7130e4ef477c4b2d93f6279c4cf89d1165a28aa76acf191ffa229c45687bb0e723b547f54f0f882613bc78751d59c023db433151c793de27544d389eb1d5a263278ccef92649215642a8cd09d5b3c643668eaca35b265c4ef89f31796288a8c7c52323be037c1f093a4a2773db415a510d9e4e0d225d9cbb30d0626a2872cc2922863cbe1ab93810cce3cbc4cc89b30576073c9694f2fa7023cbc43b8c572275432e33e82b49ff726d44d48c5d13593c66209821301e23c645e84d03934e27dc4fd90cb137d30e661c890a95f7121c7f846b7808200fc03d862f0bd61ada338c051061219c42e383ab21ca17bc378c1610756447a338c30900a219c417a83a70bde1bc400c81631ff60d1c2e288230e2a424c67b83171a051bc6184867105ea01448c7910d0b8a208c36f90928ce30c240288afb0b8217148d686310bde471c00c8163002219c45f58cf7069e1c5436f8d0305de02d450a91410de1471e1848afb00a246b431885c522d245b2821d14919d2229c3dd9043139146b61848afb0b8a170402885ef231e00640b1801117d61abc1d48cf7069e2d6438a82a11a0618bc2f18433236246b450a51b18636232a8d6d14102c6046405980b50de1463e1848afb0b8a01448c3d16922fb1c2c83251698bda01ea57dcffb15f544c697f81d0a21b01443188fd91ff701441848edf002e058c54980110b0a121423d87151ff53b7e1d4901e95f72bec2f780509c0f26e476f8a0c95f701442f685e300f601f48b6430980a22bec2f785eb061205840de911e9a07340468192ac97ff178c215854f1c0e150c372813100990c2618480510c6a178c2f58afb0b3e2ffa184c0510bc617ac57d859f061213642ea842b17ff) (ReplayFast.packedGroup 6 0xcda212c5550c6a17bc21247bd84c202142f186350e2a450414e88ef0b8a171c3859065121a0fbc3de89478bde01ea3dec5550c6a23bc2f19141121a448c28f85770b3e251c5ad8319148246ac456873913e60d5c3de82bb14b11ef64c387bd1345251e2f180b301ce34348d88a412356229c3e389df1ffa464417e490d8aaa146c2908587016a0af42368057211204d476a8b2c853b09842aa80850c6a17bc14e890d1dbe251c3569067211e08a24a3cc49084b10941f7803b008231d2212c51b0b0e41bc15e842508c5243614e80850bde09842aa86350b8a171c387870b20ca45a40b1927521da146a130c08504c2170455b8e8d086210bc48685eb123b1014245812500ca3fb2486c0850b823a3421784310a9617bc14e8c491a21098604285eb04c10a762f5808484c302142f1829d04c224347008bb2921b09840428959053a098436f80850bde38042e291670b76255438585ed007e18ba2ddc5871edd162e7a5909f1e7a2f2c8194261810a17bc130858b1b4614848a080b50b760a140678a4113be251c2f6886e8b77162c290829d04c202142f7831d01aa3f622c5c6e105390e06384836d04ee0d2a14ec0850bc60a74130858b0a2a43b40a283810e2a450452089df08aa27ca1c0c29d010a162c28a85ef0702460a2c5c6e50e2a432a1c0c0850bde380428a895517c50a7604285e305390c460e78996853b0a74188838104c2162c6d1851b125214848a08587016a16ec8cb88ad0e720214130891d1fd624342f785ed275d162e188838104c2162c67d45bb93ce28ac4fd8bcb133d162e1c08085053a162c03f83110b12145c2dd4dcfa786420a2ddd3450b75234e34383038d86300c18145bb8cfa02542f788d28b1702141308cb32646162c2c385ba99671ab49e245bb99661abc80f82a70dba18bc2f68432853b167c1c08261053a368c8a08a41232e22a445588ad10f231fc39c85bb05762f944eb8fa913d50a7604283110bde0e0414e890d151a01ec2f68084853b02142e285c70bde081c5f18019002210cc04286af04c21c5436e837d0cfa18bc150829d050e418c67dc523016a46b21c0c0850bc60c441c080850bde33ec4868be299f7098468685c70b8a33ec0b1801101662fac1d480d31d463cd267dc0850bde2f8e8b48a8d8b8e17148b6438186222a3404285ef070224347ec4381810a17bc13087150dba2f8c1c0431184c2156418889290b8e24c475b8f6687031c5476f838107561c348639064870345041c04be38032058c9b081191526145c0594a8d810a2a344868fe2951b148405a8da3228209845208a8d13bd0c461308559050a368c8a0893106224dac1c0c7130d0e29043908875161229ac8d4431183123d9a130c0850bd602142f1831104c238041c08bb39ede161c370925c92b317b48c943819c0202142f782f50bda3dbc8c985870b8a171c4aa807b1045098618b831907021b8404285ef040e368c28d8521217a161c71180ad04c217142e38011078b0eb48e74261803204940418261012a19f48bb4381862e0c641d386e11b46146c85e927525350c4604285e3010a0e041e283111c02448c4ac851521da15f45fb870f0619256637282e121950c460428381078a25642e285c70e1e49641884959810a17bc84287150cfa025446992a3121a4e3c47148d386fa22546c14381810a15643a98380912b09848ae4721a3ee1b121e2c3a70bde0c348498bf702410e060428559050a1b9438a91410cfa0ad428d89290a42161c05a80cf07020f142cf8a41235622ac63f891d0c4730844e045bb984226a21e2d085078a1c4c1d784ab9fe249e42f78f8e878b42143568623216e32ca1c0c085074e49d430d8712810b1c541e280850b822adc1c09017258e44b484c85e90be63a3c44a4381810a1704746854b078a4d941d383df247102161e28715010a155446984ab070246f42dd83190dbe42243908903001a12141c28a410b8a16140a289c906c61bb445088ad0f9e1ce459183c3039e2632481cea518e91c861e285bb21121b7c18c808511a612ac8de85f3040e155485e872108d2006468545bb8e2a0f1404288d3095646f42f985550dca16ec2e285c70e1e0624188890312b229044e482b50cca0d8c5358b63915a2d2e39c8b17a3ee29665e0899692b3148485e80ad0619240e48183ef08ba01ec06781429207146c2908587019e17c483748d38aaa229431b83fb21123f247f444ab878a1c542558317112b3d84520471197ee0c4a255c7150cfa0f1404285550dca0ad428d85bb0b8a171c387831124ea1c4460a80850aaa12ac85e47118aaa1b9433e82b50a3638948318285040e0df48e5830a8b770c7c8478fb103d6236a042c7110bca021438a8711162e27ec5158a0d1492104c1e285bb237a381c1a889d08e231c5444a8085810a17941e280850be61c541c087110dc20c5c103837d11a617142e3890324ba418c2c385f11ede20e42908011016a02b49d386651392247648e89f291a70f1418b85f3040e1b842dd87210be2464a390ccbf0e2a0f141c0837d0a42388c2c2865b0caa19843898287075a0252388c0850b760f142f98715070218f437287110b3e1c3c8de87211c0214542c18bf71eb91c861be82070be220e47ae830b01ce02b429190632396199437488a7101228ec511853708262812388c3c50e2a)) (q (ReplayFast.packedGroup 6 0x3962e385c501ca45b212acedd00ca095228ec5ed128d09362ab851c81cb021438e80e50752170400e8f950df641e41b9837507ee4a645578eed002e3d5c5ac80b512320a841898ad881cb0ea42e0801d0cfa2cac07292fb1ebe2c845fb824d054201a41899059016a2b6636d88990ef64cfa568d32d13c103961d485c70b8a00745578ad1091641e44aa80e500f52b461fb84a5230a160a557c01907de4a648c28aa694b342946cd4843836a1c4a2ddc15f0b09007652c890d0b7600742c48c2b1085296600e85bb211624344c2c5890cee497a421c58927461d0c2f291928f3f1c3c18945bb810a17042dd859f003a1e7c47e893f12f6282c5568a4714520a2420984ef130a110c1f188430e39261627784131002201c55c862514ea21345ca8dcd0a6e1a4c2ef8503032e073c30a8aa3103d210e7768da30be2158c06793268f3f167c00e85e504c11e462f28e008e431c2c387858921f62b9c33a86630b060d0437d4621947628145b68a2284f30e445334137a2f238843f6401d921a04dc00e85bb010a16242bf857d130a09e45bb85470a9a3a140d980b108724e8c70085e9215d10e62c4857d0afe056c3c8908f074e3d7c8f58e231dd909e65058a47149a1a24277858912f624fc51486210826314433586690f3e21745c88ad118fe21dc2218c8f19a20f8c1598f41252a3bb42ef8df11c4616b408e8f92844308047de4137810a467c09b85bb003a15f44c2857f010a08845bb85470a9a02c40d98fe51d0a4a3c26b871d211e17a470093a28443021438e8085003a15fc0a2857d0b760884390827923d6128438983851eda4b8c21c47219c022962110c01d010a04dc2bf857d0b762a4c0ad81610f22210c19f83a70df6199458686d31d7e225c54f8721044225663448a3a908749e41a2907908f63f1c84f92b7002647223c8c341155e1bea156c3a90e2504de042871d010600742be8a7700fe15fc2dd8eed1b464c8c0bf80af0752376c7af80df0a9a04dc76883a900fe020c3698897153e1c4c7e78fb11c3509fe0e3896484f34a54291851b0ac6033c2f385e910664cac43742558b8a056c0c5858317d61a6c2454221948a289c5049203136903960098255227a0d1200ec0850b8216ec0728589003a373c91986d2803b03942bb90630b8a007489e926e803b16ec2e085c50f2203942f385890b8e00745d9801081cb24340728791010a17042dd91370ac6210c1f18221141628a45268bb5148d088604285c10f22039489b8563108643b41fe83f507c616ec11085e925c625640ac8b0c844302142e0879101ca44dc2b1884307ea0f8c2dd82210bd22562110c0850b821e4407291370ac6210c876814507fa0f8c08e870b0e1e171c2e2859f0b76142404c815900222c3403486fb069e09e413f82ad26fa2b645228a27141235c411086d295b32b84104911d05861b5c448889916661f4440a8c7f05ba2b6419c8247150a24dc5128d5b17b2354a421d2950a46477c06c80cf161a179c2f486fb18f63e3a00ec881003a21ec4219121110d373e5268a530cce1882072c90d0f2213c42e085bb010a1c3c2f480e507c636541fa895512b3220400e887b176a210a072c5230a36158c06c80cf161a2564072807b0af60482658cc151d824e6c6824a59a52a28fc369937d112e2a7c995911c8f2302142cf829c8c43282c5148a4d18ba291a30dca3b150a28f22ddc5eb0bc616ea255c5c1010610c46598791095516ee686861b0b7617042be8e0126463d4482b461b8b76186c2e086210d5a312482b46218b823b7c0428a9b0e3a41942c48a588c3702148cf85bb0b8215f42bf8e010c3632c4310921b224932c62e08cb08c3717042bf857d010a3b7c549816124f2186a2ddc5eb0bc634342dd4be38bda1c4c1d88cb3054e10cc31745bb8b762f8c042857d1c024a546e7871c9c0f17b4701c5ef00f1373e2be8e010afe4e8c732808100ce17b42454721a2a2225c43c87209a1b162448646038c060ad2658d3570e252f8e042859f0bc62f8c2c48cb097c72f8c0428dcf1a1a1c726e7c5c70b8a45f2686c0850b7644dc2b185c50bda10cc5f185ef0b3e1abc03d862f019e089c7768eef0df60d3c6868a3e9a232e345f488be9a1b27cc36d8899113631fc39c8c2113ae22fc4d44be3810a167c5f185890bc632c267dc6671c0532c68a08cb114163b145294cb18da6224458486e9166e28325f1c5c50b8e2f8c645c5e322d92f8e2f785bb010a17b42f1913b19163d9403d45bb8bd616ea5e5c0d507012ece1d492748c371c742f7861b1f1e1c4c25291008b77178c2dd4959961a1bec65880e48b7716ec04286408f7b2f944e045bb8f7a178c4ac87bd0b8a171c6ca85ef0bda178c2dd895500f645f252cca9314b11ef62f187bd1dbe24342c4857f152605848b68a598bde4a3a3dec90d0f7a368a486c0850e391ef604285630e3a16242e285c70bde148c067918688a3282437989b4884b28fc50286f313610a7651f8261966e2812042c08504c20a742e08c12853b02142f5829d010a098447786350f7a10943568cb320ce0c1438944258f7a098404285550bc618d438a9141053a23bc48683ef2246049448e8145084a057c00881890d5e421480f8385167618bc228813b14b22cb64f38a2b137227ec6e7899e94b3465c45088ad0f9e1ce44f983571c26) (ReplayFast.packedGroup 6 0x26c479f8da906b24d64461868d1ae50a762f18a3f07521c742cf86d3113231fc44885770bb228f443183a90a3a2d644aa823b08de194435d8652844700742e0859f04460a74086937d0da6223c59b933c853b167c2f1829c84471c2c1d485c50e3a15dc11183ff087200640b18b5912aa122c90a84a5182a227c305443987521c7421c8577951215dc55344398b820ffc00e859f1da228fc369888f0c4a41b2201c3db08050ffe11183a90b8a170428e801916b210cc150862e84471c741d484f10b82171411182b520f612cc791857b08660d3415090db0c7d088e11185f71655088e5868640826f013423640e58c9e1612042c3ab0e2500fe1d682230625007600e813707ee00fc1ff80e5010a243400b858917e61dd21ffc137007e039400e83ef07ee10e44864085807e007409b83f701ca02142e383ff0e3a1dd606a801d0b124b8c0018f57012634f453944398b124b8c2f98d74807f24343ba803f002e007409b83fb01ca02142c4857f17e640a47ab80af19fe0b843558549272a10e23bac0850e3a03942e2803f0b8e004467b85c1026e007404285891eae1dd41fd84388eeb021409b801d07f628fc01f85c50b8e00441d680850b82039409b801d07f616247ab86d311361ce4191830d17ee160c32a86fb0e430d3c58b41659782263201fc90d003a04dc1f780e523ba0ffc2c4857f026e00741fb83ef07f60394042816500c6056c88a8cbf0a92045401f84398f8628fa0b2c069130a05921ffc0e5026e00741fd83ef264e2a3201fc5f3106600fc442885110de0c4c1a883851dc907163438efe826f343409b80e5003a29c43a1857f038a4bec95192cb14ba148c05a83ff087247749914439810a05845978d9a87ff01fc67b8164838b00741ff8137921a1704072801d010a16246d18eed0aae1c848ef85eb0bca2ed2072c0e5038a04dc042801d07f60fdc38e91230b12342a072c90d026e071407285890afe4e8c23085892596381c9d14137810a1c7404281c50eea27e44e784392246039400e85890afe15f47c8814523d626741a887fd026d1dd6042871d087203942c4801d038a448c2bf81451f220fec8e883850dae27cc448889b0fa21ce460b8dd11345193e26983dd024910e6686843888c34dfc4214439803a03941ffc57f010a461438e425580ca11fc03c8164838b09540e2801d07f64a8c486836d8b122c347ca4255921a071400e825507ee0dbc07280850b123e5497d9265050610e4618436987524bd212ac25512190d766ed882e84ab021407281c5003a4b042c483711f2a10e42be83ff050630c20e2c01d01ca07141fd8d0d06b907160e2825486bb15fc549815b1db909560428a3e838b343407280850e3a15f400e8a930afe056c76e91eb230629dc2f7908f202e12d49328251128e41e41a286d5070a225c4478a9f14f6288c51e88f112de24cc81389df1476326c3448e5881cb0074042859f01ca0fec2308a4d038a4b044ce825520c616241008a530cce4174620834f039e37dc3774255803a0fec04292cb20b90716042846104aa27e45568289127e23f4072859f003a273c161836d20c616241318a5306ba193c4ce8b6f038a0da2327c3fb0aae148405a8f2486db0214526801d07f6171429191df08de0db400c848b160e178c52990c1148e161e33388a910ce341a1b6c01d07f637a42ab85c5231d09560428461155a007407283fb04aa0db49658ed084ab02142308aad075249d40428461155a0ea4526801d01ca0fec6f4852315c2155c05a8e2304760a844ce858308de095405685e317d6291c1a78689010a1704514859f039e0c4c4f288f30eea016443187e710961a5c3274255803a0fec12a852286db15dc2c39063003a0e045e5836d17d6145c5684461810a467c2304ad18b8e171434d801320dd1186072846115a22432597d09f1e7a208c0e786d7165e23ca568c5c1003a37a42ab83fb259624e49518523016a171c2e28b0d0e1e17a42f38ed11f2a00fc189858a88c32434072801d07f6148c6f485571c46160c2e28ad108c22c1e33c8b7695a30394387801d07f6148c6f485571c4617a4090801d01ca1c3c1fd8ae10a4602d46f485570b820a84568899b0dae2dfc44c877b02462c1c9974ad1803a039438783fb15c20a8411d85c10a4637a42ab8e230b06178c23780b51b9a02b418986d51122225c44c8863153e1dec6a98ad10ca5373e78d86529b9b03942e0801d1bd2155c1fd85231c46160c23785e30e1e2b8411d80b51e4e1bec5a386650db6224444b889910c62a7c3bd8d530c9e2b469ce868915a1354e4cc898b22ae261a570cb5915c1039604280e5147d342e97181cb98561a020e2c1cb038a230a5dac49f176934161d6831295c3146c29185571c464432072cd0d0b8e17148b6801d010a2b8407292cb01aa0fdc876815900d21c74615d2e30006416a072c0850e3a03942e3801d18560fbc876807b0bde32c2615c085003a2b8407285c10a46477c97d849f0a3a2ed656c83dd1a152ece24b85d895c3039400e8ae11eae2ecc87685c117ee02143e183ad24d51f0e36a89c9111e29ec4ef91910f852ece04280190b8a148c8ef848b094a1c745bbcc7b0df52b8607285c715c243b46828ec116561bec89f4ae1803a02142918edd03162cac37d871c95b318ec557c04d08cd251e03283f71db9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10248a0909306260c640738a23106213dc2984831905220c4584877d1df220d244fcffd13be288c27b8387115e1b3c2048b3916a218ba421c715140a27cc4e48c1f14811c2e00e82230e16014214ec01d1f8109fe18b909284470a742e0801d04fe04341d48223147e17ee421905c84ff170414e82230b3e09fc5128a27273a1b4c44b8a9f150a082438785fb06160c5460889928bf71b4c44b8a9f249109fe111829d05aa0074144859f04fe2864369893b12ee291427b888f1132189463f85330f4a2e546ad80e70832105c2fd89e3075a0c3418a8b7f0bb517ee369889918fe223c3128c0501ee03d453187610fe603244018bb307d909fe14e82230b3e17ec13f840f89ee1b4c44786250a66039c44b8a9f075a0c34189831504122a14608899884ff170414e85fb09ee167c369888f0c4a14cc44c8c7f1a861e944488aeb163a225c54f8879113e088c16a828904fe10ec20789e11ab6251c4ea83a91219251e20b868909ee1b4c44786251cb622445758b1d112e21e440a82d1059e1c7c755875f0fe203bc0648fd7100524367a4884382c62c8438e440f8da6223c31287a509ee14cc4488aeb163a225c54f840f08761b4c44c8c7f112e21e416a8d5b108623ce27b86d3111e189429980f501ee301472d87a514c632643b08ac7019210746e3880284ff13dc72d87a50a663afc07b827f081f2b349b68a8484ff356c50384e9081e09fc3358d868bf7227c2e0829d044600742e2859f142e1a2440c84090826106420b89ff0da6140e4b188e5112e223c44d8a9f14f6189439c8a850412140c29980e7154634144ec45038412258c472827913b20eb41858313080e0c540568561009a483c63a834f0bf60bc213cc5030d9a09e487b489f8b82288c51e829d003a1b4c44786250b3e28546d580e70f4a22445758b1d09ee226463f8d43112e2a7c51d8acd082e2a1455182091a0a277a437c9f513aa2b348b9429d8bc628fc2e0829d10a3178c511429d84460a743e1859f0bc60f1213fc4ef081e2f9413f85de878b1b4c44786251b56039c1e289f31d96277a3e1c01d0e17178c50a42af8b3e2cda14ec3a90e3a2c840b1851c844700742e08223053a0abc52689cf021a0ea45238689003a286c2cf85c114523cfc27b897b127e23f421d8289185e105c27d8aeb10c628fc38587c322b614cc4ce882d106221e454f8b39150a0824437882f13ca143c0808ed0905f105c20c84f71d32086476187f11d563f5c5c347c395d61a2427b8c2f082e10644bd893f11fa0a24073850f13ca2a8c07b8a8514c62e443f9887709fb3f5c60044fb8d1213dc6178417083225ec47e882910ae36ac54280e704122a8c18989e4855f00742cf85c1053a0abc2bb87c311d2259c49589ef138a1b4c1a8905f1122223c44c84fd09f62ccc63f8d5b0bb213b46f3914a8f870abc14e801d0b8215dc27b859f0da6224444b888f11322bac54f862518fe2c743d28dab1cb6350c07387c31e36272c72c8613083208245518d0513791f0e2cf86251b5629ec14487c3148a27dc1a88419082e0b0c88d8ee3154a40c405f881e8f87167c3128dab01ce13dc3e18a850832105c6fc8209154634144ea47c389ee37e44fa45779422270c62289ec855f0ea400e85c1053a167c3698897111e226454f862518fe350c15789c311aa3c6c4e589c51cb229d430984191b56082455180e7062626f2157c01d0b3e1704369888f0c4a224414e8775055e28645138dab01ce1704513801d14320ea401482c113c6143e768914d06250abe00e859f0b821b4c44c8c7f1a861dec44b8a9f10f222444318b3316122bac1d4822308760a743ba87c3105e2894474892b273a2a146258d5b227228ac2bb870b0bd20abc42888f71326143c753889e8a1f1b4c44b8a9f11222bac1e5850f00f60404924489f88361fec3f98fd70a15214636988911666218c44b8879113231fc2cf8d5b0aee0abc2f48aeb01ce2144287c3cb079a143a428c0e704122142157c209055e1994334866b0df62e8c1a782df1b1920be00e85c1053a167c11187750f861b4c4488aeb1c6e223c312859f1b56039c3d284f71cb62c7444c8c7f1a86225c54f887910c60ea44178689150a105c104870b10a32144437c2c7058a0abc38f86691a9d2146768816317d602cc1a78dd8905f1b4c2cf889918fe350c21d86d31122223c3128dab113231fc44b887915d620bc421c4e70d1a35cc4d9482f81ce1e9427b8e5b051217a4417841d0796371c287c07b0a1e058c530482f8ffe34a439747fd85820c4c4f047c3803a167c369889918fe350c4478625112e2a7c4488b09075217042b388e5124e284450b91390d122a146258419143a396410485770e8a14cc0738aa3062627623a2c6d3112e2a7c3448e59113231fc43c889110c62ccc6ad86890f861b1474f8d07057213b43a247c38cca19a433586fb17460d3c16f8bd8855f1b1432682af1cd11dd61ff89c90da6223c50a8a23267627ca1ffc3a907fe28f221cce910e3d0ffe369889918fe350c4478625112e2a7c50a88f1144628ec3d28dab150a106420b80e71546082418989de853b0a741acc5e3147d0a7614e801d0b82178c2cf86d3113231fc6a1888f0c4a224450a8359138a402c6d5881501ce0f147fe4359947a1b4c144889b0e72225c43c8891166623c44998a2313e6) (q (ReplayFast.packedGroup 6 0x13ec79f8419166626dc15d857b00e21f7c2e289e507423a54189834f01ce17041e045c58582455c5e1885d118635aa2bdc2bb038e15ec4f28e9506260d3c07383c90b83209c6d5457ba11a3b0a287c37106b90ffe1d48093055a0a947af8687032233dc27b82230da6224444b888f15d621e43128b1d1cb60ffc28786d3112e21e472e8a9f1cb213dc44786251cb60a245b68acd0aeb16b439787f71fae25d2287c289148a272c2d68e37136613c66018d730cd6230a044ce2d01110ffe111819109ee1b4c44786251cb622445758b1d113231fc53d8897153e0ffc1d48093055a0a947af808300fe3f3c3438cf7051214cc2978d4301ce143c278857513c627347618ccf239915d60c886d3113231fc11184f70752224444b8a9f15d62c7444786250a6614bc6a18d5b01260ffc1568687010601fc7e782a51ebe396c073850f09e229ec43c82890c2609e44d28c031ae619ac69488c289e31b4c4478a7b139627843fe8ec30da6226463f8d5b11222bac58e889710f22ccc14489b31786230c6b943ff83220ea467b852704460074144807f01061b4c44b8a9f09e21a1c7e782a51ebe2d641ff8a3b0c2210242ba8fb10626045409981310c7631d431045758da6225c54f84f7111e189451d861316da184456685ad09ee1b4c44786251cb6225c43c8e5d1932277c369889710f239742968a9f1cb213dc44786251cb622445758b1d14f63d1441789c889e30ea4201c0930e250ffe29383fe8323007420189ed044606442d48a17124e258c4728a1b09e2179450c85750d120eb429489d88aeb007450d89ed0126285c493896311ca149c03f8083143215dc344852913b24e5429bcfcf0a630c4c185831526ee0452294c6db112e223c54f8a7b1cb240c2281c6890da6224444b8863153e312c72c8529175e205412392e489e3007450a44c7893e435a201c289003a249c4b181910b5216b403887df0446285c50d809308050d761ae83691511100e00e8cf714321a2419282890dfa1b4c44b889b153e1ce430982ad054a26ac57291571d2a0e847d541918806088c00e8a171436149c1448083012606449ca86870d56286429885771032102420c84170da6140c50a44038446007450b8a1b012633dc50c8689103214c42b38a15082e106420483a9124e258c4728a1b0a4e020c3698897111e140c54f8a7b0c4a270c542820904f2276481d83130df2039c3a2853284f3105c20c8279154614ca111c093203e3b7c2f187c3044628fc2f183ad070a0a242b3851d0132014c4ef43c59e120eca029c5a90b5a13dc36b8891111e226c57587d114f6189439c8b1d1cb63c2496f874b0ea21e140a889f30592348c1e28bd700a62e8a1e2c3530782099419940538e961d9436b889116662bac02986d91b9203240ec8ba487674b7c4b2872506a60f02111c7c301263b7c2f183c5147d03de1ee8ff0812700742e285c7012603dc645805081ef024c55682230b8a171c7e385c50b8e03dc7f28d9d0f3d03de2e285c71e961a6c2e385c50022004c00e8fc30da6225c54f88170fc2170484f859f111e18946d580f50f4a106420b80f714ce2a1444085e522d9088e04985c70b8a322a10fc3571f31024e1118093003a17ac028409381261c720c8ca110a0227b2049c2230b8217945118223003a170441885370bca17cc2f8807b19ee04343698897153e223c31288990ef6087c1d685750af6167c2e285c71b56039c186863b13e6131c18a8561012601347ff84f108060ecc53986f702b203440c8457b8bca17042cf801d0f4a289430a82090626039c08080b11326160c47b837f093e19541d989c4843f00742e0822319ee0434369888f0c4a226463f889b0e7229ec44887d116662bac3609201007200742cf85c10512088c67b810d1a8620d404c86ab09ee2c746d580e71ab6087c2ba857b0832105c818881f038e0e2c1e382bb134915ee2cf89e1259a0e1c16480cd016605142bd815914e61bec331834f04760cca10fcdab00723ff410f8419082e40c4421421f93c2272c1c380f7043e301a360c01d0b3e17041118cf7021a1b4c447862514f61e9490044c780721b4c44c8c7f1a86226c39c888f0c4a225c43c8dab01ce00fc2638419113e0bd4144881f1b521b0240fcc11103d1b060e3838b0bbe0f1c36086bf16d5227e04c85f100f5131e369888f0c4a36ac01c82f511361ce444b88790512272c1a882c3223636a45528df3103e26cc27384c71ae5210e6d58ffd137a0d4473982dd1b5237cc40f421f80720d441348e4505be087c6db4835a23223744fa89ef13aa14bc29980f501ee3aac165906a8a6f088c67b85c1003a20c408682890b8a167c5088a1713da14041d685e50be2021c3698891112e223c44d8b33153e189439c8537082620d44ff8c6b0c760c542b0804d1fa114de29b8b270c2920d64b188e513860d441618ba505ba36a46f98eab03e226aa280c92712c623944ec91f905921b6c4478a7b0c4a348c17e821901ea03dc7558a750a5e1a4c2809030906317ac11145319432285c02d89fe853b261c54189a48447088c14e85308e171c548a045318446007402885c10ce21c2c298827f0b3e20c48d88835144613dc9044835a23227bc4ea8c77131920c613f89f3144628144ef82c91b423242298c6af0b3e210c31a89f3113e089c1d6862f0e2a) (ReplayFast.packedGroup 6 0x22b472a898a867746c452090c508aa26f20c8d11913de27ec4ea8ff5232e3ff445391b110122ee44c6417d80fe444c357901f0bc61c541d685ef17c624c436f817d121629048218a3c81ef1c7407b869b01260644514801d00fe020c3609395075a1aac3578fcf063e408c7f8833b093e29dc1ee86468d831b042f2819101ee28a436080930d36007403f85eb0f7e1f0c598853f093e0dfc2a88ad88f8703dc34d89f90d8217ac20489b7148e27949b193508f7f03dc049819114521a6c36085eb003a1aac6618f2b010647b421a8565118a040c8f046c181ee1a6c4fc89e5070e0b240498191145201fc0418a4d147e178c52386890d82103c48e88c5081220ac4db46c18106179c48e92ec881f0064207469b81ee024c0418cf71892417451f45c5953e0d768ab89b681ef03dc38e433b8106247401f807a81ef0cec049808306ba03dc35593950b8a179434d8cc3070a3cac00e85f30d8219548c4849f06fe1efc3cfc093063e1b4c4478a7b0e2e1b4c44c877b111e29ec3cf87c30aa2262c77089a48f87150423680e70206010c5d3898a8f7f007404b91ed0aca040c462479fa47a26c238bc9e105920bf407388c50e2e150219dc09306ba03dc35593950b8a179434d8cc3003a1b4c44b8a9f0be61b0432a9189093e0dfc3cf88c50a7e040c19d479f93aa27d420486150426269a3bac01d0e8b285c4f689d9059229fc4d5469b81260d7407b81910d5617144f7939513b61a6c51246558caa3932360c07f15f601ea34dc387059229fc4d645c58bd603de07b86d28a1f231429f810906772b642b240f7810601fc049835d0a1e03dc1d693951f9e408c7f88a77093e1a1c19d831f003a225c54f85c50c221024323c8c50a7e042455785648b8b3b4451d40f786ba0cec07b89f7148a278c164838714fe26d207bc6d706ba143c19d8897153e024c04185c50c8e1b0434d888f14f601fc04189e105920bf407388c50a8203dc38bc4350aa2266477089b281ef006407b46c1912e2a7c34d89f48c8f225c54f8083070a1c4c32392430d37312c20487bf1189191e34392ba8c434ccc4f945c593e6223c53d93328a6346444ef433b8a1e0d740418093203e0e141d685ed123a0494462842b0bc628f4369889710f2281419d842599a226c219dc89113e61f440a289df05920cec32384248a1f0d740c8807f0106024c00e8a11144e27bc4288a25273a1b4c44b8a9f150a082428783ad0b8214c44e245c18da6225c54f8c4b11361ce443c8891166624ac4b388e91f6e0b0c6d48d9f08220222287ca2707431b4c44b8a9f0af50d7638e83a9012633dc0c8807f0106143c1d0908f0d0e3f3c1ae8fb106260d3c36b8897113621e439c88c9051223a44958a27241626b40e681c709e10e861d0809319ee020c36b8897153e17046248ed10b89171e66889d68b8b0ea4661868724e5170604981911dbe1b5c44b8a9f19ee289c2bdd39d24910e861d080930a1e3b7c1d48cf7032201fc0418a251396330c36b86871f9e225c44c88790ef615ec18980e7021249a22bdc083189201fc51d85e900f6103c281ca0719a226ca207c42320950e8600e80930a1e3b7c1d48cf7032201fc0418a11142e28644e18cc30dae1a246248fcf112e2a7c3088409118a039c1d0810906463ec21d0c6890dae225c54f86110812226463f888f14f621e4493896311ca01fc4ec904b05820bf44ff839108223bcc04442ad8aea09e2111c5ad1e2d064638e83a10bca0074293822303220ab408683a101260c7c1448083081e1b4c4488897111e2ccc43c8b1114f6140c29b857b03de4d541009337136a2a249ca83ad057608e42be868723a2323c0218087093e119c504457b8322024c71883e312e914de27b86d3111e189472d889918fe225c54f88790d12016c82f8c4b159a396472e85750a66356c4a34503803a149c111819109ee0434369888f0c4a396c4488aeb163a225c54f88790512256c38b89f708761a245428acd1cb208242ba853301ce3414437440f93ea13dc293807f01061b4c447840f09f627849ca83ad0a6d13ee8f98890881f37e44e543a1803a149c11182ad021a1b4c44c8c7f25c2159c144801d0a4e088c0c882ad012604341d086ab272a28ec27b86d3111e189472d889115d62c7453d840f13e6277c029c5a9070e40c40028052881f0a2400e85270446064408680930d564e5427b86d3111e189472d889115d62c7453d852f106a105c20c903113bd0f1658e83c514c50e861d08a3c87ff0c2c9c283128743064427b801d0a4e088c156810d0da6225c54f888f0c4a159c51d8acd1cb622445758b1d10f20a243448e5d07fe0e84369889710f21a2472e8a9f18962a144488aeb163a223c3128a7b081e09e44ef43ff8a4e1b4c44b88790d12397454f84f7111e18945668e5b11222bac58e82890eea0e862d6872f1026140c4f942ad8322088c03f808301260ffc1568fcf054a143c5238cf7149a1a244bd893f064a0a2437e84fb0b5a16a403887510fbe26dc15d857b0fca215c43a91570d920e847e5457b939e26dc15d868912f624fc47e832509ee1bf45758b33234215ec4f283a11f623a54191834f20f204741e0848f0fce2d5c5c88b6d19d915ee15d86890582455c5e18b911186245227dc3a90a1e273c67b8a4d0d1225ec49f88fd064a13dc14486fd185e))) (q (ReplayFast.packedGroup 6 0x1dac3fa8db5173625d407c89091fad003e04980f70016003c00e810d0156291c4f28a4d0052215c1ae4029896a00740868a4714522bac01481530b8a20b20a9c01d143613dc52382230d12007450d897b127e054c3e48879153e314434f8e5919321fd427e4153939e0c9400e8a1b12f624fc47e86e7147e17ec1c2815302da2c345fc8f95016a2a24100840a82a71a240a982cd05960a5442f8b910e7221dc0d186c31b9219a415987d90781054e34490f705f600140038e59043637245c88877034500a600e8a2914360b0401440ab8d6a02146cd406f9c6e054c055400f801600740078a19144e278c52286d7111e189403782158832191a037c01d14321b5c44b8a9f148a01bc6678e590f6a13dc4478625044622444bb893b11f2298c02e872280df007450c84f70dae223c3128223112229144bb893b01261a1c34a8a630ec21b04389838506b2183c29a82f71029003e005801d0ace003c03789ef13b64e741c38aa080df01bc27b86d30322224444b888f15d6218c54f8625163a08543448e59159a09bc4ea881505a20b3c393880f175e091429b426f8da6225c43c86891cba13dc4478625153e2b3472c8a8500b622445758b1d04362a8c2ba8daa842b1b4c27b89f509f62782037c8e512c6249c50b89ed13b21a24294806f0b521402007c00b001e0e820d1c2b90cd61b12035d32d1331003e007800b003a1b6c44b8a9f0c82064400e8b7d0db6224444b8a9f111e189432084f711361ce453d887915d60b5419286e70dfa08543448b6d1cb22b3472e82ad03463c24137806b198e1154361426f8db62244575889b0e723c2444b88791cba226463f85750bb6071c3df4215803a2df436d8891112e2a7c44786250c8213dc44d873910f22bac16a83250dce03dc049897313c2085411184b504de0dac78486c30cd219ac3ec896507810dae3e181cd1e0e4832137c4f70db6223c312822312e6226c39c88971622224457582d5064a1b9c04986870d1e298c64c87d70e821c4c1c28f091366357c770836b04e609bc379804886b31b6c4488aeb11361ce478484f7111e29ec17d8301059a03c434d42ad8d12397415642158d6a02147e3400f8016024c36b8897153e223c53d86af0c4a003c4488aeb163a21e419280f70dfa0d6425a86cb1cba1f6c10a89cb137a016c156cc4b1cb22a1410d82ac842b1b5c4488aeb11361ce4784889710f2397425a8b1d111e189453d8a9f166608544f08e590fbe1b0c334866b0ffb36d480347df8dae1f7654a8898842b3c2472e8b1d09ee088c1608f3b01121b0c13486690e4a259402a8a630d920f1c3fb82150bae2f3c6e38fd68fb7397458e84f70346088c3e191a117f2272c05e82959cb2299c54241a39cba278402d8e59150a0a542ba8dab03461f723e1ce5d163a13dc111838f0f7f298c36186691a991b0e72e8b1d0d8a1b0c78589648d97002c36b8897153e1abc3448f1b13c21b06160906a86b32c7427b86b5010a3d2c0098011002a3f1c708881719ca016c3448c4b1cb22a14566821b06b11abe00e8641942e2764278d15713550d66551882e8017002c1ac4039913231fc44786250b5a36ac0cb85de8017178c005403583de08ca005c01d0c82002c04980f70d8245b44f98a150d5e064c51e86d7111e18940078a230dae225c43c889b0e7222445758b1d136213c4835400f807200d4007892a8d830074320800b01261ab4389838513e62854357c6af14461b5c44d873909ee26c46af8ee1069e265c18a82ed016a1b62357ca230dae223c27b8df913911a6e06486d88c9f19ac15b86c48c83178c32044f185760e141c483270e260f2434381cd09e119063208a3e8c8f16a43d246418016007450a86d7144627cc4ef84f709f50e7e4fb838713c5064601c8035181224aa005c09301ee064417a908f074e1ab4411816116420d3409081e91972002c7d841918bc6064219dc4ef039e263a0c8c33b032200741c28a15064a1b9c1cf82d5147e288c4b78a3d11e226c43698891112e226c57588790e723c246018d5f08ab19a433587d8873f064419d8385144628fc49989df11e226c481389c90da60e7c4488897111e2ccc43c8a7b178635cc79d8ec3041e230a19dc33b147d10e67848da6867706441d5833b003a03dc1c28a1508760c9430686e70da6225c447889b10f2189439c843905aa45b4511896f1266277c51e89b123ee12d427b82230d1e357c0bb83c711e601c42eb87db0d9619ac1b5443983220eac00e80f7070a2854369889b0e72223c53d889116662bac4b7916d144624cc4ef8a3d11e226c481389c9096a3c24761868f17864a2417d433b83220eac07b817d0126190407b8191075641942f6833b002e058c11485850c9e18ba1eec5ed067717bc03e41918bc6024c38986ad0d0e007407b817d02c215fc590812515120f2c131912f1446285451f84f7004e1b4c36c8891112e223c57588790c4a39746ee8e5b1392375c0638439174505f6356916c81ef007407b80510bd603dc049817d003a014403f8671203e17b438a83ad070a020c48e81250a82051488985530dc2178c2f7890b1482465c45088ad0f9e1ce44f98b231fd505f600e80f700a217ac041801d01ee01443578093203e0a9c33885ed0bc61c548a083ad070a2474092814502fa18d4317840903220cec596919708aa) (q (ReplayFast.packedGroup 6 0x3c07b806f02a204444628215012603dc004813100de054408880971189085621185f30cb616ec64f4107820e3c120c8c81913e90546098800f0da60024049888f14f603dc0298620826317ac007410d85ea1aca007c009012603dc037800f037206d407288c4801f03dc0048cc301261ad4007810d01ee002466185ed0d69043648e8627118901be008909480a74b6c12983731efe17c40298cc9193d003e00480f701263124007909480a70eac89e8015193d002600e800900de014c2f5810c80a71c7400485e5001201bc029801d142a288c0c889f3012603dc25a86a90e260e1405b86d311222bac44d8739163a1f44599856713920b0c71b8351174a36a4978826925be2a9415980bf1b6e298c0ed878102a20cca05bc6a9090a020432a8a710b0a198c37c91131cf20bc2029c0090bca00740298009012603dc05b85eb144a1b4c44b8a9f213e0ebc389868700de0c7c3098611041210241898105080a158424f837f08c62b7c4d640b780a6002403786d3111e29ec2f59200810b27d483f89ca80a700240378053010a1c34004809300a601bc04285f1016e03dc7f28d9d062502de32d937a810b024c07b87131e5644b41d785e522b1014e00485e500120214353806f016e0644343856713be1b4c4488aeb163a04c444d8739070e4b7c0298a3a826313dc369888f0c4a088c53d8897153e256c4fa82151cb2184c8c88a67059a326a05bc01d0da6225c54f86a70d0e23944b1892713da276450b8611083214a2042c403010a01bc00480f707623aec7f986d311222bac97b919c810b0024201806f070a00742f5874480a71b4c4478625042a22445758b1d14f6464469185290436183c02987a480df002407b809300de01cc52c84850be616140b185f1110901ce0798d9b016e0eac098808480df1c7400480f7012601cc079806f213e0eac11040f38d5203ca110c00d0e26427c05b813182c2116403c865d16b101ce17a83a7001a421c87d8823151212040b0858080df002409886a90d0e01bc07b85eb0da6224444b888f153e189403983ab04be3f1a039c09301ee17ac110807304bf39645758b1d09ee3d2c00880150026085411188172602184a110c0731f8d04c600485e501260024389877701e7121453792db0dea094c331406f81ee024c00e806f0d5220347e18073816e058422c807912a23232037c09301ee007404287131f86121453785850dea2ad201cc5ef1215003e378816100360492005c0fb0601002638e8009003a03dc007800b021a024c84780ab09ae3ed451f40298d6a423a004c00f0016007407b809300520024474892b1422289c9ce8a2513de1b4c2e088971136271443c8a9f0e72068c01c8a2301e61c4c1c289ad057635cc877805b82ee402201cc6b52722427a004c01d0016003c0148039012603dc18f805b096a01bc369889b0e72225c43c8191001225dc4fb825f04de08840798713070a01cc4da8c0317a6357a039c6950da6226c39c889710f204c403984ed21e909be007801d0126002c014831f007203dc02d806f001228f212fc6d311222ccc9aa81ef147a38c41f1825e8013159c17a84b50da622445758b1d11361ce444b8a9f10f2218c447819109ee024c3738689150a39740d18e59001209bc16a89f301e61c4c4d3936f070a43bc334843884df159c17a84b509ee0644369888f1122218c44d873915d62c743448897153e2a1443c8e5d1cb2002413789be80131eac16882cf1bd60022137c4b50da6225c54f86891cb221e40d18e5d11222bac58e81911c6e1f7436186690ff901be00e800b001e00a401c809301ee0c7c02d8a190aee28540798713070a1a2400e892711ca1b6c44b889b10f22a7c39c81a300de26ac15d8d7321de05dc461406f838e0f1c15d89aa80130b44167872300121e4c4098baf048a0cac03740f3803a0ab4544858f0b1a1be4100928705e202bc13e406f9abe087202dc6b50e260ebc89690bf20663f0c0088c290082220427b805b20be21ec7088c7511c60c542b04039812603dc03784b5003a285c27b8a4513ea24dc4b988f5063e1b4c4488897111e226c57588790e7237e44e58a3b04de0a540d18221055a1c4c1c28f090e4a1cb43fd876500721b0c4b28f0280731b4c447862509ee16b401c8dab0f4a13bc07980ef083a03241e6880284432a2437a822112e90ab626b857c852b1a1c3478713070a04c644d873911222bac09883c484df13b433487a08263226c39c81c7109e00e2037c6b527223f1a014c00f001603dc049801d211e0e9c343937f0d6a136c268826f005227145088a250dae225c44c8a9f0ef6184c1048fb10626039c47b8993026204cc51189ad052a2b7a014c00b001e03dc049908f0d6a135c0148fb5147900a600e800b001e03dc1d38093211e4dfc13780290d0e1b4c44b8a9f1cb221e472e888f0c4a1ad425a84d7064a159c02d8a8525ba082418980e716fa0ab43ef8dab00de15d487789a280df1b4c44b8a9f25ba21e40d18e591cba2244575889b1c6e1b0c334900717461dfc03742ad803a024c7da8a14852b11ac3018464805303dc049908f0d6a12d434382f5003a285c52289cb0fbe00a2137c3711ebe2c840ad816307fe469c0f4815384ee0972014c6d711222bac71b888f0c4a225c43c84f7126e25cc47a81a30d86022433487250e92) (ReplayFast.packedGroup 6 0x6d479944cb93b2284450f844b1426017c56587008907120c12a8a10895736fc76691e889170e4c4ee448581ba147a241c255198111ee612899288ab073c4c844539d463f6c1a3444d8b4a277221cc5a5184110ce3f18ae30fce1f1c4a48d8b20a5044e2a1853f0376044a1ffc3ff207910b683c834688432fac1dc440585c2162471444038a9639dc55b43ff810206ec5b28e8c822740f4089851f0032164420043dd8a4242f40568019156e488c2a143c58ab2450a1d8c8010c4a2f721d0c20100d10e5e54189e885c707bc171437f881a1044532437d895238e21b6c4f91fb90dae22b893086bb02d448543599d66036c37c800307ee1492199cf9705d50cae62f8ca0856306ec13e42ad94562d9c51b42958846108413ec5cf00121752137ca47150a293212fc50d04ab13e427b8a2084470ac41c48e18844324c40a1c0dd063615648308142842b084c5558c22832728b46928ca2832313e451c415f9e8217820acc9e9134203c40af815913fa2f5c3e387e7210626ea0acc9a1039e0dc418485890df605640be86e113760b8484180b50fce0164091417d85da3d6c06e828300d1056618483710b121bec4d08527094a12bc33a857d0a36148c2cf855502b23ba20afc3851b7e3d7c59083710612056c2c4836d0df629cc13d86811f2e12bc17586e10a35056605a8159024639c4015415994720c2406a85ef0bda220a098c36305762e741e0412f801227c2092c9d51f4a26f2088c4ff15fd04060cc819705f903de57184f281e7002438d40ab8d564e52049c2c914f901ce43c84e1171900a600a80110026220200ec24706690026004801d00a217ac004801d00a2178c0048093003a00a404080510bda04940af8e0280df2aec50e4053a33648fa014c01d001219c402880f7012601bc386802900a64272014c06f0052002400e805101ee024c38680730c6a41947ef8fe121f101ce00e8a15003a002402880f70052024c2f68fe10ce201bc1d8870d13e601cc2f780f30156137c03e847b0af216740c680b302024ca452087e506ae2c5a055c011024a02ac7f840f38cfa0074338857f0afa444c055807d08f60564034924b06fa025444a40ab802209542454073803a0024338802913e6014407b80930bda01bc1d8843301ca134c8898ff10afa101400b8fef05e635440398319132e29045118b4d139101ce004801d00a218ac187406f8012007402880f7012605f438940298e2a0022007c58718f100369de8b1280131c740068cd5001a00a400e800901ee024c0078081022204c418f8073118a2cc485981090906221403785e9009a131a039ca4d208e04c45238689063e330c1c2808113f2007421384d3085a282c2be858503262a2437a84f5028a182c4db820119a2273c43a87d1182d00a6006800901ee024c055871d00e600a40978a3e8053423c6cd8029016f429c47d40ab8e3a00344f2801d1436002407b809300e6293451f85e9015602dc2f188c5148e039c344819108f6120c26b90791f1e24646618f7f02c6040c1c2825d01e626720c8c5e3148e02dc04089e50b0a058c8258a0b136e054642a8c228157024c07b800d00e6178c05540f38702273c16088f70ee629ec17e408582c20492029c081086212ac23d9044801b1c7400685e501260024029800d01e604bc2f4808101ee021459890b308f6120c7c7408581260024029800d01e604bc098831f0bd2457c00e8409084e134c216853b00de15f437a84f51eba182c18a86d303de224444b808516662a7c625935513ed04c60408431095611ec598412fa11e135c7da40f3801a014c0048093022217940794111a08e44cc66140f3801a014c0048093010203dc00e85e90bc602dc462853f01ce03cc2078551209624647428a930b0a0484544858d0df211bc1c283811efe1b5411d8891111e22644318a7b0ef604c49148dbd1762373a079c0090126014c00680b7118a178c0a881031d3502de2698fb4801b014c004809301ee04443548485161e29c400680f3028a1bd41c280b70cc608ec36988910fa227cc8dd89c882230074029800901260204088812f0322064c26984cb06fe143a0c9cc151fe10646049812f0222014c004801d211e135c26d84d10afa231429f858d021215945e38ad8825f014c0048093010203dc09790470762330a097c11100a602040048093025e4d0c0a8c01d0aca0e5a097c093001204444ef86d3112e223c54f8a7b02a20e140c888c50a7e039c099812f1762197c4e44191881228f46258a3a82a3002408886d3112e2a7c661868724e228ea088c053001203dc21881112166434a088c0090126014c21888c501ce3a1c1c2801d010232cc08881131d0a40f436a8a93111e2264544858d14f61dec1c081311b7a2ec44e441318a722762088c431118a040c1ee406f803a15948f640538e3a003c2f28009012603dc03781110372003c0298131118a1b5444b8a9f081205440c8861104410546004809301ee01bc08881b90a82003c0298f2b0262231421a8107075e1b5444c81930ef637b42f98c9f02a206d41c2919d016a1b644478a7b042a1134229879e8443223c53d809301ee00240378111075e003c0298f2b02620e1438b42158d9a256c4ea89f50d2641a417d41518012024c07b806f02220ebc007805302620e143ba4111801e17940048cc30126)))) (q (q (ReplayFast.packedGroup 6 0x22d445988b910121fbc63f852f1ab63fe4694856f0ada12e40a783d30f062b1c77b841c86670bac176925b081905f60708d25090605f44f48c77134105f60be8a1313b2112c34886b682fb05f44ee83f9005905f64c089951d523dac34882f70d6d03864cc83331495014e0be80e100a63e541b88251247e019403186208667289450b898113c1094614181e7040905f60be80531f2a19ec339837101c214b492d85e90c0d05f60298f950bfe102a070c0531f2a0dc40708b0d0cf203740be840b0dc2182429240e181c2014c12883331f2a121434084af0a3512162428a7286670dc4370833284a303840298f950cca1c5429683711ebe0d2c1c281b504a20bb40be8f430cea1294257857d1e9e368c2cf85d10aaa0ee449a88e31d2e17b4104858b14a2292c5168c5d141d162e57b8901238222d44238b910c2614764cc8bf5140d09461a586e10a36147c25786b081c3014c7ca871506e2019c031867704f619ec0be8f5f0696069418b81610772147478040538e2a14b41b886f50d42382c0298c9504a609dc12882eb0c06162c18b86df0c1617b4780405380a6079413b858b01c2179c30b40e18b1603842f38d508d431624184461780c606346a8452d86e20c6c17680cd05d63ac433880d7034a07942c582770e2a14b430b807f0be2097230bc16717d60ee41a3458b80fa01ec03c803a834b0dc40d2452d86e20c6c17680d705d63ac433880cd0b1614b47cb458b86e23d7c1a583a502cd14b61b8831b05da033417581ff0bce238a262c36b0a8510367cb834a834b41f47af40318a9610ac31a8c130053347c63a40159f72154c320810906d61512008c01119163f1a009ce4f0e49004600a801300223f946ce803111122f1401440419766142a014c03b1b3600a485486db111e2b8c36040318076366c702802921521b6c4478a7b15c6225c54f889115d6004c00a80110082205c3f080311fca084c1c98f6906023bac36682cd16f2131438086150b3e14b40d286a3213e298c2a28723081a0f3495b85490a16222a262cb610d42131430b4029802a004c0088839001225b4702803b1b36005400980110052222c27c86d31122225c5758b110b16221c38b88230426143405a8745081607bc76c47178076366c7028013002a004436987171112226c39c860d1fca36743a283131eba0e1418a90831e791d160098015002200a4445803b1b361b4c448800912da13e47088ce510291c5e00a8011002620cc01d8d9b23b238122c5c03b1b36004c00a80110da6224458492e9002600540088029111600244b6803b1b361b4c4488b090dda2bac00f81790dd209cc3f0881709f232a424d8ba30efe1d243f78031064a208c0d083cf1e8a2052014c0291fa6162c41182f500761c5c1a7874506c607bc6188e108e8b3814109803b1b361b5c44b8b111db11c5e01d8b9f1b35162e01d8cb68053381401d8d9b0db6162c44b8a9f22ae1794014458b8076366c36d888f0c4a005400980110b164adc004896d0c1a3f946ce888906261c3c5ee8bb7213d1ade02f85b51ac500ee3a292b70026004400a804100761e4c35b8009002a004c0088717213e25b42d084ff0e8a4adc7f28d9d0ab6155479e888b0f723f743b946b78e8a4adc0098011002a42a435b8fc70d22004400980150e8a4adc35b87751f8d1ade31a86b68eeb1c5c84f90a90b561d1495b86ff116a1e7c5c887748f3f1c5c84f8013002a0044020803b09ee222c2aa879398ea18dc41c47758e2e427c72c860d0b561d1495b80130022005440b87e10dfe2ba445a8a79101214cc3098aa3111220e47f28d9d157e384400980150022010401d86371f7e31d479e85551116014447f896c8ee7222455f8e108e8b1c5c84f8c8b1f8e1d1494190a88e8b322c7e384ef0e2e427c004896d0b422f74404884b0bb11c5e38b85531e7a153c95b8c8b1f8e167470247178026458a378c5a118ed1b2e1608f828bef1f1c3f383c68b1701f403d807907f61bc484f858b0b1216444b6906f0b4215542ab86cb1b35162e2f183fb0de2010403e803b1bd2148c2ab858b057a119c2fb86fb25c63c9a2c5c0b5007a01e403e807b00ca19e406f86fb1f2a0b9c7ae858a8de329742a4859120dd1b2e6088f3c8d83005400980110e062d142cf8c9f213d1ace29084ad15dd1abe7a389fb0592279a353d0d920ad1a6e6998b788cbf19ac71f465b8186143232ac2250a6d191e2a5831b0286036c76d46418636313c6bb81af2261189e8278d1a8c430dbc38486b106962fac32b90b88c0712b4178919b0a32165a14ec2c9053a26b46c98a24853b0b2464e829d1b2626622fdcb8900ae36ba2e7c4730d3a192a260c005013a462c73a84c108f117162d585a113d200244ee45c195de14841fe859a8b7707340b983c88b5b27844f4869116790ec61d889408b3b0aec2778045039e1784425884d16ae201443c8c0d0892183c64742858ab2050c14290dd1ec612b42cd458f80c6166a2c6c111132d161e12283348af33de43764577839e32aa2bac385068d14ee5e681288a7317b42f78e070a3a01f48324537921602b461c422d862e17446328e8f162a08941168019127114a62d58b5f116a1f1c40485008a1f42bc8a28079230645aa280cce10f5113f60e78a8313d2321475a44f58b562dca26bcdc10012120a268c34b068a) (q (ReplayFast.packedGroup 6 0x2e0c4d08a0f039e261452585ef12e9261600484ef095e162462e8c510cca217437d8a4318fe41e41b985df07fa167c6c1498187fa2c3483d497592ce25b62f6807892cf00240b18a931d7a17442ea901b024125562ef8c67180925465048cd11369251e30689a313a6374c55849419732265a49cc99f0eaa2832495c9a3131216744e0491d935626442ce89fe922b1aa43558010921b23fc4cb48f391e62862484c99b24222662481c99510462682480c999142e225450388e316d21d52479c99b146623fc4e648e393322e644e548d793e227b44c688ff137d23262399072918b0b0c3d7489f8b4a284a44aca3109f2285a445ca0309f227fa444c9af09f226aa089c53f0a86044c0dd903d0a41221e51684ff14710e5e4fe83971341221651180ad09fe28ba441c9c709f2270a440c38d13e121ee4da89a9221626b2059c0b300f1042e7ee8998807b042c01e41918322287a3dec2bb0f7921be4ad891f00e121a658487ef0dda15bc1a781450691215640a81df0c2921467478f37157d0d561c4838b06a60d52427c38d17e2358470c47378e6e1d52421c7b310d120e63448214906b265c31a89df1302288c2a7842b009a20aa419cf7b1a1120c64e28d2f0b5600244e9482f81e21ada416c5a1194520ae014853e904f26344d3859d13d5208e2d28b40903f34948ba48179eea3422408c3851dc1035e06b831505d918ce66889fe877326440e7920f0e321fac0048c7f16ce284a1d0c3a105d50cae18d8c3c85570cac668425989b206ec008424f8c02148a102cc531ded03860288a39149600545168ca501c107f6404884b1ded038617a81fd1485005618c8d771f5e2d5400a40138fce229c80989070025025e04080e080f7025c2f5807a812f020c12b8beb068a0e8c1558e85012e0bc417685f304b2081435185f10a96019c12786710911096604185f30a86081435185f10c66019c244824e812f2fac12b834507463a141d480af24b6152c2f88ab70be6451203dc07b05d60bb47cb8345069606d4408801080f70c5c40f8f9704b20bc42f88079123202bc1a383b9002206f404b807a8773020440b83b8903f0d141a587bf036a3a1400888178b921b842a04811815e05fc92d81670a9616fc8de903e901b0dbc173851f100712b4290480187463cb23fec5590636036c09f43298576073c51c8d250bb6212442987ef0e7239d45e0832921051fd631a8bfe8fc3178c52147df9ace2f723eec4f9145d1f6e425884914f22c2400f8f850dd91f5e1598695191e31a443a47c39fba264a3dfc34b068a06d41dc47b58d223b9a3d4cd290bb2053c25b88108f430eac1d480108f3f172c008479393fe284c50884831dee319c5ca477593121d544e0477381a601e23a1c743152601e23a2ccdf08a5097e4048a790906097c8fd4717862e3d7403f81b904563a3a360ce6f0dd11ac69be89f888c70fbc23146a385060812350c9a1132a1adc4c946758b4a283a03eca430b4a28ba03dc1bd155101e603c807d00f600420aac1550b0519664fa89e117ae266230bca2b132627144d6860396f6235c22245ff8dca422468f425b84b61c4a2cbc9ef0592276a2c5c3151aed00b60168acb00bd15d6256818f0b3514b637f82990e0513461a787b3081b22ac376417d8d7a0f22068c3af002102c61a88b8f142902b6511920913e5014e1b8871500a6005c00c80d10c1a02c420680ad01aa17fc1768d51062e015c36f86e100ce14845e5840102ba240c070c083077102b6058840d070a034430684af00a6005c38a852d06e2180c05a925b015a2fac070817d09a20ee40408cf521c6025e2a0854f012d13462968053095e03440588603002e496c070860d237905f6306858b237a05f2058c4af00a6005c26880b10bca0382058c4af09a202c4241852d0e2a03443068d2506e201340298157015e2c341768f95062e1b7c3708597095212b423685e5229e36b445a88b910122e4463f8d1919a502c62968371009a13442578053002e17940708157016202bc58682ed08163e5436f86e10c02165c254846d21e503861b8834b0c0e018c30b40d1895e1c54296837101a213442f185e51332292c50b8a3115ee073c2d285db1092211c3f78ae31cea1c1c0a2857481a3038402984af002e1c5429683710bfe180c05a925b01a20d2c30b86070bd626645258a171462073c27c85a51d9d18865b4850c8c2f019c13d85971f29180e2578053002e0dc46a8806700c6165c61545ff881a014c257871506e20354620854b076a492c7cb83b90696020c0588f7681c303844288a248b1728b4692847b164a211a199c31705d9038619980e109a3014c1b880d518820bb410086e1192a147a070c3710a5a014c199801701c20bac176820124b6179430340e18a5a1c5419983170bc60382199c715095e3494029852d06e210341c283331472268427f81cf09a2287c63b85db13d2212c18b8a791539134606a82ed062e31dc4f444af80a6006400b871506121a845498955259619646ca440d80a6005c1b88b21015e24f46a843339a4a02641998019002e035462082ed1aa20c5c033828304ee0e04268814502ba0ee404184890cc60fe45f688b311761fbc39c840d135e121627f856e881b420c4cb43f9933628cc4f184ff18ed0cce241832507f22654509898113ba0c5c19943f9805a) (ReplayFast.packedGroup 6 0x256c48f86ed0dd209cc0bc849b00aa1fdc2f485e707da3fdc04c800717de392c170406d89f215bc2b684c1029e01b423c46998d324b622c3c5ed0bde24621ccc2c90e4e1c8c64c83990b0d21462d084ff194d10f621e850a906b4b7480342e180460b823fec6e712fd10ce17a8432895f120c25740e3856a038a29cc5270a711d6e3738f6088c306dc230416781be03ca06ac15d223d01e606a807882af055c03c415d82ba01e2087c10f00f1033e0678078819b033403c416382c601e2057c0af00f1026604c8078803300640b341178032045a00bc01702cd045600b81148b9726cc4cc875b140d01be50b89ed23fe01ba203c7fd0b96172459d84068ffb1ff441a8407861a2494203484193363dcc4c74835875e2cea3fec7fd021e3a6a3fec7d301023eec6dc8f5c8fa7162c0848faf075e0eb48678db92481151621385510a891f2e4c38e451319125e27c8497195102ae041807f04fa02aa3caca370b4228aa36ec2e313411a0e27f86f08c8f1bfc684917a85c7263c1718c208c3f26bc73d8a3082b305644de45d58d0626922e8c9cb1ade1f2c53545c59a4214fa2e1c2bb0b7f32ec5f24585839e267a2beca03131e1bc44eb453d81b2156409d4539a59a47f42998b9501e2263a28ec7c7101248045ca865883570e1c0d589868a1f247450b44dd93b628ac5128fcd13dd12be5158a1117261ba223fca01131e31dc4eb445b943a27b40d58990878b16d4838437b93ea28c44d9899906d70aec42743098b4a26ba171c5a5132906b64fe89eb250627ba0d2c6fb0c160d3c171418d831a32542c480d504ee0692071c109063224c47ea864101c5046e06d831b1262050c08d864710820ff475892b905dd046e3fe831b0ab2316c0d683c521ba046a174c0db15810b96084840285c315bc2b68171079e2a020a0c1090632296c0a0836b046905061868141027e4dac06c81d0820736ec0819096856b0c64170428181b63b4a116c39305c9056e056871882b30e4c4e9412b931214a44e240e58b8a276a06fc0ad01a7002438c40ad815a04ac06980df00a20024184815b0c6a08b414081590dba150429f8e8501c908b618b85ef1872187c81c415b81be0134056812b01a60144004830902b6143c15a924b16b608b481c925b0abe18ac2638584856b04ac056805100120c240ad80df142a0a0441a87e0850300241408a4282b702b40ad812b00120c24174415982b602b409580d301be014400483090b3e170c2df801102b20c5c11390390bde30e20acca4309e622e463f82b51a39037e23f80df151202b4028815906ee2444287428180120ad4140415982b202b4028800906120dec22d85e3148628144f9910f094b13bc419437b82b202b4004830906f511fe0ac8009015a0c2418c831b06f712ac027837b228d116e18c805105c3154c52d861d04690ad64f98a43140a1a2c15a428193ee35c451385ab1065037e00480df02b202b402883090502178c170437b93ee269c4f5868b1b32385a170c2e113e50a0600480ad1f82290a0acc0ad00a2002418491b111960c642558ffd02b6455402789ef228e35b40ac415b815a1fd402841599c2e475a06fc0ad01be04ac0ad828102b10d265a588ba82b30024056830900a20ba431a8bff142a20d451684d702b10ba64f98a4305c3281480c82b5855626c2140c01700120c2418b853700122c5455f901b16a5056e00480ad061244a4095c0ad1f81037e056850f00a1034e0568009061244a2056c0090a12162406f80ad1b463d3c77685590dba15548ef846f02561bec332815b161a19ec06e80d31b06167c2e8926d0a720a045288b83141e3174525428195ee397c45988b910c631fc3258d1c82b7162406f80ad1dda477c09586fb094a368c2ac82811c46056c15a4281815a368c06f858902561bec77691df094a1a0414186e11eb104ae0568da30ab215542c480df1dda477c36e8f4f00121bdc095860b05024b2c971847f00f207ac2f78851250244244b5928320010a062c491df1c460ad463d815b9d7a4d22095c18b05020ba41bd40ad81be1624004912321da0b8457781450ab21b842aa8bf7015a0ff42f1815b0006449c2f48f5d0255056e2c48f6d0df504ae9408c0b15ee1e52056c0df22460b842aa858921da3804713857d1962162406f912305c21554700857d15de389c13e84dd001244ac2cf90ed0ab22fdc37086dd028a14247b6830d0df60d3c00484ab015a27f45c18397134227a468a80f10b721f4a056c4f311661f4405689f31a2a277a06fc58901be04ac2ac851b05c203644c08a3c8257037c00484af0256152c2aa851d1d06116a095c5892629037e2578589001204ac2a5855902b63bb46c78e230ba23af42ea901b0a3a037c79382b500c60d242f4825c8a3b162400b8966856b037c793939a82b704ac2aa855912ea1624876815b02c62604700857d0b3e143c72f88b918fe0ad2287c5ef12d90ad629e851c8257162425780090a360b84876815b02c2388c0e889810a1e04ac78083190dca050422e913a8257002425789750b12146c876816105c2388c0ad81d11302143c096812b130a0aec7808c4f0dca443c15a866519b126162c4851b21da056c4c089b08a1f162428d90ed02c600242f785ed0a1d25d62c4800912ea146c876815b1302290a4bac0090b1214242a585590aaa))) (q (q (ReplayFast.packedGroup 6 0x2bac53c88791092229c5c68e4f0dda09cc2d74281936a0aec5bd8363115222b443c8739079207340e389508443156418d822105012a5e8838a4a8cbf28c43338895142e1ba445388a91156297c53c887918fe0fac00f865f184217842d381751b0d2a564ac863c9527281c3448a08951b171c2fc852092b318dc51e86370c6a2562544ca490d12293a530c1ad24951d0e2f885f30e86058c40085831d7a004480d8ae692ab1d545014953869e0cca4a3c94717d615fc2c184d50021251e0b08a96922f05142b848839c46114a408c2ef04022c6417647b58f6a306c5a4420387f618dc2aa82028cf332541bb8678849f093c33ccc9504020bc42e3c5e914c1093e7ca8b0d0cf20374127870889c71684707802a85ff168c27185d885f3171c4d24159937a0be44e78159138e0bfc4d182f9139e1bc44e5898911061a1c4e789a31822167c408871291072c6c4de41598de2272c17c89cf134600244e98159137a084c4c486d5112e223c54f8ae314f62de430a83010b3e102407380f10a8e2712378c5e313910bfe4e98af515210be618e82ff137a268c4c486f1138201140e787751096214c02c8b570e72049c60682f921051ee627789548de318d447786e51386153c4e288310f710bfe18e8989137a0bfc02889c71106272448b89c117121bc44e249179312268c2ce89ca85ff268c4de831d1392272c109898912a6235448b88b11382011475689c50a960f7420180e7057630343cc8b1114f641543f4830105fe07f41c782cd05960dfa3adc6fd128d06a6306836305aa2a248df8ce9135606a43ad4a89943226d4098836314661bb4456873917be06645cf8a4d115221e44538a7905aa18343ad88a109f223cc0e689511f7e3bec4f14951936a0aec504895117ca1a4c34a866d0cde1d1a0d4c8a716521b5c454887914f2199c8df8889136e2e6462b898703524b52541d03d252e1004290417f82fe06ca4a3c9cb128e26f2540c96714891ede34a87b694ff42c489c4a7d939628c450b8e89133129de4d189af13563a244c34a75946628644cd8e89139929ae27f8ff4931b37d43f545b789fe16dc0778532930b1e7c80b81070021118e2118462930312b47b7496d862a3ac24adc54b06320c5c1ee479f8b921e7a48fc5ef0bda043a488c5ef0241237660e8adc91af1e140d048cb8ce221c6027801290df0b2c40a414381b615640a18ed2904f0b2478941b3904e06cc00b4827a43a06cc00c47d783f60bc22fdc5d90bb612645de45af8d261aec9158de0889f0c64465435d86ba14321dec5eb01590b8605a819a850b46c408d41fd8722070c1e34105862e23bc2ac80db126204fc0a18c5b020a0742009c0130bc627ca0fcc521035b17bc2f6807882cb06e408a41378be601e2097c5230a3615647be4013802604dc02889f113da05944c681cf035a27f40fe884b109229e458488d7025e153c4f785a10e2a0b82097c13713da05944c6805113e213e40fe884b14f2142c1f188ff11ae214c39c884916122e445ab89f5039e06b44fe89f3002618dc3728b5b00ae1c544d389d508d227ec1708213057631cc20486ed025e169c119886f10aa0d940fc41fd826e01444f88165131a073c0d689fd13e6004c31b88dd123e26042ed85e10b4e1c544fd81fd104a29e439c88a72476241c3768b5b06ca113c4ea41fd826e01444f88165131a073c4f685db0b4227bc2f084e113e6004c31b84f911ae142c1f185fa835b169464285ae82cb004c4f981651fee26fa0b2c9a7002627cc7df89d5026e27b402889f109f227d45e48b03272d004e00989eb026e01444f889ed13ea20b44f7816501c7154c0714165931a16744d34013802627ac09b805113e227d44f9882313fa1794535401393d604dc4f6805113e227d44ea84f913e623744ad891f02ca27f427781ad0636269c4988213105a27bc2a9871513f61f5c0fe812f0b4e298c0c38aeb14f2212445380130bc20ef437641878a1a02d40c341fd9842212c4248a7916121fbc4884187863638ec769813f0382061c07385e1242e3c820d6c82713e905964f5813700a227c441189f4826f05944f981370bca037a09bc985035a24c44f58871134e27cc4fa813713fa07f44f782850b3a26320d6c87113e6179405681370e2a27f20b2c985126221c44d382bb035a25b494e92350dda22b439c8165079229c60e08c4e92db21c44f989fd12da1c620d6c98513d627d44f781ad03fb104c00489f103fa2eea537c10f0805261643889f31f7e15541fd8637009a2d6c101c46d08d213341fd928b057a182c033820290e327cc4fa8871130a155445883fb0c6e015c1bec46d08d213341be82bc90e327d44d389d5137e21c44fe89678d22259a438c9a713aa26fc4fa821313e61c544fd923505761bb434288a7115a02d43e38739033621c40b283c91262039c2ac8eb894d727d44fb86890e2a340a530c5e700f129662018520930b046c41349818ab6153c4c68c8913dd25d62ac86e492db25ac09bc9f113ea269c15d86910b5e22dc43c86c91c12138431b8fbf0aaa0fec09b496b8bca02b24b3c2c107263c722d7c5a50c8d04be2d785a3025e27f2492c4f91e2524762a7804d0c6a10ac415491191ba13e428686ed02f2142c374849b12b609cc5d1880b0efe15b41e78c7900d90b864f989fb09f2142c00f843b11ba) (ReplayFast.packedGroup 6 0xeb41d780110bc610a48339141060a23bc8cb84c70e1e22a403984de840b007c03686870442113c02681250e26178c2f782050b0e0ac492585ff0aaa020c08d812512b2135c15884cf17ee1b9c036801f04b204840099235209a0ee48018a74840b0c4c186862b0dc200a20cfc009015a295a08dc2e10352007a036c12505021c54102801f05021c540d485d1003e0a040cf80090c1a01b450488e113ae280c33385a10dd229ac36088a7059a0b2c4048d310a5d01b6343801f050200240cf8221024a1c542e8842b0af2046c03645798b423bdc425884910122c243f785330a5e2dec2b780e70812051431785e30bda07ac4e480cd016510ae2e882810012067c0928715085628344f38795133e16143dc442b8ba20a040cf80090afa10ac140819f0ba200242be85790b42177663c83f88af300244558c7f1dee2c242bc89948ba30494140819f0e2a00244ac84d7040a13fc5018a37023610ae4ca842b135d046e5198667140613bc08d89af1f3e271a102ca27140228ac277866718f222a443c9074833f0a0438a801f024a067c4ac84d705020024036c5d100da17744d689af1372081463c45dd89de0aec2df8a2b146e1e5477b8849109a1fbc43c856d0c8a2e322dfc6670b7d1746504892312be27fc5008a03141a1a3c3468a5f0b42199c63c86c1115611d42388c7f1dfa1d4477a419f85020024092822106ba1c542e88a09124623844af898f140226a45018a0d0d1e073c15d85a109fe199c2ed884910a62c243f787390dde15bc2b68e1903920d940cf88c88ba30884140871506ba002409284ef0ba2266c4c38993132a267c77b86671f3a21322e8c4ef001204940e7842b136a26b44d785a10bbe21245848c790e2a26e2215c4ef003e178c117887d0e162e321aec31912e9049600f85e30442007c0928b05046a1b942a7901900121c548a0842b13920d7450a457990921d521aec5790bde1f741ae45c38eaa265a215d1410af210ac3ee89408af32bac53c8849114e1ba449c442b943a26448b28ec884e710ac2a7802914d1049600f85e305c2049400f891d04e50f962a58aef13021482170c7150503007c2f19018824b007c4ac81250e2a1f82092c719003e04940d4c5e3148104960d4866700120c6c00f8103056a1a341408013246a049417088d1129e244c4d789a9134a268c27791391cda43142bc8627115222843248247032a05340a389650f9e0e641f2878885c3199c15d8a7f07822fa43de42818352199c004831b003e040c2ee865f135d04960098387134a04942e189d68353007c036c5e31479007e4ac8a97003e1c54544401f8ba21a244ac8a970442007c78d8aa3133601b44ba831905020b844f1406d92b22a5c004801f03523c6a00fc959152e1a240048221003e266c18d8fb912ea1b944a8855b1411007e4ac8a97023a007c0e786870bc2176c35f86bb0b3e1ba438988ad070a387200fc68910922c24429873913361ba435e801f186a2f0200fc22112b22a5c00486890d2a212c4048849161228cc49d8b7b1e361ba4337866d0fde29e44bb88f90d260c943018a270c021cdc27c8907003e142c3a38ba30b4e1dfc405856d079e01b2301c009146616841fc802b062e0e9c6a445d192b22a5c0048a451462199c30189990ba2073c51285a109fe1a0c2ed89e110922c243f78ef90dde15bc4fa834f028a2d1a301c603148a199c4ac8a97001228c41108f1b06363ee43728a250dd2156c2d088ab1ee22a4a301c9b3148a199c346868f126e25cc4ac8a970d0e0d8c5bd8131114e22a445088ad12760e143dd88790faa1ce490681cd038e32643018fbf11be2a4a301c9b3126e25cc47a8009146227841608c43178607c438988c91b12167c2b645d18d1226cc4cc85d10d4e180c78d45d18d1226cc4ac8a97001228c4346868f04421b942a785d115251a9e4ac8a970d0e1a244cc82bb0cce0c5c4f086a70e260e1484187310fc91a9e0e78689126e23d4347859f0d4e22ac4568c7f0e722eac1e48bad03923cba353c68926e50b8634282e1127517763ba8b7b114e29e42ee8687044217b4553862f0bc607ac554879f0d4e3a344868990955322ac63f88a10faa149c76f83a90542167c1a68145243a39d42a18def0a9e46ca553c68715361dd45bd88ab18fe10c421580111dbe167c2f18c2114091dd62ee8f1b1312273480e81031346197e2f1865e8bbb047455185dd1e36073c67d87750bb6153c2158cc48bbb2a8c2ee8c78954727345bd85dd915622b463f87390d0e0d8c0e790ab07920e1435f87130b3e1772406c38518fe3e2a300cb050a9620343004a9d89f22052300c54b0b8e148430082f0952b013401842b7856e19bc5f2495995ee178c6d8422184422bdc3188db08e6f47fc50b42218e6e1c5411049518d1247fc519882d144d24ee51d868914791cde54b86312031174602284ef18f2229c455880518fe11246cb8d451dee308497083cd0ba2107a32fc2bb148228142dfc5bf18f10886110863112b209ce4d8914104e629022e8c5a7159109ce15d86e9115221e45f28a0482870c6c0a1422192b22bdc5448a93152a24c454b800909de09cc52289b30cce1a3434782bb0e6e174432f8221133109ce27789310d1224ec47c8977136a28cc2ce899b050227341108a1909f220b451386410aa6278c10981871042)) (q (ReplayFast.packedGroup 6 0xcc0458b8a8c8b022c53345298a52263a169c03305a505961878165061518be8fa89f88c572f444444627819a4c7409e420f841e086c4d9461f961a4b22019c9330066178c49b4603959e303201bc5490e6900ce4898037006630343cc8ab925b918062f485e7078917fe16589428ba30f3c07845b987560d1c66485f102b916c603f808102b61efa2c3c81308f115f651b89e7133e1a0c515404b811600846fe804a8af31a2474f408f8cf2148c1fe800305e102362e385228117022c047808d19022262046c08d0daa25ea0d8c931028506262ac8d81189e06c40c4408d811a023c970884d10f21b2400f85e512dd15de1f7851a89fb1c5403944f3927e23f453243d187a2205224ac73d0e7e1dfc39284950936068428844af9c9e2e5c60644999f5e239c6bb448b87de3df4290448785ae3182233c4e70b461762075d28501d620d2172c54921ba29742908929009a01e4034842305c9115633c8f8c8857169c77e4429859e1eaa20ac72d0e921e1439383cf034105560c7818b02aa121c05943f3a4b249321e2c0cf0a410ebe0b185832616251a0bbc6ff02ee1c021cbcce714310a764dc89d1149e43f44f34177878a122a08dccf9142101ce38c802980da0a741cb85e502ee00a47df85e30eb601cc4d98309134a222408d89b480e7178c7df843b075e01cc54089e2875f270c4ec89670bc6285a014cb890a9e18dc2f28959009a0c742f183f3143226ac50b83af172200a21f9c3f30612268c4448fdd130d0fce31b85e512b2153c5c4804d0bc60c741f98a79172200a444a88e280531844204802925210fce42588b507e61bfc2d283af14650fce4cc8c8714610ebe45a88770fce3e9c6668ccb1cba193c49788ed138e26542d882bb24c21a645f08a630d92126420a417780da18dc1cb85e512b20ebc2f2806d12b23efc2ad83971a4a0a7431b806d09e622d445988b9117629e43dd87c710122e443f78c7f0e7205dc1dc85e324910ee660083e30bb24f043d24177890627644b18a1911ca249c4d589c31422284c1c982c11e763b0c15d856d1786083c0bb88c8812322e463f88b5101229e46008b1d1e72371c6eb80911ad90ebe6928483009a1bfc54583ae87631f0c4e243af8dfe22d445c880918fe11ec2ed85d90a5e1384204846707c6142c22a439791960a764b5806d00a63fdc31b85e512b2178c2f385e9053a2d6c18b8f5d0a9e039c48c84831a4a1a841768647069e22d445d88090e7214cc194cbe113590a76036895900260134255879d06f622d45c8829d0a9e2b14415429d89063494550829d09fa262a182c2bb135d0b96254846481b3147c28d80d914e60fca170c0db102101b652185e500d90a062a58e8d0a8606ec5414229819e147a0c9c1b5002d056e1a283a50746004208dc2c11aa901ce056806d00e6280c7df89dd09160b042f1861e80e71424373806d003e13e42d280731f7e038c49188e112be432450088b5116635b46c888090fde0b1c16287a51a6215b2039c06d0dce007c2f185a509f236b445a88b3116e22ec3dd8b910fde21e439c856f0ada01cc40a915708e211d496e8c03058a255c46c82bb0c9e16ec946407391ea25cc49b89e122c20b0467e82bb041e2eb41348d9f119101b652189bb00e622a443c801f00da3344507406d8c6e056c6568a5700da046a0c8c04d040501ce03987190237287c3f0811b1376292c056801f032628b44438d25032230cc50741918322290c4588221826a066a0c9c1930322290c0cfc63707f62c1409a8d368323050c0c8419394961564507893102a227a41728d81189e24a475b411b803e26844dd811b143e1f845258193170601340c88053033e4a020c9c0ad134201344dd8a390762168427f8a0f0aaa064c4e98053072e067e5ad86371485064e16a81918406290a077c0ef01d6299208dca0f19a20386117887c80e72944039811b033e01b6521806d13761f842848191044234940c98fbf134246bc19480e0844326ec284854f0576064c5ad8fbf13a626848d78b990b3e2094963877d0e7223dc5e0908301ce0d3c1a8838500263374189419394964a040298d3480db1f845258509003e283c0c989bb00da05444f4419f98f2295a08dca5118f2067a039c07314850386029801280e714243188637149601440c8881f00e634d4036ca0f1376038c03640738c6218dc0288191141e26ec8bf8a4b14a2014c009910513d20384036c59d1205007e092895900e628b48488073024a25645168009144e01b400f86e70cce046c4ed844f0c2e264c4d6831711de1ba425788ad016a1ce41998205869e2f8208dc12500e625645168a270cce01b400f8221135a3e6c00982590236419c2f785ed00220eac06a411b85ea17bc11440f18fe60fb2039c11b00da007c4ac8073136a26ec3338009135e168407889a5089e15dc4c340f18cce1a0c4c391b113460b04535407380e60a0400480f102361b9c036801f0bc646c48a08a2f204e29aa078c07305020aec08d8125003e088410280090d0e03c44a5899b119a243c4ca868f0d1a199c63c84ff0b421b044568a6b08ea1ce416682cb175a2992078c00901e2073c3418a3318f2229c455880d0b710966041807f04fa3b7a102c9e301ca262c7638c7880e7046c37380d302361b9c38c811b0dce01b400f82210d0e113c0268205074e) (ReplayFast.packedGroup 6 0x16ae13e87128b534b1436444bb99a232ec37644038806179425d8d408807100c20682bb003e31e480788a88a7b06040d9417f82fe0cca266c34f06ae0ccc009817f874e2d1c0bf8b1489771b9c069446da0422462234c2231449103611189ac8807289c111c5ab0b4201b4004802e842b01141118215124d0ffe8248ef887eb1a7c39f437d8b260f140b5c591192a162483c816b222108be83c8b46842b1db439241fd8f6e35ca0fac2531aa100be0178a2e83e33d3c577840307b6318a0e4c7410e49066e7a783ff15dd06462a58f4f1252166a017c6d1005e271c0cd8a030c6e3fdc026819112ba0fec1be4191935e0aec01789c70336280c7fb804d0c6e07c4370831713ba06441f1846d08d2133494585e30bca182c518801f03de08520c8c8ed032201b438a8a37005e271c0cd8a031fee26544d78a1303e20c5c4ee81c90dc20aec02681cf0c6e43a428585130bc620ac0618a31081218ac42b885d10be2c2463f873903ea1bb20e4c2bb039e2094575873910922f840e481f583fa31cc2f083650e5d07c60cd8a030c6e309c241819100da00bc4e38a130e2a26bc51b85e30bca28c45198c690cce21d4930419b832201b438a89af057628dc2df85a8805f06440368715146e0d8c16a802f13ba08bc4ca819b144226bc15d81f116f6229c45687bb0e7225f41e480b503820fd20f8c19100da26bc15d802f13ba0b0438a8a3706c623b45098b7b169e1a1409888a7115222ac0f881f5018e02fc1c7839114f221e463f87370e5e17644a084ba87eb154c0cf8d370b8217a449883f5263a14f20cdc02f13ba103445385270582066c24187ac833706440368715146e00bc4ee840d114e1eec4be80b5115631fc4548879033626bc501813119a230841c284458d0e3c32206c19100da1c545bd8a36845f06440368715146e00bc4ee82c11a26284c1178c7f16f6229c3dd897d016a066c4aa422f86c61032017c19100da1c5451b802f1442250c4ca822f18e2284a117c19100da250c4ca82d50e2a28dc4d7804d088a080c3f5822f1405250e7df89310312038a017c5e3005e284c29386d11266250c501895d0c6e22c44a2d08911ed250e0c8806d09de1c5451b8363197a250633385a98bca28ca017c527032201b438a8a3711da09545bd88a7115222ac53c887918fe00bc8d08d29132a3efc5018971184216a43c485e31462323c5f2866f0b5d06465b8819100a6004c37e89af1282280c49982aa928301cc49fc6791c71064637e89c7032226bc49b85e90bc628c44b389dd1273179c481810f0dc243ca49bc8c300e524ce2f2801e83230644497c5e31461064637e8a21138e1a444d782bb12ce3c3c4ee8a0300e63efc0c847d9839e315214dd0830fb21f8a13ec08300fe09f20f0c68f0f79077e0ef81e1053514d63668ab90c4a14d20cec19d0f79249e0e78ba7213604a2491c245047e1ef2489c9d7131e3c6450045818b3e160469243ff87fe100a487c9451b16355a486c0550fed230646089078bce240e0878f5c91f301e438b902091ef0fec234846d099a021a473c4ad1cc60a02471c9cb139a3c6c687922091bf007c0a842e18ab20c6c17048cd90161a323a4c74910e5232e0d883598aaa0d62464cbeb026503ae2db80ea9187080c0cf804c918323041fa895a9183256c2f48a6e811307340e380889113172480b458f80ce163a388c3a70e222d1a443c0790a3d21664c98bf514011636517858d13bd20d618e8b04853f0a7c97a412b825626f23e5c013071a38cc3e5419f833e080a417c99914621a0c4f0481181b60c542a6881081a30eb4068468b93762fc44d34629984a265a2bfc1c70f11120646089b088b31c4c1898629045506f600f845882c3179c0aac5e9019904ce0998010810b059c2f8808482670e94090412d826604b429040d5925a1ba2042c161010a15fc2c480d2810b02140de81bb24ea05547134085810202140de8161069a07b406a44598d1629320aac161068e3a8c240845902aa01a240fc6952185160e0b1858290270c5495f8f5c901b28a488185a1001228d22c3c1cd038e335c3464535a68214d20b9c7ef161231e437486ed0ade15b4337866d02e60f4c25f80550b0d1fce39387248cb3196451245298a5228023f0c36126a51f764e284ff138d1f6655c8c2289e71a4427947c38e3e1a323dfc70b0d1917fe5128a31105e2662279c2130dfe216445a4033806617fa045c08b09e512560458494895f022c25740eb811603aa20ac03301161052048c033012103be019808b01dd16be04580330b5d17ee019808b0bf51ede019808b0f6d0e66019808b07311ef6045803311910d56019835486ff00cc045837e8d4b022c01986a484f3022c13c43b380660eca02dc03300b51b0e01986c2811300cc04580888f73022c41a479d806634fa3ccc08b19d91e26019808b12c91dd601990e68ea300cc0458d468e97022c3ec47498066022c69d47478066362239fc08b1d55069e04581a68e7b00cc0458db68e6f00cc0458dc88e5f00cc461472b80661caa394c0330e511c8e01987228e4f00cc393471f80661c7a396c0330116298a392c03301163262385c08b00661d4235fc03301161cba35dc03301161d2a038c033011601c2353c08b0e59015604580548d43022c3a4469981161c92346c08b1745197e0458d7a8c93))))) (q (q (q (ReplayFast.packedGroup 6 0x32b400485eb01aa229c455880918fe163423d427f8bba11ea139c333009a09cc13f43f390f20c0a139c63504e50cce284827f0c6a2ffc2018cad04fe18d42ad85eb001200bc27c85ef0bda178c51180d5114e22844558a790faa31fc5fc8c010ade3fe405a83e3028a138448280b284ff17ac00f85e3125a4e1c5024235884a281209fccad001200bc27c86e90d82229c45488a111560f4c53c88790faa31fc286850b060615bc6ad809d0926007c32187a8823f32b413f870f027e047c6568319046a3ec418682250bda4afa13fc13f023e0c64656827f0d5a03441f9427f995a423c11ac13f023e05fc45488790bd6178c227801f125a0c0a08fc13f195a047c11a82419cfa1e7a11accad027e18b408f41df84fe1e7c0ef8317162a3a3c203865483bf0344218891f0a8d05fe91885e5232d047e09f8cad0012047c376834f03be05fc2f5923083bf04fc08f86ed0bc6452208fc8ab18fe100c23d85d909c2176c65688a7027e13bc004802f09f229e428583e31012047c3d2898f0812413209fc13f08060ccc11a81df114e22ac63f85db08f6047c4cb41df846a077c3708cad027e0ccc00491970dda16141a7817e846b077c3708333027e14242668fbb046a1bb41a782ed1eba1c5c2364235995a04fc2018009005e229c4558a7918fe08d412044cd83be1b84656813f066614242af843b0806002401784cd0b0b1bb491d834f074e3ecc5a344cd89f2229c4508a7910121f545a1850d0a1615b42b7809d09260f3c1f681710f3a1fc43d6877f058a0b3c4c489c515aa053a199c1df195a156c1998585001213341b189c08b0b04fc0ef855b0666280408e840305ea32b4004802f09f214243768c55114e228453c880904be1f542858dab1be615b4249819701f217443b54333827e100c19984c5a4a21bb2199c1df0ab604fc2018cad001200bc27c8509069e3084425884904be1fbc05a856f066605145a39234848313e43768c55114e22844558a790faa31fc5a1850d0a1615b42b784671766308404e83cf032a0fb43ce87f10efe202c38584c108f21a3c1208ab283bf077c656813f098a4524268c009099913161a78cad0806002401784f9098a212411a881b0faa15bc0a28b4706ae004a262c34f001200bc58487ef0ade05145a385e5246108d61a7840318420d8c61283b917f202d419989c11f7e26220efccad027e100c004802f09f2142437688a7114222ac53c88090faa31fc2b78c2103be1eac05484c5046a0c5c452825f18aa02d461281c11c76263a262c403195a002401788ff058a0ee458e8c011b8e2ecc3ce43b993263efc5004235938a270431b83b883bf32b4004802f027e100c27c86ed11421eac11a81de85a71d4416941df89f21bb445087d50ade02a42b688ab18fe229c53c88a918aa2d0c286850b08ce2ecc0b78195079e16143c4875f0efe202c385871f098211e4347838903bd08d66568009005e04fc27c82d51752004c1d38235061a039c37688a7101200ac5114235863208d209fccad027e13440048235099a46f43fe42359fce22b439c89c906c62c5a09fc50901c60c6411a8553021231b4262813e89a3250c2688509062e3eec48344d1995a142437385f7074e1d143118cad074e002401785e9258e179c2cf879f021e02cc1898145054239d42688e948c4732b4004802f0a1224042f2916f118e21022fbccad001248ec4568739114e29e4284801314fa48d453b8be10bca26248df88f28b0b13e445388a1115629e43ea8c7f0a1a15bc6128d5b013a03222bec8b918fe30845008091138113ae036802f0dba169447f8622898302740b8814e87cf13e45758b090fde25c428586ed18f20f9c0bc86a10d1a1c9c40584c0893b030c05c81cf09f21ba45898c970936105416587ae830b06140ea42ad87d613ac238849c853b17ac00f420591ba355a0f8ce61116906a638c800903e206a45208205055a21742be8ff7053a04d6149855b07f623dc09a8520840b0ab4520885d03e2309c2a7820507f6148430085c70639081652081f1040a3fdc14ec5e5001200bc50e84f9055a06a414e8a48840b29040f889b905760ab44f381a91492084c42e854f133e161402685f71056102421382050b3e176c2f2884b17224a7a102ca410bce06a452481f10bd2372c2f29011253e004442f903b0e720812156ca4110ba07c4004802f1f7e267c2c282ad184e422418b89b913a2080c50e84f91fba23fc062859f104a4b1c3be87390246420c5f080e7070a0d3c1a8831319ba27ea156c1f114823efc0d4885d055a155402688f6855b07c45208fbf133e28ac0d48009005e13fc3ca8585143a0ab47ee884b13a2202418b8dab1f76039c7ae49558912198a4a8c55b12d11abe3918e508c4f2a6c89885f30be2189a2fbc9e700261abc1c385f6929f17cc115485d83e218dc520462b8be617c448141f190ba18ac5204191803e152c0f88191095a0f74290894b8be6251e2f88078832300247b7819090bb29042f281a914922834004802f10ba28744168a2b003e251a42ec1a914920024017885d003e252c3ca8a2b255613fc617494b8352292442e801f141a251e5208943137205444f3485d90ba17944a0c3e5124f17c42f980ce90bb28340d48a49001200bc6528a2a8c5726e44cf85e3141a1674524460ba14637fc2e0c8750605) (q (ReplayFast.packedGroup 6 0x2e6238856c80ab220c28f80550a4101ee00885d30a8240f4742851f0a4215d45f54055895a166c0c18a9880931c9c40740398bde17b40668038806b026c17e400f81aa00d4007840704e6047c2f2863d1f72265c4ef800d002601ec1a78b630dd900d600780d5080e09cc08f8cad001200bc27c801f006a28246b88a4513c628f449889b5042633442ce8877133629e42a98186806b007c0078273023e199c63c88a910f243fc01a9387140d00d663c88a71722003c7b99244801f101c65680d50a9e0124004802f0b4e168c139811f09f2015437688a7115222b453c8b9110f21ce402b80351fee18dc026882b0812179400f8983001e26640e7920c801f199c27c800f08ea49844d28ff50c320b343224035995a002401784f900aa1bb44538a79115a1ce45ab840704e6047c28680b5162e28ec4ef91f713620c6c109803505dd015e01380230a210156656840701aa01242cf835700260d3c81d805711e2015202bc54f1fee179c31b804d1056109c00885e92022372a02ac4070092167c06a854f069e32b41ab80132076002401784f900aa02e4286850b016a0f8c17882ed0636015c4cb863704023f246e591c519b502e602a835700260d941b38407195a035421d8009005e01242d385a304e6047c40d882114f22ae458888a71c9e1a3438580b91fee262c4c3820f095d02e64cb8a3b13be0494938405586ca0d9c6568049001200bc2d3811f039e01544128aeb14f21ce442488a70bc21ba43978c7313be17948e1405581aa32b408f811d009a073c1b2836706ae10ec004802f0092169c2d184f90a1a142c05c83e300aa20ec3f7873910921784270872f1b5e31cc31b89de80ab13e409f88a91156219c63f85e109da1a9c02a88d6827f13e47278c790d4e1a3420a87851016001c23c81a0809332b4004802f09f2012409f843b184a073c425884918aa29e458487ef06ce0d945a184250a1504fe0248cad04e6047c004802f09f23094425884910a631fc53c8b090fde1ce45a1850d0a1612744f089a50b3a275a024c273027e26644cb80490bca2102024c13f04e6047c6568009005e262c4cc8997130e10ec02486670bca266a024c213057613e437486c1114e22a4456817316ae21e439c8237103e2eb40e48048827f101c6568009005e0c6c0c2813e824b0c6c2a986870c4e04920c2c7db184104fe0c2840701aa0c6c2a9813f195a09cc08f8009005e28140c9834f06560bac7cb834506961c3c3bb81b30a89064e4ef8a3b1362084c8fb88f1064a13e437386ed12fe229c45488a1115a189c53c8b5710f21f5439c8687046e15bc3628961009216ec24a4185880e03547dc831b0aa604fc08f8ff7072a179c49880651da603340ff82eb069e13143768d5d13ae229c5c885f3248d05fe0c9834a82e712dc26187cc827f004c6568009005e13e409f8c210bb2119c2768173114e22a44508a7910ce1f545a1850b0ada15bc715814b00ab0f3c1f687f10fee202c385805508f21a3c11e866f0c9905ce5898012827f2124584817e81ab1b9c08f8273080e100c06a801305aa1ec426e411793ae281c4d491051411035606a8407195a100c139811f0012142408b8a25140e20bc61084c50636212c1a782ed016a097a08bc0d504e614246568403001200bc27c8117098a30844168365109621244748b9104be05cc42a83e6822f03542038cad064a047c2018009005e13e450089d711c226a423f82bb0636045c1ca848f030a19bc374813f10a1061627c8c690f3620a4424888d1ab61d043504117940a03562038cad080609cc08f8009005e13e408b801f01aa3fdc31b84311686142c1f1804d030a20a44048b09109609fa0c2c4f90b0a212c4248b9102e62eec92440d5803e047c1398403080e32b4004802f09f2035445388ab14f220245c88c7f030a156c18d9249005614342ed80e7016a070409e418581aa229c4048332822f045c2038cad0806002401784f90a12190c2f985e5092606140fa850d0a1602d41f182ed1aa20bc402b806704a60a0c331849f204a1b8c26341f5823e32b4004881b0c4a0cca08bc45f0bca32b422f86ab0d5200441d585090012101c2f98643023e100c0178493030a33d41a2811703e9061619284f9069e0dbc376848f114e22844558a7910121f5463f850d0a1615b42b7847b1ab637cc1e787a8822f061492d81bf022e2462249c4070be6190c18d890b016a03341e58cad064a100c004802f09f2143440d8aeb14f218943ea8849114e311c2b6856f1446393c6f287a888bf1b9c2038cad023e09cc2018009005e13e4284859526fe124c2ad8ff7063619f406a892d0dca44c44538ff50d823d9c53c846f08ba117c259836f242d124e6568009005e13e420384310a1a02d428583e30d0e100c026870d127a133424985e9196a21a441488490b0b176423d84e117fa1e92249c431080632b4004802f01aa24b445488ab10f231fc24944cd8862100c2038cad001200bc27c86370dbe24b4634884910ea124e21584671ab61b0c23d443188062bac53c8849114e176c63c8b7e880f09cc249811f137a101c21844938862047c6568009005e13e4236c5e5003e0d6c8e185d4886332b4004802f023e13e48138ddf1fcd1096727856d079e24341f644079346179415d88e28667163451142738bc60ccc1398403023e) (ReplayFast.packedGroup 6 0xbc51a81a7132a073c0c986d6811b19e41fe808c834f17a42f18812832700bc51a889b0e72226463f8897153e01244e38a2f01e227c40e185e70bd202642f28a330bc628c4001848f069e23b41e483c3051a0ae40ee8c4b0d2e064c0d340a393ba1b5c16483871122223c44d87d114f61ce41f88335066e0f0c1e082650146161a0e1c02f146a1b6c51c81c3132a26bc4478a7b03ee288413589dd247a24ba135c02f146a25b418a8a1317f60bb20fbc88f14f628e40e18995135e07dc50185e3146248f44ee858b01a204242e4854483ef28e4293889b0e72226463f8897100e21e44488aeb005e28d447686f309de334433286870df619e42f085d91426071c0e6859f09921c4c2de8385107a211441f83b30d7e2b1c6d983eb0d2a107c22141c3935e00bc51a86db11361ce444c8c7f112e21e40e7802f146a23b47708be1070a0d542ef84451ae503c602489c7145e28e40178a3506e2093c07883a7168e071492d86d3129a102c44b89af03de2c4476c820902c30c4c2f3921c81e301244e38a2f005e28d44ee86d7112e2c440788995135e0aec0e1837102c20bc20e1c1ef0466084c49740f1805e28d45178049138e0dc41278a1313ba1b5c44d8739064a1b9c476811d039e070c078826b078e0e141a3925b0e65070e0178a350dae226c39c81f681e31b5c44d8739039e31cc44c8c7f0ef6224457585e10eaa139c276874b02f2144c63081c307a203c439641f797c226ba0e2c315074e035c5a381b30619064e0e68f88814f10a43ba40a1839e3b845f083550bc1027637d834f21d501260248a310bc628ba024c2b7146e00bc51a809d13e228e447682fd0c86071436a86890cd619a44488897111e28bc4318879153e29ec6258a850412012478983d50666277434f9157199e064c05380a117622a941c8836107761cbc36441938e3e1cac3c6868d0f2e07dc1b0819286670e9c18985e902ea179c90e810f1d46048465a832b84fa4e52024c09d13e223b416282c7058227741d3831302ea08ec32984bf07a6012423b41c5805e28d447681c5058e07720e2c02f146a23b436a8f130d1215e40ee8891112e13b427380050142218c43c8aa51a0e068c1b081c483bb1b5434485791122225c27684e710c62a7c683864d18962a141e9847703ba0122182c6fb068a094c64a42fd9466179451742fb858e1c9a15bc02f056d0be6207931c81db155c100409381da024c36d416b8b2605aa15bcba1146909fe1aa8be08387070c0768122840315dc1004273819e01e4191425f8aee221a12ac3151642496c20540d981b2033a0adc15b044314f41a641c5919a11da0cac3910e5905d61a2834d06ea06ca04ec30506a20c9404e888114720e14110889b0e720f240ba859f0bae071438941758442224404e838907162ccc161835105ba226c39c889918fe23b41e48175135e2f0c39785d8813b0d44110889b0e720f0c161889116660b740ba8e4504d22e943e88335182e076c0ca809d0f1d088601786d71469087645388a10f8e2b8c38191168403146c28f83f70ee601a20ffc5890be20eba0bec17d0aae15240de407180e2437a0dec061037a27920fac68f0e5905f64eb806113ca05f4641898a82fb1534072817d113231fc67741bd93160394608417da082018603089de81ef22c42aa831d0b8e1cd2030c17d01ee018402681bd13ae18dc2aa83fb11ee36bc72084a91e9d06f64d280f713c201842ce898a830b24fc101417d93be2764030898b001e279c07b89e1134a167427e89d681ef178c4ef406181ee01844de40f7837a0b844ef406181ee1b7c0de855913be22c43a989e102fa1c544f4869105f221cc57185ad005e01846d1417d93ae13bc4d288d913ce0d8c5bd88a9115a21e439c82f9056e2e340be81850cda073434c40f7837a156407b86e4837b277c0de89d9001e279c14989d70e2a178c4f489e100a211345a041bd93b2003c4f3871513b206f400789e713d2113410089d70052277a0dec31b03fe26f207bc31b137a03dc4f389df06c61bb44548879037a088410141bd92660be207bc1bd01ee277a0dec589043903de2ac871503ea1c544f4844d0da217940de82f901ee21ca124cde30a3e17a4067421d8ab2147c49380ac840310ec610884d10f20be47a9801e83ff002433889e9049627520fac07307f618020e4c3fd08a9069654e8a1a8333086c1c782fa8203226c39c888f14f60e4408083c283271b5444d8739112e2a7c4488b3315fa0b6c1628cc7043a184a0c2c6bd0f6e00961e08199079100860108025047103ce0c38a47030a1b5c4478ae3160203cc51841879fee0b840288a07142e28c400785a51492014c25289f4830b0e148b091990b1606145248187148e0b840078a16830f45848cc83850b1606145248b0b1449061618a824900ca014c1b88a4712da0bb41758a17016a187c12a86d882e70b044488b3305ba226c39c888f14f609a45d887ed0d42026c3b14125824a04fe50b800f2069049609f89990e2a049209fc00914621bf417089cb13660aec38a8a49027e2dec0988a07115222ac2df84ef10f231fc2ec8cd108ce169c14c86a4827f0b8431b819f0269049652481cf001e285c09285db0bc21d542cf840309c235bc503854b156e118c39a85e9123104964248b090bca4dca08fc2c11d01035629180b50349))) (q (ReplayFast.packedGroup 6 0xa40368cad0352014c0bf805b005a17ac2f6801f025e288c04a81330d6e039c09e8e2302821bec1a5834704f63ca20a0c05b005200b404a817f0bda00bc2f5801f00da04bc51181331dce22ec39c8720827b00a428f8523016615547b686e10df60cfc18641338ab208a204accad035200a42c9812f1a4a016c01685eb003e05fc2f6802f00da288c27f8ee711661fbc2b781450266074404a8319257e033c2ac813c812b32b40d4805b005200b42f5801f025e288c64a826300da00bc1928094825f00a40bf802d0bda17ac2a5810f156e150c85a8e2e812b169427f8ee711721ecc2b6856f18fe22d402c86b71bda176c2ec816f1a7212443bf868c805b016c0bf8cad035200bc0368029012a152c2ac8d25025e00b437c8c9504a6421c1a58385028a44d445988b90fde31fc2b784ff08f500b60148cad035205fc02d80950a9604bc2f88141005a4c2437d8773007b3db4291402d805202542a58cad035205fc02d8141025e17c421b86e10ab2173403690791eba039c5fb803d123200b440080110a461a1c23e84a709bd04be01480530bea0ccc09783752735025665681a902fe016c0a0802900a601b4103863d06ba05d42f8809506da325428f8e230ee624644009309119e0d3c1c28349226905d601480530bea0f6c1ee83330a35050601480530aaa081c1358063012a17d4097848b02820cca04ac3730cee094c143829f0129016e65681a90052014c2f1805b118622c42aa86371289016e014817f0bc6230465681a9005205fc2f185e50b32007c2f3802f00da34942e684371cbe22d445988b717221fbc43c8175041207b427f805b0df216442b7848d057e051426f88c883db26b46688a0082ff17a40bf405b8352007c0368e5f116a2e4445d8739116e21e40ba850303da21ec18c8cd1057608441858a0911c21b241c2864f00b507b6281830310f6199466882bb0df6263c1a78bc082ff17bc036802f0b4a07ac65681a900da0cdc0bf836503da26c20bfc8b710f222cc43185f302fd0d961ba833f03660c4a19bc5f31cbd07b62f98cad035201b472f88b3116e22ec43188790e7205fc1a781ed236a0d320bfc02902d61bec595817e83e330dc03641758c26140a085c8b51172202463f802b08f5017e45388ab101231fc02f847a805b00bc35b8a22805300a40d4800f005a015e2f28a14805b00a40d4800f135600b41d38057080619c4241800f143200bc3338c791152228443c87d524c215bc50b814504b2244202bc00f143226ac00f866718f222a443c8cd124c227fc3fa8a16805b00a4338806d0352003c44f806d001e0e5a014c057005a007c0858a150e2a28443388d2d00da178c01486ff142e07c44ff410b80ae00b400f80530ce200bc085871500da349437f8337168205d408e8295012215f41b1c07313910a561dc8a2282eb22e463f806d16820a5423d807301222722099c08100fe04ca085c02d0ce21c541b1806c805b19c402b848300a600bc2f281750bd617cc01689510e2a01b4692804d142a0d946e9869102150d9637f8b3f02b70d9423d402d80a619c4017815b070a0e9c1d0806d144600b407383af1eb9056e02986710e2a01b41d2815b075e0c2a0adc6710456020c12b815b061a0ebe18c869112010e960178a230d6e039c1868313063208243da8900874319c41c283a700da34943838395916a20248364391908e2b8c14e86fe82eb17ac33880570906014c01785f30be21c5436f806d1a4a01dc0ba80e7257e0e1401683b1142105d633881750616095c11540578e2a015c02985e3126e17a449c429589f216945a089c11fba263a02bc52700a619c4017839108761fd41ca801f0e2a01b42d2829503ae285419b84f90dfe22d44598a7917221eb43f780571cea15b40548611097e0f4c357429587221fd41ca87150a9e19c496390b50bea0a542e983db14b6133c84043958722153c3fa86710be617c4963810f23c6109c1ca807f074a057430243958e2a174a1c8c39501c6014c338802f07221c5403685a51cbe22d445c8a7918fe01b401785a509d646ca1c8c67107210e562f5836d0dc218aa1c8c71500da0d8c50a438b96821a4435b8a0086db17cc2f8810f244a478a1b3c4170f390d8e01785090bc60d8c22786350fea349400f804d14460d9677388b5117229e44048c7f18020f8c2c24363801e06a42f18053005e0d8c15a89c9132e16941b6802e86c7003c0d4801f00a600bc6928a230afa3b9a19bc01f09f2272c2d28fdd133228ec7df89430afa1bfa0bfc01f015a1bec332817f047619347aa417f82fe0d12097c3db025d0cce05687151a4a1b4414b8e5f116e21e445987ef0b9a166400f86f902d617d41ef83e106662fac09984df09c247dc3644333805e05142b784ff14450c061f988b685fb004c4fc42b78b8e023a14bc06d14a90a3623a84710f8509ae64a820081b3036428f42658d1e430a0fec2bb198e0f2401281cd0e5e07f20fbc411011217820eec4ef0af1070e1878f871eb9023e291808f07fa182497141a78d2640520c9c5d90a5e12e42fd404980921d7c01a80c902f24d4a01ac09f006901263b4870b12360a5c180402f805e3f1402440f1862a000c06b83a080930124017871c81474c745c04049945e01244e3802f146a23b407889f103860d3c001848f014601244e38a2f0bce) (q (ReplayFast.packedGroup 6 0xbc2d286ff11761ce41a7839323ee0f0204bc5e302321c540148119015a00bc04b801f010a005c030806d1a4a1bfc45b887914462dac095c4ff0d350466069802f012e06a40428029003e005c0308a230dd21cc427f88a710ea21b45b540978052025c06f802e812f00ec014801f012e1c540d486e9115221e4181810b82062a5204bc03b010a005c04b806d0052007c2d283010dfd025e4778103063902160298719002e00ec14280530352002404b808501ff00a400f8017080603fc33383f9144d03fe39885c0812f014c014801f001200bc0d4801700760a1403085e3123a24b4398882910ea300c04ac987022226b2042c5e3035a02062a5805b0a4210041eb828080fb176419d85da807700ec00781a90e2a00ec00781a9002e01840368029003e014c338802f09f20e4c38088b710f2169434d836300f500ee338802f0052005c030803b00da2a4445b8879003e26ac50a80730c6500ee01d805f8e2a06a201dc0291432007c3338c79115221e460189aa805300ec0d4800f0052015a01dc0290ce21c54036801700c2014c01d805f116a1f1c01785eb0eb60b043d684f91f46225202fc5eb256100ee368802d005219c42d2802e805b1c5414b4029807600b434380290be6017c2f8815702c6057432e8915068a01f41a7806d1a4a02042c88c590351020683c859a80fb17cc2f8813300be02bc28f85550076058c016815d122a349429183e300da005c2f5868700c205dc2ff88b509e620144d68caf1351017e0168029187501565118ef7140900ee01680290be600ec2f88157187500ee2f9802d005200ec034805b187617c4057403b8be600a4129803b00aa2bba01dc02919e60dcc12980670be601f42cd402d805217cc01682530be2179404a834700be0204443851b04023dbc68080290be617ac00b805f0be204cc0168253010208040cd84370a3e24643b985e50a363dbc25380950cc2021412b87150b9a075426f81bf007502062f985f100be04cc04a802d002e17ac3308085005e01842a585550102014c38a806d0b024ac43ad88b511720b043d68c7f09fe2162040c0290be617c404a8081025602ca040c54b0352100c01485f3005a021401780170be2017c09980e7023206ec389806d002e01840858b7880bf00a404a8347069e17cc2f8802d010a00bc12b8253031e325403481a9010200ec04b80b300b6039c07f82b108061c4c036805f0dd9025e016802904a6325404a85f10255020601485f3005a094c64a8095068e063c03485f1002e020404b812b826e114a04bc12f0165025601680170be617ac2f285f1010a00bc129806102ae02bc1a080691aa2016c04b8c95095a06a420185210aaa156404a40978be617ac00b85f1015e00b4129815700d2016c2f283411aa2195c042802f00c204cc28f86fb0aaa06a420180959446056427f86cb0a71021612b8253010a422c831801109aa17c42c1402d805217cc016807d8be2058c1a6402d805217cc01680558be202bc1a6402d80aa00b425884a30cc500b601480551de200b202ac51f0a4615542f291d4805b00a403485e5210e166c03e4029802e00a41a181b50be217cc0b180af02ae179402a807d005a1c545398591012e2552016c029068617cc2f880af0bca005c0da805500fa055c0b1802d0b3611f482c866280fb147c291855523a900b600b8029068617c42f98163015e055c0da80550352179419f8061005a01b404a86630cca4164034828305e2272403e822c812b12241ec84a30a4500a62f9802880f7270466889a2805317c4014402d87560ea401d4029805a00a41c280170bca0254330834b00f604ac680848909aa04f2095c34f0bd6005c030871520f21be403684a1026644d429188b5016a04ac3dd897880f70254330834b00f641e437c84a11e9d01ee2a580950cc20d2c016802900f634041d4879f204a14fa04ac5e5005a00a41c28017012a1c54387813d8352018409e80b51232033c3428ab7138a20c43ee8c77131104f60d480610166039c61689c8812b04f400b809700f64bcc64a8095002206e48ce877314e64c2419e8662812b0a8c5f58a870cc501ee00b8097005a00a41c281a9012a05042a583b500f505060368403043a2dec0954095802e033c09980b30b1e06e404a8420827b17ac00b805507561ae2097c05b02321564401813280b7152c359402d8be2005c2f985e5026e02cc0dc802d00aa016c129833d1aa1016e1a5866320b20dba02ac9151e6500b6330834b06de128c2508522805300242f981ff0e31005e0148017001200b48ca8742805b059c00bc02d0e2a005c02a802d074e163c02d818f012a3a3c58a81b3069a0a8411585eb0241016e1d38e95168e060c0d98313054208ac2f5825c802f0154016802902d6163c2f985ef00b602545a384610306005a04ac18f0705016e01683a71d1e016c58a4055812a17cc014802d012a17c438a83a7026617ac2f291bd1106015457785230aaa02ac7b7822b1a021c4204ac02d074e00a404a812f027a043c1ed8f4e827b04f490e8bf707b642ea09ec34d1d46048465a85aa825f00b40148715074e2c5418683190dc2015204ac02d074e17bc04a8313007e3374302818108c2005a04ac02d0e2a0e9c014805b1f623a3c18c8883012a2bbc08a4095a6fe06ec847405b83d2088466e402d805e) (ReplayFast.packedGroup 6 0x5c00986ff117231fc40b82e2801b014c00680170026056c8d882b50e2a01840368a6d117231fc2f5817482ef13e40a44175815a281421c802e82b7014c006891d0bd602b4017801700261c5403685a5046a21cc571870480a7003436880530059041632689230c95014e00b801300a600344d68105132646c4500829d0555041600b80130576213c1de802e801b014c00b80130352003c006815b1422100c08283571326216442987390651056e006815b0c6224c40ba86410e3229840ef4175801a056c49886310352003c09c81431429056e0ad8fb9062e2c140ef871882b73ee409cc1a900c2005c00981ab043e2c4a066c1a9001e005c00991f908b500368d8891d236206a40078053002e004c508899311de0c5c006806080a7005c009817502ee00bc02981a9001e0d5c58988ab115a31fc39c8ef713fe46c490740538a4e05d406681390c6205fc2af871500a504e60ba80cd02ee00bc00b80130272264438a806d06d626aa09cc139019a01340bb802f019a1b4401686350446149c1c8829d02b505fe372871502fd04e60ba80cd02ee088c50a807d1096214c53c88090e722fe405a858d12a62c5a066c1750a4e05dc2418223002e004c38a806d019a052403040cd8e2a17ac03691b10636005c0bb802f003e1adc0738abf162a089411383b7126206bc09c85ed019905fe03682230a4e005c009831b062e0184102844b09ee05220bac17502ef17ac06f417582ea0416082828482eb05d41118527002e178c44241758bc629820b3c90b11f23d720abc01710e102be0578e4682a7025c0a987150c2d054e004802f0b42005c009871503520d5c3ef87d9131d05460e785a106a205064c68be0827b149c08d805b0206018209acdff00bd040e08d89310206062438a81351255040e0718715020504d600b801303520d5c6ff87e510ea04d42f28191046904d600b8013003e182c333898282670c5c49886410236005c00981331352261c27781cf026a01b43488ca1117231fc2ef859f0612014418f8b04826b24c432083170e2a040c2a58b05151a18f2099c3171262190408d801700261b44014898f02560a5c09987150352040c58284bb22e20642099c017002604be1ab805e82571a4415540298576005c00986d121062f041c683570051046e4988a0709de046c097813313961904095885b133104ce4d9801700260d445f0920d14e22662097c7e910f2140c00f85e5147504ae5ab80590236281c4d989310c820c5c4cc85cb039e011429d411b8da2046c04b8296823726cc03080170026490c15d811b1c8e38644e58999030e18f47dc411b802e004c16487e308662b8c0288a91005d04660078527002e004c4d589ff1626229c45588ad00b21f1c4028c7f0e7248f403080e31322011427290f1042903fe4d889971b0a281207bc017002601841648f111aae369490040af8d2248ba02dc05b05ea02bc04289ac815f016c4d487150352007c00b8013136a13bc33383fe810b179431e8b05128202044a5831c80b7016c02f4073802e004c6ff8731203a199c057405b802e3a8400940538aaa01ca01dc1e502a500a601681a8802f02143688053052e025c3688053052e016c0428029002e007c38a81a90076289c333873110ae492201dc6d100a60a5c004802f09fe00ec38a81a901ee016c2018085002e018434187df0232046c07f804d024b155431b88f682370aec00b80610da2014c14b803b0e2a06a407b808500520b8423688e28233016c04289a9130e18dc09a40f78052005c0308a3d125a1cc442b91571361033e007805e812f049451d405380b60214014801700c20e4c89a88b51722007c924801700c2025c0d4805300b600a405686fd1a4a04ac017405380a6021400b875a812f033c4598b090232025c5bd80292039025e00b80cf116a202408c811b005224b417080f7002e018406788b51012046408d8029125a0b845c8808500b6007c9248403012d046e014892d001e005c03083930dfa016c04286710906046c1ad89c323f600a40428dc50ce2016c00b8ff70995046622380cf810a005c02d8029080636b2057ca3d05c2266a04bc8090f8e0e4c29c85010d9a261c547899880b7016c01480970352021400b87151e01025e014805b010a005c0308a3d13623a2c51d405b815e025c02d8671005e0214014801700c2007c081805302b20b0406784f90e9a2422081c1a9001e143a057cb89012e016c0428029002e018418e80530352003c50c8a171d1626aa04bc097015d033e50b89ab02a227fa057c05b010a00a40d4800f1432285c4d580af1fee46fc4e140af801e016c4d589ff010a003c50b8029002e237c03040978aa6016c2f485e7263a13f4879405b8bce17a404b854b005202bc48c851f00b6018c0c7860680b702bc48c805b00d24a4c05789190a96148498e80170bf220d2057c0970a96021400b8ab70a8602cc26c80cf01ee10d204bc54b010a17a4057921d006e2962042c5e3012e0214014801700c224b40d480ad139200bc38a806d0b4a040c0958a22820700ec0148097125a06a408c86650df6164c04280170a9604bc29081030c6a1b7c47389311da5040e41a810307c904be01d85ef0a96046404b86650df6021400b85190bda0df441a861d23cd046601480970bc624b40d4801700c21c54036801f015a)))) (q (q (ReplayFast.packedGroup 6 0x152c006806f0bd6007c03d806d005e1694036801700261f2c6b0870480df003405684050f22368a02bc057001a0334306806f002e06a491a91290dda22b439c8073162e0206028835d0312115c61f407380a20034081406f80a2003400b801312860134101813d009d015e306800d002e455438a801700ae01ba028c073010201440428091142234b405789ff1f7e2852057ca1700a21f7c017409180e6020400680170026024409f804e8123003c0d480730102014404880af0e2a01b46928b40815f021408e82948123003c0d480730102014401780170026038c3688223005a20b40488d08810b01cc00b80130102014424180e3058602140368d251145021603980e3019e28444c880af1355020603980d31422088c042916501c6020407180170026092c0364085810a00bc0048014810b01cc227856701c6005c00980851a5a26441a881cf0bb640ac4294085889e01cc04281a90ace120c00b801301c60b0c006871500da34941d8838d1ed5038e039800d1386034e00780d281bf104c27f88ae8103005c009871516de06a2039c073010215641ae8015001200bc38a80970352100c0068017246a004c18c8b13115a1ce406f92ef138a26b451182bb07923c940e080b51c75037e00b80131626229c27f87df269e00344e086371391034e0d480cd8e2a0052040c00d002e03348068081001a03344c481cf1346088c4c682bb002e004c0978bc0819b020411180170026034c004802f019a13fc4c381cf1bea2312069c017002601b46848d610f950336040800d009a01cc0a98125132e02be00b801306a2088c0e7814081030134039800d002e004c3688a25138a26b4057829702a604945114073802a01cc22785e30e2a06a40068017246a004c5b1892080e701cc31885eb0e2a007c00b8013001a06a48a0860a80e70d7438a85eb00e501ee4e0898901c201ea039c00d002e004c0d49235080601f4424885300e637fc39c8be1134500a6006804e802b055c006c029019a00341ac8180801b00a400680cd06360a4c04080170026014401780d3001e13e40d4871500da16940a48061002a07c472f8209116a2afc40480e71a95034e014831b019a0a4c50a40cd801a0334028802f0102007c014801700261b440698fb902fe120c00781a90e2a01b40ba8d250dfe03cc1c6883307162d0445a88b309da08c45008a79102a13d460082cf05a20d9a069c0cd0102003400b80d30352003c03740d3801a18f40668051005e0204014811d002e004c36880d3140e2824445811701c60ee4111802d2716039c1c540d3801a18f40668051005e034c38a882300d9034e014800d027e061c03640cd836200a2029c009005d00a60298719001a025c02981a9001200bc0068017001e0204066806f01a6014c0d480cd001a020400f802901be04cc3f487eb10f231fc181866703a5037e50089ad0b3a264a014c05303520334293802881a706a4004802f002e004c030805b0a4e088c3ef891280a71c5404080ad019a007c029806c819b03340698317116213f407b40d3809a033409c818509f90336066800d147503360068081002e004c069802f019a142400784f90352007c06f8317038614dc0eb8f871d1e05941c281b90e2a309c1db806d05121694323900511660b4440e87ef16ea39d42b6814b07a612fc3f940df81a600bc06684f900c2005c00982c90d9e2ce499840d38102037a066c081019a28540698715035245042688b630ddd034e040801f062e159c006801700da169432388b51722184c308820908122afc747912b0372174c746811502cd03364d88061002e004c1c38017002601841648081151e1f2454f801f1845020600680170026046404080d3019a285c4c891f9135646e49ad40cd801a0204028802f0232034c06684f9002e004c030871500da16940a440f7802e004c0d4800f06ae4edc5894085801e005c0098b13115631fc4c881cf0806176a040c0d3001a020408c804d010a04940958119010a003400b871500da12ac07b91348257005c0d4812b001200bc0a188a7232d050e030801700261f1c4048659247a0252095c403028502162f2808481a7179400691bc810b02042aa85f304be17c409b890b010a04ac069858e8257005c1798d50810b005c08c8081009a155400685890e2a1b7c017806d105616941bd84091c86191a040c119001a02142f285f3237a251c0404085802e004c042871500da0464006889300c2050c294840d025611a2014c4030fbe263c4d4807d1bf600a2042c0850e31050e03680170956050a07bcc1d01ed050e63780f6810b06a408c800d002e004c004802f02860c5c042891309ba100c77b84ff0a3a212a0a1c00d15da152c08c85e50352100c00b9197115631fc03e411982b604640a187151262060606d8559063625d40a1801708ba3ac417790510a4904660ad831b02320a4c38a81a9001e285208cc15b0e2a04620bfca171a5a1e4a08cc01700260024017800d0352003c50b89ff1626229c4048bdd023228420bbc1cd0afd056e2f2815a82eb00bc03685a5002e0e54323415b801a46f40ad8017002601b40ba81a90806395c4a44175802e0184006815b002601b44658051090634940a4415b802e004c036800d002a1c6403088cb00a200bc2d28177073a285a006c29d0bc60032029c02f0b4a) (q (ReplayFast.packedGroup 6 0x3e5c178416789f2188461240ff836e056a075c1cd038e1efa014c2fd059e00a2060c3151122223c575862517f214cc05a80e71582078c18740b78072020c0368053144602dc0608897111e226454f86250ef631fc6f68bbb0056168449d8a3d1476265c72c866b0cd2106407540c18db6021205bc085062a1b4c0298897111e2a7c312802b01ce0c3c104861a810701b405b83ad02ce00c40418687054a3d7c04288f1132e27cc4d886db1dc2225c44d88790e7209fc6b94083875a1c4c2cf8167010a1b6c44c8c7f0c5101961d6807f0106014c35585f30be2043c481831305423d7c331815d00ca128c0ad86fb05ce02ca05bc03900da1e7c332805300c602dc35a84b509b603040c390170a8e039c07f41898db62d2c44d40ff810a1b6c44c877b01fd061e04286d3112223c444c8c7f112e2a7c5758a1509f228f451d89970cd619a462588150856318465480c3013e0f343dc40ef8b862812060c70d0b1502de3328063010a02dc7d782090da6225c54f861a816f1e7c33280630e26034404280530102013405b9017084e1b4c263889909be31fc2708072816f281436d8897113221e4403877b18fe37b449d80471475018e3cf8053016e17c42f98137021e02cc22c8547036a03441d3870d09a6056c031825a816f02dc48a894f11f502de3cf871301a217cc2f8810f0a8e150421380ef018100e603680b7024a0e142f189b11dc200e44cb41258bc6021205bc5e3010a17bc03685e3016e004402985ed035a288c27f86db111e189444887ef0b4200ac07380b3028a15ba05bc0110c1a1bf426b8053142a1b4c44c8c7f111e189444887ef15d60bd4092850d144616842718d2717763bdc5b38ff91b8e071c07c4039862a00e2008c2411d0e1c4c80f80b70021061633380f6830313fc78940f9897213fc20e87ff0ee203e46f2856e82ef1784044c66b0cd20734044869903e9032620e80c90ece1ffa0acc4ef02b233aa0bac8630fde1b3432883310ae101b6378806c82d3106c3fd87ff0e46085c35f415f911205242a485f30f4241e41358677060901b603689c882071a7445e404789de35cc36482b302be104408185a70e4a1d042f08177039e3774023415f89de09b46b98449088637740af415982ee1782081c4ef0bbe13a40bb406d80da270405786db112e21e4277817480db02bc4e588d500a6056402189a3057601b44e2883109fe1b6c44b888f113221e4588862518fe08dc11c8bbb0422183c6018271032501b60ac80af020601344d180431396180c1048213137a0424036854282b305a4081c0af0db6223c312843b1396014c0ac89c510622eec20b81030aae30444c44103938a13fc41880af0db6226463f888f0c4a270c0818af91ff232a46ad8497023a05fe6f98d6882b3268c15d80af0db6226c39c889918fe225c43c805311aa1bf42a8817502b2262408b84e705ea3b845e0842b070a0d541a789bf00e23ec466e88ea82d3014c05781690daa272c44b8879153e05d427084650812312c3754175934635cc2f28f1a82d302bc1f183fb157a270a01cc5e30071059e7d782a70b1505962b3859a8033159c00c41638ace12320aec5670911056e2b38168805f1624017415780461052010c0210f31023e33c808e801300240e240b989f202e20a9c669055903be18a849880030004077414d80ce0e02013c0270f3901be2e4806e8293164473f41438bce17a4087400d801a09ca0a0c00d034904fe006880c827b003431c4139801a18ba045c00d011504d600686b0826700341374131801a2b62097c00d065904ae0069294824b0034897411b801a433208cc00d0641045e0068322822b00344db410b801a23f2081c00d0ac103de0068a4c81e700344f240e3801a294a069c00d1415033e0068562819b003451440c1801a1592058c00d143502be00689ce815b00344ce4097801a18fa048c00d148d02160068a3e8103003431d407b9a4e13fc0528de50f5e1ecc2b7407386221782037c4270aa214fa036c42701a20c4a030c79f0e1e338a02fc8910582205202dc00d17222ca436a826e80af0aa413e908e80a32d1c92d894c809f0024015802e8063003438e402d815211d423882d28053003447e89f9149a05340a3828c803f003429082ed05e20f6c0f3931d021e0c8200bc00d1861005600a80b302c6057400883a30626089c2e98f150a8100560f592a90625004e1b8824e801f1c6c006c0150052178c00689c9001a003c00b8013003e0024030802f1ffa0d4401688bf135a13fc38a80c1035100b600b8013026a1f92014c097001a003c00b801f001200bc3068715035246dc26e84ff08da0142007c00d002e004c027800f002e004c00f8061005a00c4293860d00b600a2016c0310236178c016800d139100b64d8801f00c2005c00983870da239143f387e50fc61f1c6ff8ae30352243c0164051803e01840068017002648d444e89b08063003400f8061002a00c4085801700260e1c38a81a9027246dc0cf8131136100c600a800f80be007c030801700260e1c006800f138604c44d5401f801a005c009804f019e014400680170026015c00f89c3142e0b0c1a882b5241e1f9c3dd85e30161007e028801f021a007c02b8096803f015c028801f00620d744a180810c7900c6006804d0236080c51d401f8e32014415a804d0062) (ReplayFast.packedGroup 6 0xf408d802f02d606b403c86d70796223c57180e91b5a42b2074c6d711321dec6f68c7f0b4a169c2d18675134227a452581cf0e76048c09480e908821914626401b807a19e42c8812b0a32100400d813c8257046c01e802f0256033c0fc412b8dae223c44c862518fe046423d84ff0a7104662d085a5145900f601e811b001e03c437d811912da1b6c44c8c7f0256058c33286db112e2a7c08688790b3e11440b284090a8e055449a86a305d505961818c4b15261bcc4d94155860e234c38941198df603c408c815482c728141888b1e82ab1bec095cf6d025504668708119002e24d43514151803217d209bc6db11321dec4478ae3039e2e1434541038b4a41da049c6d71122225c4478899153e2b8c53d877b1bda04dc4f489a1141e27f45288a4b18320b24049869f0206086440a87470e4904de2558b0081fb036c07e40658bd6018e0328062802b15242f8813723c6043c2138015016603fc2a0414192da01342a48889021a0af40408e41181e14643eb85f4811b023400141398e223a541d38cdd054233c2099d30901ba01da097d0dd0a9a380420083d723de1712092c5f1026e0bc201ed3090df6037401e411b81e2021200fc549003e2b5a083c88906d21e843cf90d526d1007e0d6801e81fb0fdc12640e395a60c3a070c07f0031037e1c7819481a3226c39c87e102e5030e3128a7b0b4209e205dc0f7000a024405680d30d1203845f340698d0201a2054c351154901a60348c950a3e062c37d409f8946058a03acccf0c26184410d837e80cf042c385808b01761a3202cc2fd030227ba008c71f0335001607b8085033e0a5c0298125012206140718689000a004406983fb008a03cc02c80ad00ce16443418115019a0a6c01b8385070e0bf433c8e230859019e6ac8683019901161fd803f008a01662ab8600808b179c05680cd022a014c2f4800d011e148c05781170b2205447ae82fd17ee08ba006c00d24ad00fe1fd80530a9201642f48929007e045c2458902807f152461f842307890046042819f052e0014092809100a610ec008887710fa202463f8bdd019a00fc02285e700cd01162778044807f049404880f7002221dc5c8868901e6308c08a401181ee02443448cd10229001607b81250122067c14b80530022001406980b109de13e4344810b02823754424887503ed001e2a8810900ea151401f86b501a21c4a002c43b033e0a5c008805301ee0494048866b0cd2027c29380b10282215c27c87ad10ca1ebc3d987ab10361a240858d650a1a02942d385a3015200140038475079a15c4329861902e20a4439b40a987da1fc43fc841b1895029627c856d1cea11d4052409f816213e4048810b019a04fc0978d65246e20dc3d5809f1cea206c21d850d014b0fb40b8890c813f04fc06980df019901de08c82ec80cf30fc9118d8080af03ac2f040458e7602b201cc143062500a6069802f17ba03342a6810921e50046007802901e60b0405781390022021408c80a90027004c1b882ed05d6496c0c7402980ae004404280290322038c08380130bc6045c0a180768053014c01485a30b4e167c02b8011015a02c402281910072024408a82f50a4e073c36680f7021619ac334806704221c2c35d819b0ede030c28688250efa048c05280fc80cf0454366810b0266016c42b87e715d6420c5f0850d064e05e43a54045810a0b54161811705fa3ec484785e30bd2236a014c0570022021401480af05860bf41d38143022e0c32014c0570052004404280f705aa00e40488053022a011402cc54907f629742f489290cf20b940338164808b014c05686cd0216034c02281cf0bb6212c424885300b22e443f7873902523614877856f0ada325c0b8819c8053014c00880ad039e1b340588167184a03144248853015e1fbc39c8e750ada051464b802900620e9c590405780a6004405686cd010a042c066813f00ae02c40b38c25018a027c341884b01e629e44048b91007230042db852f022a02446e384190cbe04ca02bc031020e004c05782c101e6178c2f485e70236015c115411b874e046a083c2fd058602bc078c679056d004604280110162041c0078155006203c40c9c3a70bc6179c2f492bf062608ac154832a82ab153461f88111b02042426c80af0f3e0344161831305fa0a840188e9520f20ff430040f185fa0b0c05781c901e1041e00880b1010a03cc09c82c1015e004c054c18501c501d66bf8541020e0be2008c00f030a014c03a86cd010a03dc07180a9015e0b0c16082c5058e0bf407983a70212004418982090cd619a4099805b10ae20dc57591a10a1a055c28540a981521f4c09c40a986e2179c00480f3022a055415d840b0bc607bc41c809080eb1b3404280cd027e06440718193015e067c14b805300ea29e45ab88090a1614bc299807b0936371c07385e9015203cc16582f7004e10fc606811481530c5401c8f5c80eb014c05786cd01ee1f9c41b884b0ade15b46ad842b08ea02a417e8029065e01d2054c0a902160c941b8814f00121e0c01980f2833f1bf40074193827e033407b810b1e7e064c0cdc66b0cd21a320c9c13f019a3cfc16382c501ee042c38f866b058e0b1409f80cd0216064c029800e83271b34146856d106e29e44048dc70a1506463738030831f0d2c5f5803a80ff01fc01d85b0830f0dc47af8b2124b6))) (q (q (ReplayFast.packedGroup 6 0x21c33288e1140e282436b8a930af2224444b84ed10c621e454f81a300f22a12043c6f70cf61bd43328017010217a42fe85231af2388c3034081944a0774513407f8bc6000203cc665161a19340b68e9d0f461a32037c2c505f501a6085800501ee1a24082405f8296474a017c3891ccd000604280010006003c03680530a1200bc4f98a3b05861b5444888971132226c59987d11afa21e454f8c7f0e722e9402f8da906a20b0c478905f198e141c034874700ca1c9413881a680d313fc51181d903b6185419c84090ad230fc31440658e461c7c0fe887e80bf27cc4788531009f0d441618b330fa235f440a8ba505ba305c19a85070ad2051c0ed8c110e521d94065404d8e8e1e9a017c0030002003c036802f021a27cc29883510901010e1a886d71122223c44c810101a22ccc3e8886f1afa29ec63f82ff05ba2ec404d8398805f0004001800f00da014c36b888f144627cc27f8df8802f324c0294001810a003c000801702be052483c8549020e01a200bc00f0daa005c478889918fe225c40388790002014c5028a3b008e24ec077854d0be603642c88f6f0be20f1200bc6d5113231fc0008a0501de15341578016800302140008a22803f176c2ec846709da03aa000c003001e01b4021802f00a61b5c44786250056039c27f852f112e2a7c44887ef009a28ec2d98417009e017c1d383130be6007c843820901da20543098997058a1a54000405f89fe017c4ef404f947624ec40a8613204e08242ae404d80061b5c4478625001e014c27f802f0a5e01b4021802b01ce226463f8a7b11221fbc21d83250c1a09642f5852b007a013c748804c809f13fc3f789df204e3b0c07a886f1afa34c439385730f06053a026c60d00a60e9c65c85ed024202640a28d310ae5010e042802f04c100f60e68b66805f003c02985a11445007e64a86f90ade094c0a2834a803711d4239808a802f14fc2a0842f0bde4c7200ac5fd0a45000e08d801500060ddc2c8808d002e4384007801b05d20c5407180e714461b6c4478625009d006e00a834f0236000c2c8808d002e003c1b8853121c2288c4f9805309fe1b6c44d8739104e48b200bc015011a0d3c0c4811a802b046c00b801f002a036c4b68557011e0bc40f78f97001e014c00d8c950b26164437a81fb0a4217ac1f7802f00de26140ae91ee805f014c36d8891111e1fbc53d8625005e480401580e7016605143bc402f8db6225c58885b9069607441cd813b008626c48fb82388037027c00ac01f002e01e464a85910cf21bd400d85eb009a00540328081024a09dc01e802f02621454235402f810e134c017403d857a127c017c6a90cc5005608d8079003e006c64a86d5113231fc4478ae311221fbc37a85f30b2600bc00b8015007a01fc27f85b5167a15b4343846f0cc609dc092401b80f219e464a801b1296007a03cc01f02364c2470f80dd001e01e41788f970db63a5444c889b18fe1ce44788997136202844f9409393ea26cc050899880f304cc00fc0170236003c02980f100f2036c4b6855717b607bc0498c9504c607ec29083ef0132038400f85f481c31b6c4488897113623c451e8a2313be26c48fb87ef16221ce427f87790b4208cc2dd856d04160a32049c0db01fa072c37d4079801e03c40298017023601e40498c950b22050463e8996812703c404982f104a21bea03cc09301e2005c03c80e081d32eec6258a2681c31bec29183f700361a02049c0f1002e03842c885190a2e01340d6809281c31bec33280f1023606b436d889710f226c449d8c02819f266c9968a26813f4bec00b40938102390203fc9a10232304201ec11908f5005e01e8c9500fe003c00b85eb023619e433b8591025e1b6c44b8a9f12da386a00cc6cd0ae1005e01e86790b22046c03f801721ba153420083d70a7e167c1304017807a19e400b807f01b632544b68591057e164c017811b0db6224444b888f11321fbc43c8a7b0c4a31fc00c809f0bde036c0498eb0813f480477b927681273dbc2f6812d0166051407f815b036a1c4c343877903d900660a6893d0f420eac386870f0032027c26f84091776288a03fc03d0cf2046c36d889918fe03ba03cc01b192900b664a816b0e220da41154017807a19e42c88593192a00bc08d801701b625b401690dd080201e436a84ab111e2b8c5808a4280f31c24070814c805b1b6c448888f0fde2b8c01684ab160227a451689fd09fe209a016c14d127a05141c28b01145a04642424017807a19e42c88f6f007a046c33c8c95002e1b6c44c877b1bda223c57182f504c6164c017802d0a420bc406781fb0a4e024c0a6807f00f20542049c89b0e7222643bd888f15c61a2c0498a0f134227f460885a70b460852049c89918fe223c5718b010b4a12f4913852d09d203ac2ed407985e207ec0a6893d00fe17b490e8385074642842a3859f160242b2016c11b007a325400b86db111e2b8c131802f016a00b40d680790206024a03cc5170b2600bc0b5818d00f20bac1ef853f0a8642d41838019068d024e5078137134100b608d86db11321dec6f68c7f111e189444887ef05ea0b5408c847b0bb613fc0158b7f032e3c4c03d856d0ade11c4016816f0d4e10a47a64017807a19e464a801700370bc40fd813c802f046c01e802f0cf2006c64a851701d2024c089842f00f207ec00b40e9816a) (ReplayFast.packedGroup 6 0xc941b885e70db202d4205894d00ee07bc0c78099023a051436b889918fe223c53d8897153e2c4427c86d900462244215800b13c627844d2868908ce2054147820d0eba1cb2005c00b009e2912005c7ef10de15bc2b888150b4611d401987230e4a1dac06f820f001500b6025800f00a600fc16a86d709f22244575850b1586226463f888f0c4a225c43c802d13c6275407289db102a00dc6ad8dc7014e066a016c89918fe10ac4488aeb1586223c3128a7b112e2a7c022802d144e27dc07480c3183100b64488aeb158613e440a802d0b2d012e024803f001e014c1b88af90dae02d4448889708161fbc5888a9f03de063c0a2804b009a278c027ced7136901363bc857a80971de451240498bc6009a022c4f915d6143428591f313de16842338ef71b8e011201fc027000228644ec86d7112e2a7c2f1803e8087285c50c88e523fe119c54281a30c8a169c00f403f800213c450b402785aa003c0298027008600fc47889f30da6225c44c889b10f231fc39c842b009217ac04180631476207c37b8a7302da035c0398b1706a61cba024c001001e009c0218a150da6226463f805309f202ac51185eb0b4203043144043801e014c0008043142a277c4f986d309f213ea022c111177600ac01e80f50191010e007802705aa014c00083710b7224544788a1513be1b4c27c8891112e223c44c889b15f22bac54f8a7b0c4a31fc39c850b0856119c021852700c217ac3898a3b070a00d402283cd02d21d540248074808b00d440c8615009219140e7865b07d21e241e3404389f2142c57c8055144610ec2d08111007a371c020817e804f003c0008027007e0b5402980b711e2285451e89f309f21b4c4488897113221e463f8815006f119c1688175059e11d401b403f801e00041b883a70012061a013c00f00a6000450a89df0da613e44488897111e226457587ef10de21e453d8c7f0a16009c8f989f2804f014c233842b09f21b6405a8a3d11e20dc4205818f028a15c473a847108ea167c81d803b1ebe0e1401a802709de05dc0ac40378e4e0994215872480531fbc27c856d005211d40378782805313e45758028805b224440a8897153e223c29a805d10de0fd2014c7ef0a1a130473a4021a632468200ecb1d11d100566ad8e350d19004627c91a0801b11d40454003879a05a2000c00f001a000400185e50bc6024400280f7022a498443b8b9122ae011407940038002179400680d3001e014c00180af000a03dc00882fd06a20054048868917ce21d43e8886300be173c683864d00d211d42388245047e091c0e6814700ce05ea00ac003001a02bc00882fd06a2003c00280d309de005406680d309de014c08a8b8d10fa31fc77b4015821a03cc68881148023003c029800d01ee00140698001000602bc085832500fe024462e868901762f9c066887710ea153440488630492193464a802904c603cc02d82c104323a740268814801b00042f28001001e00542f1800d000601b40088037016a00fc7fe80a926e100460008003001e014c036800d002a178c1fd86d71122225c44c889b166621e454f8c7f0e722b6c00882c306a22e9416e80b50a42155c4c18d7d01261a245428f1303460b7c2838064802327d44fb89ef134e0164344803d24c20b141638e590021005600085e5001a000c007806d00a60004284807f0daa224444b8899166621e44038c7f15b6008401682c306a22a9405a8015003a275c1c3804e802b014c2f480150bce043c059846102b6164c8a940158cf6325400a401d86a20b0c55286d511221f4402f8b3315b6226463f8897100e21e400e80470d121edc3aa89e31a2e1d84735401d8586291400e89e0805b27d44f589f70d12011a010c6d511222ccc56d8053026a0b0c7298a01144a005e36a889918fe225c403887900a6005c0238689144d00761c383510dae010c44888990202034428385050fa231fc17f801d0731003600085e500d60004007804b0bc610ec192800300da014c0068c950df2098c08386d7112e2a7c03c8021144e4e7492481930059008636b889918fe16842ec84ed111e18945dd84170b6634a401e8897153e008403d88d10f7101e64d98a2500431b5444c8c7f111e189444b8b1111221fbc15d85a1005600f45b387790bb2304469c84ed0efe0082006c0010bc60fec001800f00da1bec04e8de90a460dd4160855702fa3eb47be800c80d70004007804b0dea1bdc6ac86d7112e223c44c8a9f0ef618942f183fb00a637a42918557016a04e40de8095019e455c0358a24809700042f280030002003c03f807900da014c04088e1140e282436b8a931122225c4478899166621e454f86250ef631fc04381a302d602245008c4b08122384029804b003e01f4144854d0b8a028a025cc4b081223842cf85a70a7e151c2a680e7131e073c5df81270bc213b439790ef009502262d0803d0b66396469485d900f613b43dc40818002000c007806d00fe01e436b88911666021c64a8263112e21e4447889918fe005c53d880700a602040448b5d008e2cdc34386890b3e423c38989e303a60e142a68e151761022636b889918fe223c53d889710f2014c47a8a4509de2cdc3aa84670bc2167c2d38999011215346bf8ceb0a8227841df80e71761020604088e9144a289c33485af008d021e37d907907fa025c06a4079864a)) (q (ReplayFast.packedGroup 6 0x5c02b40118586014c27c810b15d61fbc43180111bae008c1c487bd1a0e15b4048810d027d00360078053002603dc00280010162002c17a84f9000601b437e8325001a00543f288490856119c00e82b9078201c414c823d004a484c32640258c9a21944358a79274209d200ec01d0002003c029800300da004c058800b064a005443a88490856119c0068021004a03dc00284f9021600ac3d581db1f010076000800f00a6000c03680130162002c192801510ea21242158467001a008401284f9003a02fc5784025858e0b1400e402180a603dc00281cd0022031c6ad881b104a04fc430874f021a15ac6838090803b03dc00284f90216008200bc3e9004d0056058800d00a6005415c8017003a00946fd842a803b0b1419280f700a6042c01485a30039005e5998016803b014c27c8aeb0a1a375c431832501ee001408582d900521d642cf823d211e022c34384750c95005602984f915d61434285801110c61fbc1d3832501ee0014085801d002a169c21580b9109a029443c84ef171a045200ac053003208ec121834d0f7a245a006c05301ee0014085834f06c20d7c5a38e95028a08ec00688490856005402980f7000a13e4085802b8f16219c00cc64d03c2194200ac4f9058e0b1416b828d0a1a34ac00c400d80a61fbc4318e750b3e4d2c326400b80161794004400b801e000c03680530002004c05884f901e60b04005810b01ee003417e8351070e2bc459a80bf00461f143f288491b5200bc1e084670e4a1c2c15c876d002a168407d8bd480470d4427c8aeb0fa21fbc02f8335047e091c12286490b461cda006c013001e000c0368053000202c40798325001900861468021004613b41f48db3004f29e43c340238d321a9c39687850d1e053c32588430ae1008607b800502161c9c04586a105661a3c27686c6803b13e4575850d0a16375c3f7801d1b66055a00bcbc30229003616084f901ee008457880bf000a1e2c3d686cf002e219c3f3884b0f8210ac2338c4304d2099c0f9838f001a1942010c35f002d007627c8aeb0fde375c2868727051a1e0c0d0401789f20b04005810b0f5a1ebc3678d650e9a20dc4258af3167210ac2338dd70a1a005c29380230f021a6423881a0802f13e4286810b019a04fc77b80410149004e00780530026005c49240138dae224400b889b0e72225c54f88790026002400e85e50002285c0018b33001e01b490280530dfa47fc50c8613034620546be820909ae141c01089ed06a22e9416f80648043003c00483a7007100760098001142e003c36b8891002e226463f888f14f6225c54f88790012014c4ec819924ce190c40a8d7d0a0e010a00bc003001e01b436b889b0e72226463f888f0c4a225c54f889116662bac009800900a61bf416082c3058a005c0108af9158610ac16b802708ce0074159828b07820a6430985e51489009e007800300da014c00986d71122225c43c8a9f111e189444c8c7f002e2be416b842b15d62b0c5998021058a0b0c160889b0e721bf401485a3003a0acc34785a8802f00240008a1724ce003c001806d058200044ec82c313da0e9c0298a8504123ec418980e70056005c50840238ed61cb407d811e803b1cf40388f1e8027178c004c0090109002e063836115e10026007800300260024005806d0dae225c02988911476226463f842b08ce226c39c8a9f00a62bac27c82f50dfa205482f8487198e01c424040178212045a009c00b05ea003c02980010c1a004c00486d71122223c44c8aeb0fde189463f842b0046043451140138dfa043426b400b801e014c0048003204e2492004c0011429000e00780170016004c08680030ce6018a001c0030002003c00b800b00260454086809100a602c427c810b000a03dc004868924c20bf443b8875003a29e443185a30b4e1434326864b00d2091c1228475017a022a00bc0130016005c2f2800301220004058813f001e014c08a84f90216002400280f705fa0076344874924c1005e2f1800a8027002c2f2800301e6045400280f70bc619fc048400b810a000e01385e50da6003c013800b00060024024805311222bac00984f90a1a02d42f485e7028602cc230815b06f2060c6e182f08027226c39c8897153e21e40058003004e0024024800111ca286450b89ed23fe2a141048faf1322483c4d58ee106aa35ca001c6d30002003c029800b05ea012437e84d7002600b4013889115d61434285801d113231fc44b8a9f00120b54215803313de20541688a27001e014c625801708ce000a019c89918fe223c31285a1005600f42718df3205d00b644c8c7f111e189444887ef15d62894215802280271b5c00780270002014c50885a1001600244f68049142e286447286fd09ae224444b888f1132205454f862518fe0b441678bbb135643bc77e873e8013003c0008371074e002474a8b4700a2004c12a803b05420582011c50b0a1a16845dd802b1ff2138c6e3843d01f1002e01385e50dae002c024800f005a149c029803f1122225c447889910f2201c54f8a7b18fe13e4575850d0a162b0c01189e313ee0e7c522842b08ce3064164803507a21912011c4f915d6142c561842b004627544f0868908ce312c40a8047079a0b440b4402380462054166868908ce312c0238002804747cc4fa400b8092003c016852700a600fc27c802705aa) (ReplayFast.packedGroup 3 0x310012179400780530002004c05884f90216000c036800501ee003417e82c306a2002c00382b9047e00443f2884908ce2bc4017872d017e005439181f30eae0b6a00ac05301ee001423a92130ca1004611f82b906a20b0c57587d110c61d646eb833503e60e2400d8650801710ac02f87cf108d001e007800300da004c00682fd06a20b0c07b800500a60004058800b09f2042c00887e51092119c0108af1005e0054062872f003e091c05680570b3e04fc00c810d10c2001c0a980d2802b119c1a882c309f2042c578802f017e1ef439787370116)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2209013 : (runProg 6 (evenMask 217) (s2209013,get4 s2209013 0) p2209013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h28 h32 h44 h46 h48 h50 h52 h56 h58 h59 h61 h84 h105 h113 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2209013 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3652,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z889,Z4103,Z889,Z889⟩,Z1742,(R u113 Z2577 113)⟩,⟨⟨(R u71 Z312 71),Z3833,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1100 70),Z1886,(R Z2802 u120 120)⟩,⟨⟨Z503,Z3935,Z503,Z503⟩,(R (R Z1347 u28 28) u59 59),(R u57 Z2078 57),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u70 Z667 70),Z4012,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1531 u96 96),(R Z2326 u125 125),Z3443⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3712,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z924,Z4123,Z924,Z924⟩,Z1773,Z2626⟩,⟨⟨(R u1 Z377 1),Z3873,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1148 71),(R u70 Z1938 70),Z2823⟩,⟨⟨Z529,Z3952,Z529,Z529⟩,(R (R Z1426 u84 84) u96 96),(R (R Z2167 u105 105) u122 122),Z3318⟩,⟨⟨(R u7 Z701 7),Z4031,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1560,(R u48 Z2383 48),Z3514⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3754,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1015,(R Z4151 u50 50),Z1015,Z1015⟩,Z1806,(R (R Z2699 u84 84) u120 120)⟩,⟨⟨Z433,Z3897,Z433,Z433⟩,(R u57 Z1220 57),(R u7 Z1973 7),(R u56 Z2875 56)⟩,⟨⟨Z578,Z3974,Z578,Z578⟩,Z1462,(R (R Z2219 u105 105) u123 123),Z3353⟩,⟨⟨Z739,Z4051,Z739,Z739⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2420,Z3570⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3801,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1056 u69 69),Z1845,(R u113 Z2745 113)⟩,⟨⟨Z469,Z3915,Z469,Z469⟩,(R Z1294 u58 58),Z2011,(R u128 Z3097 128)⟩,⟨⟨Z622,Z3992,Z622,Z622⟩,(R u32 Z1493 32),(R Z2272 u112 112),Z3413⟩,⟨⟨(R u1 Z809 1),Z4071,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u113 (R u65 Z1685 65) 113),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3658,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z898,Z4108,Z898,Z898⟩,Z1746,Z2586⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3840,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1110,(R Z1900 u69 69),(R u56 Z2807 56)⟩,⟨⟨Z510,Z3940,Z510,Z510⟩,Z1365,Z2117,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u70 Z674 70),Z4016,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1536 32),Z2361,Z3458⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3718,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z945 u84 84),Z4129,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1778,(R u113 Z2633 113)⟩,⟨⟨(R u1 Z385 1),Z3877,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1155 71),(R u70 Z1946 70),Z2846⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3958,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1431,Z2181,Z3323⟩,⟨⟨Z709,(R Z4036 u84 84),Z709,Z709⟩,Z1575,(R u48 Z2387 48),Z3522⟩⟩,⟨⟨⟨Z163,Z3759,Z163,Z163⟩,⟨(R Z1025 u5 5),Z4156,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1824 u44 44) u52 52),Z2716⟩,⟨⟨Z442,Z3901,Z442,Z442⟩,(R u57 Z1229 57),(R u7 Z1978 7),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨Z592,Z3978,Z592,Z592⟩,(R Z1478 u125 125),Z2251,Z3375⟩,⟨⟨(R u32 Z751 32),(R Z4056 u50 50),(R u32 Z751 32),(R u32 Z751 32)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2425,Z3577⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3808,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1069 6),Z1849,(R u56 Z2756 56)⟩,⟨⟨Z477,Z3919,Z477,Z477⟩,Z1312,(R u48 Z2022 48),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R Z630 u69 69),Z3996,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1500,Z2289,Z3422⟩,⟨⟨(R u65 Z830 65),Z4076,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1698,(R u121 (R u113 Z2523 113) 121),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3666,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z905,Z4113,Z905,Z905⟩,Z1752,(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3859,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1122 7),(R u6 Z1909 6),(R u56 Z2811 56)⟩,⟨⟨Z519,Z3944,Z519,Z519⟩,(R Z1373 u123 123),(R (R Z2142 u46 46) u58 58),Z3257⟩,⟨⟨Z682,Z4021,Z682,Z682⟩,(R u32 Z1540 32),Z2372,Z3495⟩⟩,⟨⟨⟨Z88,Z3724,Z88,Z88⟩,⟨(R Z972 u28 28),Z4134,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1789,Z2675⟩,⟨⟨(R u65 Z405 65),Z3881,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u32 Z1168 32),(R u70 Z1951 70),(R Z2853 u120 120)⟩,⟨⟨Z561,Z3962,Z561,Z561⟩,Z1445,(R Z2192 u44 44),Z3331⟩,⟨⟨(R u71 Z721 71),(R (R Z4041 u50 50) u84 84),(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1581 u96 96),(R u48 Z2392 48),Z3540⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3763,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1035,Z4161,Z1035,Z1035⟩,Z1829,(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z453,(R Z3905 u84 84),Z453,Z453⟩,(R u57 Z1235 57),(R u71 Z1994 71),Z3052⟩,⟨⟨(R Z602 u5 5),(R Z3982 u84 84),(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1482 32),Z2258,Z3382⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4061,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u1 Z1649 1),(R Z2431 u112 112),Z3591⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3825,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1076 6),Z1860,(R Z2778 u50 50)⟩,⟨⟨Z484,(R Z3925 u50 50),Z484,Z484⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2061 u112 112) u120 120),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨(R u6 Z638 6),(R Z4002 u50 50),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1514,(R (R Z2301 u46 46) u61 61),Z3430⟩,⟨⟨Z847,Z4081,Z847,Z847⟩,Z1722,(R u121 (R u113 Z2531 113) 121),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3675,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z913,Z4118,Z913,Z913⟩,Z1763,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z368,Z3863,Z368,Z368⟩,(R u7 Z1130 7),(R u6 Z1921 6),(R u56 Z2815 56)⟩,⟨⟨Z525,Z3948,Z525,Z525⟩,Z1411,Z2161,(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128)⟩,⟨⟨(R u7 Z694 7),Z4026,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1545,(R Z2378 u112 112),Z3508⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3739,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z977 u28 28) u52 52),Z4139,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1798,(R Z2694 u120 120)⟩,⟨⟨Z425,Z3885,Z425,Z425⟩,(R u56 (R u32 Z1178 32) 56),(R u7 Z1965 7),(R Z2857 u120 120)⟩,⟨⟨Z574,Z3968,Z574,Z574⟩,(R Z1453 u61 61),Z2203,Z3339⟩,⟨⟨(R u71 Z729 71),(R Z4046 u84 84),(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1585 u96 96),Z2399,Z3564⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3787,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1048,Z1837,Z2736⟩,⟨⟨Z460,Z3909,Z460,Z460⟩,Z1277,(R u71 Z2002 71),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z613,Z3986,Z613,Z613⟩,Z1486,Z2265,Z3388⟩,⟨⟨(R u1 Z795 1),Z4066,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u65 Z1673 65),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3602⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3829,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1091 70),(R Z1875 u5 5),Z2796⟩,⟨⟨Z495,Z3929,Z495,Z495⟩,Z1339,(R u57 Z2070 57),(R u128 Z3200 128)⟩,⟨⟨(R u6 Z650 6),Z4006,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1526,Z2311,Z3436⟩,⟨⟨(R Z870 u50 50),Z4087,(R Z870 u50 50),(R Z870 u50 50)⟩,Z1731,(R u113 Z2570 113),Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3653,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z892 u84 84),Z4104,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1743,Z2579⟩,⟨⟨(R u71 Z313 71),Z3835,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1102 70),Z1889,(R Z2803 u120 120)⟩,⟨⟨Z504,Z3936,Z504,Z504⟩,(R Z1348 u59 59),(R u57 Z2080 57),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u70 Z668 70),Z4013,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1533 u96 96),(R (R Z2327 u105 105) u125 125),Z3445⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3713,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z935,(R Z4125 u50 50),Z935,Z935⟩,Z1774,Z2627⟩,⟨⟨(R u1 Z379 1),Z3874,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1150 71),(R u70 Z1940 70),Z2824⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3955,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R (R Z1427 u84 84) u96 96),(R (R Z2168 u105 105) u122 122),Z3319⟩,⟨⟨(R u7 Z703 7),(R Z4032 u84 84),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1571,(R u48 Z2384 48),Z3517⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,⟨Z1017,(R Z4152 u50 50),Z1017,Z1017⟩,(R (R Z1820 u44 44) u52 52),Z2700⟩,⟨⟨Z434,Z3898,Z434,Z434⟩,(R u57 Z1223 57),(R u7 Z1974 7),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z579,Z3975,Z579,Z579⟩,Z1468,(R (R Z2220 u105 105) u123 123),Z3355⟩,⟨⟨(R u32 Z745 32),Z4052,(R u32 Z745 32),(R u32 Z745 32)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2421,Z3572⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3803,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1057,Z1846,(R Z2750 u125 125)⟩,⟨⟨Z472,Z3916,Z472,Z472⟩,(R (R Z1295 u28 28) u58 58),(R u48 Z2013 48),Z3098⟩,⟨⟨Z625,Z3993,Z625,Z625⟩,(R u32 Z1494 32),(R Z2274 u112 112),Z3415⟩,⟨⟨(R u65 Z821 65),Z4072,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1693,(R u121 (R u113 Z2516 113) 121),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z900,Z4110,Z900,Z900⟩,Z1748,(R Z2593 u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3841,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1116 7),(R Z1901 u69 69),(R u56 Z2808 56)⟩,⟨⟨Z512,Z3941,Z512,Z512⟩,(R (R Z1370 u89 89) u123 123),(R (R (R Z2138 u44 44) u46 46) u58 58),(R u128 Z3245 128)⟩,⟨⟨(R u70 Z676 70),Z4017,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1537 32),Z2362,Z3463⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3719,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z947 u84 84),Z4130,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1780,(R u113 Z2636 113)⟩,⟨⟨Z391,Z3878,Z391,Z391⟩,(R u71 Z1156 71),(R u70 Z1947 70),Z2847⟩,⟨⟨Z555,Z3959,Z555,Z555⟩,Z1433,Z2183,Z3325⟩,⟨⟨(R u71 Z714 71),(R Z4037 u84 84),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1576,(R u48 Z2388 48),Z3528⟩⟩,⟨⟨⟨Z164,Z3760,Z164,Z164⟩,⟨(R Z1027 u5 5),Z4157,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z443,Z3902,Z443,Z443⟩,(R u57 Z1231 57),(R u71 Z1988 71),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨Z596,Z3979,Z596,Z596⟩,(R (R Z1479 u89 89) u125 125),Z2252,Z3376⟩,⟨⟨(R u48 Z752 48),Z4057,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1640,Z2427,Z3578⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3809,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1071 6),Z1850,(R u56 Z2757 56)⟩,⟨⟨Z478,Z3920,Z478,Z478⟩,(R (R Z1317 u89 89) u122 122),(R u56 Z2023 56),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z631 u69 69),Z3997,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1506,Z2291,Z3424⟩,⟨⟨(R u113 (R u65 Z834 65) 113),Z4078,(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z834 65) 113)⟩,Z1704,(R u121 (R u113 Z2525 113) 121),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3670,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z907,Z4114,Z907,Z907⟩,Z1754,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3860,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1126 7),(R u6 Z1912 6),(R u56 Z2812 56)⟩,⟨⟨Z521,(R Z3945 u84 84),Z521,Z521⟩,(R (R Z1374 u89 89) u123 123),(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z686,Z4022,Z686,Z686⟩,(R u32 Z1541 32),Z2374,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3733,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z973 u28 28) u52 52),Z4135,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1794,Z2676⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3882,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u56 (R u32 Z1172 32) 56),Z1952,(R Z2854 u120 120)⟩,⟨⟨Z563,(R Z3965 u50 50),Z563,Z563⟩,Z1449,(R (R Z2193 u44 44) u59 59),Z3333⟩,⟨⟨(R u71 Z723 71),(R Z4042 u84 84),(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1582 u96 96),Z2393,Z3555⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3764,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1039,Z4165,Z1039,Z1039⟩,Z1830,(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z454,(R Z3906 u84 84),Z454,Z454⟩,Z1237,(R u71 Z1997 71),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z604 u5 5),Z3983,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u32 Z1483 32),Z2259,Z3384⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4062,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u1 Z1653 1),(R Z2432 u112 112),Z3593⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3826,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1077 6),Z1866,Z2784⟩,⟨⟨Z487,(R Z3926 u50 50),Z487,Z487⟩,(R Z1321 u122 122),(R (R Z2062 u112 112) u120 120),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u6 Z641 6),Z4003,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1516,(R Z2302 u61 61),Z3432⟩,⟨⟨Z850,(R Z4083 u50 50),Z850,Z850⟩,Z1724,(R u121 (R u113 Z2532 113) 121),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3707,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z916,Z4120,Z916,Z916⟩,Z1768,(R u113 Z2621 113)⟩,⟨⟨(R u1 Z370 1),Z3864,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1132,(R u6 Z1924 6),Z2817⟩,⟨⟨Z526,Z3949,Z526,Z526⟩,Z1417,(R (R Z2164 u105 105) u122 122),(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128)⟩,⟨⟨(R u7 Z695 7),Z4027,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1546,(R Z2379 u112 112),Z3509⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3741,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1004,(R Z4147 u50 50),Z1004,Z1004⟩,Z1799,(R (R Z2695 u84 84) u120 120)⟩,⟨⟨Z427,Z3886,Z427,Z427⟩,(R u56 (R u32 Z1181 32) 56),(R u7 Z1967 7),(R u56 Z2862 56)⟩,⟨⟨Z575,Z3969,Z575,Z575⟩,(R Z1454 u61 61),Z2205,Z3341⟩,⟨⟨(R u71 Z730 71),(R Z4047 u84 84),(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1589 32),Z2401,Z3566⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3789,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1051 u69 69),Z1839,(R u113 Z2738 113)⟩,⟨⟨Z463,Z3910,Z463,Z463⟩,(R (R Z1291 u28 28) u58 58),(R u71 Z2003 71),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z616,Z3987,Z616,Z616⟩,Z1487,Z2269,Z3390⟩,⟨⟨(R u1 Z798 1),Z4067,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u113 (R u65 Z1676 65) 113),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3603⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3830,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1093 70),Z1880,Z2797⟩,⟨⟨Z496,Z3930,Z496,Z496⟩,(R (R Z1344 u28 28) u59 59),(R u57 Z2072 57),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R Z656 u46 46),Z4009,(R Z656 u46 46),(R Z656 u46 46)⟩,(R Z1528 u96 96),Z2317,Z3437⟩,⟨⟨Z876,Z4088,Z876,Z876⟩,Z1733,(R u113 Z2571 113),Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3654,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z894 u84 84),(R Z4106 u50 50),(R Z894 u84 84),(R Z894 u84 84)⟩,Z1744,Z2580⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3837,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1103 70),Z1892,(R Z2805 u120 120)⟩,⟨⟨Z506,Z3937,Z506,Z506⟩,Z1353,(R u57 Z2081 57),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u70 Z670 70),Z4014,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1534,(R (R Z2328 u105 105) u125 125),Z3446⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3715,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z939,Z4126,Z939,Z939⟩,Z1775,Z2630⟩,⟨⟨(R u1 Z382 1),Z3875,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1152 71),(R u70 Z1941 70),Z2832⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3956,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1428,(R Z2169 u122 122),Z3320⟩,⟨⟨(R u7 Z704 7),(R Z4033 u84 84),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1572,(R u48 Z2385 48),Z3519⟩⟩,⟨⟨⟨Z161,Z3757,Z161,Z161⟩,⟨Z1019,Z4153,Z1019,Z1019⟩,(R Z1821 u44 44),Z2703⟩,⟨⟨Z437,Z3899,Z437,Z437⟩,(R u57 Z1225 57),(R u7 Z1976 7),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨Z580,Z3976,Z580,Z580⟩,(R (R Z1476 u89 89) u125 125),(R Z2221 u123 123),Z3372⟩,⟨⟨(R u48 Z746 48),Z4053,(R u48 Z746 48),(R u48 Z746 48)⟩,(R (R u32 Z1611 32) u64 64),Z2422,Z3574⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3805,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1060 6),Z1847,Z2753⟩,⟨⟨Z473,Z3917,Z473,Z473⟩,Z1306,(R u48 Z2016 48),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R Z627 u69 69),Z3994,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1496 32),(R Z2275 u112 112),Z3417⟩,⟨⟨(R u65 Z824 65),Z4074,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1694,(R u121 (R u113 Z2519 113) 121),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z902,Z4111,Z902,Z902⟩,Z1749,Z2594⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3854,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1118 7),(R Z1903 u69 69),(R u56 Z2809 56)⟩,⟨⟨Z513,Z3942,Z513,Z513⟩,(R (R Z1371 u89 89) u123 123),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u128 Z3246 128)⟩,⟨⟨(R u70 Z677 70),Z4018,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1538 32),Z2363,Z3488⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3721,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z948 u84 84),Z4131,(R Z948 u84 84),(R Z948 u84 84)⟩,Z1783,Z2639⟩,⟨⟨(R u65 Z396 65),Z3879,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1158,(R u70 Z1949 70),Z2849⟩,⟨⟨Z556,Z3960,Z556,Z556⟩,Z1439,Z2188,Z3327⟩,⟨⟨(R u71 Z717 71),(R Z4038 u84 84),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1578,(R u48 Z2389 48),Z3530⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3761,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1032,Z4159,Z1032,Z1032⟩,Z1827,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z450,Z3903,Z450,Z450⟩,(R u57 Z1232 57),(R u71 Z1991 71),(R u57 Z2928 57)⟩,⟨⟨Z599,Z3980,Z599,Z599⟩,(R (R Z1480 u89 89) u125 125),Z2253,Z3378⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4058,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u1 Z1644 1),(R Z2429 u112 112),Z3579⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3816,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1073 6),Z1851,(R u56 Z2767 56)⟩,⟨⟨Z480,Z3921,Z480,Z480⟩,(R (R Z1318 u89 89) u122 122),(R u56 (R u48 Z2025 48) 56),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z633,Z3998,Z633,Z633⟩,Z1512,(R (R Z2297 u46 46) u61 61),Z3425⟩,⟨⟨(R u113 (R u65 Z837 65) 113),Z4079,(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z837 65) 113)⟩,(R Z1716 u50 50),(R u121 (R u113 Z2528 113) 121),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3671,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z909,(R Z4116 u50 50),Z909,Z909⟩,Z1757,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3861,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1127 7),(R u6 Z1915 6),(R u56 Z2813 56)⟩,⟨⟨Z522,(R Z3946 u84 84),Z522,Z522⟩,Z1404,Z2154,(R u128 Z3291 128)⟩,⟨⟨(R u7 Z688 7),Z4023,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1543 32),(R Z2376 u112 112),Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3735,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z975 u28 28) u52 52),Z4137,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1795,Z2681⟩,⟨⟨Z421,Z3883,Z421,Z421⟩,(R u32 Z1174 32),Z1958,(R Z2855 u120 120)⟩,⟨⟨Z567,(R Z3966 u50 50),Z567,Z567⟩,(R Z1450 u61 61),(R (R Z2194 u44 44) u59 59),Z3335⟩,⟨⟨(R u71 Z726 71),(R Z4043 u84 84),(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1583 u96 96),Z2394,Z3559⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3784,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1041,Z4166,Z1041,Z1041⟩,Z1833,(R u113 Z2732 113)⟩,⟨⟨Z457,Z3907,Z457,Z457⟩,Z1269,(R u71 Z1999 71),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z610,Z3984,Z610,Z610⟩,(R u32 Z1484 32),Z2263,Z3385⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4063,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u1 Z1655 1),(R Z2433 u112 112),Z3596⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3827,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1079,Z1869,Z2787⟩,⟨⟨Z490,Z3927,Z490,Z490⟩,Z1322,(R (R Z2063 u112 112) u120 120),(R u128 Z3198 128)⟩,⟨⟨(R u6 Z644 6),Z4004,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1517,Z2304,Z3433⟩,⟨⟨Z856,Z4084,Z856,Z856⟩,Z1727,(R u113 Z2537 113),Z3635⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3708,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z919,Z4121,Z919,Z919⟩,Z1769,(R u113 Z2623 113)⟩,⟨⟨(R u1 Z373 1),Z3866,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1142 71),(R Z1926 u46 46),Z2818⟩,⟨⟨Z527,Z3950,Z527,Z527⟩,(R (R Z1422 u84 84) u96 96),(R Z2165 u105 105),(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128)⟩,⟨⟨(R u7 Z697 7),Z4029,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1547,(R Z2381 u112 112),Z3510⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3752,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1008,(R Z4148 u50 50),Z1008,Z1008⟩,Z1800,(R (R Z2696 u84 84) u120 120)⟩,⟨⟨Z428,Z3895,Z428,Z428⟩,(R (R (R Z1214 u84 84) u96 96) u120 120),(R u7 Z1968 7),(R u56 Z2863 56)⟩,⟨⟨Z576,Z3970,Z576,Z576⟩,Z1456,Z2214,Z3351⟩,⟨⟨(R u71 Z732 71),Z4048,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1590 32),Z2408,Z3568⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3791,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1053 u69 69),Z1841,(R u113 Z2739 113)⟩,⟨⟨Z466,Z3911,Z466,Z466⟩,(R (R Z1292 u28 28) u58 58),(R u71 Z2004 71),(R u128 Z3095 128)⟩,⟨⟨Z618,Z3988,Z618,Z618⟩,Z1488,(R Z2270 u112 112),Z3410⟩,⟨⟨(R u1 Z804 1),Z4068,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u65 Z1679 65),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3610⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3831,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1095 70),Z1881,(R Z2800 u120 120)⟩,⟨⟨Z500,Z3933,Z500,Z500⟩,(R (R Z1345 u28 28) u59 59),(R u57 Z2074 57),Z3211⟩,⟨⟨(R u70 Z661 70),Z4010,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1529 u96 96),(R (R Z2323 u105 105) u125 125),Z3439⟩,⟨⟨Z878,Z4089,Z878,Z878⟩,Z1736,(R u113 Z2573 113),Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3656,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z895 u84 84),Z4107,(R Z895 u84 84),(R Z895 u84 84)⟩,Z1745,Z2583⟩,⟨⟨Z315,Z3839,Z315,Z315⟩,Z1105,Z1895,Z2806⟩,⟨⟨Z507,Z3938,Z507,Z507⟩,Z1354,(R u57 Z2083 57),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u70 Z673 70),(R Z4015 u84 84),(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1535 32),Z2360,Z3452⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3716,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z942,Z4127,Z942,Z942⟩,Z1777,(R u113 Z2632 113)⟩,⟨⟨(R u1 Z383 1),Z3876,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1153 71),(R u70 Z1944 70),Z2843⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3957,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1429,Z2170,Z3321⟩,⟨⟨(R u7 Z706 7),(R Z4034 u84 84),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1573,(R u48 Z2386 48),Z3521⟩⟩,⟨⟨⟨Z162,Z3758,Z162,Z162⟩,⟨Z1022,Z4155,Z1022,Z1022⟩,(R (R Z1823 u44 44) u52 52),Z2704⟩,⟨⟨Z440,Z3900,Z440,Z440⟩,(R u57 Z1226 57),(R u7 Z1977 7),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z590,Z3977,Z590,Z590⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2222 u105 105) u123 123),Z3373⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4054,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2424,Z3575⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3806,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1063 6),Z1848,(R u56 Z2755 56)⟩,⟨⟨Z474,Z3918,Z474,Z474⟩,Z1307,(R u56 (R u48 Z2019 48) 56),Z3158⟩,⟨⟨(R Z628 u69 69),Z3995,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1497 32),Z2276,Z3420⟩,⟨⟨(R u113 (R u65 Z828 65) 113),Z4075,(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z828 65) 113)⟩,Z1695,(R u121 (R u113 Z2522 113) 121),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z903,Z4112,Z903,Z903⟩,Z1751,Z2613⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3858,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1120 7),Z1905,(R u56 Z2810 56)⟩,⟨⟨Z516,Z3943,Z516,Z516⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2141 u44 44) u58 58),(R u128 Z3247 128)⟩,⟨⟨(R u70 Z679 70),Z4020,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1539 32),Z2365,Z3491⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3722,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z952,(R Z4133 u50 50),Z952,Z952⟩,Z1786,(R Z2645 u123 123)⟩,⟨⟨(R u65 Z399 65),Z3880,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1163,(R u70 Z1950 70),Z2850⟩,⟨⟨Z557,Z3961,Z557,Z557⟩,Z1440,(R (R Z2191 u44 44) u59 59),Z3328⟩,⟨⟨(R u71 Z720 71),(R Z4039 u84 84),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1579,(R u48 Z2390 48),Z3534⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3762,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1034,Z4160,Z1034,Z1034⟩,Z1828,(R Z2724 u61 61)⟩,⟨⟨Z451,Z3904,Z451,Z451⟩,(R u57 Z1234 57),(R u71 Z1993 71),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z601 u5 5),(R Z3981 u84 84),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1481,Z2257,Z3380⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4060,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u1 Z1647 1),(R Z2430 u112 112),Z3589⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3823,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1074 6),Z1852,(R u56 Z2768 56)⟩,⟨⟨Z481,Z3922,Z481,Z481⟩,(R (R Z1319 u89 89) u122 122),(R u56 (R u48 Z2028 48) 56),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨(R u6 Z635 6),(R Z4001 u50 50),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1513,(R (R Z2299 u46 46) u61 61),Z3427⟩,⟨⟨Z845,Z4080,Z845,Z845⟩,Z1721,(R u121 (R u113 Z2529 113) 121),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3674,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z911,Z4117,Z911,Z911⟩,Z1760,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3862,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1129 7),(R u6 Z1918 6),(R u56 Z2814 56)⟩,⟨⟨Z524,Z3947,Z524,Z524⟩,Z1405,Z2156,(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩,⟨⟨(R u7 Z691 7),(R Z4025 u50 50),(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1544 32),(R Z2377 u112 112),Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3737,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z976 u28 28) u52 52),Z4138,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1796,Z2687⟩,⟨⟨Z424,Z3884,Z424,Z424⟩,(R u56 Z1176 56),(R u7 Z1962 7),(R Z2856 u120 120)⟩,⟨⟨Z569,Z3967,Z569,Z569⟩,(R Z1451 u61 61),(R (R Z2195 u44 44) u59 59),Z3337⟩,⟨⟨(R u71 Z727 71),(R Z4045 u84 84),(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1584 u96 96),Z2395,Z3563⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3786,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1045,Z4167,Z1045,Z1045⟩,Z1835,(R u113 Z2733 113)⟩,⟨⟨Z459,Z3908,Z459,Z459⟩,Z1275,(R u71 Z2000 71),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z612,Z3985,Z612,Z612⟩,(R u32 Z1485 32),Z2264,Z3386⟩,⟨⟨Z792,Z4065,Z792,Z792⟩,(R u65 Z1670 65),(R u48 Z2444 48),Z3599⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3828,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1089 70),(R Z1874 u5 5),Z2788⟩,⟨⟨Z493,Z3928,Z493,Z493⟩,Z1336,(R u57 Z2067 57),(R u128 Z3199 128)⟩,⟨⟨(R u6 Z647 6),Z4005,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1525,Z2306,Z3434⟩,⟨⟨(R Z868 u50 50),Z4085,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1730,(R u113 Z2568 113),Z3641⟩⟩⟩,⟨⟨⟨⟨Z35,Z3710,Z35,Z35⟩,⟨Z921,Z4122,Z921,Z921⟩,Z1772,(R u113 Z2624 113)⟩,⟨⟨(R u1 Z376 1),Z3868,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1144 71),(R u70 Z1935 70),Z2819⟩,⟨⟨Z528,Z3951,Z528,Z528⟩,(R (R Z1423 u84 84) u96 96),(R (R Z2166 u105 105) u122 122),Z3317⟩,⟨⟨(R u7 Z700 7),Z4030,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1553,Z2382,Z3512⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3753,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1013,(R Z4150 u50 50),Z1013,Z1013⟩,Z1803,(R (R Z2698 u84 84) u120 120)⟩,⟨⟨Z431,Z3896,Z431,Z431⟩,(R (R (R Z1215 u84 84) u96 96) u120 120),(R u7 Z1971 7),(R u56 Z2869 56)⟩,⟨⟨Z577,Z3973,Z577,Z577⟩,Z1457,(R (R Z2217 u105 105) u123 123),Z3352⟩,⟨⟨Z735,Z4049,Z735,Z735⟩,(R u32 Z1595 32),Z2419,Z3569⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3792,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1055 u69 69),Z1844,Z2742⟩,⟨⟨Z468,Z3912,Z468,Z468⟩,(R (R Z1293 u28 28) u58 58),Z2005,(R u128 Z3096 128)⟩,⟨⟨Z619,Z3991,Z619,Z619⟩,(R u32 Z1492 32),(R Z2271 u112 112),Z3412⟩,⟨⟨(R u1 Z806 1),(R Z4070 u50 50),(R u1 Z806 1),(R u1 Z806 1)⟩,(R u113 (R u65 Z1682 65) 113),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3611⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3832,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1097 70),Z1883,(R Z2801 u120 120)⟩,⟨⟨Z501,Z3934,Z501,Z501⟩,(R (R Z1346 u28 28) u59 59),(R u57 Z2076 57),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u70 Z664 70),Z4011,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1530 u96 96),(R (R Z2325 u105 105) u125 125),Z3441⟩,⟨⟨Z880,Z4102,Z880,Z880⟩,Z1741,(R u113 Z2574 113),Z3651⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2209013 ok2209013)
