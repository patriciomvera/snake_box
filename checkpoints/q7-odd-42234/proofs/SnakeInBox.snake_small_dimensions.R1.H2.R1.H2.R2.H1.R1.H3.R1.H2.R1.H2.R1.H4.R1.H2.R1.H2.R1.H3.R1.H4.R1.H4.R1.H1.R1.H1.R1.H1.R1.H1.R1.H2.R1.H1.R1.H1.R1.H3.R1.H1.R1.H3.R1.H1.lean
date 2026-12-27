import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2474025 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 1080995317913796814) (lf 286727) (lf 286727)) (node (lf 11476967587) (lf 1187880) (lf 11476967587) (lf 11476967587)) (lf 103916399665325) (lf 136904298930329)) (node (node (lf 1695889) (lf 141304224653533) (lf 1695889) (lf 1695889)) (node (lf 129204227498147) (lf 119858847760436) (lf 129204227498147) (lf 129204227498147)) (lf 7121298999747529801888) (lf 9298154428528259072156)) (node (node (lf 30238650327059) (lf 3195173) (lf 30238650327059) (lf 30238650327059)) (node (lf 132504104607917) (lf 123159932829786) (lf 132504104607917) (lf 132504104607917)) (lf 1663051) (lf 6913024035)) (node (node (lf 10537361557) (lf 1089590) (lf 10537361557) (lf 10537361557)) (lf 35737953542169) (lf 62127843418185) (lf 495455339820105802))) (node (node (node (lf 1089541) (lf 141303419363565) (lf 1089541) (lf 1089541)) (node (lf 12148121765) (lf 14630920282) (lf 12148121765) (lf 12148121765)) (lf 9298010295745849426076) (lf 122610379350219)) (node (node (lf 1712273) (lf 141303956250817) (lf 1712273) (lf 1712273)) (node (lf 7315267629) (lf 16107044918) (lf 7315267629) (lf 7315267629)) (lf 13624713411) (lf 105784551419033653416149022)) (node (node (lf 13745439023113) (lf 3227961) (lf 13745439023113) (lf 13745439023113)) (node (lf 12550840499) (lf 136355146301546) (lf 12550840499) (lf 12550840499)) (lf 129207314768067) (lf 15906660517)) (node (node (lf 6375596059) (lf 15436128358) (lf 6375596059) (lf 6375596059)) (lf 136352328261812) (lf 6107619411) (lf 1941613))) (node (node (node (lf 1368199) (lf 8892402629997261095088) (lf 1368199) (lf 1368199)) (node (lf 1035923583015338118) (lf 102264782405656) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 4228309023) (lf 51133398294557)) (node (node (lf 1220629) (lf 3350935) (lf 1220629) (lf 1220629)) (node (lf 3288719403) (lf 117660629778496) (lf 3288719403) (lf 3288719403)) (lf 954875284410613892) (lf 53332555735073)) (node (node (lf 7969822186296669536392) (lf 3211601) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 270246767524872212) (lf 15906480331) (lf 495453140528185382)) (node (node (lf 53328528793625) (lf 1105960) (lf 53328528793625) (lf 53328528793625)) (lf 105015911276715) (lf 121510330671253) (lf 15906726093))) (node (node (node (lf 1679493) (lf 141303956185305) (lf 1679493) (lf 1679493)) (node (lf 3837174995301750325284) (lf 589864) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 106115691421873) (lf 121510733455565)) (node (node (lf 117110136283283) (lf 3227925) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040583343) (lf 16912449608) (lf 16040583343) (lf 16040583343)) (lf 127008023109831) (lf 123709890961617)) (node (node (lf 120409073901723) (lf 3252619) (lf 120409073901723) (lf 120409073901723)) (lf 279253966913945622) (lf 14027448523) (lf 66527500754985)) (node (node (lf 123708011454617) (lf 14630838362) (lf 123708011454617) (lf 123708011454617)) (lf 68723570860085) (lf 119311441649815) (lf 62129856897103)))) (node (node (node (node (lf 548899) (lf 1080995317645164718) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 1187894) (lf 12013854883) (lf 12013854883)) (lf 139100906021021) (lf 1117015867454570648)) (node (node (lf 1433759) (lf 140754468831452) (lf 1433759) (lf 1433759)) (node (lf 129205167055019) (lf 131953475846196) (lf 129205167055019) (lf 129205167055019)) (lf 9445602264933327044768) (lf 53332690034767)) (node (node (lf 84022336846697872777953286) (lf 3227943) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1080969475564863632) (lf 136354072559706) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 58829979639883) (lf 1892579)) (node (node (lf 12684894365) (lf 12885991488) (lf 12684894365) (lf 12684894365)) (lf 66524279119897) (lf 101553901283135817486237712) (lf 131407546245323))) (node (node (node (lf 565253) (lf 132507192074417) (lf 565253) (lf 565253)) (node (lf 30239321546787) (lf 15436226662) (lf 30239321546787) (lf 30239321546787)) (lf 35738356244511) (lf 122060556427466)) (node (node (lf 3422724115) (lf 1157563659344281792) (lf 3422724115) (lf 3422724115)) (node (lf 11879686315) (lf 12482838586) (lf 11879686315) (lf 11879686315)) (lf 15235375299) (lf 123710025162959)) (node (node (lf 252219172996694024) (lf 3350935) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 12550824083) (lf 138555109113976) (lf 12550824083) (lf 12550824083)) (lf 5436448843) (lf 15637979301)) (node (node (lf 10805829783) (lf 16107217008) (lf 10805829783) (lf 10805829783)) (lf 33539064487979) (lf 6107586579) (lf 68726792478797))) (node (node (node (lf 79791760605864921497911300) (lf 811091) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31338833174565) (lf 117657945423896) (lf 31338833174565) (lf 31338833174565)) (lf 105565935583390) (lf 68725987057749)) (node (node (lf 29139004497941) (lf 3195149) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243499) (lf 128655746220096) (lf 4228243499) (lf 4228243499)) (lf 56629748359235) (lf 53332622835744)) (node (node (lf 50031738724379) (lf 3342685) (lf 50031738724379) (lf 50031738724379)) (lf 103915996995733) (lf 14832738501) (lf 131407277777063)) (node (node (lf 53330676293661) (lf 1105974) (lf 53330676293661) (lf 53330676293661)) (lf 855787295844221098) (lf 120960574849172) (lf 16980517101))) (node (node (node (lf 918828892453732484) (lf 140754200363224) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3837174995301750308872) (lf 15033172008) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 141300197744825) (lf 139103053766813)) (node (node (lf 117110136348821) (lf 3162391) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737416622121) (lf 126458065109076) (lf 35737416622121) (lf 35737416622121)) (lf 1035945575865442438) (lf 141302345474209)) (node (node (lf 1286173) (lf 1105925) (lf 1286173) (lf 1286173)) (lf 1515577) (lf 13893198023) (lf 62129453998121)) (node (node (lf 8265006124671624741008) (lf 15436144742) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 35738221977629) (lf 118761685827734) (lf 61030076833839)))) (node (node (node (node (lf 1597573) (lf 62129722695761) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 12886089792) (lf 1351717) (lf 1351717)) (lf 139101174472877) (lf 51133398278219)) (node (node (lf 1187857) (lf 1153060608667254972) (lf 1187857) (lf 1187857)) (node (lf 1053944578930204834) (lf 12885426230) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5033730115) (lf 6510338135)) (node (node (lf 118208171548823) (lf 3244331) (lf 118208171548823) (lf 118208171548823)) (node (lf 3557187619) (lf 131956428636256) (lf 3557187619) (lf 3557187619)) (lf 113813212455107) (lf 15772475619)) (node (node (lf 14832607389) (lf 14228168788) (lf 14832607389) (lf 14832607389)) (lf 66524279021593) (lf 1008921229322190992) (lf 131407411962027))) (node (node (node (lf 1613957) (lf 132507057856689) (lf 1613957) (lf 1613957)) (node (lf 56628540153895) (lf 16107315312) (lf 56628540153895) (lf 56628540153895)) (lf 4362592303) (lf 122060489179290)) (node (node (lf 5570256915) (lf 3162371) (lf 5570256915) (lf 5570256915)) (node (lf 11879686309) (lf 123157785346106) (lf 11879686309) (lf 11879686309)) (lf 46734412128323) (lf 1008928926708973774)) (node (node (lf 101715631349911) (lf 3342661) (lf 101715631349911) (lf 101715631349911)) (lf 33538661834773) (lf 6241787981) (lf 127558517031076)) (node (node (lf 12819095707) (lf 16912523388) (lf 12819095707) (lf 12819095707)) (lf 279256166205571098) (lf 50583239802948) (lf 13429734148749316948012))) (node (node (node (lf 630801) (lf 1859763) (lf 630801) (lf 630801)) (node (lf 57727649128487) (lf 128653061865496) (lf 57727649128487) (lf 57727649128487)) (lf 1581121) (lf 68725718556749)) (node (node (lf 83417800140907063963435012) (lf 3326221) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702695) (lf 14227767368) (lf 11879702695) (lf 11879702695)) (lf 47834057990211) (lf 141302345490653)) (node (node (lf 10404368998033204142098) (lf 3228003) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101716973625493) (lf 1695823) (lf 1044962122311188646)) (node (node (lf 87046201075363972919820304) (lf 12886007872) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 855786745484361882) (lf 47834326425623) (lf 139104396091565))) (node (node (node (lf 253959) (lf 1153058409375531192) (lf 253959) (lf 253959)) (node (lf 32438747488291) (lf 16643981352) (lf 32438747488291) (lf 32438747488291)) (lf 106115557171377) (lf 139103322218701)) (node (node (lf 7822230220957683957892) (lf 3162395) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62125695672361) (lf 138552693194836) (lf 62125695672361) (lf 62125695672361)) (lf 57729796874311) (lf 8302034753247350751392)) (node (node (lf 6241361947) (lf 1187973) (lf 6241361947) (lf 6241361947)) (lf 66524279136309) (lf 16040714439) (lf 136905372803303)) (node (node (lf 2885984291) (lf 16107233392) (lf 2885984291) (lf 2885984291)) (lf 68723570810925) (lf 136903762043093) (lf 7449927727)))) (node (node (node (node (lf 1335443) (lf 508967238280806448) (lf 1335443) (lf 1335443)) (node (lf 10773132750418740527108) (lf 14228267092) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 7084401006900703232156) (lf 423388948615282714)) (node (node (lf 663569) (lf 141304224686305) (lf 663569) (lf 663569)) (node (lf 4094009387) (lf 14630469686) (lf 4094009387) (lf 4094009387)) (lf 5570617411) (lf 6376087631)) (node (node (lf 963857191877664902) (lf 3309873) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 3691405331) (lf 131956831289446) (lf 3691405331) (lf 3691405331)) (lf 129207314784459) (lf 15772442787)) (node (node (lf 2214846487) (lf 14630821978) (lf 2214846487) (lf 2214846487)) (lf 136902151184565) (lf 5839167571) (lf 1071986469458690218))) (node (node (node (lf 319495) (lf 141303419314353) (lf 319495) (lf 319495)) (node (lf 88859811084653856798556166) (lf 16912621692) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4228341815) (lf 68725987057755)) (node (node (lf 10403111059) (lf 3227907) (lf 10403111059) (lf 10403111059)) (node (lf 15906218149) (lf 136351925076026) (lf 15906218149) (lf 15906218149)) (lf 117111747289283) (lf 1004422578034032798)) (node (node (lf 119309428007061) (lf 3342663) (lf 119309428007061) (lf 119309428007061)) (lf 270246767524986916) (lf 7315628109) (lf 56631493189671)) (node (node (lf 14966841503) (lf 1187975) (lf 14966841503) (lf 14966841503)) (lf 105016045559963) (lf 50583239688212) (lf 139104396091627))) (node (node (node (lf 1417361) (lf 8121024568) (lf 1417361) (lf 1417361)) (node (lf 26940786647049) (lf 12080021544) (lf 26940786647049) (lf 26940786647049)) (lf 292768064666468384) (lf 123709890978005)) (node (node (lf 99516071190675) (lf 3260687) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226795) (lf 15435874376) (lf 12819226795) (lf 12819226795)) (lf 98531217785703672605851654) (lf 123710025179297)) (node (node (lf 120407060603027) (lf 3244397) (lf 120407060603027) (lf 120407060603027)) (lf 828761849185206420) (lf 5302214727) (lf 66528037642343)) (node (node (lf 123708011454623) (lf 14228185172) (lf 123708011454623) (lf 123708011454623)) (lf 35738222026781) (lf 51682885550102) (lf 1957999))) (node (node (node (lf 647215) (lf 8389492796) (lf 647215) (lf 647215)) (node (lf 10994736874783114616866) (lf 105565196386356) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197728417) (lf 9298167940976811344076)) (node (node (lf 47830433718291) (lf 3178785) (lf 47830433718291) (lf 47830433718291)) (node (lf 91882494582086001678942224) (lf 128657222615126) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 3837283095438648967176) (lf 9445746396616225063072)) (node (node (lf 4093878293) (lf 1089576) (lf 4093878293) (lf 4093878293)) (lf 31339772715033) (lf 53331750412361) (lf 59930565173323)) (node (node (lf 6644097059) (lf 16912539772) (lf 6644097059) (lf 6644097059)) (lf 106115557187765) (lf 136903762043033) (lf 132507192058063))))) (node (node (node (node (node (lf 548871) (lf 1080995317913796782) (lf 548871) (lf 548871)) (node (lf 12013838499) (lf 12080021521) (lf 12013838499) (lf 12013838499)) (lf 103916399665309) (lf 1117015867454570708)) (node (node (lf 1302663) (lf 141304224653501) (lf 1302663) (lf 1302663)) (node (lf 129205167038635) (lf 123157382692916) (lf 129205167038635) (lf 129205167038635)) (lf 9445602264933595545776) (lf 9298167940976408625308)) (node (node (lf 47830836371475) (lf 3227941) (lf 47830836371475) (lf 47830836371475)) (node (lf 864788446912544912) (lf 126458467762266) (lf 864788446912544912) (lf 864788446912544912)) (lf 58829979623499) (lf 7181459523)) (node (node (lf 12684861595) (lf 12482723845) (lf 12684861595) (lf 12684861595)) (lf 66524816023605) (lf 62128917192781) (lf 495455339820105770))) (node (node (node (lf 73733) (lf 132507192107217) (lf 73733) (lf 73733)) (node (lf 810742502000967812) (lf 15033171985) (lf 810742502000967812) (lf 810742502000967812)) (lf 9298023808193998979228) (lf 122610379350171)) (node (node (lf 1204243) (lf 141303956119745) (lf 1204243) (lf 1204243)) (node (lf 7315234853) (lf 16643981366) (lf 7315234853) (lf 7315234853)) (lf 15235326147) (lf 123710025195735)) (node (node (lf 31337759301653) (lf 3277113) (lf 31337759301653) (lf 31337759301653)) (node (lf 12148170915) (lf 138554169589866) (lf 12148170915) (lf 12148170915)) (lf 981897982156300482) (lf 15235326117)) (node (node (lf 6375596055) (lf 15704342533) (lf 6375596055) (lf 6375596055)) (lf 136351858458776) (lf 5839151171) (lf 68727060930667))) (node (node (node (lf 1630343) (lf 9445818464107209818288) (lf 1630343) (lf 1630343)) (node (lf 126455045701766) (lf 105563317338136) (lf 126455045701766) (lf 126455045701766)) (lf 106115691405487) (lf 68725718605901)) (node (node (lf 29138736029715) (lf 3178761) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719399) (lf 119859653066816) (lf 3288719399) (lf 3288719399)) (lf 1630279) (lf 53332622934096)) (node (node (lf 7969822190145161576584) (lf 3293521) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916265447603) (lf 14027432133) (lf 495452590436827174)) (node (node (lf 53330676293663) (lf 12080021511) (lf 53330676293663) (lf 53330676293663)) (lf 105015911276699) (lf 120960776315076) (lf 15906726061))) (node (node (node (lf 1417373) (lf 141303956185273) (lf 1417373) (lf 1417373)) (node (lf 3837138962656239321096) (lf 14227767336) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 141300197744829) (lf 139103053766869)) (node (node (lf 99516339658901) (lf 3277077) (lf 99516339658901) (lf 99516339658901)) (node (lf 8781505959783715651750) (lf 117661971955796) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 963883583311200390) (lf 141302345474265)) (node (node (lf 120409073868947) (lf 3187075) (lf 120409073868947) (lf 120409073868947)) (lf 252231819058266134) (lf 14027448519) (lf 57731273269289)) (node (node (lf 7084274890716363292816) (lf 15033171975) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723570860077) (lf 122609976533143) (lf 7584211023)))) (node (node (node (node (lf 9518817198302440767492) (lf 1076488969238724782) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013887651) (lf 12482723857) (lf 12013887651) (lf 12013887651)) (lf 106115557138605) (lf 1117015867454554264)) (node (node (lf 1695903) (lf 140754468831420) (lf 1695903) (lf 1695903)) (node (lf 129205167022243) (lf 136351522422836) (lf 129205167022243) (lf 129205167022243)) (lf 9445602263833815416992) (lf 6510338139)) (node (node (lf 84023517438318590189256710) (lf 3309863) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466419) (lf 138553095848026) (lf 1466419) (lf 1466419)) (lf 58829979607107) (lf 1925347)) (node (node (lf 14832378013) (lf 589829) (lf 14832378013) (lf 14832378013)) (lf 35737953443865) (lf 132505178595533) (lf 131407546245291))) (node (node (node (lf 1122437) (lf 141303419363537) (lf 1122437) (lf 1122437)) (node (lf 56627600613411) (lf 15704342545) (lf 56627600613411) (lf 56627600613411)) (lf 4362592315) (lf 122060556427418)) (node (node (lf 5570207763) (lf 1157563659344150720) (lf 5570207763) (lf 5570207763)) (node (lf 11611234469) (lf 116560715481146) (lf 11611234469) (lf 11611234469)) (lf 1017924579749298371) (lf 123710025162911)) (node (node (lf 252219172996677640) (lf 3178821) (lf 252219172996677640) (lf 252219172996677640)) (lf 837768498751226002) (lf 5167996997) (lf 15906414757)) (node (node (lf 12819112095) (lf 16643981317) (lf 12819112095) (lf 12819112095)) (lf 33539064487963) (lf 1744981) (lf 68726792478765))) (node (node (node (lf 79174032212100) (lf 811059) (lf 79174032212100) (lf 79174032212100)) (node (lf 22542605918217) (lf 119856968712216) (lf 22542605918217) (lf 22542605918217)) (lf 864796144299262110) (lf 53332555767837)) (node (node (lf 46731190542357) (lf 3244301) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243495) (lf 131954281152576) (lf 4228243495) (lf 4228243495)) (lf 47834058006599) (lf 53332488618016)) (node (node (lf 50031738740763) (lf 3277151) (lf 50031738740763) (lf 50031738740763)) (lf 99517816152213) (lf 15906480325) (lf 128108608413863)) (node (node (lf 53330676293657) (lf 12482723847) (lf 53330676293657) (lf 53330676293657)) (lf 855787295844221082) (lf 990910679573102740) (lf 16175177933))) (node (node (node (lf 253969) (lf 140754200363192) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 15435874344) (lf 1400875) (lf 1400875)) (lf 106115691323553) (lf 123709890928845)) (node (node (lf 6641530511650192507012) (lf 3211543) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62125695688745) (lf 128657088397396) (lf 62125695688745) (lf 62125695688745)) (lf 44535120453701) (lf 123709622460577)) (node (node (lf 2214830107) (lf 1089543) (lf 2214830107) (lf 2214830107)) (lf 35737953558581) (lf 14966972619) (lf 66527500509225)) (node (node (lf 8265006124671490523280) (lf 15704342535) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 68723839311925) (lf 999917878962077846) (lf 7449960527)))) (node (node (node (node (lf 1204359) (lf 62129722499121) (lf 1204359) (lf 1204359)) (node (lf 29139809902627) (lf 589841) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472861) (lf 51133398278171)) (node (node (lf 139273) (lf 141304224751857) (lf 139273) (lf 139273)) (node (lf 1053944579064422562) (lf 589878) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5570601027) (lf 6510338127)) (node (node (lf 118208171532435) (lf 3260715) (lf 118208171532435) (lf 118208171532435)) (node (lf 3557187603) (lf 136354475212896) (lf 3557187603) (lf 3557187603)) (lf 120410416455883) (lf 15504007363)) (node (node (lf 8117414157133615939732) (lf 14362001413) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 94300641405253634983526424) (lf 1080978823360118928) (lf 131407411765419))) (node (node (node (lf 1105927) (lf 141303419347153) (lf 1105927) (lf 1105927)) (node (lf 30239724199971) (lf 16643981329) (lf 30239724199971) (lf 30239724199971)) (lf 4362592287) (lf 1810525)) (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (node (lf 12685025453) (lf 126456320278586) (lf 12685025453) (lf 12685025453)) (lf 46734412161093) (lf 1008928926708973726)) (node (node (lf 119307817394327) (lf 3162439) (lf 119307817394327) (lf 119307817394327)) (lf 33538930286629) (lf 7315529805) (lf 129757540286628)) (node (node (lf 14966579355) (lf 139271) (lf 14966579355) (lf 14966579355)) (lf 270248416591036442) (lf 50583239802900) (lf 13429788191944845393964))) (node (node (node (lf 368669) (lf 1851570) (lf 368669) (lf 368669)) (node (lf 31338833174537) (lf 131951596797976) (lf 31338833174537) (lf 31338833174537)) (lf 35738221944865) (lf 68725718556701)) (node (node (lf 83418980732527781374738436) (lf 3162383) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819243183) (lf 14362001480) (lf 12819243183) (lf 12819243183)) (lf 56630687883331) (lf 123710025212065)) (node (node (lf 102815008792731) (lf 3309923) (lf 102815008792731) (lf 102815008792731)) (lf 103915996881045) (lf 5436465227) (lf 1071984270166769830)) (node (node (lf 106113677910173) (lf 589831) (lf 106113677910173) (lf 106113677910173)) (lf 1548349) (lf 51682885648454) (lf 16980484301))) (node (node (node (lf 385031) (lf 2072701) (lf 385031) (lf 385031)) (node (lf 58827831894059) (lf 16912449576) (lf 58827831894059) (lf 58827831894059)) (lf 106115557171361) (lf 139103322218653)) (node (node (lf 7822230220957885309060) (lf 3195163) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 62126769446957) (lf 119861129461846) (lf 62126769446957) (lf 62126769446957)) (lf 57729796874309) (lf 9445746397716005191840)) (node (node (lf 2214830101) (lf 10200743941) (lf 2214830101) (lf 2214830101)) (lf 35737953558569) (lf 16040845519) (lf 16712081641)) (node (node (lf 6644080675) (lf 16643981319) (lf 6644080675) (lf 6644080675)) (lf 68723570810909) (lf 119311441764505) (lf 132507192090855)))) (node (node (node (node (lf 1597587) (lf 508967238012370992) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 14362001425) (lf 99517413499043) (lf 99517413499043)) (lf 9298023808194401697964) (lf 423388948615217178)) (node (node (lf 1187977) (lf 141304224686273) (lf 1187977) (lf 1187977)) (node (lf 7315234859) (lf 15033172022) (lf 7315234859) (lf 7315234859)) (lf 6644359235) (lf 6376087583)) (node (node (lf 963857191810515078) (lf 3162419) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3959840803) (lf 136354877866086) (lf 3959840803) (lf 3959840803)) (lf 120410416439491) (lf 15906709731)) (node (node (lf 4228128799) (lf 15033171973) (lf 4228128799) (lf 4228128799)) (lf 136901614280857) (lf 6107603027) (lf 1071986469458493610))) (node (node (node (lf 581639) (lf 132506789224625) (lf 581639) (lf 581639)) (node (lf 88859811120685952352403462) (lf 10200875032) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 4228341807) (lf 53332555816989)) (node (node (lf 12013723795) (lf 3260675) (lf 12013723795) (lf 12013723795)) (node (lf 15906349229) (lf 138550948364346) (lf 15906349229) (lf 15906349229)) (lf 13758931139) (lf 1843297)) (node (node (lf 6789122479188201341064) (lf 3162443) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 270246767524986900) (lf 14027432139) (lf 495453140528414790)) (node (node (lf 8191210140627843104918) (lf 10200743943) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399648939) (lf 121510599237829) (lf 132507057873101))) (node (node (node (lf 1679505) (lf 991288) (lf 1679505) (lf 1679505)) (node (lf 57727649128485) (lf 442408) (lf 57727649128485) (lf 57727649128485)) (lf 292768064398032928) (lf 123709890977997)) (node (node (lf 117108257235091) (lf 3326223) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452267) (lf 15704342600) (lf 16040452267) (lf 16040452267)) (lf 118211393151171) (lf 141302345490641)) (node (node (lf 120409073885339) (lf 3309933) (lf 120409073885339) (lf 120409073885339)) (lf 846776247694688404) (lf 6375989323) (lf 62129454243913)) (node (node (lf 106113677893785) (lf 14362001415) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311931) (lf 423386199232135190) (lf 62129856929895))) (node (node (node (lf 9961593105864873607174) (lf 8389361724) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102816082665643) (lf 12080185396) (lf 102816082665643) (lf 102816082665643)) (lf 106115288670369) (lf 8265136760400524181660)) (node (node (lf 30238650343447) (lf 3211553) (lf 30238650343447) (lf 30238650343447)) (node (lf 106114751783085) (lf 131955757547606) (lf 106114751783085) (lf 106114751783085)) (lf 468414498119122952) (lf 1859683)) (node (node (lf 6241361941) (lf 12080021509) (lf 6241361941) (lf 6241361941)) (lf 66524279136297) (lf 62127843434569) (lf 59930565173291)) (node (node (lf 6644129827) (lf 10200743953) (lf 6644129827) (lf 6644129827)) (lf 106115557187757) (lf 136904298930389) (lf 132507192058031))))) (node (node (node (node (node (lf 286739) (lf 8855513644349823500462) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 12080783412) (lf 15235063971) (lf 15235063971)) (lf 139100906021045) (lf 1008925627905638552)) (node (node (lf 1433735) (lf 141304224522429) (lf 1433735) (lf 1433735)) (node (lf 102816082649251) (lf 126455917625396) (lf 102816082649251) (lf 102816082649251)) (lf 9445602264933595545760) (lf 1826911)) (node (node (lf 47832446984211) (lf 3309861) (lf 47832446984211) (lf 47832446984211)) (node (lf 1080961229026328720) (lf 128657491050586) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 50033081278531) (lf 7181459491)) (node (node (lf 14832345243) (lf 12483338298) (lf 14832345243) (lf 14832345243)) (lf 31339638497305) (lf 62128917192777) (lf 495455339819909162))) (node (node (node (lf 172037) (lf 141303419363561) (lf 172037) (lf 172037)) (node (lf 1368103) (lf 15033573472) (lf 1368103) (lf 1368103)) (lf 1564735) (lf 121510733373595)) (node (node (lf 1543675923) (lf 141303419248833) (lf 1543675923) (lf 1543675923)) (node (lf 7315365933) (lf 16912449590) (lf 7315365933) (lf 7315365933)) (lf 13624729795) (lf 123710025195727)) (node (node (lf 252219172996694036) (lf 3326265) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 12148170899) (lf 136355548954736) (lf 12148170899) (lf 12148170899)) (lf 1053955576194228418) (lf 15906709701)) (node (node (lf 6375858207) (lf 15704563818) (lf 6375858207) (lf 6375858207)) (lf 136352328261784) (lf 5839151123) (lf 62129722712141))) (node (node (node (lf 40134926082057) (lf 9445818464106941382832) (lf 40134926082057) (lf 40134926082057)) (node (lf 126455515504774) (lf 10201137176) (lf 126455515504774) (lf 126455515504774)) (lf 106115691405471) (lf 68725718605853)) (node (node (lf 46730922074131) (lf 3326217) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228259887) (lf 123158187999296) (lf 4228259887) (lf 4228259887)) (lf 43435608825923) (lf 53332622934048)) (node (node (lf 7969822190145161560200) (lf 3342673) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101716973740197) (lf 14832771277) (lf 128108608643271)) (node (node (lf 35736342732825) (lf 12080701492) (lf 35736342732825) (lf 35736342732825)) (lf 105015911211163) (lf 120960776315028) (lf 139104127639757))) (node (node (node (lf 1679517) (lf 141303956054201) (lf 1679517) (lf 1679517)) (node (lf 3837174991453258285064) (lf 14362001448) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 106115691389105) (lf 121510733455517)) (node (node (lf 117108525703317) (lf 3293461) (lf 117108525703317) (lf 117108525703317)) (node (lf 1450033) (lf 119860995244116) (lf 1450033) (lf 1450033)) (lf 1035941177349128326) (lf 141302345474257)) (node (node (lf 837756402579759250) (lf 3219847) (lf 837756402579759250) (lf 837756402579759250)) (lf 279253966913847318) (lf 14966989007) (lf 66528037642313)) (node (node (lf 8264866511433774596240) (lf 15033491552) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723570860061) (lf 122060287959238) (lf 7584210991)))) (node (node (node (node (lf 1204357) (lf 1974385) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 12483436602) (lf 15235113123) (lf 15235113123)) (lf 106115557138589) (lf 1794139)) (node (node (lf 1695919) (lf 140754468700348) (lf 1695919) (lf 1695919)) (node (lf 837765199746654370) (lf 138550545711156) (lf 837765199746654370) (lf 837765199746654370)) (lf 1597507) (lf 53332690034719)) (node (node (lf 87421443301523) (lf 3162411) (lf 87421443301523) (lf 87421443301523)) (node (lf 3691421747) (lf 126458870415456) (lf 3691421747) (lf 3691421747)) (lf 12175256455500821782594) (lf 1859779)) (node (node (lf 12684861589) (lf 1089608) (lf 12684861589) (lf 12684861589)) (lf 66524816023593) (lf 132506252353743) (lf 130307900334251))) (node (node (node (lf 1220741) (lf 132507191877809) (lf 1220741) (lf 1220741)) (node (lf 30239724216359) (lf 15704662122) (lf 30239724216359) (lf 30239724216359)) (lf 35738356211743) (lf 999920078253801626)) (node (node (lf 1812127763) (lf 1157563658807279808) (lf 1812127763) (lf 1812127763)) (node (lf 12684992683) (lf 117660227125306) (lf 12684992683) (lf 12684992683)) (lf 1613893) (lf 122610245099727)) (node (node (lf 88520954929301) (lf 3195205) (lf 88520954929301) (lf 88520954929301)) (lf 1482805) (lf 7315497035) (lf 129757943185604)) (node (node (lf 14966595743) (lf 16644087928) (lf 14966595743) (lf 14966595743)) (lf 279256166205636650) (lf 51132995625029) (lf 68727060930637))) (node (node (node (lf 237585) (lf 679987) (lf 237585) (lf 237585)) (node (lf 31339370061863) (lf 123155503644696) (lf 31339370061863) (lf 31339370061863)) (lf 105565935485086) (lf 68725987057741)) (node (node (lf 46732801155093) (lf 3260685) (lf 46732801155093) (lf 46732801155093)) (node (lf 4058562945784431853606) (lf 136352327729216) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 56630151028807) (lf 123710025212121)) (node (node (lf 50031738707987) (lf 3318163) (lf 50031738707987) (lf 50031738707987)) (lf 103916265447589) (lf 15906611405) (lf 1071984270166999238)) (node (node (lf 87045020344130017658339344) (lf 12483354682) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 855787295844155546) (lf 1761367) (lf 16175177901))) (node (node (node (lf 385041) (lf 140754200232120) (lf 385041) (lf 385041)) (node (lf 58827026571307) (lf 15704342568) (lf 58827026571307) (lf 58827026571307)) (lf 141300197744817) (lf 139103322218709)) (node (node (lf 7822122132367603810436) (lf 3227927) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62126769446959) (lf 131955623329876) (lf 62126769446959) (lf 62126769446959)) (lf 57729259987013) (lf 141302345441441)) (node (node (lf 1946378261) (lf 1187845) (lf 1946378261) (lf 1946378261)) (lf 31339772813353) (lf 16040714443) (lf 16175145191)) (node (node (lf 1335331) (lf 15704580202) (lf 1335331) (lf 1335331)) (lf 68723839311917) (lf 122060220711062) (lf 7449960495)))) (node (node (node (node (lf 1335431) (lf 508967238281003088) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 1187912) (lf 29140078370853) (lf 29140078370853)) (lf 139100905971885) (lf 50033349713947)) (node (node (lf 270353) (lf 141304224751841) (lf 270353) (lf 270353)) (node (lf 1417261) (lf 14227767350) (lf 1417261) (lf 1417261)) (lf 6644342851) (lf 6510338079)) (node (node (lf 711652314142883974) (lf 3309867) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3959873587) (lf 138553498501216) (lf 3959873587) (lf 3959873587)) (lf 120410282221763) (lf 15504007331)) (node (node (lf 1302559) (lf 14362386518) (lf 1302559) (lf 1302559)) (lf 94300641436780481776779288) (lf 1080987069898670224) (lf 129207851638955))) (node (node (node (lf 73735) (lf 132507057660081) (lf 73735) (lf 73735)) (node (lf 56628540137507) (lf 16644186232) (lf 56628540137507) (lf 56628540137507)) (lf 34638576148527) (lf 53332555817045)) (node (node (lf 10403094675) (lf 3195139) (lf 10403094675) (lf 10403094675)) (node (lf 15906250925) (lf 128655343566906) (lf 15906250925) (lf 15906250925)) (lf 11953832472922519257092) (lf 1008928926708908190)) (node (node (lf 119309428007063) (lf 3211591) (lf 119309428007063) (lf 119309428007063)) (lf 31339638464533) (lf 6241755205) (lf 129757942939812)) (node (node (lf 12819095703) (lf 1187847) (lf 12819095703) (lf 12819095703)) (lf 279255615845777434) (lf 46734747664404) (lf 13429788193594314162220))) (node (node (node (lf 9887797121271134814212) (lf 2039929) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 57728185999399) (lf 136349643374616) (lf 57728185999399) (lf 57728185999399)) (lf 292768064666533936) (lf 105180088500219139439820828)) (node (node (lf 83418980840616371454885892) (lf 3211535) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16040468655) (lf 14630469704) (lf 16040468655) (lf 16040468655)) (lf 56630687948871) (lf 123710025179345)) (node (node (lf 120407194837147) (lf 3178861) (lf 120407194837147) (lf 120407194837147)) (lf 846777897163571364) (lf 5436465223) (lf 1071983720075411622)) (node (node (lf 106113677910169) (lf 1105992) (lf 106113677910169) (lf 106113677910169)) (lf 35738222026805) (lf 51682885648406) (lf 16980484269))) (node (node (node (lf 385055) (lf 68726792364093) (lf 385055) (lf 385055)) (node (lf 58827831861283) (lf 12080037940) (lf 58827831861283) (lf 58827831861283)) (lf 141300197728441) (lf 139103053717709)) (node (node (lf 1237015) (lf 3244315) (lf 1237015) (lf 1237015)) (node (lf 62126769446953) (lf 123159664394326) (lf 62126769446953) (lf 62126769446953)) (lf 468418346611163204) (lf 9445746397716005126304)) (node (node (lf 4093911069) (lf 10201636888) (lf 4093911069) (lf 4093911069)) (lf 35737953558553) (lf 8781650092566125297862) (lf 136355549880550)) (node (node (lf 2886000675) (lf 16644104312) (lf 2886000675) (lf 2886000675)) (lf 95507501207548606221221916) (lf 136904298930391) (lf 132507192090831)))) (node (node (node (node (lf 1597603) (lf 508966138500743216) (lf 1597603) (lf 1597603)) (node (lf 11611185315) (lf 14362484822) (lf 11611185315) (lf 11611185315)) (lf 9298023808194401697948) (lf 414381199000682522)) (node (node (lf 1319057) (lf 141304224555201) (lf 1319057) (lf 1319057)) (node (lf 3288703013) (lf 15435874358) (lf 3288703013) (lf 3288703013)) (lf 6644392003) (lf 6376054863)) (node (node (lf 1253401) (lf 3309875) (lf 1253401) (lf 1253401)) (node (lf 3959840787) (lf 138553901154406) (lf 3959840787) (lf 3959840787)) (lf 129206509461699) (lf 15638225093)) (node (node (lf 2080595991) (lf 15033475168) (lf 2080595991) (lf 2080595991)) (lf 136902151184537) (lf 5704933443) (lf 1062978719843958954))) (node (node (node (lf 1122439) (lf 9445818464107210014928) (lf 1122439) (lf 1122439)) (node (lf 127005338427555) (lf 98966247473176) (lf 127005338427555) (lf 127005338427555)) (lf 4228341791) (lf 51133398294605)) (node (node (lf 12013756563) (lf 3293443) (lf 12013756563) (lf 12013756563)) (node (lf 8707709976289488486564) (lf 12885491776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14295802051) (lf 53332690051153)) (node (node (lf 7969714099905612644488) (lf 3342667) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 252230719546621972) (lf 13758980293) (lf 495453140528414758)) (node (node (lf 1318945) (lf 10201653272) (lf 1318945) (lf 1318945)) (lf 103916399648923) (lf 121510599237781) (lf 132507057873069))) (node (node (node (lf 1286277) (lf 8121024568) (lf 1286277) (lf 1286277)) (node (lf 57728185999397) (lf 12482723880) (lf 57728185999397) (lf 57728185999397)) (lf 292766964886405152) (lf 139103322218715)) (node (node (lf 99516339626131) (lf 3178773) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819226791) (lf 16107044936) (lf 12819226791) (lf 12819226791)) (lf 127007486173379) (lf 123710025113761)) (node (node (lf 102815008776339) (lf 3342701) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163456660) (lf 7449862223) (lf 62129454243881)) (node (node (lf 123705863938201) (lf 14362402902) (lf 123705863938201) (lf 123705863938201)) (lf 33539064504365) (lf 122610110881991) (lf 7584211051))) (node (node (node (lf 1302673) (lf 68726725247036) (lf 1302673) (lf 1302673)) (node (lf 129204361732267) (lf 116560312827956) (lf 129204361732267) (lf 129204361732267)) (lf 141300197695649) (lf 9298167940976811344028)) (node (node (lf 47830836387863) (lf 3277089) (lf 47830836387863) (lf 47830836387863)) (node (lf 132503030849709) (lf 136353804124246) (lf 132503030849709) (lf 132503030849709)) (lf 468418346611163144) (lf 7181492323)) (node (node (lf 6241624093) (lf 12080685108) (lf 6241624093) (lf 6241624093)) (lf 66524279136281) (lf 62128917192783) (lf 59930564976683)) (node (node (lf 3615787041520735256611) (lf 10201735192) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 106115557187741) (lf 123709622493337) (lf 131407411994831))))) (node (node (node (node (node (lf 548883) (lf 1080995317913600174) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 442385) (lf 11476983971) (lf 11476983971)) (lf 139100906021037) (lf 1117012018962530456)) (node (node (lf 1695879) (lf 139104127525053) (lf 1695879) (lf 1695879)) (node (lf 129204361715875) (lf 128654940913716) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933595480224) (lf 53332690034775)) (node (node (lf 47832447049751) (lf 3162407) (lf 47832447049751) (lf 47832447049751)) (node (lf 1080969475564880016) (lf 131956025983066) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 58829174300739) (lf 13060772241828601151522)) (node (node (lf 10805813397) (lf 12885426181) (lf 10805813397) (lf 10805813397)) (lf 66524279119913) (lf 101553310987325458780586000) (lf 495454789460115498))) (node (node (node (lf 303109) (lf 132507192074449) (lf 303109) (lf 303109)) (node (lf 25841275035683) (lf 15435874321) (lf 25841275035683) (lf 25841275035683)) (lf 35738356244535) (lf 122610245001371)) (node (node (lf 1812111379) (lf 1157563659344281824) (lf 1812111379) (lf 1812111379)) (node (lf 3984766962290204688420) (lf 105565599039546) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 15235342531) (lf 123710025195679)) (node (node (lf 252215324504653832) (lf 3277117) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 12550824099) (lf 138554572243056) (lf 12550824099) (lf 12550824099)) (lf 1679437) (lf 15906709669)) (node (node (lf 10805829787) (lf 16107044869) (lf 10805829787) (lf 10805829787)) (lf 1531963) (lf 6107586627) (lf 62129722712109))) (node (node (node (lf 79791760533807327459983364) (lf 9445818463007429755056) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786663461) (lf 116558433779736) (lf 26940786663461) (lf 26940786663461)) (lf 105565935583406) (lf 53332555767885)) (node (node (lf 46732801122323) (lf 3178765) (lf 46732801122323) (lf 46732801122323)) (node (lf 3154468903) (lf 126456722931776) (lf 3154468903) (lf 3154468903)) (lf 47833655337027) (lf 436900847076114464)) (node (node (lf 1269787) (lf 3277149) (lf 1269787) (lf 1269787)) (lf 101716973740181) (lf 15906513101) (lf 131407277777095)) (node (node (lf 53328528777241) (lf 442375) (lf 53328528777241) (lf 53328528777241)) (lf 102816351084699) (lf 118761551593620) (lf 139104127639725))) (node (node (node (lf 1679533) (lf 136904835801273) (lf 1679533) (lf 1679533)) (node (lf 3837174995301750325256) (lf 14630469672) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 106115691389089) (lf 139103053766861)) (node (node (lf 117110136316053) (lf 3326229) (lf 117110136316053) (lf 117110136316053)) (node (lf 26941189365801) (lf 123159530176596) (lf 26941189365801) (lf 26941189365801)) (lf 1035945575395639430) (lf 123709890896033)) (node (node (lf 981871590655615122) (lf 57349) (lf 981871590655615122) (lf 981871590655615122)) (lf 279253416822489110) (lf 16040730831) (lf 66528037642281)) (node (node (lf 8265006124671624773776) (lf 15435874311) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738221977645) (lf 122060287959190) (lf 7449960551)))) (node (node (node (node (lf 1335429) (lf 62129856946225) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 12885426193) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139101174472885) (lf 52233044189211)) (node (node (lf 927837191354318982) (lf 139104060407996) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053937981860438178) (lf 12482723894) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 4765294659) (lf 53332690001999)) (node (node (lf 118207768879251) (lf 3195179) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959857203) (lf 128657893703776) (lf 3959857203) (lf 3959857203)) (lf 12175328513094859710530) (lf 1859747)) (node (node (lf 14832345237) (lf 14227767301) (lf 14832345237) (lf 14832345237)) (lf 66524816023577) (lf 132506252353741) (lf 130307900137643))) (node (node (node (lf 1351813) (lf 141303419347177) (lf 1351813) (lf 1351813)) (node (lf 56628003282983) (lf 16107044881) (lf 56628003282983) (lf 56628003282983)) (lf 4362592311) (lf 120960977551514)) (node (node (lf 3422773267) (lf 1157561459784024256) (lf 3422773267) (lf 3422773267)) (node (lf 15906218155) (lf 119859250413626) (lf 15906218155) (lf 15906218155)) (lf 46734143692867) (lf 122610245099679)) (node (node (lf 101715094462613) (lf 3227973) (lf 101715094462613) (lf 101715094462613)) (lf 31339638579221) (lf 5436448837) (lf 129757943185572)) (node (node (lf 10671579287) (lf 16912449541) (lf 10671579287) (lf 10671579287)) (lf 279256166205636634) (lf 51132995624981) (lf 68727060930605))) (node (node (node (lf 368657) (lf 6577340466) (lf 368657) (lf 368657)) (node (lf 26940786663433) (lf 126454038577176) (lf 26940786663433) (lf 26940786663433)) (lf 105015844126878) (lf 68725987057693)) (node (node (lf 46732801187861) (lf 3293453) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702699) (lf 138551351017536) (lf 11879702699) (lf 11879702699)) (lf 56630687899719) (lf 123710025212113)) (node (node (lf 10404224882845128286226) (lf 3162467) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103916265447573) (lf 8707854109071898132676) (lf 1071984270166999206)) (node (node (lf 87046200935750735069642768) (lf 12885426183) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 846779546229620890) (lf 52232641470487) (lf 139104396091597))) (node (node (node (lf 647185) (lf 136904768684216) (lf 647185) (lf 647185)) (node (lf 58827831877675) (lf 16107044904) (lf 58827831877675) (lf 58827831877675)) (lf 141300197744801) (lf 123709890928797)) (node (node (lf 7822230218758660702340) (lf 3277079) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737416605737) (lf 136353669906516) (lf 35737416605737) (lf 35737416605737)) (lf 40136939708425) (lf 9445746397716005191888)) (node (node (lf 4093878299) (lf 1089553) (lf 4093878299) (lf 4093878299)) (lf 31339772813337) (lf 14966972615) (lf 16712016103)) (node (node (lf 2617548835) (lf 16107044871) (lf 2617548835) (lf 2617548835)) (lf 68723839311901) (lf 123709622509781) (lf 7449927759)))) (node (node (node (node (lf 1597575) (lf 508967238281003056) (lf 1597575) (lf 1597575)) (node (lf 10773096719422698307588) (lf 14227767313) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 139100905971869) (lf 423388948615282762)) (node (node (lf 401425) (lf 141304224751809) (lf 401425) (lf 401425)) (node (lf 3020251173) (lf 14362001462) (lf 3020251173) (lf 3020251173)) (lf 5033746499) (lf 6376087639)) (node (node (lf 963853893275631750) (lf 3211569) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3691405347) (lf 128658296356966) (lf 3691405347) (lf 3691405347)) (lf 129206375243971) (lf 15772442819)) (node (node (lf 2214846491) (lf 14630469637) (lf 2214846491) (lf 2214846491)) (lf 106115288703129) (lf 1080987069898653840) (lf 1071986469458690250))) (node (node (node (lf 188423) (lf 141303419314385) (lf 188423) (lf 188423)) (node (lf 56628540203047) (lf 16912449553) (lf 56628540203047) (lf 56628540203047)) (lf 34638576148511) (lf 53332555817037)) (node (node (lf 12013707411) (lf 3219847) (lf 12013707411) (lf 12013707411)) (node (lf 12684992677) (lf 131953878499386) (lf 12684992677) (lf 12684992677)) (lf 11953868503918561476612) (lf 1008928926440472734)) (node (node (lf 101715631349909) (lf 3227975) (lf 101715631349909) (lf 101715631349909)) (lf 33538661720085) (lf 7315497029) (lf 1892455)) (node (node (lf 14966579351) (lf 1105937) (lf 14966579351) (lf 14966579351)) (lf 105016045559987) (lf 414377900465750036) (lf 16175177963))) (node (node (node (lf 1286289) (lf 991336) (lf 1286289) (lf 1286289)) (node (lf 31339370061861) (lf 138548666662936) (lf 31339370061861) (lf 31339370061861)) (lf 292768064666533920) (lf 105181121517887267174711324)) (node (node (lf 86321931657363) (lf 3244303) (lf 86321931657363) (lf 86321931657363)) (node (lf 11745452199) (lf 15033172040) (lf 11745452199) (lf 11745452199)) (lf 98530627489893313900199942) (lf 141302345490649)) (node (node (lf 102814874558611) (lf 3195245) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163571348) (lf 6376005711) (lf 1908841)) (node (node (lf 123705863954585) (lf 14227767303) (lf 123705863954585) (lf 123705863954585)) (lf 35738222026797) (lf 47834259308566) (lf 9298240007368015970476))) (node (node (node (lf 647199) (lf 8389492828) (lf 647199) (lf 647199)) (node (lf 10994520702001000833058) (lf 102266661453876) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197728433) (lf 139103053717661)) (node (node (lf 30238247673875) (lf 3277083) (lf 30238247673875) (lf 30238247673875)) (node (lf 91880723694654925561987088) (lf 126458199326806) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 360328107062231048) (lf 9445746397715736690848)) (node (node (lf 6241394717) (lf 327685) (lf 6241394717) (lf 6241394717)) (lf 66524816023607) (lf 1712209) (lf 1925227)) (node (node (lf 3422871587) (lf 16912449543) (lf 3422871587) (lf 3422871587)) (lf 95509714816837451367415836) (lf 123709622509721) (lf 132507192090799)))) (node (node (node (node (lf 873787397950718084) (lf 132507192107241) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12148056227) (lf 14630469649) (lf 12148056227) (lf 12148056227)) (lf 9298023808194401632412) (lf 423388398255423514)) (node (node (lf 1450129) (lf 141303956250849) (lf 1450129) (lf 1450129)) (node (lf 4094042157) (lf 15704342582) (lf 4094042157) (lf 4094042157)) (lf 13356277955) (lf 6376054815)) (node (node (lf 18143619768341) (lf 3211577) (lf 18143619768341) (lf 18143619768341)) (node (lf 92484965266054652776169490) (lf 131957099724906) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 129207314800843) (lf 15638225061)) (node (node (lf 4228112411) (lf 15435874309) (lf 4228112411) (lf 4228112411)) (lf 105565532881048) (lf 5704933395) (lf 1071985919098699946))) (node (node (node (lf 1237127) (lf 9445818464107210014896) (lf 1237127) (lf 1237127)) (node (lf 95668720124038) (lf 10200989720) (lf 95668720124038) (lf 95668720124038)) (lf 4228309039) (lf 68725718605909)) (node (node (lf 801725406134829203) (lf 3326211) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 1433647) (lf 116561118134336) (lf 1433647) (lf 1433647)) (lf 14295867589) (lf 53332690051105)) (node (node (lf 7969822190145161576596) (lf 3178833) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 270245118056103956) (lf 14832738507) (lf 468430992672604198)) (node (node (lf 35736342749209) (lf 327687) (lf 35736342749209) (lf 35736342749209)) (lf 103916399583387) (lf 119311307415701) (lf 16980484331))) (node (node (node (lf 1417349) (lf 8121024568) (lf 1417349) (lf 1417349)) (node (lf 31339370061833) (lf 12885426216) (lf 31339370061833) (lf 31339370061833)) (lf 106115691421881) (lf 123709890977949)) (node (node (lf 117108525670547) (lf 3195157) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452263) (lf 16643981384) (lf 16040452263) (lf 16040452263)) (lf 127008023044291) (lf 141302345490593)) (node (node (lf 120407194820755) (lf 3285391) (lf 120407194820755) (lf 120407194820755)) (lf 279253966913945638) (lf 4058707078566841499718) (lf 66527500755017)) (node (node (lf 123708011454621) (lf 14630469639) (lf 123708011454621) (lf 123708011454621)) (lf 33539064504349) (lf 122610110881943) (lf 7584211047))) (node (node (node (lf 1433745) (lf 68726725247036) (lf 1433745) (lf 1433745)) (node (lf 102815948431523) (lf 117659824472116) (lf 102815948431523) (lf 102815948431523)) (lf 141300197630113) (lf 9298167940976811278492)) (node (node (lf 47832447000599) (lf 3178789) (lf 47832447000599) (lf 47832447000599)) (node (lf 132504104607919) (lf 138552827412566) (lf 132504104607919) (lf 132504104607919)) (lf 468418346611146760) (lf 6913024067)) (node (node (lf 10805813403) (lf 442373) (lf 10805813403) (lf 10805813403)) (lf 35737953542185) (lf 53331750395977) (lf 58830516477995)) (node (node (lf 11208532131) (lf 327697) (lf 11208532131) (lf 11208532131)) (lf 139101174472891) (lf 136903762026649) (lf 131407411994799))))))
set_option maxRecDepth 524288 in
private def p2474025 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x323618783d50671231e463805499170dc442d4b558d0a1a2c5aa4c89803a1492643c599190b03342d94b558c522882459c8b316a9320e21283d3090d320626785d298ff0fac43d4c7d819a0cea5a6c26f04ea186430b8149029a142c2818b5092772d34286441d92c624ea20dc41d00c6106a5eec89b18f62f0c3e78bdc98f722344458677180130562c78c1498f302ec08a4bc388262f0a63bc5470a861cb263ac7fb047a1d3a637cc6f18e719c43e9888898df2f846374c7183be19cc3794c6f9112222c3398bc298db2df42914c6b8ed22b7a61ec4e1187931a62a484c098cf007426f874d0ea21fec11f4c6595ae17d45694c638ff62112630c09d0142287451285f50ded315e62987d30faa315a62fc757005e00c44c6876318bb268462dc7090e61316662987d10f9e315e5b1806918ab104c4464c539112222c2088b6298a30e14022812a989f06a40da848696c719a45b14c4d8ada15844224c4b83c2050a624c40f06ad311e2f985e8988b1aa43774c43884e115a620c38310b530fe16a883c987b1fe43a64c3b8f421cb261cc6df028530de2618754986b08941af4c33856e01a2606c39b10d92f461cd886a979726ac5e58bd1174625cc6068bfc97a32f2c5e8897f06da25da612c5f910dd2f464bd8bcb06d226ac6128bd1186625fa5e8c9871146266c4308369174625cc07a896d12d200845e84c3386e625da612cba312e621bc606c5f9181a264a5fdc7a110312f2e4d58bfb12f6009c0128bcb12fd2f46025814101ce2f444c74bfb97f630945d18973073630344364c2597f630944308ba312e60e6c07a896d12d200845f6898f01ce30ca612cba312e60e6c4378c0d8bfe30325fdc993174625cc1cd85f910da03d45fd8987114622844cd8c25134d2fee4c98ba312e60e6c2fc886f17f625fa619c04b02812fee3ab8027004625dc5fd89a718630bd41344bfb8eae009c0118bfb04c930be267873a985b1c2c4294c2b82c602fa5efc38910b52e8e5d189ab17be0e444bb4bdf97462f7a614c8e912c623e2613c3db075d308e1c7885a979f00a40128bce98270c841fc835491b70df442d48c180f6230446d4c0f87c20eba5ffc5850d912e8e5d180ff12fd2fc642887989747264c07a8ba317e2304c607898717fa17c44c785f5133600a401285b90c66192460c89ae97fb0da44364bf197e217d42f8899b131e2f44607898697a300a40128bd097e30da401480230bd22ff44374ba393262ffc5d185f5133617c44c78c23130e00a401285b9004e00943198649135e22341e9840f17e12e8e07a899317fe21a43ab85e9098600a40118ba2983f127c2724bff932603d40148025183e261c45188971142266c4d789a7184a17c45ff4c259316161401480230bd2130c27b4c1f932600940118c1f0bea30844cd4c23804a008c610c1cb0255307e4c980f5004a008c2f484c3131604ac0e5899b113e269c014802309f61da44bb4c1d82c60f4260dc7cb00d13066207888c982f1edc4204c158f96211a600c7cf1801304e4bd838512ed30463b7899e981f0e2c4bb4c0d97da263a605c2dd011d30263b88868980f0e644364c058ebe2172601c6a30bcd30063e8806897ff2f3c4c74bfd8eae130c5d147438fce1d0a478c96311e12fee3b8899f046225da5fcc025004604aa5fbc1b9089923ce4b288f297eb14843174bf3880a0f2a5f8c34112f52fbe1a9873297db00a40128be897d712fc0344be98b3216d25f3c3db10f52f96356851f0c612f8e25c85c297c31f540344bdf90b626aa5eec67511112f6e2fa8bd9914621a25ebc5f110dd2f562f8886c97a70e644354bd1912e26bc5e7c6490b712f36013802517970c3419e4bc98d5e17b25e3c5210c612e662fa8b98978b1f244234bc3882201a25e0c89710d92efe37e8bbd8fce1cea5ddc63910f52ee6266873a976f10ac22a4bb58bf621a2484c96112112ece187833c97630c3c5d7c027004a0cf25d6c76f10d12eae3df888a9753130c2e94ba787322284435493792c224da5d2c6fd109d2e8e27d898a9743166c4c74b9f881e122a5cec5f517371dc45ccc89f10d1244e4af8912972f0c3c1f08338972b0c341b6833c972715240344b91832219fc29f854d0f392e3e25f85bf06b61034205806896fb14fc5be4b8d8be2179a5c5c30d0676115c08f8360971324ec4b1892a970f1cc4397854b0f9a01a25c2c7310e5e152c2604b838ae20b840474b818e2a007a5bfc5d5149a03fc54d4b7d8a8222225bdc3bd0c552de613d83cc96eb041c0828b7496ef29340668a8296eb08d411b8b47968e002a5b9c0c10b652dc6108873296df0f2c5b6c1b90c552dae0b1862a96d303fc1b04b6784620d7a5b2c2230e652d8e333806896c310243e34b5f864e0ca400f4b5d8f321e7c15d854100d12d6e46a88b780aa22dc4644b598fb61cf25abc8b3018e2d56458800a96a71c5c290879c96a3002c02a88b112c6231a5a7c96311612d3649d8963127d1f1e3e387c500d12d2e19083f907952d261f58878968f01ec45a896511a92d1646a807a9687128c250879696831d6442c4b3f843e0c941a5801f167b12f42e34b3b81ce171a59cc37710b52cde3ac8856966b0e0c5484b3196622a44599c38d14b52cc61bd837714bd2cbe5968a91070629d2596c37106ee29e2595c02d016a06040b2807d00d1) (ReplayFast.packedGroup 6 0x28c46d1ca151b431d9442b4d9d8d1634da6a1c32510a53426040805b003a0804291879c89e313c43f98a291a8633963e480a1013e224c630c773108d13c63e4838f1442028404f809d0136015c02d863309e21c243b6872d108e224c44d8899146a2844512867b0d16170436281cb1a1227f2278c07f0102202a1c7cd0109e21aec371838f143a31842fb8d1f14690e3e1c78a3509e218044fe8a210b421a5c68d4b9f813e02741cc8b9e871f288434b838e978b212c1af4b7586c22dd41af48d791ae01ea1c7c38f10b51e363b6872c871f13c45108633071e19b450c8a150b4216c42e984ed10ad0e3e1b484f10dc6015c02d863314721a042fe8d6b13fa0e3c50844f19442027404d805700b6289433d867f19ca1e345e2813b06d217fc51a85f3143a285431985a10d0e174c42f84f10d852f1651286331b3a28d42f88a15143a16843438d9b178a367e6408a28978b224c050809f0ee22f126cdc6871b3536764fe8a250c661a2c50a8bdf140a027c04e8d290d8a28c40e58a111136103c2458369184733ec500478d81ea1e3434585f318451e3634580f50f1a308e50e85a10ba91e364fe86330be2285451a878d1846226c6cdcd2914611e3651a807d13721e346cccc7910a536563e488428f1b27f407a807d1372282408a8d6f003202e43c68d95141a365e21c8cd49b2b21441e583ff18451e36428807f00fa0164226844f07fe0f3c445878d051d364e03e89b901ce038408a4d918e1228a26c7c7a310ed363600d816319c1362e07a83609b1314845a983c70c61360e3968747095535e604e809b073617fc6b64d718b4233e26aac23106c52d3e0058b4f11f134066aa8d01010201f435b86590d7135566808d791aaa35c45ea8a349aab35e46aa8a391a0218cc1b48d831b1228d26b4c0a1013e35a26c4c0a1013e216443b87570f42211c6ae8a309b0728242f888690eae360c2f484c30ee61dbc5188a291402361e3ef8d8584621d026c1c5f110d20da450480f50eae1dcc3b78a31145228043ef823106c63606425873c9aff01f44dc812f016604526bccd551a0218cc040807d0da21ad431086231ae228d42f88d789afb16146bdc7df102935e651c8d75114228c46bc8863073211a423a8a0510f621dc1f087a10f46283451683cb0e1634843974d79947221bc43b8a31010201fc3d087a3145a1dbc3858d7790121e5a6bac07f00fa2844226887b07a60fac1ed8a05141a35ce19083ca9ae33404504885b1adf027404d836906e20df450289fd0be635b607381449ad7027c04e8d17091535a64238d678f4221da6b2ca0d1ac70f8443d4d618ece21626afc8591abb1d9c5004d5b8e3e0d526acc8a11aaf34d45084d559a02020403e86630cda1ad26a9c7db1aa31bf439d4d4f861a0ce26a6c0f50bd1352e070835a9a930e8407383a49a4f129c2724d019a4e340469e8a308f231e441e84d478eae215c3b98a349a8b17e46064d43946a215c3b08a009a83028404f88451102210269fc0a1013e224c3b888449a7b028404f8d3d146a224c3b98bc49a7b215c42d87570142027c3e488471136284469dc377141134066808a250d0a18cc69b4d398ede202269bcd29142934d60e586c49a670844697c0cd067934ae118873c9a5316143614d019a02286431986cd0da21a8c5108d29146a21b44348bad145234bc6958a049a630c344274d2b940228241b4859b061a08c46548a11073a34aa697c369181a301c50489fd1422280450a80451a2134b617a84549a5334a45028c8b141134ae64289fc9a531b446938a0910b6027c04e836906ee2e7c5084d279a02016c02b86830d461a02680c08100fa1adc3668d009a4b05cc3624d23895a16c2690c05912e2080c1114d1d84622802689c59919012e064dc89710e262e02680ca19143a344c51a8d010c66347468fc9fd10b60e445004d1d813a026c09e80c119d9344e040807d1a261b4435b4d139a2621b268dccf91411345e1e9887a9a27340450e8a190d0a18cc04e809b1a2627f409e80c11a2d34661188ca89a2f28646768a1c9a27344c6438a049a2b133c50a4d138b320e6c5048cf913f934463ab876f0ee628a45188d0f8462343617a82669a17020403e86b69a13329c0a24d0194321a146804d07872233ea682ca011a071dac50a4d0181ea33fe50e8cfd8b32175267dc76b10b933e607f85d499ef0bd440b4cf58b3216c2679c3bd02c933c61e9888e99df1a443614ced8b3216ca675c6350b65339602d805719c933a632e888c99cf166c2d94bff83962ffa672c5bd0cf5338e29286289847308c5084ce18a4a18c266fc5250c5d3376405884499b7133c5de4cd98b3219242d94cd7902a161450a4cd5862a0d82669c585103933462128439090e0ffc5064ccf8eae215a666c35f048e1152665c5a31165332607f8cc7884e0d82662ca251987192443b4cc19132224265fc633095a172265ec7a1111d32ee0e58cb98856115a65bc59d0b3e2d4265ac323064a007a659c9b512da024406280cb16a132c60e58128995f0c544274cad81fe04a2655c30d195310bc1af4ca786d2216a45ac965116932962c28ca38fba20525adcb5b00f532861b4885e993f161440a4c9d861a0d8264dc85714693266064833a97d303345f44c978fce28b264ac7e70e79324e0e586c899230f5422b4c8f8706)) (q (ReplayFast.packedGroup 6 0x28e43488d591ad113c66cc8a310c660e3c3ca8b5f1a6e19645128773145228542678a390142027c04e809b00fe02043488d67108e2104450880b14221c2c39685c10bb21b1407a81cb09e1368e17a881c9b3334dc50a8795071e196451286331a7934de51c879516be28a468080a1013a015c02d863314321a0c2cc8d370dee18044fe8a15099e3664518875b0fbe1cec37f87010b6216cc43b84b30f5e32ca6ccc0a1013e01fc04087731b27211c42287b7101534de451889f142228c43198da2996b25c44dc8cb4975316646914b5f97521dbc60b8a3116be28943ca86331a6d305e050809f0fe6305a5afc7951a022ea41c7865d1472196450c85990ede1c443198b5f0dc6228c4378a1110ee31fc3d08a0516561cba5afc0a1013a1bdc30089fd10d616cc2d880cd095a2d7c5024d3f878e214a69ec6911a512ea63b78ba90f2a015c02d86331a7a28e44348d93113e2284512868314221a4463f8a051af234fa6c9ca2d175234f451c8a310f46359631988769a7b1e541c786330cba28944348893146234de3488d3697531c243b78ba90f2a015c02d86331a7a1b8c51286830bfe27f46b288a114221a4469a4d3d975234f46b2c05b00b22ea43eb807f0102201c3a687950b9a26e404084e3093e1cb269eca390c6637225d4cce50f2a0e3c3318a190ede166432e8a2500fe0204403869117521d325afc73116570d1442947959a0201f44dc8a1d1a0a28d459585f90f2a17b45af8d989a4f1f6c3c04b5f943a34046828a35071e1e54595870b16bd2e060e5845696bf17b42fc807d1372020402d8dc302291e564dc80810f2a129c38484e48f2b130c3ca838f143a340403f8971137202044298b810c6236f41e38b5f09be28a4693879f16a61ee44044d278f2a28545168d3d0fce1bf46d68a3097030e3c3ca866300fe01644b889b90102016c252852509822e043df8daa970326e404084a509ca016c29287470f121cb2595cd01071e28746828a350f2a179426185e70cc6027404d807f00fa016402b89711372016c5048b81142211342178d27110a224c5188d6510de1d5c59588530df61d146e0873b14512cae05d8c79028a03c419083231656007c25286309acb282407a836906c228241868315140a28341cd8db09a4f2824680838f143a341451a87950bce17945c08a11085e21b4434876f06d2282407a807d1372349c08a839b193a2812693c9b90102006c2724b8180fa26e4040805b112e21b41ce811518f230b46e147958f2a341451a8a1d00ae016c2f885f50d051e5651c86331b52364c50287951aca18cc1c78d01143a179c2f2809f013a25c44dc8b5f094a127c31885c7077a0f0c6bf848118fe28423cac38f1a0228742f38d930bca26e40408795021e214c5c08d269b9f228460447959412281418685e701ea01f44dc89fd022a0dbc05c83610102016c3ca4d93871e36a432c8a251a0a28d46808a1d0bce01f44dc8d791b2627f408a8c790b8e179c05c8a090102016c6e78795884a10e43ca8a0c9b9f179c05c8a391b9e37446e9c8a1180d3746504807f00fa020402d8a11089a072c1ba8795141a0f6c22b47959b1a0f4442987950c61373e5188dcf06d20e645088a0103960bd422d4dcf90de1ca41ac4da99a02341451a8a390142027402b805b0c6636a43414dcd8ee621ba682cd0510ad372e3b58a009b9321dc050809f0f421db44234dc78dfa1f9c6954dc581c20d5a6d5c8530f2e1e64290820b1b55370e00d80b919c137063ef87dd14521c445164dbf88720d826dec07d00ae36ee05e81649b730e2442f4db78036137c08a85ec9b6b01145004db392e226e465a88529b6301f44dc811518f202e41e54daf83961b2a6aec32b10a534fe69a89fc99a333445044c978142027c3ec88431a7e1ee464b8a2899a3027c04e8cd09a130bd422e4c2385ea334a278c13d13f90e3e1c784f100ae016c33f86811472342468086331b5e3404050809d0dee285451a8d5d114a284469d8c229adf359c3974d5d946a28c46ae8a091ade21626d7c0a1013a36a637b889f114636a45084dad8eb61cea6d4ca311b472f9c5068c7f1b1e28145168d95864230b26bac76f0e9d342668080a1071e027402b805b09e219fc37b8d091422350645288a31462368c51a4d09943a288434b85a109e228e43198619028e11446ba44f189e22cfc51a8d091b2a28c46a0889b0eae28045088da5871a217a6cec5a11901365650a8b3f1b4228d2684c4f1071e288468080a1013a18cc37b8a251a1236745184d1d8d1634a2684c0a1013e365259fc4f119ca28c46848a2d167e1dbc51486fd0fb61dbc5148d1d1411366e17a881a967f13c46728a31071e2884680805900ae25c44dc805b0c6621a44408895144a19ec6cd8da50e121d3c397885304122cfc1114da5937202045148c1f0bca369450e4d9b90d222545128ce51372020439687090e1a285427285e51b3628726d3c75b185d34763ab8d1d0e7936962568a150eb6133c2c284f49a1301fc02c89710102016c3df870b0f321e5c291801d09420a345b288058642214a278c38f00fe016402b89711372020402d84f1100a369451a8da71b5220243b7872d0e5e21a468488950cf612f429188530f3a36ae5af828c9b5301fc04088069b4f01fc04087bf100d201603f80810e161c244024da589e2) (ReplayFast.packedGroup 6 0x1e624fcc02f005a0d724fac04300821d522e8c5d106c527c642985c50616030419d8a7493db1ccc4eac20113a927a61b4839b14a62a840e58c429393272443b49e5884e0dcc22a49e18a4212aa4eec797055e1e7a4ecc1cb071611724eac2ab0445274618a8427139b0dcc5b349c9956218e455749c5913a31ba4e0c71318cd007e4d4801e937b26544e449b9932227124dbc989138126c64c089bc92e326c44dc4969933a26da4b2c9ad12d1258e4d2896492c326344b1495f92fa25824abc97512bd254e4d0895692a325e44a9494f930a25424a6c999129d250e4b8894c925325bc4a1403d805600f2019c96b0065023e0108928809700ac02540478126011a024c0930091011e01a8046809300d40244017802e023a00ac015011d004e009808e803f27c400f49c993ba007a4e2c9d9003d27064e8801e937b272400f49b993f2007a4dbc9e5003d25a64fa801e92cb27b400f496393aa007a4b0c9c5003d257e4de801e92af27a400f49539382007a4a8c9cd003d253e4f0801e929b26e400f4943936e007a042c085003d020e041801e8087010c00f40418082007a01ec03d003d00ce019801e925325a400f4087810e007a01fc03f003d01564948054801724a4005492592522492462c9291189239e49488e6917b253445e4921929a250a472c94d11c901ee4af807a917f257c45f48bb92be22ea46cc96111b122e64b088b8923b2584490490392c2240a476c96111d923864b088e0923725944ab490f92ca243a480c9651201237e4b288de8e0f258c383431f92c60c7a486c9631219241e4b1890691d3258c4744707929e1c1a46cc9510e0d23464a98706863f246c18f48cd923a0c7a03dc8d900f5015646880549197232c02a48bf919a0152005c8bf001522f645e800a917722ec00548b99172002a3acc7590ebe2b725c7c031171d2e2e1b78b8a9b071c4c6c14d1186e63442633c01718cd399642d8b129bc7010c6f14db7802e36da62cc89b18b122c601388b09c831c2c72047438dfa1d0a5f9c32117e531d638a8c7498e322746384bcd86e22f32085c03702150be604b82f8839b02540e641d1812a07420e7c095039d034e01280d281ab009406a42f7812e0bda10cc0270431085e0138216821300dc0844239807208e211dc0390475135e01d84d689b300ec26c44b5805212d225bc029096d161e04c8586808f008c023458981321622024c0230091034601280d09cc7225c7064e618732304a5cfc897173d36f60508dbc982f1db460b4c1f8086307a634c03118d131e601f8c788b2b02842ca44e38086138a273c04309cd13a602184e889cb010c272404b807a012a2cbc0a10b2d164605085908b2702842c940eb805a03aa077c02d01dd03b601680ec81e300b40784305813e0c12181c09f06050c1e04f83068613027c18441e3813a078a0f4c09d03d107ae04e81ea83cb02740f24b8380862e0a08ac03f0229046601f8118822f00fc08b42458082091211fc041047d046e01f811a898300c426040f3805a03ca0f3c09d03cd090e0208242848301041204223805e088a6fdc09d1bf5382e0168e0a9ab314f46ac48b18dfe1c0400582171162258c47f4e5f83960e0422b4e5d83221a0c72dc0670845396628f879c9caf34a45684e5589c21d52729c6f50dde07843034e518f72222a2b3c83f0ace211a727c51f0e221ff43cb4e4d99f2291a725c36f16d1392624f87509c8f089426187509c8b1e2c3974e438f1e18ba715c69715c923560bf8484919338bc3f5807b11aa25944648e2b0f561ea402a4e418f821e5c29e872c9c7f06cc1e54e3d8f761ef40344e3b8f8e222a71cc2830791234e469807a9c6f0abc1474e358a921cca719c4cf1aa138c627e84ff091e12da717c64f1c5b0fcc43d4e2b90f221dc1f983f10c9a0152064c0c907e60cea714c17b0675389e10083c8919f01544a688ce9c4b1a5c2d085d29c471e8c43c4e218c722b9270fc6eb108d387641f85471089386e18680ff06de0d8a70cc6391b1d385e172881a9c2b077c24348b5916a002a5f8cbf1079124be4b0892e858b0b14161835e9c270a241e44e1181820cea707c84d19f124b64a08965125938361ff888a9c1702d40c080f09c13082410383c89c0f18e443b4e0581fe291a701c2350e021cf2700c5410fad37fe14583c89bfb1e8c5754dfb834e05fc0f24df987a621e26fbc5a115c937d61e883c903062d726f9c3f90901306e3e68c1a9267258c4994df1862a10e41d74def8cc622346f6c62b0c520aec0c18b7d00d111260da81b91719111e2248089088d37ae3af88569bd303fc2eb4de790961cea6f2ca6916222ac45dbc2f5176d378e27185630ae221026f0c6770cea01a26efc6710ce601a26eec68f0d92376e2aa85d29bb3019403384189baf16143ed875b1bab1e8c40a4dd186b20d540c680ec9b932ad41ed8ac8970b2e146e0c0310e6136f62a385909b630c54213835e981701046054dad805a00c42e34dab8ee61cd26d4c889108e064415984189b330c3c1868a8e9ad717c42e24d69803600746ae48d392c6234a6acc4a10a49355e016818d180134de01680310b912d7e187833889e30e3c278866314321e5432e8a2516be28a43488d13142913c66cc8a31071e34dc32c8a2514721e5431984f10bfe27f46ac886710c21a446b58d569ab3))) (q (q (ReplayFast.packedGroup 6 0x320456b4ef18b420c3c42a8ef10ba617545e58f4699d703346754f478b4200ec2678ad11e8b18d4767884e9de31dbc3b98ae91e622c6431a8d2880173acc778800b16162bfc2d08f3f154a33e443485ff14ad3d0e21c836d1e8308c47574f3f8ede2c7479dcc8115c1002e759800b14b22a0c5408a7f0b423cec53c842b0ba6175479e8a03138625ec434886b0bfe0da451e8a7b039603f426586c508b6115c31d8637053e0ba45ad4f3d8ede2a142678a7a9e7729d467c8f399dc228f25bfcc8114f5002e75983a7061e002c5348b0115ea16845bf8ac507aa0dfc4278b5f0df637941088f378f923cd63b9872e96ff3b845bf4f3385ea0dfc22a4f318ede2b62795c39d10e1002e759800b14ca2bcc7958ac108560dfc1ea8e5f08aa292417a85ff15f63cbe3b988689e57276c50d8a1d132626541878ed715f23cac2d485a71e5e2bdc384876f10d63b8454b8369149210e41b0835f15a636fe07d8225045236fa797c30f152e10e4796c36d16cd3cae4ed8a1b13262e944278af70df61c0c382876f10d63b841b48a4915a62a5c791c43906c20d7c07d80f7044a36fe11688b90e9e1d4446b87d9098614242bc855e80170c3c2d5800b14ce36fc5618f2188560dfc77bc3d506760ebc72f845702d6029c0cb815101a6238447a4dbf9442266476b8b051dee21247908b030ede21ac7708369153239b46df4f2194ce1f9c790873b0ec62b52790c4cf15a93bde2ea8ee11cd9002e18785ab0b42002c4bb89bf1dee297c21583d5109e174c2ea83ad075e397c24d81fb029605240a688b31176237447780d302120dac19d4ef79dc228ec775ccf914b5002e2d0830f0b56002c215837f07aa213c5af833b0ba617541d78e5f004e084c052803b09360524775400b9dee1bec79086fd0e061c14791876f1b8221a443585ff00161f24672872d097e16ec4488bc3073d3c962b884e280171ddc2d085d30ede168442a85ab0076130c78e875105be201c2a885d51db22f2c792800b1e53294c793ccf915413c9608280f9147d3c8e77b86fd0df626845148ac71e462c643e487730e5a12fc4348bc30b762242791c6fd0b4216ac3ee85d30baa2b6437e899f13ce289c38287030b421da42c284cb102a002c3bc814d0c3d3c862d08f251e421f243b9872d1e4630242dd88889e473c7c6408f229e4b168442a85d30baa3b6401d84c317963c8c3b485850996133c69486c91e3e18ec31b81991e3a1f6440d82eb05e22d6a791cabd15b6263450a8ed69e432c7c5658a3113523b5a78fc9a114522b1c76b8b169e3b1c243b7874c9de33c1c7788f1b94b23c6678a8a8a9e2f1d9c42b4f1594f63b763b588568017002c459893911ba1364694863b0c6e3b7410a88c69de33bc457e8eef14c93bc67788eb914e13c365378eff8eca2982778ceb31dfe3bc477d8eef061e16ac4d589f31e1a10ac1bf83d51cbe0cec1d783ad16be11540a4814d03e2085417480d311ba3c3e48688b30e0609e2786c8490df62b3477a86fd16362b3477a830f0ba617542618f131e1a3c3c2618b1b0ea20894551836d06bd3c3e3ab876d164a2b7c2c286c9103606641758f0e9e2710e45514f11897a12aa787ca3313e626ac3ab876d164a2b7c6948585099618ec31b8815168a1e9c45b4f0d8fb21f743a6876d16493c2e384872c9e130bac40d4f07951a3c165948f039dde29ca780cafd14ca3bbc53f4eff9dee3bf65338efb9dde2c2277cc43d08762d6a77bc30f0b42213a77ac9ad146a3b5c5904ef394d23bc65898eef870e216a776c11f0d893bae06988bb11c53ba63b8886a9dcf05345a84ee586d20cea771c8eb02113b862ff8ec89dbf23844654edd861e18ec31b88c707ba0cfc5af80a5070a034a76dc58509f93b6604c80950d913b5e76286770cea3b563e38bc311153b4e5108017002600544a64ed18ba63b3e49986c29d9b12d400589309267126c2aa85b30b62031c275852f12653b2e187884e9d930e744364ec7833202b40b5814e9d8b222444684130f8d24ce25a892b126622cc38084d89d8713ac3614c29833205240a681cd18520422760c1cd1d7f22fc47e4ebd91e62d1275dcb2f10b53ae642d8eb79d6e0dec1c38a749d6f296475ac37114b53ace7588b010d2e2bd2758c68b0d222bca757c31506bd3ab6589863916113aae74b84a70bd137d61458df49d53160c2be8b5a9d4f03a420683569d4b03fc2ec437d86fa296c1c88a3e86fb0df41bd8a3a9d47306c03484bf0e653a8616d82df041d3a7e11e87549d3b0a2c71e87989d3738f43cb4e99811a15ac3cf89dd05193a5e021803f0bd13a565298a4f1bae2912749c1b7023116562b2859496ff2dfc57a4c958dfa3252748c08b0ade04542f44e8f885610e45484e8d836605926e0c02f1b813a2e2c2804509f93a2635885730d6a02240db88090e8e17a2743c57310123a1604486b69d0700bc01683589d031c64359c32310a51ac6359808b0d6139fe04380830d6d39f6412882f0f2d39ee38b88529cf306dc08d4e778e261d3273ac09b009539ce2e385c50a9219fc0c5804b028939c67388a5b06ea28ea738c38b06e628fa737c9ad146a01a2736ca4b01fe2a62735caf30c722bd2637c7170e32007a4e4c9c918de21da734ce670cfe170a733c5c7031e170a637c87907c22a0c31c8a8098cf0c1415a8c438552) (ReplayFast.packedGroup 6 0x2ebc0a4814d0426085404a82f505d209e448a891111ca233c06986370b36185c427849d117227ac4f787731e9916a67bc8f7b0bf216a41b4838510d6291c52287730c6a2d3e6948a528b530c3c7b78baf0b52166c31a884f0c3232143628705029205340a589bb169e07322d4c30f175e3b647b789d7148e2b442d4884f174a1bec3828ae90ede3c8c54a45a993ae3b6418785a91ed22ba4384876f152a10e41b08dbf1d5d3dee187886910da3dec2cd8635174a32147be839d0ede293a7bec76f158d3dee3b78ae91e862a527bcc30f08560f541bf8e5f075a11545af8baf012e096c17a8247192a3de42fc8a471376166c31a8b4c9ef321a43b787731631395e3198e5715d93dde5318a670b3618d43458f7714e216c442b86c309e629827bbca6714c618d42cd8f7714be3dec436839d1ef13dee2fc8f798b66033451d4f778d1626fc4bb830f0b9a10ac1ea884f075e0eb430b8e5f029a052c0fd849d147622d42fc88eb10da042c1b4836114b53dd67b7884f1ee716a445c4f639ec621627b8ceb710b13d962f888689e2b289c4f38b5a996301146584c6d8182171a460c8c118da3c5277dc72f1eca2b12636cc6d11821a2c5338efb15013dbe3818f6d8b4e213a0fec30f0dfa213c2d485a71ed61cf43f488d7117209d410981fc9ed708bc1158b469ecb08446474c6d918231b478aca6916262a0c1c388590ed62b5a636c8c1001631b47834f018ec22162636cc6d1e353bd678a8a5898db31b47b28a7116123bd4566842b07aa3c041bf845504b62d7a77aca3313e626ac1878ef5174a2b7c7b4c5a70b521bf43f3830f0ec6325439d822f0456133445c8b3f1166235c21e83af07be0f744638f678c6e15fa7b2c8571eb71d843af8a609eb30e0c42c4f0187aa10ac4d68a3514e23b3c1bf8b2108aa2d7c1238c948aff15fc3614c6d98da3c042158f590e1231041ea8a711eb60dfc3e48b5f04221cba7acc3d5163629ac7ac8383191e3d8e12d84549e0331b47b187091b823ae451a8a7115be2b3477a8f65164a1f743b48585102a1b0c3d086331e021cb27b2c7091b821f2461e872d1eba12fc4238bc3060237844484f6396363bbc5354f618e621cb47afc2b904453d7663b859098db1d5c636842b07aa3d643b688571eb729c47998b249eb32c6c5358f53870e2162636c75718da215c77a8acc87230e442e24c6d98da36b43ab8f530eda215c51a8adf159a2c942c287dd0d86205431987a11e97170c780c891097e2f0a636c7570be631b421583d510ae397c52a4c6d8eae31b47a9876d1e963c0442b8a709e0316ac42b8ed91356295456f8b25008a16143ee86c31e02205431d863712621e9c02a4f5787ba3d5610a83389ea71d5c78fc85716353c0636186371c6131b63ab8f1f0e1231b442b8b2098db1efc6368889071e37842dd802f0e65230600585f110d21dbc4608a8d14e6354658e8f43154923062f888690ede1dcc3ab8dad11821a142f284c31e021a2c5128b11161a3b3c3ef8d51161d3c065108b0716061f7c7678d5116093b3e3df8c6d1bc22222460c5f110d21dbc3b987571b5a230452c8a83140a2a245428a7b0fbe161440d82f514f23b5c5438dc714e92cfe2d485a702962d1a460c30f0be221a43b7877310da36b47678633167e378414a8c6d1e021b0c4608b070b0a2b52780ca6912732c347a18a9a91830da41878baf0ee61d5c2f885cd1db21b0c7688f01109216a42d38f4f0fce325439d84c30bd203d446083611526161455048c18aaa00e421e843b11822d1449c88b509ae08ac2c28a6e9e9f2c7c2c28ada98db1f54385888b056e0ab439987990f3a12f42b68c6c9e03213c30b8619174a1bfc29485530292143c20e88c69da31dbc3b98f310b0a2c62767c5f110da0da44348d6b0723170c060872506760f4c448400b9d66002c1c88af116162c5454689f7135e2bfc31a8c29861e239e2cc8ed1109d0e464738f0111ce3acc7678a7d14b22a0c5458a810b3218d42ea885b0c321b141c8837b071a30a2767ceb311ce3bf4779830f0b42213c2e9803b1e9e216c1c38a6312ee3b3a7a7c03b15de26ac7674f4b90ae2c22767c6351d9d3bc638587bf0f2e22244458b7d1e9536765a683ac91cf3acc4738ae314ca264c50d89db15e629fc57a859b061e18d46ce8f4d15f22e9457b884f0b6616c43818705169a185c30c86c5019e033406384ad117622cc28187790296316c47e88c7042207341ee82ef054d36763b98afb1a522b4a473ceb31de23d346ce8a8714fa2a0c54085990c6a16cc2d885d30baa185c30c86c30d8a02942478503029213ac08f84b501a2239c4984d9d861e3d347598f4f0b42367457389e31336288c5878ba5161a1c244358369109e174c2ea87030e0a130c3a882251ea6293406680f919da0cec45986410c7a0f744634f5386d20e747a8ca9b1d1e3aba7a7c30f15ca299c5828599174a2c0c4358369199a292c06685b5067a3cf6256821118b533361b4830f073a2a645618e8f07aa33345af4d9d861e3d3475985a11e7a2e946ce8ada9e9b1c2c3df888911161cb42a48f4b832219ea79eceb30b4221542e985d509862f2c79e87091e3a1d4416f8f49847e3d1600e81ff17093cf601d830f1e8a2ba2778cef114fa3cf47a3c5990ba53bc63b78ef115ca2b546898b029de31dbc2d08ef1161a)) (q (ReplayFast.packedGroup 6 0xebc7e08fc29f8b084c199807100d62ef47d4830f175e28447e28fb70f7e1f244468ac915960f4c7d6833b075e031c0cb88b91196191c2c186c69f8b0ccc187888b07a62a441d78fc1833a0d82668c0531f520c3c7e084391d1e33447e38b5f07a622347e2888a9f8f2ebc1098fc31db23f1444683d306763ef462b80c70c8e16bc4b588c7109e1efc459870313493f163198fbc9f87222c444841113022d8a7e0c60d00a60bbc7d4830f175e3f041e98b5f06760ebc10980c7019a054447a88f711e223e40e68fc31f8a26d427888b911123eb43df8a2c9f8b315c10982111f520c3c5d7803112d625bc45c88bf0b3a191c4278fbd0df61cca7e1ca0f117e191c3624fc18c1a014c177888d111618cc2788fbd1f6d3efe4c08c569f7b315c3e489a91f7734a44c64fb9902e20541758ea89f6f26247dac7d516c50bbe7d4830f175e10ac1ea845516be0cec1d783ad05d20bbc1238213018e054475788f511ee244c13c8fad138e22e27d9c77310d53eb62ce8fab8e06213a029ca0112f2014c3488a651f5a0da443685f914760e047d54fb18e320a043cc4fad92f2280430680530d2a1a146f68b63052a3eb27d7c3d5085618345af83331f5e3e8a029ca0112f2014c21e8fb11f560da418783d507020ebc51d819d10da17e467e8a649f63014c21e897914023eac199c3d50386115a029c97914022154187860d0666014c14a83dd16c622247d78b5f067e031c0668fb104de1efc5364fb187660eb40a88439085623d448e83949f5f0f744bc8a01061e0a5c1d68c570856297a7d6cfa31f553e9607f8a3a9f473ea4187842b07aa0ebc1d68b5f0676029c7d1433392f22804199864b066a297c62c8a6f1dc734a45304ed58b32213a19ac1c90d890cce4bc8a010c1a0ccc7d5897713fe0c3c21583d5075e0cfc053815111ee22fc72b8a6086673e941b4897713fe0c3c19a83331daa297c215838106d60ebc51d886d0bf229942cc8ced0baa32dc0568ee29f4b25e45008fa91f4a2d7c1ea8fab98ae297a7d4c30f07be3e9e067833a9f4b0c3c3068ed514be10ac1ea833b075e0eb40638fa383e2054447a8fa19206085a76ac9791402315a75ec30f08560f541d783ad06761154053815105823af22d4c00b0b523b547824f9f835a121a7cec017002601027cdc7830a5a1e1a7afc7310e5a07fc7af4f9991e6243c13c83b3014e0542790c7090f6e3c827cbc70b0f861cca7cac04509fd3e3e3848f218eda1cba76acf211da93e360e686c69e43198c69b8f211f1e0e1c1bf8f8c9f271efc6ac4f9190b62b327c7c6631a6e183477b885b1f1b2b347c5ca3518ad3c86331888d111234dc1d38a0114e237b442d8b2f1183104c5e18b7d0a9618bc46085c88b53002c30685a914e63c847c4c36d15493e1e59387df16393c86578830f1e422bfc77b8acf154a10e41b08ee101fe295a77bc30f08563bda790cf651aa31dbc6a8465780aa252432b45a98b523b5676a8a629bdb22346f688889dab264450c830f0c1a315c7908abe9a173b1433386691da916a61878663111a37bc2d48d0a9bdf198c4468889057634dc6f787bf0fa601a40c1818d0c5e17247c2c56b1ab1342e331888d11120aec1e983a700ae342c20c8f198c563344772c147075d230605a8e8c8b530f4c2f88d6b10da0304772400b9182002c52c8a8d0b523c627c1c76b14f516a653e8a83150218d42cd868b0b523d3618a8a748b53213c2d886fb095a3d3439687c90b513d363b985a994f634a4544400b8b52002c77949398fe61d32005c8c10b522b9c580859b14d2002c7a689389f0317e4434886d0ede0e745868f7f958a274454d4f7b84e60ed27a6c369070a21b42fc8a4c92732c54534830f1272293406685b30c663d327bbc76f0ee63d5e58687df162124e62fc88690ede24e27a6c33b1de30f4c4464ccd8c6a26662cd8c848b5323040058f77133216a265bc64b0c8e22da5dec30f1ead26667778f768b5316a45788b0b165218d42cd8c8514ae17e4434886d1ed21dcc1b4842b07aa115417a8b268f67084c10a8cb68b530c3c1d385a915de26ac4f98a331612166c31a868b109e186430b86fb029205340a5850105ce2c8477887bf111622243ce8191055a0b6c33d828d0a92080439942e7893a2d3438285030a121de445a88b3118e2d141ee821505ce0a9a2d4c30f0b521a2c34a869315ca277c50f8999144233343ab876f0ee62ef45818b0715aa2c143ef8585102a206c3df82a105ea0bac4458ac311a62f0c4aa85270f65333650f89df132e0c3c434886b0bf20da45258ad5019a0cf419d8c51042608541ef86bf190a16e47bc84b3118d2ef650f89df132e1d5c3b78b0315aa1bf45de8c95109e13242cf8f6a8b5316a45728ccd160a3d343df877311122c1c56a86331a51333650f89df132e0c3c66685f914962b541c280cd067a0cec1088213042a0f7c72b88c71ef22e942da8b03095a1dbc62d4f798b3a167c4594e578c8e15fa666c30f10d221b43ab876f0ee633345818b0715aa292c5d285851a5201142d684fe9b7f17e476445a98b5236fc72b859b0c6a32147b485f90d86294452285851e9a1dcc5294f6990d221b4791839d147e1dbc7a18a4e9e473df47a18a909caf28644c88abf15d63d3476287731cad36fe187842b07aa0dfc72f83af16be0cec22b83ad08aa) (ReplayFast.packedGroup 6 0x3f9c1d74edf942e263c18783e120321a445de833b1ac638bc80a864d1dbe034a80cca470c1a2b8c6df8ef7157d40367778aeea00310e48008a5a8aff19342bf50019de6002c800900d202610e41c28e8f1dc228fa80bc0c1067d405605285a50ba9404e21c8a94a02323ac47d8b45039a1b246ee85550b4a04242ec500f8fce2c6a806c00b1de640041c38f12a017085419f500991f62d140e685790d9140068008ffaa00f03046b550018872281c21c860d2002271c1f0830f0676030c06480c1177a2d7c5d7843b087210f46b188790c9a3f9c7fb83b3175e032432688c711a61a4c486863304262e8c13c884f11921df42d184990abe15e4802cad11ad62a5a800c60d2001400e2f885ff149140061f08b5f04260c3c19d8bbd175e10ec21e8d631c5e21e43268fe7118e22fc48688e301a602ac42783b317471dec13c4023804a008c5d181268a7714ec2c84fff939e275c77089ba9ff7358c71786330c9a3fea7fec5c515dd3fee7fc830f175e2ef445f88e307c20cec06088b7087610f442d8aef13e62d1434985c50b9212b456f85791ff6030c0228ff7098a13da7fdcaef01a6295405580a50be6175457e4ff990b628ca7fbcb5f177a3fd61098b509fdf169405685d49fdb12f42e14fe7861e2ef419d88bf014e23dc0a84f81839a3772779c30f00160f847f38bb31336288c5348ef31fde01d47f6830f07c23fd419d8d63075e03342d7819d149a17547c08af49feb0c3c1f08ff383420eba7f7ca690c1a3fbc7f8c36d15353fbe511899b1fd53fb61bf8385158a29346df8af50b32213c6b18879075a1944329877b03f60a6c467891504f13fae18783e11f522ef46b183af0ca23fa447888c69fd30c3c7d4833b018e05427f3c00b08722ecc54d4fe58d3a17527f1c4cb1e6d3f863d78fd785e2205a79bc69d0ba536a66df8a96976719246b1405391a62ecc5a2400b8016014c6d448c18cc6222444688c11bd936a65468a591e6e2a2c7eb8da89fbf2a243ef8a849fbb2a1c3ee8a889fb7032c0954da9940a25f41d38c5714f236a41b98a749b5328144be8c571f6a37641e98a7908aa0b9417a8a890f921dcc6d48fd98ace16427dac88d1f6a222a7ebca0512fa10ac62b8a789e6f2a34502897d18ae3aea5d9c8c7096222d22d4c69119f9014e0058053162a28942d48def15cd16a6534830f074e16a456283d506fe2ecc19d8b5f019a08445268f8115ea166442786fb1e6e37927b1c7090e162c343f38b0e976729a42d48ac506fe0f542158b131ec6323a2d4ca25133a315a177cb110fba2c3a029c00b0b52014c53982ef1766295a7eac42b00e12ece5ef8b29019a0e141878bb306753f1e65b8c850b3a167c45a4bb3819a0e141ef8bb31e7e3f1c5524fd38d223f462cc8cf89f8f3e2410889af146e27dc1878ae11f8e213c2da86fb1f9f12b43984fcd8e161cba7e5c7091e3a137c5c24fc78f66191c25985b89f131dbc7a08b1c9e7f10e45524bb3870a03345d94e5f840e0a32177ca731f1229cc3068e5f159e10ac19982ee9cbf216c594839d1b7e2bfc34885991e7e21aa029c5a900a6002a038c3d51cbd014e02980711f8e28044bc8a7118ae2cba7e3c07100a60e1c1bf8f8b15993ebe18788b7116a0f747d7407180a63f1c0384fc9828e18aa7e3c85b1f153f164b7809118ad3f0e24a884e9f1726b47c5407180a618347c880709f7b167c06385b28963167425885b09f5f02b41d74f99895a1cca7c8cf9104b72ef47d4830f175e10ac1ea833308aa0ebc1d68b5f06760ba412d81f1018e215c0a889f3192f23d447b88b912263eb413c40719f5e297a029c05300e20db41bf8a9100a60db45048fbe88231a44473407180a601c42088f99192e3ef27cccf9900e13ede38887989f330e9c7cc805308223edc7de4fc1931230043e388f29f6f2d7c1e983d51f6e22327dec88b07a62d7a7ccc05700b213c420c888c9e1f1f7c56348ed9efa1dcc3ef8aca8823009c187841111da10f434a8fc48823325c20886911e1d325e78c8c57192e1efc51887dd14593c663df87c9134a1f744d44f0f911210443198ebd8b32174c01d88e691db183417788ed0f7e1f24479cac90fba2b2a476c21115223c8c7a1872f0e122b1a038c05300e21a5447688f299a30e7451f48f3861e2ebc7d48bbd16be0f4c1ea888d111613c47db88f318ad23b60298215004e01c434886930d2a1a141878fa911da10444798c5709e222341e98f1891e71e844b5896f0f9226a462f8fb88823222c44483d3082213c419d8b63019a26546df897491db3ea410a8213004e0c3c30688ed087610ac4c48a11141e273c46b8b451bda3edc44583d30676031c7cc8fad117123b67d4860d11da23cc4c48a111f6e37b2479c3d508ae115404a82f51d7a1f244f748ed9f520854109830f0c1a0e9c445888907a613c4334833b075e0eb420c80c7019a054402f88f511ee23cc476891302160d84548821108ae115404a82f505d2091c12d8b4504f232544f389ef0e121dbc5c3407180a60c3c5d78bbd19a201c421e83331e1e2d7c19e83d3019a2234445863309e23edc4738c57132a25d42fc8f689e1f10f403a807100d62ef47d4830f175e084c7e28fc11f7a22341e9833b075e0eb406381970d8a191c2d788c71e1e213a7dec63309e23ef27e0c43d061e222c44483d309e2)))) (q (q (q (ReplayFast.packedGroup 6 0x3eba26cc5a10ba617545de8d25191e18dc45b88fb126a3afc26c858520761b2275fc0771f01323e36286c3033207342c18ebe9233002c7ea8acd11362c945388385177a32645848a33135631ac56f88e58b5601142c28f67119624bc71842f99e06311c5ef85ab00163bbc5338eff061e29bc44d8a5f165e10ac1ea8c8f075e0eb422a833b053a05240a682c105f2034c4728918988f3c1430685ab061e002c331907714e226ac4f98a3320f6295483e8acd11362c94551843906da0d841af80f5045a2b7c2c287691f722bf42f98c470b8a170c26180c1095a13e4125833c9f731da41b68bbd20fa041c6928fb920561f8c834507d86fe3bda822c5851a5205dc3644fb99f72411432bc5390cad349618783df1c52349419d507b801641dc51989f3135629c430685ab061e0e1464c8bbd1dee2b3444d8b25154610e41b0835f01f608b47548adf0d861da47ca85350cad41e621c8b68a0ef3bbc620885714be3c3644d8f0c8b0316043d28814a0eb0c3c19f80d3000e0534287861ea0e71da47ca4c37844a30da838c04509f53bfe77f8856a0df06cc317506d9d523e32835c1cd20d301ec47e506781ea049a832c49b0ba5418e0c080b501d541860c085c8a0bf1a2c584869115fa1a145518a5506da41762f99058a0b700ec01a8edb13a541663318d370b86171431586290182060405a8165094214f419d808b00fa0f4c29287c7111d38a61878e28a0af08c458c4efd8d163bf2828c7bf111d38a61ef8e28a057073475486c8921f2d1448782789e73130c27e4f1b87aa0eba760c7bf0e65326618783df1931399604c80950d95002e0058e6514b22a0c7608a7d20562a0431c8f391e3540ae732800b1d8229f450189c312f62a0c52c860d20563ce4326864f14ea0c5421c9055116e231c478890d20a20de41b08eaf01f603dc27b8229045a0ebc1da88b3168a21d413c87030fd6141c3c05051862a10e482a8a3d0bfe414282ac3e310f2414e14d83aca0a328f421c864f0c9a280c4bd88c711e221b418a8369073a0d8453c84f7184d3c263f28f08a09f10f421d8b44a09b15e4823c4cb09f93ce65f38f39208e29fc76f8a7520970c54824c37916d1411e2f88f6510da0da453a84391d5e08c43b78a849e733ce453c50458d8a1b0c0e685331d7d410e215903ea057399478d4ec194b240ac7608ef586f229d2760cef5151640ac5418649140625ec52c8a3d14ea0dcc53c887b10ee0f8c1f28dbf14fe1a442cc8cf50baa1b1429b81071d8140fe1ed8b80a0572a0c52c885b15163b7c3248a03138625ec43d887707c60f94815903f0d8a1b0c29988c714ea0c541b08eaf023e08a47bc85b2a08328140098017002a257a81fca8314b2216c545902b0c9221ec1f283e31dbe280c4e1897b0d2a1a4c53a831506c23abc07b8229045a014a815ca3d0c9221ec1f283e317ce21dc501897b205629fc348859919ea17543628537117e23f481dc199039940ae5f38dbf14f13b7e21c8a749ccb3b7c005902b1cca0db454d8e6506da3b7c005868f153138863248e209ccb3b7c0058e65205729a43478a669ccb3b7c005902b2072399481d8ae7061e0f845af8bbd0676084410980c1207b2c04511899b13c60c3c1f083a71392358c3d085390c6619144658d6b15ea168442786fb075e1cbc0a6876f11721bfc586503ba06e2c0281cc439153540de31f8d62a0573b7c00590370d1e216c584868f205616ac80641a5919624bc0d250378d1e10e454c50358eae1cba815cbb315ca1a3e31c8d6289ef06740568150834b06945a284cb09ee174c24984b689ef15e426584f6834b06943478b44a04f067c7f34ef3814e02ac1d9884f05922e8a76fcef30c1a002c76f8a6915ce409c819838706fe0e14589902b158940ce511899b20630c3c1f08d6310f214e45de902fa00205c41d7502795ce10ac5629027070e0e14589902b9dc22932813c42b158a2b9c511899b10b62c4c7708a4d20430c3c1f08d6310f214e45de80c92003195445f89469dbf3bcc187800b07c2400476f8a6313fe25dc81083691ac638bc43c83af075a193414d88cb11c2240c8138a71205640b651d836f14b540ae2ff886ca04f0e248135029802a2542813c29b2046034c19f81f1042d408e00280a7042e0cfa810c97713fe0c3c1f08e2f16be358c1d6829703e219347ffcfa111953b7e18783e11dbe40841b4836d070e0dfc1c29023075e0eb4306830f07c2358c71788790c9a0a6c5518fff10da406e2ff90031db225cc80d5025802a2592811c6911546400c43650219dbe1834717900d1799407e3b78f64a01b38bc18783e11ac621e43268bbd203a2ebc5af833b075e0eb410980a71db222dc46588cf201940766b18633061e0f843488baf1ff2286c7088d6a9ff338bc80a4bcd8c1a0c3c1f08d6310f219345de8ff9179a4072806cfe71282238448a900c979b40544d58bcd12fd40765d78b5f06760ebc1d688b7118e22fc10980a71fce250448688e3201b01d403b819d032e034c13c87a30d9204a402285889dbf403476f836d1529406e46388bf119623c44718fef01a6054419f819d042617642ea8499117140667178a17131e183418783e106c2358c1d7819d0c9a3f9a76fca17131e183418783e11dbe38bc6b183af0c9a3f9c0ce81970252011456850158d2a0c3c1f08d630c9a) (ReplayFast.packedGroup 6 0x14e4508b27135e28dc4fb85ad154a0db402945ad88a226bc51b89f7061e16b452b839d188e2b842c287691a52395c40d86c90c960bac17888b7201210f40cc8f991549311e52b89af146e27dc18787d90fc61f943ee87df16462c743888c471cea2b842c28d291cae1b2432581bd20d606640cb8cfd075e0ed457f83dd04d617e4467879f02862454290810f04f207b44b84c478fca1f8c51b89f7087a234c47c8f8115c116b64d78a3713ee0c3c1c280cd19320cf41088c47095a16b442786fb0e661cc43d087570ede2b846be8b1c91cb225c44988e5192e3e4c55f8ac30d1618d465bcd291579325e1878aed160e27bc4d38a2f15961a2c2cd863508560f5442786fb075a2d3430b826b163e14043df879c91cb18344728c971f260c3c55f8a43196e1a143488ac10bf2179c7478a9101ea3e661b68360996f3a3c65b836d152132de4e78a0f130e0c3c5de8fa91f322af42c287691a521b2440d88150c6632dc17587a12012223c0cb83d3075d3e664e78a0f130e1f8c3f28f99157a1614364819906c22a427cccb4500f632dc47e906c992f0c3c57689ef134e2b2c21583d506fe0ccc22a833b16be0ebc1d68bbd05d2029c1098c971fd13e062c286c9208a0732472c30f070a23945de8c99175e3f5455f8a0f139e033419e82131f8e3e0434a8693168a1f941758abd0b0a1da440d4f81819a0e145d789cf141e0cf462384ad04220cec1e985ad109e321437d86330e6241447be8ebf974a2b226a8c76f1f9523967ea8aca8caf0c3c2d586571d7e27dc4d78b0b11ca2b3c21583d506fe2d7c19d8bbd075a0ebc7ea8455042605240a682e91ddd239632b8ebf1616092c00588e514ae17fc1ce8d5110dd23964508b270d1626bc51b838519322ef44728ae09df70e1464c8bbd116d3afe2d5824b0016225c4498ebf1df63e047c9c42b1f230f547994f818b56225c4498efb061e2b0c4c38a0f14861a2c2ff8e8f15220db41b0835f1e862ef41128ac71cea2af42c287691f22091c7be8f8110353e4607a830f067a2d7c06080a507be04f406981bd11c61b1c31b88be9f031f643ee874f0e222b2277dc30f160e27bc4d38acb08560f541bf845708aa0cec5af83af075a2ef40e482e9014e084c777c0d311ba24344598f6f04f13afe005824b1126225c7ea8ac30d162b2c5078385177a32641878baf157a23963b488e4997b1b247b38c3783822d6a32bc24b0b56002c3068eef186e41f456788a10cae295c2ff839d154a0db47c4886e8caf1834187838519322ef465e8b27135e28dc2d58efb1d7e17c457f865715c13afe75f863315c201142c28d2909fa1a1434884c30bca2bfa75fc5c3095a2b84678c5851f2932f659387d90fba1f7c5918b1d0e222a941af82251f121d3a61bceef0c1a092c2d5830f0016225c4498663186e41f45658ebf19e2290c2ff85c501822a441b6835f067a0cec12383d3197a205a678cebf141e261c30685ab061e0e9c1c28c99177a33c42f88ac1157a195e34885851a52195c40a4cf1870a047433185c50b8641640609063067618bc1e9856b1f26223a61bc6630016092c44b860d0b560c3c61b907d1422290c54885ff06da171406080e506763f046784f0d8ede21ba61bc7d90016092c4498897061e0e147868acb1d7e1f743ef8a9115922b1c3888abd008a16141af8c3709f93c3630685ab20f93c1673a81449e0734a45704efd861e0f748054eef8016092c21c8eef15493bee593876915c13bbe44b8e8e9d7f1da455e4eb59ad6418c3154c6b8ad2149248cd06f0c510be63db872c84972464538824b1a4a2c4c17c8bb315dd0be65898a7105f21a3c5844bcd9766298a48cc85b0ec30e1c75a42f99c5e16ac7fd8bcc8497002c1258b1514d22c4c1c388590eae1d843b38b0d16221c243e4889b1df5092e00582f914e2349412542e78e66096e4ea879c8497092c00582f915de28cc4f989ab165229c41878fa904b63bf4584859b0c6a213c30b86190df614040a6814b05ce2c843df879d13aa348c399425b8016092c17c8a7116522bbc12d8a3313e626ac55180538d261a547d48bbd061e10e41af8229045a2d1465b8fbd00a5096e538825b12311ece27b83ae8b5b1ecc2d685830d85096e5388aef0c1a3e4444d8b251f520c3c6358aef14e2183412d8fa9177a28cc4d5830f15be34a42c28cb70d9223ec0e6843d03320d845514c6b946627cc4d580cd067a08443848c47095a1cc439987570f421efc56f8ca51641311e2dc85b50c8e1eca17ccf031dde215c42d8f0d165d092e187800b074e16ac12586850d160be45388b29161241f43318acd20be18ac44d811d20c62c942e484ad15be161483942f99e062f7c12586910d161a1418783a71dde3adc51d8a6720ba2992125cc4705f229c4594824b12332c6c7a18aa2849729c4005824b11362b341ea837f16be084426cc76d0e121f24397424b92322954538830f001622bc5928c6b09b22bf42f98ebf1cea2b7c2c28aa308720d7c1b080f50bce17a4261856f09be1ad40d6813d0182036c19e89650422091c1258715103a13e43d08f989d7f29c4692c36d1545136622884d9161124d645b88c7168a22cc3f185050abd136618785a1109e1cdc51989f3135617542e9849b09b20db456f85851ece411426586c90332073447c88fb11d2234c084843b000a)) (q (ReplayFast.packedGroup 6 0x334e001800b151a3e0444b8893151229e45418a5905ea29ec3b4858519a6206c3d087d90fba1f7c5438a850e221e644ea876f0e5d3e8e1c581cb08b53e060018a5915163b747c04f998e0208ac39e4f81800629ea781d0630b913bf626385d29dc7133c27a4e358e1638d47714ef78b0614dc40a4ee38e161ccc39788251ce72d0c2604e6b8e0622e26f2c4c709ad334606085c8982302940854bcd8e121dd2125c5f30b89014e33185c48007002c12580031336288c5348053162a2f344508ac508563044573837f07c20c3c7d48d63075e115c31f8651032e3f9a608c5ab06fe10ac1f08a2313360c3c19d8b97177a40c406082110426183481e4bcd8006002c1258053162a29a45888bcd18222b9c1f08a2313360c3c6b18879075e0eb482a863f0ca2194c3d087a304d62c0445f88cf161e325e47b89150e162d4c3ce85191772084419f80c70b5e05444278075174707ec5d14c119fe230442d583e12066311e6b1860f861e183c1d74c118b560f84511899b13c60c3c6b1887920aa0ebc1d687a10f5a1e8c0b890011196233c02a8b0f118e053430988e1122a24f4385884f03f609e445980790dfe2c343b7872f04222e5c1c29074979b000c81c41a5919e24541f0830f034924d63d68814898b10ec21e83e1061e0e1477d80c9172e0cec82790011196084c061857b1172131449a405394d20e9c44b8893158a0f541bf8de48007014c0018bcd0006014c439824b00160e9c608868f188e29bc450841b1142297c53385ab12f228041f0830f1dee0da41c08d6310f20ebc1d68a3b0c661e840a3826b0bfe17142e1886f0182039441c833f04220af4034853d0c5d311e3478a6712ee27fc1f0830f1ac638bc43c83af075a4154319864d0f421e8c0a3826b119622fc4678a6d120623dc48a870b0f3218ac317856d188e408c0a84c47832a01d435b82791ad607c480b4c11800624de21c8a5a8007014c001893717661a3c5728a9506da40625dcc4c10e6526ce1c28c7c926f10e46b186578c922a520d2cb97204e3b8a001c05310e6092c0058003115a16ac0d28e8f0d1e41f452185ff201a0da46e645ad8fde2ee20d2c5ab070a0694347900c834b10ac4e78a0f130e0e142d583e1061e0cec6b180c10c6635ac55e81a51581135e2d185d2834b358c3268045087610f41c28e2f177a3bec0d240038496014c1f08873061e002c45080030d16135c7598a21160e17c42d68657149639cc54c80c10d7b0db419d45ad8d16287c4ef89970d260e1471789372029135e34588a109ae16b44d986bd06da407235eccd10d7a358a5fcc005014e3bf413c46bd8d22400c35f89c7140e1a4c34a83e1061e18cc326864f0d7a17140608bf906760cfc12b881a97f30f843f287df168a21bc43c87af182222da4d9c68b134e28bc550836d1ff116b634890030872271c2d68d6292cf0094013833e8d7f1d5c43745ad8872193c5038693192e413a26bc68b070a40746b18385023a1a4434986850c66193435f8bf909ae16b475a89da8b5b3bec82744d79d6a286a001c45100a60f84125830f074e000c2d684d71ac638bc4e4864d0c721ebc4cb8a1f118e23c44b383af09ee3e6454c49678c9a18e450f8997116e23ec4ef843d087640aa49bc3a71ac638bc4e4864d0c721ebc4cb8a1f1df1195e1ce868f1495135e005824b00a6000c45084d68b5b0f8418783851c5e0cec5d78d630182030c319864d0c7235ac4ef8a1f1cd63fdc2d19065109d135e3478b068007092c00588a108a216ac02983e10c1a16b46b18e2f10f218cc3268f030f5e3e0426b803b12ce26cc0018035119624bc4e984b70b0a1da427c44d787c221e43d787a30f42358c32686331c5e18342d5830f0cae40341d783ad20361714060833f004e097412482570426311c3ef87410e7a206c37f80990afa1614465893711723fbc26b4c478c661714060833f0426009c4378c471da2206a623c26b0fb21f9413c8915119e28ac7db8a268caf0f8443c87af1ac618cc3268e2f061e10f421c843b0cae400c4bf85c51d52030419d833f04ba095c40d87e30fbe311a32bc43b087210f41f0830f1f461714060833b067e009c12b8ea904ba206c3ef86569d5302647544fa38bfe3b648088973116d3e062d5836919a210e48064f03861e269c5178a530bfe0e742e280c11dfa0cec19f88cf04ba09244ad87b1192a21bc777c76f16313b8e1d9821304f1325e319864d0b8a25fc0608efd116d311e801886f07c2358c71788790c9a1ebc4bf876f1e29195e437876f153916b6306824b001622842d5805307c20c3c1c28e2f172e2ebc19d8bbd1ac6403443c82130182030c319864d087a10ec6b58ed91fce231c1d9890d174609e442787a313de2bec2d18ff6866717c4786405384960c3c005805314e6225c52f842b0cae298c19986850d2229940388a3b0bf2179c52d80f506d60d82199c897112629bc1998a670c6a3b8a199ca5f0c1a16b419948e58282050c0c381e686670c3c1ea842b075a2d7c19982971f45195e2d580530016092c539889714be26fc4bb8fd50cae299c52d830f07aa10ac1d7814d02920eb41b58ca916be0cec16381f5052e3bba32bc5ab0c1a3bdc2d6c36b14b5014e125800b0cae23945788053159e0dfc21583d516be11541238eaf1549014e4508b2700a62c2c34586351e05) (ReplayFast.packedGroup 6 0x28847c541fd91462ff44518bad0d0a31c480c830f175e173c0fe84391d5e08c44d089c483fb3bbc4519019153e271c5498a07152e3e2c3b48bdb0d321a6c3b781fd1539173e34f869d0d2e3f144d28f8b08720d8475780370b9e0414116822911ae39ac4274f8b9f7e2a627c4c8a3146226a47c485f515f61a5c62b8b069f131a1463889a914622712737c4c3177d03f63bf825301fa39bc7c0cb271f262b3a737ce6f1f26261c50789cf1de218042fd85f514862afc5608abd1ef701142cc80cd070a0c3c42785b5024e0cf464c8bbd0966125407c8ff49de33bc47374f298ce62232791c6f30df215942c94ef19f2622547918868872319b41c84e6f959610ac1ea837f16be115412388c19d5e2a8207ec77f04a6230407e88a3054e18042fd85f514ae2bc457f859919f22a92153caa508720db47c4886883a30e1469740fd91460c3c07e84f1203218042fd89fd14323bc44d940fd91460c3c07e860d0cba315c6f789a5111a222462f89910fba0f4c3d089b3102a25d42bb81e10c021be207eceef11460c3c07e81d1054e17ec2fa8ae3202e2be457b8b3f8b362e92153c451061e39bc3ee82a71e523d0c3ae8ba50dfa32547cc89c7152625fc5038a990b5a3dd4117858103fa232c59f843d07be0eba794c7dd061e2b64513899f13ce2c0c54e87690b023dbc21c836d06c23abc7b480f7045232645a841d181fa3bbc1878e6f0fba3ca421c836d1e860d847578baf15b2289c4f38b03020a041c0e84f2995262a743b48e3281fb3bbc451830f0d761dbc4348bdb10d618041b48baf177a03f4632901715f2286c4ed8a9714921da47b787dd08720d847578c990b0203dc1148b5081fb0c3c451876f10d60da45d788690bf6180477784510d763ca43ee8f7b0ed216047a580fd08720d847578037020a041c73681d1845a08a47b79033168d03f61878baf147e2a540668c991df633f462888fb01fa07427bdc369152641e45224f29934a3bfe54f8d7114a13bbe45190230f7e13c44444e6f962e3d0c54f48c1964e230457d8bdb15423d0c77748c1861e0e9c45188c1135228c42098b1f174a2c643b7886b073a3ca23bfc77f14e23bfc537494b818216d23bfd00d129640747c082530efe1a1466989ad146a2b7c7c58afd1cde2bbc6928769146627cc51a89ad13560c3c2098c5716422c243ee86990d36166c7d6884f054e3ea438285811df222dc46588b9168a05347bd46a1977a1a827c5c6971f162c2281cc0cd18a13d2e04c809710351a867d486a09cdf17bc7a58c7117c31f4c5f04a21813a0284510865d0de926968118b05134a315a3bfc25319a62b7c81c8afd0ed228cc51a89ad1356114435d841316421f7415385810efe17dc2f78a5515de0e1464c8045019a3bec628812711f606640e8477f946a26b42098b210fba160462b8b09061e3dbc51989f31356410c7378aef0b36213c382903b07ba231c77c877f116605341da4e6f946a26b4336901b1e961e843e987d5102a39bc2bb81870df1410e51a89ad18ae2c242098b21146627cc4d5857b0a1220543d08f4b15de166c1ee903d8e0a213a7a5c66d1e9540e61298cd315be1da451989f3146a26b44d5830f0826315c5908b090fba16844278f6f054e1c142c0903320763be446388b3029a40e41da503b861e0f7c0a483b320731dfc30f50338af6132c284855ea05712cc27a502388261c2c3df802f00621cca80cd0232031409e0168031132219b42e55023813a028468086f8a03b2c9456e8cfb870e33ea80dc66d0b89406604e80a10ded405e4ca8a1d18ae2bca80ac66d1119404601d80370bad3f167e28a1ea017161c02a894487bb187c30b814d029218f45a842a787ba0854178826f0f4e0a9a209cbab08262712460c9a9146216642d08aed11822c1a4a5c25320164032350c07b168a252c350859b116e12cc31e85b0a01b40248068ff91ac22b327fcc42b1ff140365928acb15ba36963b58da4a01722747c05009870e0dfc5664ff987aa34b27f7c0cd0b693e065948b2719a70e1c6b042538016000c6698f8104a6228453c842b07b62a0c52c8be710f218cc32487a114fa29ec7f48a3d0bfe170c2e284ad01b603947fc8fef1b993fee267873b1092174a7fcca0512fa1d5c3b18a850e121cbc25e84bf12be08740344ff18ee221ba7f7c36914ea115c22a8eaf0d82093c27f4fe98716410a129ccd30006280c4e1897b1506296454482530d2a1a4c53d87690b0a3c247e5c8d31dbf3ee44f888c70c9a1eb443b49f18c9e097e1f2887a84a7002c6698873115a11440018a891f022a0c52c8a7b0ed2161473a8edf1f72094c40d881512f6280c3d68fcb147a1e8c543870b05d616143b489c3208a34a436488cb116e18cc3248875125e402453e8e31032e17fc12f8df113e1094e5448fb9150629ec2c2876908a2280c4e1897b0fca1f743ef87e3150e2a147f48c37147a17e450189c30d861b24319864f0c9241ac53e819914ea170c18a836106ce12b412984fe986f1614694857f0d92193c61b4fe98e22161450189c312f64114694857f0d92231c32481bd11a629f40ca81c1147a214c1ce85ff028602ec08d4edf80063b7a7e5c5850ed201147ca8d2909fa123c3278649096f12dc49788ca9f8f13f47e0c4c31e393ee61f18fb78f5e21e2776cced1dda33f27d7c7ab10f1))) (q (q (ReplayFast.packedGroup 6 0x18042fd85f5024208ec0d289671ac621e47dc83ad075e1eb43d18171117e23dc0398385148e292431f8eee80e70c3c1f0896702e2233c48a88cb172e0cec10980a704f201d40398fe7117218fc3098ae31dfa2b420d2c30f07c208ec0d28385137625cc5238a491cd629120d2c30f07c208ec5d781a4847727ec4d98a16834b0f8443c87ad1f72358c71481a51ac618fc77541a5948e275c4c78ad111963be43b48045125e15ec718412187c20c3c510407787c20c3c35d88d91f2604844b38d6310f23ee41d683af0f421eb43d1817104ae22fc46788b7118e08ec47b891512820db44e381a50c7e01dc03c82791ef201d43f282c7109e054400380c70e0e1d743a089a50b0e13ac2da4079842607ec19f85af109d01de03b807917f205420d2cf9306da271c0b88257118e0c3c35d81a520021d743ef8f990491095e035806d00de283c50388a31e862eb478a423b861e0f8419d8b97042608440b889670d7622fc46788b711c624544a0827900ea01e43f282eb058e3f9c31f861301fa213c37d872f0eae206c13380450b0d048646c812106d210ec21c8f9307c20c3c6b188791f721eb43d189c712fe281c11d86450efe233c46387e3122a1afc0d28f9904f20ecc124c14d0c2622cc37f884e847710e41f08879140e25fc4e387a30f5a3ee46b18121087610f411d8653116222fc46788f7122a1f8c1b48f93061e1afc0d28f9904f20ecc0a880c7067e092412b87410aaa206a11dcf93140e25fc4e38369061e1aec800817b02e21afc0d287df067e3e641d9823b121d06961c28369034a3da211dc257049209741b48f930fc6206c2aa874117fa069643788a31ef9048621c8a0707c221e43d187ad1ac618cc7dc843912fe271c21d830f0d7638a477c88bf1196233c3f188e3121224545cb833b034a084c0608ef30c7e22e406985a70a0a1314427849b0dfe157c11d88111026099c09085d720093bae1f08d6310f23ee43d18e290f5a10ec0d248d987c20c3c35d89ef134e28bc2e78d6310f241541d683af11b234961b68aa091b305c429c88cf12b6232c1f0830f172e0cec3d88213014e1dec45c8f751f5a40022e7c43915410a9e02582530b9e0a9a138c59907c20c3c6b188791f72194c32887a3117e232c45b88f7168a213c1d683af04e2054427b80070bae133c46c45cf8b9e40746698d248b9f173c7758c4787c2311a775d01d19a628cc4d583e1061e1aec8188c719fe63faa2e7d01d19a63c4a153c04b07c20c3c12986bb0b9e407466989ab13e628cc1538d6310f23ee41d683af0f421eb43d18171116e231c47588f11dd60e141b68a550bee17f457e8aef18e23bbe27b8cfc854f334c51989f313560a9c1c28a550bee17f456f8afd15de39ae2cc85d3099623e2153ccd3054e17bc2fe8adf15fa29543b480451cd615ec8234e6b946627cc8278a3313560f842fe8a551df61eb443c45cf80960f8418782530d7640747358d6310f23ee41d683af0f421eb43d185cf1dd705c418783e112ce2e5c19d8d610422084c5198b21116e231c45f870b12822434471872f04f21d5c03a807905d63c241638fe70b0e099c31f804501f939ae2e7843b07c20c3c5d7833b177a03046b08d6310f228cc3198e290f5a1e8c0d2863f1ff931c62d0814b029a213c08481fb0bb6126c45948f99ac63ee4458c6530ca23be23bfc6430c8a3be22e7c3871a490a9e1538d611ac618fc57742a788762ef41878baf07c235846b1887914662bbc32986510f46069207ec14d0292034a03dc76b15b9012e12983a70efe03f45398a0112f229bc44a804b0d0a01ec2fa8a650d2e299c62b8f8880f71a1444a83a70b9e297c1538bfd14ce1a6434d869714ca3bbc53183d5085626fc4ff830f067603340638a5b06c2042c477807b05da11522e7c97914021a1463889c4832f0784379404b861e012c52f83d5032e18042fd8a3b14c60e461c08c7c832f012c52f83d508560c3c1d788950d762ff419d8457072203040b680a7032e406c53180cd039e23e452d88e902160d821c8ca6f0096297c1ea842b061e0ebc1d689bf0d760cec5af845708aa03040b680a703e20a5c0de819705da07f45318599019a213c0e788b111f2296c4838239195107f644a866d0b961be437985650a86164a025c04b0c0217ec2fa8a3b14c629942cc8eea809722544bc8a01082629b41878a5b0872012c5328bdb10da0da41b080f51806299c0fe8a630b362e943b78a6a83fb225443683690721012e44a8a5b00962ff41b0404b94b6280407a80ff147607841ce804b028503f63bf825301fa07f47c08685074e22542e78ef10bea3e247358f9315813e2632e8889111a376415d84190306062431686f51ef715842c94eef912a19b480d8b8d1dde04b43794eef912a19b480d8b8d0de602cc0c380ea872322541c88f649cd71a5c7c98ac28b9f0c3c56583d50b9e18042fd8a2194a626cc57645cf959622545d68b1913a22a82153c65d0de622244468189057610620fec8a303fa173c15349a59e122d12350c6590b89173e4d78a3713ee18042fd85f514ae2bc457f8f7b15c107f67c481fd0bea17ec30088a3061e1aec7358385134a10e45d785cf18ca2b8c50d89db202e1a6434d86a1045a3aba2e7c6850d2e28842e74e6b93fa29244ba869718ae292a4d2c1fd0bea2a5c45186850d2e) (ReplayFast.packedGroup 6 0x3da4016802b204625d43008ff907362422811c99513020c844c2805f061641e2810c2f513c940362fd8dac80bf0034007801119923da402f805d06d240344be832113f2260420f88a3180e18044ab837912f140361b48f69005a00ac81089750c0205140f0898906fe25e2664cf69132a0044007800d112a408c806886d0c02255c66489b0a0430e144bc4f8b899e354a664c88d06163e2c4c48375204225f41908cc91309408669b89910022003c006832d1fa20cac3428b7b0d2e2532806d0231a6e2654008800f001a40848068f69112a408c446800d001e0d0c19583bd00222224030862f0d4a1efc292500d801a003c7b48895204622341a1832b002240345bd894ca01b408c69b900d132940c634b8cf8a0473da43368995001a0044007865d204340344a6501d8d2e344a806c9910b3221440188011001e003401787310ede26344a98feb899e1a5c2e94fbf828a05040d481e69f7734a400f4f69932a2674006800f002240344b886911f7e3da43318dad0bfe25344ab85a11fd53da64ce86910c660044007800d1ed2224c7dd801e9ed326744c8859900c2017433d86910022003c0068f6912ae3fae67c89809ed32644319830b00be0044007800d1ed23fac4af501789c61d52806c995133a3efc02e806110e61a0c6d68011001a003c2ff8957131a21440188011001e003401787310ede1d5c3b9895312a2007c802c4cf1d153ff63248be69ff3017c02e83210736107c4fc4fbf9a6e2644006800f00223efc4b8899d0c922144018802f10ee3f9e3d087329f7f3efc44b8f8b11193efe4ca8011001e00347f38fbf12bd3f9e4ce8d37132226042cc869119f225d402e802d00560044007800d073633f407a813b037a3fcc362863512993efe4ca899d1a6e26444c085990d220c2c67c897500ba0044007800d1fce25347f98fbf1cf2046c0d7862a9fe7079c0d38f750c553fae348896b0042239a7f3c69112d6008431a88e69f8b15ac3174fbf90a200b4015813d0276219c6e04f8b801e00347c4c40f07fe0caa7c0c5f11b593dd60d681e69ed30e6c7b484170cc6199c278888700d200bc0088e8310a22ee27b4c9f9111a13c45b14f438bde1712789c7c30f8201a277ec0e706ad3bee1e9835a9de7133c778c7630e7d3bbe2678de89dd7134c26a8b469cd7105420b80689727222c4448415082e2e4a619c88b11121cbc0c88c329b53101c2048de100d2152c4444d2582b618ba163c3cb055a0f420fac2c703ea09da668cd73079e0b6471b4c9787de071422e4c7190960ce20fec66d1112223415d81fd00d2151c37786f908e6311e0d681e283fb06240c681fc988b289400a801312d124e6388893897fb0f8419d4bf9872e304a5f5c1af02292ef6389871512c52ec61b082cb06c52d662d184c70bad28860618313067526962e285c703222faa4b3c6fd16b124de39387290a9d243e00a8017007d24260f0814491f303042e248d988722a8c458c43919f62a4a409c7f30e9d204601680310b951dfe2c68c448d7f17a4307c56f183d173e2b88c1e8abf227c79744c5974a2ba2153c4bf0f190a5e04c809309fe284a138c4ad19a109762c786f884af1f24445423b8602121a0fdc59b0c31069605980ea81fb0c04421404b84a6012c0398a6f126e03f42d5897713fe0f841878d6310f23ee41d683af0c7e194432987a10f4609ac53388bf119e325c53640fd92ee27fc35d81a514e2157c07e41f383e20a5c13c40fd94c626fc4bb89ff07c20c3c6b188791f720eb41d7863302e21eb480088bf119e232c309814d11c6241442781fb042e22e45cb833f0936030407e8d6b0246176453241a592ee27fc35d83e1061e358c43c8fb9075a0ebc3d68171117e233c80088e3120a184c42781fb042e0ce419f838901f904860f9821680f3216403bc211206901ce025830f04a61aec15380730242069403b86010bf617d403c8973070a2eba03cc30f07c208ec03c83851376291c5248a45098a1a7c34b827080f30c3c1f0823b04ba0f841878d630c7e26cc524869f1fd501de03b836d12fe281c03b837f06da271c1c285cf07c20c3c35d8d6310f23ee462386510ca61e8c45f8055116e231c47b894504ae1a7c34e8599168a1f94175884f075a0ebc03c82c702a2001c383875d10361d04267858684af095c54845cf92fe173c50b8a0f049227ea2e7c6bb0abf0f841878d6310f23ee462383af0f5a05c480040778abe01dc6b18bb107c218fc1878c7080ef2ec403b855f8a0a289c5d688a31ff2283a282c75d0fbe3d2a03bc6bb00ed0696090807307c20c3c35d81a50c0217ec2fa823b0a0a0e1452389bb12e6131447c4505861e0f8411d8baf04ba13141f0830f136626ec47c44c58d3a26cc524425d861e0f8411d8a4715c61a5c81041a580e604840d28439140e271c4bf868507c2358c43c88f90c6618fc3d1869d1d1e228c0cb88a30de6076454c8a97153e300c3858c7910a5069603981a508720e1451f86851ac618cc74788a3032d069603981a50241095e51f88a31b51069621c8a07138e25fc1f086bb1ac621e47dc87ad1c520692124c8a31dc1069680086991df1048603985cf145e269c4f781211a4a0f846b188790ca2194c5de88cf12b61ec41878fad0676031c7fb41219a4a1aec51789a700ef0f846b1860f206101ce1f0830f00ee)) (q (ReplayFast.packedGroup 6 0xdac216810706c13fd610a8ff49f4f0fa47d34c8b8022003c0068c8a99230dac2138c909f0305040a281a90235322e645896492130044007800d12122f7c4b249099302002c4c4842f121131461f58c7c9213002c4c4800d001e0044628897107d624244ce81cb1302320e1b5845698a30034008800f190626f44c68909133a3e044c880cd001626240e58011001e00346288950990724244ce89810022003c0068c83137242044a6900d8b4236b63438cf89907260407f800b1312072c1b580cd024924264c0830d001626241b58c83204e31f46419027019a002c4c4907b1211320e4c0830d001626241b58011001e00344b883eb1b5a17ec6414dad80162624006800f002225c46d68f198c6631fa6d6c00b13120fac4c0830d06d600c401685cb190731f44c84b59873e21b2484c011001e00341e983eb12e22254446400b801600340078011121225c485089ad1302398c007800d0022017c42986fb12a2317c78c87091a56254a484c00f001a004400590a1135a260448489b9001e0034008802f1cc2257c8068dad0bfe255c1b7899d0be226544c6830d12a2317c022869101fe25bc4b58021024e42341b18bb1209a17545ac80ab04522d1a484c00f001a0044017800b214226b4730895f130224244ab80cd20d22674451898d00620044007800d005e254462f8c8318b62f6c4a990911329320e008800f001a2544022836f061a1dbc4a9823118a2099c19d835f037a0b9464150918462386a834c00f001a004485089ad1212255c4c085ab10e6017403086bb0d063f4c4de909120d22582848c05f0022003c030800d0d0a1a2c4a68629185a18ac2928beb0ad217b2834c649006200bc43b8d290f4236ac4d44909801e0034008802f001642844d68e6112be2604186896b004224244ce864920d217e42088994a0d342844d68909133a0e74007800d002200b40158145212206f44509069003d24263008908a143002c02f802d005e322c4be83f906b5427e11f8754a13b1fac4694bcd8e6a2f34399509b814e053a645cc8b13013ede1f88fb6a11b1104842c0fb06c134de69b899ca10300c401690658cc617224c2c94d0d164192493c8bf124d002e4c0908100160044007800d12ca25c4007800d00224214645895e801700340078011210225c44c0908d0016261284bc439212b0c545b45091805a00ac006839d1b7e05140a081d50235002e44b908500154236007800d002242144af898508720c548489097001e0034008908512be409c84888971212255c066833b07a641ec4464909873a2422813c011001e00344dc85fb204d42064c28981211a4254840897ca1072604841885aa133194443b50958022003c00690912086424421c83150022003c0069095212f17d4300899516d2255a84ac8a3065a10e4008800f001a42544a880730022003c006839d12ae1dcc848831517b62da44ca509590e2424e3b9804b865a012a484c02d00562422848c02d00560da41b7837112ea26b4847c601121142364c28011001e00344ce908112be34dc6b1508180be00b4008800f001a00bc8408359194e259222fc35908be0d6a845c4910a190fd645f892707e9422627285eca103017c016802f2101421e1bd8d60a10b017c016802f081e0d6a841c05f06d20dc4741897ca1030e641ac507f87f20f2283ec2d5060941ee008800f001a18cc32e8ce7129941e622d817508a941de297853119e941d6837845702ee05cc676506f82fa05e4676506d8d0e34a2834c98d0b0a1b2a7f3c031005e3f9a832cd2912c1411e14487989a6f0044007800d0c66192469b89b880bf017c1b4904693f3215c4b2405f8022003c00689f912be0044007800d00be259442d8011001e003402f8965070e25e282fc1b903660f3282ccc4112c9411e008800f001a017c821c85b12c927e619089f907a6410c82c9046a0bb2ce44b25059a0864164008800f001a26044fc83d30642261420789710022003c006887b1be218cc0a38d370c56264431f894ca0b30c844c28011001e00344c089f907a60c2c4b780210d0a411c207897120aa21ec43c8df10c6605c429c8d37118e264447886490c7e26744a684f70d4633f44ca50478022003c006805f12ca26044c2898906ee3abc22a895104a2217a821c981064210e44c2503b86f23d0281ac5f52067228c6034f698e9a1d443fd823e9d232eb44d04dc185ea3e8a684c11103cd017e008800f001a25847b48d090eae017c7c088510022003c030800d005e2ee43b787730f42254c4a8801f1b82267481a903300be00446df8e910bce179463c808b09c93a46008800d1d221aac2728c790bd140ce008800f001a40cc4a85035914640ce4c4902385ea3fe63ef88169b830044007800d1a121dcc00f876f12a61d5c6e04f699a121d5c02f8011001e00342fa898d133a1dbc3b98953003e37062c28851002200bc030805f1f022ee43d08d7a9a1321446e0405f801e00340088f69201a264402f8957132a16644288031005e1cc43b7898d12a6133c6f4898099931bd443086f080bf003c00680111ed200b401580610c0240cc4348773003e017c0de813d1cf2046c37b808b0b25017e811800f001a00447fc895f199225c41ce898907d6254402f8d08a067408c42888631b81408e7b48601001a00b401581450282075c08d4ff99992) (ReplayFast.packedGroup 6 0x255a82cc033003e410e84189649b3b14f42914383801622244478f89136e020c6ce9043112a1b5c4b283830d41410e0058083111e36744448f8900663f4a1c1c3d3061603041a4895f07060cea7e9c00b0106021c45786b7188317c474b4033806622244498c4112c936763158b7b194f060c0b24c418016250c5ee89b7010a021c6208ca712bd00ce7e9800b010e19d43318523129a250c6f08633130a25a45ee89b706162144041803f008600cc494808f07a6101c156894f0f3a258c35a868b085617b44de85a11b393f4e0058fd312be250c5ee89b718f6224c82c4fd38016250c6f08bdd136e10544d88c7b11264172653c00b064221443e48ca71bc2198c33a8677082a08842918b8718f620e473e82930579329e005888f1cd60d2425f85c8930b19b440fc8991111095e40f889d12d2095c00f840f194e223c3198fd320862612843c2ab05193a460058e909fa7095c40f889712ca103c7e9801f06aa420e428800b0082010c42b8b370eae1d444a94ca7903e225c6538964a087002c4a1822116c53f4e40f889712ca095c00f83691fa5207e005881f04ae103c042888b056a0c1240fc00b081e250c40f8be1111530661bd885a903f103c7f3848b0732259460c881f11153f9e207818b11193f4e6b089509df7061c2434ec1830a059a12bc89b081e095a653c9b10f923b0240fc00b0f7e258c0208043010a021c6538851061626c477d86770cd226e44a6859b174a254c3aa8751103e201a77dc00b12863004760c01f210e2542653c00b12862f84443818f194e0d5a748c7d90fbe27d44a94e839fa626e26c5c95312c226f44dc89571a6f166477744138016104a648c1e30de9104e44e8412824b03fc0924c5f8e221ffc8234c5d90461bd24c0c4cf13012e0635785e6935b16847f549918b4226424d0c58d107926760e58124932b070c5ad49918d2e17524c6c68b1a6926262d086870ba926062d086870ba525f63248cf492f3225c43548118b32175a165c629048315cc3cb405f85ea1d7440b405d8f422d22018c2df048100b6165802c805f07dc0f78338805b0b0c22a402b8e163b02010c3190b3e213a008c6cb0aae1622007c0a516a100362578b5080170044007800d0016420c4b2400b801626244c0842f00220034007802112fa017c016802f06b20e6c4ab835b07a600ac4bc8031137a17d45c0899c806301744c08011001a003c010897d00be00b401783590736255c015886700621a444ce85fb132226342cc8eef18b901760058989130210bc008800d001e00844be805f005a00bc1ac839b12ae0d6c1e9802b12f2115c0e5899d0bea17ec4ca8fd1132100ae006800f002200844be898100560c544a78c5f12e2017c016802f00ba0d6c69b8d1680bb00340078011004225f44c0802b062a253c62f897100be00b4017835b07a6017400f89a110f10176010897d00be00b4017835b07a62604006800f002200ac18a894f18be25c443d802112fa017c016802f06b2002c4c48981085e0034007801100560c544a78c5f12e225e43198811132218fc4a69083135a0e6c44f8c0912a2255c4a9823100ba1a8c4d4899480bb0044006800f13020c544a7800b00ba1bcc0f18c8b82c218aa62fc05f005a00bc61ac40506b526a607f83648057002c4c48981085e00aa4d0c7a31fce1c2c4b1402b805625e6010897d00be0da474149758c7e21ea015c98106c200ac1af496f8b3618fc2d9402b81ea002c4c4802d00560044007800d12de06f409e895703962674821802112fa002c4c4898100be00b4008800f001a00bc1ad83d312a2115411882f513422e6c4d4496f804225f4005898900be00b401789099df6115a010c00b1312260421790a513020c34748890912ea002c4c4896f004210bc1b5805d005a00ac1b080f5027606f464881e692df002c4c4898106d60044007800d2086002c4c48981085e0c341b580310022003c006802f10ce25441af823118b925ae37d884e80c30c341b58c34804301840d5890912ea00ac01681b5027a065400589891d22362c4ca8981085e2674348830d06d625bc4b58011001e0084006898d191617fc4c889510b323d547d3835f1fc6395c1168b5a80c3002c7488d8b121225d402e802d005600340f3811b089a428c09e813b011a0b4c16e8c8b10ca26346c58e9100220184271859112f2002c4c08d8b132a0cb4008800f001a317c1d088670ea621144a9801f1b0f133c6c350b18fbe1d02857c2f5215b161440d50a593023a444848975061a002c4c4836b00ba00b4015836101ea429409e4f5587ce3d52853c3e706720a7422a50a5837a079c0d58c91834e32426c5c00b131226041b5890912ea0044007800d214e362a648c00b131226041b5805f0022003c006845719220f4c8524d8b801624244ba8e911b16044402e802b005a04f47ba85e6a15717cc2e350a98c9231fa6c5c00b13122604484836b2152002c4c48981085e3a4402e81e7121225d4186836b005a00ac6c550a992ea0044007800d214f17e48214d8b9b1604f2852c3cb129d428e170844c9d230044007800d12a2260400589891d2225c4850c3eb085e0c341b5833906be091c83450818c7e31fa748cc8b112a002c4c48981085e0044007800d121225d43008951061a0dac1af82311d2141ee116835ea0d30fac22a5027861a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34b4500512186ea0c346cf511f8716280288ec21f06b544163b48c31808a0e2c6184d1f9a0a28d2659c9fd068628e4050809d00fe01f40408a1d0f2a347c51a85f5220a1bc444f86a314623b4c2cd863f223a1d5c3b78a15145228043ef896f0b623e647f084b3095e32ca88ecb5521fb43f42d8511b895a30ea88cc3271285357e1ed88788abb03b41ad45578aae157440a43438686225451a88991abd445e5048d9f885e2da2690c5210c510d0e88c8343146a28546d087c914610d0e80c85fb143217d450e85992232028404e91170dea1a1403e80810d7233a450a8a1d16aa01fc0408ce50f7e201c6cf8c8114523c74271886b093e214c39883431a41367e3b78d9ea233222488bc65d071d357e44e8a11146234ec6af511583821b12889c4a709c9443e1508454901f1e84407888f07a61152883c663071d43ee0b183ce9b3704e40794d918c8621da5aacb55146a28546cd875f1b21366e5aa8c9a99bb18fc6c74b55942a337451890fb144a16143848a290e1628b43ed875b00b6020438685251b3613c437d89b5012225b45aa85ad1f1632546eb8581102a206c36186c9143a28e43d087a7058605dc2fc8889112e22dc4fe8a11037e2d1287dc70914521c2c02d80810e1a14946cd84f100fe01f42fd85f5143228742cc90fb099e174c36b8629220d337638587090142027c03f80810ee6443c512889f19b9444631f8876a21f1c243858773221e1e846728a391b36444450e85f119862862888c7090e1628b451486fb099e28043f387630e75443e050809f00fe020488750fb89e2028404e85f50dea28743428d129b3713c46cd8a190b86128c2e280a1013a01fc03e808100b61c24385870f145213942928943142a02d4059862f0bd23b4c50e85a119021a1434390faa21f202c420510b8c92363a884c75b193d366e38587092212028404f807f0102366c51888930ee6227c51c880b108228943d08cc29b371c3c386894300b602043858525145a4424278807f00fa366c51c87a3221628944518a1110ee21e431f83db1da62834886c1630c5d442e3858a2d1b3628e43848a291bae28526cdd109112e22545088a25140228542c2870914521d6c3858a2d0fb6366a884c4f110d2406451287090e161dcc38d8a29145a28c44448a151bae28e2883c6971da544162fa9018a207382411f42cd8176214a113c2eb044e099a116c43f0fca0bac11682cca203372c42b50ff828a050c059811aa1fb12b461d8876a1f71bc451250f981ce17126f9c09f013a37ca87bc7c109761e5c2b884aaa1eb0c8454890f387b62a3a878c40506420f222e8c84d0ba143be5478dc7156943b60c78c6921d7006c07650e985161e72870c35906aa063487050e786420d54872c401080601a2871c3230e1e0d641aa872f0e6206342a590e1857601a286fc76515b1437619383291361436e1e786270f39436643b887b0f5a0f9446350d782b6064a86ac2e1089e022c40350d38e1e1cca868c5f10b85433e2a6819100d13dce2d38f72a19b0c8477e50cba18e19cc6e88c012193101c44550c7911a22242048c00a18b1f1c20b888ca18715fc36186c50af205d45ad50c1941200540098017136142fe386870f136142f60db8114a17719647a150b986460c941c150b780420c5c45c50b580aa25743d84fc59f8a18aa859c9fd002a005c0098956a14b0c341b5835ea107160c3238ceea0bb072432586c4a0b306340754fd3990229fa7ddcf9d06be0d8411880ff149d3ed652c8a8514ea29e44e88a769f3b2bdc7a08aac97270bcc5ad44d7891e135a005c00b172536a60058da89cd7002c735490f8016243a5f0c00b17c13c4e0058f129c77002c71d4ed780163b5a619c00b1865269600589a483fb002c0fe4ded801637b2767c00b1f69342e0058d0a98a7002c6294ec580163e72751c00b1d453aae0058ec49d3b002c7674e9b80163a726fac00b1be9021600580849cff002c73f4e9780163a6a041c00b010500fe005803e810f002c04340418016010271ec00b1d2d010e005804293eb002c4fa4de180163aaa6efc00b1bc1306e0058c1a9ba3002c6ef4d01801638f263dc00b1ba131660058c7a9803002c6004bdd80162f7262bc00b18ad271600589c49787002c5e14c41801631625b1c00b16c52e1e0058b8696cb002c5b24069801601a25aec00b16b91f1e00587c696c3002c5b0494d8c5e3404318403d832206141e64033801600f401988510082010c04389430f921efc5f087d30a4a31044b28383137a25842c98fd30b8a170c7dd81870e4a18a43788751129a25a44c089529fa7002c01e8c4112ca25841c189bd00661efc4b187c9003e250c5f088510082010c7e985c90e4a1d444a990438eb63e2a7e9c8510b7e03a40c6888d10c23d827ddc00b010e00cc3df87d30a4a250c5f0803d01063a5c2e281810c5e1ae27c4c58512d1310601987c92106007a01ec961001600cc4a18881110e31ec00f866d12d2198c4a68633007a41b44de403d801600fc02185ed0d0a34a2019c033003e410c1c1803d13790e0e0058c40807b258401e8663129a19b44b486870c6600cc7dd403d801600cc00f803f008622244478f89136e0e0c4a69059112a3f4c4b485ed0d1626f42d089610ba6002c4288041007e010c01e84cf0b0a254c3648751037a072c43088630286) (ReplayFast.packedGroup 6 0x26c5aa807f00b202046308db5168620243b7886b0e5e0e641114db5868628946bf8c611462161404d849f095a01fc04088071e3a28a43ad84f509fe133c50e8dbf1b6a27f2630c0a1013e31826c9c68b0c721b0a6bfd101146933fe5aa807f010220243cc8cff0f2d35ee514875b1462351e3ed8814994703341b7833c8137026c1a18a2516aa1cb43d0809d173e28c4516858514021da46514d1189c61d42651cca31461093e0ff875081371d5c04d8a1d199e28d43b9876f1462280451484cf068628942c287df103613f41278740973f1e843df8d7a8137026c6a38a308f2b212c65440fb803203aa04ec7a10f9235ea04dc343144a17343ca8da1146a434450c876f145228043ab809d013603ec6888369141208c41b98379142227f45cf85f91472051432487df01821cf442485b29a231d5c6d08a350ede17343ca90d101f628242e6879521a228643b78a2914021d5c5aa82311afe27f40228d1104ca28441088b9f0e6628e43d082509aff28043b78a2904621d5c04e809b073617e40a28143018203d41b183651096213418a84250e7e16d450684ef1be6344450840fb9452280404e809b00fe01f402b8081208235fc504830d046203ec1b189fd01ea17e409e80f10bd2006c2724d7f86da28226bdc2511471340e00d8164998b1dcc5d34ca58ed2329264dc0cd06de0cea128c25114320d0c66245d187b64082138c4bd0b9109561f0887884a3280413882511a0628d2128ca09140209c464d8a290eae2d546bd85d1044a1d4426182510bfe17c489e89fc84a328041388c9b145228543b48a310eae1744128825500fe01f40408bad1e1a364c450839b1422410421790688ba309c43ab85d11af713c41a18a250d0a1a4450e8d6b0be221bc6bf8b8c8ba328046bd85ff0be227f450e83790ba23a926bdca0104e2326c5148a150ed228c43ab807f00fa02045d68f0d1b2622841cd8a112082335e21790a499371d8c50a427184e2326a23ac209047d09c65008343144a2d546bd89fd08ea17c450e827114521dbc66b84c30ea2089450483790d2217462e88cf89a2b07fc11f4cd7940211d42f88a1d068628946bd89fd0d2244d2138c5f1143a0d0c5128a151af627f402284cf1db628542f88a1d099e028404f877304e22844450884514121f646c24271942a35ec4fe84f1068628941c581cb099e0114095827109f511d650084751e1a28a466b8dcd1461335e1a18a25142a35ec4fe804509e216147ca84fd095a34548688a1c88eb28046bd89fd142a01fc03e808106d211d43b9876f146228a466b8a110732410450480fb84620c341a18a250b0a0114133826506c63e5427e82eb0426123c26680fa99af0d0c6118a2488eb0d0c5128a15140235ec6c98a310b0a11d46d18a1088eb01fc1cc8343140235ec6c98a3116aa094c506914908ea11a466b87d90fbe28a4881874e99af0d0c66b8a24a29328541a18a25175a35f45144d938142027c03f8081229228444508bad1b2545261a18a2506d2280450a89fd008a072c504914789e204ac09480c101fe35ac50e4d7b80fe01f40408d790bfe41046bd8a310ee645145a48a10a28b22847954d7b8bfe28541a18a250b0a368c508839d10de1dbc6bd8a28924f101444743f7924e0fda8a1c0e70b9145061458798a27f00640784cd5884e33524dac30d06c503ee4da809112da03ec07b8b46a27b3a9450e513b8fc6205289cd0d1226f12b47ca4edb9db628c289acea5141144ce1868e4aa263006c075512d96aa214a892c6911e8d33fe1a18a2500fe01f404086850d163b4c67f862aa23f0a84152845ca22f14e429986ca99ff148467f50db8d1618d43624d1f85d2234a67fc07d00ae33fc00c828b02c933fe03f80591286058c1464cb3894a13921c7c7b911110d0e50a8d1f071e28348968cff085632cc50c889f14620d0c51c83db14020bd47c88455140a447c708cd7913f934163ef8ffa871f44b46598a1900fe01f40408d05146a0e3c88f89fd1af241041bf8a00871f341451a912d16aa38441c78a1d222e214a1c7c38f196628646828a35068628e4896807f00fa02046b580c1141244948984e11868628e4040807f00fa32cc50c89fd1af241041f5805700b211442118cff113e28c404e838f014217ec3788b5516921e843d18a2d1c22173435c86a10b86030406d84bd0676250c185828b21b53846040807f00fa32cc50c89fd1af241041c78a1d141235ac1868e10a2634104897c3eb061a0cea88bc30b222d44b667f8a11114628d445290199b4228c26a0c8090f3133fe6598a19203217ec68f438f9966286432c838e996732cc67f86011a3d33fe67f8a111a824062891c3ef1a77194c43d4cff99fe34ec51a44b38ca212cc2d84cff813a32cc300809b068628e427880a10de21a14896839b028603d48918cfea25b01fc03e80812257410450490a11401448e04e84f1014232cc30086f10d0a0d0c51c845100fe01f404086a3089a3b4c31f897518fe2f9c0fd83d3140a28340a38d729a7734ec42d4b9385da2e4a68dc61710ee14043d08796996732cc89190190b9a16ac3038cb3224627f4050809d09e21bd43428d1aa2530e64893c76f10d5346e2cc8d1aa24b2d544025123996627f41a18a3916aa341451a88a3113e28445188a092242281489183db100a2832891c42f06ea)) (q (ReplayFast.packedGroup 6 0x355e02b8d5698b3015c62c4c0180ae30025eec05717b9315e02b8c56938b015c4e24bc380ae2f0a620c05718812d8e02b8b62971f015c5c74b8780ae2e1a5c1c057170501a602b806896bb015c5ae47c780ae1f1a5b0c05716c1457615283f49d830f3c1e481b11d81027e02b809f0026005c00a80430ea5456e02b86650cc201a28acc0e722af062c2e2515585720d6a812c057002e40928a9c42f1595454654d82311619453e1bb88588def1bcc37b85450b25439602b90e4a29b0aec15c835ca297015c3e3879898bb208462e502980ae005c8145149830a35e28a3c0b3022938fe0dc8e3ea27b13342bc84fca26b21443a88e77225b0b7c11f512b80ae19ac3378068a2331e743cb82db0519441e08b81baa203015c33386691cd638ea862c057218a2222685c057112e342a87bc69119013bc61188ef0a1d315a42528522a16f015c28c80690cbe05543154d79835e35e2419c6f310661bc284dc18703c5421e3d18a86a0d706e483550738eda1d3a835c1b10c55407e0ad83ce920f241c47f50198dfa1e021f6c3ed05e611527b5c90304313d560f086f697fb2ff41af8361109e02940fc88b29e9b187430b81a12135044e08980829e2b06d405f453b8ac214ea788c439062a0d9a086c10d01053bae1298a769d8b0aa418140af815e053a74fc5f50bc93a663f38a869cbf0a7c40c4e499abe29da625c601073a312a71acf4d14ed384629f85249b971a1c3614db386d6331a6cfc36b06fe296a6bfc6310c5206140b24d7b80c61a0a6bcc0b902c9353e1ba8427207d243e02b8013121d33967108ae70c7e2c024cec0cd07022672659c18d0845323e02b8015002e004c4b84c7b946228ea630c2df013d31465488a31147d027e02b809e982f293c5188ac6926721244994003865a000a288c7170a21200e1ba8d9e9003015c0c080688cfb200404688028cf319e4032867c87bb166c1ee4c0b9db2323a5fec84b216d2fae01d8eea977b0c3c5fe4ba38f6e38d25aac0391ed5144628890f6947302548354a35933e3c52518c38118a128b61bf8f54854f1f2c1534a298ae63a62512c7151d3d286638c90e8942b17bc80d4a1185362e8a506c70d1e21282616b8e5e940b15a46594a018402421a4fec0b917d5250e3888bbc89e3015c00a8013002e254a1a1c057002a004c00b89b684a3015c0098017002a27d2050c0571815027e00a8ec4813b0ffc446408188723aba02bc057142901fe00c821f18f5015e02b8a0880fb192402dc59921f9015e8808a3500ae02745aa87730e5e08445188a3918c2284403f807d0102016c820809b87d625b202dc343143209446308a11220228d4500837300ae0274278809f01421dcc42087d9013612b42d8805b109234ac514434398c228448808a3514020dcc1a18a251af227f40e58045228d09466308a11220228d45008373085e0d0c5128a311472094443a864908ae28640e58e1089e3015c04e8b55220228d43b9872f042228c451c825118c228441a18a25128621d43248a19141225b450284f114021d8c514496d86d6353a4a1cc611422250c500838b12da27f24a1ca010ec6016c51444f1a20228d402b809d16aa1dcc397821f09e2026c03f8081097a250c0708d6b09c6016202dca3114720d0c5128c61142231fc43d83ef12da27f40e5805a92db440451a8a31147231845088c7f140a2f9c506832110f60f4c04d84ad1af20e6c50c8357012303042dc405b812225b45188a3904a2015c60b8a2d0f561ea445f88e3220228d45028a01013a2d543b9872f043e026c03f805b008a04ac09480a501aa16ac11f8e49098128c602b8ce5146a28c442b4cf3885e2e7e11890a49463015c6728dcb14692876345894d8c7234a202cc23f0ea1015e04d894d097a2e7c630834316aa016402b8cf3220e223c44488af143a1dbc39788531b66080c20c8329128528765188a290eb6020404d8c1f068631845cf8cf3129a441c44488af111e12f45128585095a3b8c50e85f11ad62d5402c80570bd2214c6d980b32232106267fc32710a533ce4a68a31147244b45168c61068622b45cf8a251422161480c8a3519e60d0c512807f00fa020436481cb13fa35e48954cf389e20d0c512869119fe407c50e494d8136016c26084a100360d0c5128a19173e3184518858516aa01fc03e8081196a3b4c6bd8a2d225a28e46bf885300fa015c679894c9aff0d0c447888b09e222ba6bdc07d00fe02041a18a25013628c42c28a19173e016c26084a1196a3b4c00e8b5500b21e741468853078e253265ac68b0c6a1b0a5cfca31173e28b43d08343144a32945004c6181360d0c512807f00b2020402d8d7f18c2130465a87a1013a2e7c3928a310fae28b44038585112e3d942718d7a996b35fc050809f196a1dcc4508846996b026c02d8c61098235fc2568343144a28c42c28cb5145a44b451c88971dc2280483989fca25b1e8c1284cb598c22d5403f8059010232d4404912d0f32082c4a18329051932d66308d7f16aa1dbc3978cb522593b6e44b8888996b016465a8df38406088a630cd7f01362d5403f8059010200742508df318c244b44508897146228e412887a3145a2d0c3ce8809051a1dbc19082230e5d37ce04d849f1afe0d0c512807f01021e8404e8b9f146228b440385851af73c746bd4db59b263b4a630c01d1afe) (ReplayFast.packedGroup 6 0x2a1453d8a831bae2a1a93ac8530c5618a405e92729de708c477952739ab212840435271a37a17a2936d26d0c593a6674c8a84a4df2a945468aff2266295a936d23d0b8949ae36a86d7108549a60468d590c51499e24f84e2a4cb2c8c3f38b1ca4c7150c2c852619a262bf292fc3c310a5496e1188966966b2cd4551836b15992cd65968b34a4af0c3c76a5253994e223a928c1831af148f605a923ca4830c5491dc599174947ae5778b2915fa16648f5446790da119c37c446385a60b848c684630a86210a20fc06500ce107a8dfd23b20d600548df92198e1e1ca492851bfa4764904835801505a60b6417080a1003a10943ab870f0e521e6410792531ab20c8c8ea86292432060c0bf888f24aa289492b87730bfe218443385f10bf6122c8fe8fb524b246fc92d925f156a29b44e88ac8a4bf1f6c3d1825524bb2a9c67b8a5ca4b72a4454f923114b5496658c8a6f1542294c8488afaa4af028400a82d90e1e083c170801d24aa2894191879905a6111c3ab92570d6e1b549228857164a2c6c56f8b2120862bf292bc7570d46493290ecd471652487458e4d4790ae2c9458d8adf16422c4c2c287a31a8d49562ee84e2a4a700642e2923d23a9490691d801d24821c3c3949251002a05840dc862d1ab214642605251864e0b74927c285041d49361298f711571492e17082d90f3149267b8924794e22ae40398a8aa48b229442152438f46357a920c01d0982019429e9219a43248fe0dc81b10c59486600c9218a47b06040b2523ba3de48d291cc75704a62aa45568ab3242a2ad2919d233151148de1298abaa46b022c046844e981f0c3c6075233950a29fc543904314f548c617a87db234948be0a08143030e03c2916c6fd0e7946fe5868ab3158e46fc542522b95da166457d522995d61bf45745227a2a229a2912caa9155a2acc911d21f190148865758c9515d1487e5568599155548765a08b26a437059403284c0a43305943175217911e118c4445215899e2efa909c71519fd484623484651085483e1be885ea01f403c590520d965e217a8fecae123fa2c9a905caff0d222c52904cb0d0d222bda903cafb0d222c42902c71510a5480e2678af8a4032b1c58691ff94d6370452751fd95fe2c8c8218b1ca3f72bec8fcd1f10ba547de58c8c95163d47d65708aff19022c728f9ce9514a147c658c84cf15b90916122820ea3df1c3c67f51ed90ae2ca28f5caef23ca2c4a8f4cafd0d222c4a8f3c88f11120ffc45751e58c9216c28f1ca9315422a7c54e8dd7153547865418a8d15122a1c8858a7c9d23150c26049439d221f7c3ee894312a5477e19090628a6314c48004e9780d2146474b501fa1ca407a8eec1af0172046a8edc6651ad5476658e863f16053d56032806708413ca64528f54886f10d421b8b44938b227479489c4a2271c242f485e70ade444a3f4c22f0fd21cf212ec8a504b9475e20a87d1111530d61908c34a3ab3f146ac862e9d8b210c1678ec4a32301a48c69190a3a7214c1918325008547464288358a39f1c2484f51cd864a0c8c8de511b902a446c27a51cb8be643e28e4c0e721553b9e0a48ee6a38f0b7411f4e8b94ae2c9c7458b14a38b0f8471151c38b8e399c07551c18c66170a8dfc071149d46f626f8042a3770fac22b51b998c21d428dbc4df0ea946d62c986f89fb70b4c42141c5838a3f6a8d9c7ff0ffa243a8d8c845107a0ad418151af9206232a8d6c521223146ae3d18cf6a353137c27080130085469e00b8013002a26f28d2c7a3102d468e5f383af0c663f228d0c069233f12fc2e1519d80ca061c2c986f0a3371c54389803ea333158c27151978bfa44ac2e251959cea050a376ce75028204ec3768602a16f1a9c85b519385a20c1284ec54d112e4274243848303160e7403482af079a0f246fd81a7065219740b3509d8a9a0ad40348185007a0f2c1678327060a1ee414750778fda4272815d077205546460718356a31f18fc30e4839907220bc15e518d881a102c034518b9ad643440c6854b00d14626315862902b61464034490787d600b422a8339214e091c11c8907042d003e21786ff001d2dd642786ff16e9461e2f885e49c73101c71c4c478df2311c37751859116222433a8e6a9b9718d46e5400f87d60dac186835f06c231fc5a490a7067600bc0bd8539001d460e44b8ed6a303087c1ac517f9b8229923e7c88d11121f3c735517d87a632ea8bdc7a1193d45e6451886c8753213c1d48782a2ef012c53f5175850e00528b9c3cf0362059a8b8c3fd07f601a28b7c88f22db10248b5c40700d145a6446888908122f828b3c3551a920d6a865c89921953c963a78f250ea14596267869715a9443e152910ea2c70dcc18b82291951458613f83c8a2bf1fd43fb8012a19f433c38b871912a1433e3cb879d05b61fd4814405780ae433a870c05721c1439e02b90e6a197015c86550c780ae431a871c05721c5104e02b84128017015c0054da980ae36a2735c0571cd52f8602b8be09e27015c7894e3b80ae38ea76bc0571dad30ce02b8c32934b015c4d241fd80ae07f26f6c0571bd93b3e02b8ece9bdf015c6f74c5380ae314a751c0571d453aae02b8eaa9d3b015c74e4e9b80ae3a6a6fac0571be93a5e02b8e96802b015c00a401380ae004a00bc057002d377e02b8dde9837015c60d4dd180ae3742680c0571a01))) (q (q (ReplayFast.packedGroup 6 0x4b7c8ad85c1089615243ab87290eda4b0496283fb06020af414193039ee24c065908a7116364bf66e38aa2a58b118c96f866308961ca438e865922b622ac97f844d011605840dc92fd25894bfe04692631fb54bf614188530f3220a467d52fb96422c946c78b28a5830c8496052f9a4960a0c3cc879d0a3e202297bc1b5121d4bd654f87a315414b265b184071d9d33ee1e083b70579112e23185490e3a1ca4225924b19f64b8c964876f177239d432c85c1089e06d40d5844921aa04f4979c25325d72a3c52e8a7715662ab48488a4099f7007467d8a290372005a973c6210f2e15cc40452e38b7631a2964c44b0e3a492c23186330eae31a4331844f21aa215c5948ab91ac62a2a91ac37b1e0143564298e81064a020a67dc01b0a424b22225c72908c6152431984ad21aa06e422584bd19f61dcc91a92e70d4a197c00b806905b20b4c15e92e3231a111a973c1b925d5315e44b8c56a46b06e4351923525ce2d8a978cd29155148d63b787730d06063c0c8927906ba0e642234cfba46a33ec3ab928ca5df1a9436886cf1fb6005a67dc44b21aa06e423186850e5218cc3ab86ad0d46005c93182d905a633ec5b182bd110a3f6c974c85724232b7c5928d29162533ee86a86a319f6118c22584bd0a92435435186830322063c0dc86ad002e0b8493192350e520d7422392110ee948d6225849f08c64354394871d0a921d5c3b692e9249206e42239235089e463435b82d905a60af4976c65f00d14ba60dc86ad0142005c170875488bf2b4c57a8af915ee375c57d444ba1aa06e4231871d25be19642e085bb08961dbc97581b90d5a214c27285e918f2111c1ce8dbf08de3c12225c75725d24a34974846325be196433185c121aa1ca42a486ad24c61dd40dc844b19f649a422f8323010a113a974c46325be196486a81b925d24bae91a86b6a5d31db486a81b90e3a1ab405092a105c21d548e992a2a50f4b5c9438876a5cf111c2278c57178611b416c82bca5cb2bc42cc8afea1ab118c86a801b09424b22971d2db19ea45da96bcd6325ab2a246c78a86a47302843aa51bf831e06441ad50d58e52118c3ab92df0cb217042dd91bf21aa1dbc223923525aa13942f29238a1ab1dd432c85c10e521c742a48757088e4354926926908be0c8c4fa51bf88c64b7c2e086590e5215243b98cfb088e49a422f91bf06464b5a67dc2531572297453b8cfb15514b8655680ff14814b7e6348462a5ab117c96a832324f54b761078084a5b72aac0258a7ca5b30c545d252d7a4e618c296ac32508bd4b4e2b980169cb30a0400a87191cb14b461f083db14f14b3e42c8ab914e22c6c7a08aa2a59b46341ae444b889622ac7edc2e11fb54b2e55d8aa5159e2c744e88a72a59346fc31852c7811606c4962cd590c614b0e44b8dbe9abb39ac6ae52bb90ae4ae65778cf515f946fe0c281b102c9118e3ab91bf08c64aec38e924b257212f483592c3242e021c92087730ede20243cc83c118594b0e31592bd878630b295cd2c303724aec231871d249646fc3ab929f257a15cc00b92b924814b0e94f8628a58343941ad52bf954229bc56590a115114af63cd83c50c5d4aee83584630e3a492c22752b98ee634e295bd29f0982019c88c446388c61c7492f91d4a4f726c44b1801f12a2496c4a95241802627e290bc0130ad64432483cb6b24e618a2233c02f120d118e2239217088e49ec39491bf08c612f425f92410ee61dbc227808d010a35642c984e524d24adc95c86b70bf6228c23352b99ad617c405985e8a56f1dbc9369187256b17ec91c524188c612fc25e844724f61ca48df87572482113c0429269253b215c55c8b21253a2ca27c5c4f1234e007c4b18f8b12c1490623184bf097a111c93d8729237e1d5c3b6844f010a4904934924d0d464a9a934d18d1a970c946a55241a4f649a42274463888e1ca438e91bf0eae118c3b9876f24ea4ad493c86a324814ad693d844f011a35642568399255e0f4c8c684bb010a0c9422f80c125661a8c94091fd0b6a21e4948d22b0b324a42959d299255a4ac65918aa5163a371c53952ad90f619245758e2315d94906956924114fd4ab66cc804b25372ad490f8ba51565490653b8a75150e29f49208a8490bf17b42f285f913f9118e8df929b08c6217c951528f8d464a3291dcb21251e2ca242fc7570eda49343518f712475118e8df929b24f6113c04682dd05c24ab43ba927b089e02346ac82e1088e1ca43ab8463255e0da490892630d46217a957c35d247a18ba956c71d0eae1db43aa849f24aa138c2f18c03255747b442b8b2115be29c45928b1325531e8c65252a79ee24a2a952cab321df43bc52e52a38eae4922950c80704a147ae42b91eaa53f14f425084c0a53b2c948e28a8a9a8f351c8f6529b8e3a49d27ceca971f3a299294ccb11161a2c3c54d925b14d14a5e8c6835aa52b2ae4545830f075d4a4e55d804b151945de8bb8aaca5231e8c57c528f95be2c4c58d8dd716494a3642b928a90bf217c945cb2115be2bf490a8b1aa513008c4b95287956a1e8c55b5285a43e2ab45478aa915664a0e7778a40a5032bac5718ad115d2410c576527f9596375c562527d95822af45639043159549ee0458d59247d3c6e1878f1aa4772bbc55c8b2115fa2c6c545830f247549e691b927700962ad45548ab3156e375c55852779512) (ReplayFast.packedGroup 6 0xc8c6ac9321252d49d625f9249231a338c3528d59194332849574ce3897e49a46718b8f1ef70c8c93a4ce3a31a49b47bd8ce30ac249cc378832308fa0d5295bc4c10a4e1ca4256875710ae2ff64d589f314662ae45908b2915de2c9495c8aa315fa491c18a84390ca616647118fb907a6231c4658fad0b6a03045fe836906b949ae060835a9ef71bbc7bd926ca4c72ae45388b29164a2b342e88aa2a49b2adc0258a88a4872ad40258a86a48302e401f5087a10e2a2291ac2531561457e55d8ab10c922aaa7d8cab308562b1a13ec27904f9393e54d8691152d0a363ab828c9b4b10bc553482790ae47a2146c85715722c845948b2524862b3213ec08b1ab2246213cc7290e3a112c3ab82790eda393c25f82cb104e36947d88799264a09f4315828d26f24932146c8a505193ec63fb915f218200542789029246a25926d2c8270e3a393c16582790e521d5c92092631b49209e38e8e4f097e09e43ab882721aa49326d2cda511563ec2146c28d01fa0ab418086dd090d0a36146932305fe49ac2e25241859636943cc932504fa18ac95b85c52676490295bc6d70daa3ec213ed3531d4609f42314da58fee457c1a18015205240946d289609f633b143cc48278d4e18ac7d881a7104a209c37a4e4f84f21c7494f92b70f2e1e743fa891922e909e6394871d04f21dd4727933d097e1d5c727935b24924de69349378a6b749249ad9166a6f70da442c8adf16363fec57e53799d0227e29bbc0e50b894dd64fe85eca69303948cb42cb8a3e0b2a99ac27d24a30bec15e5203a2ea480a120c51f04813c3e7878aca88374cd491e42798e3a1d5c20d82791c9e494499ed29f12324d22928c4bf231a4922682c2b3084109e620d871d0eae4cf425f8d05231a38d41e9877710ae26ac5198ab915be2ca45898b1b164a2a8c2c287df087220543d78edf121a380c1d6881b058209e2682d2dd26da1394928885326e618ac342885715be2c6c57e8d051649494635185ef24a14cf694f84c1256e1e5c3ce933900ca006499e808b10114dce0c18dbaa6b70c8c19290d526b54dc68cb83a48837106c38e875710a60c8c19290d5010e4d6e042935aa4a318ac92885eaa6df022c99a86af0c554db696e86a7266a18aa96ec51f0d4a18a2901c79918c24b7440444f5962e2b6c7a7920309e94dae1d6819f02a14da65868c2f15ad4d9e57b8cf9149d4d9657c936399f229429b0c81b054220529afc3b3075e0b2413c535d87d62a9a9add0250686453c8604ee395262a6c54b85851dc523560c188d4a6b30e8409d4f9d955a2a5c56084271f394d5e5498c8115393b8e5498ee315394d565748ae319022b4277dc18d1df535565748a951aaa298a9a9c06302b20214146535183b604f29a7ced914454d364e88aa2a6972bd43248ae2a6934a7c95b933900294d069a08a94944b0c54551425184a228944fa5347846e4d160828beaa68702cc01f5341884e2afa99fc64916194cf60b291750ae618b299dd3390a324c943cc827d26454ce63cb82db0f392cb65968858a66f2bfc5788a8d17d2295a99ac08910123ec2999c08910114cc635185e4a65f22a437a81a703c54cb612a8a82a6572a9c2178a8ea6530f841d953278bd202cc71e53258e3245d43cc4fb182aa057c7d88068a64701a414680df01094c8631492d30c5d3ec67d88082a61748f41ad4e359b3238d2969c1b324794b163fd82ff24892cb65968b3514e93cfe79f8abaa4bf090c14882e29fb718b437881a724d920ee55d842b159d118e0098164889712b43ab84630a92112c41d8fdb0942128c96992c70e5212f43b9876f2616018c9628017089a398c34186a524bd4c7e58c8add15f62a849158eef14a54c7698e931ba6361f7c3ee8b16a63b206c58c8add15f638cc58f531b96321f9c58f530b8c662d8c034815b031e197c31892c10d0a4a6495892d518fe32dc22180170d5a4a044be845e996f32dc95f52a787320d5a7edc83b0896118c2a487731fb61c74394876f17724be48ad4fdb90761dcc22587570e3a1dbc4298329064e49ea72cd187261617a241dc44b08c618cc3ab8e5909421ca47ed8b630cba101c767883b115e11b415e83c5254d20ee72c844b25a64b1c39484631fb62d8c2039317002e127c25087570eda20ec977c6ad25193f6e72c84bd0e52112c96992c70946128423185490eae3f6c977865f00d2214c1e183b70c624c5c98cc6a5002d4c5e16c82d30579497e92f8630a5ff1e8c56552ef8c661a0c0ad92a78c621a149744fdb8e52112c72c92d3258e127c25084630a924a9c32f806925de20ee31883c507720af441d8fdaa54f1db423185490896396425092d3258e12f439487570d06056c0c7863125824bfc22180170d5a4a9a969c4a309421e749258b43078a18c40dc92d2a5ff22ac97f844ca62b0a0c3ce4fdb90720af47ed882925bf15d400b52c585a633ec429521990ae4bea72cc46325be198c32c915b0b82112c2a48757258a486422184450e524b043ba93151c9e396492053159ee24c4e5908adf164a2c4c59493118fba4c3e3d18c9ea61b2be43488b0ea6171ab44875219a58a118c96f915b0cb24b8c22585490e3a1ca43ba93072432317c1838cfb1859486690c9309889a4b1e0dc92c6a433023404492190d6e3634042530790a60ca41938e3ca60b1c7442952c588c6)) (q (ReplayFast.packedGroup 6 0x4e941e550cfa21a246486789651ea6257a9cdccff0e3a0b2c906939b025a3b6c225875709ea189c99893b0a74f1c749068cff025a3b6c22587572772189c99893a6a777063405f53b98c5e0efc3ce5331864e4cc2906c12d19fe4624141871d0f321ca4314851f2736483415e882905aa2022906ccff025a18a428f862b02c24624141871d0f3231843948edb16d61d5c5bd83fb273248344b252efa5de00529c9c685277133fe096871d19fe4e4a9dcc6ad05194ede314862b0a7a056c03453b5953e10bc5645393825a3b6c3ab89071f0a44349c953b382c20f429d8d393275f0ca442953ab9ea625429cdd39b025a4eac9d6c32718594eae9cd812d1db61d5c9d353a9a42e41048608c8f205242841a153a7985a4e961949392a7471f7440b53a18ade15cc3aa539f864e4e7638a8cf1047a00529cdc12d0e3a1db48ea8163272d4e6613f820ea72f214c9cac32727014e4e7b88964a723106c900cb1926da48029c7c30d17494e1e56d90f7161d49fe3b983eb1efa49fc55e5381810a021c04192a0a6fb1f7467b536fa2a62a82729c8a51ca54db6563842f15394d769ae8aeca6770fac7115335a6ae2a5a998c28b07a14c9617a92f38fba469209cc35b02720d52966c64915d5493e0b086a70c593fce98d8fb523fa32547118b189f6b2b6c58b8af91dc7133c3a04edb825a3a16190930499e3493c00a455d86420fe45fc855c99c7286404384f58f2e4ce44044279811a3a12096c2790e3a1dcc3b78e75025a4e043318def111e12fc4298edb10c2218c44a8e6b061617140c680b71fe603ac0a180f51f6a13d452e8ab3154e33cc54744f59d1e13d47888db319c63df227ac4f51541338e1188db314bd13d652d8f91152111fe952841b163229ac56390211539106e94c84f5177e325420d91f115f5106e771925b0462133c532412d84f239d43b787730e521c742568757270212fc09692e30b82456c32c841b19c63964678839d1b7e05140a0847908fe043c15e8e3d05024ad612992a4a4d338d458e8a73151a2a9479f8f2c99e338d49188aa914ba2ac455b8cf1148148c60258a8514b228f453a8e9584620de421c835e9cb345dc1298aa914ba2acc55b8d87151d338e3b9876f1f6a012c52e8ce315751af68508a8e8837106c1cc92cc883718cc9be92b72172214a096d381097e09e43b787730e521c7422587571d2a48c409692b5271a1712096c12d0bfe17c49c3412d8b8a0b2c06084e508364dbc99885e9264e39648a3812d264a0b541ce848107a638d41298a5d14ee1af4547441b8596106c3158e7524d21adc0d681b725e60e740a152698596106c31586850182164c451936d0df2077c0f0806901d6004c99d93350fb20f4c71a917724d2012c19d8a5d06da2a3a934ca7b1ff62a12918ce95270212fc13c876f0ee61c743ab926925623dec918538da64247546ac938b811648f295ac76f0be24ad2918ca5d15662adc5539231156949a616584e524d217c46b5936f266217a442988ad18f24e26097886ca4d349a42ff93878bf64bca934c2cb0eae171420d862b0d0a214c05b832b04161e643ec91771ef62aa47fd8ab29ef7012c5428a5914f2274453a4e95a70212fc13c87291d2a0e64934918d06ba0d54073830b21720c8c4a78951137a26c44ab843920913a569c082790ede1dcc38e8e951aee3dea936c59301161594936538595922a7c58b89d114d93dee39491d512324c8498293730b8a219c1ae4d77a6720b2c6bb4e9584f21c7439487730ede4e043ab8a0526fa3564045856b0ac23dec8c38e950b7e219c1ac4e958b8a43e407481e30de222b48fe886d06d23e7494c92a523c63c7c747831516d23a529becd431d024df29c0c7290e3a2ee494f8c690e3a4e029c1c60120654e060329353a6a6214a9bfd2591511496e56d925b14c14df64a8894f136226dc4e88952a6f34cfc574534ba6962bfa9aecb270c922c4299fd33f16394d6e1ad8355073603b29a9c62f123236ea13cc27926a6198c634535384f2152431987290eae31a42e0865910ae2ae45948253265e4cf65f38acca65f49a494b832312c94c8e43d92d114ee31fc5535313a5a24d7453b52b7a3fa104e43d88771b921e8c55b8be7159509e62098279111e0f4c6678ab9262612fc8ea8e6b1786051c5458acd061e4ada989c71d253e18bc48c937310a54ade21583aea53b43dc55e52758d4618a2209c279111e49d43b68ccf157229c4592929d08264aae2078252a53b223c1e98acd05ea2ae44f28aa2a4eb09e4444888f07a61c743ab87751882209473e87990a7a09ac735920d15722a2c566842b24c30c3c1d6427d96422efc58d42798eae09e413e876d2437333c9804f1f956a2c8c5878ac914da3fa4528474b8bfa43e220fc827051b3c7c42b8adf24c22bba13ec27d04f2112c3ab828d083e1d2c94e51cb8ade13923a5c74b0eae4c4c8e5920e8e971a8c2f7926d1ab215a42f2441f851a1ca4260874b083d22a612a8a848e971d5c95587750982019c032929f0eae1a8c316923d1af2486c6dd85ed00321d2c3a391a905220b8c924835908e20d6a20fc54300ca4a7c3948757083e22a494f926319424a4c12991e114ba338e54790a1154d22a645486a30c5a1bbc2fb932e851b4adc3ab92ab097e0a34394871d0eae49d455c804b151649a467189650d4a) (ReplayFast.packedGroup 6 0x47841498c57060e0af41e9847ea3c3083420d8663194e0a443b787570cba2d8c7da84a304f24b9c73a801b0cd2188c22584ad080e2fcc7318ecf01e239e4430886302824e427fec48710c612027dac20d0c46112c7fe441b994e0a4410686210d0a152438e876f1f6a3a1c13c879723c2106c26051e1841a188c22584bd22b63ff609689f9058e0ca473f4fb585221dbc38e8ca7041a18842a486330896196432f86a50d4e1b4436984c100d213d400b801d0cfa3ed495b82fb090e090c15682e29f6b494c7da4ca78ee60a424cacaa914c22b6454989d115790a461068291132a19743428633194d351e16d82d70ea9329e3ab92e8932b351c106829116c6329c93f930b057e0a5432e8e8d0d0a18cc3ab876d1882333c4d589f314662c4c5908aef16362b7c56686fd0b5a395c82e89950d892de62038b7885233a346a38ca7041a188c2a48633089612b43ab92110d06063c0c58191052247ac98588a70eae128c24f87291ffa47841ae836910b24bea8f0d24d2526363c9214ffd879a35cc16b82cf05b647843aa8487166a4872148d21124fe351c653930b041a152474686830322062c031801d0c46112c3ab876d25660a449de8ffca56735cc981527f9d1a1a143ab876d051948463ab84ad041a18cc35192bb1d1b12f46534d47994e128c1068621095a1d5c99c930b1a8e3a327acc757175622bc7ac84809d1b18cc95d4d47994e083431084a32672090400b81ad25722d4c342863308961d5c2e0915b0cc60a0c15682a905563a3445384871a8e0d747acc36910b24842746cca7041a188425193390482005c3318b5322b60aac15482ad05064c2c2e081ad16861f64342863308961d5c73e87f3090e351c9bd835c9a8f4c8c5948a8d1eb22b3a653c20d089604b42a484c10c464b8c8ad865913f20b1c194939a93f30c9c13f83d086131d5c982832713f10836106801b0942128c5bd83090c512dee447862f1232214c1de8ca6861349fc6a3820d0942128c1228b7b08964d4404484bd061212843ab87290ede12ec46a8e8d255f4ac494c92a5256637241ed8acb158e375c55e4e8d8732463495748d58ede49e2184d3510942007400d84bb011a164c3b788d50cfa18bc746806305220c249dc48d58c5e228c74688d502fe219c37c53518d0a4ae495f84bd08364c2e35686af002d4afe2b98806a5731a943538016a51f201493b527da4fa2b2293fd2b9251e0834250862f1a8e128c1228b7b08964afc25e801d0eae1dbc982867d04860c841e382e305ca4ec4958929924ee49fc95652bf8d0a128448c80170ae61ab425e841aa5734a3c10684a10c5e056c48c8d47094609145bd92b924a64afa32bc65715354b369668b0ea57f1a1400b85730d5a106e251849f003a427c3ab9299095a106c58c8f3115d24cfc69452b9897a0832931c32107f20e64931528f841a128448c86a5002e128c122844b16f618bc0ad8d4724a6128448c86a5002e1a8c317815b1f6b00743ab876f097619f41218069263609ec17182e5056647f41e48321257e205c3d18b1714da2a7c1188fb4a4c70f241678482a4a71ca425d920da2e24834034520f84f601a28c9c2ff090d235646a8e8c9a8f1dcc5bd4bfd994e4c2a5bdcb7b041a12843144b7b841a128400d8b7b17fa18bc48c925299432bbc2cc8afc97fb08342508b7b09460914225801b094218bc7468919194e128c24f84ad0eae1ca425e93931a8e2ff448c92491942498a5fec62f02fe018c9908bfd24ea229c243907d23261d525fece7524920d741cb8607241e47b457792b90ca22ff2907d1dd26a2483a6a3c757251e351a9c9c4bd003a006c250862f1d1a018c148817f1232329c3ab876d2726005c9de928d24ea3ff642b8ab916522bbc5668ffd16254ef63b682ff090e20949dcc24305c52dee5bd820d09461284317888f276f0ef4429525194f210bc53a516b911e12e48b54b7b841a128425182450c5e056c48c8b7b24a14c6687283c8a4a31d5c39484bd097601a47428f7115162ca45908aef14e22a8c59287a3214221dc566864907f6483498c8b12a41b09ec9285203954610bc56651619fa2290a5bdc20d09422464317815b0eae1ca425e876d097601a49c9801704f60bf48b082bc85972a2c5388acd21422a8a122c91905964ce400b420d825a480c106920d0c5218ac48393b716f635641df9205056e023438e8244a7632c3c7a78b1f274f4c6c40d539d962e2b6c57c931b185d4836096820d24063e143179161877a4c1267fca9f15f23f44528420da40633fc096844b041a241c9db832722c10836906832707920834429520d9f0a44344b1910d0eae1dbc4a989511b8e26c2901ccff025a4e9c9068b6b0c5218ac8c48b7b02c20efc15b87730a3e04b49d88719273a480a9d8c7730a3e021469c871d0f314e6e71e8e7ea41b4e6c9d3844b025a483467f871d0ede0b2c8678c2ca74f33fc096844b1bfe4e6c44793a716d646240428087050634e45f853a9878e1e7269fcd3f0f394e9e9cd844b025a37fc67f8edb0e3a1dbc1658d77253e14f431383cb079a0ca41c182830512020c35b8069060a4ea42fd86a111463bea9cdc77319fd483650c8627266137fe1938dfea19f0ca41dd8d41810a350267fc7290e3a483467f812d1db6112c3ab93a72736433c193828b1c12083a867d0cf0c4e)))) (q (q (q (ReplayFast.packedGroup 6 0x35944179171231218bc3c7851f1f6a417c2219024905f2d24566422b8456189c3d08757199e2c6c59086fd164a1f6c594923b1b1e18cc94592750a021e02165cc9f16290a3693e8b49246508ae31387270eae1edc3e687cb183620bc418815b059645c4980822b06422d2c2ae8e3f08864bba115d17102b64bfc0dc84430456456c3178fc5002e1492115c6850eae08ac351828ca60345c40ad862b0316122c1b4885926014bfe241848703b60e8a165c75705964b0487380e3074908ae342875704554bf68ad862aa5f72b84976cad10c922b5a974c30d14f63bcc52c52e395c2133c57f52df8786146c31852c9a592222287dc32921f54aee493822116c54ace29084ab0f2e4abe2b884f4a51f456c2e448278642058c4138b6aa51b18ac314815b0a2a01a293fc63310f5494e0b18b6b058e0f2c318915b2432064429f86828c4f189c3ba5249825a1cca921c3fb1c124e62910c6ef08f21bc2313cedb0e16411c8c9812d2442189c812816103724cc440281b90e660c264ea83090445189e9108edb0e1604b43ab88050c4d46461cb91908c4f1c2c823919313da2d4c3ce8627248606e499893a507a1490e00a801327564102910cedb025a333c6ca870b2326411c812873302c21c2c4ea8b530f3a488428c918913aa48841118069064e06441e75221856e08741e7832912c940960099024a43700f434150478fee411a709d24b1c25486632d92eca3db17dc794490f802e243c84451938a3e1fd43cb4faf8886464a72bc3f11f5d09f61f8887a8457215c4d589f314662c6c5778a7115be2ca45908a8b1626192464a822b1f7a09f46618e2f1cae13243d58b509eb308849604f01858e456a76dc75724353a3628d80169af7019c6bd4db794d22c3c6e38a9a994f2c6c5778adf15fa47a46894b2d852217b2414c291008617b2413c6310a7e43942aecd73079e0b6414744e786da0c34697447f81fa01a2165c2cb08972c745398b29159e0e3478042cb965a0b2a20fc2b708450c2615b83cc85231c34387803e825b0a4c3b7812c841b005c0b08630825b0834184865d0526107c096849f0cd20a4425086311af2006c0b28bc9034e0224045801d16c61524319844b0eae1db49248e6b239e201c5a982a9104e3d6220fc20d06122d8c20386630cba19a414982910a921d5c394876d1d9e165c94f84c1115e18c400d849f24a615740b080170aea1f6498283c7057a0b947b88adf164a42b458943098522083422587570e3a0c248ad84bd025a3b6c20f86251d1a0a0c653441f841a0c2414984bd025a1c748ad876d052218c498a8163272a4c12184c293052208342a48633095a1d5c94f84c10036127c31881850d060c246bc816517924aea184c63102c24aec2f285f71b6d0c1e56683eb15150a4e106830909ce04b4148841f0cd2128431885490ee611fc00d816501120c1c00e808b16c61ca438e84f50526357415e4309841a1524148830909ce04b4250841f0ee6006c38e863308961d5c318818502ca01a4341808b034e13d441488a30dee219c24282b3091120a620992b0883f0834414865d06121d5c20f820d09ce04b425088290cd20a443188d79093e17b27f9ce7526b12e8e5328af715f22a5c118922c9053139c09684a1052218c400d820d030a0594045871d0c661d5c41484f5243120a6273812d09420a44318801b041a06140b281a706121524034849f0e5218cc22587571fe62e8c5a18b5310520ab424391ed10ae487699e8ab89fe718c494681851af217b241ccae70b0a2b42273c4e70e521c741848291041a152422584ad0eae20e45dc8e75253e006c24f8631030a0584034931523ee3fcc32e847f080e079c767886110c6217c87f93909fe7061400d80f10cfa39d43ab86831d3e47747f99171241a005c2ba85770dc21b9c09e8ffd263e0b949d351f7a1ca0c849ad4ff38c663a1641291fc9073139c3ba48378dce121a412c87b10ee4b544fc83eb25fd139e3b9872906120a441068549253e130424f8631030a05840348e8509ce101c7678837104a47dc41c44e7861208342a4929f052218c40c286830e3a01a498a863308961d5c27392b11fe62b1c63f8a849fe73dc453892fd16413e2e5318231152927e65438c7f1591139e452830122e2121c24181e107450c2610686590612198c8ad85bb0522152422587570e3a1ca425e8597025a27e433e8e8d02c618940b0921d09ce3e2c2ba808504f60c9c67883c9044a0f4c7f9521da3d60c9c9824f8b8cfa139c2ba80151f150c263b98308a4234b0419082ab2631433e535936d1f7527e698a82830c4a147c4fc82c7219e0f328fbc27b25bd47ae021803f0bd53a3631889f9058e0ca49394309897a0c240964ca7a2b61e7431289f9274a0b1a46ac30122e20af2184c30906524c1220dc2ad0f390a46746841b0d5e1ab43518291194e083431186210d0a1524319844b0eae130438e87290ede4c1400b84f511aa2d8c23f8b79196e26546949298a3c3298c5748a950462488265bca6f16322a8411891f691ab1dbc3ab8683031e064465b88d506ba0e649574cb78322062c3198757007a0c841678ffd25624a649478c7f196d3ed68b883cc98a72b6c58b8d1315d5128e5548aab1a262aca23fc89718a5106e106841b0cba2d8c7da84a3003a09e46538291095a1d5c394876f25ce) (ReplayFast.packedGroup 6 0x43bc65b931b0cc2456c110914d01c216f443688ad231a118c6ad81650e6613a43d08a0d0a02349c56d8c9f161d1ace38786b2a29b08848e8914d0e6551661498f132905118e0418087010a118a877c6590bf6170a7c4c5991bd13dfe7bf8a689aa71d5c7c492b121de3e2411594790eae068e0d190351d3e130ca2c8d53273b4e1455a41a3a8b24e7498d94590346375c94c41a3a8b22ad44f58a6d28322c3c54f8be710f63d3c21c831504620f941b38eaf0e82206c69486cb03460de426682eb1471516658f8a6f1b8e2a829cecadb25da363a877cf8928f247f47c4822b28f21d5c9ce945921de4c6ca338ba3099e410c5759385153e16649c18de914a1519e55b8b1f0dfa50a29ced1f9263e1bf43d194851bae519a1d4c7a307514c7e9ce8af910924e1a8fccafb2456481c8fc4f8984560a4ca3c875725de3e245938aff15c229cc6c38aa49b0b133c6c252ef8e16452497790d510a617e48e98c790bd93e26a3c8f8904560a4ca418f1328fa4c7c3ef87c3243234843d0870b0eae521c5548d5f102a2af42bb81df1991521ea3e948725072ab490f9283151d521e3ef947d0eae357ca438439062a205404c85770af633240ef8ac114be51ec4c389cf148616641bc8b74a90f2a44930839900ff0c8c03f547d8736180407181dd1e093e26a3c947d0526520c3d08f89290b4bb443b4f898f421f7c38582930eae4bbc7408853064a3e2440a54838e161ccc9598221043e446428f94831a860212a41c809283952065738ae328ff1a447fd547d95f648ac56e90f7162151ee5318cf7157d51e63b9822aa8ef0de47dd504b8872412aa3ac5f1229151ce3488ea4a8e3299456089d1152d51be3008c0ca8db0784300814321fe06d4242546b83fe0102a34caad15562aa4a308ab0a8cf29a457a8ef315355196129915f264545268a485e69cdf39bc8c354639a262bfa81dc439207551863488d12a89f2afca278aaaa8bf515c5d1545d80360452809d0131555516e2fa8c03229317945029148a8b3298456d8dc71525515e3f38af8a8ab1f9c5755453985e2652a28cabf289f2a544e88a62a89b0ac415b8486a8071f4ca01544b86da2a2a8a4c629229218c2a24c7d5043a1ccaa23cb63110251161108732a4bb497455b54438ada14925f7c5c924762f845f7888ea8832c645658aa113a229ba92fc01d24be3a32a1fcbe1111e1ccc15b8418a87b2be45b48a50a8772c3c0e58a5082cb022c00d851b02ca18c2a1cca9514ea321451f54379e261e2432f81550c5950d637f84b49b8702e46e186310a7e18aaa19cd211af64b3aa18c2ab16a54b3e2908d21259e46b2a17cd8f162d356e4288d5aa83b1c2ca0e4d278dfa349aa16c66522b63c4c7cb82ab0f31277628f89dca85706ac0da8142a85348ac6578aa0a69b4d3458d51938e16464a9e6cae9267e4f32a13c53f0c6150965558f8b28473abc54a54218c5617240d8923ca83f18ac91e85c8a83b1e645008732a7bb289c9ee8a129e03188c780541b9af6209aa0cd2cd1645488e5678b15154a2bfca0c8a5699c32ab49118aa888c7118c00b8ce0a833072c092541783be1bd2122c7170a420912a0ac79910a20f4291dc0632475504e57f934b15822f9c5565411821e00faa07cc0b19f950360cc81cea8174c842e448c5918a24c2a04d06323a9501e14190faa80b058c04354038cce2222a00c51922d94ffe07286a0a7fb1f1c4474e4382b6390c80f5101a20243129fdd14d22b54fe6145820ea7ef3e9c5ad53f5830e06241ab53f39482290c5f38a569aaf355c44453f18156034a9f7c327079d3e7e0dc8f9ea7db0b641e553eb8b322a52622c01718894fa68b88443090d4f9e00c80ec83eb24340fa53e588563c6a9f1d10d13714f86558830f15054f7e569869115ad4f7604c80931436133c27e53db899e3a929ecd17127494f5e12a8ab8a7ab28142f653d3810e14929e8c87704aa457a8d6c01d0e2e46b29e7c7170a4227729e6cab327972f9c56353c98a322862929c9b90c9225a278ac32924a63c5400953c78e2e14848c9904704194f160ad8630a03f0c8480f8068a78731fc53e53c1871632ea6fac719064e37d29dfc32924a54ef68ad9188a7730c8487293a4a763025404b845aa053004c81453ab9cd6223a12fc65304bd4e961e583c902b64e924f0c71713c14e9e3498695168a22dc32783ef10f54e9614180688e7f00ec01c873e9a770fcc69d506f8ca641bc43d539994ca1a44534539387fe22429c8c1a726f705fc0f143a98752388a9acc58f00d14d4655987e715694cf612a8a88a63303842e45303a60608845b19050a6070adc3df870b043e39ac28c9118845708ac3ba5301963e2c3c7a7881498831a9c315422b999e08aa313c691158108ae11587c90c4e310458d8ab914e24d3456652ff8ca6194446352ef8e1614849598d21259f18c40c28f12845708ac3ba50e18e4e1f04870528b8e4e1f04789918d1db7038c1ae49658dfe1cea418d2fd22b63c0a1b8ca7b06e22a4a115cedb0f6e1c2c115829310621ccc110821f223214846678d4312c949866a189b0a47703a4947483184561d5c6678a8b157229c446c8a7115460db4967482f87c24982149c725052508ae313872704561f04789882f02b60c8487291bf1c860f3a417c62704563c4c3e187c102b61e846678b291516)) (q (ReplayFast.packedGroup 6 0x4a161a48f2b07c24a1451f89b314b54a162cc83491e5610e472594b488231044a484df1a4163cea208c34928a210443858df115562ac47e4c07d155937c6942945108221c2c1a48df115d201f45864df1a8a2104438583490c1a37c42cc807d1336288c54d8b11150613de21c83e109ed37c653e8a9507c251643198fc91be1104671a929b250a4b5c4cf89e715d24de42088b0ca5af4b5c53e8aed238a2baa96bc599174a506496b54b795ee2bec532875d1745514671a8349297e51444cf89e715d24de45868af70823104454254b194fa2a548099133148d514671a825329854a169a58d6314fd2fae5708aa51dde295a02dd2cb00b652dc9428beb15662a9c55b8a8f0fbe10bc52e94298eba468e1188373178b2f146954beb8692016ca5b92850d76468c5638acb157e261c50789cf15822a447878599062a213c37d86ff0e02297c3ae82311e221d040838105099e13545f588b521fa0bac4a086510b0e206a8d1c34900b652dc94291a306d239c4300886ea3470f6c8d18e8f10960c54a148d2d14b5468e74783db23454a161a4889f2826531c942846388c6433e5638abf15822a445218d371579118e7388f9d28a216642318a9d062a433a231d4c929622da49c289951096296c3f3876308c5532651f89d114755146a288ae8a98f18041cd88709f9f03345f48fcf068153160258a78a96f52dc71a94c71306282c55989cb243e2a9c53b94c5151d531e30692d1298e2b1c5658abf130e283c5608a9114f2166474784f790f6194c3288fb704aa231c478890d09ed531ea6394c8a99708444b654c980962a12a63c04b14ea274452c54c5801e213aa61d21f174a2ad29bdc6f526f618b2a5bd4b700b553062678763177d52fe38587b7297b1cb4397929f04b552de1a494b6a977180443454b9a9420dd451e54b7913e21ac4348601073d52d65d28a50a9670ac4423405b80b6524658e948da91a2bc2a34c7a11029309e3ec881a80b74f34a348f7f0692016c61347b395ce2b8c55f8ad107b610ac34890f7109a52444f8857f20aa1ecaa09c70b0f6e1cb4397929f0442087c88c405b8c92016c3859412a963213c37e9384a95f087c5c254ada53e51e699c8a010f39016e5f3864900b62b02a09c649282621ec5f385991b924b645484c2795ce51e43198c26a7c34f849688ac507222a0a7e7c2111f9d52ae0c581baa9532da452654a78c6616c2a52cae7157e40fc52354a3873621ba6d9c3151b653cae45186011e5513de18a8df1109e0eb427b8a11046e3c425b4c42716d152861b5836f1485527e55f8a4726822a545718b69862a0dd45b4502fa0aa40baa3dcabf268251ec54a549d953627445345487a90e2aaaa4dc64926454f369e68b1ca9330adc0344c278c56051c61347b3931e285c46388f1157e4d2c348842b26964bec9aa84cf109a1ecc2ec4c278c92195c55f9341062a309aa4bc0b5030203b2a4acd9714b5524e185884d16e60d5aa48d4791555523e9918abaa91b2bfca45d20b1a262b82a44caa514e640ec52b5487a6825092a3dc375207d51e6578947797ce2afa9e5cab327962c72a3ac54d0a8a211aa33ce0b027547d690591f4a8b321ec578434984560d248fc8def0cc621842e2862b0b86060409687c7271947e6115834923f2225432e8ce911122f84a29c1830c5547e61a4822b05261d5c8fc914910c23b3c9418ded16c60adc7cb92b4a3f3315c3b9875723f2493493694218fbe094c52e8aa9156242bc55351f998ae1dcc1498757273a47e498f8a6b161a2b1c76882f526394c7e98d931f0dfa118a9cec7bf29054cce9419447110a356a941cecf280639aa936c2531565412611883731951396644991d716c61f3a1a4c22b1cb20d24559829321de41240018a84a09308ac1a48e59052643bc5868ed128f22c7458c875720922c5c98d8dd4a0930a4c72c923b28f251627edd26d1fb539661a48e59150a51e41a4804b15653966a3c8349163a2acc58c822b0eae396458b931b0f4641245358cf7158e40d49c18a4f153a0c5421c9476a0932c743d18757161a20542c28ad89cb351e41a48ab304562a7418a84391cb20a4c9778a6b15ee5164a3e9049149d39661a4947904562c349bc82931da24bbc6778af69bfb0db41c28a3e96e337f4a3d434984563964a3a8e590456516c1a48e350456396414994790eae49e41298eeb249a4b6c38587df14ba2a3c5548ab122920db42c285f9102a29043d08b711a5d39661158293069251e43ab928321de3962941c34928f24a4c1a4822b1cea51e43ab93332506507ca27924d22ee1f7c9ce804b14ba2a3c6c28aa8a507508402592831551508671a923114ed507e451860103c20e7437b808b21fd4e762cc8a771fbe296453c8a7b12f6270c50192d10856357c5f384cf1bce1ebc3d68653109e232c2eb8f990dfe0ebc05688b8a667094c8bb84a395621a4425142cb95c2470416552b78c5618a4502885ea3831f7c593514d81164cca6a9cabb162a295c5678a8d107720ec03842e385f60b8a231d45317450d261158d53052648eca3c947528b20d24433839923824ada1a4d4791aa60a4c91d822b28b21d5c8778cb70d66118c98c85c30b9218ac3149421283e21842ff8dfb0a02020c386885306920d2c2428733273a1e8469344638456354c3599479052648eca3a94590eae) (ReplayFast.packedGroup 6 0x2acaa23c013002e511aa6ec5af0675536e0098017002a2582a23c01513711f6e3ed8aeaa5d347e434280032449210e15988429be71dcc6f951f980b647e458d92e9288e0cb492354478dfa2c8419694bea72b231c46588b31206031c19d833f06fe085a214c4291e354ba602d8aef23ae2ae2921c0cf0c9616ca8ebd25715f923263f688c8a1b33ee486c41fd912a07f25f7d44717dd463e1949242910f221c731518b8b36463a861c05723153a766f78e9c98e722648eb8dd10f9d271644e89c518e62f0a76cced9218538063868e009abb45b46ae4e439c8601a278ac1631e29003e01c800e926700ec4994f3790964ba20fec5fb03f9135626a8f36a48721449ca4d398ada34e22aec3210ab946761939242a13b063c8ce4887910e4272668c32119a101ce1968072a86f1a9ca1b542d8e1650b2a23d4472505498e221926291ab019c46a521180ce48429c6c5c127194a462d5929099e30c9c67847e98dfa1fa289ac01d22694ffe2fe93fea6530c3c9945217a42e2daa8c5c2bb23153f9e2378fe69d371c6474d54b988a252e2a24c70f2891536633185c2966b0cb459a52558ade49528c0c3232301422e295908aa1db170487642a78e120a9a9b9c3bd26e536762508d9c80af0aec02b4ef79dee12d2a6bc095012e1172a6ac7bf1f9950860e186c4a6a31f2444451938f6e464a6f6c0a726bd016e02d8ded06924c7e38587bf0e5a4526a56872e9c0b1c2c3df93030e5d37b67028ded0bf245226f6d42100b637b444a889726a24c7c559899f13ce289c5748b0d158e2bdc58c8fb124122c5c54e8599062a16a42e9908320ba041c082862b028e0ebc1da83d704e609d44658a3509a222e298fc05b26a237b444b8895299e4c7a702d421256e38128bfc60510dd381602d8ded112a381402d8ded112a225c9a88e8f28a653545608af522fe2922a6ac05b1bda225444b949f0b32535c18a94d5296b52d452754d7912a2a6c3489356a9ab2da407f85a915894d9e9b38a9ca8a748ac57d8a53240e3c9aa10d4211bda016c4408b630cce0d241109452a9532b14a548a9aa84337b402d8895112e4d4492682531566533ca1054c38eba371aa2dcabf14fa367ca1254538e5e1cd4a19c70d09814f2e3ae8c949bdb016c9e58deca7c30e7430253cb80b60d24333866916c63b3c5f082b718661cd43868c68a6a3016c44993510cba33a44449453180137ce4498ecf0f9237cc444870d16c60adc1598dab1d22211a9a8c05b11260d249a888931bd94d46333866916c6300444582b31fb149e61cf886a9fb33f64423521f8c0a21a2702cab1155a487ca614df3a8061f2461944a39c0a2b8a0d1c75d0e81016e02d945b0946068c02d839906924bbc93c870b28664adc4298b851af637ca977d4bf24da094c55a8aa926a22a3c52e86fd250d068e9e593e125de534c9e5805b27c24bbc0d193cca5df4bbc02d53e186924f2ca0993e129a32c74a32cae125621d8c53953e186924f2c251941328b20da49e6949127c2521a9e5d465246d128e1a4886b2796228425194d129a72c745938ae10eb64ac2700c72d1c0212aaa68c34910d64f2c45084a329a24de4a17d42f1631534602d834927965344251c05b069221ac9e588a109464bbea1992b718d24bbaa68c4a310d622840d1c1a3299f533c3b1875b14dd533e56e949d8eba29829e5d2cb27962ac4a48cac5293a2c329e5c34910d6128c4569413279651665548ab314ba1d8c95253cb8692016c43785f9238a19249e5834900b621bc2fc886b094622b4a0991c527c31924968d3850dfa1f9c5f38abd1522297c943c7631a5547165558ae7157e291c1ed842b0396115c844c38b14c5128e91b834910d6128c450908925a249dc9438ab116224714587508980b60d24385943310a62e14101832b017a02ec5f29088a50f192494352d180b62aac53e83e1256e18cca2c44a380b60d2443785f90946354ca4d8ab127c2293265ccacb1462294a251c05b069221bc2fc8af115562b9c55f8a7d148e4b44208c1cb070232e202dc34900b61044251948191462f4a96bcaab15d22b8c5238a951f1603fc78844a3a9220d2402d841107324b5c87184a315ee4d2c57d8a97281f1f7c4ed8a1b13262ab443d83e307ca363c43b8af90f421eb4385872f11962994110875d1a563e648d686ff137a028c45c4e4b8eba29a24b5c84f1a2e524a251c4a306924b5ca6685991c962c3454e807d062a25aa725c34900b64b5ca6694811c96047422887df281e2b5c3ad84cf244e1d02a40cab729022c62a66cae929932bb4a28d45115a1332e2d28ccaa1c7087c871540f9f7219243488bcf13e2503a725c5991c962ac4a61ca8f14821a4467c4e4b8b32392c54e920926cd392ea618315147e2a6c32b8e4aa987166442786fb21fa01f432b8a4d087203fc2eb873906cd52062cc8b11154201f418a8ba50e162c7aa28c7df0eb6520296bc34900b62e9c20852858a921cb2776cd2915b1392e3488eec8823016c1a484111e56392c55d8aff151a2a9452b836f212d392e1a48f2b1c6a4a1472583491e5652c496b8ab3151e290469b8aa8a5af0d24795929b9c6a48c2725c3491e5638d4a5f8e4b250b2b8c5568a9714fe29241f08c9a9c9738d494d83491e5638d49428a85153a293c21c8e4aa50b0d2479594b10b3238d49428ba5150d))) (q (q (ReplayFast.packedGroup 6 0x1edc8c9872f208e1e5c3cc8c450556058424d8e970652167471f81b72775134e42a8241008e1254a1784d3159e1f9c4768ac90e1601f2269d42f008e134c324859921523a647ef870b0ee643f2269c8550482011c24a87d923821dcc9328e4128e21edc73944958fb237cc98d870b0f7e1e5c3cc929f05060a2c5b240f9858e0a3a023d42f008e2b142cc929c808f50bc2cc91d7119a011c024c75b2939011ea178599008e266c4f18a2314d20dfc56b84cf1a2630bc7f1902b0e821a7c425822f145a4fda023d42f119a5184024859920222fb4921826914c203e49ee837f05ea3e643238495008e2d5c2da426989a62592023c8c3118e011c10a8268892b125425a873b12620c4c516805481f329847cc859920222fb42d88fbd092a24aa024c59920222fb406683810396321c4ce8be90256191c07c849528c201247cc8ecc8093012446284b4925722cc4958ef692fb51a4396473b9d9a3e64530449589a6125439d48cda85e166442a8241119a1d5c4be8a83151237cc2d48a8d01ea192467690fd01822144386870f1856257a4bec8cd285e329c4be942e994f42a4534876315ad25f62cc91f4919b50bc2cc885504820e9ca0789c312f62a0c5448a590ee637cc34885a91f322a342e9864912fa134c67684ad21fa0294a3886fb117a329c69588cca81f503c5888773297e2b5c7198b0ea81f50bc2cc9450a3eb503c8fa54718ee60be2670c30d06d633846985451a8a2503e6f99207281d51462cc90a923e950be5749451285d513e531837f152a3e2c6555403a80645b2a17ca7d157e2bb46f98af107d61dcca1794550e161edc397821112da2a52a17cae714c650bc3b18ad0a85f1a447fd8ad0a83b071c36253c98a324f2488689bca827070c364540f99022b729e6c52104194e1e290879ea18f224c86386670cd245b4600888aa68f0ca471f82c7196602fa99fc36b204e42941b093470ba53b569bc8c7e994f2e944fc459d8112058431586310a7e39746bd8683079e063c78a849b0a4a0074147449b8a420a2c04143e380b61a1491287b30b3a126c5638b1d07c62c645bfca6b0ba22a722cec8952505126e24d805b10961a943538e8f289e167450d899315822bfc8d38be71abe0f6c8919055057e1944a7283ac8b3b1a1468989948937016c352868507c63b542ce8d1315822bfc57d83db1abe388c3d0849b15f1167656e8ae1157a0f6c6af8e230f422b6c24dd4830e16118e94f84f487c7227c3b994c72826118a120c241194d0be638582f88483167424d83e30df6315c3d98241161a2ba457b933f163a25f466184ad0f421cb43b99483285d090624d859d07c6315c02d868504823cec57f42418b3a126c1f18b7f00b63a1c62b82790dfa212437d938726962be443b87a1048213d4a0e8b430f3214645008bb8a70f533402d8685270e344c56b538780b63a1c13c868519024e1c03e948505261e84a0e4b7f8b3a126c1f187b316fe1bf462b88490df61dcc9e6934b21f94f363b99413270d2dfea6492288f67016c34287b315090f8e9e6805b0d0a2dfc9128c57291a016c6628e8718ae09e4a388a1b1326276c5718afb26962a5c43d8877062a0f8c1f287a10f5a1e8c4638af9109e3de4a0e81ed025a503aa38c05b198a1a14a66859919024ba66578a9296ff016c34287b394fe29f42cc8b7e8937016c342859d28e221243d989e7161a2ba44cf8a2715ee2acc5638a8525d22c642d485d32106417424d8a9d020a29ac8b1902111720f5c46554c98ee6504aa38c7b3279b2ba457b8ab30b3232bc54e52e99cb24f323d9c7b300b61a1491251f98eb62b4a8ebca8321ee29ea3d9d47129221ecc2cc90f7132940be52f94c31521237646e80d08f67167453e87b31cb253223d9c60d0f662bc22ced1f907222bbc58d8ab925d21a9c3529025045616748eb86fd1642012c45282ff0f6e1fdc41f459d872208ac55c8aef15fa166458d8ecb0dfa1bfc3808b21263e2b3421583d5061e27cc51989ab1652357c5f385390ca641549ca4391a3f21a14974859d0722489267fc65d112a1efc444459f87d62d248918c7f1f6e14e49ca43918d4e1a141c8859f15ee2ba434294b1149e3f4454e459f865a1bf42cf804b065a52c43b994bf19fd0e4642586a50d0a0cb4817865d112a33a444483d30576376420c81891be6537c5748ac70722293c30091b4a9bf225442486fd29be164c37c860129c21efca7154df8f7e48a2817c84b0d4a1a9c35d860d205e537c4cf8a2709e22b1c58e82bf1f622f9c6af86510ca6415441794e5919e245450854df8c1a1a1435d902f065a1bf4a6f804aa9c7320456d54df8ee652fc57c8d1315b5495e36f90fe99c3003c654459da9be47e43428ce123f24ba4352859d18ae225432e8889111a0aec1e9832d1bb210640c48df31daa164c37c860124ae53861878ac10722292276acae315da1f7c6d38ad08b3b0c3c8fc92e9065a16742cf94e11daa2bfaa70c6a707c20cb42ce859f061e52c476a830f1492326c54b54b183c20e743008e7521fd167e96d8ae30ee63caca58459d861e1aec306902f24ae286c4c989db15822bfc5f3842b07aa1944329884f0b3e16742d79055075a0cfc46581f1117140be1878abf142e263c57883d517ce10ac6af8539205d3cee4248f3a9b7b21146de883ea9bf2bdc57485991d96) (ReplayFast.packedGroup 6 0x19a45b18d5d0c4603c47ba827b079a3c1409e842506d203d466c8647153533661b08aa11a522a4a5bdcb7b111e14548b64c7b9c7a17942f38c7b093e12940888f610c5218c433386691aba382c0f38ecf10c63c1265cc40921ad329e396888f097645b263dc5e50bce1294628c9fd0c61117e6ca845e982f1794502862897d30aec211445f985a0c2c22f8be595d22afc53e8a95085e0dac7c5835e88bf30b4185845f15062b1454d842f06d6191e913835e88bf191c22f88ad008e30b4194832706161c2c5f2839f10d61d5c1498be9150a29e452c8a8914ea52e463d4be999723144a508be9182e31ee3ef823106be10bc4db8abd22f64aca5f4cc7b14bd2f966168329064e1c2c2fc8e7510d238f4149852109564acc2688f130316056c0c786310bc604f2495c5851b5d191e22f80470e1630b419483270e762b3c4b88b1d164e14848e084d10d06056c5f284f50f42533c67b8a7289a31c2c6bb8ca70c5d117e39d870b0f7e45b4323888e850b134498a4047808e0a14662892b008e2154120828518ae2bfc22f8a650e762a5c9dc88c3084a29241bc8be8850b24ac0238c5726962bdc42a824114fe0a1471c8a6519b21d8c5694cd9a8be2bda142cc5715fe2bec1428d8f15f10a1662b8aff0e762a5c14293d9084a29941b68be8850b1c2c1938329137a359c142492b808e24ac662804712560e6442a824106420fe41ab8e610442315c7439281008e315c42a824112563984110839906420fe41ab8e871d2603046ee8cd916222c3c534915127953a4e58e948b15e13a1e06083f906421cec9d2806910021114221818f1c86323c6228cd9288d390e28f862e9257011c721892a9d072c345418e73961e4e3c54d4e4391421dcc43593e110d138e63b994be98173d74423492b9256011c62b8ddd18162bb45758a630eba37c67c58c949bbb2c6458b8b1d26f2363a605c04718ae24ac6058a83161e2a6c2cc938e981716643488bed202232045708649255a4b54676833111cd24ae4958ae9131e285c53e8aed14c62a547c587df06da1d74186835f088210fc4da8f99268a1d02495c04718ae24ac4cf89e7161a2a1454e937924122dd618688e69257215412080470e7645c45ba93a5065237fc495870b181625a429082850f423c4c0ad8ce39aca18ba5bac8550482011c2218445084a16646058a831336278c5118a9b14d23114186836d0aa22dd2605c04708a224ac34886490b3243dc5f68ced0b52330c53d8add019e03343d78c0a994f056c789492b8b32011c62b8df0850b14846c48e870f2d011e1428ae3008e2bfc9a5892b15f22bdc37e8ac115ea276c50d8993152e008466191230f521eac46588c714ca08c48b1874311723de424785b0808f21541208495008d2fa657b823115f61f7c3ae8d8106bd2d5e18c88b892d70c84202896b280e38e40428083089925ae5b189270f8a390a4b2c70f0e1a42fc00f8963119b2544a618952904f019403187d6850b21541208047092a0c8449588cd0ee625ac5ab82850e1e25940b18827058e1f341108d7b080241ac98b921692cb1c3c38690bf12ae3a0c4b448278642209c0b18e930aba0d3c05f4285864230ac4b2801d043e2e1c03291bf0806056c80f8d73050a11340458525247d2596615896517d130ae0318221170d2fa6872806902b615725abc96b119a1dcc8bf49658f961cb44b28b5696db0c8487290e706ae0884a4b855c92cb1f2c4b2496b925625ac5748aeb1f162b44267874296af14f425d854927c525ae2cc88cd10aa090402388c30f961dcc1cd90e3125612544b286fb12d62c345878f6314d22b5c26787631bce2e924b5c59916ae2c749bc896a96af166487b92fb12d62b824b2c5990e5a14f425d8549221a25c492990fc919b24ac42a8241008e12544b29201119a2afc5768aeb14c62bc4513c7a313531d749be48cd92ca26a45628a9b085e39c446649a98b3225943489453240226a467c9365298628ea4d4caa525ea330a4b2c39b23fa4a0498d8965161a2c445878ad70dfa369a4b2c59912ca192458c8b1f0dfa25aa4b2c6910c92363c629492b808e21546ca8240919b489c462c9a91499230e1cd849a8e771c2c3e08519267213d46bb92e70a2218c40b18ce289370c8487290e706ae08840718068892b0c849418405092a126c44086670cd22d8c95d935b21ce058c87d886317e609ec9848734893710144938be10fa61f540ad901f17e633441428b6d0899125638587bf2576114e399812d0e5d011e0238a7f1582114c57f934b18fd114e0238ae314fe2b0457b89db1436264c42a8241074e37cc24a8453085e0c341b5849b15f21bf47d680211f4e42948538237046a22e448888cb04ee3e6a24dc70b0f7e126c96488850c8f2d8c141931525f2134631283cc89371efc8288245279245b2229c047152d0bb63ad90ac808f50bc0238a85158e215412082ed08a61f646f9931b0e161efc3cb87990a320a0c5b1916e85db2c3417684539daa2c72176cdf316322a74348905d144e279c4cf8599085e0c341b59027214a0d842e99083214e0414465845304660bb445c849b091e33d2229ca27133e232c2e989e7146a3aa42688ddd0d8622e424d8453005d134e1888ecc893718cc22a845b07a61b045fd888e808f21541208047092a134c3ec87df1eee1f9c7b18b11161e)) (q (ReplayFast.packedGroup 6 0x2d9a749c0471b8647bc466873b185a0ca422f86af0d5a01c48b8870b1cb23a1c1448085079a148431184d09d0f202400b8c67273621842414e598d5a30b419083290e761c2c8f78f6112864a7c14484f509a2384601e8f129be717e4612922f1c7a0a4c2f189e088bf011c22f92b69b87315c038497d951a2a941868a8d154a328c52b49438d5e1ab498594db09e2311400f84c10eb616144a1897c8953011c8f78d7b277e221c08a93d50bda18c4021815b0952127c341854d0e59221e045808902c2020c106828f0a7e3ed222fc68302b618c49ea8521007d0a4644b8887013901c61488071008e117c72c87732992111c6e18b0d158e29ac5278ab31fd22c726f8c23114bd370ea2c9465238a4b4432494909b4b2f94a4346bd95ce291c578947b1555117e14880711be648dc1298eeb08be1af452e4c9d86424d6c0ad8c88869f0d3c644d3ed079d20a658e8a8d159e29cc6798aa4852301c48638c9d1b4a0a44190882910a525a62a2885f908e20f416a8302895312a4253885e90531bec6f8870d0e1e20a43428c891b8637744b48ae915d6298c65c8a949bbb2c3453487631b6d25a63248ddd0d8a072ca1d8a4f197228fa414c70f0e1a011c4b488289b8725846e1868512d137c658e8a7315c249949438aa49bbb34d451d4dc395ae4bec69a8a449b4b011c14880710bf20e6c6e64d5d8ec63252148cc9d19120a4469fcae915d6298c54a8cb915a132265638a91157a297c65c8ac8852301c48638c9d29a20a445868a9b15062c3c37e8c88852301c48638c9d29a219244fc8c7f05222a1452c8cd994f632e63b18dc6993b01c4466804690bf217c3184c89861a0fac1b5884f29ba21ea628c0cd025528c62f285e7140a3142466c70b28e21edc94f90471a7e18c4317930b18d1118e1868a3085232a94079cc7f14e901c6079859501e626545bd8047052201c467d87df119a0da42318c890526327469787a129063362231c0f30522016c67d88cd0fbe26545bd804700e21ab42ee8865250634bc3d08cd916f63a043858463197134be92e88150b0a3dfa644c7df132a2dec43488ad1c0a4a64952938505da2efc81782f50986322267dcb0d158e3ec48ff48cd8522011c079805b0d0a01c403f899516f61f7c4668293193a22b443685dd197233669589299254a375c9c24cb98e162784a41885324c21e84192925d12a227444db4c9d85261f7c4ca8b7b25064e744309299254a4e141768bbf205e0bd42618e7119133534a4a48cd96f621ac4568e050c8e4a6481785850d9242bc0e58a3a80e3493422f923500e2533c3ef88cc8b2b510455b444787363092148c0f300b626545bd8e750b2a011c2fc84470d5e0a44606839b115a21bc14986b3273a4ccc65b867d26364a642c2881510361e84172888f2756105c20a854f03ce497c0a2934302850a46079805b0d0a26545bd8e75008e1ab49269235191234a495a82910c9249a2148cd290c6617e414887bf263e218c4444c8995d2404ca2d42918b0a34a431986c9037a05140a19321021e0a44078885300ca063419590511911324e1b08d971b4931ee5ff8ad897cb2afc8448a468c8f191c5644909957e07a453e48cd84a61c6e55490af14b9117e1298aa680e33ec45278a8500e22aca079c04708be03cc45689090bf2233419086b310a625944b4868516f64ac48f18d7725322dec95891e3196e47cc5ac871a96f7533c58c8a6b0ed22b625acccb7256219246b34969808e506c95b48cd873e21ac3ab88cd12d126766f88aea92d32b1454d9227150639c465548cd92d223349584969958e2b2c5678abd1bae2b224abc6311c2218aa484c45f01e622b4023886910da1d5c1b492b12532478c6bb842f119a0c843598c0d10a647cc386871f2226072c9a18908919b49dc1f592ac8e3720e46494647961e2c7c56d8bff14a112561b5837314b107a61b58c9c81e71254079864715d22afca278a7c81e707a4387870d10a2125422f80470bf21c6c07986670cd22d8c634916d17c23b3c87d886105561cd2079c16316d6443435685df0a4a02fc03280f28e3725a400f89b7010e0214041895712c2243c0e585850d0a1b22323c1e90e1e1c3424a845f008e38f40b186470d5a1abc0098b7b073e2d64437899d22261d5c38d80f5111e0f4c46692991aee10bc738845706c2072c1868a3c96f71c343878b799c7a043c889499d96c6221413d90fa919b29d45488a9b133a28fa323c5e50bce370c2b4863083d31254429830b17ca011c4298329064e0c2c24a845f0c8e17e40778b790d5e07a44668b7b17c219a465c4b7b8d0a4b245bd88610c661cbc1088d2f299e2c347768b18919b0ca4193896321ba233400f4b79a56e199c6ae8ecf10c23d8493984c10c62127c42f4647808e214c19483270616125422f8e3d18f61a14356930b19b218cc3348b630c462f845bc864705a633ec1cf821110de1d5c697d2991a5e37746b3cd2924b62b62697ca75152228fc6cf8d2e8c8f011c22f849510a60c9c1948c7b0d5a191c66cc85306520c9c71e830b092a2dec3d08be102b618bc6ac84a51ec217a43ab80f5263633646bb8d671bbb2c646d7ca6f1b8e2c7a6bbcac714be371c5644d67885e0d8467b836b14b1336654f8a9115424df452d46479cea011c4298329064e38f424a8c7b26161a1418586330cce) (ReplayFast.packedGroup 6 0x18aa227c047001e0a3422784d10e7624a44af865b0cbe48646c681e292bf227c5b5895f193a087c110928d0109257e87284030b1e3242494d1a729b6511c27890c11a6e42ca39dc4d10c471dcc44f927889a31dcc44f94ba889f227ca3887b7253e4f1c63484c10b1e1bbc300937a851b1dcc02390cb113e022c0448869051a322c405865f0dc2306c41e428da8e237ec708929f18d248fa076d447234e536c68984f0801f003c023885507220f8c3d983991146016c35386a50d0a52c403f8b7b25ae03b498d8ba30b32314c9ab8cf926ce371c51d40ed8e1603b4146844f05a6492c24581df1e25113e38584850906077c16a82cf1e261e62146c44f1012319c24140ed8e16463420585190f824462007c04701da1a94353800f11460a34369865b0cbe48642688013234e511c27890c112be52c40f185991935134617d93e8851b011c00788a301da1a9c342828d09a2498ca58928126362dec9198ba30b324d5c4de936689a31a9c35292b9002600548d394db09e2007c8218962851b011c007873b22e21c2c73a828d09a2148442991ef0652362c86e428d91460e74a36400f808e003c32e921901da197c32d86210c461a9c35282e3051a24a419090e51912004a171c70b05063c4c3ce428da3fa3a1414692f50a72421c43a830d1d0e10bc85090a506d625b40f7845727622ebc887821702ee46ba007c04712c203b434282e3001e4a0498d8b7b196e2e8c2cc935726ce320492d400f9b2a003a171c04712c203b4353860105c639d45bd91fd196e49f45b68c0d0736495a5b6d23316924cec97a90a114d9258644a940311190b8e0238cff0e76230c007cc2d275a13441948521001d090e4b2872d0a8201a2076c961008e03b45ac8e75048618cc32d941f05c60e6403f8b6c85c747f4171922b10ee363c9488aea8cfb4fac54b424381da2dec4b08243088a110c33e4953a42a2a7a33ecb6b23de18a4746927a84872dac0768b7b12c219f48f782430e1a42fc4b189531b8e2542171c2e319362bdc5748a6b150a2b645278dfd1c73033407f8d41808a049a64dd31b16f648cc4de8ae3245230bc56849bd861a2e9457c8adb1a6e2942171ca97153a2a845499043153d090e5b591ef10a618ac314890704860c840b0815b078e26f403493d305c63a324dec0670a822d924dbc30d1935258602380ed1a82257e39d870b0cbe4864789828325f24c543128fb49253011c319865b0cbe486474281e3844247da047d2192311003e4af89b912e226c44b0801f011e254c4de89b712521d6c3ef84cf0b3234c4007874081db011c0f1865b1c7203b4754844d011a36343198b591cb13aa602381e30c6638e45ac93bf1cb347bc72c8e998e1a214c1908e849d271e8c4fc4e879596388c56441e39c7247bc483862b02b618a45b580ed008e046c72c870d0a36145494688530b2625941908cc91c1639d40f186010282218c3774e5992c6258400f8953208626f2720c75b177d38e60238b590e1638e432f92191e264c5414192f923de147c3128521282a4efc04288089c73011c6a0cd2116d61c2c96e862b231247bc61683c70f8635024b2c73105721cb2076c04716b20584045896501da37ec9d68083065230b25f5caff17d62c72708cdfb02c24efc99880829bf7022404593cc81db433c8fe8c410c66196c32f921918fe21ec6c680ed24660f4c190822106b5259604580470c02075c6fd8e7512ca50ac0da839b027a42740788b6b0cb636324b2c0470c02022c0eb86f702c22d649df89650c0239d4315863110a647bc32f929f064203c47b08863028937ee045808910120584385873b0b261bc432f92191e260a0c97c941496b3225432e8ce925920274204916d0a8e2df437a86ef249e18040f1445f81161672023c071008e117c3b98cc525dd011e22f804700b61a140388c5716b1177e58e94891575011e22f8047299238e2023c0470e16214c0388d0b08be016c35786ad0d0a37ec1cc8e81064a177c14994831e261c9c206835d031e4c842908085089e3a1a2efc04700e2117c02d86851a161c2c4298dfb1c220c9474083990d5a21bc2ee85df010a14844f084f509761cac8c6835d21da4c822efc70b0d5a177a708c399184a0a4c94594829bf74b6c949924d04a648d432492f09b8729f46618a829b37033419f494385be1e7a2efc8091c82250a254d45515d1117e02380711b86117c254868516b222846df86af0d5a47bc3b98cc510d621a42ef8c4d16b64c2c386844305fe3d847ae884509760b6c9f48dfb1f6931361948163002602fc644818d1b352d6e4b0895112c6254c65c89b096b32dec94c92b123c62d648f0490f934627ac5158b5a895301c47088dc308be011c4508dbf256e1dcc43584a908ca11142219475121e1a0c62693c49c23370c02392b71af6117c03891ef1be6384438688cd02c64efc31884430a7e0a3c8b890fa9c2347bc429832104461cbc1498b649be715343eb48cd808600fc2f6445f9b8601c40238c2d23de1c2c466873b0652117c35686af1be638442218943002e219c9cd4e11808e370c8f788cd0e7630b4194845f0d5e01c46f9839d18f21c2c72c829310ce17a471e8a0526164acc26882891c2137ce0238dc323de233439d8c2d0652117c35786ad06420c2c73a80711be63a4c2128443218240a482084f11bfa)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d3a128c6cd0da221a2106c08f00b602342ce93a0811f016c3848c5300b61dbc02d808f011a08fc4b1408f88be016c1288771011e083400e8c75002a11860b08956841b117c02d82510ee2023c23080410bae322c39d820d094a211239dc89f0ee20bf439d8c62908b016c12887710e9a1d443fd859d88ea214a047c7f3011e151614187bd0f31129e193801d00320224222880714610946629805b0ede094422f805b187e11840218c8b093e259490c446b95ba1f7456d446589c61d32128cc5300b61dbc22f8b5900b6023c2328b830f860942232cdfb275e020a22fc05b0e12117a230c1630a8a2daa22fc05b08be1dc4253859d003200741938c75189a022c3fc8c3d12c61d340ff8207233239d4226811b1cc22284422846b08ca118443883cf28ce1812626c05b08be1dc42ce8327218e31342534c6780ca396a2cec05b08be1dc42ce87f90ad21d3431884dd2809167622f90c7094e016c3b88b83088a05842ce86310652020c252913488bf319c22f8c53864e481402d445f894e117c9d7885325be021a22fcc6708bd1516a138d8c88bf016c3b784a708be0c9c2a2805b189b2e0c222859d900a167222fc4a700b6117c2228be91705117e22f8be98ede016a22fc545094e016c5c18be9187e058402d880508be18c4252918e97d305845f44b83904a02845c1874e97d3016c402862b0c62397429f85210d0601040c7832913eb322478a454580b61c242a249bd85c2201a2a2c05b094e484c2a2488789c630fa2a2d3af10a60f0c31586310cd215149c084a517d20b8416e87548a8b0f0468589bd2296020c85144a780b6129c3b890c7277e27d46268c3d2426221c2a249f5894e431c9df805b0ee21c244fa808d0ff2258c3a684dd0ac6021c19382071c120f440ad8c5311422114238886a98a71dc43118c1b1bc527d686393bf00b61dc462988a1110e0c9c63a801502c20f2c435839d08e6441a443c8a1218e4efc02d877113ea01046458d7b110e005c17f87fb1b79314e02d87710a8a00741938c75002a05841e882071a21151686393bf00b61dc44fa80411916314c252820d0c621fec0ad874f0d060b442a685451081010602080430ea1322e314862b02c22094252804293eb4efc12887f31a0227d40ad8bc698a7431c6bd805b0ee21d443a687fb18c20a3c0b088051cba0f32253c05b094e0a449df8c6718a6322c0468d7b0ede258c64d8df30e5e1cb40ff8549051e486a64dc7fd1bea3c7426e89f49917322c02d84a705224efc6298c919af637cc3b7872f0e5a30fc24f8549231e010c8b88e269917314c02d84a705221dbc1288f1302b600f43c7863098a7319c629805b0ede15a43144c678e12016a62ec9b71499314e5b5805b0c52314c9cb84a50ede30fa629c4a716d6016c690918907f637fc02080430ede1d4204ec8970139233600b8015119931363898715119909469df8e1118be005c00a804304a130fe3a8874d05be201a60ecdf50ffe0052128d1b904a12fa6403909e96db2bb43ee8aea94631d54128820727650a16333916d16c619a43e38283050926f63e38d88904b1d44630874c894f016c384876f094e47bc4298329119a46f489a44a780b61dbc38484a7115a209404689630ad2016c3b7886b175a1814314839b1cba440a412c4a7115a4efc10dc05b0ede21ac5d687090c0a0e6c10d801d1ec2214c25d882484371c24271821b1709129e02d876f0e12129c4b18569011a26f431445698ada15a43a649bd8cce45b488149638e9e15c43a844a780b61dbc253805b0ede1c243338b6310a62594412c4c124ce44d2253c70916d618ac0ad8be10e5e1cb46539267043751ac3a8405b808e003c35185f500b6228c6df8a3080b7011c00786a300b63a7c4b188250642214c25380470d46016c1908e9f0bea305c502865b0cbe486431890e502c64d6c10d804292c717d42af4825801e011c351805b0d462d6474f85f5182e2814319865f24320b8c41294d292c31bf43c1495f963a2b3c5528a8d14e612540f14929991243ec19380848f672b048b08a9088f7209c5f443e3865230721c8c42f03c70c345b3400f808e215400781e307220f8c66287b283c7003c0f18cc503c6003c49484450886011c44f87732962257c2c686a512c211ec2b387cd183648640ef8c5c92bf257ca2349618b1a1a94422830108d6486437a495fa166469ca6d9041218240a407f80cd06de3502494c00f03c624a417f8047113e1dcc60a93e903be306c70f88689253003c49481e3008e227c3b994bf10161634352847b182a159c8b88e15183511ee44f830124321bd423d886a9253003c0f18047113e1dcc79589290b1e45c44b0883f12be0c044ea8223064e0f224b0c58f22e21f3460d88352432077c0ad8efb0325257e3b98dab28661cba494c845107a0c043e58c1b243245c40ef815b03261bd437c8485188203bc8a386a518991b5644f88450daa21a239dc6e110d1188e18182a905660f222ebd2192519113e26785d683c7011c007889f0ee6078c35286a7089e24a4311873b21460b4c16c8c15107e1f3480f473b8e76056ca4b8c1b242201a42c78c3f18291cee1908d7307a243941678c14889f011c268800e851b00747b041e3801e1dcc02390cb113e0a34227808d0b1a11349df84d10e76196c32f921903c649e239dc6f52722) (ReplayFast.packedGroup 6 0x2a6292fc1b70bc949761128ca8a4b70cec1f583e1154d495e91b9146a4a745b469b83caa49f2a6c53a8a3f15223f54547524995062b1454d923f885e07a235fc5f10d7e2e3291bc08b036e48d660f91868167171c8e180b30036472e5c691cb0bd1326e2ff8c9aa45f17ec3d9521b844201a290bc1ff1e4948063968861112134de1948d36a3ff13242668b46a3fb18eca0e51f799ca2c2c58a863515e147d64458889080e37428f0c7030f61475e188903d0f6147165568a8f14ee386c52051b98ad214924a1ca09128546b642884aaa337153433d4967964a2c6c4b38b20a32b166c2cc8af2a32722242a386f8a31f02a40bc8b509d4f0e6475351899cea4566074839b0bfe45640a242d59816023416a8f5d1079302e2b38c0aa2ff103c44b888aa2c3225444588890ce239aa8abc10f233646f43aa48cd8bce0444466515586420d5c87380e9057201a28a8c7090ede258c7a847478e161efc98f91510ae21d1c4048a052671454638587970f32129494f873323a62752883c3eb1a59440e104885112c61d3c3ff87891232005287dc70b1e261ccc110821f223214fc03450dfa86246b286ec22b1b1a434402d50d98e12214a72dc2250ea5066e3b288568333066c0cc8360896f396c25b50d79b422a4a869c75b15bd2dc65b88aec98871ef4621883ea19f088439750c78f521eac4654ddb85d6234a2abc5571bb6205284cc7ad2131073e0e7845aa17f1c248e94b7196e22bc284fd1bf26b5422625284e2a0e752a457a502b8f9a210280fc7090eda1d3280bcac715b242bc535490992122a52599ca9b16660d82466c01311991d9e7dc92ff21b110d618a8e0304d2332c3b388b3046e10d40828366a00b081c11f4fe59196231c45c8767020a2ec27ebc15107653ec6155828e85e70bcc3d38816902300ec01b881113b53e6e3d38fd68ecf234c45981051fc91d963b2876714c13e5e0e58a449eff030461a4125824a291a7b1c70920e52cce5588a9b084e2b121bbc37716650f5e1eb88b69aff12946bf4f518e12405a78ac76f0e122092781c86123293bee3df924929a91086241848922e2463415d818908413bb67a88ab09dd70f4c4b64ed590722bb2754cb0d15ce2b5c6898af49d2f2b9c6768af49d1b121c09b84829d0f015c8aa4b2f966a2cbc5454e85816e00ca73fc21f21a5397613b8784824b072c1ba81249cb714d429786c29cb31c4c38a808498432a6c51f8c21152138fe1108f969c3f1c2c4b24e1d9e0618aa0cbc5fd032d24064808b449c2b39d409d4e118e1e08743974da997c201a444782b70e5d34162428d0509112cde42b8b3721bd255e6d4888c82bf057c4ab4dfb8e1215a46ac872d104e090a6f9c7130e2a020a6decb2714e633dc5674d8d8e4a04b26c5d32d156134de19380329a231c2425e91ef10a60ca40204d0b86424b0420082ab079d337e2528e7699232c9c6488aca994f0f5422a4c9d86fe28ea0f3c1e7030e455a64dc0db0b8d2cee2ff90f901ce0e6c9fd85ff07362cec096886e9923294c5508b111a9e2ada645cac715822af452f8ef31521314e0608126983b3bcc26788491bd124e63ae90049183138c4124845970a3d84111806709811ece44a88688e772aa455b876914b91b762b484a510491b563d98abe8d9b1ffc3cf45dd91822ada142cabf15a22ffc523405980b61c2402c420d889a03e202cc05b00b20834142808f0d4e1abc2ce45d78112020c19480f88b3b22843b88c09094f4f8443543e398ea0052142c05900b608343b888a1011e086c41282850d6e17745d6428584360a1400a859c850b1fec17f8c631c3a1b749f4420d80b61dbc0478059041a06e40b0828526622d2c35786a700b630b41948e7f0d9a44d2142c08f041a1abc02c805b050a022c00e84e3094d0a1602d876f011e083402d80890372058407c918f06520164148808b0d4e30fc2528c9112310836106808f00b60a143b7821b104a1cec35b428580b61dbc3528b83104a307435285d70b39083602d876f00b6484c02d808f04362e0c95082db07c6117c4128059008628c425288a3041a121c36c8868841b01648b8865b276e18ba02cc08f00b608343b890c70436016400e832718ea00543538161037238fc99888051cba319c66f405980b6023c10687710436431c342880500b21fcc49c85450e9e130c74b822502b60a1435788450082148448c87970c661e8436a4c4d959e10bc55246d596b221dc36a4b59952e19f42e942859706175c04f405980b608343b88805218e023c14280890d4e0584422804100b2129448c8d7b1cba0a3c82f405980b6023c106828501121dc402c46d5951a335c56742858ee2086c5c182850082004c16d83e2850b1dc410d801b002e28c43fd845f0da9086e2b785730e99083602d921300b6086c9d7820d011e2d640b081b901060a143b78c4c850b0a145fa4c4d843608345ac805b0112201c11f874e96b3016c04793af10a62fa40208a31104a225432e84a519d24dcc317421b80b6484c02d876f04351cee2ee84df260d086e106808f00b61cec4568853065228c4357821a94631adc8de8824908b06dc0dc934681f303e41e8473b80b62014106808f0d4e20945c1859d05b60f8c02186cd893e3d822ebc7ff05121e7c1f185210085167635392b90026010222fc2d505a21d3a16dc2d705b6)) (q (ReplayFast.packedGroup 6 0x3b400f8971244613c24b8c015002e004c0218f1484af0054009801700863c5459685f5188a005400b8013070626e402d8ed30c6a17e485994db01da007c4958343178a25c412b8ccd20812f1600b8b2d0bea0054009838301da007c62294db0b0a016c6da4b5b8c6a1b2a596c0170026005471e495184622f124a7c3730f2b08c41a6c7951a5503b6a6d8017002a004c4a8834d0026005400b8383234e010c94384f1099e430407683431de208c41b98794869b005400b801300864a1c1a69471002e00540098b5a869b005400b80131372010c943805b1da603b44a79041069a323c31f859b1a450d363b988930f920d34260854300ce217a1a6c73510d60d34445494f802a005c0098043250e016c76989b9129e18cc31f897111264d424a7c015002e004c4dc8043250e016c769859b21821dcc0768343129e25c444987c90b6212b439a82111dd6222a4a7c015002e004c4dc8043250e016c769859b21821dcc076834307d6253c37d94cb1709253e69890c081db1dcc0768ba7208103b600a80170026010c4a7909100b23b4c59691a70d2e4a1c07653178c6a16c2596d091129e01641968015002e004c0218773108a2f6c596509191423b848598013002a005c1c191a7205243040219091250e13c24a7c015002e004c4a78043250e430421c902906da0c345b384f09e5f227c2fd8f2e965b1ad4596530986d644ba97fc0e503ba04f28f5c6b523d526c642d8017002a004c4a88017002a004c1bd89b0a5cf018c141914a9ca3226c7284fab8b463eaa85cc5c30c4212aa6a9d0b9131a01646a9805b008222b45d6498d962a47dc4c650b9954a42e497f877125cd4bfe5398acf14ae10bc58a8dc1164d4bee35f9470a5a31afc2e350b990522c5496885f129a21c2c61690b924c64be625e8e66a5df171c2a48d6aa5cf2c5496885f110de01041cf52df89863a92968c6bb19594b260c88680a56b150c2a486f4a53b17f47f6403f8222043c1f1803e8bc7178c0db8824a51b032c2d9525f864631e48de925e9a1317c41cd915901ce43cc0a08145112e3422935c7091e3a44b68968750a3c315241ad91bf0b8219ea20dc05703221c5c20d51d780ae064438b873308371524250841b00d1462e25e85c900ae1cca198c59b12ea21dc2d882a502f214dc46388bf00aa238c498895d231649ac068833123ae4784427526b800e12d28c5c59b0b6214dc25787b123ae034405480a7109e1de48c551d78b6214dc7de91d71165156e00380a7231607ec2ad850ea4cb35ac2e384bf0cfd498e6a186b3100a38f425e90fb1fd9451e2f890d10b8a1afc93191470d5e1792911c7df0eb651fa902c9ad153146566c690eea1e717fc8ac8b3b239243e42a4867e9aa33c7426f87090ede35440ff8844a0e717ec350501f80c619fa7c4c71110093da636281cb154d0f5e1ec83d69be71a2c585446599be027c2b48464813f1c546f98e59010e027a776c6911c1d3a3e3898e8e9d630c8c9024eafa4d604aa707ce0f100532b652b8a73162a2b3c5528aff15c2072c1ba804519593a3e24f8f689cdb41cc5584d1f83962f3e5e7912310ee1b143658e6508b614cc88f868b0d261a5446389df1a3e299a4c6ca57159e26345854df795ea16645734d7f8d2e3d1a63aca9121e62a925acca9515c6128c4c88ae4965737dc8ca8ae2918b3a3c99546d59d5e4b841b246bd9cda2bca092c58f10bd023e54c842f158501063b887090082007410f8f8f011e407c4108869024a17ec5c24125811e407c3b8804121c61c2400e821f1f1e20845ac88690f921edc3e591b9170e1e841cd8369064646fc3988ba7118a2cac35e80c1292e488c09286850c5a3ac2092c6d519862a540928ae28d7b0d6c96083d30d7a330c9464b599eca2e12595c5bf06b64b041e98b2a811f2d6444f808e96b31c243b88041043e31d400e8ba7170a3d948cc84e30ff246c2047c041043e3e3c3e587c90f421dc4871839b06d21c245c38323003a2e9c4108f63044a023c074835b25820f4c7768b2b90f24a32047c709170901060208d7f09be01046bf849f16561c243b8872d10423d8c11f87a11126130c964889f174e2d647f8839b04f24a740479265256a3e22932cb2b0e121dc40208d7f093e1cb44108f63113e499454d4f89954a3e2457f52b599861af294ed2b515fe2bd47038af29aff1dc494e4b599656227c3b8804125921814432889300361c24396929d1cea306c3e588210986038c4618f63047e022413c811b027606f46bf91f71d662d6436292649bef46546fb52c99656227c02087090ee230ac5d382a7097a01a43968e6701d248ec41085f10bfe17247598f1d0c66130c95d85d30bb2168473652bb94922bd469a8ac096571c240208771253a21ac24f8b2b18b54ade31f90fca56b389454c8ae5149646546f452a1959e18fc55f4f8994ae3e245784c6388be318a94ec7091ed14a3652b8a73159e4f0455d528b811a0c0a943d01f0ff23c52020c7710e12350c0205281885e0d9293dc6ab0bea179a93bc59b21f9231657a8a9b203e1dc43848a69174e2b143a882250ff610bc1b9823f21c60e6c4625265844a1c2457a8771174e2b1424f872d14d21f2c1b9842f06ca3bb407f88c31499498e35f8c1f0116451a3f0c231099a1f843a04cb3858e32cc1e549578cda255a930ca9b0d16) (ReplayFast.packedGroup 6 0x180478653b7893e49aa9d9c321064a446425080829e6b1c2c3db8f34a743061c169c48509160b4c1824bb98e161efc5d58889032201a415b91d717714e76385825a8f8b1f144448b7d2737152400f53978ede090a494c9291912082c9c8c32901054e06385872d0e5e51e44ea937b9b3a15b43cc53798e164eb46168f61065212f404147f79a223d8206ac1290256029406a428d92c61d44792926705191fd63fa87f7002d129e3b784a717594dce5298aa126cb35c457d40b9811602e29adca81222229f29a5c321079d4d1e3cc856d0f3939563fe8e54828317fc1cd80e702814d16270821b230d4cd602c8eb2a4e349c454141b1879e0f240d8844ca66724ac583532d957a34a4562532b95aa4c666948b06a50f2b9c3458ae4a4e334a453d4fcb8bf646842e28fed1eef037c0414d4d87fe0f22651c30d19452d2e34a8fca920334845b5808289df2b9c5728ed51b2511be8888ae8869b12f439842618ed21dbc13085f9149a01141a68ac50716489c686434d8bf229343b78a9b244e0de413282111cc202045584263a7ea0792130c76f1eee0d3454d8b0d0ed23e641968e751446278c11887e11a562124425826105d60bc41318a4d008a0de4132908d12020862131c3991782301c684805b23ee2b9c5b98c0707323c140a081db03aa11bc07a810f02ce3c445a58ab084c32c341188741098634ac425884907322f046038e7504c20de45268d0900b647dc5738d4d0422098c27785b09a9b2fe45588d4d1e210986118826716ce09840228439042229345fc8ab0869b3ddc3b78b0d0ed22b1454d922706e60d32006c59b12de16c425980cb018a003292fc28b27dd487645294169edb1bfc7b651fba43a2ca2750c715047a3a843a751eb8e26137c8efc5e50d52178e2f485e30bc9468689591a0a34f06a437851798e5e1cb411084bf00d145ce074866f0b89421638490d91a8642128aac7dd14a1424e10d8824a10b497c84945418e2215048749084a21b1a2c56b50f1888a0f22866c7fd0ffe005a860c445002d42ce585869715fd427e3a78963100d424e1919270a1232a6431a8a9a810f225c5e940858fba2c92041c083010e021400b4d718d2e35c2842c7890e9941060aa862ea05345c42228486a04b18045cd4feb95de18fc58447fb8ff61fe400b46078c0e1bca78ac5ef0bc9204e38888129de32acc5638a9d16d2293a775c87b16513b6e1548304886f4c848ef862e858b0c5440a88170af60b1421b908516893b4e07385fd20353b06504879e9d2f444455f4e478c72212443b87790c2d28c631489190dae28c26f0d15b281536d64c88ac29b0f00dc01c89b5138d19ce5498a9500b62a6465a8a9b11462a744d68a970ce636fc81a8aa5147e29d46b3c0cd12dd32d62c28cb48ce717d444a886d10d21d5c54e87731542296c3ef867314ea0e645488cf70f424582339c89508122a3c8498868881347d45f08673081222326a5c7691a1a391c27d4c338e161efc444872d0a9230ca691c5f50f65323e44686731c751f6e3ed8aec93730e645e0454b8a96170a05cc08d089901fe4b5807f003225c444a8321137202e46168c8e817325ac4dc80b9165625c444a8d230e6e3acc190807f1126055c5f089270c6630b45bd91fb1d52359c99a40b9880a0c844dc896b00fe00644b8889510a630b464780b9016a0d5c4329112991f0c8420283cf0aba018c6474d2392d625c444b889513620c8442989b90e122b1c5278ae9161a2c0c0e590da991f019c157867b124d26e603f8971064210140708d4b06ae08844328ddf0b8925ae03f801b003225c444b805913722dac886931912d63e125e2ca51160a35c454f47218946264203fc721178a249c3ea87bf080a323c4b889b1292e157400e870f00fe087c4318b848e430c845e28927186a1c844294c8f978a249c4b8840517c21f4c0749155186a219439585ca98f7293c58c8c7b161931162e185c50a9620025e2c971112a0c84202888113723b045e28ddf05560d548f088630e692f1684f8201188a1c3442949b98cc601624d8c321080a0e6c866835506ae016407180d913620aac03489b91116153444649b9864210141cd835701c6433402c80d913620d5410082ab112e323c044828f0f8e249c3198895178a030474b8321080a0e6c1ab80e3219a016406c89b106aa08041558897191e022414787c7124e18cc44a8bc516563acc4dc4c8f8642059c644844d1ae5311604380850106004a5e2c32107360d5c06c80e3219a01642fc8bc5010e020c8f54bc58642214c6f087170222059c2ae49b1864210144d84b2d96da3b5440a49b9864210141cd83570182224c44a86c30b663b524d8d17321e125c61908405111622345d58be10faa06148df821f0ab913c65698a4519f22a4a1a1cbe105cf1c9c76d4257882a222a076c7a910ed010e1188080803f1efc38582e6802f004c4d89024802725c41a190c1085e0054009801701da007c021902906e6095c93584f10fbe25463ae895084af43048148257234e0054009801701da007c3ab876f09e2361ca6d4429829610a24b8c257234e26e44b88c45002a004c00b804322f20e7481490c12166536c60e8f1509e126e600a80170026010c78a8257234e005400b801312e231142fd89b90b32536c278805b1fd63b4a4b8d4db04ae469c00a8013002e))) (q (q (ReplayFast.packedGroup 6 0x1d5c0198cdf163e28ac4d18b23162e29b47a78a9f15b62a1c911836d04620c3457c887b06be205405983f3088210fc3d6811d121e22fc34988fd1f19337e3b986330eae00cc9588d8f196d31ee02d886f1b1a170c8ad85c7006621b463d8773115a1d5c070840b04424c6c6ad835518261ccc1918349196e1e8404190b909864a6440a9301177e3b4263dd19500b530fe0738fbe97df132c61b40eb90a237140754b818ff61d4a5b5c0ff13692d8e87786592811057e0af863124e6470a596c5f902222e024b5ce4914f1057e00d808b02bd05964288071864646f2019c0710cce19a45b182b30066016c02c876f0e121f543968e1110a6059410d8c3f093e31a20b2c96b093e059461f496ba372020c05e86309063094c36e409f954248fc54440718066016c04f8071112a18045d646dd956a2ac455b8aa714ba4fdc554409f8dba2254038cc57013e00cc02d80590e12350c42980bd0c5e18ac0388f8500ca4e5a36ecc570066016c3b7928324f110665968aec813f00cc02d80eb013e01649a9803300b6027c20c801d01d61dbc232c85304062e1220cc76f01d6020c31789190c52060c849821b1d9e137c44a86b681d71c4c38a8082813f0acc019805b01d6027c032851501061c5429e939681d700cc5f4409f81d6337c04f91b88413137c73b40eb8ada201ca2180891cb21b72019c2b30cc603ac6f78897112a082401994d921a241942ff88612642140420c888f0f422f843ea80e901be20c43428279257e119498d8647203231ea20cc03329b203ac8328def10c2225c44187350653063415b8353083100ce10480eb1bde198c159938d23aa014c6b581470bfe218443284bf006625ac735832892d7198c8ea8033028e4e34447872b06ba0ca691993e525d508260758def112e198c1598329271a47540298d6b10c249f4019c663097a12fc3848f251b52214c104815900650ca66f78897056622545628ac91596198ca6c90d10bfe2b045218abd0b0a49f4821870917de514a075d483112a25ac33194850be217fc5b590651c3a418c13c8fc50d6e41ac19480eb20b2018c1e691ef051d0ca6331801906512dae3318b6aa90b198c2e18b6ba3aa056c25f8be122dd0ca60b1832916d63f1413c86b720d603e2a41cdef00b143268b48ddf0faa43226d7c2b31b5d51fe44a84089d7f29e41868ebea8f733cc54c547595da46d655f91b515a151b6549946ba4c234a2a33cdd71609519635d8253249a2aa468e8aaea8c303d44da545981e62a427efc80d1952012c1188a5c8f2b1cdc53c8a591fbe1e52a05c30d0e6e367c217895f06be0fac7c58231281551568408b26a36b42bc5314f5599ca31fa37bc08b03b21aac37b44739eaa11cc96491b4a73b1dbc1cf886ea1f71ebc7fc4c9da1f6290c64e8a3ca1f743ec1c2838114bd43ee53c838b14b142f651e804b148134e669c8b0e9d13292c273cae515022a642738a669a7351645754747a8aa2ba2262c4c515d5173e159870b0f7e34dc3b78d3900b61d1c3e28861112a3a143df870b140a007c2e787969d0b17942f481b71d121ad42b587968e8f34e469b82b300fe002c4308747185a17942f48325217934e669b876f0f7e0acc2f88c2d1a7243440598e6700fe43ea69cc76f0e1612f435f80bb0706082c08a879d0f32022469c4d378f7e53549ce825b0be221bc616834504063a1469b80532701096e38587bf0e5a535498f929f00fe096a9cec70b0f7e1cb4a6a84bd09424c7c03f939c96b716140e58b5aa8bf2c1c529945b999a2a22a2cca51160a33345435455949e2c0c5868ceb1509514e56387091efa0acc5658a5f008a1da47ca84fd095a130c398824f1ec146f619291bd225951463b8889f0bea01041cf8870a88f2b3c55f949b158907f615985fb03fa21b2a20cae715a22b94574898115c550ce7598c80a8630db41b1542f9de629fa68cc4951a31509e581859b15d1507e56a859b15a14fbe533859b14c5355e57b8c9515f1316662c866d1aae406a81dd03b16054c5e2cd9316a6c74d8c54f480b811602244055215958610ac5574d6994da298490a8a64817f02fc041407180e218bc315856b0a4a1c4c6b44e5b8986396a605c185007a0f2c105828e92d34fbc58148939c2a1812238caf70d2e2c0a159c8930ee61f24605886b1112222c0c882b308e225a40344c0b8f921dcc449884710d2222437094751fb10b7e16f82d1107d0b5660582d50e5d507652c90af14f5506e1eb8b44a82f0784452848a88ef210423b883ca82b12f4399540f9c4629b2a05c97514cd33063368cc09df71efc385802b1df64782896d12d0e993e8e2158fa2a7670c8c9d952e786f22d9a8cdd31525ce15b46ce5161911a466c44550c5a18a323c02b916097731a4453f47c58f8a2ee2a03c39d12f150164fe8dfb243218b2a01c86f10d617d445642e785ce3c4a9fdc4df217d4fde3ee90aea7df2d9c53353ed803a1c3ca574f979f2e2af29f5c72d27c712ec03453e1a8f215a46ce53d99a6a2b2a8f8c4c3088e2bec1cd90e324d647c216ac2d505620c0a9e9cc0b05aa0c0a3c6c7090f194f36191832501054f2e44c8dd110be22442c78e6aa3c34784447400b92e21efc8628bab0016064487d53c981ba020a9e3c7d5219d4f163848f6124d6211426e9266a15f1da485753c18ed233da9dfc39b2777) (ReplayFast.packedGroup 6 0x135659b84d483371efc3db89f50f42066c593933d156d066e3df801513ea3c4c0cd88a91d9e17fc2f98adf16362c4c9118afc8337066c3df801513ea22a602d8aef16522ae45898bb31515082e3ef920b1151066e3e189f522b61efc3db80150336451c105896ba4162c748e088a995fe2b8479d8da6841727d43d0820b11522aca105c9f5002a1e84105869d95522ac49118aac84171f7c12a8d8b221229ea0cdc7a119c500563df89f50f4225ac1058ce30f6e25ac00a819b0d39082e3e189f50416245e4f087598e160bde6a182f68d3b2c9426acb190eb2215a17bc6b30105082e4b587b705ee082c5928a6f06f62a82105c20b12d6005411587bf0d7627d478981690f421c2c48b8b29135628cc55c8aef16362bf43ef90d314e21a747dc88150b32135487e86512015250617588168d3b2bf42cc87df13e6133c640869d045e1d0248bc015166d0bde105896b002a1edc5fe891705ee2bf45a08af6922f2bbc5a08ae885ef1e843db87bf1e2605a44fa896b002a2fd401c8bfd0d76166442d8b29135628cc55c8b1b0fbe357c6d7869d1a2642647dc88b7122e250417b84d50b0d0bde40a88190eba0bda34eca3313561a7c34e88d30ecd36be1178a7097eb25ac00a87b717ea2ff65928bfd1631082e3e192191e2649d4351820b0c561484667c15901052ff63ac885897eb2fd400a896b163635845354bf593ea25ac5fa8b4101022a8a5facb411571250e55590132845082e4b5801504561f0c90c89f50f821edc351862b10023d0c9f6924716f63dc200ac7b712d627d438589430416147c3c48bf5002a08f43598e3c97eb082c3e190b68417250c00c87b712d61f0c90c89f50e1649d45fa8ccf0f3e2804504820b1b5e022c352862d17fa38f6951874e9b5f00747a84ccf92861ff4a1b801497eb0a1c36649438f8648644fa8f130e16250c96e89e10106056406f862f0b923d0c85b8d8d1181278629084bd1bc1250e4b587c3243227d43858bf50106348429092b90d0a1a8c4a187ff199e27846c68752999f1c2c29086cd0986333c5778f4715f9333e66782da99c7338c5944bf592d61edc4fa870b17e936666af8acc99c74f5c5454bf590a60c9475c924692d71f0c90c8f130e1625ac00c801b02b218ac96e8fcb0d461a9c02d876f118125ae3e192190e1625ac0418d210a424ae47e5805b0ede0b6c366496b97ea3a044b54bf58f8648643e0870b100241cc02d876f2206214a4b5c7c324323c4c317862b25ba42dc3c486a3002e2fd402d93ff12d641ca5fac01d047a45424b5cf13030e03043e1921925ba27d43e087bf0f6e1e8407785fb0b261be44518bf512d62a325facd99118a327492d926e93eb27d46d7805893eb38f44fa8f130f4221e40ad83d30f42338c0dc8d651c86005c5fa892899c70f4c3d083cd0f1e338a6d7cf1302b61f0c6d74e3d9b2a1efc7834dafa2b6326e3178521178f30a461649f59e26056c4fa925f032218aa4facf1302b62f1c61487c30f7e240464d808300ae063c4fa4c9b9202147c318818502c601a4288808298530c9c9c8407b80f629ba4d8c68b0c3121c634581fa8b2b1aec903410f95ba027c5928edd14dd027e04f8b1915ba043c02d8b070b2a17e43008c9b15f516565508f45013e2c64438889726de38f454489b10b2921c604f8b191b5e21c41b4839b073a29bc6148aca9b5f1d5c7a2810f013e2c6460687c51b5d3d1604f810f00b62c1c5768b270c7e166c08e8a2f13de269c7a24f819cea423a7a2c3310b653bf64518dbe9c7b0c347968a6e98df14f46d441418b422e92087cc6f0282046c04f8b190bfe2b741ce886f04921d5c58884bd0526493465b8b0713022bec08793ad1c793b3e07286650b89326e4c08b10828317fc56e809f1632050459394d9160e31bc96189ad15f531be08d8a89013e2b2c5508a6f163208c476741418bfe31b408d8a891cea326c2ff8c6f0b963bf4319839d028131be072809f1632046ca678c9b154229bc5448cb718de3c4c399821117293bf68558f809d9f454c852414198fe2b2a08dc0e7073617fc73a91591ada05040d48ecf1c3a046c19284bf1dfa52641ac4e1d9c3a3512767c141073617fc6b681a91936472408d4e77873a38ee2ff886e821f043c35f8c9a995719fc29f854d0f2e4abc7424b518c32185c0b6849116a130a61188cab15112d86614840716c2377c4444c29911a19dc71d409f98522a249df8c291cee2c447a288611d9e2bb4544809f15f647c48924f4598522a241cd8f0c9d9f2a241cd8f44985330a41ce8ecf1e8b17fc7864ecf985239dc44b88a315da027c5888b2715f61dbc384807c98530cb404f8acb0ede3d145768ecf160e30a430087b328a930a657d8b0715da1c243b7832d162218d467a84ad185247bc7b04c29960e18d457d869713de269c6148ab69e8b2b2c196809f0bfe2a841868f0d06d24974384876f05193b462ff80330cc6014c07293fc9d9f01649264e77813e39665d6876f0e1217fc5e88e49a78a3d14146409f813e1dbc2234e1d873617e487c8d090dd235b204fc5f9013e37161ce8f0c813f1c2456585f9249a4c1c26f85e901ea027a6dbc3eb0671356e63f93090c66401a66fc01d09be49aa63dc05b10de00cc43691950ee622b463d875719be36dc5864cdf8ee64c6c02d8d8d0b86456c14a863308a2)) (q (ReplayFast.packedGroup 6 0x626540804b155d05fe04f8a5282b329145268943169d03760bf8b9f0f7e00540ac8f130f821edc3d0818903a6369c9ad80dd08de2c0a06ec1d31b4e228c43b863307060b9c2fa860101ba37f40f18672831305fc3df81590312074e5468b1d154a369453941898f6e2dec0bf801502b21e840c48a83161a2a6c6d28a688313381c5838b031afa2b520bfcb9f0f7e00540ac87c31e261f043db87a10e16109416588010312177c33c91f71b5e45c46ff84731ec2211494f801b093e03bc0bf85650902064c43289fd0bd20dc20bfc59723ee1e840bf81d31f6a0a243c580130aea1a1443b8b2715c234a458a45df831220041658425173e056400a8f130f7e1edc4518bdb03be27242b2c7c30f821edc38591711bfe121c7b0830520fa0b3c94f879e831320041658425173e056400a87c31e261f043df87b70f421c2c392818922e215940ef8ffd060a0b3c45182d3007a219c1c14565a2e21e848fb84731ffa05fc0e983cb1f6a30a4144878f002646b426d837088e747dc182907d059e023404483c90f3e1ad463c93d506e321dc6978afe831310946e181891b5e077c1698ffd10ce0c14046859306e21be20c4cdc307a64b240c48bfd0912219c23991f710f6177a239c4730df215943794bfd96f60b94182808d0112164c5fe86f9199217d435c4bfda4da3fe492648018f6e2dec73a82cb084a2e7c0ac80150f863c4c3e087bf0f42027c0ed839d17fa20046e18421090a0b940c6908f1ff249b26e1c8a31b5f47dc1299465156120061ce917109020b4c18282cf10c20f344008f0497fb2e7c1ce8f1303b639d416584250f7e00540ac87c30f821edc3858f2b184a19e48fb8b2b1b5e45c45fe84811c160c141678fb49b5f404c87e92929393404c79f8e35246242f48bb8a77155e18fc64342cb973e1efc00a81591e261f043db87a11b4e0b2c4e4926885971edc3e08f13173e369c212801502d21efc3d0870b22e237fc1654da7914619bc2fd838383be3c8a165cb7b07062c9c1658b1c8707369c5348a6f070629826d3cb7b1b4e2c1c7038b109b4f369c58089e31336288c5868a9b15ae10fc22088770c8636bc45b87e1168936be1788ff89b4f0e0c7038ad4870721dc31986391606488c57993af0be23fb41c14b9f8f7e1e843db801502b22dec6cc895f189a23149b7842526da023c3ef8da114be2a4455e82311c0e2b145cf8ee315812e7e789866f0f86430c6ff8fca92bf257c5cf8ac714f2297c5488da5861a3cb25cfcda516322a245378b9f154136966d28a5b20462a726d2c49516921e545424d9996f636646d2895f1b4e36bc53a8a5b1b3f367c8834daf9b4e125443b819b28161e526d3cac3254221da6d2cc4d26da023c74b8da18fbe10bc02f8a5a9b332c9c04f8a8914a62a84565846315d9362e561859b157d35868fc8af69a872c5456781cb14ad34be5938b1d14e62c54570893914ad0b36166811699f74d9c9ab85d5190203fc5224ce38cde3f2a5fec19323ba04ea5face711486297c1bc8a90841f087c1074b41958e2b045218a91166f3bbc55e4a3195e2529455547899a8639ec04147018de2219437a42e794e6298c8888a6682b31c2c40287bf1e261f043d0815901d20b9c1cc918d06ba462439585c906e318cc43b85de85cf056478987bf0f6e1e84173918916f60cac64887df1a5e2652195ccfb16310c9617a8fa285cf17ec8b941598f7e005478987b70f4205643c48757259621dc8fb819b28fa0cac31f8da482b30dc419183250106123418587bf002a1edc1cc8159135e2c9c4fb8b1d15e22c2c2cd82e710d6228c8fb8b151be6213c30c86171a521b0c2d985b10e02029c2948ecc85cf1f048c683990f7e0b9c2ef41598f8246341cc87bf002a1f0c78987b70f4228c4393835d030e05641694a31873221ac0acc8a302b12786534868b14cd250e526868b14950dc63df80150f861f043db87a106e2438443587892322228c0ac85de8f130dc4a018789122f2bfc58e8b0b135a2b823c4c37110d622b4437860128061e22454d10515a91e265bd92d710ee18fc19591d886e30da41cc92cb10ee066c1b8863f160e299c3ae832a86e33e2c4a1432b960e299c8118ac2833747645744159a3ee21da06fc09f01bb4dcc58340158f8627d400a80df01ba056448b804682b3037406f801513ea1f0c789870b03361dbc48b8d43166e05641cc8bd31e1a438c0418521259e28c43028e751cf21adc0d6818f027505663e189f501be037448b876f03361efc3db8015115a396490f40dd8656037c00a89f51e261f0c3e087a101ba2ae45898cc315de278491d80e90e564cbc6cc40dd8f6e216c1b4837106f629bc06f88571b421d5c87180df002a27d43e18f130f4221e443b83d30c6629a466180dd0106278456840dd82b20c9406e93f503250dc686b8aa086571efc5948aa510b60dec539419b8e161d6429092cf09be4c2c087cd470d99037e087870b033622a43e189f513c2456c00a8f130ede214c59b91030656056406f92fd0b8a476c3c486b6821f1efc4fa87b70f422d04671885b06e236840874b4193ea1edc00a924704a649341be8d6114b925f64be8af0966f147c3fe8ec112c51e267898155208218ac3c492551e3922a63df80150f4222a46e18a8c91531efc3db89f5252600543df89f50f424f420cdc7b70336) (ReplayFast.packedGroup 6 0x2a9a1fbc1750ee217fc0ba83f705191c6e3848174896f17242e182338bfe44c20bbcab102ee08cc31b8aaf0c9a2aec25b8015006512de0ba8ab102ee08cc3268abb0c6e2abc019871118ae2a9c2938633275629dc54788c5214a08943b783379a6e0a320bbc63302ea05a4327863b02ee05f455d8aaf18ae00cc55387110f8e214c12293cd151e23146418a7684670cdc553860f155608cc55d88971dc229045588c57155e1a2c3198eab156a2974406898314162aa439d8585008a3e5427e848f194a1e9c25b4233866e2a9c3078aab02ea08cc2ff8dc4846729043078aab1562297440686331306282c4e58aa90e760114547837917de2ab497092a904662ad438d8c530b911c6e3078aab02ea1c4442984bd279a1dbc38d4bef8b0a18cc89c42338b0a1a446f285d90baa132c42685a517de232c61b88b9087e08cc1b34bef8f5e397c43c49d9951e4b845568ab10d2229044c18a0b139629dc71a836f176217647db8bee8e3705d43ec87dd156a1c443a783f7844a471219bcaa91562183c55585851a960cdc2ff8d0f02ea203439d871b0fba2ad4388858514ba368c3d087e50fb2260c50589cb168a22dc3b78f0d1aea1cbc14a839b03fe088a19bcab11482161440689831416297439d8da30716011417a81cb025644144ec911f066e21d41fb4d4b901a2ac43f1873b0e35183e0ba85ab0c1e1aec31a915f155e350e66480329a1f1a54a094cc98ede4c7a307cab11992228c0ba91290c1d332655481751562183c0208ab7154e29743b793bf14822ff61c580450e12352c79e91048c1f05d43b7860e8d3b18044518ec88c1f29dc558860f155a17d46918abb0c7e2abc60180f517b62a9c54788c503d1183e307860114ee29040668a8f01fe29dc1b78aa91a822972307c5990b9a29dc0ba89831416272c3d98abb0ca619443078aa7151e231471a8d4306d634c46db822503de1bec7929027091a429c7f2460f82ea113e4518bac839b31fc55d4199990e29da0bac175039a2aac02d8aaf03322ac431a844f0c1e2adc159948e8c1f0664558869d1551113e0cc8ab115520734555805b155e1a2c65a8bfd156d066655481cd00b62abc5558ab3033240745564199951e05d4553819914ba0dcc3008ab30abe2adc2278cc914ed113e0ba8aa703322974300855f156e0bd45478373156608c45548763039a2aac4c18a0b1396351444a8abb0fbe32a487d874106320c5c8919099118e1324459419995662a3c0ba8aa7155229041ba81990bea157c55b875b14ba01146874199951e2aa40e68aab1566016c557859b033105d655481cd1556016c557859b1566183c55b8773151e05d45ed8f2b03332ab4970844e82eb183c55b81cd00b62abc55582b3157618fc2cd8ab102ea290466281988dab0844651460f95662aa43078aad099e0734555805b1afe2aba307cab315520734555805b155e166c34e8ab1114640d42fa8dbf14ee29745208385019a38d402281d1024e2e9410880f5156a444c2f485e701ba183c399469d839a2aac02d8cb5155d18861089104839b073455b8a5d0c422a9c54783730daa2acc3ae82311552046c52080451a19188636a8ab314ba073455b875d151e08c45548621206a2ab43ef8ee28c43073455b8ab3156218842f8869c8c431b541cc8aa9039a2adc558858515661a745eb8bc10c422aec6c98aae8dab36945588ab314ba2a3c0e68ab714ee33cc55386d514821d74554869d0b0a17c489b80b29b4b2acc52e8a8f14ee33cc55386d514820db411885fb155230745568d898166518435f46d582ea092455841cd94ba2a3c6c48a771b4a22845538373118a2acc1188aa902361d8c36a92a5039a4bea6d2c773156629745478f65155a2aa408d8c1d148136263b98ab314ba2a3c1188d4311423d945568d7d148230745544d7d8bfe45126a1ca8f154e23148524d2f8e1a020a120c92b1551073607a83648333321453b4175873a2acc35d885502ea1dcc8a28c25155217fc55682411d66344c5554175956e05d4555805b155e18d434592f082eb2adc1ce811d156611444c18a0b0bfe297439d8aa91cea1a743ef85852586309470e8abb14ee1884557868b0c72327c363887b0f5a1ebc0ba88b711f62a3c71a81cd06da0662310cc7b0692437406e870b0c4233fea3c84528d3b1aec34e4cfb8bfe3b3c0198ed129b2014c3e38329025a535239cc84b0e720d8a664ce351fbd30c69e6835a97fb16ac31a80410ee648942238ba71ed22902496c4b5125a1622485c69522290cc6198896e8473242c11c4b719e2645e25a8c0691c22036a5a7c1b7236527262fe85c512873fb406d45638b26158c35485e490cf13ac2d84801962a161459347db804a2d4233ccfd3150919ce2e68cfa8bbf00948c745d78d2217622cbc01d1d1d15d60ae85d6841f0c8c10741639b1230a2070ccff0065020e070808282af055c041415d82ba020a06bc0d70105036e06d808281b3036404140ef82c6020a05ec0bd010502de05b8082817702ec04140b5816a020a051c0a30105006e00d80ee81e3006c07841678036059a08bc01b022d006600c8166822b006408a456595d21f6c5b84473964e29cc5678c3115c111be533863f14c50e0e9508ac286e318d4a1042e78d0e161483686c90c72350a165cad703c726b457a41d3960e2c0c56a922315e5)))) (q (q (q (ReplayFast.packedGroup 6 0x27c2fa80f117b6348c43485470e12477c8f584e11b62119409886330da244ac2f380f50222504400b8e11043a08f43d0939f1aea1f6460b8b9f10ee2b3a5cfc175173e36cc52d4b9f918a3e440ba41319a4617d4437870923d6477c270836917b635ac09880c101ca036c35591a1002e384410e823d0f423a849cf8d7506161f645cf8c1794f629e49e08a58973f23140ba925b159e3e44539446581e217d404f85470e1247ac232884492bf080c429459f831a0f32098c5f50bce04c438045478bea21bc1b48d2317b62dec73885470d46305c32c805a8a8f2dec2cf8d990f42151c38594bc8b3f4de42a3895f26da4ed46d0902e81e317d473a809f01e222544518863083e03d42cf42af855e0f322cfc59f0eae1dbc3ca85f5173e3df452f8a9104620db44da4b9f905211ec5a48c7f0a8e18cc7f68bc68f2b29e45428a75092a1e522cfc76f1052016c6cc8547185a0c2c2cf86d394f22a1452c8d1914e9167e02d859f15222a648408a948b3f016c2cf8f7d14be08c4a18459f98fe11bc679819a8a8f534c84392f50f4629b458b8cf3159111ee7bd8174883f30e42f340f18ede1d5c2fa8e75013e21b46df83690b3e300c2f3927b0bd2444c3548a05183e139400b801d0a8e03c40ee81370da6059c855841f0e662d944ea82b7112236647389315079a534c84392f5084a1e8c1868a6d16ce2c5a20fc7a117c23662078c76f0eae027c09e86f90c66063c0b380f10cda44ac738827b083e1e845cf847b12be10941e6441f8ede1d5c399841f262a0f34a6984251d26257a2a3c5930a8e019c5b2459f8bea21b41b48dbf0ede1d5c72f8dbf013e17d43ab876f01ea21b40978e7928fe0da42cf830d1aab0d8c1b0842f1be24db22cfc76f0eae2a4452d8a9d140e25fc4e38aa50fbe289c1f58a9f10f630b45e38633061612346b58d551f32167a73cc5f510da0da4738c1750096397e542879514e938f632288ca8c2318446934e2d953218fc54a4e0b85c24bda6fecb0315d236bc5634dd394ea29eca178a589b8704dc8c94db198ee164a6d7c63f17cd1f1600587c49b4f37f477a8a3c9b4b3d241464d7f844a35d2006c63f001935469f6912c9a6f292c0668ae498df08c46d843318c7e0cc2623c12d21dd2e6e2f88dd296eb374c0594abb8c8a38b255bd12b032d2ad607780be95630764452882d0b1e40a2557c6a90d56005a556c7fb01421d4a555c05b0082016453bc25302e92766180912a934322943fd89a113b1290645286a90d5627663fd801705fe20fa4c1c317207900fe26f84e1007d1cee452918d090a120c0ef860f860201a2120c241035e0062120d241035e059a0e6c5ef09c217920ccc7a1112105d60ba8a8e82ef1dbc418417582ea1dbc4c181770e762f4a0bbc1cd1556183c5208241155a05dc0cc473b8c1e09049708aad1306073455588a30b522ac2120c98317b62ac41208ab702ea183c5548585039a290452e8cdf0e7601144ec93ed1e7249aa4ecc1750e1207345c282110c1e29045558ca314ed260e3078a4115522a9c1208ab702ea2ff452e48318e1243f2307c241156e05dc3078a77088e0e6c556886f1552180455a460f8c1e2aeca0389830c1e2aec3d9832d048234dc41847b38c021eca4c1c1cd15562ab43078abb02ee05d44c189cb263e396401988951d662dd4558460f839a2aac0ba8709188e3cac1ce8ab1184a3f22120c2410c1e373c0ba460f82ea073430786010bf21674120c2b3157605dc12081748c1f183c52046d59aa235d2307c60f154e073455581750ee22e9c53b80cd02ee16e42568c5b0daa2a3a307c2b3157605dc0ba84510483010499141cd93b22a9c3078a7704820acc0e646dd8bf62e6a120c9d9154e05d43b78241156248bc5574241956e1b744ec8aa704822902623cc47154d2abe3078a77039b05dc0e649d98dba29040ba89d9112e315c557876f17b23d945588a8f201a2ab24ecc1750ede27645ecc5fb17b127666378abb15522adc55885850dba290452e80450e7605d4384876f0c1e27646b7c5f1268a3ce42f14c6f82ea1c243b786dd0c1e29dc4508ee91eca2a3c146836925c208944da4ab59a7a2ac236ec1750bfe37143078a7702ee2a9c0e682b3156a17fc0ba860f0dba1c443b794d50f7e4e04a3c872d0cc63b3c6374ab5954e05d42ff860f14ee311c55a8aba988f05dc63f460f8236183a55ac8951759183e0ba8c4700822adc3078399154e29743b787090e76320c3d08d6f0f864df455a4d6f8c1e311c0ba87090ede320c6a58731097e17ec8b980689a9717ec1a882210e56338e89585ca99071cbc8bc8221043e338a629c7090ede44141088d6e885b10b40df845a988f183c1cc8aa702ea311c0208ab6988f2904558824182ee0902307c60f02ea2aa40208ab7156216140bb876f17ae33bc556471b918a3702307c1750ac717ec786417782ee2a3c2b1889511462aec553860f14ee428452e460f82ee05d43078aab0bf618cc38d90f921092fbe74080828e372ab454781770ac6228c553860f155617ec52e83731552046c52092e1008a26445578c530d41158e0ba860f155605dc2fd8bac87ef17ec81990d122e6311c2a1856282ef183c555817502ee2adc020871b17de17c41fb4bef951e05dc55b82b31576183c5558175008229dc3b8863310d2171445080c12612) (ReplayFast.packedGroup 6 0x481c98d87d91f823a92216ccbd068e23cc5ec82ef07da2c7c0bf8a2f134e27bc5eb836907322a847ee830d211a23221a3c3ed263632f43ec842d1fba0d1c57d82090c8f4f3486c434787da114465e864726de2a8498d886f06d205fc3ec80ff068e3a5c2d0869706ca396c2ed434790e6114498d8cbd0c8e21a4456886f085a3f7483983470fc71c5442947dd9b2e05d2323c3ed02fe17c42fd8afb05de3bb4550442d88a236cc1f6ccbd0c8e0fb42168b6d1c7617fc434839d12ae22b2216c7dd197a1f8c57c842d10de1f743238b230fc62be41f6842d12f229b41ce88f3276a367a4bcccbd29463f724abc3ed197a3cac47987dd26361f6438493bf1aea3f741128a9f276a42923f1c7dd14da0fb43238b23263632f422385f91fba2a7c8508dc511e510b62d583ed0fba191c300846b05de506469e43ed8fba29b465e87dd12ae2c3c3f1948111e62a7c4f589a31456191c5919155085a2db49da9163071617441f6817500b23a5c0068ada8fc710b45b687dd22aa191c5918fdd019a1f8c31f8b0500b205d45de838514d91f8e3ee8647164627e43ee8957161e4c6c4518bad0fba255c58791551fba10b45b685f5190e2be2216c7dd197a4c6c4ab8b0f14da2f6421688f322aa191c5918c5308d510b665e931b0fba255c58785fb10de0da45ec88f322aa191c59187e30fca25e454f93b514da0bd41f68455192e10b44878dc90c860c84582885320e61c563898715010525e665e87dd12ae2c3c5ec88f322aa25e47ee4b5b886606fc8dd49798fba191c591931b197a2d243d087090e5e11ac108910514d9255e3ee8a6d22aa11ac3b480450fba3d3c235931b0fb23f1a323ccbd0066255c4bc922f05de2d6c74b868b0fba191a5add31b197a25e44ab88f30fba1f6471d836907362a7c7ee830d19521c246bf497996da00cc74b8cbd12f21ecc17786350d1634a4235497980663a5c5b6895711e61f744bc889505de50ec86d4979a2aa00cc74b8b6d0b361f744bc8af90d2e4d8c57c4979997a21a44ab88f300663a5c2fa82ef16b611aa4abc0331d2e1f7465e8979010e0e747ee915512ae2db46e18af917b633341774dc38b361a5c9b14957997a225c4bc839d00663a5c9178f651d663bfc57c45cb8bf62254436866d12ae40540fe85cb1b8645b274bcb070fba2c12749c17f160e2c4457d8e8fa01a2a820f3c5ff03ce39e606d813c997b1dbc98d46878d0e411465e4e718bf640ca61fc39b0bfe456461f4e5f9a321c7638e85c6988f17ec623886e9c5b17d474f85e90d56517266fc76f19bd37f63ec931b09be3c726f8c76f1e152e265c4850e8caf21dc20cc5f10bf217d44398df126ba37f496687a30fba339402c817525da195c20c86490ca619445268a231336278c53483790ed20b147dc88b69bfb17d42f88ce500b205d40238be904a537c62f885f51556339220ccce500b205d402392ed14c6094c0208aed0ed22fa496687a308312fa6388885317d201c26f6c7f30f312dbe5b78c890c5618bc2b5801696df05845b74db395960fac0bf8aa126de2e2a6d0c04b02e936662f8876f0165322e387870d0e121bec2e393432226322a4d2cc17044226942e38357097a4f3260bc359182e0d72697c0d3000a37b266ccf610e621cb40ff88211ae9305e428918b2799105e20b84159bbe105460b441799b22f8407484170b921cac25e8c3099b333640738a431872170c68c873306a6297c9008acd1a0e2af268cc70f1a5d33662e48c39897e4eaa60bc6771bbe2f841108c1706b62144a0a93cc982f377c110867717c2170460b4b9fa1920c845cf8ddf0cc6220411091e106b6305e39994491a5d2e7e86489270f9222ba13ec63904f92dfe52d8a93215e2a424cec0670fa62d92476c24f151623b452c456380b205d2127ca79073e267453a8495049e28f45bf8a7d147a29d453c8eed0ac62a0a5bfca7514f203fc2d589911502016466a8174933b29ec5428a3d14b229d460e824f849e29fa476ca7914ea3e0c8a7424f94b229d44ce8a87049e130c4768a8504621d0a476ca3d14f229644768a8914f626a63b78bfc933b0e7c51e925114f229644ce88ed1512370454185f51e19267653a8a79092a494452c8a8514ea08c41af830b1859093e52c8a75150e093c66c8a848f2b2a1452c8a890eba1e52127c39f0ede1c249358cdf17ae093c5c248ed873e28f453a8a79092a494415994511fe22a3454185f1039629f4129864902ea01645e74745960e516c0bf46e9822a022c9ce8c1e89c344c407d932688df1d1426f82f6883f17d40788c0d0736107c87c80e70dd23c1220fc0f1088e1d5c2fa8c0d112a0e6c77e809f277e51f473a805b133a05d496584e10e16107c4d4821f04421ca4a0880690a2e12ac261846f0fbe2dfc476446fa59637f43a08f8b08de0f6c6f88c7488df21ec4ba846f0706174454c49a9813e3bf407885f5181a22549df805b133a05d496584470eae138406e89a907361c2c1aa8733279a4a7c5a1849f26723a7c354880893530f4c43d846f0706066c4e88e2c933b4efc2fa84470eae303444a809f00b63654a6984e1a6361194237838303360bd4270863f1339151e64a8aea89c34694582446588ca2a4452d8a9d153e4bd44d4446588ca4db4217902f2769119698d88770f462b2458b942914d904c6388930681e3)) (q (ReplayFast.packedGroup 6 0x22fc4678bb311ee241448a884f042e07cc05881f126d510f61f0887b04aa14e47db8e2300f20c3c5af833f071200940bd88bf119e23dc47189151a5e01d62d780c7109e01d421d843d14223f5a03ac82f181e01d45084cdb87c20e0c406887b04aa14e47db8e2300f20c3c30689750c8a3fac4c789d7117e233c46588e3122a01cc1648b5f067e0e2469742c987c221ec32282550a7201e41878cdb1a0d07ce1f0830f075e4ca416481f29a0f2ecc4274c998c663d0c7f54bb580f20f8412a887b0c8a2ed48634b9784aa16ac3d583e110f618cc29c86bb00f20c3c5d78b97067638a480080c1218e3dbc2e289030bfa2ed400089bb1932085a5dac53900f20f841878bb519b6213a5dac7050f562ed25a3c9f313562d1a5dacf6f0ef62ed266dc6131ee607c49944c5d8b0a38c25dacee707652ece15191af02410e0e1c1804a89ef0cb4a62438380063cbc1c144d1865a369c816407580ea05421c1c3e1074e0e0c02d84d109ee2ed45d98c5d0e122c447118255161e1e8463ecdf1295a114a62ec8a1224e2a6c1ce8c5c976b13dc268838315ce0f8412a87a100b60e9c6f8876f0e121cbc1088b5f06d2449c45094ad255913de26888a30706016c683912689a30e0c2688873065a0e9ca238abf00b61cdc1f0830f074e3df438484f71596095471187a1159245246f844f7913e3ba4812836918fa290a1c1c4d110e613dc1c18d6289ef2ed427b8cdb1a0f0da45cb82110ede1c2462d8b85003a4eda66dc4f71146449a347c39d0c0221b227bc4d100f20f84187868f15ca2c0c5618bb509ee292c4d98a6689ef228c4cb8ae51e5636fc54c8773165613dc5834bb590e647dc6b1468f89a20c3c19683a7206e2afc57492db0ee62a543478ae71e562f6c5238b2b06de2e945cb8aeb1293084479a4913913e2ed2487c7111bd91346487880d18fe10ac6078171169214e43d0830f20aa01e41f0887309a22ebc5cb833b119e08444ad87b11f1e244c2d585af00b62e940cd49139692243c406830f0856415463f853900f2303c0b884d1175e233c4ad87b1105e1dec02a89490cab31fc2158c0f02e22d2429c830f0006213c35d86130ca913464878451065a0da41bf84d114c632742ff8dcc89a32ecc1bf8451065a32742688a68921f31fc2158c0f02e22d2429c882f061e415403c83e1121e009405388cf1196231c482891511c223c44898b5f0702034c6d785af02a201d4508884e922707c410b842b065a0e9c7c8924c921f0cec19f837f004e07c47ff407980f2283c04b809507c210ac22c40799226285c03c8a330096228448787731eca35f45038a1b212e27ea487c8a1140e3b841b789fa80f3000c6838913142e284c1f0887b0c6609543d0806f00da01ac028804d009e0c3c19d807901821bec384870b1e8628d44878a1b0ebe336a683c38713fd01e603c8b969227358c324863f1446287c4898a331a0e03344fd86010abe012a683c5ab00b60f84187833b06d2341c9dd89fa9a0f0e144ff491393fe18fc12a885500da01ac02683e1061e0e1c46c833b105e303c06385af02a2213c47b8913142132661c283e1144232647fb8d0713a5124e2498fc28a6b14dc29a887e9ce7456c78082c713fa2e3272dc0ef079d38ae62f80169bfb30a41e74dc98b8216ec4d24907920e3e143174dc58eda08aa2bec57d0d121b0a6e1c72d12ca1f5a6d9c41522851a360748be086e31a341b84d7f917e232c47b88b909223d32620c65902c231024abc0db0b8d1ade00e871912ad09e615b818d00d1014e385845321be09e44298203016e014c2e388ad025a21a213cc5f11afe1c2c229947921be17fc0ba851904f2012c4768221043e01a466792fc84f31c2c22994790a3e437c13c86b714021e64404912721aa0e7a6bfc70b08a651e428c88ad10c2198c98188531b52080c03182229ac303bc317940116dd158e5678a57154a2bfc07f899116162da42b14d3d960e1a2c58847458e8a2c4265fce2b15c532f652f8a911e822b1a473c70b29aa1efc4ea872d26f61e72269ccf517da420c26b8fbd09a6239a629c0591a86016a5dec21d00d12dd625e8bc696db17142e180e50f8e45aa12dc76f04b52c7e07389a4835b03040d6813c945704bc35f49f9873222b24f4cf0d0082373c1cf49a38be2373c5ba47c59d3a1f124bcc8a304a5255e3cc879d0ada148a479cac71b163afa464ca8524a22d9c52c47ed9ce62c323f5cd611745079644b8399081e120c24581ab1fce07922eec5b1095a37c2095c38b008a1da40e5858502563e54495846b818232fa1f6c7691e721d321a3c39d18490bbe614885285bb0fb40bf8263164e00cc74b8aa126ca0fb41318b27197a348c17780331d2e0b745b686350d1605fc04f93d9010e517a16ec3ed04c62c9c0198e97197a348c177868b15422c7c3f587ed02fe027c51789a713de3d945eb889706d20e7c479807f08d605d47b3831513d24234a0d426387da098c926834716da0fb40bf82631fba033402c896f1d2d098e1a38b6d07da4c6c65e87d90e1235d4112826311e60b7402c8e97085b166c95b42dd82fe2a841ba936f0bb9098e3ec931b197a1c246ba83ed068e027ca40839905de21bc871842d279a08fc044845f05ba098c24083d3255910b61f6809f1bfa18121a3c3ed197a0d1c4798bd9085a2a841f6817f15f6) (ReplayFast.packedGroup 6 0x27ec81c8a16867f0b246628a0e85930b241b98a0685930cfc9d842c18d161b1a12ac8a11dd1067e25e8db2812f137c7164093812e284c04c8a33012628bc16e87691e95024e04c8a330ede1c241598041146e280c12a819f0126409436e8b99141e27ec50b8a1b07d63f3a0cfc0991466067c12ac04114060da41bf91271142283a0cfc2b3146e0b240208a03056628dc6e78a0f07d6535a04ccedd1425024e3b88093012a3cac36e89fb18a2285a04bc2c1146e067c04b809904aa0e1c42b8a32870f0e64a40886f0593288c9a78e650d22106450d4255870e0b245194099941e026412a43878ed6284a19fc42f140d026604c82c1146e025c0cf8041145e288c5078711142639d419f8a1716e230fc03289fb071624aca6b93b10c720f6c2128a1f2772282a19fc19f058228dc04b8099142601045178a23141e192449589fb115a2f42164c09700820e345174099941e067c04c8369071621bc30089fa8133025c50782c1146e1c44a6b93b107a60f6c212842f141637fc87a8788812f0e1c19f8a2f0592067c388809701320e2439787d917f50e26164819f0e221cbc00a85410f3d0e1e0cf871107120e1c3a7438d8ed2284a1c4c2c9033e1c4472243878e22067c16d9004867f0b2479043378f6e243a164c9d51406067c164833705f228ba19bca0313aa0b240cf8711012e02646698a331be23d7c3d0874f0fb22062164c72b121e1c4419b8b5305de0b2219bc7110f321e743fe8d9c8593012c50542c1833e30cc1608a0f112e226c5198f17145d0b060cf821304ab28cc1c6885a842b53549e387bf0e5a51e429e929f1bbe4eaa109c2130e221efc39694d500fe38149f042138f7e535438889d50f321ffc68a8711066d07ce1568dd083e31c4426f87550bca2d3c2f4419f8ede1d5c0cf885d1465067e3b78a3306f6281a0bdc8170aae376a0a8c70b219d004600886c48247076437387f5248904861cb941681570a0c1e740798a4230a203acc1b0f9a4d22000c001070602c412a83e110f614e405582a3004e01d403c830f13e62b34215882f181e07c40b888cf117e231c4ad89470242213c7bc865482430a8c3bd87b081a717f42fb8ca081630e0c03a800113e6034c055802700f20f8412a887b054614e40588121105e07c485a877b0156009c12a83e110f614e41518079118e0c3c1968bb5109e094c7bc8cda824302ac013825507c221ec29c82a300f2034c00080b1117e248c4718383023a1144187843911b22ecc1ca833b109e16bc9f840b1870601d459283e110e60c3c19683a702d2193c0b88e2916260ebc1b488a503c21094682400187c20cb443d80011d6e38a2000c003065a1aec0588eb70001034e03a838301a62c945ef8a5281a7000c1c180d3024229540a8838307c202ac108830f13660e1419d80c11442032403a8079154605ec0cf8b090c8621fc3d087a90245067e57790bb212e2bf20bdcaef042a27cc35d802704223fd40bd8b09200242ec43f8afd1f5642d20bdcf6d1ede2c6c7908b2082a30e0c0908a7082473f3459041218d760f8443d80b10ec238a4000c30f00f202ac01383e110f6095429c8bb3109e0a8c46789150d760cec2d7900102a2184c00089d7172e4d7a058c0ab04aa0a8c1f0887b0a72009c03a8079061e22c41c38c0f067638a485a81230b5e02c2069c75702423d4c0698a3a82a302ac12a82a307c221ec29c802700f20b2471e412187062954538838301563714584875700f20f841878385019228843b6812115be2c6c29a8643008a21fc2998151099a13e20a8c3830156371418783e1161201e41c280c914420484321887f0f52085401389f304261db458d8f6d117224449af814b116a2b7c0228757209e2d545a3882f0582099a090c9f3004e3fd43b68f6d1635034e3ab8db88163184c80040ab861e0f8419f802516be01d403c825510f614e40bd80ab01a622fc85a88f711c604841c4884f0ef60eb41d9819f014e02c40a8412180f201d41f0887b04aa14e4187833f004a05ec06990b501560e0c551884f08720482091c25507060c3c42788d902431dec41740d3861e0f8419f887b02f609545af8383053641541d9819f014e034c31f8d9b02a223d448e8121087210ac091412187c21d845af40d387c22d7c1968eb7061e0f8419f825505360ecc053905510f605ec5af8383087210ac09080d311be247c091c8d9072904861c183e102422d7a055c30f07c20cfc43d817b04aa2d7c1c180790b5e02ac0f9829b20aa0ecc0cf861302a223d4470812283e702ac2d7817b0a72009445f88e30247034c1c48121870a29c2058c97501a501d61c1807907c20c3c12a887b1c463edc29c80750b5602c4306864502422d7c19f8025018222fc46788e3122a34bc1c481231d5a32644c88afc824302c41f0880d1c463edc43d82550a7201e43228027119e24540f98613120a0c3c4278073024102c603a85ab07c221ec12a85391f6e01e419680b1087a009c508838704a638a466dc6bb20012846058843d07c221ec7db8e231421114e385845281630e9c1968383101a491a03ac0790706341c4d5880d15de1d9c48688f11a76336c1f0887b04aa0c3c03980b100ea0cfa683ccdb101a3edc1f08e2310f610f40398a11816205c499481f303e23e8448840b1804e09541f0887b0a723edc7118079061e))) (q (q (ReplayFast.packedGroup 6 0x6e497e81b51b1a4b1c25e89f51852384405f415f9792436426f8c2881f7058422281b90c564bf45a285bd01f639d41d0942a81f7058431585bd0cca03ec8988bc702bd2d1e04589651c3e1c342304b458cc2342c1108d4921cd28e6386870f1cb528de077862e946b10941af4a338d26234a517c7ab0f5220ba512c61f0c36247c31d88b094473adc538944b1545288600b80a105b2083a50dd4110bcd247610f8bf88ab32c047768ac2846f0dbc186908d04fa21ec48e843f046e0d7a24bceb31656286a04ad1f71b1e21dc43d86190c2e1ebc3d6816f092e156402a8094943f22e44654a1b9606320456a4a179de22bda509c7b115a528464c08abc941729fc2d08a8087132cac1c48af314fe292431f8c84853b2dec505937e84cf4a6c0ba419b95d22bdc0cd8c87149e0e7458e8ae9160625bc0608f8084cb08c4022837904ca099c701829d0019283e57b8afb14171f7c0bd4a07916620ba501ca4715c63bbc56849ff81fe44844c88a8093f7231c41749f3813e2dec4fd87df13e610bc4a749f39582297c6c28abc929f1f7c4f9894f14c927ce4f987df285127ee73a8af716062b1c9b68a6b06e60bd44c889f781ea050c0de845a93e7299c530901d14c527be4f18a7293d71bf46e949e7958e428453549e395fe2b8460e8a56938f29945338a6b135a298239ccaf7160635c452743898d2e45946f48a4a82f708c439e8e030e822124425867313262b4c524837906be423439c843f01ee271a01ac0350711013601a804d02f5277e0268b4693b701345d949d7809a42d24e9c035009a35fa269c03509a514c60268530866300d402683308d0f00d402686868fb700d402687da87af01341eb49cf806a01345a549cb809a00d47fa49c7806a01348ff42c5809a00d4162400d806a013400645df806a01342ef4435806a013421a4767809a1d9a4e1c04d218d26fe01a8cca9377013499f49b3806a01349ca49a3809a33824bac035009a2e4a1fac04d07e9255e0268035274d251e01a804d1dcd24f601a804d20ed248e026915c923f00d47b9491d806a3b62489c04d1dbd0f7601a804d07b9244601a804d186d237e01a8f7891b3013401a8ef891af013480048d3806a28e245ec035117922ee01a88ba916b00d445a48b9806a22e2459c0351165233e01a804d1689232e01a804d11ad231e026803511a522fe02688be916f01344674055809a0152458c04d1195217602688b6905f01344634817809a2d52408c035009a2d323ffceed1479189e3138ac48f9b0e0c0ba47b1957a3bb4522476198ae33ec927473f8d2e185a373c773183645e22ecc763185d155e1c18a588a6b29cc5528b671639003e32c800e8a0b29fc5608c7f15fd13ee53d8ae118fe2af227cd12b1e850e560bf8afb1b5a2c4217cca2515710ad69e682b485ab110c1e64241848217a209fc0d9282204fa169c2050e1a036215ac0d906ad09561678eda83472c1c31f8aec8077122c15a82d2807308846e48732806f3f6444883011bbd00d64df803513e600dc3b589d2806f0be401ac9d3007200dc4ed80350076095434b869113be278c87784ad09f60b540d14255806e14144ed41a3806e276c01c81a313ce27bc36e8534807300dc4ed84f913ad00de4e3825506d2155c12a8399139e0da401c8037250109560d189e70ede00e401b8bd704aa277c02c89cb1e22271a12ac1a313ce3c342fa89e30ede30944dd8bd713ae274c12a81a313ce33344e1804113de0b563b489be84ab068c4f3876f17ae3c342fa89d713c618d40d189e720b627bc1598255008227dc4e78c7f1385068e0d189d30ec626fa0d1c39513b617640d18737007200ec39f86fb0dfa27ac06e87410fb21f7c4f7877317320b546628f650e5a1cbc94f89d50f351956398873510a21c3c3868c1b27920d6a0d1c1a313e619540d182f990ae27ca0d1c6e7137e0e544ed8737007200ec0d189ef0ee62e6412981750e8627ac06e82f91e6a2754385879d09422f1a0d1c0390076068a373c9bf007200ec37389f705661ec2373c9bf007200ec37387cd0c660e544ed87370c7219244ef89d721ba1d82373c9bf007200ec37387cd93c6227c3d8c9ef03471f7c0d146e7872a276c39b86e713be016c2f8876121ba218c6c6915b1c7e31ea3b0c39513b600e401b8bd706d20e644e39281139d1b9e34587610ee61b9c4f747618d160e544ed8447137626fc01c89d30ec634a464a89ef13d622843858805139e3fa44e546e79a52274a21ec04d0c72381c43d86170c320a94296816f21690e5621e83948cab1d7c4e9443d887a17664f98deb13a510f621e8737007200ec29a85d913de1f7c3a0875b13a51766489805a8aaf361c4e1453593c61a44282c0370076176221ec43d13e61dcc4f78757007200ec85844f98b9a204221ec73710aa08ac1cac9df0b4240421c6c70f0e1a255a1c4c31716ad0e1e5dc8a82867f02240d842c98f72226c14b888917562f0c29f939a852f103c4454099960e0acc5844095927a143a049c731093e2e12037c7c917863302036c66b04b901ae20a85c9097e12f47358c3080a334642e4404f9a321cc2026c9ff009a0264519404d812a28bc035806d009e01bc02680510126141451a40958592283c450806b00da013c037804d00a2024c51a8095067e280c5098763052e4f742568dbf1346) (ReplayFast.packedGroup 6 0xd3224bc4a7011e2c1c44f849715e5023e1a28a6701322c2c22884a7132e203417a88ad011e22a4581875d12a20dfc5408ad5083e046c5798ae5165643ec7f18c810d3e133c259906f0e8220bc11788c6811f11442538099101a22b41a287d905ba1f7c3858b030ede4efc3a78a81044a2a6404790a492a311442538099101a22b44a888a9868a299c04c8b0b277e156654090a115310d16253809914ce292c1c58345113e2c1c2ac8b030fbe1d7417a8b0b132e3e6402f881b1fc2325c3d6882f116e24144548b5b20d210c4463857b15a922a6253889f160e0864454495196061f7c533875d1532023c1188d8112d1156653384a7068a227c5838a4b0ede2ff456a434581322c2c22884a7115a27fc1a2804112a22a021a2c9ff1496299c5818345069b51ec5404345960611442538099115a1dcc54c808f0ab22bcc2f88bd7179e21449e6834506992f3e533823107160d9407a8c2d0bd22c14261874293ff299c525838b160202640e58ae523ee02645858451011e2f3a4a8ca4b153244846ad8af28133129c228895100fe485444a8b0110aa02645338dc11496046c56a90af0566215404c82dd0fbe096c5814951894e225458088550132299c4a882b310aa026416e87df16061dbc4734951a15e2b52253c4a7153227fc5818d0713fe2c0c6708a4b1532299c4a88af3183a2b524a8c951160e1dcc2538ac315323384585886914960dd42178f650bea10645728d1f160125462538ac313fe2c0c54c8ce114960dd421787df12a2299a4ffcce114962a642538ac30ede34bc5798ad513fe010469b8b069a5f1dbc6708a4b094e2b0c42a8ad51a5e026469bcbfd14cd34be2538bad0bea2c043b78f6515ca2b546708a4b15862c2c8fb90a9150201049994ce19a5e33845814d2f95aa299c2538ac3153210bc3b18231214a2a045e88d4502361dcc4a78b069a0f1cdc5618a6706e60acc6a08cf302ea01fc3ca4cff8c6624aa670cbad0bf2396249ccb0516022c1c16e8769261d129e49c8b070ee621ac1ce8a4b1532129c5818a6710aa2b546708c1d1eca2bca49cc4a71606299c42a8ad519c23b845258cff073239c45ea8b0112722bca67fc85519c23b8467f885519c23b845408a6714960e142538b03153208c442a8ad519c230742fd8d8915e533fe42a880d1602299c52584a716061d740e98ad519c23d946cc8585226d33866708cff1605338656a8b0914ce1cdc6978a4b1a0e34dc81a8a9906f233846a0817499c32c045848cc5160e33841908c2d28ce2c2a6a0c315087225a269bca4b16562bcc7778a989a5f0e746df886d16562bcc30094329a0f2b545338a4b1a0e2bcc60e8a989a0f2c24683817504a62f6c3b981889a0f2c2456a8a4b14ce011454083851a6e1d8c39b8d2f0bea2a6474482310422049c07a85e9140a32546838b049a5f2c245808ce123ee341656a8a670ec62a64540836d04621cdc5258d371d123074022812704222bcc07a8d050d0a17b49ea84c31a0e2efc5824d078e16037479a8bc709b7136c27a4d05992a34a45828f35160d33fe58484a78ede2f4c893839d14962a645408709094e3d945798cfb851a089470d44a78ede2f4c8938369073a33ec5408a99061a292c3848ae5094e337c6998b8499f72a04525876f14ce2f645ed8ad51a6e1af46a04ce1961202645808e630f421f145828ad5194a299a66dd1ad18513366190907e821b075c086813c99a71c2490b872e806328243cd8749006100de3e4889b054e1db45e1806f006d33365498a4515ae353c55e4ccb912e3b82658c0ff100636d24fcc5f1066627e45d64ca181ea355264cd2570d7d11ce2398a5698a348dc35f4c418c9e1b1261fc11b01b61c345b24c379cea30fa619c6b5246930c6033901e88a700542294bff8e16005467f4bfb8e162dc25efc0830b892f2670e85f121092ee63fe879e9183023404488c0976b3d945eb8897073d258e44093770f8d11d6046885308ea258a5d9ca4915822ffc56947ff8ffe29e25cbc39f17ad1ffe53a87ff14fd2e4e5268af5153603fc9244b5789be28322c8c85f1fb24a2c2c84b558bce42740d24b4f95a61da457d4b4d94a62bec7478b069697293c581900d15392d1e569876315ed2d1656b8a690ed22c424faca3f15262a446588a5a920f296453d87691511235e434889f1aa51bbe031902b05622e1a2bac70919b115860748d19288a01a2292c0e503250aee0db8c7885734f345c7422b857208ac25e82bb279a0d6c00a938c845719642e490ef1a3208ac4b2447d8cb215d4292856101161bbc378847d213515d632c8fda884703bc483408585ba0212157c70d0e1e03620afc17d11ad04be09a812f0b8d02160428b2081f7057c07d8575055e27d45a982450506456a157c4bd0e1a00740af80fb02c2022407c8321055e4bf400e808922b60a3c48c85c920be14548b6818d22e2108a0afc161011247bc0af915b25fa24640dc84610b9215d428a852100d20a3c0c6905e8aeb47bc5e3857488c312f45e391d482bf05840af84bd18522f1c96382c682bf47bc0b0815f058e214419082af86121ccc15d82ae82bf058404581b9088a11243158b470c66198c3b78773229a50b474c846081f705840dc92fd01f62d2c5a3822b0372058497e80fb1696171c222862b168a06d40d58c4102be3fcc3044b4b82c2)) (q (ReplayFast.packedGroup 6 0x2c9c5708a730ed204b458a880114ae011474584ff098612b478e8df10fb245ea151cb15050347dc6f98d28825b2c9c570841f14ae04b43b78bdb159e2ff4539412d822a2bc45708b1d1f0e107c52b85f514e60114096832d20662b3c1c581c514e62c9c56782f515c21d6c4d784731f3236f440d82a30a663dac45841298716049c0948d0d018a06fc40b412d883e295c5708a73008a04545788a8d070a033483385f50bd2130c5398ae1164e2c743ad8f870e8208c45524115822a29cc096903517b2107c5468d990ede2a946d386bf163a08c4a30412d964e2b842f8811514e61da40968bd71cee0e641408853092e156461484bd0165125e5938a730ed217c413393450bc6130c74542818e161c24958412d8be204b4386870f22264d0c38e412d8ede17c459384e701ba125c25e84bf025a0a0474244978ede2c9c24b84e70be2399c931926889cf2b8453987692561125e3b78b2715c229cc3b492b104a3214c61484bd0ede17c424b8015256504562f88b2715c22b3c08a8b15115a2eb47c390af14e504562f8841f022a1dbc0e9882929a619bc72f9262822b16f4593841f04a22f5c1b485f1154a313411e8b8d230e03d408a84c3011606a42738db10e0244ac4b28e110dd217040388e86847b3d945eb86d10d521aac0e9801705b608f4107839e8b7b2c9c20f82511eca17c42de86d11ad63fb405b88528b7b461c2618b8d01ea2c9c20f825117ae0da456785f1154a313427391eb268602ec7a184f903d22a347438c8289cf2c9c5708b1d1f0e1d6c6f3836084a32b84385870916462c740e9875b04a239ba23cc059107605d216bc2d72009102e4f78aa4870f30c45b243599662216a191c70d09421cb2095c323223902c63e59284808f21cc342812b02c60d642058eb3008e01643b787091bf602c41c3839917a6438c437860509ce37c43988dc3104e15343168d7908f2340c0448d15213d139e023876f0732438c31493b718d111e605a82b508f2224a058c3591d6601640ba80b10255102e1ac8aab1d650d6609584e7198a139c0b1812b10e61a1475985950bae102c1ac93cd097a48ec4b282431bc10d6620585d70732165443790e31d4e45e41ac80830b7a16fc4b282431c0218b491e808b011213a411f909e86b30e64953835900ae1cac2e4440b8732214468c92a723a2102c391928e8baf0c841fc88051a324a9a2cac76f0692398438f880489cf094c0ba84e70ab3484c384876f0fed139e0b1930d273248243f38e4f04621bf49ef87630e79058e3428eb3002a114c385816321be214c0ba93cd04a5136e0208252825704ac75940c7818e033c503412b89b605d47278627025621cc456939904a6010433a44db80b203ec8f784db02360c8440281190e1a346455a44db9c9e189c273838682571a140958595261a3acc26d81750ab2016226dd399025616549868e4f0c4e136c1b985d70ceb274490445d79026089404045959c9e4e640958595070e01049048dc70ec64f7a2cace4f0c4e139e8509398847322f411c412b8256139c3138d5f02e9014e00a80528257139c26d86270d0a3acc095930d275a3594480412b9d6601649ef92070b2a21a43489003025629922cad20727be165499d8a830e1220122cacaf5240e410c90444e789b61a143d0859516221e8c587870b0e5e1cb427386748b2b1e8426d85950f461a4457c85d70e161cbc39686759d661c2c02994ac8baf1a1457c84e782c63aca26dc68509b63acc34887730b2a139c3d087a315f21dbc1a4816382c630b2273c5950d221d5c3138a6518462b4a26dc4db0ee6139a2acc0fb277a4eb43fa87bd05064f3c0b1879b1cb614ec42144e795ea1a14588876f161a3acc56b9043161e30b406e816289b71a14759876f069101e633193fd02b6349403c8b6e850343a427285710f2d06be33a8ddf0cc60a0435b41a7834e06bc0a144a78fca25021a2c4ad09fd074e8688c991ad5023e1a284a7011e2b0c44b88a3160222845838b0b14ce2b542c2876903a6365458282dd1ba9074e26d876f0312074c2ac8c2514961c2466f8b850422139a2acc18909b61dbc0478ac30e12074c66f8b8504222a645728399073a2a046518a4a89b7129c0478ac303120d1444b88a323ee2c0458184db07320e7468244db868a0624253808f1586225c58588a3160222845838ad51606375c582870b14ce1da42c291f70fbe20543d081d31b2a34145e3834d0bf23a14612434d894a136a1a2c4a7011e2b0c4518b01068a1a4c56a88a1160e16140ba88971616265c53387691e12273a1a2c189094e023c56188a316022b5444b91f711424c620e9c4a7011e2b0c4518eb3112e06248fb8b0111424caa0c4c4a7011e2b0c4518b01112e22840c4876f10c2074c1a6849702ea0d140258a80892f1c2c3b78805178e3fb425e8cab031e42ac6cc434d894e023c56188a31142225c5858a6712722b521a2c1890ede046c5258175153240ec5334189894e023c56188a111462c0473b834510ca17c457981d30312438c35e926b0986175a0c4c4a7011e2b0c44b88a3160222845858ad5160e299c0c492a926f22c121a2c4a7011e2b0c451889711422b54585886f14ce0e640c493791271023e04c8b0b14ce023c5838345008215621a2c08f160e1dcc1a28a67160622a424b8447069922a61a28a670236) (ReplayFast.packedGroup 6 0x2c347ab81fc8417082c10c859b0c1a2034139876f161a0b2c12985f902ea3a0c38580dd178e0d3474242738c7e166c1a382cb10622c3210cc63f0b362ddc2d9420b8c7e21dc6c78b0f0e161e8443d83d30b360864105876f1be2054425693b312964a9a10cc3990c7e21dc6c78b0f0e161e8443d83d30b5608642fc82cb161a1dbc6f893ed02a20ad49d984bb2321086656b8f0d0b56016c0478ce50b3616cc586875b14d220347ab8f991fc216ac02d808f19ca266c2cd84b30b6221ec6c784af02f222c441788b9083a156a105c5ab00b62c0456b8b0d0eb629344cd880d1eae29a41328a9a83fb3e647f0800c83d72b6c58b826514d904a687580632741037e0c381ea8133003c44a820b05020e441ee80df03fa05d444a809914f643140198adb283e04a456c86fd25d104a644a90c50066507c047820b0d761dbc5d68d2318ca1a5c27840e192ea115204cc20b043228f453e897b01c2026413985cf1a4617d454387570ede29645428045177e130c26484cd0bd203d40944273947a29fc4d68a8513522962113d10514c9086644a90c50066023c105821910d621b43ab85f51656089c0ba842b08a2449c4a78a16844f2a5c34b912726ad086644a90c505660b740ba842b04160da41398a9f152a28fc4bf8a5b0ed20bd402281c519ee1e9c3d288b710ba206c22d8905220a15ec0df8219044e233a139c85506d205d41598895218a0b7466a8bcb08560c541af8033011e11441058385109e07e41628a51148e28ec7b7876919ee3e6c2c08272858b05d444a90c5062a00cc2288cb105e61dbc162938485e70acc16e8d23296e2ff453242c586d205d41598895218a0b7466a80f710aa2f2c019808f062a3dbc1c2884f0e0a22d422887570ede0b14179858104e613121c2c033011e0acc59583850ede348a06fc3dd05020e440ba800f112a0acc54490c501be2bb41fb8d230bea21b41b48aa114de1dbc6378b1887ef0acc0bf8033011e166c57d86971e4d037e44a90c500660acc105866d07ee037a1eec391001e05d4159804a872351fc0074281801e51fc14043858b362bac54a93ef284e530c5764281801e271414042a38ede2f64724428182ea082c44a8a43050200cc6f78ce922022afc1e98a79019a0c3c64e833a8503082c52188950566023c14090c5082e362c54881e70ede348c8188ac084e705d44a382a30efa09cc1ee861d0d361a6432089fa854705d446283b4850305d453c82b309ed082e44a860110da0e74159946f08122eb423d41e795922b2c5488ac72986297a08ac15d0795018604785a110363f8c17882eb0d0d00fe4568868801f00fc08a8acf03ce003c3b7870904164efc546828d154a3134030420b801e079c10581151e5e2c9c3b78acf05022b82105c00f0ede04545678ae104162c9c14082a300b2082c00781e7277e4a4a151c2a3022a00fc57f8af1001e1c243b781e7159e42cc7a384c30ea208945528563214a4efc54642a3822a3132140ca7317fa295a105c1e7001e4094020803f0e121dbc1468f5f095a4cda007c1e7007e2c740078b230416157c797860125ca2faa007c03f05020374385803f03ce3cbc151800f20e609142298c4706a2214c6149292854700fc48b4281963a2bfc5708af100b64074047420b807e4b8c5708e41164d079e08a803f195a2a940f3820b14e5079e08a81e7162a00fc57f8ae117a2046c45692e5008243dc58e420b822a2b3c1b981e7007e2a34186820b163a1c2492e828c84172a341868115159e0dcc21787370a69045601f8281163a04540f3820b11422a94539886b073a278a08ac281163a00fc08a90b314e60a8c3b9838515e20924738829d15490e161408ae1163a00fc08a90b328c50a8e5398281163a00fc79589e315490a0601f8aff15c21dbc5528a7305022f64a408f2b15e22a346d38e3914ad0a06552876f022a023c01f8aff162a0a8c2ce8d7d05010a8e01f8aff15c22c54552876f022a023c59382a31cee0a068068a56822b2a941c28281163a04540d681e71cee295c01f8aff14e60de41c885d702ea3cfc84a43918e12079c01f828d1ebe4a4c25e82ee870b0a0458e8709022a06b40f38e7714ae00fc57f8ba7154a33ec5464281822a06b40f38e77007e102a105c20b164d079e01f87730ede25ac59341ada32a2f6208ac03f15fe2b84578805b0ede045445194811e5629cc4358a8d14ae0da471c8aa4822b016c3b78af1007e2bfc58a8115151a4fb4892812d898649aa08ac03f00b6167402c8da0807f04543b9812d0e12010401f81ad1b9e337c2f88b85042225f20d6c115025a010401f8a57151a1dcc5cc8b1503ce06b423c8ace83cf04543b98b99007e295c0968041151a023c0f38af123ee26620f3c115007e1dcc0d6c5f111ad00fe08a812d00822a3473a877317322c542fc8c251812373c55283690aea2b3c18684ad007e023c654923f044a03d47b187fb10423e3c98b821115e20cf40d68b8c807f337c2fc8dcf0ee61c2461e80411cea2e6459685e307c600fc0f38844825b29cc08a8773163a04b42fc8447184a45145468369159e0e44552412d822a1dcc5cc8a57025a22845d38f65151a2bc402d91f71332023a096c1150ee62e6446b85f100b6263208acae1164e04540968385162a016c1404385825a1dbc1c285f9184a2eb41ce88ac870b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4de20c4cacb10e600a455f8ac7049e2b144568abd24462b042f88f65000605d4548830d0312170c645863304a211920c4c029157e12f41498bc7041a0622127c0f91e5e068c5488a5f06da2b1c118830d01f217ec196887300960d7c0ba8425038a062410680dd0e16093c5e38fed097a19bc895873305060c243cc914d02cd093e1458dff18ce1ada113cb3d178d08365648acb158e1e8c5d2861110ed06fe0df81fd8866115a0d1c0f91e5e068c58c8a6b26da367a0e2c5fb0cb243bc2308fed23de03ba0d1c0f91e5e17ec78c804b02ea3fb461481251542296c5138c2d153d049647c930881f300a455f944f15d103162b490888053013407c80292706049438480c481f3068c092870901f22dec026870b04c600a406290351745068e2d581250e12016c047859b054504962d58029024a0e6402688a3224e016c0479383206a03e44e394810eae068c57d8af715a6264c52487df03f9068e2d58029009a049481a83991146449c02d8b2b011e4e0c151412986ba0d5409493cc814b02941b0412581f200a402685ab018a4efc3b793ed24d6130c0928a531542068c9158de915f5068e07c804d00524efc3b785ab27da49ac049822110e6083404781a324ed049601480c50ede16ac43980f927da49ac0498221009a4efc092820d011e166c31f81c5222108362fa876f002a300c3519404824b03143b780290b564fb49358093042201349df812515822b4c1138a48824b013401480c5277e1dbc2d593ed24d6024c1088bf50b3208340478059002a05d44628125062a213c6498bed287a1d9c3828703020a22ca106c0c50ede10b2062c0290b5603e4026805b16f6023c06286010736107c4f98a93153a26b454b40c58b56016c04780f9018a297c5218abd15222b1c4c38f0f04c9031607c85ab00b6023c5fa863f041a29bc5298add134e2a840628b18841b16ac02d808f0c7e00a407c84651b2a36bc0ba4125952628fc52d9105152103e601485ab0082016c047859b0c7e1dcc87e8029009a227c3b9886b0b564fb4662946f00822144385870d01f2093c155820d024a0d3c05f4125a92e055c60d812524364b02106c017089a083431181571836159a155c089101646c42c78e9121ca06c40ae865505561572127c04d005201042af85f5113e33142d5805b011e18fc2cd946f049d03e63858851009a00a4020855f0bea227c3b985ab27da331402d808f0c7e166ca3791dd023202240da80f9049d04960338124849f05d45f38b4083d7005c2c686a923d9066e29b85b08053066c02685f50abe107c0148219273900a6026819b0bea093c047855f083e099c0e8826316f618fc2cd8cb7005221dc6c792f503d629420e8c5f50abe1c2c06e82ef069a38b20cdc24f011e166c2d5804d04e6066c2af860103a20a8e34b867283a3066c026855f0c0216ac1398a7f152e299457b8a49061a08c45a381d11292355a0cdc5ab049e09cc0cd8b7b0545066e12785ab04e6066a151c08f0c7e21cc0268a650a0a228c3478a9715ee16ac1c48a0e8503027c9bf419b9cea023c31f8873009a0a8c0cd8c87135a264414084fb01ea312a0cdc04d0b5621cc54e819b13cd0a8e53d89ad15090a065248a45135a293a127c04d0b56016c10c805902ea1dbc1398b99083e012c12742738e121dbc72442198e121dbc5ed82a2805300a401285b684172a4c56c92d915b5081e1b68a5e840b1c2436a41779e8e2fb44998dca81474f640bf409197ce05d2038cd2915a6134c53d404d8b56028c047805902ea016c26d85ab009a028c047801500b61dbc02c81750e1219240bb887b07a60f8496a8877082601c461d839906ae12b4048401580b61c2400a41778c9243f4948887681470134324859b02ee013432488770d16166c30b852d10f60a9430c816f01460814014849100aa24c425a8d291d86364c58c843d09e62efa102c04d0b364792051c59b009a19242d88773101a192443b868b0b36185c296887b054a18640b787a1005212b4417843d1b561cb44788e47040a1c3442780a30756053c88a8330838b1e842ee416d814e05b40a741038e2244b43a68751064e081c3fe8c611a2e43c2026c04d038a08641ce8ad70b5609cc3858af5008e37dc0818b11041632040478b0d002b016400a8c7c809b071410c839d009a040e4508fb2809b09cc57a85ab1bee011c5878ad713362c4416e87a30416023c02c8175096641bc67e8de50ece3ee41d488b10e0a29a45a288b902060132139c2190bf207141ce85ab1e1a21bc02d87730502023a10cc1c50b560864541839904e62c44162808f00b60bcc6fb8347161e1e8c32b8f0c868f2fa402d42f38b560b14047805b038a086454183990ede1c247868605083243f2162c2730503082c5884273838a08646628a82843316ac10c8d6714990866139808e838b07145418ac50b560864139c0590f9908662d58f54838b2b1456b85ab10e60714020876f0e122c4453488ad17a235445268621012507162d5805b011e082c5628b110ee62c3410c85ab149a016c0478ce515ae266c54d837514d2031602281c50b3612cc4b785b110ee21ec5f380c5054a274c4eb8317174908662d58447008e3aa2105c2191506082c31f8c7f15890866439880d041622b410c8d45059639645864219901a082c5628ad7133629345348b451352) (ReplayFast.packedGroup 6 0x2a5c267804f14ea017c54d922324b241c4256947112a5017e0278a7500ba01840798a9300722a5c5528a9d049e06b4902404f807e01740308a93147e00e454b8a9d099e296c3b18045009e2a843b98f2f174e2a6c7278a9117ea072c3628c2108d641c2027c05d00c22a4c01c8a97153a26b4911808f153617ec8399195038a45cc68c8c830456468201cc0f300c2296c01f85f1009e1dcc55080b31cbe201401c8a9117ea31d44628d2c8073018402e805f01ba17c402780b31cbe1dcc550803f03a618cc54983991ce200e454d915b28d5017e059805d153a013c3b98aa10fbe03cc5528a5b25ea017c8f19035152102ce0798aa5009e1dcc550805d00c200fc0e986330be202cc13384bd178e363c54f404f80ba018401f81d30c6617c4549886917ae013c35f8c5118f206641cf897917b22284234817515362a84739946a8333018402e803f009e314435f8c7901ea074c87684bf17ae0da452d8a3f07322a440cc822106b64b041e98a8f118a2edc22b8aa103962e6454d4199807e018489589f51535013e5eb85f10166171c1a8804e81e70acc550805d153a1f7c52d875d00c200fc54980f30332074c4248c2f152d06664398099007e2a4c030805d153a03cc0e98a971c9e3202079c87301322a6c1598aa100c218cc331946a80c303cc02ec76f15260184550803f147e0174198406180ba018401f82b30ee22a940148041172e2a5202ec1a300c2066454d8a5b007e28fc549804500ba225c4508aa5154200a43b48585152a17c41ba84ff09fa12b426185c71cce138202ec061040a0acc3b88aa51eca0172102c06103460224045876f0e12337c7b28bd3170a08144228203185a201a0cccbdb0bea228c3b886f680c3018404c8029152a1b742fd844f0699018610c880d00c22a941a2876f04a2021c0cc4345952e00fc54a867d069e315c8488345007e50e21a7ca95153600fc51f834f00fe016453a9091190d0d3e5488a5b007e1c6c51f406180522a5410c880d04a22a6c54b81a30112296c01f8a3f12fe1dbc3848a930ed216149548a9f069e0e645b890e31d4e49ac11f8321018a35d45ff87d900c10d3e52d8219153620340148a9515264aa454f87090ede09440d1808904a60a340ba8f5f047e111425f91711bfd086601f8a9b1c9e068c0448aa105661dc4552804100522a54129817501f62a6431c89e90e120a343628f5f047e07fc43d81bd0b7616fc5c383d302a6064a0d1c1a315420d3c10c8a9500522a9404c8c5715364244a3643458c0a26e210cc1a3069e2a4c1c28aa114b61da401f8a3f008a1dbc3848219153616146b781a315422a4c1c2834f04322a6c2c2803f147e1c243b78a5b0ed2011414683451ebd06665508a5b15261da45528099112e3b5c54d82dd0ede1c245d68f65051a3d7c2dd84bf193e2f0c0cc438583462a841a78e711536161401f8a3f0732296c3b480450ede1c248718f392259043e21b810e86eb0e64199434f83460d365498aa10ede00fc51f833194b62ff45484251953600fc5508a5b147e1dbc3848a93008a16141f687d916fd068e3fd82b3154a00a454a8771007e01044f487091e3a3d8c2f88f5f08ea499a03cc66300f2220c122405d80522a5201fc03f0ede01741a68a7503462a441248a9b06622284550803f10c617fc5e08a9d00962a4c0ba9223152e0d3c3858250869f0cc401f886300ba0d3453a81a3152222842ff8bc11526092454d8aa1154a1d5c9888a9e869b046c02e41a388a20cc401f886300ba17fc3b98f0d15422a740d1834d153500fe02e85ff007e21ba198ca9306622a6c02e8ee1069e2a941598aa11d3a0b745bf434f86622a6c02e85ff181a29d452d8ee1152221a4439834f153a1dcc5508a27153e1c2c9118383152e09440ba434f80ba17fc5d6433180ba17fc6068a751dc22a44434876f034503ce0798a9280bb017454a8029154a2a4c079876f184a2a5c629802901322a6c55282b315422a64848906c81e72a540148aa505662a8404c8a9b00b64244a35405d952a01740148099073a2a941cd836924c20dd4549405d952a00a404c839b069e29d201fc39b14ea0e14552803f00ba0e24319839d15220e6c079405d870607140ba403f873629d41ce8a91070a2a9419885ff07d600fc0d1870924fe3fb4078828d118208fc02e8cd2807f0e741c283310bfe00fa1c2c5ff10d21ecc1c8866307090e461988aa1073a2a6c1cd885511ce02145bf40db9fda17142e180db01ca12fc3878da8871317fc434839d1d9e17142e18385115a3fb460d84bf16a10e162ff85c5073600cc4b1824501b64eb43b0437595220acc5508a5b05ea29d443980990b560dd48488059151e2314653437585662a8443980991a522a6a1a7c05900062a3a1a6ca9114b61f7c17a875d215a2a4a198c2b3154a00a454a85ff1532451471d88690736227c54d863928b10c765948aa511b6295a087c5210e2234842e48a29093e043c00b42f3897e36ca162c7c909b21db411093ca855f2cfc57742ab9742247a151c8b103de3e82134c6450c861f7c1348f991f7220bc4a3890d083a22cc30f831d174a4d7c28788750aa620520d1c1a301310a2e180902884cb0c345d8426381c60abc5c3420d8a0618f430b40ed8c9a03b20c4cac7157a297c3b18a91049e000c0ba818900522afc1968d770ee6)) (q (ReplayFast.packedGroup 6 0x12dc047812f0c663acc30d4061802639ec1e3871700ae1e7425083210bf6171c06080612261015e02f80131cf60f1c02b803d0f8e1e846b2800e80af39ec1908013097a17242e181810465004e06f805f08e639ec19080130f160f3402b84bd0b92170c0c682328027017c06f84731cf64eb400980f30356171c2e481570bf6058a0abc15716c106ae25c83bd00d1058e0c387171cf60c842dd838681e74eb402f80df08e6061c0098e7b06421c5c06091310bfe01840b180f30e2e0f343ce8b910942170a0c3c1ab16a5058e5b08b6d02af22146ef8283079903ce141806909722d92030ce7b064200e4030849500c2092404c8321061600e48978559119101861248099064229e42ac824e8027017c06f84730e2e4eb40978013031a063c0728187079a018416682890f2612f402f80df08e639ec0978cdb1cce15c42fd80f3002d004e02f80df08e6004c2508793007a1722009c12f00be037c2398717044e17fc16685fb275a1e740d58e7b26721ac413885bb0316336c0dd8571002504be06f805f275a04bc0b1815708e5058e2f892f8825f058c9d680df00be04bc03484b3076e106c239cc290f220bba20dd3ad02c604bc0348e7b0e2e12e41908b64876f02d473d87170a2e4ea2097c163275a17c402f8283025e170c6b583b7077b214461484a1262904be02f85f102c60904203828300ce0ef4163885118524c545a9841b094a19fc2f485e51c5a04bc368886c877b017c2f8816304820ef4616424185060f241e6885118524c545a984a50481058e2f880df00be1e2c86183cd1e26018c01e8c4481bf058c1418c2d10a230a406f85f107520f0497c8068878315342a543a98f2e2d0c28b8e6700d1037e0b18c2d078e30a4428805f1bea06ac144828301be1e5c5a185170a3a01a40098e670bf617fc16686b10376062c0c385c881bf058c61683c7077630a4428805f1bea06ac14484970026132424f80df0b960ea43e386b10b9213340c382cd0375037e6168c290992127c0b18289092e004c1e083c710a2017c6fa81ab08e617242e185fb0bfe0b3406f80f288e730b461484c9093e058c144849700260f1c428805f1bea06ac141912b0a9a11cc03485ff03160b3407944cd8bfe2db2264c1630f1e30b45068c28892f058c3c78c2d185212f426443c182c630b41e38c290642214402f8df503560a2414183c10d62125c2ff82cd099a16fc89881870376005c28e87970993132466d44cd985a214402f8df502c60a0c0d58c290782125c2ff82cd0d620f1c1448b750b9213343cb85170a3a01a4a558012899b017c6fa8b750b9230b44288163050606ac61483c1092e17fc16686b1078e0a243c7854d19b601a40c581bb002e132626e80dc892f460c25e84738b8639a42a6853f0f2d0f062fd912b1fd906ae144828301f64ef48ad80170ad63f1451b83c71cf5058e02f8df502c606ac4289387185106ae73d80ef07a1058e02f8df502c606ac1dbce7b016a0f420d5c1ab02c6017c428832118521e7c25085c30bfe44c4831859e8357058c02f803d03723c4c6fa8bf10f3243948b6917110a21c5c05a8cb282c706ac0b181b98a9a14fc3cd416380be06ac01e816283572dd42e441638e160bbc8a584bd0b92171c2fd867e80bf4af402f408ba83a29e202fcd9500be13245e38e7b0e2e0f0404585f10892428c3cf84a1094a14748688e670b8e461c2f484e10d6a1b449c4408b978e39ec1e083b70e2e132402f808b05662d8405c90511102377c9258799233637c4404408b978e39ec1e087170992365402f808f001e125c3cf879d21461e843db808b035606e40b188770c66170c25c859304a211ca24bc00f178e1c5c2648d9500be023c28b84a102c6170c7348e670c661404047849714fe282c39f4497a72e093a0b1c00f074e17ec2ff8163193a2e4c31c87ff257609f424b44c9978e091473d87170a3a0f043ce8bb901b912ce2f892ee84a317ec378405f80be0914721851f0cc2456c3189171050609441e7885113b9017e07d844d2146326c9d6805f001e18cc8ad93cf1a2e24a224bc68b0b42185c30c899125121b14361816b1d8e14a4478882e89232c3c5868af50dfa4da20ccc719033111ee63f818888f3130c7124475968a29a48d58ac488e7381c43c8a8307d62b12235cd8f15b5119e1118f3488cb1d145764461957e2bb45738ad11256291a0fec1c303f9113e0ba8ab8886f346420544238a16140c50344179c2606c2209c3e90675102e2e4806b097e1cac9d543f78f6e1c2c1f6c7990f2e14ec76243e18e324502052c0a901490f76386941487532d844408bf10506377a1c8c31311710e268b4818522c10e162c1893486a326fc47f434f881e39420d7c7bf035e087c9d584bf00550d361418dd0868b47342f2421984325032198c5ef23410c9e9b8835685c320fc36d884084cf0fac852830d08cd094617081b90ae6005a122c443218108ae0608e14843322fc47e420597c62f7a0d1c1e10bfa39d46b6408f811e2c2453388570ed62b520ccc32727f103ce35881ba81671fec7b1407980962962030c0fb048a30a407783d11f8a0a2400b405f96c2198c03c8c291ac101762e484bf097a45c461493a507920f2c21189d502b61c3c8ce8068809f01ac2df8d190e6500fe9e687888073017454e8a5b007e28fc54987630072) (ReplayFast.packedGroup 6 0x3e607880b500ae004c01c809917b600a43ab8aeb15d2371c53140f1816a015c009803901e202642fa80290abe2ba49148a6309522dec69540f1811602d402b801301e20136159800f009a34fa078c059011e015c009803905ba03c403f88ed061a2dec097859b1d0633aca5a40f1801e47dc01484608117040c07885f901f2003c04584bb185247bc5bc8852820717e42af841e81e303c403281030117230c05a805900ae004c01c92c302ae23cc02b82b316f6027c00982dd00b2023c01c808b202e2c32045c75d0116166c097408b9d06022c857830d174a2b6a0abc0131186016402b803914da29ac9f7938f14b103c60788102825f2ba49148d2b14c5040e00780f9805202d402b8ae91f16298c568805700522ba43b180130a8d03c62fc80b523de03c43868b7881e32f8403f805916ca2674203867b111d02d600985f1016a007438684bd1fda399c081811b1ec21dcc73a80f1025e03e401990c917c2398c42988630e660c2c0ab81a708920c220abc0570da6007401c816711ca0c2407a842506c207a4103412f8b8e019c1e08c3e81f3046c31980570026003c33f8c7b073a03e2081c5f1016a12f42e38e670e1a201489840f980ae11ec3ca40b5a3de02d461485f100ae004c07c80f528224d0c08985c70b8a040c03186650cee0644337808f001e30cc046828f079a10942268ea7025e3d942348bd6825f015c00980390eae1dcc94c8e07210e0c342688360820703e49a184b300d23d6407c9343096601a408185f10b8e504461493050be22f5c5da839f17b24992081c0f928224d0c2f885c50b8e12cc05a8c2900ae004c1498c7b1ce6342c7b28469073d03e62f88057239502d62f8805723de02d492092d081d7230411f405780ae156402b832101d617ec08180f9011e1f8c35041038f421c243b78c8281f300e40758057023639c45fa807f0dba004c16e85fb001e0cb41d388770c66190c322815701f2040c384876f1e1a3fb46418f251a96089439884bf0fae21e414a812f130e0fd2097c42f06ca03fc0bf8a3b05ea04ba0abc05701d639c436e85fb0236004c7f687090ede2f7c10d823d110d04be40c845b0aee06f4128410380ae03ac73886dd00260b7407c8ac114ca2bec5a78cf681f3015c075811b012e42fc8c340eb80ae0c8407c83f9073203ac42940f980fe003c02b811b0642004c02082dd115a040c07c808f01f61dbc42992131eca1c5438981191569040e5878475162103e6306805700fe003c020811b13f2004c0238b4d1c0e1e8c5e28af881c328ec8068a6481bf1b0c36285851f2d02565d98afa80af015c014800f00fe09cc66f805f9852436202bc01300ae017c007809905662b9c57682dd2369017e4398057157e004c575805900be47dc6c78aed00824f0a02fc03900b2023c02f855f00ae2afc04a801315d60b7457687a319ee298a04aca63012a29f40208aed0ed22b4204ac057157e428401c405780262bac4c78059011e00e402b8095056601043b889c1001e29f418680df15ce4a1c8fb8709108a07b4703887b0f561ea41f988b11c8e0aac42740df80ae2e7404ac05700c2228c2fa8bac80c32b4476a8ae714c62bb43b4801305ba2bac988800f28d2398a02bc03915c601645958a6300262bac568827300fe01040078aed197e4aa457393831c99004e009805900ae1c2c04a876f00c2037c4518bd317b6369206fc01300ae02640148abf012a00e40098059011e015c02f8f0d06d210bc04c87370052099c7c48a7c80bf026401485f500bd02566ca801300ae0264014805914fa03e434e81d116b1017e300872115c5015e06f873700ae003c014801300be1c2c06e80950fb21f7c3cc83e115da0a0c6628466812b015c00780290026037c7c5803914c6263c02c808f250e03843ab87730e8234ac5768849012903868f780e081e700a4a2040e181be1cdc06e870b0e5a1cbc6ca8c2d077a088a06fc057001e00a4009805f15ce01648fb808f15d21dbc0818e070f4237c424f8bc680c31c441448c5f0a821b3202fc057001e00a4009805923ee2afc63f8d9514f9015e009805900ae00e403093ad0f7e398c03f82b301be1f1407982ef00be317c070405f80b20acc03f846500720e9c42a8795265a023c02f8cd70b363e2ca1340f3811e1bec3888795061a213c2cd8d8b289e509a06fd3ad00ae1efc731807f0026016404780390d162a0c56280df111629a46798b0d0e22317c17780e1847e137c0f888612259037e01c87bf1cc6004c02c808f0d162b14217807f15060dac186899b0d361a641598d3d250e0f4c8b685271f4e0382030c0570b9a1efc731807f0026016404780390c66223c1e9916d0a4e018421780df15ce2a0c4cd9249136e1904186836b214e086422b40df885e18ec31a898f14fa2424186836b214e2e2c19d81fd10ba23ac60840578f7e398c03f82b300260164047803900ae18cc44783d300c210bc749849508aa0bd4534863514c5018655f86351589015e02b80130f7e398c03f82b300b22cac0478039074e2154232932d24e2017e186836b247e34c46548bcb03f2186430b80ad033a127445c88f502da104c0a7405780264cd201ec2d7238e0f32009cbc70026017c73d8717078e015c3ce84a100c200f48304061802639ec1e3871700ae1e742508501275a061c190814700c2))) (q (q (ReplayFast.packedGroup 6 0x4c3e6404b802605d404c8029009601741c18a7c80bb012c04c802914c6004c0ba8abf07b610ac0308079148e0e2c02e804b013200a45318abf00c201e4523838b002605d42158041284a2ba203cc41f113e51ba030c04b013200a45318abf00c20dcc01c4061809602640148a6300960264014801302ea2afc1ed842b293e51bc44f805d9a5a2bb202cc01302ea00e418a8fbb1b2e3e947ce404b9e5e17ec04c801302ea018402c804b00ba493403c8907264a2a1c385807f0d4219642298fed10a6080c05b407f85ea25ec2e6801302ea02641ed842b011e282c34b845506d23c340488a8480bb0164009817500c210ac04b807f00ba00e40bf8013212a05d204bc11b0b9a004c0ba85fb1476025c4378369212e00e204bc76f232a271a048c26917cd01fe009817501320f6c810803880b301fc0098175013249342ab801302ea02640308383120e29fc20f8c9d01324c9402c8a8680ff046c009817500c210ac73a803917ea0c5403f8a6f15f60d7c5e4905680ff004c0ba811b17ea026403083db00fe299402c940e80ff004c0ba803901321744030c07f00c2023a03fca5f002605d403f8ac1009629e408d8a430117412c01c407f8bf6465443790ef097e19647f686a10026107c3518eb50eb211f2030c5fb002605d40308ac1083e23145fa8cbd00961dbc384809723be474c4764061802605d434b85a1298a046c5218cf9007101760bf838b14dd016679785f5002605d4385805922e646845b88e3f00721dbc35f83151941016600981750132012c9898a5914f22edc5444057802605d402b811b04a5015e159801303a618cc9f9801302ea10e418a805725ce297a02bc2b3001e01360098090804717c42e290d11456074a009c0390026015c026802315ee29941188b471aad008e04580231142013403f809b001e011c014803900ae01645358a631dc229849ed8a3a80b3022c01188a1009a01fc04d800f008e00a4030805700720db402c899f15d23b8456c8a4f008a03fc0938ea51bca030c265836d061a26d484682650452287a02cc0610072026c0078029061a004c02e8059011e0504575405d8116008c45080131dc2017452894c11489017601c823100c20db45b54023809a01fc02b801305ba01743f58023161a392c94c405d809a015c030832d0501008e03f809b001e022c009804d00ae011c0308e2f01e20cb401c8fb701c218cc326809d0c72023c02e80c1004647cc1ce85ff18f5008e186811d01fe0dbc0118ea50ce60d8c19e88b1093216940f788b8813b0384319808b048a02740478fc507860f141dc8a3910a5038603f809b001e004c02680471a5211aa04ec09b001e004c70c863920da2b6a04dc08b00fe00e4030830d00ae013400982b30066027444b829105ba023c3198eb3084a3a4c3f585a1226652d442787ed1dc205dc914408b80c2022c02b801315922b1c0c4800f056640bc565407f81360184196801300fe17ec0708b630d41038602b804d01f211c404c8061049e01fc5ec809b002600e43b982dd01c103e6047805701320184127807f17b21d5c0268013007203e42d08af91b8e299207cc08f00ae0264030824f00fe2f6404d8039061a0cb402680130ee6271c14e884f0d2e1bf457c407f8136026401480570072013403f409b80c202640148057049e00e4186804d0026092402c8b2b098901860458061013200a404d8a79157e046c045809b1486015c563804d158200e407c808f0b422cda07cc061013200a4045809b038a2afa04dc061013200a402b801300721a7404d8a87150a29f45ec87571b8e296204dc0990052015c02680391ce201fe02c8b2b14062ba2030c06100ae0134009807f198a2a1c4f58a8480ff013403082b3001e011c014808b00ae00e45608ac714f22afc03f8b3b157a4f6c521407f81162b1402b8ac7009a2b04508808e80c3022c0268057002649f4009804d00ae018403f923280c3018404d40f18052004c02c8aeb02062b92030c00f0052175c03040e1938e1ce45bd817a816b08047d8409b809a015c00992328117013402b80130116026400782b300663a4c16e87eb08a2022c0078099009a004c15980331d26026c00982dd00ae2c345bd90168137022c007809900fe004c159804d00ae48cc0098033011e16840268039085e3acc42a830d214a07a411a8bcb1375022e01c842f0232022c05a830d18fe0dac1f590a1214a2ebc04d90a704ce18cc5c582351346085c0928351200502d601c842f009a015c5428a7f14b2125479b8b668117114401c81190026046c02b804d17ea02d416e8b7b01f62e8c023808a816b114401c811902360c840268f2f016a04bc07c80570232004c7978ddd0236013404780e116962bda070c0571e5e004c6ee811b009a00e4070898128ae03c2097ca1315ad03863b180e11bb90466014804d00ae01645958cbf26a903ee0e28039085e013402b801302361ce48d18d6881e3114402b804d002600e408d8ba309223bb43d880f11c66293a07cc0fb10a647bc08c870d156903c608d8a50816b03a468c86e6811710bc3398e0f109a28ec5b38a4e809b02d402b801301f2013407c80f1011602d402c808f00ae004c097859b0052003c03f83ff112e0a447318389088647bc71b83cf06161d1c5d28d38825f03e407880b500c1040e5768e1915cd) (ReplayFast.packedGroup 6 0x39c41cc806118ae225c5ea8eb280c31a140118033002a39c41cc8013001e011c5eb834913c1017602685cd004600cc00a8e71135a3204047804700b7315c0074059804633140194053811e01064d6804c802b008c019805300ba005415988a10082003c6a2805b01e500a63d68f990145005602e809f00c2003c0148053009a3b545738d93011e005402c4061804600cc1cc8087081e0d0c8bf405d804600cc1cc805d0052003c1598897010e103c094872722fd01760118033198a014c76a8aed0066008c02e800f010e07943ab82e5103a1e848bf405d80a613bc029804d1daa2bb45238ae7131e008c0198399002605d4489805d008e2b8c30286c910de07045318757008a413478488c680bb014c5738033009a0d1c02ccaeb2552298a029c0230066004c0ba8099206a4e0c0148a4714c600e4809831509460de41b040338026018404c8053005200ca029c02300a6004c4bc817480a7014c3b78f650e120a341128039224e0da4009808102e9014e030805300b606b4011405380a61aec030405380b2018402e8053002600ce0ba80330131017601188a3002605d47708f651c6a1dcc9184059811e013402c805d14fe282c34b867880b3023c02681e31619014e014809900c10136009817500a6013456880290132094a029c023009a2b44014800f010e3cc4011804d15a200a400780870eae103c1cc809915ae0acc56e8c57011e443431a941f0fbe16c4a4986170afa124c2958ef7174a2e22026c04d15a617c44c5802300a62b5c02c8b9b073226e456e8bd7001e1d5c03f8ad90fbe298404a8f99070a026c04780a38c72004c0ba8fb913e222c45dd891f0c320eac7b68946813717c40118399134a03a45eb8e5f24c631ea04ac0230d0a1a2c2ca808e80ff0134569802300b22e6c02985f1137227e203cc693139d0166009817514f6000c029c04d15a6008c0098175013240d402940578046004c0ba8ee1023625e2029c00114f50136011801302ea0134665800f0002046c53d404d8072298452280ff06f2004c3ee404b928e0272019c00114f9008e02580610096004c0ba805700460acc007803300520252011c04d05ba008c04f805700f200cc02d808f00a618d48da405380ae00cc02d804d002605d4029941f0415014e02b803300b6023c011809f1a3a01e2019c07f0047015c019802300b100ce019800f0052013402b80790096004c0ba8b7b0aca22b4029809b17aa0da401c88c5062a0d7c0f382311a9e28ea04dc05700b1014e02b804b00260caa019c01302ea00e418a8bf5009a00cc02b82b316f60b7403c804b118a32dc1af81e701be0cac02c823103a628ec67f8a60809b026c026805700a6173c02c4053801e028c0148be4809b026c02685cf0185013606180e1002605d402b804b17aa0da401188c5197a014c026808e81c3015c02588ad0046030e02b809b00b3004c4628bf500b1026e025801302ea046c00a80c300ae046c03c82b3013e026c57487df28e9026e009807900ae046c00a82b3013e023c34586351a52265204ac05b157e47dc5f34057812a015c04d876f0fb20acc16e871104120bda04dc057012a0acc009876f0e12111c10a80330136037e03c808f0d16012ca3a863502b2037c9ec409d944a18dc30d40918bca0aec2f4405780260244560809505662bec532807900ae292408d8ad3215e332416e4057958201e4159805715f5025604880790096003c014809d15c6011c08d8041012902763b780410139013600780790c720132051c00f0052012c0098175268228c204ec00f0052012c0098175115a21a47b2841928ed0246025801302ea024404e80a30187003c8fb802928ed028e04882b3013a023c03c869101862bb431a80a281870244061809d011e01e434882850c6a037a061c5cd1cb2024402582b3013e0e6c04e808f00f21a444c880f5018606f478180910b9a027404780131c4a130c5958175007232bc37d8853226a4f32061c6c90d8a18d441c409d8082027402585cd018622b472c40c3802602446a1409d8b9a024400981750072527c0148599001e32bc01986fb0ede085204bc5211232043a048c0910026046c03c804b02ea01040298033001e00e45fa8c91199a425c78f92a914750246009811b00f2012c0ba808f012201043b78213001e32441738ccc8123046c048808f0b4201e42e6804b002605d401c80ff148629440208395012e003c04dc76f0e121054429840b279a0d2c25e8c5a812f0f6c3d1863910f90246047898900f3004c0ba8039062a012c5348ac501222c4403c838b012e26a456b4097a44e32a2048c0970046004c0ba804b0566003c0208090812f012c03c8013023a39b2048c001150501e6025806100960244159817f158a29a417a8a4d002605d41cd8e75085601e42fc8039062a0dcc4fb8b3280f3012c0488a4d012e0e6c03c8af504b61dbc01990e3011e04b47124097809601e4526809115ae016c0478b0d14d20acc0bf82cb04c2111a03cc04b149a046c03c409180962934007802915ce018403fc04b186d015e009832502e9008e73a804b002605d4159800f00521dcc02b8ac7161a2ba45eb8039004618cc63f8d4f150a43cc52740578566003c03f804b00ad01fe014804b002605d455f8ae700b638845f3405780ae00e203cc04b00c3004c53b405d8132)) (q (ReplayFast.packedGroup 6 0x9d42d3804a866b10ac18783ad1e36204413a85a7128d0c6e18d850b0c2d0c6e42781fb0636251a03dc76500f50cce05787a301310c9e31b83268083260c5d2831908460102195c63f0b36346a193c63b12e902ce1bb809b06e60382050c0a101650c965d28046863b1c5c1d44041909a0102183c64f066908ce0318232839b1aa40e642e380c60b8a17cc60d0d710bb6306867e85cf183434040198c1a00620b3c60d02cd0b763068522811f18bc04742d98c52023a166c62b011d03be077808e8597333c04742c38a36023a15dc661011d0ace332808e855f19a404742ab8c4a023a0aac155011d056e0ad808e82c30584047429d8cc6023a149c515011d0a46333808e851f1abc047428d8d4e023a142c6a5011d0a06351808e84e7197c04742698cba023a132c65b011d098632c808e84b7147c04742558d5a023a128c513011d093e290808e84931464047423f8e26007426f912c804b00944e9423d8e120a3211ac43f20f508ce0c88c0a845f226462c4227882a102a111c52f125908362cd820c818f00940634219a1e20cfa0b1c40502c5009e01389ca842b1d743f041a3872e068a109c70f1441083e385821484171c4c8db4207804e276a0fec8512765079e3888e5483cb17f497f41e38e221b320a8c7c302a1074e387820e83a3127c74841c58c5a023a0e0c631011d06e604c80df008e0bb404341ad908220f417f8094835708d446f41a78002015a007c00f201d0686007831c8313003c1934187801e0aba0c0c00f165d05fe0078a2282f7003c8f44177801e2f320bac00f05f105b600789de81a7003c0694163801e2e7a0acc00f23f5055e00786068293003c7754141801e4d32097c00f1fe504b6007844a8253003c9014127801e0c1a092c00f1ca5046e0078b348233003c94a4115801e459a087c00f248d040e00791e681f7003c37640f9801e4022079c00f0c0503c600783a481c3003c53840df801e2c4a06ec00f135503160078acc8187003c45740af801e2c82051c00f0741027e00783a28137003c5514099801e2c9204bc00f114d025600788aa8117003c5944087801e2b7a03fc00f0c1101760078afc80b7003c3054059801e2bba02bc00f1515014e0078a54809b003c3ba4047801e2c6a020c6170c3a06840574039818a1d32019c00f154632bc55c4029801e21644b340239852045200ac00f13562ae4590814d0292108a009c00f19f22bf2007c0130072023c019802900460e6403f876f0e12003c871912d217e015c703401380660054009811b008e008c738804102e900e601980150026046c02380231ce205d401c8041949a2bd40458a6880730164023804d15f605fc0198029004601041cc805b0ede438c89692df00710136026858500660054014811b008e01640118041073200e4361863300a60b7402d876f21c644b4261911b0ed22994a398a3a80b71c240144057805200543d084bd1be1014e00a8033002600a408d871110a63ac404b93cc805300a4029808e805300a40238af7004600cc00a8e71161a013402c8b1900fe003c31c906c80a700a40238af70066005400981751676293c0458a6a808f00cc00a8047013600a402c80471632008c01980151ce22c342f889b9001e010404c804c808f008c01983750029010600a802300660e6400986850082011c5eb91870d16023c23783488083005401980231ce200a40208b0c808f008c01980151ce2011c02d8eb28083008c01980151ce20e64199807f008e003a014c059004600cc00a8e71009a010402b807f001e00a4023809504c22c42014c059009a1cdc02b8015010e0b7406e87ef0fe21f6403f800f0066014c04d808f004639c402e8b110c72269c00983990be226940748e5f005215fc8fe86c5121606f4463882f052a01a425f90d10e6606e41a9825514020b647fe408780b20134020873700fe003c00a803300a6026c04780231ce201745888639134e00a40228763002605d4703913d1f3215fc8fe890b010e08bc21d87e90e7a275c4259054810f232c463891f145e10f202ec015009a010439b80570066014c04d808f00fe008c738800f129a0982029c059009a010403f802300660054738805d001e00a4022876300a50176026807f001e008c01980151ce2173402e407f802a00cc0118897081e018620a888c80af013402b8023006600547388087001e0e645eb805d808e00a49ed803880af008c01980151ce2021c007839917ae011c020804d005201143b1805900a72bec4c98af50fbe1614784913d1fc22442014c05700b2008c01980151ce20e64026817f149a014c0149223200621ba029c0570e6e008c62b805300fd00a602c804d00821cdc0bf8023006600547388057149a25cc3ef8763001e488c5248061012a023c0148e0680af015c00a4041804600cc00a8e7100ba01048018c0714ca28ec73a8d0880c3005404d80328083017402c817f004600cc00a8e71009a01040478b3b2446293202ec04d004600cc00a8e7114d20164537858512ee533c02e8849023a1cdc03087df0b5a3fec39e807f10364d8400782c31221017602e811d0e6e01640118033002a39c4026806100fe003c5328a6f14d2026c04ccd290c72023a03fc059004600cc00a8e71073201348c18897010e07945ea875705ca2bec57a8585263901860118033002a) (ReplayFast.packedGroup 6 0x2732022c08701c21eac3d488b111c2011406a4011868e0312004c0af038e034402980e100120bb40df80c501be072c06e8011085610c42278163004a022c3d589570d89004619685ab018a0e2c06f81cb01ba07dc2278163004a022c3d187ab10f60fbc458805511c2251406a8045002107de06f81cb01ba445c0fb41bf81a2014c0e380c501c2037c06e8539037e113c21581f78716072c88f8dc1207e115c1ec836c837f034429c82ed0012014c0e380c501c20e2c06f80af01ba058c04587ab10ea193c0df882e83933e3c153876d039106fe06281cb08ae06fc21888c70d260d0c364417987a60fac447808a81970f9c1f4836c815331fc06240258f42149c29985390f52022c8b6888f05820a72004c0d100a6071c06280e10716037c0e580af00b2002402b8253019a447c01285390a6e16e2012c0a9101a037c06290a901ba0db432580248153037c06290a90116113c3d0809902061e9c3d286330049002602c81c7109602bc3d0800906660264061808b0f4e1e940bc400980b2037c42687a100121c243b6872d095a02a48f2808a815321342d88633124e05d2004c80d01a2016402981c7018a03841c580df0396213406e800908ae0a9488b845b05d202a41b1836c815319244ab8d348013011c1c98221065a034402c80e1038e031406f8053015e03743d084250856113c0548009011502a64938bf30c66051c0c2838707050026217842b109a1ea432491e50b66032c0548a2f13860c7c497800903ee357425a439381a2014c0e380c501c20e2c06f81cb0616021c022812908ae0f4c757432f87a6529c447431b855e0e0a189c163080a0c1e1ab83550213525c1bb40d181a201640e380c5015e1e8404d8175061a0c5c18c805701ce058c04583330f561ea40438095060e47240844307897e4b0439481c984421642084c0df01ba01740bd83071162379445c40d1838e212c18580df015e03743d080d10116042431985390c6a192c447888921b2030c007880d06da04a40e4422381de0f420e4c29b07a603143c3910f0a02023c0a383b1089e10140c0410981a2022c0e380c5015e07240848129109a16cc8878369065e015ca49840502e90726426819a8213022c08e80c51096037c3d08129004a015c084880d018605e64b8831b089d042642680dd0f6a0db44ad895d12b2246c0e48921124a16cc2d8905d002205e434a8693095e115c22c88cf006a0ba41c940258116213406f80dd0f420c3c1888313004a20340844025889e037c0618103111645b40128290838732540234109a4860db2068c0d1038e031406f80af0f420ccc3d587a90c9231fc439809501be192405780570212011c070809b062e0e62084c7090eda30ac61e8f5d10bd009692185b3004a16c2068c11d01a2042402b81c7011605ec02e884d01be1e840ba8927038618cc67741c38ba6155449389710c66030c2d88867101a135c111410982f601740e380c5109a037c05780dd20ba070c49f895505420dcc3da81090ba615542c484eb10ce16d4360832f223d04260bd805d01be343c1898311061a213406e85d5021223ac45a8de5010d0dce29c853719e90a863d387a5105d070e186817b038e031402e80df20ba0c4c18880dd11660dcc1f382a1073610cc0e18458873723a408485a886e70c3c227808b01ba1e84169836d0a7212c21b6c05512ba1ed2169c80d065a05ec06f81030c6601c2068c17b00ba071c06280df015e03743d587a9060e22fc47190a90c920c1c08e809b0632034467641c782ea071c18587a101360c3402b8bf907f20e5c48e849b056a0194169888f06e60db41bb42d381360c3402b81c717f20e5c1fc830b06ae0b4c3d0891d056a126c25d872d01c202bc045837506650bb602b8297861a026a0e3c30b0f42026c0ba830d00ae0fe414b81c70c661054045833307360e843d0817501360c3402b8297038e1054045833307360c2c8df82ed0f4205d404d830d00ae0a5c0e3841501160ccc1cd863307f2019c2a48e7f073e15721cdc2bb056601a411088d504fe4b041ee8082838f0a5c0ba809b061a015c07083f906320c5c02984510616037c05780dd0f42249c045833307360e740e3864f145e22cc24683a30796023c166856b04890e8e0ad80ef0e1e087c751827f11a90e7634282cd05b20dd40ad832322f21c3c07741c7815e1ea4186831501be037443d8923038e31021cdc0af08a2026c0ba830d00ae1e84493808b01be18e43d4831501ba0e7443d816f12450dd63ab876d06e900360068086852f026c0ba8297073603821d0c377073f051c1cec38701bd0e6e02c80df061a015c3d08927011619241cd429781360c3402b80e106161e841ce808b052e436404c80af2986011a1cec63300b20e6e18b830b015e1eac3d490d9008e0e66118884d0b6616c43a1887b091e177a1cac9ad010d0e2628082d8870f21344d84383852201a21bbd34b191202d21bacdc7008d0dce04480b504310db60b3829086d7226c9c9428f851e095400b4365911622241488bc286c7192c946431b861e015c42680df01ba222c73588890c660a44345831a852f226c14b409d813a1854309804a813b0ecc3be827501390d466e380e086970b64969808e86933e146ac938b05990d1e1c580e0868715e404340f981f2038219fc84d0c2a0ed2025c7870c2e)))) (q (q (q (ReplayFast.packedGroup 6 0x4340648027010e026c0018047004a0c2c0ba80e100a2088410f912b0e96014c60e805d0bde3fb45ef4051822a439420084030cd612fc0288ea2804b009c012413382820382012c025008d043605787a10006009c06489850116031402b81270302043208ec4ad0f19043604d830d0f5603743d0842f19ae4c246db821103de3e3c023845716ce05cc10b89031385032601380c50136000c3d08333011619b409480c91fda170c25f810d1cd62f7c9e6821f022904363d080270666022c001866d015e0264094809b018a03242e184bf0f4a1e9c02b818119ae406c060888f00ae03741e9916d08ae115408c834105ea05ac15140c98cda17bc2fe805d00a62da4899844f124e015a013c003004e01be19989c50115009e00180c9004e019403391a0804f032405787a1021a1e3402386fd010e026c001806f01161ea4013811d07ba1ccc39a870f0e3a4d0c07091131de6017208ec2b704f2338a013c09b004e014c1c681a30e66015c070821118da2e52013c11d004e01742e38e67018215840d2805722260c341b7873304220cf2013c78d010e009c0df40c98f4204343c680870136000c05785ef0bfa017402981331982022c3d481bf0536009e660808b109a16842d185a504c2172406080270ac2015a013c36f01920cf401380e0826717bc02e88a5026a16841b2808b02660a6e42485ef00ba0a9c0238ef301c104d62fe80530bde017409a82a7037f3bbc023415d8096022a086c0030f4212fc037808b021a04cc04d85fd00a617bc02e808702ba3e3c0238c1d01c105762fe80530bde01742dd85bf097e026c394815d060201a40ef81930e52026c07f81bf134226440aa415d914a159c42386eb090e122c1228369212e113a086c0030f42057408680ca838f1094243848303c2027a0dfc047013602bc65c80e0821b12f445287090eda3e3c4d081d9037e19bc89585c122f20c047088e750916043404f41bf9342076404488a50de61be47cf8a41105a466468a875282bb000c25f813580de022c099d171231a012e0d3844e802335640e2400980ba35c402940038096002400880590196000c02b8133089e04d43d093cd02ee02143d093cd02ee026404d80e101be0574342817b09be05942f6875701ea021c7888d970b0a093440d41778e121db42cb872c82bb00dc06f413581be03743d086330c92022c447840f018a10ac0df41338006015c190804ba1b2032a001c0cb0022016406f87a10006113c0e383330132021404581030096057406182d302ba2214157829101320cb48f790d9185208fc26f8757010e16140bb8729253e483414785ed038217944fe813502660f0c70b848082ef30a40bb91ad05860aac1228308809718cc02541c7819600240088003038e113a111c23f05dd07de0e082cd0a7e46e20e4cc29002e0f8c16d8222838f1db438480e1038e270417741c780b2037c02e859906e6490c0e3880d01ba1e84319864901160db41b58a2d0189071e06f80dd00ba05ec75e41bf90e61e8431985390c96222444780c307a620341d6829b06d906b60578187008d0096070809b025208c4012415da2d2222c148916c816b026c0a980ae804b026c06280b306bd004605787a1004a022c1998011016a05720cfcdc70135057602380e10136054e6e38763010d02d67c7844f016a087c12940b5889e1db4384806b225a42fc1294011804a022c19980110f42032c38482a70eda3e3c8b8806b011a30f41228f5d016a3e3c3b68e1104020f8c0348153079902d6896819f0112057405a83cc833f1fec0d691a8811b0a9c3b6806b22e23e3c046844508861fec68a8b812332378c236883c811b1db40358c290e121cb47c7808d24ce389c384912c811b02343fc80eb9a2a1d3a065c0af001e032a06ac6fd01a3176404340cb808e038404387630dfa0276695809a80d71c3425e872c804b00443d0802507fe4324447889b0c660a7404c804b81be01163458036804b009422780110f424aac4474025889e00440578009004900de6948086804b105402b8025008e00dc03980e0804b037c14e868b1bbe0a5420a80570c66037437e87e717ba02643d2804b109e1df4284809d067e0f7c46c4011801201140088047018a026c012844f13a20382012c1290136022c0b1818116ce0382008c01100a6011404580af0f421c2401290c901861db4688872c804b009402b8709018a037c06e87a1089e0f5403586331bbe0a7433b82950d160cd43d280990eda1cb473a85c10b76028c7df406b818a113c012805707aa1e8444480c309b208444b6809a80ab021c06f80dd00ba37947b38946804b1c24073819f1b661054035824b043e1ca40758f248023011404580df0f42009402b8163230a113c0618011018a10ac0e5845707b2445c02a4025818a037c06a8045011606fc22780af01a2031406f81cb01ba009406541bf818a3f5406f40d1818a037c40680c321923f542274055901a037402a82a506d9015606280111975011606285ab0012037c05780dd0f420ccc3d587a901a221d432788b111c201540e581bf002201120dfc0c501be03560e583810252115a02ac0c50b5602bc02a805701aa011c37e884f27e24c2404d40d590e60254153876d1f1e3f64158859081a30ccc06280090f42015463f805680ab21cc04a80c503920384023809b0252) (ReplayFast.packedGroup 6 0x1bca020c703021900d622281ba8023026c0088057061a06040068129018a02bc013802500b2000c06e87a1006a022c13490cb02f202643d387a506be3eb47d380fe806b015c18680c501ba1eac3d4812719ae4c247d6802f019e26ca008c00d025203140578027004a016404d800301ba1e84190804101160ccc008863304ca09cc872806904423e3c1ad8355008e03041b4887b00de0fbc4268a2f03560d7a008c7a10006009c006804101160c8406280af004a016404d80dd0022166402e828121b20b3416c8047001e448c51788df03da380c0778757064500463d08003004e0034020808b06660c8401a801101820d6c095822102a60dda01ac0af0f42000c013800d0082022c3d5833306420e9c0128059013603741e990e50b1e045409b878d1cfe153c01a804705262e9443d80ef062e194c1e882cd145e2fdc48682bf04ed04de057853d0976023c077821f03a64fb47c782250eae070a08ad0e50b1e09ac1df80350a7a023a01ac0af0f1a153c023800f0a021bf43c340118f42000c013800d0082022c19980af004a016404d80dd022a194c4e1815504d600443c68047001e1bf45d28035091a04dc3c38501011d00460578155064205a409b8c891ae602e45fb8010826f0c841e2815b01de0584387821f02564f9c704827f19e20d5409c813700d2162c14286f082d3026c06e848d0942127c01a808f174a0b5c0b080470eda2e020aac321013603741e48219079e02e410980ef091a00d45d280470eda1e3424f8aac822b1e840018027001a01040458333064201bc08a83c904320f3c05c821302a7056c07780690526163c25d854e822b01bc3d08003004e0034020808b06660c8413581151f1e1e3410083770237056c9f180ee822b003404580c5015e009402c809b01ba0452037c7a10006009c006804101160ccc19080c5015e009402c809b01ba01bc11082bd1f1e09ac08ac047001e1bf45d2887b062e0c641f78a2f0b6e1e1c20e88b30a0e422a020c269124d0036013802500b2026c00186bb015e03743d0859b001a022c02080c5022a0264094811b00ae249c3198dd10ce208845b992c08237166c4c187a50f4e0c3408d8cd703d2213c7b78fa7018e0a8442e833d116623ec1038247020203dc0e74115804e003404590cb000501be15482fd03610106013800d0116000c3d083ff113a222a010cfaf002d003601280590b36009c1d3809b000602bc06e87a106661eac31f80e100de045451788f106ea00340ec89a100810036057809b004a009c1d380590b360ccc3d5863f01c2045406e8a2f11e20dd403780030f42054c4d0819513060034029815500ba1a5c30c8617029e1de40104155934221cc5208154801b016406e800c82ab111404488a523da17dc2c786f304660b9a0a9c0af01360e9c2cd863f01ba01060208046822b026c08a80af008e054c070411582d20ccc001806f114a009c3d0876d1342076408a828b00d10456037800306661e843b689a103b2022438488a51f1e1e3468a84bb256a290479240c98666000c45280af01ba1e843ec800f0eda268441f883d032a0c042c7893d00d205a4517406f804a01640578333004e0e9c06280b30252031431f87ab0b36026c06e87a100de21ec02383ef0f1a28bc4c184ad11e216dc05284231e9901be3d5809b01ba031443d83ef145e23c40204027815e045404587a90f5605d4227802500b2026c06e843901920454045806f02ea113c012809b015e009c0aa884f0e061c143bd87090eda10e402c80dd0f420ed41d6816f10ea1cb451784ad1166029c2db4155804e02bc0ba832481fb05540e240278006009402c809b022a022c037802702ea1e840cd80fc826b4b9c02940fd8b32017414088a5026a0704166826504e601a40b583010bda179462785f70dc25174a2180fc826b166402e8281114a05d404d813500ca077c13986f305b217dc0b59374826b113c21c81351af2015c2f685e727f617dc02380e11d2a014a0cdc0590b320174227843907a63b94140844f01160b34132918d034d06261ba80e082d712946354135889e051c6074115889e026c013800308721e8403788a506ca05d40128059015e037408a80c9054a414a08ac7a10006009c037802500b222941b2859b0a72066a037c02700de000a086c705018d03262cd8fad109e1c143bd89470769009e0ba844f004a016404d80af01ba0314213802700ae06041ea80c901321e9c3d2835f1f5a3ea407fc02f136503260138057089e0324000808a8193000c3d08899019209a444440c9804a01642cd844f004e015c765844f018a009c02b83d50136109c0ba80af0ef60eb2013c44f0f42009c0648f8f00a3014407040c982ea009402c80030d7602bc04c87a70f4a3eb404d844f018a109c0ba80dd01c202cc17a91630191009e04d844f018a109c0ba802500b2000c35d80af01ba0384059802701321e9c3d282f506be08a47d680c99926279483c845b07ae20bc47d88b301ee5032013c0e1044205d42278003015e014416280270c8d01460a080c4804f022c3d0878d0eda031405980e10136109c06e848d097608fc034805d02d228bc66a8105116608a41af40258136000c3d08027018a032408680250e120a9c3b68f8f00d630ac10f80b3279a020c27c8189232e0174872805301fe113c0ba8cc6804b)) (q (ReplayFast.packedGroup 6 0x38940278057030633d4319819f82f23ccc07041838e161efc25684ed09d600ac4ea80e10f320bd4613416f8e22222c44786d1068a214a0b1c5f70e164a7c25d8797267213d450c9411155e15c42f5404f809e249a08cc70b0f7e081c134807b054209248b6407b84d2223a03bc09900f6215c04c405f80aa058c062405580f6215a027cdd102de08847bf4015809e0c2c0d2801500aa3a74061830b009e015c062805f00c3011c04d830d2092038202ac30b009e015c062800d015e067c227830f00aa011c00786fd27ca1e0442781470a02185414e808e80ab0c2c0cf844f009e015c06280150e12015403081a701be1c2402b83d5010e046403b84d90422323203bc00d013202145af8077193d04661ea830f0faa1f246ef8099067610a4060824b03950186185801501be013c02b80c5053a08140c185f30186014c446838100c1015618580c5033e113c215804f00ae0f5418780af002a037c0bd841100a604641d6814704de09d402a829d044e1724072943e833f0c2c0578087002a4324061805f0616011c0708763033d08e61888390831b29ec6028a8480bf1db43e4806b00bd060e3b687c900d613641538709053a223c6d482b7031a060c12b890f0fe60b3492a8a090ea5072e06f80530396037404382f3039624ac193845c845f22f446841a786fe03820d2c01501b7094c22740b98492023c039c2d302c21fd2017c15b044e17242e180e500fd00b60bd8d28802b005433687c9103d0056027830b00ae031405c81290cda05fc2fe809b002a00b422781a5013100b62fe866d20a2467c8b64015861a026406e80af001a0d7c85380db040a113c7b783d527ca01cc017802d002a0534693823881b7170c06d84bf0e4a45ba05cc04f0172069c18580c50136014c02b912100b9069e2f7822e8173013c1858129034e285483180b900ae014c04d8b8b018902e60278057018a0f4c1ea80b9089d069e02780570136014c899805c817319b42f785c3097e3fb49298c290172436464481a68617013c75c418d831a060c11385c88013002404d43099ae20172179c5790d121b22102c2050b89089e0478f85059908161a583490b85013e1ac804e835f1a341134163810a0264006806581c24f040434061a2fa113a027c41500c241443df8227035e10147358329009e0812030c0af00ca026404d80c500c23b4c043805302c601744019043061643640234163882a28542f780e90b862f8461c4061818a0bb406f81630186113c03083d31cd632ec179805280cb1f2420a93ab044e10dc447806500ce0d4c75142ed81662cc4062425780d2377c2e2818d111d08764de92388273095c0238dd10fa219b444c84d90e121db43c6821d0272074489642578dfa09a433680590b36213c6e887d1113247d46e8844f061e095c02b42e984b60b62091c265021a463418087bd0246122a16dd47906960d72138c35704e24f3216bc35510a21ccc94f834a8367023c16c81b31b750b4e0ad82c51d3603ba14dc7d9013202143ef829b008d0b1612787170f2d0b0e12484f48583213ca1a85b6857f214438b80ef079d097610c82492232023c16c81b304b90aae1419315048a0aac7da42a984b60912002c005029d0a8e2fb8aaf039e286a150d339002e0a3416c420784b60b8c10341d598be0a6c3fe8245002e0754088816103750a6e62f871107c21e5c12d824f0492091400b91710045086638887fd043109fe3cb8545049201a213ccaaf119909de148810284bb005c8ba81e2848f15ec89d40d782b6497c0c980d7049e023a121c8d30d8d08ce2cc830d1b1e194c7d6898319fa3edc0828a068433096c3cb42178e1230f2109c06902b60b32103c10d0403096c14282d883df468407284f883a70fec1fe91a0839f17dc8f541c782b614920e1c24905b106fe0ea87fa8363056c04741ab848a0f2a0d3caaf09ca164c00b91a70bd506967c980e083373fbc029416f8c66339c134416ba0e2014a0b4c0471a26021a0aac0ef05990326064808682a707443c641398eda52cc7c741378e26137c25541158dca20fa086c26504e601a207fcd6700ad034e04380af0dfa03262ec805c806b22942c6856d243a11fa013c76d134100960238011872a0172006c0030f42026c013800d002227140458333019200941fc80d301fe0994139860f006903fe06980cf134203840238231015e021c3b1922c81a7062405740258022000c013800d138a022c19988a501361e8402b830d02fe0094132827322e201a418080350eda011c0708231038e0d7a01ac8a50ace211c1228836804b026c02b800d0022000c01389c5011603240578333004a01643d0803501a626dc02940f7a53e090a069c8a503c201bc069808703c2229417f93e90b1e097460a92c50bee1d5c0238e3300b901be2c682850de900d6006809b006a110421f842500ae00440018027138a022c19988a5015e03741e983f3145e231c2a8806f03c23ebc069c017019f058414682cc80df2294020801703b2027c242404185fe027c24140358f42000c0138011001a2714045833302fe026c02b830d015e009402c80dd00820fcc1af8a2f1f5a0d8407a803500a6328c07b81ef116500d604d80af03c20384065837513420584146803480830c3445289c501161ea43d589b70676014c0f080411a621664069805d0502) (ReplayFast.packedGroup 6 0x5ce0068b4882df0a240f1824f05dd00f6000808a80471c4401e875503ce082c8d48245004505b642d81368007000c1734163800606820acc00302b10526001814882bb000c210412d800604b20a6c0031af5025e0018096812b000c04a414b80062a92045c0030115051e0018b1c8283000c3414139800629ca05cc0b900e6091412a811c826f000c0ae408f80e602e4154808e817302e403991711f6a0f2c1418c2900d2093c159808e81730aec3dd80b8823f01cc1e58c89048a0a3c08ec25b038104162f7804e8207000c57040f1843238aa06dc799188620fc1678302815b008c00b409183be007a039c15b1a0201ca01bc24f026d007e1fe80368017058406782c70219000e00189c5003e03c4001801f081e114400580e101be016405682c90f7e414404c863301b6024418d820f1c7e08843ab84ad1df64f341628087009a16148668f09032a16e47ca8d290d9605cc51940db800602b400582c90132016408f80de815b002c06f80e1001a02bc0568103027102b600580590b36037c31a80ad089e02bc070809b01ba1a2c06d8099023a32bc0a6814b0e061c1430b88110a1208b40b640db801602b40ba81ad0006007c207889b0f9204c444840ad8016016406f801f12e2050406d8147023a0414056411d8c6a21c206dc3210006103c5f9837708d2304a005c01f00aa002c001834f02061f2406d8a6914da296c5318a5d0b360c545d29317023a29aa06dcc1901b504c60bb8c690f19036e42b876b1525002e001834f1136002a00fc00301b60b2400f40db9d72036c75c80df015e050404c80e1001a04c20a0c00311361f24706800282730264098cca5010d04be7e880528207000c44d83650fa2300418d8c54806f0914243401f80aa037c04c801f00b2043c08f8090803f0154087805501be007c34587bf0132040c3198036823f32d4043410b872e076c0718144821312f4165410580060e5c24d87d304ed02463df800301220c6c14880fa803f0a740019051178612fc124801e815b000c2078971015a0c8423483cb292e056c9088be10636040a07dc70b0556096c17140f1882a000c20781af111d02f614782e9059a058400b40ad8006103c1908c1302123122053c9fd0381024600183ff111e4ff40d8824f04b61e3c61482451a9901ee388813110a6137c048405f85a24fa2015c1cd0bde2d5200ac32101e20c1a005c7cf080a0c8402f8c01237e06141bb4003814e00ac00a800302fe002c06e80c501be016404d80570d1618d42cd830d190a48fc6988ebd195207e430b81fb093a02b40ce88bb11de042a005ceb90007000c38580a700f61ee4015801500160d6406f80590d1618d42cd86170a0239f439684ad262d029e001807b0056005405e80a701b6005403d8003017a029c0158253151e2ce455340c38fe63d8a053c70b0f72002c1078e7d04924a7c9d58e3f014d02f603d80030f72030c001807b0f7201cc8b6925f017a03ec5fb8289057e492a07dd16d079a0a0c053888e817b1ee4039916d017a0704141824f1bf9030e14880b8817b030c16680a7855e01a2001c35900f600ac00a800300b2037c3e480bd0b3618d434580af018a037404d9317095a260c3c685b303f6083430b8371008e003c05387db0a12142c37e8783116a09b446740bd86b200ac05e844f04a60d64057801500b202f40ba8fad089e01ec04d81290056031406e87c9065a0384176814122c633543c68119095a01740bd90751c1e166408280fa817b01ec1ac809b0252005402c80c50f9200ac09c805702fe335c18681e901ea0384118804709b2047c108884f12da328c19e859902f2014c060805d055e02f47ba812e827301ec1ac80af013606240158321027203c418941398f92249c157829100d208841318c34817b1f243b6878d21b2085c6ac80bc82331db408c411f90921f2426c878d042212b41978c70817b136410187c9038205dc05e411982ca436207dc8b311ba16d2061c291038501ee0618055013200ac03d80de818703ec01580c30fb21efc4448bab03221c2c3cc8797055a2df403440fb80aa00ac06f8085013201ee06280e1215e021a02fc405111500ae015805f00f600ac44c80af02724d4202fc7b91132017a03dc07b1d7502ce559875f155101ee639802a80bf222402f826880671bf4019405f98e61ee444c90cb0e162eac444807b1bb2017c6e8407b91320e3c0f98c8e80bf0adc9a3879d23ae0b72027c2810bc900ae00a805f0056013c02a801500be00ac03d805d0e161efc059805701f610246e886e30da20b8c50285e481f7016408c859b0f7e41448b680fb095a058c0cd40fb8e161efc026872c81670c842028927069a105a03dc047010e26b408c804f809a4c7a015c05f00aa0264062804f0056038417a810f01c21efc005807b20a21b8c0b7407b8306113a015c0151f1201ec94f8129005501ee38587bf0f3a0b8c6e890d907764142015c11908121c2c3df802b0e5a007c4ea93470f321d2403d86710dc607c416e407b8f7e015c0cf80c4809f017c02a80c5002a04a402c808700ba16643df8099009e4c7c3ab810f01c2002c17a807b1c4a264407a80b319ea16d431980c120a20f4c22c8455023e0da407d80528167038417a84ad09d638fc6d1881b1ba202cc407407b889e01ec0c1c3d313ca026a027c7bf0232))) (q (q (ReplayFast.packedGroup 6 0x1f0c12040219286092a005c00309a900266af844e800705fc0058009000602a442d808b00b200348884009804a000c010800b005e39d405180090072075c01a4039854e1db438487fb0bfa43fc0ee8c1b170e01a470882b10dde04544e44025805e002c0018021004a00240ec803581121db473a80351a2a08f201ac5fd0eda1c245c38035036e0792012c02f114a000c15380210eda1c240058025007245c40468c1b0cde077c7d7803d002e20d410d921c8013216c004403980060084017800b004a216c0258162804b1fec3b687090e9a00942b782f8804b17f40f088a51e522adc01a858d01425132010c003005e00840128039008223b442d809b01160314029846300b1010635580890eda1c242fb81d702220a8c2f580931cea07fc09e8f63227e063c0bc86f280731db410b87090ff6005c41283e30412117c3b6870900721f2c2608f6080731db40a98840804b1db438485ef23d6009435585e70352044c4af80358eda1c247c780351065009686c876d042e0f8c3fd85ef23d61c2405b80bb09f23d0c2f386cf0ddd0086001800b005e0084012803910b6016402980ff011500e601c87cb0d5602243b68709039e17dc79484c1104603ac62d40398d56076445285f702621bca012c021114a1db410b8709002e20941f18c6303a23d82010c8a50eda085c38482a700421fec00b8b830e9e0bfc16f8075013e0572010c5ef114a1db438481d90d561bcc2f3912b006a06d4a26400390b6015c00180610189000e005885b004a00bc42d804700ae022c010800b007201640018d6700a5000e02c859b052e061c42780af0df61edc82381eb088a000a01cc02f00160084452885b008e015c06e808b0bde01040e9806d015e0034007808f0c6619bc895803918360c0414a86fd10fe25843c083f304d6140c28582bd116208e4108872918da0cf2047c5ef03a601044528f430efe170c00b8245097e0bfc7468091241e05da036c5ef0f6e1fd403683e109f2468418e8f7680db1c2c3fa854480071aac0ec88a50bee04448f686f30376163c0c2800280831aac0ec88a50bde01b437989d9205100f604f848a8043008409b4039a2560c043378c1b00d6211c2b386cf09ca3c5201ac66f170d00860c680b3011d002e017803d10b6015c0b680cd0016008402e80c500a6448404d40218eda1c240648021051a058406781c104e603da010c0c90eda1fec01a8017004209cc0868c1b05fa20fc372884080431fec384876d002e03340108041007206c2020c76d0e12306c22f82e0806b1db4384858d050a0084377810c80431c2416682d902b603da005c0cd006a02b401081d9051a11140b0800b0376045c6144021914a1db43fd802103be0102056c8a5019a1db438481e1004202b4132828b021902b60b0828d024a07145588038804322943b687fb0042010660d883d107e163c3074021914a09cc1fe806f004100d645280cd054e0984056803522e2033c1228041002d03363b68709050230f411f80cd02c2033c0fb82730fe61edc13f40cd8eda1c2405081c881930a9c13085fd00ea17147c789c901ca2ef2056c261114a1db40f0819700ea4a744e4806f051a3e3c27181ff170100f601e885b0116037402b804700b202b406280c900ba16644d1809a8193216c04580ad018a015c0b6802f020605ca056c03d10b6011c02b816d005e02b4057800f0dfa038406480ad001a02bc02c828101da014c06686fd12c21e04135850105b218cc139810d0b66306c46a884d1a65051e37e812d90ee1e04319838882071edc039870b05020b340e08633021a093c1418c29082e0f4c43d812c815b1c2c3db8207048a02b43fa80cf04ca03ee07d810c81db0a0445281e123da17dc379858f0b1a04348b88245047500f6017803d10b6022c093813701da003443c40ed84c20356067870b0f6e1fd416282ee807b00bc01e816c811f051c6028102807b229413080cf006a005c17f8091048a306c8f789c9013e122424181d322e21bac36c84bf0a9e0a4c0aa403584c21634142921d05b2306c1288034805f216c017808f01be022c054800d1c0d00be42d808b01be00bc02c808f01520352017c85b00ae022c047876d0e1200bc062803d089e026c1868db704223c8462d8191170d00be42d808f04a602a4017844e81b71fcc06d40b9945e3644417402f8172023460d82b3005d02e63b68709044502a619b89d51e41023e047825310b6022c02b80df00b21924054805901be022c06a80df0116192422780dd1a76330c43d83d307e202e206ac00d198502e6406877713ae14cc29b86c30b621a142cd80b8815b01cc99887990f2e09fc162828904b60ff405640b980e60704127825b185206aa047c85b00ae011c070808f018a33cc04d408f90b6094c22780e1008e037c05c805d02f6023c057800f01a9023e070870b0f6e021c4c087631ff6023c3ec82b304fd02e622780e1008e037c02b80dd0116021c3b180b9015e003400786fd245a395c07681f50f0502e607080870ec6114402b80dd011620343bb80b90d1618e404d830d046e381c5b38e2f04fa10f4220843f13ae212429985ad048503b671780ed0305066e15980688323056c159822683130acc15d80688307395c41740b3800202cc42c417990561bc20bbc3cd20c63d0a0b7c71104c2033c100816f002d) (ReplayFast.packedGroup 6 0xe5c9e682cb00fe02fc2f0912c80df1db403683371412030a00bc001114a0e5c09081e105fe0c040378485002e06d4146813b024a038c9ac404b80024f34127804b081a06ca038c71100ce0aec12e406d80021c24615406b821a0a3407e40618002438c7038bbb0f420f4c03582b480b700043db870b058a0bda02bc00103c20e5c2fb81428097000412782da80830004130803d006a306c00d85c91a32010200dc001097e12f4394801a8083000413087330b921584041858f052624da01ec00104c2077c20680e9032617240958108806b000460d917900d621443878d1917be17243918b8e80570004130870b1d02080401f84e9007900a67ad8ad90ed629aa012c24f2231008e000918d00d20504110800105ae0d7200dd3cd01064a5a00cc001072e17cc58f40078a72275a002c001050222940f083970bee048c3794003865a00060028eb900ae03e475c8005018a015c04580010e6e026c09482668003000c00280071d72022c06e8057018a049c04c80470302026c094830d13464c2466b933b000221ec6db85af044a02bc2278b8b0c66084402c805303322722005c24f05b1001e002800b0116037402b80c5024e011c04d812913464c2443d80c10b5e2e2c319805900a6092c001809900ea037a002c17f00063ae404c805701ba022c0128709003601041d3801900ba1a5c003805919ba02bc04d830d1a760012003c01b1d72006402e80e10082009401180030132015c06e808b010e1da47db8abb000e0ccc0578247274602e417588c701360c34083844106c1001e75c808b00ae017455d800301323edc04386970b420e9c39b877701360c34009884f00a6001c43b86170f4214041718a1922562722003c5a101ba022c3198643139220bc0f688f10e0e001c263849d0bb6187c083814e80333ae4020801b004a008c001809900ae022c00c805900520ccc8884029811603841d3870901ba026c18682351a76001434c869b006900163bb863f0b361cdc88887ad0f5e22dc45f884f065623dc0fd8617219a12740ca800511a100660018eb9013203840438769011617bc0e680190052074c1228333015e027c0018eb90132022c6c793a30c660b947a1848109061b7c01540298bde006403d4021a222016200dc0031d72026402b80dd0116006c057802100ba038403080590b32021c7f1805b061a08d4014869f0095018675c80e10046000c00d8085015e1aec04c80dd011616ac043805f8ed2363c97982f100c2388a025c0dd006a022a014cd8f0ca208ca010c023004a3ae4001801b010a01041d380af01160ccc04c805701ba0a0404380e10ed2026c18682350042016469d8d8f25e618cc32882f1025a0b6445b87050a02245472e402184c217bc02591ef0041006e0128023008205bc02f801b01e203ec067401b80be45c43e18f13021a077c0ad819301ae006a012ceb900060094014405f84ca1c2c3e08249040e0a8200dd25f003602dc644802e804b3ae4012805900060264023802300ae0104070808700be026c045830d046208d469d835f088201b201ac035119d01b6045863f01ba052488883f10f5a20bc10a88c680bf000c75c80990fbe022c140805f00730a04385806d00ce0b8c3e1824f04b6091401c406d850204340e1821280bf0ccc0a380ae804b00940018eb900530264023804901c2017404387df099e1d04118809a804b3ae40018047004602642f7804103a60384024805f004a016c118802880b73ae404d40258bde015c02d809b22560c341188a350049017e0018eb90132011c02480e1004617bc02081d300ae0a5c0f7809b04620d7c21280250051016e2f78f431fda418c614925f079e3ddc14191a080833ae409b40239d72037c0208059004605ec0458649000601c404c402380063ae408780e101be022c020805900da008c046805f00b601ea046ceb90116000c04c80870b0a32d43b488150f420ccc62f828f03a9008e0018eb901321f640428087196a0a6c78983fd02b6497c011828905a9017e1998cc280833ae406f80030132015c06e808b0b56021c2c280e10ed2010402e817b00be327c3d687af1bca38bc40d8d29116221d449782390672096462e405f9d72037c070808b00060264036808700824aa4057817b021e1c243ec805f011a01fc694808b0c6618e414d808f0f86311492f405f87fa45c45ae8f13097e27b2020c0031d720264036808701c21da408780df0b0a025c045805f102a0ccc6c9804080bf3ae40018099010e161404587d9010a01049d68bc70c721a2c26f820b141a145c36391cf037a017a047c085011618cc31c85c51fda0a6c7bb8f12811b3ae402b80030116000422780991a52021404586330c720a6c78981db038d0226040844e80db000c75c810f0132011c02480e10fbe037c02b80dd01160a5c04d8231046a0d7c220808900b2192469d806d1a521a4c7f0838513f501b63ef8f991a563edc84c86ff018e01b2044c0031d720264023808b010e01346eb9379015d01d602e9223010d01b632487df070a1f7c41788b1125e0b0470188de80c316040af40198bee07840e681ef03a639d4122827900c609ec04483cd0032059c9208e7880970a04001826100563d0a020cbc7049e2d5a01ec24f141900e61fd82ab1bfe055201acfb7213234ec42e402f819e080400b402580c6)) (q (ReplayFast.packedGroup 6 0xa404d801901d2014c1598379001203e405e400d8052001c04580c701361f7c227817508720d9c3b381070869002601480890135001e03b80058052022c002876d0e12001c02c801100ba166495b80290116001c0098017000a1db403680d5001e003400480a71bf20052004c0290116003c006801700120312007c00f002f00a404d800700b2004402e80050eda005c34b80d5025e004c45280050eda01b438480ad03c2023c3fc87fb01261f2c058858f0f1a1bd425d81b701b2385200bc0290136001c02c801100ba166400988a5000a1db4036810d1cea009c60d80c303be005c0ab80530d0a33e2009c0290116001c02c80df000a1db4384801100fa0172008c0050eda03ac86c4007805200143b6806d000e02ac02e80110b4202dc34b809b0026465c02940078052022c00380df000a1db403687090022381c3d0803a802300a40458007018a0014153876d00da01a405b82b30b920044006819100110046003800f800a02840374007805200143b682a7013601b4020800700a60c24002876d016e0a9c06680f700d5001e01480c90032039c89a847900b9001601480cb014600a40458005000e016431f815900520014007805d000e0372007c029000a001c02c859b008e00cc01480e1000a001c2278047001e00a404580c70eee016431f880d01be1a2c7038149054a021c1f28f6713ad003e04d81751cea00a41188439026a015c07a8f10800f00a4227800700520142003c029000a011c00380290021001e014844f0032026c0218052800b00a4002804701c2001c01180d2800f00a400380a3001d001e063808b0052001402e8047101a113c01280c507b610ac003805901ae1ddc07080350fb221ec6af86510ca6275c82a884b01a100d6014844f004a031402d80d6800f00a42278025018a10ac002805d008e00d406b80290116031c1ed880d0eee038404385d910962f9c6af9055075e05c4003403580520094002805d008e1f64007870b0f6e1e5c0708249010e01ec3b184cf095a00d404f816a806b02541fb40258052001402e802500b216640238023006700cc0574025805203842278047013605d421c823106be00a41b48379006a014a011c02900b61f64070800500ba011c043809b0ec63612002c029000a008c03980ca804700a400280c50266113a002c08b00520244023800500aa02bc006800f0046037c1408146800b00a40708047000a02d2011c0290116330c02c40058052022c063844f012201640708047101a1ddc38587b7013605d4118843906be0da41bc805304be415400280df1986275c2938023011a018c05f80e7019e0092046c0ad0119024601480910032037c0718052808700a407083790086011a071c0290116011c07180a3015e003400788770116031c37e83a708a2193c32688790f060a6400140e38052038404d8379008e08c404440dd8d2e05a402c40db8116031c328865310b9035e014808b001a357a063c02901b9022e014808a816f03040768c1b01ad0286384876d0f6e028404a80da81531c2c12487c1058628640e0851101dd01ce3db870b208e01cc05080a9017a0a3c0e0853f018d02ae2f780e30661028605080b7017201cc05580a081f3110c14480f88003042c0004015802a000207dce7f000103e666c800081ef04ac00040f3827e0002078c151000103b668c800081d7059400040e997f6000206cc0d90001039e9e6800081cb07f400040e3a2e6000206bd179000103569f680008007000c1fa40cfa3020002066d18d000103268c88000818f439400040c3881a0002060c0e9000102fe071800081770d5400040b98642000205bc401000102ce10f8000815b0e5c00040a980020254190870b00e6411c1f68417051e1e4c0e040a7814e04343c680d50236089a053c0010f6e306c201815b01c604ac66840a39b2a0002050c10d01a9027e00082610e95015600083f90642047a014c02900a90266000918d00d208841aa8165068a11bc3548aaf1a8e0bec24082bd1e260872030c00103c20544871870b0bee042c09f8f1327d500a642d8b31000200a442d836901320df43848061034607843b6806d21c6023c3fc87fb0126163c3e580b10f1a049425d81b701b23852049c00103c21cec0348e0b01c63852047c76d114a023c2c787cb1079023e000876d21c61cec8e38f6280c3000442d837d1cea024c01483690e120264047806101e6042c42b875700da438c60d80690f1a31dc25d80d9056a05140df847680c3216c1b4876d00c2010204cc001023200a2049c13906f6052a048c8a50bde0984082877f183e170a01ac00101ce305c1108189000201d4138840d0069023e534837b15350236000919100c6008a014c02910ad00ee04a93d2801700040ef8273081a0e5c8c8810b00764f3436b800a809f000414090d927f6013c9e685ed049e029a027c00127f617dc0274083800217bc842407f8346000203ac0010b92171439484bd057101c6000834b049e2fba01fc0011e2603a42e484bd007d006e000807100ea01ec359801a80f7000471f85610336172203ac0010e121cb40a881fd21b1009e3b687090e5a4a7c013406b80021db438493fb2259009e3b687090e5a01b44528027051a076403592b500d1010600082a7231a1db4036806901d204ac38480410566172413885c5097a) (q (ReplayFast.packedGroup 5 0x46014800701c200443b480168023001400080290116031c00680070016005402c8011074e11440428e231b1e442c84c817d00060a6414f87850f061c0c40c85531276161a00bc005000200a4063808b000e003400a8059002203841d38451010a388c6c7909902fa3f840014015818e001400080290016022c003800d01c2021c3b48085193e16ac02f4011800a0004014808b000e002c00680c701360214227817510ee3ee471183e50022016406d8fad0ca21d9c458841d01c2021c3b48815094e46942bd850d119e1e0438288b902023c441268d9680230014000808b0052003406380070016021471183e51f7221dc2d5808701c232943b485311029003e67b80c4801b000401480ae80170004045800500520cca000c009000202e486c4001800e022c014844f01c2026c00085d101890006014808b089e026c0ba80110016005402c859b010e213c00681e1015a000402e899112de03d411540018052113c04d800b0022005402c80870b3605d4427800d1cea17dc0008f13001d0036014808b001a031c21c863f0b3603843bb805306f225bc2d88081014a12bc114822e801f00a400480050022002c04d8015001e39d438885f703c202b402b80010222433404c8017003a02cc07d80e7017631a494f854324421e6c1438aae802f00240338111219a03cc8ab85170061003e00380290012038404387691cea1c4406a872d225a12b4261800f02d50056014800900fe014c6b8801381060172005c00900520014008809b089e0384027805d1cea004c8258053002a1f0478987c3001500560148009015a01643888c2d01ce012c12782c50c662ea46c1401384c200f4074807100e9004604580070052037c0088639008900460458029000e037c043801100b21924016800921b2039c0758037049e1c940728063029a06ca008c0090e22006c3e08f13019a030415980f7007d003639b80098052001c023809b01c208c400482ed009203143ef8d81195100260148007008e021c3ad809b00120d440574009800e00a404d8047010e1d6c3ef80e104620024771805c80130014014808b010e002402680f10e1600342168058801f02b4030400d8052022c00380ab143a037a004c029000e011c043875b0fbe002405786fd013a0382004c005000e00a402380870eb6038402680f1013608c4004805d2446037c086802b00b2003407c802e801300a4002804701c2026c118804d01e239d40078059001200e407c8097051e02f418280a90282062c0c2811d003d00260028029000e022c0638047013608c404387df089e00241b4837900a601840dc80df05d6192403c8d28801f) (ReplayFast.packedGroup 2 0x290016022c008802100020014014800b000e021404380e10ed2003c00580c7001a022c00380290022381c06f807f00120e9c228808701c21da47118d8f02fa190c001829f25e50026045800b001200a402980e10022381c06f809b089e412c009401180020014014800b000e021400880650189))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474025 : (runProg 6 (evenMask 217) (s2474025,get4 s2474025 0) p2474025).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h58 h59 h61 h63 h64 h84 h91 h100 h105 h114 h122 h123 h125 h127 h191
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u140 := (R Z3432 u206 206)
  have u145 := (R Z3479 u207 207)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u167 := (R Z3684 u211 211)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2474025 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z2853 u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z824 65),(R Z3982 u84 84),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1512,Z2268⟩,⟨⟨(R u71 Z303 71),Z3198,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1037,Z4054,Z1037,Z1037⟩,Z1634,Z2380⟩,⟨⟨Z486,Z3489,Z486,Z486⟩,⟨Z1204,Z4132,Z1204,Z1204⟩,Z1852,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z664 70),(R Z3910 u91 91),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1387,Z2023,(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨Z35,Z2887,Z35,Z35⟩,⟨(R u114 Z889 114),Z3998,(R u114 Z889 114),(R u114 Z889 114)⟩,Z1532,Z2304⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3308,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1073 6),(R Z4073 u91 91),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1673 65),Z2404⟩,⟨⟨Z529,Z3583,Z529,Z529⟩,⟨(R u121 Z1249 121),Z4159,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1895,(R u114 Z2574 114)⟩,⟨⟨(R u7 Z701 7),Z3928,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1423 u84 84) u91 91),(R u57 Z2076 57),Z2753⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2908,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z947 u84 84),Z4018,(R Z947 u84 84),(R Z947 u84 84)⟩,(R u63 Z1553 63),Z2336⟩,⟨⟨Z421,Z3328,Z421,Z421⟩,⟨(R u7 Z1113 7),Z4092,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1741 u100 100),Z2450⟩,⟨⟨Z577,Z3690,Z577,Z577⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1941 70),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z746,(R Z3946 u84 84),Z746,Z746⟩,Z1465,Z2161,(R u114 Z2785 114)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3095,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z973 u148 148),(R (R Z4036 u84 84) u100 100),(R Z973 u148 148),(R Z973 u148 148)⟩,Z1615,Z2360⟩,⟨⟨Z457,Z3415,Z457,Z457⟩,⟨(R u71 Z1156 71),(R Z4111 u100 100),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1789,Z2472⟩,⟨⟨Z622,Z3854,Z622,Z622⟩,(R (R Z1345 u59 59) u155 155),(R u71 Z1988 71),Z2656⟩,⟨⟨Z784,Z3962,Z784,Z784⟩,Z1488,Z2205,Z2812⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z2857 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z832 65),(R Z3986 u91 91),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1517,(R Z2274 u100 100)⟩,⟨⟨(R u71 Z311 71),(R (R Z3205 u122 122) u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1045,Z4059,Z1045,Z1045⟩,Z1638,Z2384⟩,⟨⟨Z495,Z3501,Z495,Z495⟩,⟨(R Z1215 u84 84),Z4137,(R Z1215 u84 84),(R Z1215 u84 84)⟩,Z1866,(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨(R u70 Z673 70),Z3914,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1391,Z2034,Z2729⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2892,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z900,Z4004,Z900,Z900⟩,Z1537,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u1 Z376 1),(R Z3312 u127 127),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1086 70),(R Z4078 u100 100),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1685 65),Z2413⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3613,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨(R u121 Z1261 121),Z4165,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1909 6),(R u114 Z2583 114)⟩,⟨⟨(R u71 Z717 71),Z3932,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1433,(R u57 Z2083 57),Z2761⟩⟩,⟨⟨⟨Z164,(R u57 Z2926 57),Z164,Z164⟩,⟨Z953,Z4022,Z953,Z953⟩,(R (R Z1583 u91 91) u127 127),Z2341⟩,⟨⟨Z433,Z3373,Z433,Z433⟩,⟨(R u7 Z1124 7),Z4097,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1749,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z590,Z3749,Z590,Z590⟩,Z1301,(R u70 Z1949 70),Z2627⟩,⟨⟨Z755,(R Z3950 u91 91),Z755,Z755⟩,(R Z1476 u125 125),(R (R Z2168 u105 105) u122 122),(R u114 Z2790 114)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3099 u122 122) u123 123),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z977 u148 148),(R Z4040 u84 84),(R Z977 u148 148),(R Z977 u148 148)⟩,Z1620,Z2365⟩,⟨⟨Z466,Z3422,Z466,Z466⟩,⟨Z1168,Z4117,Z1168,Z1168⟩,(R Z1797 u100 100),Z2477⟩,⟨⟨Z633,Z3896,Z633,Z633⟩,Z1375,(R u71 Z1997 71),Z2666⟩,⟨⟨Z790,Z3968,Z790,Z790⟩,Z1493,(R (R Z2220 u105 105) u123 123),Z2819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2871,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z845,Z3990,Z845,Z845⟩,Z1522,Z2281⟩,⟨⟨Z315,(R Z3210 u122 122),Z315,Z315⟩,⟨(R Z1055 u69 69),(R Z4064 u91 91),(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1647 1),(R u63 Z2388 63)⟩,⟨⟨Z507,Z3521,Z507,Z507⟩,⟨(R u57 Z1225 57),Z4143,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1879,(R u121 Z2525 121)⟩,⟨⟨(R u70 Z679 70),Z3918,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1395,(R Z2059 u100 100),Z2739⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2898,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z907,Z4008,Z907,Z907⟩,(R u63 Z1543 63),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u1 Z386 1),Z3317,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1095 70),Z4082,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1698,(R Z2429 u127 127)⟩,⟨⟨Z559,Z3641,Z559,Z559⟩,Z1275,(R u6 Z1920 6),(R (R u114 Z2591 114) u122 122)⟩,⟨⟨(R u71 Z726 71),Z3936,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1452 u61 61) u157 157),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z2776 u50 50)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u121 Z2943 121),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z958,Z4027,Z958,Z958⟩,Z1587,Z2346⟩,⟨⟨Z442,Z3380,Z442,Z442⟩,⟨(R u71 Z1142 71),(R Z4102 u100 100),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1757,Z2464⟩,⟨⟨(R Z602 u5 5),Z3769,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1309,Z1958,(R Z2644 u123 123)⟩,⟨⟨Z763,Z3954,Z763,Z763⟩,(R Z1480 u125 125),Z2185,Z2794⟩⟩,⟨⟨⟨(R u7 Z292 7),(R Z3104 u122 122),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1015,(R Z4045 u84 84),Z1015,Z1015⟩,Z1624,Z2369⟩,⟨⟨Z472,Z3441,Z472,Z472⟩,⟨Z1176,Z4121,Z1176,Z1176⟩,Z1805,Z2483⟩,⟨⟨(R u6 Z642 6),Z3902,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1379,(R u71 Z2003 71),Z2678⟩,⟨⟨(R u1 Z798 1),Z3972,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1499,Z2252,(R u63 Z2824 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z2883 u64 64) u184 184),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z870 u50 50),Z3994,(R Z870 u50 50),(R Z870 u50 50)⟩,Z1528,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3304,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1065 6),(R Z4068 u91 91),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1655 1),(R u63 Z2396 63)⟩,⟨⟨(R Z525 u91 91),Z3550,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u57 Z1232 57),Z4154,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1886,(R u121 Z2532 121)⟩,⟨⟨(R u7 Z691 7),Z3922,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1414,(R u57 Z2067 57),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2903,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z921,Z4012,Z921,Z921⟩,(R u63 Z1547 63),Z2332⟩,⟨⟨(R u65 Z405 65),Z3321,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1102 70),Z4087,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1724,(R Z2434 u127 127)⟩,⟨⟨Z569,Z3651,Z569,Z569⟩,(R (R Z1291 u58 58) u154 154),(R u6 Z1925 6),Z2610⟩,⟨⟨(R u71 Z732 71),Z3942,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1457,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2781⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z963,(R Z4032 u84 84),Z963,Z963⟩,(R (R Z1611 u64 64) u160 160),Z2356⟩,⟨⟨Z450,Z3386,Z450,Z450⟩,⟨(R u71 Z1150 71),(R Z4107 u100 100),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1769,Z2468⟩,⟨⟨Z613,Z3813,Z613,Z613⟩,(R Z1319 u122 122),(R u7 Z1971 7),Z2652⟩,⟨⟨Z775,Z3958,Z775,Z775⟩,Z1484,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2806⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1027 u5 5),Z4050,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1629,Z2376⟩,⟨⟨Z478,Z3469,Z478,Z478⟩,⟨Z1186,Z4127,Z1186,Z1186⟩,(R Z1822 u164 164),Z2487⟩,⟨⟨(R u6 Z650 6),(R Z3906 u84 84),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1383,Z2016,Z2706⟩,⟨⟨(R u1 Z808 1),Z3976,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1508,Z2259,Z2838⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z2854 u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z826 65),Z3983,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1513,(R Z2270 u100 100)⟩,⟨⟨(R u71 Z308 71),Z3199,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1039,Z4055,Z1039,Z1039⟩,Z1635,Z2381⟩,⟨⟨Z487,Z3491,Z487,Z487⟩,⟨(R Z1210 u84 84),Z4134,(R Z1210 u84 84),(R Z1210 u84 84)⟩,Z1860,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z667 70),Z3911,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1388,Z2025,(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2888,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z892 u84 84),Z3999,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1533,Z2306⟩,⟨⟨Z368,Z3309,Z368,Z368⟩,⟨(R u6 Z1076 6),(R Z4074 u91 91),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1676 65),Z2409⟩,⟨⟨Z530,Z3585,Z530,Z530⟩,⟨(R u121 Z1251 121),Z4160,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1900 u69 69),(R u114 Z2577 114)⟩,⟨⟨(R u7 Z704 7),Z3929,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1425 u84 84) u91 91),(R u57 Z2078 57),Z2755⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2909,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z948 u84 84) u91 91),Z4019,(R (R Z948 u84 84) u91 91),(R (R Z948 u84 84) u91 91)⟩,Z1562,Z2337⟩,⟨⟨Z424,Z3351,Z424,Z424⟩,⟨(R u7 Z1116 7),Z4093,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1746,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z578,Z3694,Z578,Z578⟩,Z1296,(R u70 Z1944 70),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z749,Z3947,Z749,Z749⟩,Z1466,(R (R Z2164 u105 105) u122 122),(R u114 Z2786 114)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3096,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z974 u148 148),(R Z4037 u84 84),(R Z974 u148 148),(R Z974 u148 148)⟩,Z1617,Z2361⟩,⟨⟨Z459,Z3417,Z459,Z459⟩,⟨Z1158,Z4113,Z1158,Z1158⟩,(R Z1794 u100 100),Z2473⟩,⟨⟨Z625,Z3866,Z625,Z625⟩,(R (R Z1346 u59 59) u155 155),(R u71 Z1991 71),Z2657⟩,⟨⟨Z786,Z3963,Z786,Z786⟩,Z1490,Z2214,(R u63 Z2814 63)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2858 u127 127),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z835 65),Z3987,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1518,(R Z2275 u100 100)⟩,⟨⟨(R u71 Z312 71),(R (R Z3206 u122 122) u125 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1048,Z4060,Z1048,Z1048⟩,Z1639,(R u63 Z2385 63)⟩,⟨⟨Z496,Z3505,Z496,Z496⟩,⟨Z1216,Z4138,Z1216,Z1216⟩,Z1869,(R u121 (R u114 Z2519 114) 121)⟩,⟨⟨(R u70 Z674 70),(R Z3915 u100 100),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1392,Z2040,Z2730⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2893,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z902,Z4005,Z902,Z902⟩,(R u63 Z1538 63),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u1 Z377 1),(R Z3313 u127 127),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1089 70),Z4079,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1687 u105 105),Z2415⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3632,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R Z1263 u91 91),(R u6 Z1912 6),(R u114 Z2586 114)⟩,⟨⟨(R u71 Z720 71),Z3933,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1434,Z2117,Z2762⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R u57 Z2927 57),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z954,Z4023,Z954,Z954⟩,(R Z1584 u127 127),Z2342⟩,⟨⟨Z434,Z3375,Z434,Z434⟩,⟨(R u7 Z1127 7),Z4098,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1751,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z596,Z3754,Z596,Z596⟩,Z1303,(R u70 Z1950 70),Z2630⟩,⟨⟨Z758,Z3951,Z758,Z758⟩,(R Z1477 u125 125),(R Z2169 u122 122),(R u114 Z2791 114)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3100 u122 122) u123 123),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1004,(R Z4042 u84 84),Z1004,Z1004⟩,Z1621,Z2366⟩,⟨⟨Z468,Z3424,Z468,Z468⟩,⟨Z1170,Z4118,Z1170,Z1170⟩,Z1800,Z2479⟩,⟨⟨(R u6 Z635 6),Z3897,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1376,(R u71 Z1999 71),Z2667⟩,⟨⟨Z791,Z3969,Z791,Z791⟩,Z1494,(R Z2221 u123 123),(R u63 Z2820 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z847,(R Z3991 u100 100),Z847,Z847⟩,Z1523,Z2283⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3301,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1056 u69 69),(R (R Z4065 u91 91) u100 100),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1649 1),(R u63 Z2390 63)⟩,⟨⟨Z513,Z3522,Z513,Z513⟩,⟨(R u57 Z1226 57),Z4144,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1880,(R u121 Z2528 121)⟩,⟨⟨Z682,Z3919,Z682,Z682⟩,Z1399,(R Z2060 u100 100),Z2742⟩⟩,⟨⟨⟨Z88,Z2899,Z88,Z88⟩,⟨Z909,Z4009,Z909,Z909⟩,(R u63 Z1544 63),Z2329⟩,⟨⟨(R u65 Z396 65),Z3318,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1097 70),Z4084,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1704,(R Z2431 u127 127)⟩,⟨⟨Z560,Z3642,Z560,Z560⟩,Z1280,(R u6 Z1921 6),(R (R u114 Z2592 114) u122 122)⟩,⟨⟨(R u71 Z727 71),Z3939,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1453 u61 61) u157 157),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z2778 u50 50)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z959,Z4028,Z959,Z959⟩,Z1601,Z2348⟩,⟨⟨Z443,Z3382,Z443,Z443⟩,⟨(R u71 Z1144 71),(R Z4103 u100 100),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1760,Z2465⟩,⟨⟨Z609,Z3773,Z609,Z609⟩,Z1312,(R u7 Z1962 7),(R Z2645 u123 123)⟩,⟨⟨Z768,(R Z3955 u100 100),Z768,Z768⟩,Z1481,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u114 Z2796 114)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3158,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1019,(R Z4046 u84 84),Z1019,Z1019⟩,Z1625,Z2371⟩,⟨⟨Z473,Z3443,Z473,Z473⟩,⟨Z1178,Z4123,Z1178,Z1178⟩,Z1811,Z2484⟩,⟨⟨(R u6 Z644 6),Z3903,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1380,(R u71 Z2004 71),(R u114 Z2684 114)⟩,⟨⟨(R u1 Z802 1),Z3973,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1500,Z2253,Z2833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z2884 u64 64) u184 184),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z876,Z3995,Z876,Z876⟩,Z1529,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3305,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1067 6),(R Z4069 u91 91),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1656 1),(R u63 Z2398 63)⟩,⟨⟨(R Z526 u91 91),Z3553,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u57 Z1234 57),Z4155,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1889,(R u114 Z2568 114)⟩,⟨⟨(R u7 Z694 7),Z3923,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1417,(R u57 Z2070 57),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2904,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z924,(R Z4015 u84 84),Z924,Z924⟩,(R u63 Z1549 63),Z2333⟩,⟨⟨(R u65 Z408 65),Z3323,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1103 70),Z4088,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u114 Z1725 114),Z2435⟩,⟨⟨Z574,Z3661,Z574,Z574⟩,(R (R Z1292 u58 58) u154 154),(R u70 Z1935 70),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z735,Z3943,Z735,Z735⟩,Z1459,Z2154,Z2782⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z964,(R (R Z4033 u84 84) u91 91),Z964,Z964⟩,(R (R Z1612 u64 64) u160 160),Z2357⟩,⟨⟨Z451,Z3390,Z451,Z451⟩,⟨(R u71 Z1152 71),(R Z4108 u100 100),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1783,Z2469⟩,⟨⟨Z616,Z3816,Z616,Z616⟩,(R Z1320 u122 122),(R u7 Z1973 7),Z2653⟩,⟨⟨Z777,Z3959,Z777,Z777⟩,Z1485,(R (R Z2196 u59 59) u171 171),Z2807⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1032,(R Z4051 u100 100),Z1032,Z1032⟩,Z1630,Z2377⟩,⟨⟨Z480,Z3470,Z480,Z480⟩,⟨Z1191,Z4128,Z1191,Z1191⟩,(R (R Z1823 u44 44) u164 164),Z2488⟩,⟨⟨(R u6 Z651 6),Z3907,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1384,Z2017,Z2707⟩,⟨⟨(R u1 Z811 1),Z3979,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1509,Z2261,Z2839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2855,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z828 65),Z3984,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1514,(R Z2271 u100 100)⟩,⟨⟨(R u71 Z309 71),Z3200,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1041,Z4057,Z1041,Z1041⟩,Z1636,Z2382⟩,⟨⟨Z490,Z3495,Z490,Z490⟩,⟨(R Z1212 u84 84),Z4135,(R Z1212 u84 84),(R Z1212 u84 84)⟩,Z1863,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z668 70),Z3912,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1389,Z2028,(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2890,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z898,Z4000,Z898,Z898⟩,Z1534,Z2311⟩,⟨⟨(R u1 Z370 1),Z3310,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1077 6),(R Z4075 u91 91),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1679 65),Z2410⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3587,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨(R u121 Z1252 121),Z4162,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1901 u69 69),(R u114 Z2579 114)⟩,⟨⟨(R u7 Z706 7),Z3930,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1426 u84 84) u91 91),(R u57 Z2080 57),Z2756⟩⟩,⟨⟨⟨Z161,Z2910,Z161,Z161⟩,⟨(R (R Z949 u84 84) u91 91),(R Z4020 u100 100),(R (R Z949 u84 84) u91 91),(R (R Z949 u84 84) u91 91)⟩,Z1563,Z2339⟩,⟨⟨Z425,Z3359,Z425,Z425⟩,⟨(R u7 Z1118 7),Z4094,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1747,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z579,Z3696,Z579,Z579⟩,Z1297,(R u70 Z1946 70),Z2623⟩,⟨⟨Z751,Z3948,Z751,Z751⟩,Z1468,(R (R Z2166 u105 105) u122 122),Z2787⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3097,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z975 u148 148),(R Z4038 u84 84),(R Z975 u148 148),(R Z975 u148 148)⟩,Z1618,Z2362⟩,⟨⟨Z460,Z3418,Z460,Z460⟩,⟨Z1163,Z4114,Z1163,Z1163⟩,(R Z1795 u100 100),Z2475⟩,⟨⟨(R Z627 u69 69),Z3868,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z1993 71),Z2664⟩,⟨⟨Z787,Z3964,Z787,Z787⟩,Z1491,(R (R Z2217 u105 105) u123 123),(R u63 Z2815 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z837 65),Z3988,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1519,Z2276⟩,⟨⟨(R u71 Z313 71),(R (R Z3207 u122 122) u125 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1051 u69 69),Z4061,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1640,Z2386⟩,⟨⟨Z501,Z3517,Z501,Z501⟩,⟨(R u57 Z1220 57),Z4141,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1874 u5 5),(R u121 (R u114 Z2522 114) 121)⟩,⟨⟨(R u70 Z676 70),(R Z3916 u100 100),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1393,Z2045,Z2733⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2895,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z903,Z4006,Z903,Z903⟩,Z1540,(R Z2326 u125 125)⟩,⟨⟨(R u1 Z379 1),(R Z3314 u127 127),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1091 70),Z4080,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1693,Z2419⟩,⟨⟨Z554,Z3633,Z554,Z554⟩,Z1269,(R u6 Z1915 6),(R (R u114 Z2588 114) u122 122)⟩,⟨⟨(R u71 Z721 71),Z3934,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1450 u61 61) u157 157),Z2122,Z2767⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u57 Z2928 57),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z956,Z4024,Z956,Z956⟩,(R (R Z1585 u91 91) u127 127),Z2343⟩,⟨⟨Z437,Z3376,Z437,Z437⟩,⟨(R Z1132 u151 151),Z4099,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1752,Z2462⟩,⟨⟨Z599,Z3756,Z599,Z599⟩,Z1306,(R u70 Z1951 70),(R Z2641 u123 123)⟩,⟨⟨Z760,Z3952,Z760,Z760⟩,(R Z1478 u125 125),Z2170,(R u114 Z2792 114)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3101 u122 122) u123 123),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1008,(R Z4043 u84 84),Z1008,Z1008⟩,Z1622,Z2367⟩,⟨⟨Z469,Z3425,Z469,Z469⟩,⟨Z1172,Z4119,Z1172,Z1172⟩,Z1802,Z2480⟩,⟨⟨(R u6 Z638 6),Z3900,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1377,(R u71 Z2000 71),(R u114 Z2674 114)⟩,⟨⟨Z792,Z3970,Z792,Z792⟩,Z1496,(R (R Z2222 u105 105) u123 123),(R u63 Z2821 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z2880 u64 64) u184 184),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z856,(R Z3992 u100 100),Z856,Z856⟩,Z1525,Z2294⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3302,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1057,(R Z4066 u91 91),Z1057,Z1057⟩,(R u1 Z1650 1),(R u63 Z2392 63)⟩,⟨⟨(R Z521 u91 91),Z3524,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u57 Z1229 57),Z4145,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1883,(R u121 Z2529 121)⟩,⟨⟨Z686,Z3920,Z686,Z686⟩,Z1400,(R Z2062 u100 100),Z2745⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2901,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z913,Z4010,Z913,Z913⟩,Z1545,Z2330⟩,⟨⟨(R u65 Z399 65),Z3319,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1099 70),Z4085,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1716 u50 50),(R Z2432 u127 127)⟩,⟨⟨Z563,Z3644,Z563,Z563⟩,Z1283,(R u6 Z1923 6),(R (R u114 Z2593 114) u122 122)⟩,⟨⟨(R u71 Z729 71),Z3940,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1454 u61 61) u157 157),(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z2779 u50 50)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3052,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z960,Z4029,Z960,Z960⟩,(R (R Z1609 u64 64) u160 160),Z2351⟩,⟨⟨Z446,Z3384,Z446,Z446⟩,⟨(R u71 Z1146 71),(R Z4104 u100 100),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1763,Z2466⟩,⟨⟨Z610,Z3810,Z610,Z610⟩,(R Z1317 u122 122),(R u7 Z1965 7),(R Z2646 u123 123)⟩,⟨⟨Z771,(R Z3956 u100 100),Z771,Z771⟩,Z1482,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u114 Z2797 114)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3178,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1022,(R Z4048 u91 91),Z1022,Z1022⟩,Z1626,Z2372⟩,⟨⟨Z474,Z3445,Z474,Z474⟩,⟨Z1181,Z4124,Z1181,Z1181⟩,(R (R Z1820 u44 44) u164 164),Z2485⟩,⟨⟨(R u6 Z647 6),Z3904,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1381,Z2005,(R (R Z2698 u84 84) u100 100)⟩,⟨⟨(R u1 Z804 1),Z3974,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1502,Z2255,Z2835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z2885 u64 64) u184 184),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u114 Z878 114),Z3996,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1530,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3306,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1069 6),(R Z4071 u91 91),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1659 1),(R u63 Z2399 63)⟩,⟨⟨Z527,Z3560,Z527,Z527⟩,⟨(R u57 Z1235 57),Z4156,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1890,(R u114 Z2570 114)⟩,⟨⟨(R u7 Z697 7),Z3924,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1420,(R u57 Z2072 57),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2906,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z937,Z4016,Z937,Z937⟩,(R u63 Z1550 63),Z2334⟩,⟨⟨(R u65 Z411 65),Z3325,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1105,(R Z4090 u100 100),Z1105,Z1105⟩,(R u114 Z1727 114),Z2437⟩,⟨⟨Z575,Z3670,Z575,Z575⟩,(R (R Z1293 u58 58) u154 154),(R u70 Z1938 70),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z739,Z3944,Z739,Z739⟩,Z1460,Z2156,Z2783⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z966,(R Z4034 u84 84),Z966,Z966⟩,(R (R Z1613 u64 64) u160 160),Z2358⟩,⟨⟨Z453,Z3412,Z453,Z453⟩,⟨(R u71 Z1153 71),(R Z4109 u100 100),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1784,Z2470⟩,⟨⟨Z618,Z3817,Z618,Z618⟩,(R Z1321 u122 122),(R u7 Z1978 7),Z2654⟩,⟨⟨Z778,Z3960,Z778,Z778⟩,Z1486,Z2201,(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R (R Z3182 u61 61) u64 64) u190 190),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1034,Z4052,Z1034,Z1034⟩,Z1632,Z2378⟩,⟨⟨Z481,Z3472,Z481,Z481⟩,⟨Z1193,Z4129,Z1193,Z1193⟩,(R (R Z1824 u44 44) u164 164),(R u57 Z2499 57)⟩,⟨⟨(R u6 Z653 6),Z3908,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1385,Z2019,Z2710⟩,⟨⟨(R Z814 u145 145),Z3980,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1510,Z2262,Z2844⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z2856 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z830 65),(R Z3985 u91 91),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1516,(R Z2273 u100 100)⟩,⟨⟨(R u71 Z310 71),Z3204,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1043,Z4058,Z1043,Z1043⟩,Z1637,Z2383⟩,⟨⟨Z493,Z3498,Z493,Z493⟩,⟨(R Z1214 u84 84),Z4136,(R Z1214 u84 84),(R Z1214 u84 84)⟩,Z1864,(R Z2511 u50 50)⟩,⟨⟨(R u70 Z670 70),Z3913,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1390,Z2033,(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2891,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z899,Z4003,Z899,Z899⟩,Z1535,Z2317⟩,⟨⟨(R u1 Z373 1),(R Z3311 u127 127),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1079 u150 150),Z4077,(R Z1079 u150 150),(R Z1079 u150 150)⟩,(R u65 Z1682 65),Z2412⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3602,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨(R u121 Z1260 121),Z4163,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1905,(R u114 Z2580 114)⟩,⟨⟨(R u71 Z714 71),Z3931,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1428,(R u57 Z2081 57),Z2757⟩⟩,⟨⟨⟨Z163,Z2911,Z163,Z163⟩,⟨Z952,Z4021,Z952,Z952⟩,(R (R Z1582 u91 91) u127 127),Z2340⟩,⟨⟨Z431,Z3372,Z431,Z431⟩,⟨(R u7 Z1122 7),Z4096,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1748,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z580,Z3746,Z580,Z580⟩,Z1298,(R u70 Z1947 70),Z2626⟩,⟨⟨Z752,(R Z3949 u91 91),Z752,Z752⟩,Z1471,(R (R Z2167 u105 105) u122 122),Z2788⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3098,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z976 u148 148),(R Z4039 u84 84),(R Z976 u148 148),(R Z976 u148 148)⟩,Z1619,Z2363⟩,⟨⟨Z463,Z3420,Z463,Z463⟩,⟨Z1164,Z4115,Z1164,Z1164⟩,(R Z1796 u100 100),Z2476⟩,⟨⟨(R Z628 u69 69),Z3895,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1348 u59 59) u155 155),(R u71 Z1994 71),Z2665⟩,⟨⟨Z789,Z3967,Z789,Z789⟩,Z1492,(R (R Z2219 u105 105) u123 123),(R u63 Z2817 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2863,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z840,Z3989,Z840,Z840⟩,Z1520,Z2280⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z3209 u122 122) u125 125),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1053 u69 69),(R Z4063 u91 91),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1644 1),Z2387⟩,⟨⟨Z504,Z3519,Z504,Z504⟩,⟨(R u57 Z1223 57),Z4142,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1875 u5 5),(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨(R u70 Z677 70),Z3917,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1394,Z2051,Z2736⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2896,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z905,Z4007,Z905,Z905⟩,(R u63 Z1541 63),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u1 Z385 1),(R Z3315 u127 127),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1093 70),Z4081,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1695,Z2421⟩,⟨⟨Z556,Z3635,Z556,Z556⟩,Z1272,(R u6 Z1918 6),(R (R u114 Z2589 114) u122 122)⟩,⟨⟨(R u71 Z723 71),Z3935,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1451 u61 61) u157 157),Z2124,Z2768⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z957,Z4026,Z957,Z957⟩,(R (R Z1586 u91 91) u127 127),Z2345⟩,⟨⟨Z440,Z3378,Z440,Z440⟩,⟨(R u71 Z1139 71),Z4100,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1754,Z2463⟩,⟨⟨(R Z601 u5 5),Z3765,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1307,Z1952,(R Z2642 u123 123)⟩,⟨⟨Z761,Z3953,Z761,Z761⟩,(R Z1479 u125 125),Z2183,Z2793⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3102 u122 122) u123 123),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1013,(R Z4044 u84 84),Z1013,Z1013⟩,Z1623,Z2368⟩,⟨⟨Z471,Z3427,Z471,Z471⟩,⟨Z1174,Z4120,Z1174,Z1174⟩,Z1803,Z2482⟩,⟨⟨(R u6 Z641 6),Z3901,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1378,(R u71 Z2002 71),(R u114 Z2675 114)⟩,⟨⟨(R u1 Z795 1),Z3971,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1497,Z2250,(R u63 Z2823 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z2881 u64 64) u184 184),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z868 u50 50),Z3993,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1526,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3303,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1063 6),(R Z4067 u91 91),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1653 1),(R u63 Z2394 63)⟩,⟨⟨(R Z524 u91 91),Z3546,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u57 Z1231 57),Z4153,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1884,(R u121 Z2531 121)⟩,⟨⟨(R u7 Z688 7),Z3921,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1413,(R Z2063 u100 100),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2902,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z916,Z4011,Z916,Z916⟩,Z1546,Z2331⟩,⟨⟨(R u65 Z402 65),Z3320,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1100 70),Z4086,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1718 u50 50),(R Z2433 u127 127)⟩,⟨⟨Z565,Z3645,Z565,Z565⟩,Z1286,(R u6 Z1924 6),Z2594⟩,⟨⟨(R u71 Z730 71),Z3941,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1455,(R (R Z2142 u58 58) u170 170),(R u114 Z2780 114)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z962,Z4030,Z962,Z962⟩,(R (R Z1610 u64 64) u160 160),Z2354⟩,⟨⟨Z448,Z3385,Z448,Z448⟩,⟨(R u71 Z1148 71),(R Z4105 u100 100),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1768,Z2467⟩,⟨⟨Z612,Z3811,Z612,Z612⟩,(R Z1318 u122 122),(R u7 Z1967 7),Z2647⟩,⟨⟨Z772,Z3957,Z772,Z772⟩,Z1483,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2803⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1025 u5 5),Z4049,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1628,Z2374⟩,⟨⟨Z477,Z3446,Z477,Z477⟩,⟨Z1184,Z4126,Z1184,Z1184⟩,(R (R Z1821 u44 44) u164 164),Z2486⟩,⟨⟨(R u6 Z648 6),(R Z3905 u84 84),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1382,Z2011,Z2700⟩,⟨⟨(R u1 Z806 1),Z3975,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1506,Z2256,Z2836⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2886,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u114 Z880 114),Z3997,(R u114 Z880 114),(R u114 Z880 114)⟩,Z1531,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3307,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1071 6),(R Z4072 u91 91),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1670 65),(R u63 Z2401 63)⟩,⟨⟨Z528,Z3582,Z528,Z528⟩,⟨Z1237,Z4158,Z1237,Z1237⟩,Z1892,(R u114 Z2571 114)⟩,⟨⟨(R u7 Z700 7),Z3927,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1422 u84 84) u91 91),(R u57 Z2074 57),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2907,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z945 u84 84) u91 91),(R Z4017 u91 91),(R (R Z945 u84 84) u91 91),(R (R Z945 u84 84) u91 91)⟩,(R u63 Z1552 63),Z2335⟩,⟨⟨(R Z417 u105 105),Z3327,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1110,Z4091,Z1110,Z1110⟩,(R u114 Z1736 114),Z2439⟩,⟨⟨Z576,Z3689,Z576,Z576⟩,(R (R Z1294 u58 58) u154 154),(R u70 Z1940 70),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z745,(R Z3945 u84 84),Z745,Z745⟩,Z1462,Z2158,(R u114 Z2784 114)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z968,(R Z4035 u84 84),Z968,Z968⟩,Z1614,Z2359⟩,⟨⟨Z454,Z3413,Z454,Z454⟩,⟨(R u71 Z1155 71),(R Z4110 u100 100),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1786,Z2471⟩,⟨⟨Z619,Z3823,Z619,Z619⟩,(R (R Z1344 u59 59) u155 155),(R Z1979 u167 167),Z2655⟩,⟨⟨Z781,Z3961,Z781,Z781⟩,Z1487,Z2203,(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1035,Z4053,Z1035,Z1035⟩,Z1633,Z2379⟩,⟨⟨Z484,Z3488,Z484,Z484⟩,⟨Z1198,Z4130,Z1198,Z1198⟩,(R (R Z1825 u44 44) u164 164),(R u57 Z2502 57)⟩,⟨⟨(R u70 Z661 70),(R Z3909 u91 91),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1386,Z2022,Z2719⟩,⟨⟨(R u65 Z821 65),(R Z3981 u84 84),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1511,Z2265,Z2845⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474025 ok2474025)
