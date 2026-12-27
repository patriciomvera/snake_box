import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2438909 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3408231) (lf 286739) (lf 286739)) (lf 1053944579064422562) (lf 180325276237832) (lf 68727060930637)) (node (node (lf 5838659603) (lf 131952670539816) (lf 5838659603) (lf 5838659603)) (lf 3557187603) (lf 5839167571) (lf 9372022478413690945710)) (node (node (lf 6375612447) (lf 136355548954736) (lf 6375612447) (lf 6375612447)) (lf 11584834533905444192282) (lf 16980353181) (lf 140754603065566)) (node (lf 1026919682362613922) (lf 17248542897) (lf 1612349146650951718) (lf 3162411))) (node (node (node (lf 13691617436) (lf 3408241) (lf 13691617436) (lf 13691617436)) (lf 15906250925) (lf 6241755211) (lf 132507057823949)) (node (node (lf 101715094462613) (lf 117660227125306) (lf 101715094462613) (lf 101715094462613)) (lf 11363446580124630417428) (lf 119311307415701) (lf 8892402629997261095088)) (node (lf 14966841503) (lf 33539064504365) (lf 1144036915261587614) (lf 3162371)) (node (lf 95668787273890) (lf 1597507) (lf 132506789404901) (lf 3506487))) (node (node (node (lf 12013707411) (lf 3219847) (lf 12013707411) (lf 12013707411)) (lf 11879702699) (lf 15906480325) (lf 62129856897103)) (node (node (lf 10671595675) (lf 138552693194836) (lf 10671595675) (lf 10671595675)) (lf 1396146674166186006) (lf 122609976533143) (lf 141303956185305)) (node (lf 11476967587) (lf 139100906021037) (lf 15504007363) (lf 3195149)) (node (lf 128105521160359) (lf 6778691653) (lf 61030211084331) (lf 3195211))) (node (node (node (lf 117108525670547) (lf 116558433779736) (lf 117108525670547) (lf 117108525670547)) (lf 1369155862660481064) (lf 16040730831) (lf 132507192058063)) (node (node (lf 6241361941) (lf 2080894) (lf 6241361941) (lf 6241361941)) (lf 16711622837) (lf 14832722075) (lf 139104127525053)) (node (lf 55528894308389) (lf 8523341871) (lf 130307497681061) (lf 3490073)) (node (lf 58827831894059) (lf 6912925767) (lf 1071986469458493610) (lf 3539287)))) (node (node (node (node (lf 1597603) (lf 3539303) (lf 1597603) (lf 1597603)) (lf 7315234859) (lf 113813212455107) (lf 110016382146554406048989228)) (node (node (lf 118207768879251) (lf 102266661453876) (lf 118207768879251) (lf 118207768879251)) (lf 3959840787) (lf 5839151123) (lf 1657386792661942320)) (node (node (lf 4228112407) (lf 139654620758136) (lf 4228112407) (lf 4228112407)) (lf 103916399648923) (lf 1826911) (lf 140203706269886)) (node (lf 2751782947) (lf 17248526521) (lf 128108608643239) (lf 3178801))) (node (node (node (lf 1695903) (lf 3359091) (lf 1695903) (lf 1695903)) (lf 8707709976289488486564) (lf 7315529805) (lf 139104127590605)) (node (node (lf 88520954912905) (lf 128655343566906) (lf 88520954912905) (lf 88520954912905)) (lf 99517816152213) (lf 118761551593620) (lf 811091)) (node (lf 10805829785) (lf 68723570860061) (lf 6778806339) (lf 3227907)) (node (lf 1384489) (lf 13356277955) (lf 132506789404841) (lf 3440955))) (node (node (node (lf 801725406134829203) (lf 3441021) (lf 801725406134829203) (lf 801725406134829203)) (lf 11745452199) (lf 5436465227) (lf 69826438324327)) (node (node (lf 102815008776339) (lf 126458199326806) (lf 102815008776339) (lf 102815008776339)) (lf 3825639465) (lf 118761685827734) (lf 140754200363224)) (node (lf 12013854883) (lf 16980091061) (lf 8634112179769926238370) (lf 3326221)) (node (lf 128105521160357) (lf 125908377182403) (lf 13355938164705535475754) (lf 3162451))) (node (node (node (lf 117110136316053) (lf 128653061865496) (lf 117110136316053) (lf 117110136316053)) (lf 11879702697) (lf 14966972615) (lf 140203773485287)) (node (node (lf 12684861595) (lf 136354743648356) (lf 12684861595) (lf 12684861595)) (lf 12416524441) (lf 122060556288154) (lf 139104060407996)) (node (lf 95119098552483) (lf 12819325087) (lf 128108474179749) (lf 3244315)) (node (lf 102816082665643) (lf 127007486173379) (lf 62129722712165) (lf 3211615)))) (node (node (node (node (lf 145138219417609) (lf 3178861) (lf 145138219417609) (lf 145138219417609)) (lf 7315234853) (lf 15772262603) (lf 132507057873101)) (node (node (lf 117657945956498) (lf 125356405981236) (lf 117657945956498) (lf 117657945956498)) (lf 12550824099) (lf 46734814781461) (lf 141303419363505)) (node (lf 10805829783) (lf 105015911211163) (lf 1576329145188204574) (lf 141304358969585)) (node (lf 6912548903) (lf 17248493729) (lf 131407143526567) (lf 3391797))) (node (node (node (lf 1543675923) (lf 3252619) (lf 1543675923) (lf 1543675923)) (lf 4228259887) (lf 14027432139) (lf 8855504637150434525356)) (node (node (lf 6789122479188201341064) (lf 139650460008506) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 828761849185206420) (lf 47834326425623) (lf 1859763)) (node (lf 2885984291) (lf 11658900734477227884572) (lf 6913024035) (lf 3416479)) (node (lf 10920724719606218145828) (lf 15235342531) (lf 136904835899561) (lf 3309885))) (node (node (node (lf 29139004497941) (lf 3383707) (lf 29139004497941) (lf 29139004497941)) (lf 16040452263) (lf 5302214727) (lf 69826438291535)) (node (node (lf 837756402579759250) (lf 138552827412566) (lf 837756402579759250) (lf 837756402579759250)) (lf 8120639529) (lf 136903762043033) (lf 1153058409375531192)) (node (lf 8338730055520019054755) (lf 139100905971869) (lf 1603340847750594628) (lf 3260687)) (node (lf 6789194545579406164104) (lf 125358554259650) (lf 131407546245323) (lf 3424597))) (node (node (node (lf 954862087519248530) (lf 139648178307096) (lf 954862087519248530) (lf 954862087519248530)) (lf 132503030833321) (lf 1712209) (lf 140203773485231)) (node (node (lf 14832378013) (lf 131956831289446) (lf 14832378013) (lf 14832378013)) (lf 1116994424494424216) (lf 68725718556749) (lf 210015244632158)) (node (lf 125905692565667) (lf 140200551866543) (lf 1044961022799544484) (lf 3359011)) (node (lf 129205167038635) (lf 126457663250626) (lf 68726792478821) (lf 3514795)))) (node (node (node (node (lf 147339658756124) (lf 3162479) (lf 147339658756124) (lf 147339658756124)) (lf 12684992683) (lf 15772246211) (lf 130307900350637)) (node (node (lf 10330428896601853558792) (lf 136351522422836) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 29140480991253) (lf 1531270608053633044) (lf 141303419314385)) (node (lf 12819095707) (lf 855787295844155546) (lf 17114587343) (lf 17249050873)) (node (lf 96218610196643) (lf 1153025970829459616) (lf 8781695141208057757862) (lf 3359031))) (node (node (node (lf 5570224147) (lf 3449251) (lf 5570224147) (lf 5570224147)) (lf 7449468971) (lf 14027432133) (lf 1957999)) (node (node (lf 7969822190145161576584) (lf 126458065109076) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3422871575) (lf 1540282755446259734) (lf 25233924152)) (node (lf 6644097059) (lf 16980091067) (lf 15772459235) (lf 3547567)) (node (lf 92919941079177) (lf 46734412128323) (lf 1117020816129425576) (lf 3375433))) (node (node (node (lf 86321931657363) (lf 3539327) (lf 86321931657363) (lf 86321931657363)) (lf 62125695688745) (lf 7449862223) (lf 140203907735787)) (node (node (lf 4093878299) (lf 1917034) (lf 4093878299) (lf 4093878299)) (lf 66524279119897) (lf 136354006220952) (lf 208915598770236)) (node (lf 55528088969251) (lf 4228341791) (lf 130307766132963) (lf 3227925)) (node (lf 8560118009301034123400) (lf 5839052867) (lf 131407411765419) (lf 3408215))) (node (node (node (lf 2080579607) (lf 117659019165736) (lf 2080579607) (lf 2080579607)) (lf 1466419) (lf 132505178595533) (lf 9372026984762366017710)) (node (node (lf 8117414157133615939732) (lf 131957099724906) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064487979) (lf 14832804045) (lf 141304358887647)) (node (lf 125906229469349) (lf 17248542909) (lf 56631493189671) (lf 3227943)) (node (lf 129205167022243) (lf 5436399685) (lf 68726792478765) (lf 3457381))))) (node (node (node (node (node (lf 141841429446674) (lf 3424615) (lf 141841429446674) (lf 141841429446674)) (lf 1417261) (lf 180325276221448) (lf 68727060930605)) (node (node (lf 5838725143) (lf 136350717116456) (lf 5838725143) (lf 5838725143)) (lf 483379) (lf 5704933443) (lf 1974385)) (node (node (lf 2080595991) (lf 138554572243056) (lf 2080595991) (lf 2080595991)) (lf 105016045559987) (lf 139103053717709) (lf 140754603065534)) (node (lf 1026919682631049378) (lf 17248542881) (lf 13208364209366475784230) (lf 3195179))) (node (node (node (lf 385055) (lf 3441009) (lf 385055) (lf 385055)) (lf 12684992677) (lf 7315497035) (lf 132507057823917)) (node (node (lf 119307280507029) (lf 1523770) (lf 119307280507029) (lf 119307280507029)) (lf 11363464594523139899412) (lf 121510330671253) (lf 9445818464107209818288)) (node (lf 8191210140627843104918) (lf 33539064504349) (lf 1859683) (lf 3187075)) (node (lf 126455112851618) (lf 5033730115) (lf 136904835916005) (lf 3522871))) (node (node (node (lf 10403111059) (lf 3375485) (lf 10403111059) (lf 10403111059)) (lf 11879702695) (lf 15906611405) (lf 62129856897071)) (node (node (lf 102814874558611) (lf 139652204838996) (lf 102814874558611) (lf 102814874558611)) (lf 1396149973103722518) (lf 122060287959238) (lf 141303956185273)) (node (lf 12013838499) (lf 139100906021021) (lf 15504007331) (lf 3244301)) (node (lf 128104447402121) (lf 55531042086981) (lf 59930565173291) (lf 3244363))) (node (node (node (lf 117110136283283) (lf 1245208) (lf 117110136283283) (lf 117110136283283)) (lf 97318524526761) (lf 13893198023) (lf 132507192058031)) (node (node (lf 6241624093) (lf 126459138850916) (lf 6241624093) (lf 6241624093)) (lf 101716973658265) (lf 14966939803) (lf 140754468831452)) (node (lf 55528894341157) (lf 8523341855) (lf 125909316706469) (lf 3522841)) (node (lf 58827831861283) (lf 56630687883331) (lf 1062978719843958954) (lf 3277149)))) (node (node (node (node (lf 13020446866) (lf 3359083) (lf 13020446866) (lf 13020446866)) (lf 3288703013) (lf 13893214411) (lf 110016824881924623630434348)) (node (node (lf 118208171548823) (lf 116560312827956) (lf 118208171548823) (lf 118208171548823)) (lf 12550840499) (lf 12470386349580669698066) (lf 1657386792527724592)) (node (node (lf 6375596055) (lf 139654889193596) (lf 6375596055) (lf 6375596055)) (lf 103916399583387) (lf 69825364418639) (lf 141304359002361)) (node (lf 56627600613411) (lf 17248526513) (lf 131407277777095) (lf 3211569))) (node (node (node (lf 1695919) (lf 3391859) (lf 1695919) (lf 1695919)) (lf 1433647) (lf 6241755205) (lf 139104127590573)) (node (node (lf 119307817394325) (lf 131953878499386) (lf 119307817394325) (lf 119307817394325)) (lf 103915996881045) (lf 120960574849172) (lf 811059)) (node (lf 10805813401) (lf 68723570810925) (lf 6778806307) (lf 3285391)) (node (lf 26940786663461) (lf 13624713411) (lf 136904835915945) (lf 3522875))) (node (node (node (lf 1220629) (lf 3473789) (lf 1220629) (lf 1220629)) (lf 12819226795) (lf 5436465223) (lf 61030076833871)) (node (node (lf 10671579283) (lf 128657222615126) (lf 10671579283) (lf 10671579283)) (lf 3825639449) (lf 122060220711062) (lf 140754200363192)) (node (lf 15235080355) (lf 16980091053) (lf 1876069) (lf 3162383)) (node (lf 128104447385737) (lf 125908377247941) (lf 13355929156955920744490) (lf 3342675))) (node (node (node (lf 117110136348821) (lf 131951596797976) (lf 117110136348821) (lf 117110136348821)) (lf 132503030849705) (lf 16040714439) (lf 131407411994831)) (node (node (lf 14832345243) (lf 138553766936676) (lf 14832345243) (lf 14832345243)) (lf 16711622825) (lf 14765605018) (lf 1153060608667254972)) (node (lf 99517145063587) (lf 17114325179) (lf 130307497435301) (lf 3277083)) (node (lf 129204361732267) (lf 127008023044291) (lf 68727060930667) (lf 3277151)))) (node (node (node (node (lf 1245321) (lf 3244397) (lf 1245321) (lf 1245321)) (lf 7315365933) (lf 13893198019) (lf 132507057873069)) (node (node (lf 117658348609682) (lf 126455917625396) (lf 117658348609682) (lf 117658348609682)) (lf 12550824083) (lf 51132995510293) (lf 141303419347177)) (node (lf 12819112095) (lf 102816351084699) (lf 14967038159) (lf 17249067257)) (node (lf 6912532515) (lf 17248428193) (lf 131407143297191) (lf 3424565))) (node (node (node (lf 1812111379) (lf 3375481) (lf 1812111379) (lf 1812111379)) (lf 7449485359) (lf 13758980293) (lf 9298240007368015970476)) (node (node (lf 7969714099905612644488) (lf 117661971955796) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846776247694688404) (lf 1540282755446358086) (lf 1851570)) (node (lf 3422855203) (lf 12685107381) (lf 7181459523) (lf 3449251)) (node (lf 10920724719606218145800) (lf 15235375299) (lf 136905372803241) (lf 3277119))) (node (node (node (lf 46732801155093) (lf 3408255) (lf 46732801155093) (lf 46732801155093)) (lf 16040583343) (lf 7449731147) (lf 69826438291503)) (node (node (lf 1286173) (lf 139652339056726) (lf 1286173) (lf 1286173)) (lf 8120639513) (lf 136903762026649) (lf 2072701)) (node (lf 1351717) (lf 9298010295745849426076) (lf 1603340847750594596) (lf 3293455)) (node (lf 8560118009301034123428) (lf 1026937276964839618) (lf 131407546245291) (lf 3473749))) (node (node (node (lf 954862087519273109) (lf 98967321215016) (lf 954862087519273109) (lf 954862087519273109)) (lf 16174686381) (lf 7583965263) (lf 140203773452495)) (node (node (lf 12684861589) (lf 136354877866086) (lf 12684861589) (lf 12684861589)) (lf 1531963) (lf 68725718556701) (lf 210015244632126)) (node (lf 125906229436579) (lf 140200551866527) (lf 1062975421309026468) (lf 3178789)) (node (lf 102816082649251) (lf 126458200121538) (lf 59930565189709) (lf 3375461)))) (node (node (node (node (lf 1417373) (lf 3285391) (lf 1417373) (lf 1417373)) (lf 15906218155) (lf 1053955576194228418) (lf 139104127639757)) (node (node (lf 10330428900450345598984) (lf 138550545711156) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 33538661720085) (lf 1531274456545656852) (lf 141303419314353)) (node (lf 14966579355) (lf 846779546229620890) (lf 17114587295) (lf 17249050865)) (node (lf 127004935774371) (lf 1153025970829394080) (lf 1044962122311188646) (lf 3408183))) (node (node (node (lf 5570256915) (lf 3473785) (lf 5570256915) (lf 5570256915)) (lf 4228243495) (lf 14832771277) (lf 62129856929895)) (node (node (lf 7969822190145161560200) (lf 128657088397396) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4228177943) (lf 122610110881991) (lf 25233924152)) (node (lf 6644129827) (lf 103916399665325) (lf 15369789635) (lf 3383707)) (node (lf 128104447402149) (lf 55531042021443) (lf 1117024664621465768) (lf 3457353))) (node (node (node (lf 99516071190675) (lf 92369177608216) (lf 99516071190675) (lf 99516071190675)) (lf 62125695672361) (lf 14027448523) (lf 132507192090831)) (node (node (lf 6241361947) (lf 1966192) (lf 6241361947) (lf 6241361947)) (lf 66524279021593) (lf 136354006204568) (lf 208915598639164)) (node (lf 55528894275619) (lf 8523341883) (lf 128108474425541) (lf 3277077)) (node (lf 8560118009301034107016) (lf 6912794691) (lf 129207851638955) (lf 3424599))) (node (node (node (lf 47830836387863) (lf 1376296) (lf 47830836387863) (lf 47830836387863)) (lf 434227) (lf 14027440332) (lf 8855513644349823500462)) (node (node (lf 1302559) (lf 136355146301546) (lf 1302559) (lf 1302559)) (lf 11584834534455804051498) (lf 16980353237) (lf 141304358887615)) (node (lf 125906229502117) (lf 12819308721) (lf 1612349146651181126) (lf 3408169)) (node (lf 837765199746654370) (lf 5436383241) (lf 68727060930661) (lf 3506533))))) (node (node (node (node (node (lf 1335443) (lf 3457383) (lf 1335443) (lf 1335443)) (lf 3020251173) (lf 1663051) (lf 68726792429645)) (node (node (lf 10256777031044749778962) (lf 138549740404776) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 417827) (lf 5704933395) (lf 1657386792662171728)) (node (node (lf 4228112411) (lf 139654083887216) (lf 4228112411) (lf 4228112411)) (lf 105016045559963) (lf 139103053717661) (lf 140754602934462)) (node (lf 1026919682631073957) (lf 12685090993) (lf 131407277777123) (lf 3244331))) (node (node (node (lf 148439304618014) (lf 3457393) (lf 148439304618014) (lf 148439304618014)) (lf 15906218149) (lf 5436448837) (lf 139104396091597)) (node (node (lf 119307280507017) (lf 125356808634426) (lf 119307280507017) (lf 119307280507017)) (lf 11363464596172608667668) (lf 120960776315076) (lf 9445818464106941382832)) (node (lf 158331889238044) (lf 68723570860085) (lf 6913040483) (lf 3195139)) (node (lf 126455515512999) (lf 5570601027) (lf 128108608659625) (lf 3359035))) (node (node (node (lf 12013723795) (lf 3391869) (lf 12013723795) (lf 12013723795)) (lf 12819243183) (lf 8707854109071898132676) (lf 69826572574799)) (node (node (lf 10537361555) (lf 1753174) (lf 10537361555) (lf 10537361555)) (lf 1396149972701069334) (lf 999917878962077846) (lf 141303956054201)) (node (lf 15235063971) (lf 12685058221) (lf 15772442819) (lf 3260685)) (node (lf 97318121808009) (lf 117111747289283) (lf 61030076801067) (lf 3178833))) (node (node (node (lf 99516339658901) (lf 125354526933016) (lf 99516339658901) (lf 99516339658901)) (lf 11879702701) (lf 14966972619) (lf 140203907735759)) (node (node (lf 10805813403) (lf 128658162139236) (lf 10805813403) (lf 10805813403)) (lf 136901614280873) (lf 14899970250) (lf 140754468831420)) (node (lf 10773132750418941878306) (lf 11732696719070832476190) (lf 130307766132933) (lf 3162395)) (node (lf 10994520702001000833058) (lf 56630687948871) (lf 1071985919098699946) (lf 3342685)))) (node (node (node (node (lf 1122313) (lf 3391851) (lf 1122313) (lf 1122313)) (lf 4094042157) (lf 13758980291) (lf 132507057873125)) (node (node (lf 118208171532435) (lf 117659824472116) (lf 118208171532435) (lf 118208171532435)) (lf 12148170915) (lf 1744981) (lf 141303419363561)) (node (lf 6375858207) (lf 105015911276715) (lf 69825364418591) (lf 141304359002353)) (node (lf 3154452519) (lf 17248526497) (lf 131407277777063) (lf 3309873))) (node (node (node (lf 13825851550) (lf 3424627) (lf 13825851550) (lf 13825851550)) (lf 3288719403) (lf 7315497029) (lf 9298240007368016167116)) (node (node (lf 119307280490633) (lf 136351925076026) (lf 119307280490633) (lf 119307280490633)) (lf 846777897163571364) (lf 1761367) (lf 679987)) (node (lf 88521290514584) (lf 68723570810909) (lf 7181492323) (lf 3326211)) (node (lf 26940786663433) (lf 15235326147) (lf 136905372803301) (lf 3178813))) (node (node (node (lf 29138736029715) (lf 3539325) (lf 29138736029715) (lf 29138736029715)) (lf 16040452267) (lf 6376005711) (lf 69826438324303)) (node (node (lf 12550660251) (lf 131955757547606) (lf 12550660251) (lf 12550660251)) (lf 8120639541) (lf 136903762043093) (lf 140754200232120)) (node (lf 12013887651) (lf 16980091037) (lf 59930162520101) (lf 3211535)) (node (lf 128105521225897) (lf 116561924366530) (lf 13355938164155175485482) (lf 3375445))) (node (node (node (lf 810733705035423890) (lf 136349643374616) (lf 810733705035423890) (lf 810733705035423890)) (lf 16174686383) (lf 16040845519) (lf 131407411994799)) (node (node (lf 10805813397) (lf 139653278580836) (lf 10805813397) (lf 10805813397)) (lf 16711622809) (lf 14899822746) (lf 2089087)) (node (lf 125905424130211) (lf 17114325167) (lf 1062977070778040516) (lf 3211553)) (node (lf 102815948431523) (lf 127008023109831) (lf 62129722712141) (lf 3318163)))) (node (node (node (node (lf 1376393) (lf 3309933) (lf 1376393) (lf 1376393)) (lf 11879686315) (lf 129206509461699) (lf 139104127639781)) (node (node (lf 1253401) (lf 128654940913716) (lf 1253401) (lf 1253401)) (lf 837768498751226002) (lf 1531274456545771588) (lf 132507057856689)) (node (lf 14966595743) (lf 855787295844221098) (lf 17114587351) (lf 17249067249)) (node (lf 6912598055) (lf 855787295642878112) (lf 1071984270166999238) (lf 3473717))) (node (node (node (lf 5570207763) (lf 3408249) (lf 5570207763) (lf 5570207763)) (lf 3154468903) (lf 14832738507) (lf 9298226494919463764140)) (node (node (lf 7969822190145161576596) (lf 1736788) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 846777897163456660) (lf 1540282755446358038) (lf 2039929)) (node (lf 6644080675) (lf 12685107373) (lf 7181459491) (lf 3482023)) (node (lf 10920724719606218129416) (lf 1017924579749298371) (lf 1117024664621465828) (lf 3350935))) (node (node (node (lf 46732801187861) (lf 3441023) (lf 46732801187861) (lf 46732801187861)) (lf 8781505959783715651750) (lf 6375989319) (lf 110620845065368920025317422)) (node (node (lf 2214830107) (lf 1867876) (lf 2214830107) (lf 2214830107)) (lf 31339638497305) (lf 136354006221012) (lf 68726792364093)) (node (lf 24741763391523) (lf 1564735) (lf 1603336999258325028) (lf 3326223)) (node (lf 8560081976655523119240) (lf 125358554316997) (lf 130307900137643) (lf 3490133))) (node (node (node (lf 1237015) (lf 102265856147496) (lf 1237015) (lf 1237015)) (lf 16174686377) (lf 7583965261) (lf 140203773452463)) (node (node (lf 14832345237) (lf 138553901154406) (lf 14832345237) (lf 14832345237)) (lf 34638710399027) (lf 1567303803253391388) (lf 210015244501054)) (node (lf 99517413531813) (lf 1144019321196232862) (lf 1062977070777794724) (lf 3227941)) (node (lf 129204361715875) (lf 126458200178887) (lf 59930565189677) (lf 3391845)))) (node (node (node (node (lf 1679517) (lf 3309935) (lf 1679517) (lf 1679517)) (lf 11879686309) (lf 1679437) (lf 139104127639725)) (node (node (lf 10330428900450345582600) (lf 139650057355316) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 11363464596172608782372) (lf 121510599237829) (lf 9445818464107210014928)) (node (lf 12819095703) (lf 855786745484361882) (lf 140202699579599) (lf 17249018097)) (node (lf 127005338443943) (lf 1153025970560958624) (lf 1071984270166769830) (lf 3424567))) (node (node (node (lf 10134659219) (lf 3506553) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 15906513101) (lf 69826572574827)) (node (node (lf 1269787) (lf 131955623329876) (lf 1269787) (lf 1269787)) (lf 1396149973103820838) (lf 122610110881943) (lf 25233924152)) (node (lf 87650737709102135901454371) (lf 103916399665309) (lf 15369789603) (lf 3178761)) (node (lf 97318121824393) (lf 5704884293) (lf 1117024664621449384) (lf 3490121))) (node (node (node (lf 117108257235091) (lf 98966247473176) (lf 117108257235091) (lf 117108257235091)) (lf 1369121227842879528) (lf 14027448519) (lf 132507192090799)) (node (node (lf 4093911069) (lf 2031736) (lf 4093911069) (lf 4093911069)) (lf 12416622761) (lf 14967087307) (lf 141304224653533)) (node (lf 29140078370853) (lf 69823216705583) (lf 128108474425509) (lf 3227927)) (node (lf 1400875) (lf 5839118407) (lf 1071986469458690250) (lf 3473751))) (node (node (node (lf 5838675991) (lf 125355600674856) (lf 5838675991) (lf 5838675991)) (lf 3959857203) (lf 16107839694) (lf 9372026984762365821102)) (node (node (lf 2214846491) (lf 138554169589866) (lf 2214846491) (lf 2214846491)) (lf 11584834534455804051482) (lf 14832803997) (lf 141304358756543)) (node (lf 810742502202319010) (lf 17248542905) (lf 1612349146651181094) (lf 3457321)) (node (lf 1053937981860438178) (lf 180325276237892) (lf 62129722662989) (lf 3539301))))) (node (node (node (node (node (lf 1597587) (lf 3506535) (lf 1597587) (lf 1597587)) (lf 4094009387) (lf 1486230763086635074) (lf 68726792429613)) (node (node (lf 87421443301523) (lf 139649252048936) (lf 87421443301523) (lf 87421443301523)) (lf 417811) (lf 5839151171) (lf 1657386792662171696)) (node (node (lf 6375596059) (lf 138555109113976) (lf 6375596059) (lf 6375596059)) (lf 103916399648939) (lf 1135028616360984732) (lf 1153061708313116862)) (node (lf 1368103) (lf 12685090977) (lf 128108608643271) (lf 3309867))) (node (node (node (lf 1433759) (lf 3482023) (lf 1433759) (lf 1433759)) (lf 15906349229) (lf 6241787981) (lf 139104396091565)) (node (node (lf 119309428007063) (lf 126456320278586) (lf 119309428007063) (lf 119309428007063)) (lf 103915996995749) (lf 120960776315028) (lf 9445818463007429755056)) (node (lf 10805829789) (lf 68723570860077) (lf 7181475939) (lf 3219847)) (node (lf 126455515504802) (lf 6644342851) (lf 136905372803303) (lf 3391803))) (node (node (node (lf 12013756563) (lf 3416479) (lf 12013756563) (lf 12013756563)) (lf 16040468655) (lf 1695823) (lf 69826572574767)) (node (node (lf 12550643867) (lf 125358687682646) (lf 12550643867) (lf 12550643867)) (lf 1515577) (lf 122060287959190) (lf 136904835801273)) (node (lf 11476983971) (lf 12685058205) (lf 15772442787) (lf 3293453)) (node (lf 128104984289445) (lf 125907840311491) (lf 13355938164705535475786) (lf 3342673))) (node (node (node (lf 117108525703317) (lf 126454038577176) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849709) (lf 16040714443) (lf 140203907735727)) (node (node (lf 10537361557) (lf 131956697071716) (lf 10537361557) (lf 10537361557)) (lf 136901614280857) (lf 14899970202) (lf 140754468700348)) (node (lf 10773348923201055662114) (lf 12819325103) (lf 130307766132901) (lf 3195163)) (node (lf 10994736874783114616866) (lf 118211393151171) (lf 1941613) (lf 3162463)))) (node (node (node (node (lf 2751668233) (lf 3441003) (lf 2751668233) (lf 2751668233)) (lf 4094009381) (lf 129206375243971) (lf 139104396091627)) (node (node (lf 86871620378770) (lf 1474612) (lf 86871620378770) (lf 86871620378770)) (lf 12148170899) (lf 51132995624981) (lf 132507192074417)) (node (lf 10805829787) (lf 105015911276699) (lf 1576312102153994270) (lf 17249067261)) (node (lf 56628003282983) (lf 17248493745) (lf 128108608413863) (lf 3375413))) (node (node (node (lf 1204243) (lf 3473779) (lf 1204243) (lf 1204243)) (lf 3288719399) (lf 7315628109) (lf 9298240007368016167084)) (node (node (lf 119309428007061) (lf 138550948364346) (lf 119309428007061) (lf 119309428007061)) (lf 846777897163571348) (lf 52232641470487) (lf 203416228479026)) (node (lf 1335331) (lf 11658617006051033448476) (lf 6913024067) (lf 3350935)) (node (lf 26940786647049) (lf 13624729795) (lf 132506789388457) (lf 3277117))) (node (node (node (lf 46732801122323) (lf 3359103) (lf 46732801122323) (lf 46732801122323)) (lf 12819226791) (lf 7449747535) (lf 69826438324271)) (node (node (lf 12550627475) (lf 136353804124246) (lf 12550627475) (lf 12550627475)) (lf 3825541145) (lf 119311441764505) (lf 136904768684216)) (node (lf 15235113123) (lf 139100905971885) (lf 55531981545509) (lf 3244303)) (node (lf 128104984289417) (lf 125358017388738) (lf 131407546245347) (lf 3391829))) (node (node (node (lf 954848893111279762) (lf 138548666662936) (lf 954848893111279762) (lf 954848893111279762)) (lf 11879686313) (lf 8781650092566125297862) (lf 140203773485263)) (node (node (lf 12684894365) (lf 128658296356966) (lf 12684894365) (lf 12684894365)) (lf 136901614182553) (lf 1810525) (lf 69826438225983)) (node (lf 99517413499043) (lf 17114325151) (lf 1062977070778040484) (lf 3277089)) (node (lf 129204227498147) (lf 117661570228418) (lf 62129722712109) (lf 3342687)))) (node (node (node (node (lf 368669) (lf 3342701) (lf 368669) (lf 368669)) (lf 11611234469) (lf 15772278987) (lf 130307900350669)) (node (node (lf 10330428900450345598996) (lf 131953475846196) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1482805) (lf 1531274456545771540) (lf 141303419347121)) (node (lf 10671579287) (lf 855787295844221082) (lf 14967038111) (lf 141304224751857)) (node (lf 10847144907794660253730) (lf 1153025970829459632) (lf 1071984270166999206) (lf 3522869))) (node (node (node (lf 1812127763) (lf 3424633) (lf 1812127763) (lf 1812127763)) (lf 4228243499) (lf 15906480331) (lf 9298240007367613317292)) (node (node (lf 7969822186296669536392) (lf 125358553464916) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4228325415) (lf 1540278906820018198) (lf 3080313)) (node (lf 2886000675) (lf 12685107357) (lf 15504023779) (lf 3514795)) (node (lf 97318121824421) (lf 1613893) (lf 1080992019110461608) (lf 3547567))) (node (node (node (lf 10182981046451145187346) (lf 3473791) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 1450033) (lf 7449731143) (lf 132507192090855)) (node (node (lf 1946378261) (lf 1884262) (lf 1946378261) (lf 1946378261)) (lf 66524279119913) (lf 119311374647448) (lf 208915598770268)) (node (lf 29139809902627) (lf 4228341807) (lf 1603340847750348836) (lf 3178773)) (node (lf 8560118005452542083208) (lf 1630279) (lf 131407411962027) (lf 3359063))) (node (node (node (lf 1677910035) (lf 116559507521576) (lf 1677910035) (lf 1677910035)) (lf 1080961229026328744) (lf 1513271052884099148) (lf 9372026984762366017742)) (node (node (lf 14832607389) (lf 139653412798566) (lf 14832607389) (lf 14832607389)) (lf 34638710399019) (lf 1567320846287601692) (lf 1720444884026638398)) (node (lf 125905692598437) (lf 12819341497) (lf 1892455) (lf 3309861)) (node (lf 129205167055019) (lf 1035945575865442498) (lf 68726792478797) (lf 3424613)))) (node (node (node (node (lf 1679533) (lf 3375473) (lf 1679533) (lf 1679533)) (lf 12685025453) (lf 5436448843) (lf 139104396091621)) (node (node (lf 88520954929301) (lf 116560715481146) (lf 88520954929301) (lf 88520954929301)) (lf 11363464596172608782356) (lf 121510599237781) (lf 9445818464107210014896)) (node (lf 14966579351) (lf 1548349) (lf 140202699579551) (lf 1157564759124410608)) (node (lf 127005338427555) (lf 1153024871049330848) (lf 1071983720075411622) (lf 3473719))) (node (node (node (lf 10403094675) (lf 3187075) (lf 10403094675) (lf 10403094675)) (lf 7449600047) (lf 14832738501) (lf 69826572574823)) (node (node (lf 1270031589472165906) (lf 136353669906516) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 1396149973103820822) (lf 119311441649815) (lf 25233924152)) (node (lf 11208532131) (lf 139100906021045) (lf 15772475619) (lf 3178765)) (node (lf 128104984289447) (lf 6778626117) (lf 1925227) (lf 3162443))) (node (node (node (lf 99516339626131) (lf 102264782405656) (lf 99516339626131) (lf 99516339626131)) (lf 1369155862660497452) (lf 14966989007) (lf 140203907735783)) (node (node (lf 4093878293) (lf 2064508) (lf 4093878293) (lf 4093878293)) (lf 12416622745) (lf 14967087259) (lf 141304224522429)) (node (lf 55528357437477) (lf 69823216705567) (lf 130307497681093) (lf 3408153)) (node (lf 58827831877675) (lf 6912860231) (lf 1071986469458690218) (lf 3490135))) (node (node (node (lf 47830836371475) (lf 128654135607336) (lf 47830836371475) (lf 47830836371475)) (lf 3557187619) (lf 16107839692) (lf 9372026984762097385646)) (node (node (lf 4228128799) (lf 139653681234026) (lf 4228128799) (lf 4228128799)) (lf 11584825526706189451290) (lf 16980353229) (lf 140203773386943)) (node (lf 1026915284316102818) (lf 12819243169) (lf 1612345298024710182) (lf 3522857)) (node (lf 1053944578930204834) (lf 180324605132808) (lf 62129722662957) (lf 3359079))))))
set_option maxRecDepth 524288 in
private def p2438909 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2be638686e495ef1c3437142a593620a9257ac005000e15243594af38c9215ea399c8490e661fdc2a94af18e7620a456b4aef92322b6a576c1910af906ae0d58686923324643fb4aeb87c215fa574c6490af92b9e1df855095cb121c3904ae3832215fa570c483090a24ea56fc935057d2b7629385f30786154256dc5f10db12b6638b86e295af0a0c3574ad5857a26e43ce4ad38a4e2b462f485508e4b21043924945928a0092567c07d096d2b3603e82c08b9b09ec15f44238b9a172421184069597014414f4a0d80a62832497c92f0ffd2b2628484e68e7f1cfc00c4ac7859a1aea48dcabd0db520de48d8836958b014c24b4ac387821542391c2d90d751c86391872095830f842594abf92361f4239bc83d0e6e125a55eca2110912aee2a8891b0fed2ae62f58ab78dae2a0e5418844903b009432a87530fda20723dfc83f0f7d2ad61d5843307a52ace38d89ff9566277431289fe95671b9c3728505144d2ac636d8843109f1cec4278922955f011404749dd869a2772556c43d087215b2555c663033e165a53cc3ed14f12aa621f83cc954f00241f58aa58b2a166c33181a0954710fc1e94aa18cc61a9254dca970c5218ac54d4a9f8a6e15c254eca970c4e189454dca8f00422a661a686e6952f1b8c372834b151d2a5616a800f01392a4e46984cd11852a4627684e50996010c28080d0951f14044a84a8d88ce116c3524a8b86920aba544c4cf0991264e3318992950f25cc35b4a8584de076a3e7c4990f9e2a0e3988a81906a1ada53fc6f514fb215453dca230d6d1eee41387ba93a3274435b473587fe1eec39a883b0d6d29e6330859494ef179c2b64a75830e167a539c9db106929c6111802094df0b9c3664a6d85ce1b2a535c6d714d327344214a6789a21b3a4c4c6591311299642887f2937726ec25947db90721f6a3ebc8510fad298e4d687f28f671d4440d87b294c314b452fc3e10af5297629c86b294b713ec3744a2f889a28ba4f4c2dd13d11f9e41f87e694b30a2c4aa4a5785160ccc156475585ba09d41ca472f804a1cbc3aa472b8ea21cac3f5850e94ab0c9417e4a538d62177a528c0cf09d9293e1d483f0949b14242654a4b84f60a82524c33f0dd1291e067831c948b1884010477f86921b9a39cc7390efd290e32886f094831bd451fc9cd0fe51f4e3e989aa947b0d241564a278c4a289a4e0c9190f25201e4e08806947718fc51cc5250af528de292863f0af928d633987009467093c0164a318b4e1b22517c44f0de128b63d6833094570b843664791908e1e42514c9c30de11fd642387f4944f189c0104a25907a1d863f88760937326e437945838c92160a511c733106d1d9641f876494431ccc41b86b8943f1bd422c86f2943b0a2c18b476790821d9a50dc5fb1351286620c84ea942f12cc22b86f0942b19143784a13855615ca508c83b100a15f2507c3cb0041283624084988efb1cd43be4a0b8a26282620b84ec940f18ac0104a058b56280e17586ca9403197c38149ff8a061b8a4fec83513f7211c42249f9899a1b3a4fbc4cd0d9927d626689f38b461b3a4f8c2e10d9527be1b5892493db1cc440049eb8a2e132a4f4c275073d279e4d8829c93cb106427647978e721e5a4f1c2eb04ea07624f0c7cf0e62277e41a86ba93bb0d2c01047d58d7a20d4423879105411cde39b87d48ff31c6436647d389321fe441387d293b7211c3e749d985ca1b3a3cac95d0f29275e16e817903a5275631f89d38d7e274637989cf90662736428884e939726b441949c9906e20e441149c78a2a132a4e1c9c3109d1de64188778938b0bec3d2c73b0f49270e39d88330d791d3638786e28e4f0094393874c93830ffc3dec7370f7926fe41d86be937b185437247278e4e1d9c05f49bb8fb626e641c8854936f0b844dac71d0d9526ce1f083fe93631af44b8c9710f2126be13e8325053926b642887fe93570f042aa49a98a4a154a4d3c3cb0942269615989a3868e0d14010497f886a25fa4d0c4cd098d267e2b8856f0882188c010499d8ae215bc22083cc933711ac4c549998cea11ac016499783f217924cac5270bd217224c9c6610059264632b85e4931f149c2f885c6931b210c405c8511015262e129802c93131c443804987886e086c01049858c76235a4c1c43709d5260625a807d10c525fe21b86e292fb0c24273497b83d20c624bcc5430d6525de29e86b292eb1994386870092e71fd44b8c847106925be35c88dc92db020c040896692d7218c029888e92d31e7c402c8271009259e0c98195123f247c001496582a615ca4b1c3730a3e1c224b0c3170242139a4afc0cf09cd257639a87f892b701f415f495983220af24abc4430bb9255629f86b292a715cc2b685b102f924e600181631271254627f8020929f0d0c495494d8522252e149800a9293177c2f28227128f10dc01049458e9a250e00c87418e4e1d024a0c63b0af91c863908002927f151420c85e2927b015449dc00312730064390883f0e7d24de35e82bd126b20cc499c8510f3124c63858700925f1cec496c8330d6d24ae30e861b004124a620b89278a321392492c28b06660c5a491c35b0de5248620983b4923f009439288410e9924763a6802492371b5c48cc7331091245e4148851106524561d683ab0bb9244e0cd859a92230f24254490f80d212a2486c0e70041) (ReplayFast.packedGroup 6 0x15143594c4b823e024a624c5410b2926164c288d8988f0a3435981450559311615782b5051a05fa621c5eb0bf62392620c0d109d530fe29c83c9083212ac2ee87cb09d6185c4864c3d849200b261dc5450a8e002a61cc4a901ea129240dc4f9103530de10a85de954f0eac1e288308fe3001414787f090a32d3436b85fb1121211e19285fb105621064e086d8907f007406848398f5615fc258c4b1058120c62ee87cb0c6d20be2ef882d8ae61f260a087c8905705844d7481b89ba13f43e580208fe3018c3f6c2b1055e088c0bf47df88320ed23e5c5dd043617923e4c21702f91f060af89a88f6b150455340198f6a0062001c7b5000500963f680248e8b206c3a2472d90361cb2394c8310e511dd641887748ebb20c43ae475990621d623dbc8410f811e0e4208782891720fc2454781907e1e02357c8390d5d1eae423882a8f4f211c3d3413d90a204f23b8c7b70f551d8e3db87628ea71fc43ef46af905a1aba3a8c82f0d5d122e3e4848a8e931f2c245413d8ee204f2012c75300491d163a8802480331d2400c47438e860062396c7450031000e39680028e531ca400149978a8e265a1b2c63f06c91cce2fd873294c714945314af5808e2bd254ec71b15392eb62928bac981714e46054c358c7629822c1c52d0b0530ce2d88a029557150c55549918a7e26425eac21717a930c638c8bd8985f0b8452b4bc785ba2f1a5cbc433172d30b620b85e298570d544e84c298112136a613c4170bb93096236845f0d49308e34f84610d4d30861fc8684983f105c2724c1d882e14fc33585dc9837105c2374c198596256a422c8450d75305e1b086f2982b05dc0ed4c138baa13aa3c9c8390f2530460bb856e901b211c4064c0f836e165a606c0e50731302e30b85dd086615b2422c8451069302608d8316980f1844309802084170834105829c980b24ac3724c0383e20c523a5c74b0049300610d81fc97ff0f845de4bfd8c7214243834bfb847e08f415e4bf98a7e167a5fbc051065a0a7a5fac0e1053d1cae395802497e7050418a474780321fb43a34bf18d5215425f7ca7b10452fb62f586d897d7136c263443d8d3e10f43524be9822a0e7258ec27b00fa0b2c1608b1d09712f9e14586b297cb0e5c1cc822108862f8e078802097c329a45a84bdf8b621b3a5eec3eb16591c9639280028e83097400c87410f15294e529831497b708c411782bc97b30ce43724bd785261aca5eac14103052f4e0a4814706292f4653486d8908b211c42286d8979f085c18a47b38cd21c22320c1930a6215f21b2c6410c8600943d98364979b10dc3194bcb8c921bc25e4c1f906292f1e0bc8a56978b14543844bc3821e03940964bc189de2d425decbbd0af52efe2d886ca96830c7c36c47ff96821ffa5dec6a9096d291634386d913f620824a4c31d062a03a44a4462f8c462912316c62d003e18ba5ddc28306b60bf25dcc01d003618c25dbc4fb0dce2ed627384e5044e03a44bf8020962b0f8435b8b1509712ece1b1850d0de926e63558b810de5200e4dc880297630fbc22e846b0d412ebe28285030041112e22584b2975b1ae44e5857e975710f423d4ba98b662c1a415c82b0d5d2e9e0b6856e974b199c1b88702974713342534ba188761a8a5ccc2c902c22e645324b9f823a132a5cec5250a4e23ba5cdc0e909d51d2e41f874a97331e5414e4b978756106a531c57b14c6154258cc6af163212ca5cac36b0e11206641f8818972709f414e4b918be21b5a5c7c5fb17151f4641c87d0971b0c4c3594b8b87822afe55f84948e671ccc36b47f790721fda5c0cb8110ad2e2638986cc970f1c745184a3b8e3a28aa2edc5db09d91cee2fd873b14752e16296864915d92e0e03182ae95bf09ec1668ade8f471edc3d14b81900a15ea5bfc07509952df62ed831c96f7011c0684b79800e0fac04784ca96ef18e42ef4b7585d20e525b9c3550de52dc6386865f0e012dbe259857b0fbb20143ee4b6d852a1aca5b5cb230de12da60cd859696cf0a2c52e4b65962a1afa413c1430ae52096413882494e71adc539849496c70a3c3594b618a6e05e42d2857094730f8451c4b5f8bd22bf24ddc63f07c226ec3784b5d963a0afa5adc5a50ad90aee15d85808e9f1d3c0124b5987c212da5abc5a10ad92d56363839c96a718e43514b518bd61b5a57dc007019e2bea4c6c98d0b9120de2778836968f106449f831309d91cc639885e7168d2d3e2f3856e969b0c9436d4b4b8d6e179c41b4b498e622d1e42286d68e771ffc39d88430dad2d1635c85fb106d2d0e4d688429683214440f4b3f8cfe177259eca690db52cee36b8b3994d21bc259bc8370d712cd653e86f0966718ec296857a96230f5c5884b3180c60aca532c16113511e6653287988baf175c18e4b2f8bce1542596c94d0d652cae02982a09653149457649ed83221abc2be89ed10552c9e15e8b2590aa1e7641c879c96472154590c83910051cde39b86bc963f14fc2ee4b1d8fbe1fc43d04ad795ae0af441588470f3520a639d88290d5d2c6e00280070a912c663ec884710552c5e18f86da962b1f5c419414f829e1aca589c48109292c4631c857a961f18f43784b0d89f61392585c07d09692c2654389aa960f0b943654b058902125a581ca870aa52c0635f89730aa52bfe24089178d5e245c35e4afd8a4e154a57dc41b09d9)) (q (ReplayFast.packedGroup 6 0x3441d58433053e00a418f841b092724ac374432384fa0c8a1dcc8df11ba3164190887b05ae22d413e89710b8a32741dc883509de1fd43c887a706b61bcc50f850f063e1c6c46d863d11b233ac46a81610542013c24784930f56155c2958529085e24ea287c27d053e0bf417d804f020e324a1dcc87b05ae22d413e89710b8a327439b8835106624cc38d88db06b61bcc50f86471a221e9c4ed83b9123a1d143b387eb017e143c180848102761eaa675c6150dd10c8e1918bf499a718542b94acb84fa0c8c5654cb785f607742ef497185ae1aec4b88cea8b8b0b5c2e243218642223a5a7c3270db2082417d4abd86be0d7448e47c18c0e1f024e2c283196d24de0c889368e4f10c423d432186422382081c103006e02fa190c32119a621ec1ad82c901af09f419287e511ba271442488430f261e944e6829f05fa1bcc37a8a1f01ae00cc5a781070e4d271613e8325169a1b6421789c509ea036c07082fd053e1e4c3d444f589ea1cb43f147e5957a0c9413e8b4d0db21f94697c0e11a5b26c414f47e5885e13d43f285c50031271613e89c49a57246436c4d298062122425a4d278a7215ca691c64911e534562e181e699ab0f242524ccd8ed602fa2e2c9b119990c86470827d19a60c941ad887b19ba0c8401185c505aa218c64a88c50902143468a86f48b8b09f419285c50dea215442987930fb627ec3d3829f169a0bf4029848f0206218c25a8c951189171613e8325020e143417e88c50f521e4c66a829e8643337443d85c5059209f41928b4f06421bca5a7c27d064a191c32786530472236c46c88d705f614fc2d387a90ee21e4c4268b9310561b640a98b4f11a917162e2887a9a2b215442986af13f61e9c5a686d905f613c427985c3027608243a3878703cd17161648d14802f09f442488430f261abc3d282fd05f604ec2e281e7002e057405f804f0545345613e83251a2a287c190c85510a61e4c4fd87a719d60c845a682fd09e2348c3b2873e9a2b09f419287450e961dac68a8b4d0db213c4279873f138b0c8410489c50f1d345613e884910861e4c3d28d2305f9337643d827d064a237416b8cdd11aa25bc41a883313f61e9c4e686d905f61bcc2f385c103ba18e468a85df11b134962e281e680ab01541514d2384fa33ac14f804f017d348640287508d9b135c3664a178a16285a68fc4570965347616b827d064a20d441989fb0f221e9c5a686d9199a2e4c675829f085e055c027848f0e7e1d0c39488290eca1e0429980bf03ce0bfa1dcc74b07722472669ccd3111d346e44b863f1125346637386e50c562a3a1dcc73f07721c9268bc52b0a521c92669c2f311be334c4bf88b499a72384669887a9a2b14dc29c8d1391ae343e32488d899a709f454d88d502c2343c54b8bb70bce236429385530fe61ff441487970902334c4624d0f91ba0b5c35c8833139a0d6c68786f29a23042c15f4d0f953a2edc686c8db1a1718f446c4d09890612143924d078a7215ba682c53719620fac4ce4d03828e07ea680c48111a508f61e084950d5226aa119c233047a06c21d3c3a70f551cde242804f0e6d0ee624183b9092933fe51187a8991f0afc5fd8c8f010933f64658c9510d133ee05e84e699f314fc2ef4cf78782155a67ac8e70c7a2392679c501153133c624185330d5d33be2a381ef0bbd33b624084b499d709f41918055053d33a600781b299cf00cc05f4cdf8a6e183466f4ce58a7218642b94ce3801e100a670c53719bf16842b74cdd82c226c45c94cdb82c2155a64bc9030c7e23d2649c2390e4d2ed63738bb50dc52ede64984ff0a02325a4bfc4fb0dce1b8c1138bb712fe1854314802101d203cc27584ab173711945cb497f89f61b9c3718227176e2e6c079802112fe13ac01f8c629737089c27d84ab08820f3c01083ab1735336632b859499af18f449148598ee22162669c16119a609f41508cd580a632544314cd3858e0b5436684d110c533462d185ad199f235c31f88da999b0b5c190c27d0641124615086a909221552665c63f1245332624184850e4132562688c94998f1334364484f909e20ca662c6491245330e0c7818b123d33062b8856d044a05f2556caad08f50c86190815d053932fe4028857124532f63df873e997714b45b7c3e116dd32e617686d0996f0d6c15f4cb58a5a19243d588530de132ce23583ee996314dc2d18594995f327446e4cad8a66079a655c3c9076932a635d8ca7906632964e68c58994714dc2b64ca188ba11ea64fc35f06ba251264ec2d70d71326e2d386ca9933134c64a4503992614142818c97925627743724c9585da1b32649c6e30dce32461a6892a991f1d743a74c8d8f56214a645c3c30929322635c8c8785a20b344394c8585060af2641c1eb0bc1320600583b1099125260fc894898ff01ac1a382ae98fb01f425c485b85a60b4442d4c7b822a04b263cc62f00420f2c2b94c77849a09440a84c75833e167a639c1f9180e177a638cc070bb931be015846518db17943e581fa98d711a423283b498d3117c23e4ae98a5a2ba2630cc6111fe17c44764c6791fe241447b8c658c76171a631c11b01a1318647f8c5b11d9317e5ce8c5d8be2154262dc5270aa1310e62188f90be2239a61fc539103630fa62cc35b0de9315e236867f18ab009c2904c538a8e314614686b2989f1a3434985dc989b) (ReplayFast.packedGroup 6 0x12d2119c18f046615f204bc07d012d1b462d986d0938327044d74e238a7e19b46df4e218cd21c0a70fc517098d38761cc83950d361c7a70dc6490de5386639e80109c2f1c4c3654e158e321b2a709c4810f5538462728e0f88da1772706c66f0a321c2207fc0ff02021bd2705c7090d1a1c12704c4ef0dad334e29c8cd29c0f0a1c24287aa9c0b0cfc1594e03899e12a2700c77502cd37fe22a857a9bfb07dc2f24dfb83ee0dc418e47e381060afa27bc72d0fc613da6fcc0bb0222024a6fbc5ab0d9d36ee6dd86f49beb06446c54b1d83220f8458e4df38c7a26526f8c1a10b3d1936326874a9bdf0d8c15f810b0de937b63028cdb1bd710ac36b4d3d865634f26f4c3631bcf01e415f4de5877e109c1fe47af86621cb43d74de389e21b5a6f0c2b106ee0aca229c45307470e8c2034ddf8f460b026eec6bd106624cc160432f8e5a1ebc1974ddb87e2132a6ecc51b09c9375e0c882d114221ae26eac8291259374e1b587049ba30ccc18a49ed8c7614b44f64dcf848e09da6e6c0e301be2c126e5c2e918f537260ce8dc784d209526e2c3251089370e54186d89b830d845fd86f29b7f07dc2ef4dbd89f612aa6ddca1f0e552c0616b81610a4e2c026dcc50709c936de0b08b0096a7048408d83188f3f0474058447199921dcc0b241b38a4a0644642879b0f3e1fd43be87bb100a15440d984030afa179c12b847116a536d6294852b0e412106420829e9b67139c6d8c0bd177536be1b58cc38e261c1203dc57f00f6330a49dc3c3077624ea6d6c829108536ae3358c6c9b5311942754da782c62bf26d2c6190c2e00826d1c1910a5e0b0404087289b430b9c6cfc069055d367600e801b0c69366e25b87dd0afd36661f183e5123d365e1a78351004129c637286e30ade03dc5384d9586820d0c5d7802108821b8a6c9c4410041364606384ea9b1f1fdc2a84d8d80fa21c26c5c8010af9362618b82190639361e13d852514ca06443f989ad126615f416082bd02120d924e4c68513921ae211ac235026e07926c2ca1d0636092c6004cd982f215ba51bc42709e924e6355829c8ea31d442a847ff82f21ec630c8617055a0ac407980208e77056c49c43f98a7e336213fc32b0c0e1b62117c52b04fe1eaa0d5c5fb0a4a18fc0d586f30ffe0fe42bd8a630e762004590842b0fea27ec41189a90db21a1c071820f0e8e1e343d8825d14ca0d6c19741ab8c7e14942fd885510a6215c3fb8b2113f620944d48551146e06ac36b86d90d0e083c215822f1843038c3a043f98c7e14942fd83f90de2215442b87f7104a30842a8481f899a130a1fcc3f90c7e14942fd88231042207c3fb89fb139a26a42a886d70db21bcc10783bf01c61ffc6c1c9431aed0fe631f85250bf61a14343847507f215443f9895d139a212c37986d70db21ffc6bb80e3041a250a3ffc63f0bf608ec1188a370ffe1a1a6c0c2df14ad35fe28e86730e1135f608b808e9af715046bcc543001535de22a8d75821a24726b9c2bf04760b021ecc48707b212da6b8c04d05020a7a6b7c4a7095203dc50749418a5a2502636c6b118d935b632b85969ad713242348a4e9ad30f2c5ab4d67809634b26b2c2730d45358e098820503cd04d609a816696cb12045b284b49ac317ec3424d5f8ee221326aec3a9079d356e1d7846307dd35662408b0a96bf05845af4d578de22c3c31f88ee9aab2b4c6a9ca3f161d1d464ae87509aa3014c54a4d4f86ba353632386f2940f18a45034d4b87822b4a6a4c63d0de5351e29687aa9a8b0b5c4ef4d438af61aa42594d4186521b6a69fc3271a7b180c36c41ab946e17ec0d589a89a77084436c4d39864e1b6269bc5f90db134d61ad89d49a670644642418b8a62062c2be43218642223a698c4a51a3b0eac68ac433079d33462738caf8fd612aa287c4ef094d0ee61f083fc8643005c470423987b232ba09dc5750ae614dc2dd4107899e129a02ac4fb094d005e19083b90e3a0c841dc871911be0c9443d827d11b60d6c02a88b502761bd450f86f30472210c3d282fd020e005a11cc63d11b218fc46b853f0c720c9436c85e70bf623542ef8cd10a1d04ee45a832504fa2154429879313f61e9c5a686d905fa0bec5a784f109e6179c2f585fb03ba1cb43a388d911aa1dac3c38539127e178c2088d1102a60a8c027848f017e1abc01180d78276345202ac2c9091a035a00bc27d10861e9417d823905fa21243c980250e8a24743c3876b002e121468480bf02ae0152688c3cd0ae527064e08b4c99bb270414f4b818ca20f7c5c08a42995f121c2594cad84b6180c3434c9d890212ca649cc6309d525c64b884e487730ee446e47e58c1a15b21dcc3b910f60b5c3f288b512de33741af835d1a391f9624682d70fc90ee61dc8855144632bc43d47238ae617163e485e28a1f1f242b743b98772237c43d88dd18b21c8c431850910f60b5c46f827d05e61714267850e8b8b142446f84fb09ce02f443d82d704fa2314286850b0b8a327441a88330f4e24cc1ad892317f60afc15e8301123a020425781890f061c9465687aa8bdb11d42f686848e4714243914b7f8a8e1aca391c09511ba0b5c13e84fb09ce1fac25384ab076e1c8c41d88330f7624cc26c800f07fe0f5c1ad8b7f057d26c600783fe92e3046c27547eb81ce00fc036450f936213ec25284a709ce139402580e7007e))) (q (q (ReplayFast.packedGroup 6 0x3e7619b833500413e6e3748f9986863e5e1a080209f2b1b9c3718343140d3e4e1f08b18903b1bcc50f881c9f23214c3d38bba9f1f07b418a4f8d8e061c141268f8b88da00b27c4c3111eb13e1e32d865d00593e1661d85dd0bc6093432d802c9f07084c1974f81890612144b34f7f89fa13e40104e898a4e3a227bec53b0a7a002a7bdc5190a3600b27bccbaf0c653dde2208443095539960bc8cd90ae211047324f75935a24cc57186ab05813dce0c888d69ee32ccc4b482be9edf089c11282b49edb019416f8c449ed724ac2ef4f6988ce3d9e27689c709ca30260758f12945b00f404747978242302239cc2c9032214940b085550fe61ff44d689330e721e5c75a857f057a0b0411981b1053a0a8422b8109041a037c3a58a2c9ecb1ac42cd8c491ec709440d046f78dee2c8c75a4f6189f213aa7afc5e30bba09340fd40918122048a7adc5dd1eb617827aec65918e217843818f5b8a8e3d6612581fa980b13fc2808d971809394e72986e29eaf1c645db46d185d61c7436847dd87c230d43ee84b898ef05b463b4f558522002a7a9c6750e113c4e08b8f129e8f04847a34f518b42165a7a7c3c107f93d3610784f49e97031c18d4f498c9222527a3c11909cd3d160c8819302c90efe23a83bf07f9182611a87810e7d04e630482bd057e1eac01881390e413d0e33287009e830dbc79fc36d00593cf6046800a9e7704740244f3988b61c9a79bc85312452d761ad828316b93cd61ad82830589021e043800a9e6706ac44b4f318336075a797c3c114c53cb659c8b909e57088c18a4f2987c23c9e3248a6298bb149c62e4f2588320fba791c3c11e430f845314f1f8506222278ec435083536b66d686d69e3722ac45288751b0e229a78cc8a502c221d278bc4ed09ca03ac0684f158036141a789c04301a13c4629285509e1f2ad427684e51e1b03ac21f85069e1734845994f098a3a3c1e33787009e0b19c43814eab84a619ea739c251005929d61418a749b4f06a47394017852e005a204c545081134162d18d0498bf16fc62f46798bea369a33bc677005619e2304c6ab0c1139ce3768320802f1bb400b4409881239ca6dbc2d71b6d2a9e1d68aa69ce3149c7384d698c4235a2637c46d18dd2bce2968af29ca3198c7284c758a8631d2735c5471cd52fe63348bf881af082406b4cab8a7632aa681c2491a0539ee2318eaa9c57157c73d4141828238aa6bec0431af93c0e19c86e69e03142462c4eff8a5a375a77ec35b19093bee14886b29df31c643714ef7972e13925f7cbef0d093bd615486b29de700140364ef1800e0342777c5ad136d3bb619288409dd7014c165829e9dd30b2c5954ee7879212aa772c06909b13b8e2778ab692270fbc4894ee1864a1b6276fc2dd05593b76107820d03613b6e0a481a09db304fc0d04ed79bbe202265cc71d19713b563898c988f2b0b240b08cdb0f2a2e4a769c14102fd3b460188056958f0c9436c884914462b1a767c04b05693b360fc85de97e3276c3fa8bf09b0f17ec6c34ecb8cb21c54764c36b0e053b1e0a486b29d8b17ec36b4ec384f60b02760c8490f3a0b0275fc78f12663212748c5271d213af632986f304763ad260cc27b18313aee64c8a2b00d93ae6003806c9d6f32540474bf197e2125275ac5250af93ace2f8852715b6154c758c31f02a60ab2757c5ff0e7d3ab60ed81d9027e060a755c3af07e12a9e1e48aa6896b1bd408484b49d5334f44a24ea789e61b6a752c4f1077a1252751c48114e53a864b3857e9d3f15b42b981c90b751ee62d186ca80f70f8403d87b89d3b191c60b4d1f88b2347a50bc7d7139a285a74dc17305653a662fd8ab694ef215442987d113f629dc24a4e9780de0aca74ac44d08b21a12749c41909c93a462f48b029d1f0ec41f843f787620fda746c6b712e61552745c0cf06353a262f885529d0f02bc0394e85894a3a0e2558e8180ba136255dc5fb15752afe2f58abe9cff033c2754e7d875a0f3a3ecc7f50fb139ee1d68e329cf32f4c0d04e77830e166a53bc3b714ee1b5a73ac069094d39ce30b83c70bba11ac1da48178b4a205a738c5e90b8d12c635684b09a2b245468a4e6f91622e144544e6d81ea2aa4003806e9cd707e42f14e6585620ab40798e649cd30a2c156833d86760cf40104e67851a14f415882ad0ade15c407984411ccb089c0104e6383ee0c5412985de9a9b08c46a649d98b562762730c6d70db61804194873e80f726b43eb8d43096612e432886a9090e122403d4d43935a1f5c6a14e5f84a60dd4014867c9cbb145c06584e69cb713342524e59888603dc0104e5786821b9272ac6e70dc60d0c5134e5392560d443734e518b52393e0ce859695cf18145734e4d86de1c12725c70f1c9319d41b687029c8f1c4c5024e45851a390e147800a9c830a3c29f828d00160a2c636843707560ebc2ca859f03422d8440bc5a90c6d182670382850e51006600c88170c1138fe35c897315a529d61ad8923057a18e453a4da99b52139a71ec0f300d938ee4648d33114138e64478d7511b938de07b80eb0631361e1648d869c6b24bc61a4e3388820f3a718c0e901a138be10082289c5b29f44914e2b842e07ea714c34901e21b9a713c0ed07353896078812c9aeb0b3413d89e68e7711346ba4197826e065a1ddc3c307761cea2ccc53f0cae166225bc4b708aa) (ReplayFast.packedGroup 6 0x290481c50919886155c847c6d9114a0c944485077a0ee151c83e5077804e00240028ffd01a200741e75035830a002483b90350a7a15a4847802d019a04842748b9708220f32847c291049e07cc0a8508d86e2422e1b9802ca11323f42f48902a10f23b447f90291211421643e88e311ca420e70d8b23170942061908c89115941fe66786f2a0fb094c12585dea0f7221c484889d05ae221c47b89371211413e8278908a0f31fcc4ae89cd10761bd435c8908a0ef00241e6801d086631066209075824204642744c41800a31026d0c0e701a106160148185005636841ba50738b6241c619088a2a0df0c844574ec7864222b26d0cda1030a00a40028519125213946d4840b08c6119c05e80d101ce03a43748ec6a05723ac8158902a0db09f452a502b95a623f23cac3250f293b1e00483b7079e14f42b484a72056418c763906d0d821c02836c3550b761acc13c828d02921c041c0837d03a2003483288df20d341a4835c6b711b941a641a883b0f4e20148338a551142229c61a88a8a0cf224c4468c351129419648088f1119a1cd61f087349d8f3b1c2cf50638e2a1c02815c9c70d66133c5574da1801240ac6d050618a5a15f282fc4811189417645e84811199416e45d852d1171412e483890311fa221447a863b1dfd406e7b9887a9b4306140158029124e0dd24bbc9dd0dd112e64508481113d0c162a888d4834b1ba41bc86e2830b00ac14889771b520c440c2853d0ad216bc2d081a4830b412c6d483050dd225dc148800906aa0edc80d85b30b4e0f3c00f84331cd6249c27285090a2612e40a981851b42416c82a8b9d0fee2c842aa901ca0b7221c47f890b11da234c47b887107c2317c0c8807d059e3dd43f944b989ca144c2d385091cd616cc6d483050dd20bcc1aa8c2f0e3a1ce464c84b90fb2415642a86f48fb31fdc59087d9203912e64698d8d09711f665ce87d8a03b239446388e307c22bca3ecc55518be22540b0887e8973242c46988f707c231843ec84b8a03736a418286e912ee0d541db901d203614242328e6b12e641542d48a7f209d416635b905791f623a462e8906a0ab16e4829c5431df541461be837b0d45367e16f8d9ea09f23ec47488f3120e386c51f8c5e92e7242448586b712e63182823d04d0de5348e5ce9047209a3a3469188faa09b239432488e2a09740dc81a50498d6e23ca823c6f310aa1fdc5118555208b1adc474501992123a344764977852200ac80c8da9062225e44bb853d0ad240fe2d881a492ef0a444bc8da9060a1ba44bb83b72036142428984651cd640fa821c19116d540fe81f88dea0830b947d2503f973a310c79388e11aae21543fb8b210aa223944638c3511c53c9e621890511e223e447388cd20763c9a39cc8eb11ea221444d827b0e7140f646b81ab11a940ee1f088f0973b2e74472852d11c506960d28150a033406481bc53d1df540ae20583cca033002480c902aa06323e444088e712022c0444b502b9b520c14374831112ee0a441aa83b71cd616d42de8543033605440a9902b206240ac81b8c432073155c46a50378fe625744e6883b0d6e23ec6a48908a06b00241e8503386721ba2818c907205f23f474888eaa05b0ab415982e300dd40ae47c88e7120240a62938e8ca04f240c48588fd1aaa23aa812c8c7119a2b4c4654977852225dc80e50239206241c46888f51c6a23f2810c27b126d407e3cd88350d6e21b460c88cea03b146480dc4e50012406620583cea02f10e41e6501585161faa809c20d09e9404614585df0c22301c7a5c33d1e95403e08b80430125403627e8ba28ea3149c3a8500b803a007c1a9500981762f7c00a4ff99ff23ad2803c35706b22472802c17905ba0ad2801c5370992131c2348e8e9e1714b4785500184ea16a40ec4fff869e189c3724e05851638127fecda9172e13aa7fdce450565359e6b384aa9f6300844d18fb09e6305ac7984ff993961af2144c28910513fde72286b29feb1ac41584fcf8a6e066c7e74ff38a6e16542cf85a50341023604684ca9fe314dc2d2816d13393fbe147828d1fa53fb62678e749fd7133c7018069094e10fc5d78d971fd305d415a4e0380d2380a7f3c59f0b3a14dc2de4fe58112132a28fc5370b4a165a28ec51f0a393f8e6bd859e9fc302240244fdf80b6012228ec51d0059357e1928ee11abe0bf27eec32517d93f6e096839c9fb3004c0e84fd7895230e40364fd5883217727e9c3eb00153f46739859a9f9f16942cd4fcd87d6167a7e5c27318f60e6a7e4c46d0242262a7e3c66d0cd600b27e2c7750e853f0e32f87150e0d3f0620c8f5e9f7f0fb40164cfb89de33ea512c0f500dd0b6e16d800f0d7e289404c4fbd88ba0fba7ddc17305613ee600a84d5016d3ede146800a9633120458c4fb5848609da7d9c4430e323ecc1cd839701e20bb4010821b17860c627d9c443044200840758e37062e090414882770c1e07f25f1c2eb072e0e641378be28c9b193c3264cbb8c9232ea7d8c065055d3ebe34d86930451364e5d18e5b01e6364a7d6c4e709ca031c7d5c411004129b62db8a6c98070d046014fa98efe0894221863096d719245b58ae89f4f1c642814fa582d60ab2312c6e70dc618946cb4cb38b2e32cc2cd42f990aa214c40686af05f217227d1c665005907d60fa802c922f14b448b4fa18cea1c0a7cfca070dd1)) (q (ReplayFast.packedGroup 6 0x220c69988f284a744ac8828121222641148828121030a445c7bf84a3087e144c519802d04a644c4899513593460aba899cd5d1cfa0f3c2cf86b3000e00242db829505d605d44d182b4a26344142898121030a445c822802d04a642ac8978f7ea08b4414284912b030a445c27d9044a20b44ac882911b06e944160c2802b172e44148914f479e8e237a897c71d1ac944b689684c5172e0474888512d898a3c4c276512ba24e42be09090aea2532a1c62d5127830a448c892c0070756440a891c185224310fc1e74d15a112345288fc7150cca359288ec02d223700a408c8b9709d9446647489071576240288bc185222b10fc1ea51138a4244460158374a21f1c6464a510d9b2e2db2885c6b7117e2c4c4675105800e440e0d284ec9e8f2e747a350479182234475189069e8f1b5c42488430fee27346308551208d34563fa89fb0dae2b420d2c0eb023203420c2c185034a3454882855b20fa440c1e48f47221643d4005510b89ce0c3c52e5103a1a2048468a81a5220a156c83e90cf2205442631f89d0a20f0cf415951059a2a42a40d28d1d1f9243fa881cf8b21ff178418884ea9a2b3d1c0d28d150ab641f40c290ff20fa43f2880c12121ff31bc01650fd983e00b287dd0cf21f60f3268acd151e8e0dd40d28f471a2a24a40164d15834a094c68a8c82a12723a44848907212623ca652c6b71d1a20cc4528ca511d943ee00f8f5e9907094c6418f5aa1f32c8c70d50f792be20fc27250f5805a119473f50f3a19643c437a885313f61adc7eec8ad11f6241c4808fdd113143c648490510d7143be47f890511ee38d446950ed8c7a434a86ac8b11216221c44e90c105ae3712863c9a316630a3c59850bd90fe23bc46590c710d117062e082fa834b42f40d2855b030a43542d685a30b6242c4284835511c243ae37a90e990aa439e59090cca1cb23f447a8b851109438e26584c309a235f2865c835106627ec4e686f51162432c48550e18a12436286fc5090b4a3b1c64488330642273437a88b0a1ab06140d290bd21b6435265dc4811975437615a909b09d5436e284835521b1329e65386b6a1b3238437a90d790aa288c83550d58ab642c2737c8a71cde21d26afc8ad11f6240444c827d0bd6357a869c835106627ec4e686f31162432e47f89051fba227285ed0bd06da06942ad81852195434627290cf88660eac1e64e3b9c7621e2866c8db11ae2364850887aa19742c4864c5190059431e1f089b0a18b242447d88cf11e6386c1f08b2315e5430e45485eb1155430647f85eb120942fe25c88a11616217a85ec029172e41d2646c52d191a386a85dc88f002e228a85bc321116142c635984e709ca011c41f41a5830a06947fe80cf061e424683c800a936714244d950598a2600b2822c35513670edc82c483f8756002a0d2c1a5107e3d1c0c290b113660dd48228f4706ea00ac29090b71e8e0dd401585210a1209141278e5f06aa0edc8139091094212ec26785b50b7a004c2cf86b11cfa42ec621801f03060742848cf47076e409c38f8375048a093c1aa85b50b7a427437a885510a61fdc4fd90bb217a424484b8153063e07441cf80130152129a85ece75094e28b403190b99fa6132278ccf1911113d267a48892a10f23a447d89071e53233c47985f11e514146166889c936742c441f8f4706aa0edc1ba802b04a6093c12290452156148482886a30e3a42e425084bb099e26cc00986b10b3e16e40e88153210d42e67a390b8a0b325cc37a88550fee288c82c50bb858e415a85cd0b5094d42de5d190b5a1363ff2822c02b1ded310e16e82af05620c7c0a98c43212e21243fb8a230aae4112691c3a907dd26ce1aa83b721561a8c82886c106f20abc58085a9209e1adc41a883b10661fd43dd89cd18c21bcc691815303a2003400984cf11ae19244d988ca96030c8445488a5115e22b443a88890be22c02859c8fd0c9223d2858cffd023242a4857c5191e7d42b647288e3118e1f7443250ab887211ea854cd1d09c9429e0c08228a14b16ac6f8483f907e2ad41e883ad09d6428e18786b2a14306444a05079875a1aca82bd07918c21bd442a8a230d72415a41fc83f156a41d41ba8ab5124e00b258cc3e11631427e71886e8a13b24245438ad391da23fc5698904907f009c55a883f09d538fe4848e3f1139426e01f8da093db12044f6430591ba1adc41a87f5060942665ce88e10dea21543fb830595a2310c1824ad191d623f45688902a12f310c36c50938356240283bca7d20fd3186630890a907f0f441ea8007107d273e21c86a2830b273c0c28f47206b0d9c0164c4182de08a24e7c185206a3d1c01682450496094c83b853d0ad20f2c2ef9093172e3ff42728c41017a03a407286e9139e1b04363839ea04723f447a88d112061f744374b1d91e222044358b1d1199273e519802d049614f40a88253001241a463a828d04f2177c12283552046273c29047dd80fa1f724e7c509099e273c00985af03a20b1c84b8907121623d44ea8902a12f237435b883510661e9c4e686f51162295444e49cfa0f61bd44e79080a0d312ec1f75023848a094c00483550dfa145423d83ef0d4631d48349022a12b23f447a88d11c6a240a834d0691156240444b86b719fe295271fc8ed11fe24141668e3ea10f348c8435093800a129c6d08ffca113310c84488ea9483) (q (ReplayFast.packedGroup 6 0x24d44ad5123a24623a462e88faa2471adc42d8835106627ec3d389cd1266448a4dfc90918c221c44ae82d3137d331645788f5198a23f2891d11721d743ac452511785060d6c5dd89231bde2d3c50f832917f62512875cc5d1151428e45288a91e32149c2aa504f9a3a0f3c21f84e49f1722b41ad904e9e8f058444d4cff89f62a8a37dc26d0d4516265e1839a857f1adc67f82fe84a706141298d1d079e0f4400e843f1ec2376457a80d084a7197c68e83cf07a21c0c384801d003e3d8434d851b0a3203445bd8005005a07fc12a85890d6506160c2843f04a61bec89183ab075a3e2c84182bf079216b42d185b121463d1c00d8c310a0d436686c863f0c7a23ba86cc8f10c9223e27a3c3550042031c27688e10a1243aa15fc25322463e2c84183ad07520eac00486fb030a13bc1aa83b7222e13ec15f908921460d9c0168f47214a1acc23690d8857f094c37d9123030a445c7bf84a3001216cc19a82bf1a160604848c2e1055d0afe0c291171efe094c89182730012001c15f9090a1474524851512384a6448c8a2c55b1659438682c881ea1b30c3c2764d0b851645124d9c5ad079d1bee1298185087e0d5468583ab07523e2c84189b30ad2436454783411a32454c016915508fe1bec1c082290622438427646fba2921bec2375155953a436668589b30792094c7c590830756061421f90d8a2a7092c1228228957f22fc47d8901119e2afc48350d986aa141c06384ed0a12452486c515189da03ac2835119a11244648a7c6b7229b20d44fd86d711bd3e2e1d683ab0bc641f448a831109da04847c5511991d223ec2939118a29715444ae87f5109620843438903172223e28a4c371219126ce68583ad0756094c0c291171efe44ec6859117030a13ec1d683ab04a60d541b589b32147428c276513d859a224289dc1f10bc5446e46189e111a5441e237802c9a17094c0c2913b1efe342c891855b0ad209bc88350218b5e0f3a685c185227613ec89e84a304a610fc277835520420d9c1b491230ad2407c2dd8d0b183a00b2685d11b11ba322441988db139a342c379511b91fe24144848ab91215420e090911aa043061489d913d1efe128c129843f06aa448c2b485a1203e0cd4139822903e241ec81088fb1106420c4795021990e322441989cd0de63d248108e1b11ad4086477902110fd41ee44e827b20f5451e6be84c4a28b0a440c0514391f623cc48088cf120e2d445a18c34a283234444d8c1910dd44f61b58252983714643378c1aa20f0afc35951018a2a130a80fc28b220d1bfe83e81f10bbe178c20b867e861b2a3c181c3411a310afe18683030451094e0c282530ab60afc83e86ff2202407c2d8912da20a41c2880c0092202118288ec1210059407e37f82bf04a6156c83e901f02420dd2879c4dd0bba42be236867ea0ef1274554501f8dfe0afc129855b20fa061427783551552127427d8f7f22220dd408e8113220a41c42d285af04de0fc433f871f098a177c83b8219073e0ba480f89fb215e215451186b721e6241a857d0af20fe22c2857cb4d11bd41de44e907711311bfe15f82530ab6061437f90aea2271c4c51546ff89ba1bfc2ee50f3915a2d3444c50db855a0ad4147806ea15f061415f846104a6156c83e913b09fa0dbc3598b7b141200b26f0c2d1126d1186003841922050afe1298569030a10fc15f8461079242bc86d8de0a1bf1c6454d50db824244742d8850701ea03dc838900985c20ad26f0d0af21b60afa230c2bf02420614129855b2276128c24e90af08c2168c88981210a261acc1f884c9155e0bb464a83832011118685790df030a44ec27d84a304a60afc2848569087e0d5423085bb223e43ca230c3550b5e378423050df84a642bc15f855b06aa3fdc86f50afa15e0afa892c6b7106a20ec4fd8805227e430e87690c30dad44765478375153627741c0824b04510afe0c29125057d2afe2408abea1db2d3444b8b5111293ede42488431446273435b86f31211320e4608ea311a1274e07a80f705650afe1298569030a44ec25182bf13a63edc64190729f6f127427e83551f6e237488883f1225a43b2888c029222143b683b90ee9f6f13ec2518569087e0d542d28de10642420445488af115643b44584de1a18e3edc6f049d3857e061489d84a304a615a421f83550b5e16842d68461218e37840d2828d224d118619088a9114e22b443a88b11112192416b89d2857f061489d849d09fa094c2ad911b08c2447489e84c3057e1acc5bd84ed172e119c3898700857f44740c28f7f09f6128c1298569087e13bc1aa83b70b760db488f88dd0d6e20d441d82bf13f62014006913f20ce41945a68b5111510afe1378835107620cc4fd8805126644fc36d831f045208040a381d1058e0ba4833827b169a0afc450807d10bd419e8338896a27f23f446888f5186a240a88fc9a3200944760c28f7f04a615a42ad86b306da447451a838106f208a40a6820088c3061489d911f2156118434c870087730ee446b511f9efe0db488f911ca27b39ec3598b7b09d944ee5548184a2733b1c1909137913e12e45394c839bc2320c7db513382a2002a898c89f1186005c445512b8e1e2a6a4f0c9e11625449e41f84ec99070a3c6f04253830a094c893812109ba320c8918f8b122944165b18c5300154116024800a9a671e7451186b9115a) (ReplayFast.packedGroup 6 0x2a26129855b005e2a242d2912c951300bc8b982530ab606142dd90fb079638441f8917d0e3e073435991b509ce142429091b9051e01140168a8904d204b41cb80d3058e237435b91b7106a20cc31c89fb0f4e27342ef918303ba22c4485889d064a33328dcc5090e3e391414a916b005a18e41238397058e46dc46e51b581ca2dea8d9d09b020e2f0a0e6ce1d039a0e6a8bece11004e45f433f871f09ce177c3598115029a07ec137839aa363019c253519d899e35f42654e11882e38428c4c265045145b614182d122d944ce0fa91329c1f105c7075173805e094c2ad91730b4a30748c483cb134641c28c9c21f06a546268678971233945ce01782530ad2156c2dd90fb0796462446e850913460c7c35b8835106627ec3d389cd236a129c8c985df03ba086401080d32362460c8288ccd9e3e22c4482890b113a45cc66680331a5946c68d98f1f145246c44588905121645cc0198ccca327142431c8c5708da464c267867f1ce6004c13481d1058e46de51488e0a36b3c7c18f804b01e60d4c10c85df0c7246c48d9c6f120a146c65148d2d1139462627284e7082e45f483250fba19e0f3487d85dd0bc6461c00e8005231200a433f51ad81d22dea8c9c02922fa145c27351338bbe39cc899506581d2464277bcc35114138e627384eb0a322e5a017c253225600ba6ecc2fb1b8f041405f4c3d94be235a506c8b5118a223c5068862956b0bfc17e823703cd00be017851b09ce032c00580c11bb210cc010818504a62ad461e91630bb202f43d985bf0ad2156c2a586b3220a16ec0d48279025e080c1378229063e237435b88350f4e228c17f82fd046e079c3c2877502ce38e261ec51b00523bda55ac51b005237642738433172e19648b14735805a03148bc8020839f1964383402f9b8e464c0e7892904a60f2c2b4855b030a0edc3598279235a46c428a86f91a4645ac2ee85df156a138c0ee85bb001600bc020802d187a129c8bc824109b2008417480d30256074407c800d063e41948d9890711ea1cd446851b391ba1adc41a89fb0f4e228c666cd3f0db21b6c17f82fb085e0d643968ccca36324a438491af8ce200b28d6c7050e0646963388f7a9b8f073c32c81850e2a1c0a0e7c253232606147fe909b094e46940e74c0d81d230320e7d09b0ab61acc6e38b7b008e145428c801b01d2039426c8d23201e46b42dd82e90162073c1ca51ad8b4a38fc6e791ab8df20e6a8d4c5eb1b8946961298ffd0ab606148d251a79076201457151a58d662dec07480e50e2a0e6c3478702a3470f8457151a191b2250446b4e2781e6389a8cfc0c500154676867919ba30e00b28ccc55b0d65465e1cb839b05d22f0a8cacb97194a1464383519384a6156c86783cd09d600748c8cb7b0d65463e7e28164a31b1f3c0708a729f230a0c3d54e3f805a31d40054c43810236621e9c8d311863564438425384a616d41e98c4319fe42a42848253076e46343748ffd063e02f41a48e3f11463e4462c518d988633fc3a6518b85ba0ac28c4c0d103ea11b427451878bba09342f15185924622928c1d1810c7e3164455518198b2229a8bfc5e1005607ea8bec0270cfe458a621c25318860f4c2da517b91562d3444b51798ce207ac2ef51618196002a847c5fb1dc10f4e60e853f07a634741e7904f0bba3d84336811b00592ad63d9853f183a388428d86f917f230f42ef43d38a7e307455183d3156a007c2f1897103ea3d7a815d0890d6e20d43fa89fb2056154484751218cea06742cf4dc78e1232942724c4384a606148b091211b8e0edc1e890a91ffa4084284811b09420f3c00e8b7b188625ca662c1750559310e81390571886331435b4a3f947e43aa865c269072d331641a8cc5219545de770888ea2d30abc0e482b29b8f44841e890a9188214648348f7b079e16d433a819d003e31d40ff8dc6a2c3094c2de515f851a25e2810d0a91ffa457c2534ca588ce2e5a620d0a91ffa129c28d909a84a7455489082531a3a25c242cc06b00c6268c0108c410015094e8b08253076e45a48108275003a007c21983d1209e13ac8b28509017a318c25380051f0e3d7c2f0852303ba340c0fd802b0a42133c0098ca502a6074416e8f1f22ee22b4483890911320d6c62c832510b20bea8bbcf1f0d6e20d441987a7139a45cc8bacc59114545ce458890b113a406619282fe994b406465288ad11d2155451f8c58a2e313248b7c03d001545b61ad8936a2d7151c0fa85dea2c703040659163004145a658f82529ff306447fc516780c2002a8b2c4e522be13aa58fcd1d0b72195c58f516399de002a8b0c2531a3a0f3c00e801f0e2a3d7278fc27b1e3d01567fe805522bf046c84d425384a6455655983d094430b1c5105057915a23a447d89070be2316451f8c5a9f17415c35c9123106a33163fa90ea84a7413c1298509076e34741e783d112e600747b08c6322aa16a47c58cc50d6d45568aa8b0122bb0b7c3f84cc5906a20cc3fa89cd198a43ac37a515ba10e456635b883510661fd44e686f1209a42cc8abcc5f11b145564b99155115a220c436835b059e415a8aac6b710b620d482b87f522a743ac891c35b115d43ae1ad90ea98c323b447f890b18c224645c849bf937e24d489187f312ba273449987a51076212c35b88ad110621b41679116926b22bc48388d110de0a0c1ad86b710b6))))) (q (q (q (ReplayFast.packedGroup 6 0xbc14582db201621b425086c71a3a0ac43598e7f028a002a436d17f094e018c00582db005e2f9c0a28c2e80f723bc434887f00f642f23b1d0ad11cd0b6e017917f18f2128416d8d1d1cfe470c3b147fd85160ccc6cf4763851616e43b1816b00151d8e8c585b885b715a41e5901e81330b6c441890711d2233c47d886d001e149c2f8807d0aa202643b187fc85b71adc41a87f518ba221446882db10dd31768e28c5d10ca21f416d88c6a38b232c43482db10fd31e68bf84a7005e31e403191c380160a2c4bc4c79805e45fc0c28e75094e01ac0318c79238610cc7b08bc30b72471c1998754a3870a2c8e24c79a38e0a2c2ad8569079631e419e91c2a38f16d414583cb238b0cf401091c3862a47060f6800aa37f17ac4e442db80fa0b6a824c907121623d446888fd0d6e14b4824517fa2fe0f428dec9fb212d0c16182852711b12bbe5778c5ea3673af44a251a5900a2e1274bc28b0666360474b517f805e402e2ad8be69df339ac0054cff8bba461c33f402f805e2a8c8058cff1df1402e551802f030a46cc8bf85a70b5634741e7801d003e10fc8d2900b21461b0426986c7072e0e6413b80270259469668e83cf003a10fc12985ab2146128436389790fd940e6877885510a61fdc4fd90971d6240e28bfc02f23662a8c3ee917f1366347400e801f087e428c26684e509d625c46318521000a2bd4015865b234931560158c54a2ff00bc8d98aa30fba34741e7801d003e10fc8bf51af813e0e5281ec8e111be40f4793517fa146133427284eb12e2315c6318521000a45fc57a51a583f61782851d165094d1e563ca90ef236e21543fb90a318b6005c448479591da22c44858905110e1e5444e508586b642125a1cb4316a12c9e78f88a3002e225c449887310ba064431f82cf06b62c9c4914aa3805e1f745519072a1db2bb44394d11a2ca2cfe7fe8b970052426a551d0ed079600bc2b482e1134639141564a2ba30e384459f47dd805e061455187dd0b4634741e783d1003a10fc12991650d66129c2c28a2a954700bc385897f0dc61b9421f8aa3151e088c2ad8d108fbb061401791b30fba469278dcf1b11111e562fd8794a34b34741e7904f003a10fc7b0851b0a324594631802d094e2bd43388a2b8d821c0a3eec02f236606142ad85ad0d661c4c76a87050e06142428d85150a3228ac8d784dd2336408c3ee9077914e46f44554a2b8e2641dc36391a504a6303427547dd8ad20f2c3898a2b030a1c0c38285190a2a146c2848ed50ab616c42d691af09de13748cd88d70fba2c7658e88968fbb1f745a690e7a1ce21223eec88d10ba1f7444a51af894e45948d79194945728ac17089a309420ad28dec8a110be1f7445451a58d821c1438191a5232946ce87683d0a2db208434350ed8ab615a46888aa9219e007486bc6b304a713ac4b88b7a805f00bc12984fb1551094e876825321ae00bc55484a30b4a10fc2b491b2a1db23740c2802f21ae094c2ad8aa9237a168421f84ef0ad245b435b883513f6237c876917b157222a28dec7b30cd2206a8b6d0c722be002a86bd16d005e10fc129856921ae16bc55484a3236741c44d18ffaa1af435c46e516d91ba0614017907704a62aa48968f7f09fa13bc86b85af0d6e20d441d89fb100a46cc31c865922da2c5c8ddc8f511a2298447e516d84e61c541cd839722da3e8c09482f0a3671c546b2870708be42aa7d1c6671f4545b616f8c7b1c15435e01782531552128c21f90d70b7544b68808bc508d60fc286bc4ef223e1adc41a89fb11be431636d9065911e0c94451402f84a600bc374906507962772832c55b219e13ac4b890649513053435941398c72248a017c02f04a62a2409c85a10b5e238485ad0c511ae238485a86492375435603e89c4a1a3242447f88f7110e234c858c52d05a20f8485850c5915a23ec44188f30c9232fc5c250b5915245b443f50b1a34e1af2824c6491396297a65dcfb720921adc47d88bf1976233a7dbc833139a073668986f0827344b4544802f04a6061409c8fb7039a41c42d288dd134e404e80986b6a10311a41f85013a1b220cc4e68abf8de60d6c45149a79162242c860889d20a237120e6c71f0796268c4d381cd23663ff24d3c5690ab6238446e83cb218e3fb442d808f0d7e20cc4e690ef0a122afc4d384c69f6f2384868850921ae43ba510c5eb0d0d04e609c90c5144133c64d18ede944315a42ad88dd091a238467883cb11c2268c7db85090a4243bc2328a209f6f2afc1e590b51349288642a8a2121b933c6840906f236e46e441a883b13f620948094abf851a42c209cd0c5079a10742b483b721aa22b447d8907121222fc4808abf119e3b1c141835b0c7a13cc2408fb712462fb469f885510a60c7c39f87430fa21e746788499009604e416382b4a1ab15a41db90d521a243ee2848a7d21df316487d88a8a1ab242c46188872182340486a82d1108a1f3c722831f00960aca862c5a521de3bdc86251bb8d6e20ec4198805139a248c73751b99156005c44b50138bd62fb45a8863d0d0e1a140718427202546de4548017112944b6544912c9def436435b883b106620144e689231152229c77b88aaa2fb045c26550c5915a0d6c86250efa1de2422680cd01118545ce8c186f0a25b00a45cb8970a1f72c3c4554a8984a6156c0178a890b5e44b2666c66d0059) (ReplayFast.packedGroup 6 0xeac1d683d109d6031c4b883a90132146428a802d04c631e42da9093a24216f263cc07b075602644b88519005a2df685586fa84c70eb41d48569078e00840f4826318f21acc33a85a506123f9c121822885370c7c114426383d215a45be409980f60eac1d683d101320a6c1314305867a0c5214dc3b705360c126a9c8fb11d224046a98c5aa0171c7c8cb429b8b4a402c47088dd191220cc4e6829aa0f30cd4133429b8a12236458788da84cf07a48c44263813201ec1d583ad07a214241db8263212629ec42a91eb2139098e03d83ab075a0f4404c867709d6031c4b8818507920f1c2dd91e1004200b41318f9d1f1d026603d83ab075a0f444b884eb04ce02641d584eb061241e204cc29b0b52168434680c7075a0ea40048185139e0a2c18a8099003e07f4814c2490b3d026614583b700420f5410b81e9055a00b480f82c70a26012c0348098939f0edc34dc8dd0d6e20d43fa88d52052236214dc0c7030a273c185869b06660edc18f91ef1f3a0f1414d469b8d361a3400483c90b5e47840168b35834609524e7c185076e273c59a897305160c540ee89cf173a0edc8ac890711f623cc4748c5f0be219243f9880b0b9145664e783b70a12456259ac9cf0d361a340c283b7166a38440168f8f00420f1414d8972a33722ec47788cb203b1204560429b8a1222d446e901d053642b6166888e85372e7435c8a29106a41347a487f513b615542a8829b21661b5424d501d9a260b34448889b15de22527c7c1e9215a08a2708c3b720392cd62dc89cf8ad20f241e391e1004200b40f48fae84cf01ec1d583ad07a213ac0638971030a2cd42d4826705160ccc1d683151c2209044e74e1180123e3c0fe4267966a01ec1d5897109d6031c1d683d11c2216a40c2826722670c243594267801206041d683a904ce008421c91330cc61a8c8bfc2430b3d44ce004802d207f06848e14267875a3e3c13389cf04513e3e016845f042a0c5476d91c2966b01ec1d584eb12e20eb41e88e11018e14241db85b912e63e3c18f91e3207e00b4855826b166a1a8a81fd1e108be0f1413880209f1f38442dc80c7030a3e3c01083c523c200b413591969f1f09c422f802d03d23e3c114445f88be11b435149cf83d209344e780209f1f07241cb4e11818e15a41e485a1078e00848f0802d03d22df61338229061246621e8c9711c22466a03dcb7d005e44cc7c7807b09ca139c87b91df12fa2e5c1858979044600ac827855b207d01ee5be802f186200bc7c79133173613ac184897116fa47644bc807b0a3200b48cc86b3028a052c568917f07a14726576887ca2ff16dc76a826905d63f62568c711174901ee0178f8f22662e6c2758309063e47644bc8509076e01ec8cc82db973a47bc86c86f110aa214c3fb89fb212e2b4203dd133005e0b6c5be8f8f063e2e6c27580c712e239fc28482f3076e16b42d985a707a247bc38e917f0a26326439c87d91092215436c86f1209a17c403d88caa2ff1c7464c806d174614827c7d133005e06148bf90f723be0a447c7517f9736473c148814f0629455680d8b6aa26700bc8aa917f12be13942738fad12fa033411184170016151c899517f830a00bc8f991cf1a3a061401791f32391455601781851792471c0c2802f179245fc8aa51578626178a8aac185005e2f248aa91d0971b2e342f15155a2aa06140178bc916fa156c2d191f5145545560c2802f17922df42d691d296fb4554017818522ae47cc8fb91e716fa473a8fbc185005e45548ab91f3239e45540c2802f22ae47cc8fac4e312960c5a8f9ce6b09c621b25bec6b109c62df25e4c2911791479e8f3843323cb479c271886d12960c740f881f7004203cc00591e521e945fe8bf800aa3db33fc27191e9929a0c5a7c2ce7f12e23e128f3c4eb0616178a436c29110d9479608f8048a2ff146c14980cf1bf643d28abd155005e06147d681f1066a253418a5155a3ca45fc8aa9156a3bb066412a51c5962a08e44b65157805e47b45cd8971238a47a48ee829122fe06141db91e7062a07cc016901d8a263ca64b99049203a23ec79488e8a03b1adc41a883b0fea20148ab901ca3cf47948f3917f23d200bc8f68b9b09d625c428491c523ba06141db831f061609d48f791e323e6144c0168199166a09528f9d1ef20921adc41a883b13f6201436c91f1a03a17c446c4b358c722cd28f7c8ed11fe2bbc48551eda2fe413a8f5d0d90de147a68ee917f005e061471c80cd23ca479c68e8927005a199c0f9819904d609528f3d17f238a16e237dc6670e2a1bea8f2d17f238a16d28f1c8fb120e2bbc47451e18a12144c65dccbb11c1344e6898a28a3bf13942738433018e00828eec02f23b743dc8eccb9b239d472e067800aa38b00bc0c291c5183a388c8e5829103f2475e01691d5819a0c7258fc5a9163d472e8e591d3805e474668e91cf9cfe002a8e6c2cd1451472e8e2802f23960a4452e51cba38a00bc8e4c94b14b9471e4af800aa05340a462d85f11e8d47160178ffd019e414c00551c388d211b42cf517f805e156c8bf8ffca3170d04374415183da05428bfc0cf217b3d54359498d8bd626345f650ad837609527a3cf4711090c1618288d498f3237462ec8d9118a236c71a88d6979f008419a8f8e90db07e418e42db805e0614145917f05b610fc2518f7f067a2f3c80f42dba2fe)) (q (ReplayFast.packedGroup 6 0x142421f83b71a2631e428486b7106a20cc3fa89cd21de2b4a63ccc791211344e1d683a90ad2344c2d28f9720e2365c8c44f97849a40a27c5c0a907293a8e35b8833139a47ac4704e118a32146c7d0802c9b970e6c6e58396939f01ec4e784ef076e237445a8ea311892df654e8acc92f70d044bd4acd939e2dbc03d84df0a1210fc2778185076e141c07a80f101ee2b3459a851522b6384438f856911c22df468985a51f160ad487782c710aa214c51189fb0d72241c47d8b5112013e2e8dc8ec720de2ae48db4d1391c232ee46e8c8394fa47aa5bec31904820e6a59ac8dd1906236c35b883513f62d4446c4acd80f610fc4e783d5159a2dbc430915b00f610fc4e7850701ee03c400d800909be06142d785a116fa07fc59a4b7d8a2a142418c8241072a0b1c5be88fb121223cc821888296fb142468988e0959b01ec21f89cf16de14245be83d50b4232ea4e7cb6f10c20eb41d4807b09de0edc1e484fb204e273c03d84fb093a21841e48b6f07522b348808509076e25cc82b8f970d6d2b365b7807b09f6273c430843f030a2df41e483ad0752002428483b7159a16a458089a31f160454290802b08da37c24e7c07b09f621841e48b6f075a0ea427783b7139e409e2da85bd0a123844794d1211ef538468448973204e2adc63c49cf830a01ec26f8f7f087e273c8ad8dcf83d231067ce8318939f273c5bec51916fa3dea4e7c861000e061403d84df1efe3624625828b087e13ec251849d07922dbc1d683a900120edc4e78027022a3ca42d48f9d002a16e40d080b30b3e0bc43468398939f148403d84fb030a137c7bf8d89051621841e48b6f1c2216a44e74b6f90c20eb403d84dd076e245470791870c72456c0168b6f1881355e88d89089883146c28484ef11c21bc442a87d11446442a5b7c86100f613741d691871c1e00b428d8115127e06147bf84fb043208545b78c0d8e3e0e6a5b7c86100f613741d691871c1e00b449f8f7f042a086408a8185189e0e6a51fc9071452242a4c0c6f11211218603d8185005e10fc1e684df1efe117e17a894b1b110bd614881ed06390b6e7aa91988133469c35b407b80f6001c1d583ad05b6026427242db8dd213ac4b886b3061238c204cc07b07560eb41e88099000e06144c082db05ea117a3cac7130736373c381445f9c72318c00e83d5181a310217ac51b1c72001c631801d075600242b491990f2a0a5216dc98108be142403d83ab075a0f4404c818505b6009c6ab8861076e0f5400e825305ea16ac47088df213228fc8f542f591c2237c84482f505c240e2430c3ab0ad20f1c839879585c2268c86e42f5a1121e5216dc509076e363c6ab915b16de237c89985ab11c22e7486c91eb1e4e0b6c45188d92132214c17a82f7101a2654430515b8a26145c0164d578756001c1e48d56a2a7145c8704d8f88da19f26abc4eb2042303663186c10d8e30325b7c5b12265260603d83ab09d6031c4b8845f0a120eb41e88099030a355c28c85150e261c0c0168fa10c721f645ce8981116a23142408b6f11ad26063898703049a0f1476a85b71f3a2f0c4c04d5780f60eac27580c712e2117c28483ad07a202641db91530fb242248ad85ab11c22e7446d8d5710aa363c46a515b8fb242241d683b70d660a2c47088db11aa316c3f989cd22b32c3c46c51538a120edc016846d0a2644cc2d885ab207944ce1d683a900124294874c8e121d247aa84ec28b06660b8475d4c5ba13a316c44a509f83d216dc35983091a1608a4123917ea13b316c66d887e9d770c5412083968fb315a41e382679f3a099c010445f80f60eac22f8099000e06143ec4eb78a32146c3818c938cce00b23ecc5ad0e3a1f641ea8aef803a324a56cc8a915de22923ecd0a30d8e13ac6068c6288bf026456c80990b4e16cc2d6850900f60eb41d58185076e0bcc275897107a2427422f86b305160c2439c86c70d8223843ec84d117860e6222fc0990b4e16b403d83ab075a0f4422f8971213a16cc00483d5003e05fc1d48007076e1c746178ebb1d6e132275dc8e105e6142439c87d98fb221540e6445f80f602641d58971213a13ac06383c500423aec26686c10a4209cc22f4ebb80f60eac27580c70132001c75d84a6a13b1464568802c9d771c7475d4861916e231c58c88e2813301ec1d584e500f60eac003809910c213ac4b8909e9f2f20d441987f5139a454c37a4acd876e25cc284915a90c3026403d83ad075606141e88f9722660eac4b88519005a1454004800709d6318c00d81ff01ca38c428489810b7a0eb41d48009000e0f242dd88dd0d6e20cc49987d710c1260684e82692355218633a859f2332061c1218279052a0e5416f82c7118a2184240898090c32b3443051339f2e1464855807b075625c437d802c9f2f0edc0c2807b01320eac4b883ad07a213ac0038e3118c603947cb85091f173e2c70e4fb5873609b40164f8b858e25cc7c590569f2f002400383ab09d6318c00d81ff01ca25c471883ad07520f247cb91330b4a13ac072801b0e3e0e6c6e78fb50b3d44ce33b85bb23c200b484ec269072a070412a4f978792002400383ab09d6318c00d81ff01ca25c471885a123c200b459ac5af0b4209b41cd868d1669026603d83ab09d602641d691330dd1354e445816110ed31e647d88e9120217a46a942638dd20f147cb409980f6) (q (ReplayFast.packedGroup 6 0x21243fb8c5b11a900be0388241030a1c1438781850cee090403887b30e1232942c286731c163d4c03d843f05b602cc0178007001200b410084ed0182008435985bd04de0a540ba83cd934608a216dc1850cee090403887b30e123294339858b1c163d4c03d84ef076e02cc0178f6707922cd2059c02d019a13b2038c07b016613ec21f83d500f602cc27d867700e200bc1d4850104820eac2768f13000e03444f5810f004e00a41d68009151e10fc2778185076e16842d291391b2e3fcc33e893f042a0e5416388dd0d1e355a038c07b016613ec21f83d500f602cc547834109f6140433b8241087e0edc2b485a10b4a346423f90cf079a13b400383a90fb23a5c066802d00e2111c2378639233209e41898229071e0b6c8078fb911ba322441a89db14190b6e25684cb00ea23744708c89190e20cc49989cd0de21bcc0868d730e5502ce33b824100f610fc0c282db0d3600bc00383ab09da03ac0688021021e02cc49f8b1f0432085460640b3887e35741d584ed01d63c4c00380d113d6043c05e84ef076e0f5424e84a312e644642d48015160202cc4d18e1d058e237446a86b9137e24d441a860516911a6e16d8d1d139e19dc120807b05b63dfc27783b709da033c34d8aa3075a35e2551d13b22311a6e4e7867700f610fc16d81851efe128c18283b7163e16a434d4a41a1122ada16dc24100f606144e78f7f079200bc16d84e114810b6e4e783c9005e090416d84ec8d1f44dc35c8833139a24cc53a46778d1e19dc88a807a8cef2b3454b867722562b3233bc6771546001c03d8acd0a020eac12084ed01a2009c0148a8f001215a42ad843f153a27742dd8cff04de38ba566c67715460eac347824100f610fc8a8487990f22324465819120c119de569912b0ced27b645a887b13da236233bcacd0ad2156c347824100f610fc56c8a8f0a02099c86783cd08fe44ec1d4867709da11bc63cc0cd00592b66120807b087e061456c8021018e03dc18b82910526449a630c41900152b66347807b087e3c52566c5690d1e090403d843f219e0f341d484ed01d603340108ad30682346434c868d159a3eba569c68f139f01ec21f90cf048245424e0c19110ed26ce1f085808d1f09040c289cf19861a3a48ac17505611a3e4e7824100f610fc4e08d5d103e1a3c27d84fd09de0edc48a802f000e0eac1d684ed01a200a467f8b9d11be3c9c55d88d4922b273c120807b087e27046ae881f0d1e13ec0c283b7207a3dfc56981f1127d0b6e06782da8d1f273c120807b087e16b44d980071a3a3dfc27e818509da1a3c48a80d10052009c8558681225d0c1680f828b042e0c1248ac71d04e63e741cd839705da2f0a347c9cf0b5a347412084ed00f610fc73e89b31efe061448a893f230e196c3478219005a043c36149cf939e2b642da4b7d8cb224524e7c9cf00f613ec7bf849d048210fc27781850ab60f24896802f15b22df446f8a412286033c35b883513f6002c14881ed162e0c525becf7f03e244ec5b7c4e118812b660c289cf0482382a4e7c9cf138216d2569cf7f08be1ac42a391cb1b11117e22f913a939f01ec24e8241087e273c4e08d5d09852b360f49106948313b417a8d89052620fa4e7c07b09f627047bf824109de06141db89cf07560eb427685b91482318482490870d6e20d441d89fb100a47c436b4a4184e624fc6278219232d273e03d8f7f087e06140178f9d129a0c5c18a80cf238127061e49145005d117e270845e92f709cc7ce82289233168c1ea47dd8b5a0f52120c9190fba145c289851510c201ec21f818507aa15a40168a970a0e03d407b8241201241ca120c0f701e238dc12086c2923301ec27d8f7f10c21f7428a897b09be137421f84ef030a0edc5668d5d079e39f48a9800700121acc8c389cf1f2e31041328f9718c224644d1829485ab220448188e71156225c435816105aa270248cd0890a1208a40a98a4122461b5c48c90ea939f23845ce850915b11f76430807b087e273c5698a8f0e161b941a087dd000e00241d6910c95a701ec21f8ad307aa01ec21f818510c2273c569850701ee03c400d897b0b621e52569c9cf030a218456987131c212b4e4bd89cf159a01ec7bf849d10c2146c28c818509be10fc56987dd000e00241d686b30b6e0a541728b8895a7373c01649cf80f610fc4e784fb15a60f5254bc719152d273e03d843f15a60f5462a807b087e2b4c6ae897b10c23dfc4e78009075a2dbc5be8d8f21492df603d8f7f139e21841d68185127e383c10c82150a420454361c39b0d860e525b7c07b1efe2b4c4bd850909de315c5b788df11c2236486c8f2d11a9273e03d84df030a273a5b7c07b09ba24542f081f1005d2b668f58d1510a52b4e4bd886100f61374284843f0ab6168c2d88c5718aa1774566913307992b3603d84df030a0f247bf89cf88be00ba4bdc86100f610fc0c285ad0b6626cc6ae8e7d07aa001c004849d09fa273c4bd851721c21acc5668a3b05292b366858266939f1c4475b497b80f621842d6843f07aa13ec7bf84fd093a26cc00485b30b4e06141db8c5512f6273c1008a3b03020c84139822920de0c7c56c49cf8e3a3e7464c8fca92f701ec43085ad087e0f547bf8e7d136613740c28915127e383c627868f0432148408a839a90c32dbc4e78515030a01ec26f8acd151e21848ad897b16fa) (ReplayFast.packedGroup 6 0x4f61168031027920be37f8f7f195d04f609e86b70f8f436442747a9859a222a09ed0d9115e229c45588a9111238d42f582cd0d72272451490d308e60d8c1b0872a806308b462d813d0a72183401887a9121622c42d7860d0a72316c44e827d064a15cc4848887113a0b5c0a989e68f5315cc0bd87a88063316c018813d0c1a14e42b9817b045a1ea60b98f5f08321002392c06b1975109606284e688032d8c0054031845a04f430685af0062100448341558e5e1f1c0aa4401913222b413e83250a720d6c1ff8883059234ca1ffc7a910aa0bec37981dd16ed00c6116813d0c1a16bc62d80308203042c080425f864a09f417d418b8a62368a018cc89106627340c58031114d062e29c818b124500c678f8c87191220d43c88833126620ec402853910ea22240c8893705820d84018818b8c7220ba018ca290afa062c2c08d770a5e1c94018896505410406080809a82ab0ffc200842508ed04f611685af0d06320c45888f711fe14b4443890921a212b414182d1032224dc35c835906ae20d441d88331a8e1df4402893320c22b8c160864b07b600e480380250e9e1c943c6875d03c604f40aa808504be33a2641c22d0b5e42d2633c90d09cd316e2b28676845b0c342b3822d0c2e369462d80c705160cf44e98c130635316e186822d1b4a186430b88dd018e179c7ce8c5b1f5a13ac2ea841718822d4c81a4c5b89de1adc41a89fb0dae316c166889a98b7453435c422d845a0a2c18685590d6530ae86c86f28fb30cd4310c21b062908b631087d911ba1424116890b113643648e6422d85e6320c11647d98c420c343ec8633086e270622184e48fb3237419a830d04362924110801b0c4216ec2b285e70fb227045d2cee311bd270625584a500da0ba405589178e3e0e7a3ecc621061a179c45a87d911ea242c47e889b12064364166827b13921adc51489d5122e113441d810d1f0220144a047d9861a088431085e705e608b42dd83351dc643642738c2b201508b6116889c8c430c342b385e70c1a16bc310862f0d261a544e087d896e736a401647d99f3a031c3ec80c709ce2a8c1aa84ef01e20e7c163907b12de20d441d89fb100a1b5c8724aa3872e0e6c09582f09383142455188e08fb30a2c4e984e68dff3dfc273468f87c22b042bf84811381117e1b58e0b0a32146c38a845e8cff43d44af446f8fb2249a22fcba50059108628c8f42868700b41a0c30f082613b2186c02f08420d0429c85730cfe0c34237860908be2a3c67583430042104473f8ef888bf14e411186ff08be33aa237c5390b5e1a343e485de861b0c34371434191c2237462d846f21b210848198a8f06821adc41989cd16e61a3a62dc421005e15cc6898177151e40ca5f0c9cd11ae386c46c4a4985263a2a33fca4902f62a3a210c4210a7211bc33f8e0f17c241f488e4be19c1e33fc20c84dd082247948f6467f805e11bc2108d270a72182462d8ef917c2104420b81f902e2177c7d680210cfe41f471b4c5b8526033c69b895f09da1bfc83e8411082e008462d802c97c300bc005860988320ed42ee846b19fd10862378be11212242c210853b0a7a002c54088f711fe14b4860890513f620345a88c6709de101473f442185e62424116889d005e15cc0bc88870d6e23fc47b89050c7614b48608835107627ec4068825100a2d445f68c670b9232b42be80e308421822116c8ff11ee241431d852d21822a044fd880d16a22fb469e8c670b92038c21087470f0e1e3411a8941100a2c8441d88230d721a1c16b822d04b929ae53586f299773dfc2554be188de387465d86b121b238bc480890711f63df469b895f06aa13bc5f086f29c5f1ac486c8f7d185634da70ec46f21b232ec70e83550de621544298a2313f6203435b88f31202241c47d852d0bd62d446df85c69977142465d4c838a12320a70ecd1308de00bc3598e9f0ae605dc0e38e1d09ce13b421a871f004203dc1cb4e1d8612402a708c4e709ca031c2068020833306640164b3391fa2ccc4814dbf89de355e20284e49a6f033c4af8d89062e13b47bf80f7086a141a689c46f0b75330e017857297a727ec5f64151866a2f4c0a841858f9206140be446f998611bc29c85af005e2f9c6894d1585be3ec2689c53916922b4c416893f0bc6138c016812110da252c18e4cc388de16bc0178b671985316e08e8c5a998714e45698b49005a15cc06685390f9224fc2f18cc308223eb43e48cc302fa008414880f70635330e111817112960c6a62dc0f500912d662408b58981b38dc2834b498cba36fa59ac4cb163f022c26d4b019e5605f256cce7b09952b4e20b865b0bb92b361958d36954723744e7cfb70d6d26fe2528ee5095525ce6c48f7e926b1d2c3c4825e88df16bc47088dd11ae11bc35b47d98826002a34dc41300591a3e3588f7d019e0c5a2c2c01f1e2911be41d880505b721ec5c288d88483287418d824b03f90616111831880f723cc57988fa805f00bc1208185198619dc017807b087e246427e85a31a3a090427682db079e001c068810f004e00a473e80091aba3dfc0c2846f127e086410a86c288df169c33e90a485b719dc017807b087e24642d18e7d0d66347412084ed079e002427d8f7f094635742d585a709de06141db8b8d213e0c1468583090626422485282290c72095c03886d711fa23ac293914a80e3)))) (q (q (ReplayFast.packedGroup 6 0xaba539c1531d9d216600485451f81204e75b883513f613bc36d82970dae204c1948605042622d400583c10e7e04bc6648a729027181441a89db113e0f0424d80df1f051ea632e916a879b00c446a83cd11bd1a362a28419076a2c4463843cd8a123adc1e6802f1d161ea427388130d1a00fc255468d89ce3a4c138801b003e00bc068800b22c6046408784850d1a0e741748e3d0955204e2728e9304e2007c6d085d910b212aa3d4c5091d6e0f3474584ef0f521adc41a89fb21891ea627781750d6e20d44fd8b17166213bc1388b171026151420c8461189e465c27643cd9d6e142446f86b7106624cc4e688350f4e27ec2c28e9300360f345f8800b09ce139405e8f13019639ec7c390fd03d6177c2918f1f1052132c25c905f11ae1ea4656911697e333bc31c8abe879b16147498e8b04e2007c0ba8bf109ce032c87e81eb07992fc6451800b027233ba409cb17090a002a39eccc9102112160b481ef0451004647a88c1113614941e08b090d6e29cc0ad88351076121424187291992276c5f887bb10261cf424d860b00a60042793c54508321f2a6f5c28f1bd53ade28480311d6e179c3098e2f0d6e20d43fa89fb1e2a3bfc4754f158bce1b5c2778fac9dff23d44608ee587823c4275bc0311d6e2352735c4111cd53ade7458eb70a1238bc0f8801f1dca05a44bd4ee58a1238bc0f88ef700160cd45244eb79d16142475b8fad0a123bdc77f81f903ee3c5477285069e2b03d406384ed082e002c69bc2931a6e3cec0164eff8a123bdc77f8507082229467358a509dff031c07b831b1df329247aa4ef78a8a10645698b4901653b962088a5194a2002a771c0c709d93b4e1458f4b00413ade13888d703e2007c2928f9d1d6e22d2008c0110852100a75bc22902a62c22591c17504510e8e4278801170901ee47988fb0c920e8c3788b2300f53ad66c486fe9d6715147ea4ea7819e0a4c69b8a0b063a145c0fb802c9293151c14889489d470a4c69b4e978ca20f942bd4e8b806216e2717cf7f1f59294e2778f7f0db607c418f8a529b43139c749822d0956458c6d04e1d9b2e1ba2707c8a30652327a6f5c03f0565368e4518d41993e34ce2798d40997b0c5c18a80c719791f7e2a287de831f063c3298eb49a4f10bc2a84cbd83e20082656c9fb0fea18146f58f109523149441a87f5078620cc4e6883b100a3af44fd89db0dde04342bd845515221caa60bc653182d30ae2088444885b10b436b4bd3865a3a9a597c3b7165e19da564c2171da52a46286891d128611462798dcd0db50f0e1e186050aa10e8e3788853101a27ec42a87f71e5a3a2462f8adb131e10ac10780e308a232f41d14a3d906a20ec41987f513f620144e68e8918be2e4456d8af31d7a386c107842b01c6360a4d3ca8112cb1fd44fd8eb2926f0584744484f901a27ec5c88dbf131d0be642982f917a51f1e7709066806300c4470422d80c612aa09ec7c7109d00c662d8031027a185429c8573045a24dc0b681771ebe2a3c2088976926f316c018813d0c2a14e42b9822d20e20d24427c17b101f2a3c67547c78446185429c81731b2e0d362088f5e861b20d440688d90b8e14b446b413d91ba04f4116803118b60c341a687c7140e18a4280911f01ce43ec27347c782f215cc35882dd14790d36186813d045a00c462d834d140e159c1a8838f21b225943e386b8871f0b1c633885a869b0d341a486e8869b13fc5478d9702f634642b986b10a7614f44d282ad00160b1c1c7803f04520804015841b09da14244e190ee861b04f4116803118b60c341a685e7140e18a4315850113ba29f486c90ef185614241aa87ff101e12ac07386fe901f436477b86b71076139c272882501ca39ec3438257072a0ba426d91468fff248c455434d806204f4116830d18b61ffc374834d21f6139c7898ef715b213923ffc4ff151e3a8c0bb85090ae63bdc29d853d13ba09bc11482010056009c747841b15210c3686c8c89109e2592116c031061a281c28080c7027a185446e8a7d159247aa09eca9d006300c409e890b045a22c44848c5b195a203c29c893702f20b742b987ff0c2e3694722911f083203d48b249379212227482890f1126e20d2407c90b120a23dc47f90c10c7614b44d3817905ba203c2e3840515062fb45a8831f09de29ee8b282b4901f29ec4074d1389e613c439f4ce98a7210643048e93195f13b40758da4827b04f446e4cad806216ea3ffc1790a721ffc2b947b18ace1ec264bc5670c2e36944d18c6780ca0ad25ffc52f0af5208e74a845510462c845794965914e21d477f88a8827b04f4116803118b616ec0bc90130a7215cc2f3896517fe23d4481912322112ffe0bc8ce50a7215cc35b86170bce20d441989fb139a1b5c277892323061424633911e92cb229c455863f0d6e20ec4198825100a27343eb86850de61bc474e847306c60aec39549378f2227ec77089af0bce259209ec031027a08b449b8f1f0a721adc1ad8833139a1bcc68d8c9707ff20d44fd8a23064a3b842f383fe926f08b478f8031114e22ac444863f059a1ae441d8833100a27343eb86f3126e0aee1f082bb17fd320e48684aa926f229c01888ab0c7e222416686b9106627343798355126637bc74e883b104a28a409e89370bce2dde74a872a926f00c42dd853918b63a7c2b98153038e35d418f871f072d) (ReplayFast.packedGroup 6 0x329e4a4800a993f42a463846998d32004438a8c0500221c5432c85b9103209d43514c7198e2139a641cd75111131c684d84aa9033206428c847a980b007400f8c049033196438043d18a8a10641e845db819e176c52446999d96004210cc0110cb2086434c8693180e184c30884fd0e4a20647158d1d079e17940048f590e051a6600882190cb200bc2dc87250e2a2fc46388f7f0d323012638c2dd0e4a05d41a289e9056a01a4096472580361c9210cc01104321a4c32c8bf10e06313e2108f3e816f0b8c62780b681770b8c05d8c4f83960ad2238c5150e010866008865908e21c542dc82750d46086400e892908f5086632c871517e23b2c6028345043204b44f44c05980a00825f8c36f0a361c1a10cc65919de05d46278ad30bbe17748bc821908322fc40054c4f85c615147fa8c2b80b6002a5f8cdeb005a146c2734699805e19640108411185643fc34c870288e3004462786590b0a1c546388c8301ee03c44f48bf10bbe177426e87071eb20dbc2384c838b0a30142834c7186d61c1c26f8924989f1c344094c138112002a602c4111eb92fc6358854702fe274a37ec6fd1f1213b25c2d16509550eee29283ba929f24ac280894f0dcd0eee4d483bb0aa12e0654786dd04de0e5a5a6c249028e069a58bc3e312d92af627f86e28b9b25b42e64a5385ba0d24547817504de08fc156828d034e093c12483970dba08a251ec349055a0ad414683490dd2186c495861d1032017c4e7cc6122c920660638c131da5205616e834909f62a3c280817521b5204e6028e5290231f2c7174235819e0a4c11a45559ede3dfa14cc2990aa900c60d588da8023004401885b48b9b0b342e640ed81da03bc1574809917a06ac46047278d461c9c2f046eb8e361bac1cf812b144d1e8e16988708513332414487208e7b1844735401180222382346c291063519de13d852502c20b245c284231001195612583168c1720243d182c289233c4c26544579f3a0d9c1cd44238fea1e4424887aa847f0b740ba81d082cb2c6c5eb407b85321f3a008ca9d00620594008823f11d201ec483423f802205944e7401191ba00c446a8a7d047e00442df81650c161adc41a842311ae20d43fa86f50a4a2cbc4df84568c1708fc0b280111d161adc41a8423230220d43fa86f506aa1bc431c85bf0a4a2cbc3058457a246290c4518457111d182e7f684ab00d6459460384111b42268c63d87548847235c37a8a4322463dfc10184ef13f632b470786da847f29f400881651d1608fc47a85250d6e20d441d87f5100a2cbc30586f10dea18e41aa89490016033c1498ea71b123dfc211460b88321a3406383cd89fa13aa11fc01102ca00c474586f10dea18e41aa86b7106a27ec1e6823f0c16108e13a8423094a13641748f9d072a02ac255460b8de218e437a835513f60f344a48ea70016151420c8e931bfa456a211c61108223d8422285e106161a648cb43cd9efe184c52942b787c231f211fc6771a3a3644603401191ba16fc0b280311d1606a434182b7047e108c0088ca7114900462df823f0a4a0f344608a3d115e226c584821104fa1adc0ad8011106a10bc3d5873d0c150f3629285bf17020f3444f888b0d6e115e13e8325106a20cc4fd87910f4e32b44e68b4d16221bd455e8c9f0f06038406d82a302b62ad21e6c52517020f0458486b7106a20cc3fa89db13f632b44e68ac30dea181c1e68d41111108fe47188b911ea224c35b8835107620cc3fa89db13f61eec4e6827f17a61bc437a823f0f6e1cfc40c865508ae113c7a747b795ce1aa47524423884623ac45b86b7106a20cc4fd89cd0fae1bc437a863906aa252480e88c71d4e002c2a284190f9617742f281f722b63c52211c5bf03521a0c2928423118228f444d83c11612058c0ad8011085e182c40888151992204a211c6b7106a20cc45a8cad13f6276c3fa852507822c245618211111e0f365e9815b0e7e3324414829909310ade46f803111aa235c15b81650a4a2e0435b88351066273445a86f5195a27ec3fa85251586181c6d142b78062235446b8e8b116a14941458b0902a60ccc76f423b909e3cda11ac05d1fc1081631c8ab082cb23740188165173a0814471904d11ca23ac35b8835107620cc4068805139a2ba45798e1b047611546bb83db0f061edc211835b056e08d42fc8207108908160b28031173a0f3447a88fd21661adc41a883b10661fd44068805139a2ba45798e1b047611546bb83db0f061edc211835b046a17d41028552879b05941e686b69623181c69c4a87803e05d41458cf0947b2a1c77f43cd91ae28f446c4165806223540b28c070c26179c2848031079a3dfc37f84e501ce2a4668e84aa8f533b8445143cd8d6e20d43fa88d71dca22d20b2c165006223520b2c3cd005e14240e4816511bd07267bf86ff09ca104464141658d6e3adc1e688590a123a2c0d4883513f6072486284ef11462c44005854702c90ffe13f873e82cb20d44fd88d7116a059413e827f15220ffa0e4c3cd1d6e142474581c90f522c4627384e5018a3eaa3d4c297106a21640d4816488e3151c56987a9005905963fa88d7116a002c2928cad078204bc56189ab0c0e05942388777102746343a341c99d163adc1e6883513f6216428484ef10261b6c147831f1622104401080f50392274a588c28f09da00fc8b441c98392)) (q (ReplayFast.packedGroup 6 0xb2444c4d218506348457141c983922372747c30d1d5530262728c0909d93a2e29c91049cd700b41b787089caf3a4c8b084e69ca718ac0b885729c7b05ec2b94e3588ce106a509ca130dd12db6004853b16d9386e27d8c709c27231c4668e711c1f232431d88cc9b97227c25c84969a832ee437440d18052001c20980d109d903a667584e7044603a401041c9839200448958d409b471c3c5db4d278856349a67dc27d13f61e9c8618cfb14a931762358467076a002a614c029004e19ea613c8a71156228471a88a88ab319bc613430d88d63da20e4c219039216ea0fdc9fb08ce00a40fd84ed09ca0a6e075919083f71ac42ae84ed09ca426c27786db063e0acc86141c9839207ec6a08c5b0432004462e8eab05361adc41d88051b961adc2ac88df106a27ec1868da28ab314ec7be8e8f225a30a4265429b83f608640e48c5d0cf6091c12680271a82316c63884ef1efe237c0bb86b7106a27ec6d186db0ab20a6a62ec1c903f60864008846b08ce3d9c62e4d779d262cd62c28cae9513085c49f41c99a8207ec46f8c5b002219bc33882190b7607245448b3507ea1f7c35b883513f614e40168deb0ae605b400580cb09ce13bc6bb4deb8bce36942e886d7018213bc2744d7780220dbc62d82190b762a2429c86db0dae0c7c2f38e9f0ae605b40e38f5f072a10440938020966b0044016860f195e0fc459a912c995f10647498caf10b107260e48a8982ee33920fdc8df043207ec6bb8a8918b935de0fd82191aee31726e5c8db118a235c61a88d89aef004401581fb0e022f141c0837906fa086435b830d106a27ec2dd8d4118b635dc6d1430d89de236c46b88d909ca17ac31d84050619368e36b85e70ae605e48614d778d6e20d44fd82190b763504358853d0aba3df40d382ad03a2004c0448ad909ca13bc86241fb9a8200440fd8d768e6b45ac39a800a9aef3d043844a899aee00420fdc5390056105c6b285e5151207ea632c52d18c9368627e8f7f1b4a339410b85de9aef2f143078f3e9acb105c3e548119b4a20426a0c2190b692c5e20b883087cb0f9458b4c938226047405c4c4f85ba05ac15a4c0585ba44d257cc2831c252bde82e8f9092af10444ab4aeb86de00b2569c26f072925b681789028433086446e482d8e1a27fa40cc66706da1c1a22fcc390956019c26c421988be086237dc3731d46002a347c9630059117e22f80108c3f14e45694219843200444b685190a361a3c30f870d15ee2be454784ff043e324a347c01112da086428a851b0a3214242d78c5b15d620b437d86b710661f5c8cd883b100a231434788d68df714e432c860d180a20642ef916b1aca1bec0fd482d8a2a20b462788f511fa221485888d0989f145428d85190d6e20d44fd8c4f137e1c947bf84f90c5e09cc649c47b1f461a8a627cf3f218a13bc25584a509b202bc0558067073a0e641398352905b145429c86590c1a177c40d882c8d1f14b4347482d937e20b24b6c01112da382a5fec10f00592e660bd8f7f137d2cbe1b78c4e95e310d42764aeb8e2a0042467c4e70956046484d48118a7241f42ef81410ae5189e54786271cad1a66149897288a71fd44fd880d08a50eee20b881084332a7410c801111e623a448387150d32233c4b683bb1ef6004438a87718cce1c0a1ddc5250e0e0eec32c877110012a8e1418325173125b6008836f06da00b4426c71508411efe6038ad28ee31efc47d45b9823231c21ddc7070c72297a15cc771109a1b6a10cc01104322e7438a86990b720eec15c86b6877700441dd85b90e2a1adc41987d71076201434c821911b223141b58715116a235c80e8bfd14c10eee54e85b900221c5435b88330d3208645ce88d9118a25b445783bb118125b635b883513f620ec40287f515b6228c1928aa28b7316e446a4839906624cc41d8805106a0b440c8828310711efe42786390e0d16e62dc8af100221c544ff869904322e7413a86b7106a20ec41987f513f620143eb8b2f0f7e25b41b58aeb11ea234453083e10c72192c2bf87070a124712575cb9115b613bc18f8397094a0ba426c47bf937e1efc2778187172223d457588d092db0864008871513fe1a6435b883b106624cc402883515e22e7464988f5115e226c4688a6107c209f431c864b0afe1eac24385cd0a1225b458a45cd8e0e0d542e64c9380221c5410c8b9d0d6e20d43fa8b2f13f609d45788b9115b613bc18f8d410a32146c0168c9306da35dc6e54d4193f62e44277884f0c722fc46384b5989c61112578c21911b11efe13a82dd137e3dfc1a28175047e27a415a80a90025172e14282870106366215cc83b1066201415c44539722317c56d85f11d1210ac18f80e3041e0c5439f81dd0f7e172422985ca92e7137c4b94aa39546231446f8c5f15b63a2457383c101c6083c45c874307c21dd47a2857e85731f5c47188b7118e0f842408b590afe0ae44144aa3972223041e090468d33145423884211c161a56333802d0c1f145408e811915b213b21ddc48115e10866008865904321a6434986950c1e301c0088bf101a611c42f387010a1214646a0802d06da35dc35b883510661fd44fd87d715460c7c36c88f511d6230444d88d119da02041dd4aa3872e0e6c55180e5038213ac2ea82549aef00442388e27094e13642dc812b05d20e726a0c0f101ee3d041cd4d3986e2) (q (ReplayFast.packedGroup 6 0x385c59088e121b2072444788a311ae3c7c46d88d9064a17ac2968bed131a369c522884903c607840ef825d0d5e34243c54b2194da039c01885391aee1acc4ce8143052a011c0228a0b1bb507260188e1714da1b2c38e889f1172222c46188bd064a18fc57484ef03912ac624089ba94db231445188d701ce29b455888b519c6236c240863f124621544298b210506351c46c8031176e0f8480d858095cb12245724d2182e6399a671c03114da0b8470b88e0956300c44db8a6d91be228c46288d719c6348447088b50902236c447863f06b61bcc42987a713f621541928ab109e613c45364d2180621c4c67ec6c919d31b2c17684d699c7228c0738ed318bd32fe17686ca98bf0c8438e8c3294db34f45368ee08b8b14e4306856d0ade433c2e24bb78a722eda628c5390c1a15b42b790cf02f605cc7af4c4582e626725dbc17919b2267430c8cae96db433c57bd1870282178a551c6b3028615ba537c4e709da10d420d8a5316d929b639687470ed61e1c3ce828317761abc17d810301ae065479a40e791be29b407382e105d63c6c46d88d711aa17ec4478aa310f5039e0738a618e262982536ced301cf039c20fc8df11aa107c46b482b84fa0b2c7764809901222da073c0e714da0b1c17588df11aa228c470888f10f6406c415835b1d7d29b601889b481cf00c44db406f807e039c037467791aa22d4470888f10f619dc46c47c585361f14283429b88860a6a530c0310d951f1607b80f1073d0a6e21d86a68393230444f8ab1118500c60e48031053625fc27d86c1094e139c25280e7005e24ac688429b8f8a0a6c89580308f8b07243e285b3053600c4385870512622a5c5db8eab08ce13944e08a55a2062bd4529c0071c6a13b223bc4ff151e365c11286e4853700c40e490df0062072423b829b15d226b436386c109a2004c54784ff152e27741378225170207444b4c39f2222044c5194477806207243e285b311ae236c23b88d48f8b00c454e85b688ef1a0c54b8719176e179c3e288b5078211da14dd0710062072414d80ad85ca2a5c38c877f102a294c5478a6f015a3dba14dc1c900620a6c2db462585362a5c38c82e119e60d243bf8a8f14da04de1128f6f026e0ab214dc7171ffe2a3c31241fb802e224a09bc04100dd00c646b88df05363c7c0188c5b03f604dc6228a61111e25a40e4898b0e263adc382870118e20d5475584ef08ce13b405e82b915ee228215cc325057229524b4c98b111e072445588cd11f21c4c4b44a61839206cc62249698e0a1c041aa863919f62004530487990f225a471d41fb853604dc0e48c4513163c7c0fd89031182234424083e1036631420fdc137039200c4622898b036607ea628cf0b11f931160e480310b620a6c8384b13805e129257bc3e10e263b540d9870510be22a41aa807d05963dc24c5c98b03912ba627384e51cf6438a423c2c9108d29ce12781a694c7240c31f890a9367110c31b49158a7a3142116c22d051e018c48a8f7e931f461447647c5a1b218ec47f429b839204dc018898f03661c4c1708eb70e0a1c047a0846705361574276909b1fe90a6e2338927053613b20fdc1c90e26072409b85b10e0218e43e287051d5623140fd88011366064461a887e931f263c0e480310b6204dc52fc8e11146436465f90cc8f8b22ac47c852d0f89182e29c860a931f00c409b853918b6182e6749104880314e42b9860902e61002018c8df0062263c30588d4931f072409b898b935a1b04307c705157a1c043078f09131526268b787ec8c1704dc20fc8db03562382144c481078228e479088010bfe17f420f403191be23540e4803111c2182c5ce87130e0218e4462828911b11f164408af71be9182e01881c911c206ce38987050e020db41b7866f005900c609b803111a904de46b81c9026e262447081c90b5a23540e487c50366228c0e4871d0f8a16cc64c88c510f60f84292886306b60644571807d059e182a3e9c2e113461f361e087d304f220a43f987cd135629cc24c47d387820abc156804b02a61f4a3e2c1c90f8a263c45185250b6621ec46288b507c2120469049ad9e76131a4c7c1c90b5a04dc4c485b320e20b84629898f1cf613b427280eb0b0a301c0bf88591ebe002c01f8ff4931f314c78784cb21c61f7c60484e722de10442c2850701ee31123e2c1c90b5a235209bc1c90e3a235c46f8ee5026e2382144ca5f109e20020d9c9a11e56207a09bc8d9039216b42d98ee5026e06cc1448649109e200451c88788513133440f83d7051222a451d8320851317c43248af314c620041db89fb1c12396a09bc8d711be07242d68ee50b6604dc0d9c8ed210a229209bc1c90b5a16cc77287c516262e7467183c1095a1a0c09b88a910fe33f4007835b059e06ca09bc3c10be2192462f8f2f0fe61fec1eb83df07b626b440587bd09862ba44c785c909a204dc43d88a30512218a671cee511c12c4e45d88b710ee230c77f83a28f8b22d446a83c111c223642f8864908ef3c84462441f93b63b2c589428999c60a2420f87c508ed3cfe003808e9d973b2c24c4f3b89863cae73d8c089e2b41344764eff917619244614ee583923b4e3888b2f965e1c12747c4fb17692af63808e8f0e0918a63148abc9d9f18e43328a5f005a3d04402883b0d7a0b1c169839d025221ba765c0e109ed3ade6148bf09d3f) (ReplayFast.packedGroup 6 0x35f427646df898639ec27246cd844e260a35ac44107a91a9e4a78bd88cb71b7c7cc84111cfd0d8e29c8a2b18ae13aa144cf0b227505a60b488c4850f0e7c1b48e24831f337436d41698d6a17fc1438289031e0a2c617833302d20dac3538ac9062905a646b88b505122a7414388d511c2237c292816906c623620b4c28711aa1ad42ff8481031e30bc144865b02d205fc00f87d2831f0a2435a85ff15a2235c0c78289153a0a1c45a88d511c2236446f83638c9217c4791418f91ae22d41448287153a1a0c35a85ff0902223c46a88e111be149413d87ab10521dec3cd88010fe605a443d901b02c20b240c787c103620af474b8363126905a654e871d04ea16cc1758be90f8a257c749800b1f5a07e40b4861312f50e8638e85b314050a2614386b50bfe0e84144871306d61c0c31c86af211222d446b8f2311a91abe1b5871306723c0c27f8be30dc10a26143841f07420a1c36988d7116a235446d898505110e8614386b50bfe3d5c76982871eae107a143c6af1dde1abc17086b50bfe0a2c19982af185e05ec5e382870e26444c1b5879501561b32143d0df0d6a17fc3578bc7185e05cc0bd82e105160ccc15787110482033c46f8f4311ae236c470898511b221ec00585eb1ee627b41d0853b081a0f1c5b58287050a1ca41da850d10461d3c1eb836113711c46199828b14a232f4010890d06d20d9c07a802d0dfb105c27546af8d5e1c742d68cfc8d5f235c35a85ff0d5e1bf43898eb706d61c1428c8c33111e09ec56e46af91ae22d486f86fd111e236c47088d911be17ac296848104f6323465a86af1b5a0d8c1b0850b109213c42798ea88dfb437c35a85ff0dfa22d446b88e10d6a17fc39e8293052214e4558800b0a12106438884ed18af031c6d2473d91c2437c35a85ff156214245288f9d197a0da41b3802d082e1cf2558cab111b51cf627284ed018e141a388c419168e315c2ee46a78e222ea2185c30b09d61a9c359465b8516151c0fc8f5d2022196c01680cd06361cf419e4f5d8cba07dc8084809901222e24c1c6371366260a37dc51b0df53d3e00e801b0c653d2e00d817b133d3d0e19e8021018e0902528c5390c2e10448c38cff145643cc2048a509e7716c41728e649e570a2c19e8e69055e05ec03280209e4315cc017856e9e17138418c46fd8a72338c78283730dfa00b2782cce31c1a3b2c01646fd8a3219bc6b284170e02265c37e85e497ff36240fe43e387c62ffa77fc0811d853bb62f385eb11b214e467185591dd934662d686248c5334643148f9895a32b443888421211a00b428d87049ddb00b4772c3731d953b4e72a908d1d9637ee0168ce399c60a4c0678dfa9d9703344368ebf804e146c37d8ebb883202ca671c67103ee338c2a28eab8832179272ac5191c1a105c337892709da16144d98c5186221782621c5851365189e38b86271ca92c660418c429013202446145ff8bfe23723b8c7150fca10847bd8f410ee11f9638a8b2e8c4b14e43f245ff91ae17fc312888f11462c6446288b501ce14244708c5910aa1f6c80e4c258b5a314258cc52d0a4a1aac07385190a360b8472987131d7623545df8add91b639b44f6462591ae039c2848add114502b686f80ad0c492b7645a88c509020a0c7c944079ce22b7420345ff91ba17fc58c88d7114623143548eab0a4a309428488e11376236a612c29711aa16b41908be98e3a0bac13a8c250a4204845f44eab8a32146c7554ebb9cda232a755c7130a5a00b41b687030ce22362736ce610059399e3528bab97561a7a58cc8d70bfe231445188b50a122c62730c36d1e0939662758af51c61394e016836d0e221dc2351c21f0d4538ee003800905292c6613e8b188bff039c46e41638bfe058c4d442f98bd60be2714cd3f1cc1015627d80548dc31b846184da1868e3682704c2e31fd52f363c58bcc839314ec0e44df5a042129269bc0cf1a6d2e063c58b809bb70d9c75d4241851609020a8c29102a1015602a8a608dc31b847d94da783223dd26d0c01b1ed936161458d849b2f0a5c6d34d938a7236826bbc36721390e3e1c78c8692f7007c4bd4305803e0c12688c4a31a2135a60048ff09a7300247b24d098a2a3d9a671c6711a7108fe137823e98ef09f480c446188c23a4a639c1212291308e1469040979b089c6c94bb788863de2590c53d18ed2a6e1c18e2894e3151c63948198e2a2062536c53d1ca5298627d84a494bf11a48344a55851a3eea522c4a31cd9263629b8d6892d30c248d64931821e46d23c5c2271cb11c2e30a8d0681fb03f405f461f8c1a187a019c03315690dde29c86150ada2db42b7413d8a72185409e856e81cf039c38c83768d4f0ecc2a44695886e18c21bbc0e7176a039c01884ff0a022a3c1bb8d19140e088c53885750a762aa21bbc0e700620ddc583862486ef0ddc073803120e22a3c54b8221044a13fc4ee82eb170225a40e94677843e182a307c67711ad182e3538c2308f50dde0738f5701ce00c4385860b0d961c144988eab15362a5c1bb846713822954373460b953a039e0738a6d03c60bac170907083c71c4c30787010e0a108434a41c98ada2f341da40e783c629b407380310d961c7453081c91aee2ba4554860a83c7298453680e700620724365871d0d9e13440098a5f03c334840bc81df83b6075c13481a68393237c01886cb0e3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e5c0fe49478d660a447e990e29123068c43ece23005909462cd859504a219f2435c5ab033a166a433cfd11c7d21961f78ccd1c7d1f76073895f1af51f4e31e88ba8f8b3434470419f8b2e067c0a391d68f83167c71f814723a90a2627f8f99151e140449581f105111e4e2cd8e730b291ce623384630b291c9e2cb846b0b350c2e185886e8c430a2c19e86210c65172629685c88d231034222460f9df21952304c63914d5178e1498a468b8b231c47191a310f916265e886f48acf002466044bb92be07cc0f48e110015115e17590ca880314e40f88da50bc50f9e00981da86c7077c4a3856c868709ec775430b90ce21ac0d5886483bf15c4112856c834706640668ea310da002a0ccc02700523aea0b4c2ef17bd039e0b4805f0a2a36bc07340ad8052258c1b98ecb185101ce428917a80bf017c03980e70a1202b41d088e111ae455446c40ad80be05a403980e70a2e066420f8719152e02b46798c9518f6068c547878b04420e7c175907083471b9c1a586951cb10666039805f02d2039c28b85130a12437c47090e921de0bac5ef85b110aa13443c9801312f622d40d1815303ae06640ef41a39e3e1f1444788a310c60c94775405f82d201cc07385170a26068c185871d0742325483882e118a626dc51d84bb005a017c358828f001610643ef918708821f7202fcc4d0fda1974136800b00be301c63d872704960e72185cf570346107a143c893113a226c7998890834701cc0d183a1184a16b42e241a38a721acc03981a320e20b84629828f050e316c2008da50ace0d1c15a80f5139d0a1e0b4807301ce14e435981a320e20a1c1478c5305c2144c36784bb001610643ef8cff078e15ac4d182b5148a4592143c2e114ce316c64b840083473d5c13c853900e6039c284816905d62f7c2d884d1002625ec8ad826903b2076c0c3824904a2054c2ef85e7034641941434307864a223a143c6d91092210c3c989cd22e6230c438889d00a60a8a0d1c8f51216226c4378a6322460b2c56a414b84a21792039c07306c60d0c28490e90e3a05a40a58d7722b5052e0b48073050e0d8c1a1850921d21c7464a851707ce0594047851305e61ce40a581a322b60d9c136858904aa399c1838e2508ae110c5d0430786ce0c2c1838313072e13ac3638e7b09910c2e0b286b3061632043638dda8b130d9c31c824d0c120c7c2c4831882970a4401686b306ce09b40f9814b04aa0c5431c831f0c13238453486f087cf05a4039836306861424874871d192a145c28990370b5a3bbc36586c9097a0124005915b0a760d9c1368cc1155a1a941e3824d08ae2f0c62040498526033c01680490caa03cc74343b189a2130a1a1c609050e05a4574858506c601cc348816506860a443598145185e183a1a1c71d192a002c1d886b307ce0da41b3834287cf002c38e8a031c4a023c56c84cb09da0f9c4b48fb48d2305a438e8c9515d216b43658ad106f60da41b3829b005a141c5468ee28c130a1c0b48ae90b0a0d8c039841f206e0ecc304853b0016033c75184ed06ce10d40fe8f9d1491182681b86b3051605f42b78c5b12a50ece221863286c70a1c0b483630c120ecc3488a2b00151a4628b8513206a3a9a304c16917c628ac30486111dee002a1b1c287083e05a4143903713da294452e82930c12145c289903502d20a1c81b89ed14a2297414986090a2e144c7ce802d03ee002c18c841909be0d8a304c169171a2ba2143c1690e32325403986e106d2437c7ab8165011e0d9c14383d720b2132a143c0730dc20d547ab87d3153a01cc3708355152e179c86f8f5711c243643e08f2f11ad01ce0b4828700e62f1c1d0841e80e705a414382eb0c12144c28b83a10d22107c5ef85b1206e134425e84bb0026077c0bb8bbf00160a4c067802d0caa012419b80728f8b226c13d87c4977f456c1b3915b039209a41e381d91f3a008412480c706311f1644d8ee910dd1a460b483a1050e107c0b48a2b05d62f7c2d8869109a229440098f9d03be05dc01080c722b60d9c0fb83188c1305a4175828715d218245df841f0e3a09d42d987c4977f05a41758ae9050e30cc5ef85b1206e13440098ad106ce0e040d381d895a305a481b85851d46280c0478ad9099613b400580c707620ea428384430ad9280e0148027019a02cc0fe8435188118260b4828705d62ba42c28a2b15a22efc00986090b66280a304c1691e1e2ba4621860900162f8e75380cf17b30da41b38a0b005918261d88608977f05a451582871866297438e829315d229445c6c5071703031c63084ec95a305a4515828705d613445688bdf098e3c3c044800b15d20ec46218608850f0bac38c8a9706723c0c64a8a8f170209bc14346e18e321b847814ad18b66260a534ca6915e5195632a831a8767151420c915b0cba37f21d8c3b307622b425bfc2db11ad2dae2808a26969302242644739918223ac1e0873895e71b6456ec8d90be22352568d0e309d92ac613581d894570a445bf4a038306077a4f6c5391a3218348678b49171a456c2764691977e16cc4c180130a7234643068a5d219e2d2414885dd034e1a440ec49b985ce299a4c1c2ef14cd25ee2d882e503c1253e46a88db1047352c46c480389da3c7427347d39172230c45d90f915e51f0647188e510062bca3cac6e9088a3e623bdc46309d91cf62068f988e23) (ReplayFast.packedGroup 6 0x22a43648763198212747fe48a99152316c316802e915312ac2548e2516a921f6730802d0fa7146450447c18dc21f0428c800b082636bc78b47c18dc21c4c73686e11daa1f04016845785d61c4c1b6845704d21c141ce80ef18f51f0635984210dc23b54389802d06da002c38287030a12145431c824707ea1e5c4f882950d5e1d8c1e48cc08ec72e743b1908910f6235c576888f10021fd453247978b6e32ac62d84dd0956129471386c71fb5108637087130842394a3a8c3e103220b3c03e8ed715c51b86389851b1c991b363368e4e8cff0fbc3c945d98e720ebc3c944bd81ce246401743b187d60ec45bc44b9913e12e445288a907821d42259c66d0bc9034627684e501d603421a0c0490682146c6d743418092039c389836b1b5e3e8486441bd801200b41f7867518e9067e2a18291005a423433a819e81230dc47a940718ce60fa42ca404981ce024403885410a8614fc02480cd02420eca024c0e7037a169c03880910e3a26dc36586c905da35ec26b8513097a01220dec0e700e214dc29f86b1012214240de85131af6033c01683670caa1b8418f88e111be2bcc42189cd0f8a1bc20dec0e700e214dc29f85430a821ac40488c550016033c33f8a5109de0d544bc8a9706723004524407181ce01c40de80910a2e0d021d9c02700160a4c52843418e3a169c6748a30837b039c04880710b4e2b440de81ed955600b20dec0e700e2169c56c4071812201c409080cd03da21b407386e1037a168c359829314d2002a0dec09100e2048406681ed10da249408a811f0a2e039c1a08a5d0526002c20c8971037a0ea42b8856d198236943c582eb1c6e0e542e98c0e837b1b842cd8d39076a0bac1e38bdf1f3a141c26b839501ea06f40584341812201c428b81ed01ce048437080290a120ecc1eb83ef075e25c427785851366177431c8340876702440388121019a07b443680e70dc214242ca86390966002c14985e30f2e176418f897109de237c1d988e08967106453183b487672cf4378434191c2237c378885510a61f6c4fd84b31d8a23520f6c09100e2145c07381ed005200241f787c083db039c048807102421b8408a802703da16ac2d18a4716a61b0c10a81fc83db0244038851701ce009c09080cd14a2253414986e10052142412883af12e222d42778585076621f484488e111be236446a8f2d171618f482e407180e23d5c04880e703da168c36687d3068200b23e9c0e7012201c47ab81ed0b461b340168f570b461b342d5903e83db2b443c98bdd0a4101c604880e700e21b844b1836709be00b46c781ed08d24294568407181ce414c0738be715d2168c316802f211216ac048850911c2237c578894d0016033c57d8513005a195418f8af3108601c44e686f113360f043e94afb8a42315481f4af1800e24840168af11fa61482578c3671f2e0ed4271840d18812ba6073905301ce2b660488ad1034600b412685e314cd2b46234846d0b2912ce466905d09652466220891894d310644b88c430bba00bc2c587de8d9b388c33681f70bca138c20c86cd0c1d299e2908fd30f25298e88a897094a32ffc18e4243848e090c2cb424d849209342cb47d38fa622f24f6c0cd1005273e0f886130bbd1f061488009000a009c1b4867d0f81266e67a88ec928f002c20c88308c4f033c4a3895e8123039c313802b012215042a1853f0016033c4af84ed086a266c2c2850703fa03dc524499b8c4e024407385430a82002c06784ed12be10d429f802b1f3229246008c308683105c1a04979a112238446f86d7108627343e286f2868319ac4cb40919df602420f6c29109fe2a3c7cc81ed0635024604883410c4d254e1f483b486832f5c35983410015251e5788afa8c4f02441c3c3692069068e3c98a331336165a09fc6551a6d0246073813f0b4e189c75180911af629e482981a2812304fc3138ea301ce169c6bd80910cc216541f490bc8123189c75180e70b4e1c740d18291155600b406683170d960bb41c3809083471c743138ea301ce169c0d187dd0b0a280c016826d0cc6399a448c0f709cd1f7627284e7019a1e4c1d7800a83473a8c4488b81180d04fe07386e11d4604fc0d1802907da130c26584d1011d068e073905301ce1b8409f8ea312f2068c3ee8f0f12a6251c27347dd9d46039c4488c4309ca3a4c2e88ca683471b8475185a3206e251c7e984e7139e094209fc0e70dc23a8c4bc87dd034604fc77d897901ce002c787892187d2248209fc02b0b0a168c39389ed076615bc2b6813f087e07f460649ed8cd6252465883e9001525e66bd80e68347068c148897901cd068e0d180e70dc23a8c3ee8585076621f484484ef140600b45f38a510b56237c46a89ed0dad294684488d911be23545c888490fee060c52880711d120f046a94a5185d6067413481d290fb168c2b7856d04a20ea421f894d00163e745f941a38fba039c37081a3139e310c43e49cf8dc222446d280c71c6e175427646e18dc2219638c8a048fbb039c3ee8865139e1392523c8df11aa422418f833315e627b603883c11169273e01584670e72102c23185ab1f3a39e42cf486b8686218a432c95f01ce139427380cd10ca00b485e84bb12c638441d7833504a221ac18a85a31a1618b483c486589ce03344af80e71d2621924b1c7191e05254e2c2800b1fa60ed421a85071c6e)) (q (ReplayFast.packedGroup 6 0x2b662e38a690a6e1acc02a817d00da13942738047119e1c24555855500152aae00481431c6a10dc2b94a698aca00ba523c4e50056009c5cb8c708b8f01542e38a018cbe418a4c3c0290232200c27680090a820ebc6f845c780da22642e3484189de21024b4c36d1ea5171e02a84e51a3a1014036817d0ee2171c31c88a9919e1c222e3d08920d620d440688d90b8e149c46a477194c601563b88054908f1c54724405580da015433f8847113313bc27d88408ec719d40ce85970ec6167233fc5190a3606f429b8969079219fa423c05500da146428d81bd02fa261c291854107de3dec33a800b1c9616748448a33033a22a41db8d11094e13648ae9031205623a44838883115a211c44c498780aa146c28c817d0cfe1e4c2ec83a9170921f68bb88a280ab01b402a84ef09f605f442085370b4a146428d81bd0d6621f4005828f11ba322441a89fb2186237a43ec8410792237442088df0d6e20d44fd86d72186179c5cc857290834224123d14f11b9015628c851b00aa00b20c7c5e917dd015628c851b037a05f403680550a8214dc1238df51d06002a02ac6750a32146c0de817d00da0154359855507de063c71f405582fa015403685190b7a18b4890802f07de0ebc5c247d39abe241a02ac5190a3606f40be806d00aa1acc22291210b7a1554005818f8082011c0c74555800e0f244df8294888b297c1d483af22ca36f20bec5550fa605f4222836b1c151a662a08921005911be1b88699001511160be8c730e2a28020bec7d302fa02442228537206e1694359829308de3dfc27c8b950ce6002c39ec6b3051640dc1e4802d06e603340c28c41043615ca237c6b305260244273846f18f111160be87d3088a00bc68e8b0d0c5911163e9806d0b7a05f40488445172a19cc63c8802888b05f4048806d000e00242a08921016600b42068373019a294437f828b1f3a09bc523417d9ef6111429b86b305160a4c03687d30b4a146c28c81bd18d219d41b8800b10fa0f2425584a500961364057806701561cf447d817d0ae6210446e48fb866a09941ca48418bce2104271840d130e3102420c28b1912321c13c883513f612341da84eb0b1e0c4c12a82650042107446d88d911be223c4208d3d15721e5619684f48e7b281c374873d0f29111628c87d300da16f42228d23048e3ca2222cf7b00da146c28c81bd06e221f4222800b019e063c74084a4888b01b41b8887d0fa616f433a8c690a8244841d784eb018e392c31684451f3a09a47c7802090fb3dfc27c84df1b9d1f4e43e88791a3a21a428c851b0fa607b4691865f0f26312473e800b019e3d8243cc537079240dc4a586b290d302448278d1d10d11f4e43e85190a362e6c0cf8d230f26150429b87d3239d17c647d88e9120e220c2f88527172221e442440718a8201c2532c537206e15b40ef86b3176e38444a54a638e1e3a3a524c7390a8611ba43ec87d01222e54339836b149231e44924a4990fa2e5433980911492294e63c84e694930dac43e806d172a19cc31380911efe13e419a802d019a310440184ed1b1208541d78d39148f28c426c8fd6946304a45ba499b88f61a822f8c8fb11d217c448349799e8e0a824b4c51b0a3201b429b81df0ae21e4c5cc817d1ef6266448cc19d0a3d243e3878f0290fb21f41b585190a36067c454c06d0a3612ac25284d9015e02ac02e8f7b001615042ec86b3048613ac4b4839490fb0dac7bf84f909be31040f48f7a90f31fdc51185531912058444c455592aa28ac67182930aaa002c7bd8eba8cff146428d867e90d3150403880b28fa713e427d8e7d0c5a00bc3c947c18e12046440184ed0f2f0ebc62447638a820fba37dc5410d651b2610090a68d5f413c24e8e928bc7134c0b445558a3219bc20b83bb09da15148e544578aaa338c22b802d0a8a146433783ba8aab00a475f445799c61bec005802d019e1f4a210c00700120a5462643f789a639d403482e70aaa134c173890f005e1b3a15ccd1d1c561792123ce2b005d063e71c84aa80db1c4c036818f03c7146451a418f8e2601b472486e1005901b63578ed50e2601b4291818f0a3236bc382870103c600c41aa86390cde119c4f88e17124e13b478f82c705d613bc05e8879048e23d4442875110dd091e78f888f0572228a0c7c3f700da148c35784210dc23b54389802d06da398422b87050e063e3458d85090a2a091c2f1902320ee063c4f88f1f11ae2c7444783250d92439c36c46c98bd6232c43f875110d1063e8118c5b1152012c7138063025a3c7c1ce839b058e1b1c18f84a509de063c44743f78dc21c4c1fb85191b5e1b221fbc7c100da1abc21086e11daa1c4c016836d08ae1c1438185090a2a18e41fb800b0a7a16dc3b143f780da1c4c76a86e108421f04016836d0e0a14541fb8703048e18e428484570d5e14ec3cb876393e21d8a357c7130d5e25fa3e0cc3b00db1b8438986b30f820014148806d005a1464364c70108ce3c5a036c7130dc21f0443e86b3052225fc0a1828d000a108476a836d0e0a1c0c22b85090a2a18e4123806d11521b243b1856f0ae23d3c8ca849d04a501b6713806c90fb398401685191e0d1f0635986e10e261f04023887d123214646d4870109f2294a48cc7130dc21f04359804710fa0a4c4bf804116c6001c2108ed5005a200c1b685090a2a1c0c22b8639048e) (q (ReplayFast.packedGroup 6 0x1a6c0058291005a102c5e741f3940e008437482230add0156020800d09ca39ec27381e9001a13940158b97004e31c400684e500562e5c03689bf06da206427380410c4e031c25d80551efa12ac25283630fd616ec05780ab04d223ec1ca8e1112fa002c59091dc80ab003440c84e500562e5c03689bf0082298c35b883b100a44fc41a89fb09ce189c1b68027095612943f580af015623ec708800b00aa0c7c84b41e9a33a1b7a0d1c06905690036006851b0a3201040368171843200b4333871504da399a0b2c45311de232c8d1887e80ab0a4401681f3211a0c52006c06d0a2a010428c83f502ca00342778f7f09f213ec26e8cab00aa237c46e8ad9122a268c0bd81519662002a02ac00d09be3dfc28c8055211a0bd202ac0410a2a14641fa8165001a1374655851b08de00b2021c8db050607a44c28254801b1454036816500aa05c468884a709b23ff405e83cb0792010462d83b702a2237428d85190a12068c02380c5008600b435980210a46158c2af836d134a0994613822d04520c7c00687030c723c7c12a88f1119a40ec6a1892c84ab095435b88df106a20ec41989fb0f4e20143eb8bed05fa0aec465425584c623ba006c36d11ba1be412a838d0712061c058800d052623c4466903b100e15fa149c8d904c61adc31d8a1084c7224c47a8247859a46a2116cc2703ba3c7c15f81e9860e237a0dec893064a23d20d1cc6300163d3c29e8aa2833f0e648c9839c82e301540b284ab22ca14640b880090a7a106c3598437104d05c60b284ab0a2a01b425284d900ba0154005853b0aaa1aca0a8d12b02c901560b2851900aa2e6c1e483cb1ffa39fc0638021001605c4846853d02a101560b28f7b206e145403680410a320fd41b884ab094a136402e800b1efa01520b2c06d1132059428d8515008201b40cf83b71ffa06f45ce81a2837b2bd47188d4118c5067e0b2806d008214544df819f2112237435b8c27106a20ec4fd88050f8e44fa0cfc16502fb1c3c4bf416580da2264036804118e605943588f7b02fa0edc1d6854903e60c5418f819f11be478c35b91bd1069067e0b2817d1c561d320bec04102ca3dec358806d18e631a428a89bf0956129402584d900ce243c31688dd0d6e20d441d8791100a419c13d82cd0542359c0a9831f04ce2d6418b416580da01046398b9d0a2a05f437c8165076e068c6ca86e682cb01b40208c7302fa146433d851502c905f60368041173a14540be83b7033e068e84488dd0d6e20d441d87f5100a40942a888e311ce30d4472419f82fa3ff40638b9b1cfe0edc03680410d663d5413183131ef60f142f38631044209540c388dd173a1adc41a883b0fea20142a888e311ce2504472417d9ef601b428a80410a3205961fa80550d6605947aa4055876a138c2068c4103d2117c0104041808201540be8515033e11143d9853f1252139c467811914d2068a0cfc055008214543d985c702fb19a429f851501220eec34740558082145402a853702fa197c2d08bc514f21b240d1417d80aa14dc020851502fa19cc33a819f037a3dfc27d822d0e66077c604849d098d08b6020805502fa19cc33a819f0a2a06f427d806d1efe13bc29b8a690b1634242708a6f02f615cc2f38246837b14dc35984e509ce3294555804718e23f4c8be419f8a6e1acc28a903705260a2c7e9800b09960f24059840d005a022c532882f0b4a1cf20bec0550a6e1acc0208515178a05f40cf84fd0ef625a42d2836f1f7e16520cfcbc50a6e1acc28a84e509ce291c4678119008e00b45348a4880ab0154020865f0e2a11c2065c8eb113636dc44240718196200a02ac05509f601b4420405580aa067c020851509ca139c68e8c711cba045c6bd89eb098e0fac00584cf1c6a007c359828d105d01560cf804100aa14545e286c9037a01c482788cf1c3613bc1168f7e837b145436489690059067e02080550a2a01b4048886902fa19cc3138d7b033e3dfc27c88dd037a0dcc0668d8905ea3e7462082791fa60854265859b00ea04440c38395058e37720dec6730d322664433419f89ce1f74066819e82fb14545ca405580da2264020851509ca139c68e805502fa162c8be8c9e82fb145445440558a2a139c04880cd005a19cc5ca404180aa06f4020844500aa05f402087b308c219a429f8929119e0fbc5348594808301544aa86690a7e146428d881b0cfe30fc1f78e3f14d2010425541bd80aa05f40de87b30b8f118482787b3119e111633487b30a7e3dfc6b2896915d506f67bd88470a32146c0de80550a7e19a440d8f7b02fa01b42e383ef088a001c20c8aef128d171e8498792888b0fbc1d4844514c1015602a8a010ee2171c29b86b3130e01540be89690e66139427684fd1efe011c5bd81df00520f2469189131db6166a399c5370e722e5c2b68f4f06c51b2601487c0845b1c241aa870100da18b44b4836f06f20df41c08699005a08b43648f170016150c39c46c9800a1fc4364422d8c5a08b439c85230d62150c66282010452054c4b6890111d21ccc483422d8c5a13b478b80bd000a08b4100822902a61f4c4b6c96d15b32a0c86149139af6244c005498780aa05f403685c70a6e16842d286b314d22b6427e877b0ce63dfc35989870bce15cc5cc817114de011c14a498791ba13ec5d2477b80da25a438489871db600b45bd877b1fcd) (ReplayFast.packedGroup 6 0x1fd41eb84810cea08ac46d813d11be14dc0de8ab91d4a0f745f6859f10f613cc0c382d101063b744a2421d801a22d20dec5a50ec5069646b83e52341054646c88d5111e2d7c43d413d929e22d2074c8b5160a2312021c04309d902f601484171e2d02b64378dc510bd01b616682d310b901560bb81d28087118c1d78802808323f429388ea801b01b446e8055001a010403680430cb2086405680e9017a14e4306861f0c4a3d2c6058b7d0e6a1bfa074c02901d213f47bf84f9180e33bc23d86a1042a087c10e893f02a102b600680430cb20154056870881d33a4c27284e7082203046039162815b00340218659008201b410c80ad01d20dbc05e40e98a72183430f8aad0ade177c350814104d61f2205ec043109a010c056804100da086400680550cb202f427e84f9180e11ec38a869c817b3a4c8278c70815b015405e407382f63392021c055001a01041318073034a00c402189ad18a6133c09e86b71076201405680e9005202342778f7f093a069c1168639037a1adc41d8805002609944738525047e2bb444042659d322352116c36f178902b60068055008200c462980ad135a133c00980e9005202347bf84f9093a069c7a0823f045a2f1444288eb0c722ca209ec00d00aa01040188c53015a26b447888f501d200a404684ef1efe13e424e8e99045a238a074c00d00aa010462989ad005a3c244948a0b0cde105c0688e0d001613f427c849d093e2dec6c9837d180a1fc2056c4fb1cae03a2021c07300da003402a81a5008200c41318271027a00b407d86ed015a099429c8043076e2e642b8404391b6228c14186b7106a27ec69f883b0f761e9c46283b90086113423a85110fd21fbc3f389430e5e38a419480db06ae0bf2132c8db0d6e20ec3dd883513f612344518d3f118a23541f085fb1d320efc36c832909e906f629c81de827b01b4006805500e60694020803111be13ec09e8e93209e26fa0d2c073001a0154717833b003e0a2c1b58cbc80e7098c006826504ce06f40d2866f005a1adc41a89fb00e6237a046ce9309ce0fc408b89c680e70034337804100aa26b42678031114601cc29c8deb011901ce3578cd109de01ca046c56d0ade1acc52783c90286023400541a5837a01041328055135a133c00982670062098c0068bc50e020dbc1c0837d005a1adc4948a0b106a13bc27e849d034a27ec4088005034e076416a88df10a23c6a0dec26504ce010402a8291037a237c31c8031091a0afa17ac8c51472235215fc6b71076201441a879113f6231443e88db1e3e223c8628c3d1472179c36a86010c06148c46a82938ade13d40a980e1054506f6020800d00aa0994133803103790a46132827100aa098c735427180aa00340208929082e034427c83f308fe306a0dec8f11126229c47a81bd1aea0b3442281530bce17ec68388e284cf0154531426580aa0034717826506d60cd45e4845684cb13ec30e918a84c7015400681eb8ce205c2074c4fb1c363a4c82783cb01d21c2a0b8c36d0e11015603688dd00da010428d851902e201520bec70f0a05015628d8519005a142428a806d015a0034671817d11be19c402a86b7106a27ec13189bf09de3dfc26e86d703d6179c2f040558a36146402a802c842f371c17f40558a121454056800d042e05f446f86b7106a27ec33888a304c601542778d9300e5098e1db80431189015600680410a2a14641fa87df00da085c35b817d11be20d44fd86710a3621f42f3916b00a9085e28d85191bf502b602088d680ab3a1400540438d6e20cc3eb883b100a1eec1f08b1504722b041fe8d430072020c354844f1d41003603688dd001a010402184ef1efe13e427d8055042e02b44d68031093a08b43f28255a112453a116c17b122a077c29d8223a18e002a10bc04309f613bc00680ad11be1f9456c416584de3052056c06d008613ec02a84f91efe13f4277800d00820dac05e8bc51d4602b446f8a41206e002c29d83c918ba077c01685bb0d6e05dc41a873104cd01560b2804309f2268c27d8055008200340188f7f09de085c40c871504e6182c2f38225218e088c31c8665005a0dbc1cb82c70d7620d441d89fb100a1b5c8dd42238e2a1a947338bf108b63c5a10bd095156e179c844817b218e3df42b741e984e205d40ed4165808613ec02a8041001a00c427c8f7f09de059438a82731e3e07a45a5860a83d31c5440c88f511a223f444d83e10a5a0b3435f8ecf106a20ec4198e670f5620144998447090e17342bf4165808613ec020805509de449202ac06d008613ec27c8f7f001a01041b58335017a0154310828b060a0c54251821719e216ec35b8575106a20ec5ce88050b8a059484a40558082003402180bd09f613bc02a419f8e2a1c1202ad095111e0b3435d883513f623645a888da8087003402084e509ce39ec0f4804100da010c10c8055001a139c27282230e2a403c0cf8d11172e465454684a706f609d41bf84d904530054058419f801a139c03689bf0b721c5441684e70e0e19945fe8c710956129406087eb015e067a111c043001a02f638a8dd28087010400684e51cf6139c0f48055001a139c05e84e5008201b453182230452344468e8433094e403c26c80431346447c6cf82df002a24c405840438086309a114c041001a13942738055044631c461488a884470dac4af80c7019a)))) (q (q (ReplayFast.packedGroup 6 0x9ec3d58bd306562b820e7c0fb012602340d280ad06d62f1423384e509de1adc41a89fb11be3bb436b4199918222ec55c88bc81f702b40468093001a03ec33784171416383472a8997018e033c188800b180e24fa07dc08d012600341b58bc50cca099a056cda3015a023404981a512ea077412740ad811a1c3c0f1408d834a024c0568091005a066477280fb039e02341324247876e126a046cee5001a022c4e3808d166a0fc20e7c093015a06640d28091005a3b9407d836f039e091c132c00d09b626b2123cee5001a022c4e3808d07e2067e2c289b310b106666d180ac81f706940488291015b06940498091005a09943828bc501f6024c0d2800d012200b40cc82710a6e02b40d28093012200b4132819f1f860fac7fb824711bd09c60d28093012200b4132800d1f86099e35b88350fea04f2132c11d0232010c4e3419f834a09920ccc9eb163e130a056c1dd015903ee38a867a815b0694048908b001a00b4066880309ce00242c28a028127237446281a5033e066414480fb0cde02443808e0d07020df40498031082e237c05685391aca15642f285e70282340c7ac81d31a42321c35d8835017327ec43e40ad833e066414480fb034a024c33787010e2a237c35b883511ae09c400688b7117a3a642778928812706940cf8199051203ec20b866f0052003404887b30a7e30740f18a0106aa35942f285e713820df41bc83830282340c7ac8b170042165c28f8005029a0e3c26a801501261ec435d80b91e3e20cc49988c512b602b442e40fb918a0244575800d033e066414488df034a024414888b511ae073c24088a3005a236c14180fb0d6e20d441d883313f61eac40289330fae14bc298833b05aa190c133433b9a7e344c71442d5850619041f18ae504ce1c840ca835701020b12138c48104e1073e38a81ce85232bac3d94147828e0682144cda3033d08ae3378b9483330dac0cc421d92ae141a0ccc1991e0a067a0ccc199033d07760d2833a833302440d281dd0cde42340168199019a21b4353800b12be196c2ed828883bb069404882d50e121c040168417124e13b436e8c50833f237410e819f001a08aa0cfc8c503ba0dac0d2819f11b507760068291043a22d41b5868303b908760d28a0111b60a4410e837f06a60e740d28a01034a003446288a311b2120414183b911aa14dc1ac82d110f616945b08cd90e663d3c2208db886b317ac14184810d762bfc4228835106614cc29a8329064e27ec49987d716a213c41b983590fc50ee62938dd4873b0694500824791462364447824711b50d4e1bf821d034a0a440488b950ce60e74199828b06a600b21cec8c5034a28041ce8091034a00b444788db019a0b3477684e7075b20dc35d439d91b223544478527037b0b340de437f8522237a1b9c7430e7e1ca413380811ae50dc605f82fe86db150c3f64353819a0dcc18b4291801a0a440d2833b0bfe08ae46c86b7106a08ac45a433b8e1e374a183c17905c60ab2115c8d70a5a08aa16ac3730e110a4604881a50e1e1c1451a8aea84b717bc12d868684cf1d2c3908081096d08ae4628af9114508662a1819b0e4d07ae1e087ce837b09ec57f418f916a0f0446a4091801a06f446e81a503d6069440c809082e314dc7a8409191b60034048818f034a25a445181710c7208ac45a88d70d6e20d441d89fb104a201446f88d91a7e2fb45a88a2121420ca4183418f834a08646d1818e84332dc410c418f834a02440c78e4b049f1c3c55e418f8122093c4508e4b1192232c00688b30d6e20ec4028835101a1fd42968e0f0506190470387ab09061ca43e1912b119a383c4638e13031e11242034091834a206414881a504ce00340488ce3045622d446f88db11b226142968dd710f60b545e3888f059a1ae441a883b13f620945a88bd31a7a2884183c4f10e810b5646f88d5109e2a02148c1a50122235a127c8dd034a07ac0068291049e22d446b86b7106a120446c8d470506228a138c8a311aa14947c8424f834a0dc412786670e11093e138829119c60dc410e81dd849e120435b883511ae20344fd88df11b63bb446c898505aa17246a3831f03ba09e418a42d591be236c77686d8849f093c46d42bf933e05dc0104291834a25a2138c1a506da0992133c1a506e209963878704849f1adc41a87f51046235210cc66704321c3412782450d3e2dac5da424f8cce1c34383422d8a7e177c7b586dd0849069628d8519005a0694116800d01ce093c3898e2084c714fc2d586cc849f0034073853f0ce2146428a824f04962fe479285e4845b1454462821d034a338c28a800d045a17fc115850911ae228c14186b7090220d441987ab0fae14c464e8b1919d908b646e8515118a1adc10e8481034a14fc6d1867119c6146c28c8509106a20cc4fd87d7193a33b41eb807517f209242ef85e50bce10642718e3f11be21f4585828f1fbe218a10fc61519861c2a0d2c00d034a06f607387131c91069646e8515118a06f4006836d045614240d28a9d0cce1c541368219087a1a7c45a80ef058e1aec10f88d881df0e5c1ce8f9d1346089c0778352843f120441a88330fae33b464e88d70b96351a0d2c1bd0a12087446d86b7107620cc40287d719da069464e41bd8a2a231446e86b7043a003472588470a2a146428488d910661f5c6768c9d10761df441a89fb13b6) (ReplayFast.packedGroup 6 0x27c21f9c5a904ea074a072c3f30666039415c8443086e45942ac43f381ca0b7415782ad00c605ac00580e50df50ae616e8c7f13460fca072c2dd051a0a3c072800b0572124425d83c90882367416a8069055216ea25dc49101ca0ae416e8b610c5a09d425d8443095601a415483e68977124407282b916c218b46ce82dd05aa0084034801303d1124607282b9051e0a3400582dd156638542488b61177216e431882d5044a01a42cc863089230b741e48441177218c416a822500d216ea072c28b05ba16a42d28491088216340728bb91a220b52072c4bb01c916362d28441079e16a43168817154e03942c68069002608fa248c5ab092216e621b84430b71163e2d285a90c5a0b742c7858b03a209a472045b9851e0a34358800b076a3f4c4df44918b4a16ac2d4828b05ba16e43168bb90c620b540348013047e163c0e78815137e124427345b9934616ac2d4828f051a0b74072806b00d224ac010801304de08fc0ce858f00160dfc20a802d0b721c7c1b787b318f60e522dcc39f022603ba15cc0e505520a34035892b00d2018c16e800b0b760ae42dc45bb888216e6010859980262a1215cc53f0d9a007c21b8e41076a164c00981d681cb14fc07286cd05723ddc2c0455985ba0abc602878b0ab1160616e8f6f223e301431b86571c810ae607282dd1ede14fc30a892b1922186c5d78a8b056a313c132828f0016050425583a90572166c33581b71ce6049c2bfc0f902320e52072c2dd1ede15fc072859902fa24ac648861b175e0ad407c8265038e0e5408c83748aff16942d482dd1ede19b40ce85811ede14fc30d8baf0b3e357425540e58b5216942bf82dd005a19ac2cc892b19222a6c54580e5189e2874147800b082a31b22ccc5a50b520b747b785819366156431b457f85ba3dbc093892b05aa26cc2acc441095511be0c3846e8aab09d432b85a90d4214fc79c85dc8863195c29f86110d4210c42ee4549818213aa1cdcf9d06d20e6a299c5a7197d148e50584170a261394075866b0a7e30743e587bf125626ca28dc53f1ad914668b2901509d511ce14186850d0e11cc5ed90071bce247228ac9cd1266316425789c48a23001c7eb44e39a061792263cf7f1709130622084a4897701ac4954241894a129c220890c82e70a2c19f86e50dce26f4503862b01d6274c0b98240896f13c42fb86d684270a8414e80df04261eba24ec2d103223bf223fc72b1486194422a858088e3185429c8722857720cc499819105a220ec402857d0d560af43eb82ba88df16a42cc44618b66278a0eec48703b9117e25284dd0769116e7e38eaa88af12a421f8ba288a725e44754089811602240f6800a884b16547f28d7a8487109412186631755113e260811f0f25101e1468aaf1fa6101a226c5371962112e7b1859a88370f24255878b0ae5093e5b1891517ce002c1e4824f19a90fc62668e5b094e0fc420d8a2d0a2e130a224c54107522a92223c8c5090222d2222c1a10b3910f62d389b6884b090c550441b87e2293c0148a2c880f047c26144059f3247a21f9ccc500410fc62668d6b134100f62548fd7007a001c1f2c9a1210213221f1c5fd1d5d0f7e47b81911d850f7624684d31b1a2a4a1dfc3db07be247a1ddc5350f550ee62d586ca873b1ce420d414b9a06052a1c7c8c31a0212621c1c1d903ae09bc0c1437f8d620ed21acc00d0a41027e1748065013e0d4a008c00d00210d5e0b5828d069240b21a9c9a315a60082188c19d04d20762186c02b004e09a40ec8a3307290b564d18fe900410a4608e837485131fd433c89fb0a4e2e4456d8d270f2909c61708c7e84cf13944b88a6684cb0a2c1578e6900d6089401042599a3a428a0a4c1490d621c9c2cb866d0ba209564b8802c849f14e46d2857302f605cc7af8435004108ae5448858843b00340088a691cb6039a0f1c5370d65077629987aa839f237446d800d0a121adc41989cd22b223820d2c00d11c1066646183c111d904be3098c370d3d03ee0bd856e817b169466c40ad90be0d0c44440a584b21d2a051ce9508961a12046c6011bc5003604686e10019024e2d58b0681230ebc1f7400d8126023400680e70122069451a802c81271c4c046c8dd034a023404980fb061a02b4006812f0146282c4948539017a031410e40a3815a0694049808d01f60c343808715039e228c01881991a12104c26189c7025e2f141c0837d06aa099405280890146002c52a888f03ba05b40ed41dda096322467d8834839f024c0d28199138e01d407d812f011a0c345e2835501223fcc48a8fcf111e2b7c644419981f602b409781a50126023418687010e2a2f141c0838306fa0d54014809107ae118c1f6898b1146099478b84ed1812001484d81a7016200544eb888f0d6e20d441d8cfb100a2ccc46b412f834a024c04680fb061a1c0438a8bc5015a00340978417125216144d98f5a825f0694049808d01f60c343808715015a42240978d09080a066435b8835101a235c46c8c6511b50666046809301f6069418687010e2a04bc68484130986271c00684db011235ec7f1800b0b2a066c2de412f815a02340d2846309ca13bc12a40fb811a069411580fb001a02b40468093034a0dac5e28ea31afe19942338f7d09ca13b45f384ef018e223c283841d087e317409781990d6e20d44fd88d7039e240c47c852d0db6)) (q (ReplayFast.packedGroup 6 0x343449144b98fee04f2233c8e12112237c36c8843139a1f1455f4445805611121dcc28d0b15044e1dc84b909fe2a3c54b871913ba088408982e10e3216640738a05001a0e7e024907082270e7c1cb81131c490ee625c84ff151e1664073800d00920bb486f8a970e32443c3fc89dd0bce08841dc839f01563dbc23344b98b32039c00680490e3228143bf907088cf3c7c19084b8873b119c3cb8d790739167e1f58c4888cf119c33e8e35004e35ec2ec45998b321c644bf459989f6258a1dcc2ef0771163e18d865503f90c0e7ca8303175d0c2e18588708b1b235446c85e911b5162e1478fd3089516063a8888c8aff3c548e4429b8536169c38b89ff01cd159e01480270d010a6e14d8a270e2e159c54c40ad815a227a2b3cb6b053505360758e37062e05340fe42298452135a14dc7170dc61b9407b829b0cee008214dc7170d960e1414d45598e263b2225dc3c90ae5087e29c821e8897112c2ca4277851a09da171c2e318cd06ee03e82cf16ba2c2a068c2e11c2e012429b89b90026113c0bc80bd16c20c440dd899d1a0a433c6c780d10cf9113e004853d1889113629b8b56882b01bc15743e98e0630a41d7c46d06b10dbe1d4844c84ef0a2c147883f1ebd09161cc839f048a09da1abc60f0caa05344a543538012150c659426990f2330212ac7270b3632cc691856684a30a2c18d423f85062b5a116c4d305da1b3a112cf9d062d07e613d8ee8825b3a4c8e340ed81da04b20e8c1f90d19073e329835d0de5072e264844f0985071e2b7856d02f6283a0e1c22502fd06fe5688792822f1ffc48240f181e2045c61181bb8b5627c438982630a7e027c072804916c61acc0058255083225c42218a250b01045e29f834713461e2c199843721ad03c604f80b700b6268c3c58333086e14fc86b405b85ba03c402d811700160a347d2411781e206ec0df83e9075e027c05b8da505ba045c336858b0b2600b40e9826f136625c208bc2dd037e03c429f81c30b2e0ab41d783e9001214fc04f82dd051617943e58c6d022e163c1348f8a838706fc1d78009033a3b7c1458c6c837f03c402d80e5013e02dc6d286b50a7e0b740df866b038e167c0cd800b082a0dfc15641bf813e14fc16e81c30b2a167c2d5819d037e08fc016812906de245a0e3c22502d618dc00584370769070e07880e5013e02dc6d286b50ba214fc16e81bb055a0dfc88241bb8a7e3bd2078c2dd013e02dc16a84371b4a3dbc4d980f0824f16540dd859e81e30b7407882ae822f3d641258369005903c61458252816f007400d834700ca401431b409f85ba0d240938559016e027c30d892b0c3a04ac0328d15056a313c145828f001603c438786dd01f2045c1ca8f8902320dd420c84b2822f09a40e381c504aa045c05840f1873e0e6413481c7038a1e7c12a40b786920b7413a871b144e27a407886ea813f0b74093855909760d2407281cf0e1e1b7404f8f6f056a40141578c4f0d2a2ee435a828f1c8a0dfc0e18fd3039613546fc80b6813f073c36e870f05ba049c2ac80e500ca016c1ab809f140e1ad40e1c00b0d660a2c2bf859518ba094204fc0e5024e019450386b500b60d5c00581cf0dba1c3c16e855909760d240e181d11fa60ed421b8353013e02ac26441d1824e0b742ac86b3024e03940328a070d6a016c1ab800b03a200a4015869883a30aa407283490976049c16e8559039e1c3c36e806500b60d5c0e1823f045a00b4134839501520742116c349024e039425d82dd0ab2073c38786dd00ca281c02d8357038608fc0948ad3045908fe0ce81bf146200b20e1c05b0016019416e8ef514ae0ab472f9111047e13542bf859f0386324c519457f875e094a11fcfd30b3e086451941cf801a049c1a482dd039e16945dc857f05161dfc22182d5004209bc1cf8397015204a48888a33047d15fe0e785a505ba0d247d482ac8ab31ac42a0854318562a2a0e7c1270ab208940bc81cf0c6115661a482dd056a01943bf8443004209bc0ed80a9073d101e2cb87270cf9049e09388150efd073e221877e824f12ec07282dd024e136c0e78407000a001c1478a8b0d66161c8b8440786920b742038559055a05ac85c4559851a42e2203c34905ba023c08e8111072a071c20382ac826f20cc4e687d7026e1bd20e7c1270dba1c6c38784bb0692039416e8559056a01bc2738a3d039d15662d2822502d606ec116c6dd0ab2139434a84190baa1744116800a8ab331540e7853f0d66470c147802d001610644b8413786b642fa093c71b0e1e0d2416e8137024e311c2ac86b1051e39147e9825100522b445bc455986920b7462386dd0e36039454582ad03c601bc1128d850d2a4592093c53f0d661b7409382dd0ab108660908b9e824f14fc366892b06920b7415a82af189e0a2c147800b1fa609542cd8127036e15fa09bc6dd06920b7409b853f12561b3410c82af189e0a2c147800b04aa049c06080f8843304dc36e82dd043215661548a3c84ab14fc01685d91b5508664aa813784321c6c387834901ca0b7409b82550a6e399212acb610d620a2c14782551a46094212ac6b100521ce45688f16826f2ee409b86308433110421b825504321ac44a98e448433007c12a802b0c3608640fe843701ca1b7416e855884ab10dc36e82dd00260c4412a455986922a2c037831b22c912ee2d584918e32) (q (ReplayFast.packedGroup 6 0x1acc8ad84e71c76011c0a1819b05d6075a038c0e70b56004c172843d062203448ad80711d2612f629f8ff6877314fc3598e45077210641f584bd06fd171632b85de8b7b16f432a8b728b7b03344b045bb8c7a39c2282c32b1a7624e2251c35102f635bc25482af079239121a8c2b106a20ad2019c057000200ca20dc07d07ae39dc79a43518d62106c722434f86a22ebc1a784a286a31414503806b06a212ac2b583c91ff514162dd85051426108e29e84228b7712ac282c3cb1c39128e2828baf140e05ec25182b30d6212ec72244a3975e05ec2828a07094615cc53684228b1f078c2d087b5129915d62b885750a7a14ec3178623066e03042c745878b0e0fac7fb458b945a3cfc1e784a88b13086c18c458190ba16044394557899a28ea01eca3b007911a6066892488c711a423184e487770034073843d068201c48384285850a0eea291c16b07e502261f583ed011112d628684b48a43290c3288dfe81ff03fc092451f8b4a004228dc6b713fa2f4a285c2cd04f637ba271c27b059a0cb45fa891a825f146c0978d0289bb16a413a847d9e721a8223bc4d31d7111262858a14885b134c65c44238a76002a1d9c5ad1369087610e80150a721374155caf71e41056e0ad82ab045d0e0e27d897686af1aec41a89fb09e210b44f042bd995a46ca155c6a90d5a108a14acda5038d099e22086328373335402e41498012112207ace45131103c61558010819310f407840c3811e0eca031cb471299002e031800a8183030c005408f8192002a02cc0590015017602e800a808f011c005403f807e002a002c005011d018616e838280bf2d8c626800a802b186400680cf008a052400a806100bd00560a48045019e003430c8da50c1a14e406085a300c22d8c0dc80f105c227cc690800b083232bc13384d7002a312c290811501ea02c20a4c149001a011430680cf0c3214e45b18915001632bc284906b106627348b988e080c314e41ab8060829311dc46e81a5019e228c0a482d305a2011430686b70bce20d44fd86d9063e218c02d887a8293179c30680cf0d7620d44fd86d709de20cc49989cd008a18646d2853905060d6c65489231bde287c15e850917f6061c74981490e4a03045348cb28293236c45a80c58e960cea060c5391d16106465783eb22b602e67cb84b280c31acc48a8e42808b003430a80cf0172011423e890720de147c44d40458a7202e40228619019e0d5c7bf800d1b4a168c35981b902920a5406280610dfe129c80680c10a4111f606785e71146223c56388dc808b179c30a80cf008a0bbe451888f11be218c45a80531055011600680cf008a41c20dcc4170cd6138c393404588fa02e430a888f008a237a060cda50182152427385d114be32c2022c00d11c2179c30a80cf0c1a1ea430b8619102e369429c88dd02d20bbc6b486b30256148c2848caf133a32cc00581b900b201140584523908627348ba447d911e003430a80b9019e11f4837851f915e242c89182cd0d7620cc4e689330de6321431c81870a3d11f62f380cf15061ea205cc60d0172236a204d123228102e630a80cf0bce235c00688e111be228c31f89230172214a1abc4190792131a067c0cf08120d02067c8dd08ee00345b380cf0a1236942f3847d06ae16244704357a15a031c18f85e70a4604841d686fd005a28641ab4523863e179c18c85d5075a13aa23ec60d1b4a1854006871f08ee031c2f3835508fa0c7c18c85d509d613bc59b82c717c911f623b85e71b8510266d280c70c32102223bc61511bd10267bf84eb083204fe4a68a5c819f369406380cf11220742067cda5018e27944a686190c2a04b4067800b0f1603d409f40cf825a105c27680eb019e0084204800a88cf11dc3bf445f9f9e3fca0c5c2d1107620cc15d880512661f5c6d38ae301061aa4355818b1a3e2fec3a7445b8a6e169404f8cd887bb039405e43b180ce13f4253439d9eae044a11ac4d105da1b3c1ce89f30ff2119c11a9053165a3f4c1d890e108be3e5c017845b0c590e766bd85871691072e1f581ca87070d1c1ca416989a205a40738467036e148c131802c85b7003447086cf17be039c53484a509de16b408988db11ae237c46c8b4305b50aae0db85b6851f235c68788e0836f00340938113083d060e26682eb0d9d049e03881130b5612e42c58013030610f458382e51e6242243168311036e076c0a981751efe049c18f82ab09560edc46f88d51a56155a093c127051e2e0a093c35302ea3dfc006800b073a0e0c25583a909ca363c09343839efe01ac2508021124211f434841b7801a09bc1c58f7f06a6101c0db82ad16620ad4722839d0a310d4e3588b831af5060e2d580710b16133425c801305d60d4c0cd8187074206a4089800d0706076c0a98183040616ec47f8871113a23b448583dd05963a243cc8ec28b77044c84488df11b6236446a863d1d121fcc4ae87f5139a202c42588210de637cc84b86d7144217b411b8c20870701c408983a104ae237c1c1888e8b730b2c4314383801a044c844848d0f8a236c46c88d5051245b21a9c353070516664c9859c8b170bac6fb4007800e13b441f8fd68973134c1778df688cf13440458e1e80e30e840244007800e00a403840498226003425c804908ce419446f439d801a10341ce44b9801a238400680491146039c21e84b910aa) (ReplayFast.packedGroup 6 0xbfe1f0819100fa0b3c5678d9b0fc21aac6ef425784ae3e741cb42c380fa0b3c16142fd95ba2cda17dc11b075d0a8e15188ad1162229c45288ab10ea18fc7fc42a385461afc41a88330fea27348b988f71e2223b2151c90111e623a444189090c7e06441ad86f6853f15042a18f3c822f1b5c08b85fb131d097e722825e84fb04a404580b4806f1e9c141892318b20d6c4e28dc11bde11646478025007200dc3c387ab17760c041038d24828b0514615853b02fd097e61582ae84bb0d242498ceb1b41036617d830101b2040a117cdcd1f05085e199828b1ba6376c28e41d382f20b7413a85af1a42076c0e98209200a29cc00980a90ea9082616e85af02f209d40ed8d21068e267c29d8ff51856004a0b3c8a312462154429879d0136102209ac53f0b2a2c5c0488830825f237c46a835b0bf629aa082c5fb11a903ee2788c8a81c300644ef40d78e3a326a05fc60d0b8902966a6825c81471a1c05180a480af14e407d404d8032351201dce45057100d616e8a5680673dfc2ea40238b7a10644a64019852e00341908035035200643d389fb064a09f477086db042210bc39681350ed61eac0198023000204c410b4035801a005c04d89090f2227ec19282970db64144191403380321e9c12f81310045005e00b809b11b9005e3c889fb064a1b6c00b82cd0645005e4fd8ee1064a1b6c217801904221e9c13e872d0ed6005c0d481350f56008c0008131009a0bea011c01913f63b8410883250db610bc3a387870e861dd4396876b0f4e09f40b38adb156a00ec05f8023020a10b200cc79104fa0c9415180d70f4e27ec77086db085e0384019854b006a015c39680190ed61eac2e1812e80af09f44fd800d01361e9c5a780570f220c941d3405786b6242201ac79104fa0c9415189fb0db603847708b930f4e123c01a822f04122d3c17f8105017e1da43ac8056845f00d424780e1085e1cb43ad805680671e4413e8325054627ec36d80e1172600cc247803500ae27ec19286db1dc210bc00687a704fa1d5c3ad87650e5a09fc1048b4f11da013617f835f017d00ce3c8827d064a0a8c4fd86db01c23b842178b9301361eac01982d9009a23a46da83fe806709f44fd8ee115ba16fc3c8832505462e4c04d8297006644f4474403393f60c9436d80e11dc210bc3d3827d04fe08bc39687470ed61d6c3c3803306e22ad206bc00d052e035c0d4832081af035c1ae89fb1dc217ec19286db1a7a2fb43d383e681af0bcc14b86d313f6026c00686831dc2179c2fd83250db6035c246842f1a7a2fb43d3879104fa3f744748ec70a72147c2b7815317260a8c070872d0e8e1d6c3c3860281af27ec04d829f001a22fc19d87810eca2f4c48483250db63b843d3879104fa365c2a682a3091e013c1b887ab01ae0bf214fc9fb001a3b842fd8d3d064a2fb436d87a706ba0a7c4618d9707cf153406d8c7707ce04c470087848a9b27ec77085fb064a1b6c2178d3d17da1e9c13e872d0e8e04d43b587770f0e1eac0b383e70076153214fc35d13f63b842fd83250db610bc69e8bed0f4e1e4413e8bd306761d1c3b287810eee0f9c1b8829f05ae059c000854d826237621b8c9fb17a60c9436d8ee10f4e09f4247804f0f5602fc082854c86bb27ec192800d0db63b842178d3d17da1e9c3c8827d052e2e4c15182d901c21cb43a3876b0eb61e1c019848f009e1eac2a6905101af0d741af80d706e1153612f906d0a9a035a216cd6304bd0f9e192827d05fa31dc11b8d6287b31494463413584223f1409a425984b21292149c3cb0c15026e04d81a4825f0bec17f810519cd03f61758bde813704bc3c883250526026c46a80fd17260b2443d85b3085a16e207ec15302c20f9c43d409b85261c7409787a70f220c942d6842d198e218c4628bbb06b601f4165825f183226bc5658d7102621e840a987610ea60f9c1ec887b0e52003c3b480fd01350a4e4fd8293211e236a149c9fb064a1b6c770842f0bce04bc246879104fa235446d8bed1a7a005c46c85b10a720a4a301c2cb006504be3c889fb064a0bcc07388b5025e2354301853711b62fb477088d90bce183e0a18b6d1e41180e38e88d50f720bb4435412f93f6423c46d871d13f6423c46d854b01ce0c94097853f15e504be07389fb211e180c2a5832505e63b8457985e70cae04bc2ef40578596015a301c5a711b5171629f85c48a9b008c05f43e78da216cc175827509a60f9a1d3c2cd172504d62a68134874b0e941d345ff9efe25cc6c48d7d134117be626800a8bd3472c18d45dba1ee2e6c27545d98b5200422eac97106b213922e8c56d03be18ca2a4c539002a3c8206ec0f701e6152420c9044813b037406f809c82db05b40bb8021233e1bfa2e6c35b14d5172e03484a28b8f123426882ed13e6039a01ec4cd170e00f22c5c4cd103e132408f858a8ab714dc66c447380160aba1b6c6b10a861504005836c873f0b8470b435386a61aca177c00d0f89098e211855b0951075e47087c51245050e2d18ca280e31334268807111b6050c46c85eb11c218f402383411146238445a892309e613c442a885310ae218c43d879d13f6209416784731a7e250a0a1c4cd09a2011c1a088a301ce03461dc832080e31334073843d09a20e7c023c3a109de01c400988db008e0d0436988d90bd60bba023c34101ce16ac277853f04c6))))) (q (q (q (ReplayFast.packedGroup 6 0x39140b68320808b14240d980e70682228c022843d016501161a080e70a7e04d405880450c1d02c628481b311c20d044518135111e005c42988db01ce14fc36988d52176423c2d588430f4a248c06786390162165a067c509036623841a088a3064a033a09ac8db0a1206cc1a088a311c21b4c09a8e4514ba23542fd81a7063e268c36c841110861e940d58db109d106ae28481b30da604d47228a5d11c2069c4d1831f01ce14fc1a088a309de08144ab413581ce14fc1a0819f13ca3a4c00a85a31e1a15b201dc8d50076228c3698509035614fc35981c511b617ec09a8e4508323a4c27784f906b61824418413591aa00ec0d581c511b617ec45186d3111e005c1928ee110a6210c3d290bb0b56248c067863909f204d20e2c53f087a0e842d383f908420cac1f741ab91461bb428488d7006206ac46d89b701670e84190403b8a120d0471781f10166235c0d588db0e3a00ea059c53f165a10641a884b30165070e46d81ab11ae17ec28488d9024e21ec0e188a3068207144478b5f0fe62574405884b0b7636fc36b41c585c20db45f341c391b20bbc284823a834f1b4c28481a711aa0b8446c8527116a111c3e641a781ce10f41a0853f1fee067e0cf8e9282fb1e0c48e404f809e24f20aec53b23963ad2067c5091b6502c662185851a06033a031c06314b900ee0038e2f14563e1c30981f11e4e018c2f085e91e721a8a008cab31f4e140c0be80110692058c17d86dd0c2a24ac30d861d00d6069c12e82e305be3824095815d0076403c25580b107560714030911105e1069e03585b50bce004c15184ab1c560f3c1d483ab0012070c25382dd05721364186839303b2052c0d3430d81f20c346be8c6d215e132a151c06b134a0ad425584a71c8a0b1c16e8391076e0ea426c80f9054635f452642fb80220d2452d41a385be068a17ac2f511ad058e1a481628023004416cc33902c713ec011c493018e008c6c8401188a60cd40098fa7156613ec0088ceb09261ba406985e711ba228c44786b7106a1fd441989cd1076209446d816305b2218a0b1cd4f1b2e333c46a88d713921a1c0b184750e810046281831f02fa3e9c00882fb06960c847638f1919050d2e1a5838b07123ab2229c17d11c10cd60be8ab311b6238419a84531f4e235400882fa88a7235c31f854b1f4e0bd449788dc866b133c27d8503066a40cc27d83b12146124c20889dc87070d2404f86e885f714e430a856d07960e0a16bc2d705f50d660d38b4d0cba177a17dc1610fa9099e6d48358842f0b8438989ef1ba6085c17d855883c3191448e40c985c21c7438c85b102f2260c00981db03c209bc5b0855b0192099a216c7c91601102629d853d0c5e157c8b380c109561e2c18b43ff851637421f3c2cf12b10f6616790d5164a335a1e8c43f073735742c542e789a60b9c2e542ab802a0aaa14ac53905290d4633585e4866b1b748d8892a865700ac3598edb0e4d0bc627d85d485cb0fac65542278bc6004c4bd821b82f227641728b6109420d4210ac3d71361070603584231c7a00820aec06701f1053e08f8aae824315ac25540cf8c7233e417740cb82ba0cac6ba40c382d600d2057c0e309e9010e2bf88e28083456c021881e800f030c00480cf019a009c006836908d2048452886b10082139c37f804309de13ec27c83351882086c10a80af0252044400384cb01960e5c26c800d0e3a1b040db814e81970b1c1c880cb05d61b1c305814f8896107a065c8df01ba2124511896e815f0da423480cf019a010427384f918822f5437f82150242003427d802909da2e5c19a84ef018600240138a5104f2048c1cd839500ea0b1c05380070d8a004c38f82f10bb207540c380af1bba241a057cec101b9029e05380a109510106090836908d2030c00480cd022a01044b885db081a12ac25283d91f3a310400d82151d7202bc1ca4041801a145c0618009024204542848369019a009c52882790d6211a4067802905e613bc27d8f7f09fa13e419a8c41043608541cd8395058e01040a78edb03820bac38f847b0d4218e451f80dd1092210c51189cd0d762602020c4ef0d8a0b1c26c82e90be21aec41a89fb0f22037447e889b008223ac0658f470be6084a0a7c115072a0b1c0068509004e089c1e8871f029e21842ec84a90be2012c35d883513f61e4406e84531135053e163859b0b2e0ea431c84a91d720ba42f886bb106a28a43fa814e87a31b0c38e8406844f00a40068567044e1c7420f4227801a1c7c008899a82430da406180cd083225c47b08f7f03e2310206ecadd0dad030e06680c3129a1bfc1b48d888187030c4a68121023e25cc06e8970829f23fc476889d110e24dc48540c3929a00a44f68121019a0c740a780c2819f0da406783e681bb033418b8d89082221b406e8020819f089c06783c1927e0f440f88f7e844f0f2429d800907820da4066802714a20a2c11383d90dfd089e0ef851f044d0f6600480271efe07f44b88b53081a3e721e0c0cd004e40dc1e08f7f0dfe25c409083d909560f9c2068419004207f40798b5287cf40dc09f80c287b30f2409f8ffc878303341e083c9129a04fc8418d88878340dc06683691b121ac414581df0b62089e0c28573044e16221d3c2cd13cd0dc66438e9f110507be0f7802086bb0f644644323911a0bfc42e4301878226ac2a88211231d) (ReplayFast.packedGroup 6 0xf241d483b10b1500fe0508a2b0452075c053802103e600fc10a8221929a175c596421594560284053802103e600fc2078f60807f00fc6268545081e455a053c1d7014207c410a80a71b1108560eb80a1044207c45158309042908860f88315014f24fc4a640a1899a08a40eb85cf0472174c5e68be7165a0c6411d80210442028412084a90fd6137c4d080a7235d090626683a909be130a050c4cd094a2e8c1d487eb099202848d7423b803638dc120422983ae252411582288473110c260422b83ee07c40038e2f1efe00b42328da9239e0c4c626422983ae252410a86b11d56253210acc4d040b472c18e41d783ae0c3c5158c4d239507ce266845683af0e1c37e841709f23dfc2768f9d03e23f2418d86b11ac903c62d885b30b5603c20e4c8d911ae23142968c3c838b0cf413241c38a8e3b320b4cd99050205a201bca1f050600dc0008c8e83771aa42a787ce8007000c3a441b38a7612ea0cbc19701b106ae1b583e91ba5069e23e85dc82ff0ccc14582b3055e0b740bf419f9fde130a0aac3e10e9638640aa418d939a2f2a0b6c06f1c0905a624487aa82cf1484395415d84f63702062cd4f0189051e2928521057904d635d8833142e0d5c4a240b385ba02ca092c6570d41017e722805e8173146405c410390f224844a640d58792476a068ccd5094e129402e8067079614f40f940b9883214fc74984ab18de0ea405c802c8193142c3a540b382f2336473285710882391488f83c9075601bc52284ea8147276c354905b092a125c1d283bd009e14d429888ee81270e5434b83988123244409f407f8e720242024c16103f1011e1778b3901b90056246804705da005406b80e6802b236c03f8047091a012400a88c480930d04451800d01ce05a40684015891a0d04451800d11c2005446a818f095a005c8ba84810bf6215442987f70fa21f6c4fd8551093204d419d401580fe011c176848d001a012429c88e1118a005c22383b311b626ec46b8341002a183a03fc04705da03241d98093118a032400688e1091a111c00b88d90da6236c17785eb161e2154429885706821f443ed89fb104a228c43e8ea508a233b411c833b1a7e0be405987430a6a21ec394807f014503260498017091a236406a80c911b604f43f989cd001a2c3c47040d5891a039a064c71d0a66011a049c04701261c7464a4093808e1344176809317122382049c48d009204f43f989cd0dda0d04038c1d7114501262e38047891a1b4c00980d5111e0b8408188db001a039c1a088e11146011c223804905de23642f5809313e601c42e6409382060354447848d01ce011c22386d300260124049887b11b21aa400688e111b6218c46a818f027a2aec6aa87fb00e214243de82150985024e04980c9024d01261a080e705c214fc1dc86b3012603242d583111c8a456c0cf4047891a0d044518103001a238407388db01aa223c431812511aa2e3c0248047118a005c26b81bb13b221ea023c0e7008e0ee2024c103024a12340244125891a0d044518103001a039c06a888f05c2168c3dc853713e6135c03880c914ee0ee40eb410381aa223c246843d01cd0356009848d10c6051c00688e10682228c192809b0ebe1e6c14b848d06823c7c451805305960d0c6f489c506b632143c781870f4a11845dd887b152a035408181250ece1db20a3c00d11b60a5c431848d11c20d044518f1f01361e6c42982cb21aa0d6c6f48d4f1b75050e75c8e32811f023c18b41359a5236d2090c00d0641047e323818d15a900f61f883d1007903d62d58182800b161c26184c9023e0012031c249028d00160028f3f01e901164fb8cc705d616da014c28d1d35005e3698509007600a40318045001a039c1a085a30a6e1ccc00b888f05c227c469086cf0166135c09a81430ae217447a7844309d23c4c0908ef1004e3b64203413581ce168c1708d2109ca0dbc5544121807e097c1c682288167039c2d187330a6e0d042ad8f3b16c23d3c72283c70a0e094a00bc029001a0d04451803b00c6238446d88d9002e214c66b404580c601140d24063805200ec0d286ed01ce0d0421e88a318be0eea014c03b11b2142403182e100521c745d480d71dde21ec46b80b3165e2382059c50911aa19241d1402980c600ec3698509001a238402280b3019e04d40148e4507921c940ef8363098d00a609a80cf05c202cc3678d21044e09c40e381210016127c25081df06c60724274909b0052009c1fa81a1080d0486170909105621e2c090413585c21ac421190911fea0d142b18cba819f0a2c1998be708464242059c5a3006230bc2ae8be6808b00ec022406380c60bac01d83a1036e16c42f1801302ca3dfc177800d11c2223c3698509105e477c0b34063801a2384447803b11b2142443d83211146018c82980b111aa070c38e8c99126e257442580dd09de43dc66840b1a0a614dc2d1826880c721ec447800d0642228c164827b0076238446c850911ae19240c88ad506aa018c46a903701621acc4a683c9198202cc17686c70a2102ce00688e10a1200ec46c887b0642228c46b86490322018c46a888f04f60b2456a8355206e02c4359894d079233042d688db0a5a0b6c269857d100227ec5e08cd081631ac40ae40638a5a213c6c540458386235201dc50903662384022803b002a152429c806304562bdc35988a30822)) (q (ReplayFast.packedGroup 6 0x15b20c1c0191e6d02c64c980b11f7d06064c685a102de3e74670818106d20d9c4c98ed90b323ef45d883810d3906062d0816f129a33845f9816f129a14dc21683170182071a0bec53d174d010611b804082df14ec1e4856c82bb14dc2d28c1081d703ac0b78950829f456c053414d8d0e10a434440178d52005a052c0a504c104ee1f0818a81ef006c07b412f9232117a096c01b080100262a0800907d6112a00bc6ab002d049e166815c823f0d8408f41218c4a15d2089c02b0485043e358840882070bcc8b940f781ee053207ec5af057d03d629b83dc81e715047e640f18d6209da076c2dd05a9039e29f86cc81af14fc25940d58cbe05c202bc61900ad02f629b80bc819f0ea480b40b9a2b6132a058c26d0d41001e6098006800b00141b840ab800a04ea053c00517d5028600289be8137001426a408f800a237203fc0050e3d016600284d8808b001426d403f800a16d2019c1d505d2004a018c07f0b2900be71984aa802f14a42958372802b2534047400780b24112002c015005e001c1fb80050062228c00688e111b6218c462803311b2005c1ec887a802f00cc00b802f014e0052019c00d005e238400a8007002e00c446d839d114614fc01986b309de3dfc7228f27083218e4155812e806700bc00a8007002e0fdc29f86b322be00cc7224017802e235a002c01711ae005401784cd05c227e41fb89f513b2001200bc02f006201140d48577014216dc00a803f118a06942568031008a06a42bb80a10b6e437c46f8017000e02ac0188045035215dc05085b721be237c256809a81430054017849111be0b844fc8017073e15dc4708031000e0284055c85522e502860508015005e124446f82e113f2026e00b80b10135028600a802f05c227e4462409b90c601140d48577006200bc00a822d05ce16da022c87b0aee00540178227001a00c41ce841e8063005438e8ba9008a00c443d4045805e00541fb8862806301140c88031001a0054777802f000e155c47088a306b610f416782ff06ba08fa022c015087a235a018c0150e3a2ea443d802f002a0fdc43186ad001a00bc470800711460d6c00a85570536237c00b809b07cd00be02288b4802b0e7446f802f002a22d2017c0b9014200c401784b90b56391c43288e111be02ac29f8126817300340188007114603d419040a18062001c45185a301421c4c05c8183064102e6050871311c21c6446f80310b4608b429b80ab802e00c400388a318b22154429879d0fb60064446885d083631f2050c0310b4630cc663853704aa061c3dc82c7000e228c006839d11c2237c1ad8efd002e026e3ce9054806300c41d0802e8063001c06780b9014200c410e8007001a2384055839d11be228c04d828681730e7446f80170171026e04d885322e502e6006839d11be238400388a3199e223c05c86f0819f0e7446f800d11c2001c45180ab23d6223c05cc09b10a5028600688e101ce001c05040ab801a23841ce88df01ce001c2848017006202861168183164d011600a839d11bd00fe26682e1094601ac4fc8263049e0b6a01ec2a90bdd00ee261814f099100ce20c8971017100be00381211145001e019871d007e237c00a8007014209ec01e802f0076231446b88d9116a21ec2968c990ea2218a019c03d007e237c00b8007005e00ec02290e8800f0d040508297007a00ec01984d300260bac1d08007036e03c40b290371efe03547bf84ab020620ba019c03b006600bc36982eb01fa0e845c4841e814302ac14d88df002a00bc01e803b07421c7405088951126222c439852d19320c8c356858081431c741d0829b11be00bc01d828b042e30bc19982e114763bbc470815321222e7456e8ac911aa154c3f98be106aa0e6418c810f014102c63ed82b6815700ec089888f008a00bc20f80cf0681028605580ec808b00f4017803b0e2606aa020c17d03c900f61a080450e3a0114020802f192a00f2022c03b02260284020802f05e6237c00a8045117a202445c8877116e085c6c3888a808b00bc020841f008200bc389804481430e84020803b036d011e609900280830d042668041005e00ec17682da8083133402083c9095230e429d8be71d71010681b8041182645bc26684a709522534017803b18b60b6c2ff837d198d0106266802f07c900ce08988de805f00bc079803301620d02017c02f0682001c4c990530b4e00cc38e80410d4a399c22e844480830d0406b80070b4e00cc136827306f60e1473c802d1efe118c2cc402f8076044c006804111be005c01d862d11c2011c27780f300660d0401d800720a6028401784ab19a2040e3f58266805f476c68e802f0a820cac2ea40a189a62c4c116404181e600cc1a09053030200ec089862d000e133411a80a10fd628b402084c920f20fac7bf91db094903ce1a0828b06660b841a940a78436049a019c5ab068212e401d886505d60e844fc8013014e14dc39981650d66040c01940a78076049a050c4cd03e60e6c254403f822600ee1a08a2b0076472c050403b8782075c0508c4d0626029c71b892b0bce00fc114863911be13bc01d8b3b0349029e515803f0452001c1d7812c814308a40eb8221189a0a2c05085d306321e2c05383c51881029e25584a501e611da050ca2b03ae08a4110822b127d00fe11481d7145600fc05080c1044102862668c39003a) (q (ReplayFast.packedGroup 6 0x16940a888b50d7625ac41a883313b61e444e68b2b00e22c3c0a985090ade2a7c1db849b09de07b20a8c02f013e1f1410d86bb1066273451480710a120c0c13081318dba07b2075c1531495027e017809f04361aec075813102a605dc0a840eb9066273468d892301d5054610d815102863c7a0a8c6bb106a1e44017829d063e203a098c02f002214e430a8cd3008a433c67f85dd08da11ac38884c4813f18542d2822902ba0984385815303c609e404f821b0d7620cc499885d01d637a401b40eb8286222204fc3a7063e062c675408585ee3522017c02f11b501061418525039e37547038483010900be020802f14fa01c2020c041005e228c03a82d110f61adc41989cd027a027c491407591460a0c0b54041805e086c11a402f91b6235403a802f008204c416f828b1b021ff4545815300963a4407588ba8263322441a87f502a1010601782e900820a2c6c087fd1516054c45a804b01d72c2435481ea808301d410d82f30d7220d43fa880d1076209441989cd11b21f142c6888f0cf2265457e8131008101d646a802f028601d410d83391b4209746c0892b15920ffc128838701d608b46164075805e050c03a40df925614fc8198c1d09fe08ac01040758d7220cc4e688350f220bcc369887b01be223c13d816100ea191451789c90bfa084a06fc9db0fea09740b18d8109de22d40a9823c80eb1ae441989cd1d3a24cc41d877d104a20d43fa86d304f6142c0b082d70e9635d406f87ad066208341f181b50d160fec66d4049a2b600fa017c04900ea00bc42d81598d7220cc4e6807080eb236c017885b0d7220cc02490711266273443188a3027a435477e89230a7e23140c3863922be03cc02f404991b62354017885b0d7220cc4e6883b104a20d440687f500920bcc43d88d90b1a2bf403a81590081012616c804906720a2c40980230a0213fc01081f1180609441be8414809300bc16c86b7106a1e4446a88b510c6223c024887a8283332c77e89c505060d6c0cb413d9146332c46b409f8c72027a09bc1370d7500fe60f8a52805f00bc35b88350fea04f435b8833139a08e401f88db1146248c31c863f11ae027e16e83490a7e027c1c18eb30a0239146628220807f08e416e802f00260a2c52b8141151601bc2338925070200fc04f8242807f00fc53981d88473086c0a182359e3e05aa081c92302061bbc83f41c5847227720b5c8d511b602044514037895a20cc4e68ca912460d6c28480368287008c19c850109fe24ac01081f104de121411a40238672008a017c14302d6086c35d8833139a09940e28421005e13ec008853f04d2096428b8a5f22b63f1c7cb8dc8838b13ec0a1816b038a0992133cd170aa1071619c81c504d1099602c826509f60962132c059067213ec0e2826a82d7050c00884fb0705050e132816b09f601642538267206612940a184a684cb05ac10d88db0d7620cc4e684fb11b22c3c284826882d7236c35b8833139a01c441989cd150e0a2c5d7903302d623620e8c265161d020635d8833139a353c4998def06b632a449189c51b76078404084af051905b66548a750a1207ca0b5cb0f1a9214241aa84e50fb21a520a0c33f03a205ac0b640cf817e033c0a041718cae05c2155c31f0ca90aa64e689330545029e35d91a5107501d629385f502be154a01bc8351066273449989c5006e01d404a80a68547370440e41fb83f6229a14dc42b09ed0a4e23a842f0d15020e286808316c908864958220851b345c6ea4287818e3e7a0f6c1ed140d01065878d490c7a3a54086804084ef21e4114426984d6139c27284cf04d109ce2088f84848309040668f8684e301643f58ffd094909b60638ffd09561294033805884d734c427240d1894a03441e585651f35050e5dc814284d31fac548404180822652099c133231d099e8b28b3f094909962dd85091aad098e02c84a684c308a40ae83cb175e25da11cc01f003a124c495853f0672046a0e2c4fb0dd2124c30d80c71b22119420c8387080900be27d83550dda00bc37a850909ca139c08c909b095610cc68e89dd19d644445cb402f89f640cc1c383671e060df40178059094e08e40e287eb1b5100be27d915b09ca139c2058413018e07148e38a071de600ba12fce451f4a002a12ac6b10a8e1514239424f95ee29ea126c2af1dce3912124c2ad0d6215cc867916484870ccc60e8e23070e00b40668a1c8483031c7598a71239508fe26e85dc810b259c3a78f350eba0212092c3f908623284092423b8a862da211bc41119fd08d61168c2d045508b635885450bd1046e60e84111ebe13ac272811b01ad08ae0f8913b070e2dba114c53716b50656320857d0af606541df42279d3a1bc439d86f28247388c0e1866b070e00b4094808b019a048a0e1ce230a7e070c2ee8417083210441c3802d1f3a00520f0c64703c108867d585dc843b17744e78faa83ab05bc0ea421ba15a023a0fac3ed22b6130a06bc02d03ea035a10bc4750d15085628680c4840b18bc0958337012507ce6ad84e483db031c27341e5882213920ebc387062d07560be91c6838f15041f583b4836f16bc13a82930ad9052629b85a1029215b20c2c51722c213a2055c94d01560dfc20984e1070e06120d5c94d005a07b41268204831710fc2808020806709d401983f2819f169429b8663033a09ac2ce86a1019e) (ReplayFast.packedGroup 6 0x13e425540078146038413a85af000e04841e583c9008e004c033862f02fa182c1e4894d07963e7403391cb062e00841be816482a718bc033c0c700cd01564a68f9d04ea16bc0be860b23960c6c32a8317169a01540fe406789fa3ff2023c4cf00ce16bc31780fd02fa011a033c06709fa041a090c0a30b5e038406086b10a7614f4090815302ee15848e58f7f09560754025915b05560a92060c6bb106a1e444fd80a30ada15c42f381530dae13bc255804b1495001e13a85af0a721834312816702fa05bc1e58359129a3e7407e80c1000e0c5c009837d03b1038607088a282cf14e430681b682c71bd437883550c7219342cf823b0e7e25348e5841d0449028e051808e8023004418540b7802202da077c01101dd0586008841e82bb0044891415b802236720acc0110c6501fe008807e82a300444814149802223d20a1c011121504f600888d0826700442834131802218d2096c01111d504960088884823f004445740df81be02ac5ec40a38146235206fc10901563e74620831703e2253401084190799028e00680e901be223c05188e0821313e4308827281471ae441d88051066273441a85250fea27ec057893304f602b405140fb81560c5c32a838722b6282206fc02311ad03262588bac815f181c36c820f0aa5013e47b823307be09ec0c8895915da042414e81b11dba192c49a4023801a238446a804f111e008c07480af091a17ec5a286b9106a20ec41989fb104a273449986d9065a34f42fd81a9146e358434586470c8a02940648788815f2354447802301d21ae441a89fb1a7a1fd4027848d0bf604945a2402391c2235406f888f01d2236c2d48275015e03ec027848d0d722cdc41a84ef13f60a2443e802311b102be35d883513f604b436c86d704fe20cc49989cd10761eec3fa804f091a2314057812708560a2403d8de511b21aa41eb846f023d04b613a85a901f5047e35c88350fea20cc3eb8933139a12d450b891d1dfe099a06fc8d5023e236a011c0df00921844603836703ee008a08fc321111e013c24686bb106a1fd44fd80e904fe047c36b81258db202bc6f6887a823f179c56e86570386228a07dc5e7024a2b7200ac015005903461ad8def054501ee07185531a4e3d32027c08f116a086c46a888f0d7620d44ed89fb0f2203a413f80d1009e01ea068c6bb106a1aac35680d081d3004446f404f8d5214ac02740df8cae070a027c52901f6013c0dd82a081a31fd44ed89fb02b61eac13f8bd3050224ec14c8498815b0cb4697891a8157031c603824081471494290850b057901ee35e883502b61adc41a89fb04fe1fd428d83c30e7e33246ea8281127601ec746409f9d1a3c441088132813b1aec41987d7139a12d409a40538832071a021c1491552113201dcb9d008500be8268e2c80232a740084023818e3102008c08f001a23840178011004600ec35b8833139a236c16f88d900e2027c27f8f2a8077004401182df069200bc675834f09de1adc41a89db151e01cc0bd83b7056a012c24d88b48047236c0298023043623643e2888f10f609ec514811f0d7220d441d8833104a1eec40289cd12664334285802f2176027481984ef10f6096c4ed888f04f600ec45a85ed0146111c46280e9050a077402740a3895a078c395894d206e28bc22a83eb07fa0edc055409fa06602763148b0f0a1204c2029c88f04f600ec45a80230f8a23640d4821b005e1ae441a883b10661e444128805139a24cc2f680711a9237bc0b0903309de2a3c39b820302ba235c05181948047236c0178023043600ec02990ba804718540118a8f09fe02b2029c14306ee1aec2d2813c807700bc01d801100a6086c0ac405389f640cc0688a07099e09b201dc4fb02c633ac4ee83cb082211c2008c8db005e027c42d80110d7620cc4e6803b00a60d2446c8071161e35240b9828b0a120d5418b813100de40cc1828a8e80a700ec1a4802f19d62a3c0bd821e8077014c008809f10b61aec41989cd1076201401786d3219a05ac03881e3129a0fac022803a80a7027c0088321005e185442d86bb106a1e4404e8a8f09fe02b443a885f111213bc41d880513b6014c89881fb0c7e06442be86a9158902b629c822b082e04b204ecceb00460c7c05640538642078c13c809d015a44c4444885f063e2cac0298ceb02a613bc1238cd2813b008c28080de802300bc1a7809d0022016427d8271094d0276008809f10b600bc04e84fb0d7620ec4198805139a2364587850902a2335c737409d8022027c42d802f0d7620cc4e684fb013a43bc28484e709ca1fac6be84ab09960fb45cb409d82a214248ac405190b6236443187c510f609ec2858e9d04b6003c2f6891d1286014404e8d2c8023004401784fb038a33aa04fc02f013e116c5e386b7027b20cc4e6813c813f1b4c04f816702d7086c35d88350f22276c431888f118a283445a8053068607e45828dcd041e0a6a0b3c167013e086c35d883b106620144e6807102d643640e4416b805e09843158a07176e09b20b3c21b005e1aec41989cd02ce050c081c1031145059e0b185a502860dda0b1c61504c200420b0c5e7140e1a1c069823104161d0202ac37d00a9054619c828709cd027e04f84ad043623643e2815111ae1ae4514852d13aa20ec419810d06c220144e6816682a3223c13d8863013e236410d802f0a6e)))) (q (q (ReplayFast.packedGroup 6 0x149414186b915fe20d4419883911861fd44fd87a70f5624cc44380af0912121c064819315ca1ca43b987851e8a26a47448a1b0bce2b74302890500461cfc18f86db01b62ad2002c01900a2001445388c91172020c141835b0d762bfc04088330a4e0aa2002c0190d7220cc4e6883b100a3af441a87f50a4a27ec05789db00a2001200cc00300320b7445188d70d7620cc4e689230c92013446c4005918a22d42238004805f0d6c14189cd126631646e08a1f005d014646a88e111ae1aec4198933139a20ec40284ad0a4a3af429088a322ea0a0c017cdef0e55006645188e10d7220cc49988d7093a21ea000c9fb15ba2e7406e8001005e23b2000c00713f61b6419383290fea123400c85510aa6349c13c83a5231e1cfc41480010915013646a8003091a013418f832904aa1acc13c88d70d7220d44fd8b11106624cc4e6883b100a37bc0a3404d8d7220d44fd8b110f4e246c36c842f09ea036c5dd4025800601a47f684fd09f203b2011c00305ba095413a86b318a639141ac841915ee068c7ec40198006259446c4007852e000e001808e800b114404e400381d2003410d888f000a000c35d883d0ec220cc49989cd106a1e444fd88e1000e236c43188c51a7a09ec74e850b08922fdc3a2891d0ede01344a180ff116a180404b86d7009601642874007800a000c35d88331266273441d87bb104a20d43c889fb11c2025400388db10f6231469e827b1d3a142c27184490e8a24743ad804d1286180436b842b084e0a4c20181af035a0a847688ec2800f001400186bb106a20cc49989cd107620944fd88e10352236c4628d3d04f63a742858449015a009448e878d128602943008216800b086c44786bb00ce001401180190642000c4708835107620cc41e89fb0f2220944e689330ec201b4451886310f6138c0288077116a01340038d5080ef04fc20c82e480a3238402888d90f8a28bc8df406780320c8447086b9000a008c41a883313f61e444e6893300da142c4518091116a01340f082270de2272428485e70bd6048c46c40198436223c47086bb000a008c41a883b106627ec3c88019104a2734499806d0a163a7400185a50a6e06a42718067114622d40f1887904ee25340ef82e5081a10640ac406d8006236a033cd3d011a01340f08098809b34f40468bd3128500160748005000601b4033888f11ae236c43d901b10c61ae413d804d0196378441a883b106602b44fd880512660b0403c807706ca2bb4320852f0e521d0c30086d7084e2722033c00d111e000c470800500da019c35d8835107620cc40289cd12661f5c66788d711b6218c462864104f601f474e8de905822ef42bc816880cf000c47081a9000a01b42568ccf11ae236c51486b913aa09ec0868835107620cc1b080ad13f620944e68d3d013218045bb400580ce0034002800311c2333c46b88db10f6406c51486b913aa0aec086883b10660d8440289cd08fd019e00680668123133c81b80a309de2cdc5a885e701222362051c1b9020d0246048813f009603ac0d9406781d2223c033800300fe238410d82e90352333c46b88db13aa1ae413d836106aa20d441d8833015a27ec41289cd1a7a026420e8257029902664a18741044e1a22033c00311c2086c04c806702ba05244ea81508133086c0018893112e34d444440678006238466781831145000e10d800d0005017647788cb10fe04ec35e40558b4207cc2ce4047833a2ac2013c6bf106624cc86a40078eda03fa001c08f11c203a444780a30006168429b8007116a1aec41a883313f600644e689330fae2f4c45180470132009c46c88c5088e2b3425a81270269011e07486bb106a006445188b513f62f4c4198933139a168429b804711b2015456688c5088e049c04e400791c2000c05180070642017403388a2800f028c4c680e9111e168429b827501fa001c06984fd11b21aec41a883313f600644e68933159a228c28580c704da139c284816280ab39448ad8054804f29e400483870356009c28b80548133195c30681c280cf163c0c0862f09fa09b202ec0bf0f92337a02aca79070e00b406684ed09ce03dc21a8132808f195c30681c3019e337a003c5a10a6e195c0234003811e238400188b5000e235c44780e9118a111c35d88330fae273425a883513f62f4c3c88c17037a141409a40158a12013a003c9c3000e000c45a801511b20a3c074888f11ae073437986bb106a20ec4fd880517a612dc566873f04f6305c6a38d831992064c2c14015911e235c05185390c1a1aec41989cd1266305c28584ad015636ec1aa80150cba456c0248055009d0056055886d0bbe177410e8eb303ee105c19b801480ab13b421a8f9c809f02ac2768419082e25340eb4007911e03840744003811e001c00186bb11ae231409d887a807313f40104003800e0c84001889d1126222406f88951e921ae429689cb21d9000e2568007091a1a0c02a88f7110e42dc35c8835107620cc3c8877d100a24cc06f88ff0a5a0f7c027827b0132055c6a383db0072000a02ac0070642228c06f88d711b2029c43d4007911e001c07440478c1a069a003c0a301c2001c1e583c9129a29740a98054800f001c35d8833014603842d7862511c22f84023835500b2030408784a50a7613e402a404785d216bc31286bb106603845f08355206e08140b7805500ba) (ReplayFast.packedGroup 6 0x1d540958b23004100a600182750b52155460380650256018405a80e70521008e001800b00020014163803904ea16a407280230d42264c0148003005a0f1427c80a0805b000c0348e45010e00ba014c003025201a44d180ed1462046427e80f88047000c034802301da11ec095911100c1008e001843b08720282005c0050016008a009c2d10249002e002802900020b1c01c82750b52004c800804703b6002c02281f5005a053c79e829f0395002e001804300160a9c557811d02221d52005c00301ca09d42d482b90082002c01685910b263cf41e2840d0769010e00185a900861ac472282a714f20fac01684cb043204543aa40438006039413a85a90572002c2c980b88017000c020859f0d42002c21d90ab0955010633084790d4100a60148000806f23fc0cc91288053000c2d48005058e00e40208029006e1ac47228e5107d627ac0164041811602246098993189100de00282c7006e00e6001819b0a4500de00182750b5200a400282c7006e264c016859f1cce039c0ce8c2b07e60abc0ba837903fe372201bc03707d627aa01bc003185600be8b09044805316a433083ed0a261092000c0e90002009e01180048003000c00086830352074c01288e10d6e20cc4e6883b100a1eec04a88d711aa45d446282f51d7a2ecc22c8154804b006c0024001800a0004011c2d110f50006002800100370b4c43140018006001c00081d30352228c25680950d6e20d441d88330fea27ec40289cd1266235c45a88d5031e23848ba85250a4232b46998041013e0c041ad810b03260b12000c00303a606a445184ad000a0b1c01286b70f4620d441989cd0026000400d8c530272000c72284190d6209d46368eab0bba1f2c0a5824b0c2203bc34981d88037000c15c84f91e02079200cc003099e0ae473a843f1c05003e00185a50165001600280e88013000c6d283470a6e169402d80b2800b003401b80090d7620cc49989cd1076209441a87a713f6238400285e70db2228c46d83271a9e003c62c89231dfa27141ad82831d2a042c3a781e10ef21d9c3c1814100be0362007cb0f1a9222d474a835f0189001601b80090d76238441989cd106a1e9c00780051146236c66b88d900360064431401b80060b7c05e807f11c214dc013831f0046006c09582448047000c60e82df017a008c00f804d0822091409480d6804f228c491835b050618e465b4019804e00ba004c003006e003c00286b9106627340068039166e13bc00c80090aca12ac0358da500e100260018019006e003c00286b9106600e459b883513f61b6418f84ef001a2734004802900d60a5403840098006002422083c90ad6088a004c00301ea12ac05080090015006601b800f000a1ae4419800d139a00640384039939a179c00c800d00e100660018077008600e448a80188073000c03981c1007212aa021c0030a6e15b402b80f103c500de0018059000a003c2d0844f00da1aec41a89fb008600dc36b404380060164002800f0b42113c03686bb106624cc4e688350f4e276c03185e70086236447085f90bee01d448d807b06b627144918c590652287c327810b128901ee003889f045e228203ac0030b42113c036806300ea228a036c06f0b4214dc38a806d01a901561aa86f507a500de277800f000a20cc49989cd11c2228c77e89c5124631640c386390a12042c01b80548087000c2d085370ada433c227806f14f2112c0048043155a0614058407591c2236436a835b12460a0c2e0406f8006168429b80bd016605e410482e30c5d01b608981a080b300140078003131a268c2d0806d004201ac01480f50a6e13f4255824d094e0f2416f8e45233e016482284bf0895018e2d0806d017e340c0b8400f801e0bf456e86b9106a27ec36c87f511aa23642938ac300f5017e0c481e6801f0034007805e80bb000c722841900ba0d1c129405f80ea2382025c63909de045a00bc4bd0005003e00685bf000a017c04180850096179c603808101a61af441a89db107a1d8441987d7126627ec3fa86d900c622c447688c3110e21c446983270f6e2b0c0078d590202005a031c6bd0d0620cc49989cd000a15dc03e88a28097000c02f80050106021435e883513b6195c341800d0a7e16fc2ee85df1d6610445648e451346018c159804b00de023435e88331266273441a89db000a15dc09b850909ce13bc03e8dca811b06641c7408580be001429f81a50d7620d44fd85550bce1b5c27786bb106624cc4e6800502da228a041c0030cae020c0428c0700d613f46d08262810b000c29f80770bbe3acc5648e45134a01ac0f7800a8107000c32b853f01ca08fa02fc05f000902066d0800280fb0a0c06840638006268c16f82b5185601940f7405f8006195c29f8c5300be03cc2cf84190b52018c4c84079a12e228c46a88db11b202146f940778a7e007c27c811a80db000c29b8f4a800b00340024067820a236a002c00511c101760018419049d001600280668033000c1e583c90ad2088a002c00300321ae441989cd000a074c45189230c72235c324805d0a7218347598ff680cf1ae4028c833139a040a026c01f0a7236941a640238006268c010813302f6000c12482b48033228c35c8833095a00ba002c051000a052408f8143025a04f429282830d7220d441985150f55001646a800700a2001447b88d31162)) (q (ReplayFast.packedGroup 5 0x1c057820711c623b4472904d0b9100160028001002a003c004804900220eb200ac36703ee009a002c0010012019a001c00d004a000400b80150052008401880190046000c5ce8001003213e420684e50a121adc002883311c623b40c688e4804b00040148025005e0082001c00d00050086010802c80072b742f380010066006400b80150052008c010802d000613e401882371cc600fc1e28c6a8067000400c81090045000e12a80028063097c001402f807a000a016c17f000500ae52c80028053030c001402787fe000a012c0350005008e15c800280432a1c0014007800e0cba00fcbc700050076492800280330a2c00140178666000a00ac2dd0005004e5b38002801f000c007800106660a2c18382df1e560abc00f82ad028a1aca007c00d01d2000c007801300021ff417986b7106a1fd44ed89fb002a22d446a8003000e000417987b702c2090c2f38dc30dae33dc071832f02be21ea009c0e9001a003c00082f30d6e20d43fa89fb002a004c00781608027000c199805b0485003e00b800f00260034005400f81d20004007800b80161ada00bc0e9001a1af4005c83513f61fd400082f30016005600380dd15e6235407188d90a4e02bc573832e801f000c13a833313de0dac38a91968017000c0008333015624944708355002a29fa004c00306660a2c07d4001801a0002002c0031b863ac45814001804e000c0008005058e01fc00580170a6e03d42d280bd16c205e44ce800f001202dc22083a90042268c097826f1cbe0e5a00bc025002e008c35b8833139a00740058005058e0062011c0010d6e20cc4e6883513f603a447088a306b6316450f88db118a085445a4019800601a400c401d800201c200cc00301ca14fc03b82b901da13f402e4017800a006c074800300020014163800b00321adc41989cd106a20344fd88e100f2005c00e85e71682016a00ec411003e14fc41989cd106a27ec08d804b0bb9005e1ea8053002d00660018069099e3fb4701801904fa10fc3588e45033e268c07683eb037e04ac05d401185a60042005c00111c2014435b4001804e001400d800b000201bc0748275000a0b1c011809b00522b74018801d0c72264c4e8835514620c7c5418af2803b00ac000806f00460014163800b013600a40178443086e00740164031806e23b2017c02b04ea00042d486a10876137400282c70016008c04d8029003a01bc016c00301d20014163825311b2269c46a402b80060004037800b000a0b1c011809b005200e42d489a30056056c09880ed026605d40f48c2b006602a42a0819d01260dd401890748057000c4d182750d4211ec01591110402) (q (ReplayFast.packedGroup 3 0x78a002c0050006000400f86b9107620145bf88e0800b000c0098000800703a4006800b0d6e20d44068833139a000c4fd80dd09de238446c88db03a22352001c001005600340028003001e216c35e883b100a00ec35e88350fea27ec5ce8add00020bcc59b8dc3015e349c0718006800b058400080ab001e00140018017009e0074284885b06aa1ae453f8833110e23dc43888d312660644161400580120002001c00d000622d40088003000a1adc41989cd0fae0584000800f002e02ac027801d0a120152002c003116a0014008c011002b003c00d4011973a2b7400082f30d722cdc41a84f309e21fd44fd880d0db2) (ReplayFast.packedGroup 0 0x47800d002a000c00280010032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438909 : (runProg 6 (evenMask 217) (s2438909,get4 s2438909 0) p2438909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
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
  intro h27 h32 h44 h45 h48 h52 h58 h59 h61 h64 h91 h100 h105 h112 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u96 := (R (R (R Z4094 u32 32) u48 48) u112 112)
  have u36 := (R (R (R Z4105 u48 48) u100 100) u112 112)
  have u109 := (R (R (R Z4132 u45 45) u48 48) u112 112)
  have good : Claims4 f s2438909 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3786,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1056 u69 69),(R (R (R u36 Z1824 36) u44 44) u52 52),Z2767⟩,⟨⟨(R u27 Z490 27),Z4044,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u57 Z1226 57),(R u57 Z2067 57),Z2858⟩,⟨⟨(R u7 Z695 7),Z4162,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1454 u61 61),(R u109 Z2365 109),(R (R Z3258 u123 123) u125 125)⟩,⟨(R Z895 u66 66),(R u96 Z1622 96),(R (R Z2619 u52 52) u59 59),Z3517⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3827,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1099 70),(R u6 Z1914 6),Z2791⟩,⟨⟨Z556,Z4080,Z556,Z556⟩,(R Z1293 u58 58),Z2158,Z2908⟩,⟨(R u71 Z732 71),Z1486,(R Z2433 u112 112),Z3317⟩,⟨(R (R Z945 u67 67) u91 91),Z1640,Z2674,Z3578⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3868,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1139 71),(R u70 Z1950 70),Z2812⟩,⟨⟨(R u109 Z610 109),Z4121,(R u109 Z610 109),(R u109 Z610 109)⟩,(R (R u27 Z1346 27) u59 59),Z2214,Z3095⟩,⟨(R u65 Z824 65),Z1516,(R u121 Z2528 121),Z3373⟩,⟨Z986,(R u36 Z1707 36),Z2704,Z3663⟩⟩,⟨⟨⟨Z454,Z4021,Z454,Z454⟩,(R (R Z1189 u8 8) u32 32),(R u71 Z1994 71),Z2838⟩,⟨⟨(R u6 Z651 6),(R (R Z4146 u48 48) u112 112),(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 Z1414 96),(R u109 Z2311 109),Z3204⟩,⟨Z860,(R u27 Z1552 27),Z2574,Z3437⟩,⟨Z1019,(R u36 Z1754 36),(R Z2750 u125 125),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3792,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1067 6),Z1879,Z2776⟩,⟨⟨Z504,Z4049,Z504,Z504⟩,(R u57 Z1235 57),(R u57 Z2080 57),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u7 Z703 7),Z4166,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1460,Z2382,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u27 Z900 27),(R u96 Z1626 96),Z2624,Z3545⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3833,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1105,(R u6 Z1921 6),Z2796⟩,⟨⟨Z564,Z4085,Z564,Z564⟩,Z1303,(R (R Z2167 u105 105) u122 122),(R u57 Z2926 57)⟩,⟨(R u96 Z771 96),Z1491,(R u57 Z2496 57),Z3321⟩,⟨Z951,(R u65 Z1670 65),Z2680,Z3593⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3876,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1148 71),(R u7 Z1962 7),Z2817⟩,⟨⟨Z618,Z4126,Z618,Z618⟩,(R u27 Z1377 27),(R (R Z2220 u105 105) u123 123),(R (R Z3099 u122 122) u123 123)⟩,⟨(R u65 Z832 65),(R u96 Z1520 96),Z2537,Z3380⟩,⟨Z992,Z1727,(R Z2722 u61 61),Z3697⟩⟩,⟨⟨⟨Z463,Z4027,Z463,Z463⟩,(R u96 Z1194 96),(R u71 Z2002 71),Z2843⟩,⟨⟨(R u70 Z667 70),Z4150,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 Z1418 96),(R (R u109 Z2326 109) u125 125),(R (R Z3209 u122 122) u125 125)⟩,⟨Z872,(R u96 Z1563 96),Z2583,Z3445⟩,⟨Z1032,Z1784,Z2754,Z3752⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3810,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u6 Z1076 6),(R u109 Z1886 109),Z2782⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z4056,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,(R u121 Z1260 121),Z2126,Z2894⟩,⟨(R u71 Z717 71),Z1468,(R (R Z2406 u45 45) u48 48),Z3295⟩,⟨(R u27 Z907 27),(R u96 Z1632 96),Z2633,Z3564⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3854,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1118 7),(R u70 Z1935 70),Z2802⟩,⟨⟨Z574,Z4089,Z574,Z574⟩,(R Z1319 u122 122),Z2185,(R u121 Z2943 121)⟩,⟨(R u1 Z798 1),(R Z1505 u32 32),(R u57 Z2503 57),Z3331⟩,⟨(R Z973 u52 52),(R u65 Z1682 65),Z2688,Z3603⟩⟩,⟨⟨⟨Z433,Z3881,Z433,Z433⟩,(R u71 Z1155 71),(R u7 Z1971 7),Z2823⟩,⟨⟨(R Z627 u69 69),Z4130,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1384 27),Z2259,(R Z3104 u122 122)⟩,⟨Z840,Z1526,(R (R Z2562 u52 52) u58 58),Z3386⟩,⟨Z998,(R (R Z1743 u66 66) u100 100),Z2729,Z3710⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4031,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1202,Z2011,Z2847⟩,⟨⟨(R u70 Z674 70),Z4154,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1425 u91 91),Z2346,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z878,Z1575,(R Z2591 u122 122),Z3477⟩,⟨Z1039,(R (R Z1795 u67 67) u100 100),Z2758,Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3818,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1091 70),(R u109 Z1895 109),Z2786⟩,⟨⟨(R Z551 u44 44),Z4060,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1277,(R (R Z2141 u44 44) u58 58),Z2902⟩,⟨(R u71 Z726 71),(R Z1478 u125 125),(R u109 Z2422 109),(R u96 Z3303 96)⟩,⟨Z925,(R u96 Z1636 96),Z2643,Z3572⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3861,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1126 7),(R u70 Z1944 70),Z2806⟩,⟨⟨Z578,Z4117,Z578,Z578⟩,(R u27 Z1336 27),(R (R Z2195 u44 44) u59 59),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨(R u1 Z808 1),(R u96 Z1511 96),(R u121 Z2519 121),Z3339⟩,⟨Z980,Z1698,(R Z2697 u100 100),Z3652⟩⟩,⟨⟨⟨Z448,Z3886,Z448,Z448⟩,Z1170,(R u7 Z1978 7),Z2834⟩,⟨⟨(R u6 Z641 6),(R (R Z4142 u48 48) u112 112),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1391,(R (R Z2274 u100 100) u112 112),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z849,(R u27 Z1546 27),Z2568,Z3415⟩,⟨Z1002,(R u36 Z1748 36),Z2742,Z3718⟩⟩,⟨⟨⟨(R u27 Z480 27),Z4038,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1216,Z2040,Z2854⟩,⟨⟨Z682,Z4158,Z682,Z682⟩,Z1433,(R u109 Z2360 109),Z3245⟩,⟨Z886,(R u96 Z1617 96),Z2610,Z3501⟩,⟨Z1048,(R u36 Z1800 36),Z2762,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3787,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1057,(R (R (R u36 Z1825 36) u44 44) u52 52),Z2768⟩,⟨⟨(R u27 Z493 27),Z4045,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u57 (R u27 Z1229 27) 57),(R u57 Z2072 57),Z2859⟩,⟨⟨(R u7 Z697 7),Z4163,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1455,Z2372,(R (R Z3259 u123 123) u125 125)⟩,⟨(R Z896 u66 66),(R u96 Z1623 96),(R Z2620 u59 59),Z3519⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3828,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1100 70),(R u6 Z1915 6),Z2792⟩,⟨⟨Z557,(R (R Z4082 u48 48) u112 112),Z557,Z557⟩,(R Z1294 u58 58),Z2161,Z2909⟩,⟨Z735,Z1487,Z2488,Z3318⟩,⟨(R (R Z948 u67 67) u91 91),(R u1 Z1647 1),Z2675,Z3579⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3873,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1142 71),(R u70 Z1951 70),Z2813⟩,⟨⟨Z612,Z4122,Z612,Z612⟩,(R (R u27 Z1347 27) u59 59),(R (R Z2217 u105 105) u123 123),Z3096⟩,⟨(R u65 Z826 65),Z1517,(R u121 Z2529 121),Z3375⟩,⟨Z987,Z1710,Z2707,Z3665⟩⟩,⟨⟨⟨Z457,(R (R Z4024 u48 48) u112 112),Z457,Z457⟩,Z1190,(R u71 Z1997 71),Z2839⟩,⟨⟨(R u6 Z653 6),Z4147,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1415,(R u109 Z2317 109),(R (R Z3205 u122 122) u125 125)⟩,⟨Z863,(R u27 Z1553 27),Z2577,Z3439⟩,⟨Z1022,Z1760,(R Z2751 u125 125),Z3746⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3801,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1069 6),(R u109 Z1880 109),Z2777⟩,⟨⟨Z507,Z4052,Z507,Z507⟩,(R u121 Z1249 121),(R Z2086 u45 45),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u7 Z704 7),Z4167,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1462,Z2399,Z3291⟩,⟨Z902,(R u96 Z1628 96),Z2626,Z3546⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3835,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1110,(R u6 Z1923 6),Z2797⟩,⟨⟨Z566,Z4086,Z566,Z566⟩,Z1312,(R (R Z2168 u105 105) u122 122),(R u57 Z2927 57)⟩,⟨(R u96 Z777 96),Z1499,(R u57 Z2497 57),Z3324⟩,⟨Z952,(R u65 Z1673 65),Z2682,Z3596⟩⟩,⟨⟨⟨Z421,Z3877,Z421,Z421⟩,(R u71 Z1150 71),(R u7 Z1965 7),Z2818⟩,⟨⟨(R u109 Z619 109),Z4127,(R u109 Z619 109),(R u109 Z619 109)⟩,(R u27 Z1378 27),(R (R Z2222 u105 105) u123 123),(R (R Z3100 u122 122) u123 123)⟩,⟨(R u65 Z834 65),(R u96 Z1522 96),Z2541,Z3382⟩,⟨Z993,Z1736,(R Z2725 u61 61),Z3706⟩⟩,⟨⟨⟨Z466,Z4028,Z466,Z466⟩,Z1196,(R u71 Z2003 71),Z2844⟩,⟨⟨(R u70 Z668 70),Z4151,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1419 96),(R (R u109 (R Z2327 u105 105) 109) u125 125),(R Z3210 u122 122)⟩,⟨Z873,(R u96 Z1564 96),Z2586,Z3446⟩,⟨Z1034,Z1786,Z2755,Z3754⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3813,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u6 Z1077 6),(R u109 Z1889 109),Z2783⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z4057,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,(R u121 Z1261 121),Z2135,Z2896⟩,⟨(R u71 Z720 71),Z1471,(R u109 Z2419 109),(R u96 Z3297 96)⟩,⟨(R u27 Z913 27),(R u96 Z1633 96),Z2639,Z3566⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3858,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1120 7),(R u70 Z1938 70),Z2803⟩,⟨⟨Z575,Z4113,Z575,Z575⟩,(R Z1320 u122 122),(R (R Z2191 u44 44) u59 59),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨(R u1 Z800 1),(R u96 Z1508 96),(R u57 Z2505 57),Z3333⟩,⟨(R Z976 u52 52),(R u65 Z1685 65),Z2691,Z3610⟩⟩,⟨⟨⟨Z437,Z3882,Z437,Z437⟩,(R u71 Z1156 71),(R u7 Z1974 7),Z2824⟩,⟨⟨Z633,Z4131,Z633,Z633⟩,(R u27 Z1385 27),Z2265,Z3158⟩,⟨Z845,Z1532,(R (R Z2563 u52 52) u58 58),Z3388⟩,⟨Z999,(R Z1744 u66 66),Z2730,Z3712⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4032,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u96 Z1204 96),(R u36 Z2017 36),Z2849⟩,⟨⟨(R u70 Z676 70),Z4155,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1428,Z2348,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z880,Z1576,(R Z2592 u122 122),Z3488⟩,⟨Z1041,(R (R Z1796 u67 67) u100 100),Z2759,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3823,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1093 70),(R Z1901 u69 69),Z2787⟩,⟨⟨(R Z552 u44 44),Z4061,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1286,(R (R Z2143 u44 44) u58 58),Z2903⟩,⟨(R u71 Z727 71),(R Z1479 u125 125),(R u109 Z2424 109),(R u96 Z3305 96)⟩,⟨Z928,(R u96 Z1637 96),(R Z2644 u123 123),Z3574⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3862,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1127 7),(R u70 Z1946 70),Z2807⟩,⟨⟨Z579,Z4118,Z579,Z579⟩,(R u27 Z1339 27),Z2201,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R u1 Z811 1),Z1512,(R u121 Z2522 121),Z3341⟩,⟨Z981,Z1701,(R Z2698 u100 100),Z3656⟩⟩,⟨⟨⟨Z450,Z4015,Z450,Z450⟩,Z1176,(R u71 Z1988 71),Z2835⟩,⟨⟨(R u6 Z642 6),(R (R Z4143 u48 48) u112 112),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1395,(R (R Z2275 u100 100) u112 112),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z854,(R u27 Z1547 27),Z2570,Z3417⟩,⟨Z1003,(R u36 Z1749 36),Z2745,Z3719⟩⟩,⟨⟨⟨Z481,(R (R Z4040 u48 48) u112 112),Z481,Z481⟩,(R u57 (R u27 Z1220 27) 57),(R (R (R Z2059 u72 72) u100 100) u112 112),Z2855⟩,⟨⟨Z686,Z4159,Z686,Z686⟩,(R Z1450 u61 61),(R u109 Z2361 109),Z3246⟩,⟨Z889,(R u96 Z1618 96),(R (R Z2615 u52 52) u59 59),Z3509⟩,⟨(R Z1051 u69 69),(R u36 Z1812 36),Z2764,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3789,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1063 6),Z1852,Z2770⟩,⟨⟨(R Z496 u3 3),Z4046,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u57 (R u27 Z1231 27) 57),(R u57 Z2074 57),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u7 Z700 7),Z4164,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1457,Z2374,(R (R Z3260 u123 123) u125 125)⟩,⟨(R Z897 u66 66),(R u96 Z1624 96),Z2621,Z3521⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3829,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1102 70),(R u6 Z1918 6),Z2793⟩,⟨⟨Z562,Z4083,Z562,Z562⟩,(R Z1295 u58 58),(R (R Z2164 u105 105) u122 122),Z2910⟩,⟨(R (R (R Z763 u8 8) u32 32) u48 48),Z1488,(R u57 Z2490 57),Z3319⟩,⟨(R (R Z949 u67 67) u91 91),(R u1 Z1649 1),Z2677,Z3589⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3874,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1144 71),Z1952,Z2814⟩,⟨⟨(R u109 Z613 109),(R (R Z4124 u48 48) u112 112),(R u109 Z613 109),(R u109 Z613 109)⟩,(R (R u27 Z1348 27) u59 59),(R Z2218 u105 105),Z3097⟩,⟨(R u65 Z828 65),(R u96 Z1518 96),(R u121 Z2531 121),Z3376⟩,⟨Z989,Z1724,Z2713,Z3689⟩⟩,⟨⟨⟨Z459,Z4025,Z459,Z459⟩,(R u96 Z1191 96),(R u71 Z1999 71),Z2840⟩,⟨⟨(R u70 Z661 70),Z4148,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1416,(R (R u109 (R Z2323 u105 105) 109) u125 125),(R (R Z3206 u122 122) u125 125)⟩,⟨(R Z866 u2 2),(R Z1558 u32 32),Z2579,Z3441⟩,⟨(R Z1025 u5 5),Z1763,(R Z2752 u125 125),Z3749⟩⟩⟩,⟨⟨⟨⟨Z141,Z3803,Z141,Z141⟩,(R u6 Z1071 6),(R u109 Z1883 109),Z2780⟩,⟨⟨Z513,Z4053,Z513,Z513⟩,(R u121 Z1251 121),Z2117,Z2890⟩,⟨(R u7 Z706 7),Z1465,Z2401,Z3292⟩,⟨(R u27 Z903 27),(R u96 Z1629 96),Z2627,Z3550⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3837,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1113 7),(R u6 Z1924 6),Z2800⟩,⟨⟨Z568,Z4087,Z568,Z568⟩,(R Z1317 u122 122),Z2170,(R u57 Z2928 57)⟩,⟨(R (R Z787 u72 72) u112 112),Z1500,(R u57 Z2499 57),Z3327⟩,⟨Z957,(R u65 Z1676 65),Z2684,Z3598⟩⟩,⟨⟨⟨Z424,Z3879,Z424,Z424⟩,(R u71 Z1152 71),(R u7 Z1967 7),Z2820⟩,⟨⟨(R u109 Z622 109),Z4128,(R u109 Z622 109),(R u109 Z622 109)⟩,(R u27 Z1379 27),Z2252,(R (R Z3101 u122 122) u123 123)⟩,⟨(R u65 Z835 65),(R u96 Z1523 96),Z2548,Z3384⟩,⟨Z995,(R (R Z1741 u66 66) u100 100),(R Z2726 u61 61),Z3707⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4029,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u96 Z1198 96),(R u71 Z2004 71),Z2845⟩,⟨⟨(R u70 Z670 70),Z4152,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1420 96),(R (R u109 (R Z2328 u105 105) 109) u125 125),Z3211⟩,⟨Z875,(R u96 Z1569 96),(R Z2588 u122 122),Z3470⟩,⟨Z1035,Z1789,Z2756,Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z3816,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u70 Z1086 70),Z1890,Z2784⟩,⟨⟨Z527,Z4058,Z527,Z527⟩,(R Z1263 u91 91),(R (R Z2138 u44 44) u58 58),Z2898⟩,⟨(R u71 Z721 71),(R Z1476 u125 125),(R u109 Z2420 109),(R u96 Z3299 96)⟩,⟨(R u27 Z916 27),(R u96 Z1634 96),(R Z2641 u123 123),Z3568⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3859,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1122 7),(R u70 Z1940 70),Z2804⟩,⟨⟨Z576,(R (R Z4115 u48 48) u112 112),Z576,Z576⟩,(R Z1321 u122 122),(R (R Z2193 u44 44) u59 59),Z3052⟩,⟨(R u1 Z802 1),(R u96 Z1509 96),(R u57 Z2506 57),Z3335⟩,⟨(R Z977 u52 52),(R Z1687 u105 105),(R Z2694 u100 100),Z3613⟩⟩,⟨⟨⟨Z440,Z3883,Z440,Z440⟩,Z1158,(R u7 Z1976 7),Z2829⟩,⟨⟨(R u6 Z635 6),(R (R Z4140 u48 48) u112 112),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1389,(R (R Z2270 u100 100) u112 112),Z3178⟩,⟨Z846,Z1534,(R (R Z2565 u52 52) u58 58),Z3390⟩,⟨Z1000,(R (R Z1745 u66 66) u100 100),Z2736,Z3713⟩⟩,⟨⟨⟨Z474,Z4034,Z474,Z474⟩,(R u96 Z1207 96),(R u36 Z2023 36),Z2850⟩,⟨⟨(R u70 Z677 70),Z4156,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1429,(R (R Z2351 u45 45) u48 48),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z882,(R Z1586 u91 91),(R Z2593 u122 122),Z3491⟩,⟨Z1043,(R (R Z1797 u67 67) u100 100),Z2760,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3824,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1095 70),Z1905,Z2788⟩,⟨⟨(R Z553 u44 44),Z4062,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1291 u58 58),Z2154,Z2906⟩,⟨(R u71 Z729 71),(R Z1480 u125 125),Z2425,(R u96 Z3308 96)⟩,⟨Z931,(R u96 Z1638 96),(R Z2645 u123 123),Z3575⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3863,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1129 7),(R u70 Z1947 70),Z2808⟩,⟨⟨Z580,Z4119,Z580,Z580⟩,(R (R u27 Z1344 27) u59 59),Z2203,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨Z814,Z1513,(R u121 Z2523 121),Z3351⟩,⟨Z983,(R u36 Z1704 36),(R Z2699 u100 100),Z3658⟩⟩,⟨⟨⟨Z451,Z4016,Z451,Z451⟩,(R (R Z1184 u8 8) u32 32),(R u71 Z1991 71),Z2836⟩,⟨⟨(R u6 Z647 6),(R (R Z4144 u48 48) u112 112),(R u6 Z647 6),(R u6 Z647 6)⟩,(R u96 Z1412 96),(R u109 Z2304 109),Z3198⟩,⟨Z856,Z1549,Z2571,Z3425⟩,⟨Z1004,(R u36 Z1751 36),(R Z2747 u125 125),Z3721⟩⟩,⟨⟨⟨(R u27 Z484 27),Z4041,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u57 Z1223 57),(R (R (R Z2062 u72 72) u100 100) u112 112),Z2856⟩,⟨⟨(R u7 Z688 7),Z4160,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1451 u61 61),(R u109 Z2362 109),Z3247⟩,⟨(R Z892 u66 66),(R u96 Z1620 96),(R (R Z2616 u52 52) u59 59),Z3512⟩,⟨(R Z1053 u69 69),(R (R (R u36 Z1820 36) u44 44) u52 52),Z2765,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3791,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1065 6),(R (R Z1874 u5 5) u45 45),Z2771⟩,⟨⟨Z501,Z4047,Z501,Z501⟩,(R u57 (R u27 Z1232 27) 57),(R u57 Z2078 57),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u7 Z701 7),Z4165,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1459,(R Z2381 u112 112),(R Z3261 u125 125)⟩,⟨Z898,(R u96 Z1625 96),Z2623,Z3524⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3830,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1103 70),(R u6 Z1920 6),Z2794⟩,⟨⟨Z563,Z4084,Z563,Z563⟩,Z1300,(R (R Z2166 u105 105) u122 122),Z2911⟩,⟨(R u96 Z768 96),Z1490,(R u57 Z2493 57),Z3320⟩,⟨(R (R Z950 u67 67) u91 91),(R u1 Z1650 1),Z2678,Z3591⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3875,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1146 71),Z1958,Z2815⟩,⟨⟨(R u109 Z616 109),Z4125,(R u109 Z616 109),(R u109 Z616 109)⟩,Z1375,(R (R Z2219 u105 105) u123 123),Z3098⟩,⟨(R u65 Z830 65),(R u96 Z1519 96),(R u121 Z2532 121),Z3378⟩,⟨Z990,Z1725,(R Z2721 u61 61),Z3696⟩⟩,⟨⟨⟨Z460,Z4026,Z460,Z460⟩,Z1193,(R u71 Z2000 71),Z2841⟩,⟨⟨(R u70 Z664 70),Z4149,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1417,(R (R u109 (R Z2325 u105 105) 109) u125 125),(R (R Z3207 u122 122) u125 125)⟩,⟨(R Z868 u2 2),(R u96 Z1562 96),Z2580,Z3443⟩,⟨(R Z1027 u5 5),Z1783,Z2753,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z3805,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u6 Z1074 6),Z1884,Z2781⟩,⟨⟨(R (R Z521 u67 67) u91 91),(R (R Z4055 u48 48) u112 112),(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R u121 Z1252 121),Z2124,Z2892⟩,⟨(R u71 Z714 71),Z1466,(R (R Z2404 u45 45) u48 48),(R u96 Z3294 96)⟩,⟨Z905,(R u96 Z1631 96),Z2630,Z3563⟩⟩,⟨⟨⟨Z368,Z3839,Z368,Z368⟩,(R u7 Z1116 7),(R u6 Z1925 6),Z2801⟩,⟨⟨Z569,Z4088,Z569,Z569⟩,(R Z1318 u122 122),Z2183,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨Z792,(R Z1502 u32 32),(R u57 Z2502 57),Z3328⟩,⟨Z963,(R u65 Z1679 65),Z2686,Z3602⟩⟩,⟨⟨⟨Z431,Z3880,Z431,Z431⟩,(R u71 Z1153 71),(R u7 Z1968 7),Z2821⟩,⟨⟨(R u109 Z625 109),Z4129,(R u109 Z625 109),(R u109 Z625 109)⟩,(R u27 Z1383 27),Z2253,(R (R Z3102 u122 122) u123 123)⟩,⟨(R u65 Z837 65),Z1525,Z2551,Z3385⟩,⟨Z996,(R (R Z1742 u66 66) u100 100),Z2727,Z3708⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4030,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u96 Z1200 96),Z2005,Z2846⟩,⟨⟨(R u70 Z673 70),Z4153,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1421,Z2329,Z3231⟩,⟨Z876,(R u96 Z1570 96),(R Z2589 u122 122),Z3472⟩,⟨Z1037,(R (R Z1794 u67 67) u100 100),Z2757,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3817,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1089 70),(R u109 Z1892 109),Z2785⟩,⟨⟨(R Z550 u44 44),Z4059,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1269,(R (R Z2140 u44 44) u58 58),Z2900⟩,⟨(R u71 Z723 71),(R Z1477 u125 125),(R u109 Z2421 109),Z3301⟩,⟨(R Z921 u3 3),(R u96 Z1635 96),(R Z2642 u123 123),Z3570⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3860,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1124 7),(R u70 Z1941 70),Z2805⟩,⟨⟨Z577,Z4116,Z577,Z577⟩,(R u27 Z1327 27),(R (R Z2194 u44 44) u59 59),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨(R u1 Z804 1),(R u96 Z1510 96),(R u121 Z2516 121),Z3337⟩,⟨Z978,Z1693,(R Z2696 u100 100),Z3620⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3884,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1163,(R u7 Z1977 7),Z2833⟩,⟨⟨(R u6 Z638 6),(R (R Z4141 u48 48) u112 112),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1390,(R (R Z2271 u100 100) u112 112),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z847,(R u27 Z1545 27),(R (R Z2567 u52 52) u58 58),Z3412⟩,⟨Z1001,Z1746,Z2739,Z3716⟩⟩,⟨⟨⟨(R u27 Z477 27),Z4037,(R u27 Z477 27),(R u27 Z477 27)⟩,(R Z1212 u72 72),(R (R Z2035 u8 8) u48 48),Z2853⟩,⟨⟨(R u70 Z679 70),Z4157,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1430,(R (R Z2353 u45 45) u48 48),(R (R Z3236 u59 59) u64 64)⟩,⟨Z884,(R u96 Z1614 96),Z2594,Z3495⟩,⟨Z1045,(R Z1798 u67 67),Z2761,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3826,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1097 70),(R u6 Z1909 6),Z2790⟩,⟨⟨Z554,Z4079,Z554,Z554⟩,(R Z1292 u58 58),Z2156,Z2907⟩,⟨(R u71 Z730 71),Z1481,Z2427,(R Z3311 u112 112)⟩,⟨Z937,(R u96 Z1639 96),(R Z2646 u123 123),Z3577⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3866,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1130 7),(R u70 Z1949 70),Z2811⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z4120,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R (R u27 Z1345 27) u59 59),Z2205,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨(R u65 Z821 65),Z1514,(R u121 Z2525 121),Z3372⟩,⟨Z984,(R u36 Z1705 36),Z2700,Z3661⟩⟩,⟨⟨⟨Z453,Z4018,Z453,Z453⟩,(R (R Z1187 u8 8) u32 32),(R u71 Z1993 71),Z2837⟩,⟨⟨(R u6 Z650 6),(R (R Z4145 u48 48) u112 112),(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1413 96),(R u109 Z2306 109),Z3200⟩,⟨Z858,Z1550,Z2573,Z3433⟩,⟨Z1013,(R u36 Z1752 36),(R Z2748 u125 125),Z3722⟩⟩,⟨⟨⟨Z487,Z4043,Z487,Z487⟩,(R u57 Z1225 57),(R (R (R Z2063 u72 72) u100 100) u112 112),Z2857⟩,⟨⟨(R u7 Z694 7),Z4161,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1453 u61 61),(R u109 Z2363 109),Z3257⟩,⟨(R Z894 u66 66),(R u96 Z1621 96),(R (R Z2618 u52 52) u59 59),Z3515⟩,⟨(R Z1055 u69 69),(R (R (R u36 Z1823 36) u44 44) u52 52),Z2766,Z3784⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438909 ok2438909)
