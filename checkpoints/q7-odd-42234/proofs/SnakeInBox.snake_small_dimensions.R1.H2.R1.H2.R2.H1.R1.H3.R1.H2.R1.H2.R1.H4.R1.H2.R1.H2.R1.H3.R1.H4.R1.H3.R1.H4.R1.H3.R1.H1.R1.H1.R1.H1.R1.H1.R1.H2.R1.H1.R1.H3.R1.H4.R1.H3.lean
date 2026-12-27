import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2460292 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424567) (lf 155653) (lf 155653)) (node (lf 125906229436579) (lf 125357748158536) (lf 125906229436579) (lf 125906229436579)) (lf 103916399665309) (lf 68725718605909)) (node (node (lf 647215) (lf 3539303) (lf 647215) (lf 647215)) (lf 129205167055019) (lf 125907571876035) (lf 130307766132901)) (node (node (lf 7822230218758660702340) (lf 14630821978) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3959857203) (lf 129206509461699) (lf 7584211051)) (node (node (lf 12684861589) (lf 917521) (lf 12684861589) (lf 12684861589)) (lf 9076626847213796245654) (lf 679955) (lf 3547567))) (node (node (node (lf 73733) (lf 3244351) (lf 73733) (lf 73733)) (node (lf 88858040197222780681601030) (lf 14630715482) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12819325103) (lf 8523604059)) (node (node (lf 663569) (lf 3424627) (lf 663569) (lf 663569)) (lf 7315234853) (lf 4899528771) (lf 128108474212521)) (node (node (lf 819738705199775878) (lf 1187975) (lf 819738705199775878) (lf 819738705199775878)) (lf 12550824083) (lf 14027432139) (lf 62129856946257)) (node (node (lf 12819112095) (lf 10201464856) (lf 12819112095) (lf 12819112095)) (lf 12416639157) (lf 12544200348022960848916) (lf 3293455))) (node (node (node (lf 1630343) (lf 3244363) (lf 1630343) (lf 1630343)) (node (lf 10920724715757726105608) (lf 1032312) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1450145) (lf 1777873)) (node (node (lf 12013707411) (lf 3441021) (lf 12013707411) (lf 12013707411)) (lf 4228259887) (lf 1477224663142154248) (lf 131407546245323)) (node (node (lf 1269787) (lf 15301640199) (lf 1269787) (lf 1269787)) (lf 101716973740181) (lf 6375989323) (lf 1728691)) (node (node (lf 1335331) (lf 100067638165556) (lf 1335331) (lf 1335331)) (lf 34638576115755) (lf 188022797254678) (lf 3244315))) (node (node (node (lf 630829) (lf 3391835) (lf 630829) (lf 630829)) (lf 8560081976655523119240) (lf 14161600707) (lf 15772442819)) (node (node (lf 46732801187861) (lf 1089553) (lf 46732801187861) (lf 46732801187861)) (lf 16040452263) (lf 8560262142083443769480) (lf 59930565189709)) (node (node (lf 837756402579759250) (lf 12080021521) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638307581975) (lf 62127843434569) (lf 210015244632126)) (node (node (lf 8338730055520019054755) (lf 128655075131446) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 855787295844155546) (lf 12765561280206010400794) (lf 3162411)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211577) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229502117) (lf 13422788680) (lf 125906229502117) (lf 125906229502117)) (lf 1564735) (lf 68725718556701)) (node (node (lf 1695889) (lf 3457387) (lf 1695889) (lf 1695889)) (lf 1053944579064430763) (lf 117111747322053) (lf 1062977070778040484)) (node (node (lf 30238247673875) (lf 15704563818) (lf 30238247673875) (lf 30238247673875)) (lf 3691405347) (lf 1053955576194228418) (lf 7584210991)) (node (node (lf 1302559) (lf 1015825) (lf 1302559) (lf 1302559)) (lf 31339772813353) (lf 14295916739) (lf 3227913))) (node (node (node (lf 1122437) (lf 3547567) (lf 1122437) (lf 1122437)) (node (lf 100617059360931) (lf 15301738596) (lf 100617059360931) (lf 100617059360931)) (lf 105015911309487) (lf 8523604047)) (node (node (lf 1712273) (lf 3375481) (lf 1712273) (lf 1712273)) (lf 12684992683) (lf 581699) (lf 15638003880)) (node (node (lf 31337759301653) (lf 12080021511) (lf 31337759301653) (lf 31337759301653)) (lf 31339638579237) (lf 14027432133) (lf 13577312605488510795824)) (node (node (lf 12819095703) (lf 98967321215016) (lf 12819095703) (lf 12819095703)) (lf 12416639129) (lf 121510330671253) (lf 3490067))) (node (node (node (lf 79791760533807327459983364) (lf 3211601) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 92919941079177) (lf 5033730115) (lf 827491)) (node (node (lf 14161207443) (lf 3359103) (lf 14161207443) (lf 14161207443)) (lf 7449468971) (lf 128107668906183) (lf 131407411962059)) (node (node (lf 50031738707987) (lf 917511) (lf 50031738707987) (lf 50031738707987)) (lf 103916265447573) (lf 100949364644900102929465414) (lf 25233924152)) (node (node (lf 6644080675) (lf 119858847760436) (lf 6644080675) (lf 6644080675)) (lf 11584825526706189451290) (lf 14564368585) (lf 3277089))) (node (node (node (lf 1679505) (lf 3162463) (lf 1679505) (lf 1679505)) (lf 1400875) (lf 42336097181763) (lf 59930162520133)) (node (node (lf 86321931657363) (lf 11274616837) (lf 86321931657363) (lf 86321931657363)) (lf 62125695688745) (lf 50033081278531) (lf 62129722662989)) (node (node (lf 6241361947) (lf 12482723857) (lf 6241361947) (lf 6241361947)) (lf 11437260579666835849238) (lf 114912858317001) (lf 3187075)) (node (node (lf 55528894275619) (lf 12214845494) (lf 55528894275619) (lf 55528894275619)) (lf 33539064504365) (lf 121510733373595) (lf 3326251)))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 128657088397396) (lf 1368103) (lf 1368103)) (lf 69823216705583) (lf 14832853197)) (node (node (lf 1433759) (lf 3375473) (lf 1433759) (lf 1433759)) (lf 3288703019) (lf 7822338331541218279556) (lf 7449894983)) (node (node (lf 3691192343) (lf 1089656) (lf 3691192343) (lf 3691192343)) (lf 12282405043) (lf 6241755211) (lf 7449960495)) (node (node (lf 2080595991) (lf 92369177608216) (lf 2080595991) (lf 2080595991)) (lf 66524279136297) (lf 1744981) (lf 3244301))) (node (node (node (lf 1105927) (lf 3293509) (lf 1105927) (lf 1105927)) (node (lf 819750800901554310) (lf 15704391786) (lf 819750800901554310) (lf 819750800901554310)) (lf 1564861) (lf 14967070879)) (node (node (lf 3422724115) (lf 3473785) (lf 3422724115) (lf 3422724115)) (lf 15906250925) (lf 113263121064070) (lf 59930565173323)) (node (node (lf 10330428900450345582600) (lf 12482723847) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 29140480991253) (lf 15906611405) (lf 811059)) (node (node (lf 1318945) (lf 116559507521576) (lf 1318945) (lf 1318945)) (lf 101716973658265) (lf 972894631594852500) (lf 3277077))) (node (node (node (lf 7379382255801213173892) (lf 3424597) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 128105521160359) (lf 6644359235) (lf 876643)) (node (node (lf 1220629) (lf 3473791) (lf 1220629) (lf 1220629)) (lf 91277957943850287122169894) (lf 114912455598217) (lf 1071986469458493610)) (node (node (lf 120407194837147) (lf 1015815) (lf 120407194837147) (lf 120407194837147)) (lf 846776247694688404) (lf 16040730831) (lf 68726792364093)) (node (node (lf 6644129827) (lf 12080578612) (lf 6644129827) (lf 6644129827)) (lf 105016045559963) (lf 119311240331416) (lf 3195173))) (node (node (node (lf 1679517) (lf 3391845) (lf 1679517) (lf 1679517)) (lf 10994736881380184383522) (lf 46734412161093) (lf 1603340847750594628)) (node (node (lf 117108525670547) (lf 12214255621) (lf 117108525670547) (lf 117108525670547)) (lf 11216124826914660876304) (lf 12175328513094859710530) (lf 68726792429645)) (node (node (lf 4093878293) (lf 14227767313) (lf 4093878293) (lf 4093878293)) (lf 135802102669463) (lf 941365585509941392) (lf 3293443)) (node (node (lf 55528894341157) (lf 125356808634426) (lf 55528894341157) (lf 55528894341157)) (lf 68723570860061) (lf 120410684874907) (lf 3244337)))) (node (node (node (node (lf 1597587) (lf 3195197) (lf 1597587) (lf 1597587)) (node (lf 3691323431) (lf 14228111444) (lf 3691323431) (lf 3691323431)) (lf 11732412989545260630046) (lf 14832804045)) (node (node (lf 1187857) (lf 3482023) (lf 1187857) (lf 1187857)) (lf 3288703013) (lf 8412670172896167501956) (lf 196819964149798)) (node (node (lf 100615582834835) (lf 1089662) (lf 100615582834835) (lf 100615582834835)) (lf 12550856883) (lf 7315529805) (lf 8523735087)) (node (node (lf 6375596055) (lf 116558433779736) (lf 6375596055) (lf 6375596055)) (lf 66524279119897) (lf 51132995510293) (lf 3162383))) (node (node (node (lf 581639) (lf 3457353) (lf 581639) (lf 581639)) (node (lf 31339370061863) (lf 983152) (lf 31339370061863) (lf 31339370061863)) (lf 1548465) (lf 14967054497)) (node (node (lf 5570256915) (lf 3219847) (lf 5570256915) (lf 5570256915)) (lf 8707709976289488486564) (lf 40136939708425) (lf 13355938164705535475786)) (node (node (lf 7969822190145161576596) (lf 14227767303) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11363464596172608782356) (lf 5436465223) (lf 2023635)) (node (node (lf 10805813401) (lf 11275206696) (lf 10805813401) (lf 10805813401)) (lf 34638710399019) (lf 6376022039) (lf 3408153))) (node (node (node (lf 630801) (lf 3424599) (lf 630801) (lf 630801)) (lf 128105521160357) (lf 13624713411) (lf 7181459491)) (node (node (lf 46732801122323) (lf 1089543) (lf 46732801122323) (lf 46732801122323)) (lf 11745452199) (lf 128107668906121) (lf 62129722712165)) (node (node (lf 102815008776339) (lf 10200743953) (lf 102815008776339) (lf 102815008776339)) (lf 34638441930791) (lf 16040714439) (lf 1711436585126035516)) (node (node (lf 12013838499) (lf 109963377180726) (lf 12013838499) (lf 12013838499)) (lf 105015911211163) (lf 51133398278219) (lf 3309863))) (node (node (node (lf 385041) (lf 3359079) (lf 385041) (lf 385041)) (lf 129204227498147) (lf 97926090784102505085681668) (lf 130307766132963)) (node (node (lf 117110136316053) (lf 13422862408) (lf 117110136316053) (lf 117110136316053)) (lf 11879686313) (lf 120410282221763) (lf 130307900350637)) (node (node (lf 10537361557) (lf 15301640209) (lf 10537361557) (lf 10537361557)) (lf 135801968320663) (lf 5704933443) (lf 3416479)) (node (node (lf 99517145063587) (lf 12483264570) (lf 99517145063587) (lf 99517145063587)) (lf 12685107381) (lf 990912328639266970) (lf 3424565))))) (node (node (node (node (node (lf 548869) (lf 3473719) (lf 548869) (lf 548869)) (node (lf 99517413531813) (lf 128656283091016) (lf 99517413531813) (lf 99517413531813)) (lf 12685058221) (lf 68725718605901)) (node (node (lf 9961593105864873607174) (lf 3359083) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129205167022243) (lf 117111747289283) (lf 128108474179749)) (node (node (lf 7822230220957683957892) (lf 15301640197) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3557187619) (lf 129207314800843) (lf 69826572574827)) (node (node (lf 14832345237) (lf 1187952) (lf 14832345237) (lf 14832345237)) (lf 9076653869361651826838) (lf 6107586627) (lf 3383707))) (node (node (node (lf 172037) (lf 3277119) (lf 172037) (lf 172037)) (node (lf 96218610196643) (lf 14630748250) (lf 96218610196643) (lf 96218610196643)) (lf 12819325087) (lf 6376087583)) (node (node (lf 1187977) (lf 3473779) (lf 1187977) (lf 1187977)) (lf 7315365933) (lf 5302198343) (lf 15638233288)) (node (node (lf 819742003801809030) (lf 10201653272) (lf 819742003801809030) (lf 819742003801809030)) (lf 6863008549520194945170) (lf 13758980293) (lf 62129722499121)) (node (node (lf 10671579287) (lf 10201530392) (lf 10671579287) (lf 10671579287)) (lf 101717107974313) (lf 1531274456545656852) (lf 3326223))) (node (node (node (lf 1122313) (lf 3342667) (lf 1122313) (lf 1122313)) (node (lf 10920724719606218145800) (lf 1032316) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 855787295642878112) (lf 1777825)) (node (node (lf 14161191059) (lf 3473789) (lf 14161191059) (lf 14161191059)) (lf 7449485359) (lf 1477224663142137864) (lf 130307900334283)) (node (node (lf 50031738724379) (lf 15301927012) (lf 50031738724379) (lf 50031738724379)) (lf 103915996995749) (lf 6375989319) (lf 135255098540210)) (node (node (lf 2617548835) (lf 102266661453876) (lf 2617548835) (lf 2617548835)) (lf 34638576115739) (lf 188021991850006) (lf 3277083))) (node (node (node (lf 9887797121271134814212) (lf 3195229) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8560118005452542083208) (lf 15235342531) (lf 15772442787)) (node (node (lf 83417800140907063963435012) (lf 1187973) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16040583343) (lf 8560262142083443753096) (lf 59930565189677)) (node (node (lf 981871590655615122) (lf 12080783412) (lf 981871590655615122) (lf 981871590655615122)) (lf 11437260579666835947558) (lf 62127843418185) (lf 210015244501054)) (node (node (lf 1351717) (lf 12214730806) (lf 1351717) (lf 1351717)) (lf 846779546229620890) (lf 12765570287405265141786) (lf 3195179)))) (node (node (node (node (lf 1204357) (lf 3227961) (lf 1204357) (lf 1204357)) (node (lf 6641602578041397330052) (lf 13422805064) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 34638576148527) (lf 12839352759550854397980)) (node (node (lf 1302663) (lf 3309933) (lf 1302663) (lf 1302663)) (lf 1053944578930204834) (lf 125907840344261) (lf 1044961022799544484)) (node (node (lf 1677910035) (lf 917509) (lf 1677910035) (lf 1677910035)) (lf 3691405331) (lf 1053962173398221003) (lf 69826572574799)) (node (node (lf 2214846487) (lf 1187964) (lf 2214846487) (lf 2214846487)) (lf 31339772813337) (lf 14295916691) (lf 3326217))) (node (node (node (lf 1220741) (lf 3457347) (lf 1220741) (lf 1220741)) (node (lf 783718705347707014) (lf 15301804132) (lf 783718705347707014) (lf 783718705347707014)) (lf 105015911309471) (lf 8523603999)) (node (node (lf 1204243) (lf 3408249) (lf 1204243) (lf 1204243)) (lf 15906218155) (lf 647239) (lf 128108407095464)) (node (node (lf 10330428900450345598996) (lf 12080701492) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 31339638579221) (lf 15906513101) (lf 1657386792661942320)) (node (node (lf 14966579351) (lf 100066832859176) (lf 14966579351) (lf 14966579351)) (lf 101717107875993) (lf 990910679573217476) (lf 3522835))) (node (node (node (lf 79791760605864921497911300) (lf 3342673) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 128104447402149) (lf 5570601027) (lf 7181475939)) (node (node (lf 12013756563) (lf 3383707) (lf 12013756563) (lf 12013756563)) (lf 4228243495) (lf 128106595147913) (lf 129207851638955)) (node (node (lf 10404224882845128286226) (lf 1106032) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846777897163571364) (lf 14027448523) (lf 25233924152)) (node (node (lf 2886000675) (lf 125356405981236) (lf 2886000675) (lf 2886000675)) (lf 11584834533905444192282) (lf 14564368537) (lf 3326241))) (node (node (node (lf 1417349) (lf 3318163) (lf 1417349) (lf 1417349)) (lf 10994520702001000833058) (lf 46734143692867) (lf 59930162520101)) (node (node (lf 99516071190675) (lf 11275378728) (lf 99516071190675) (lf 99516071190675)) (lf 62125695672361) (lf 58829979639883) (lf 62129722662957)) (node (node (lf 2214830101) (lf 12483436602) (lf 2214830101) (lf 2214830101)) (lf 11437260579116744491030) (lf 14027448525) (lf 3195139)) (node (node (lf 29140078370853) (lf 109963645616186) (lf 29140078370853) (lf 29140078370853)) (lf 33539064504349) (lf 122610245066955) (lf 3457327)))) (node (node (node (node (lf 1335431) (lf 3391803) (lf 1335431) (lf 1335431)) (node (lf 2751782947) (lf 14227996756) (lf 2751782947) (lf 2751782947)) (lf 69823216705567) (lf 14832853149)) (node (node (lf 1695903) (lf 3408241) (lf 1695903) (lf 1695903)) (lf 3020251173) (lf 8412634141899923931268) (lf 6644359207)) (node (node (lf 3691175955) (lf 1015813) (lf 3691175955) (lf 3691175955)) (lf 12550840499) (lf 7315497035) (lf 69826438324303)) (node (node (lf 4228112411) (lf 98966247473176) (lf 4228112411) (lf 4228112411)) (lf 66524279136281) (lf 51132995625029) (lf 3260685))) (node (node (node (lf 73735) (lf 3342661) (lf 73735) (lf 73735)) (node (lf 1384489) (lf 15704457322) (lf 1384489) (lf 1384489)) (lf 1564857) (lf 122610177917086)) (node (node (lf 5570207763) (lf 3506553) (lf 5570207763) (lf 5570207763)) (lf 12684992677) (lf 113263053914246) (lf 59930565173291)) (node (node (lf 88520954929301) (lf 12483354682) (lf 88520954929301) (lf 88520954929301)) (lf 33538930286629) (lf 8707854109071898132676) (lf 679987)) (node (node (lf 1297054836638056464) (lf 119858042454056) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 12416524441) (lf 990909030104334484) (lf 3162391))) (node (node (node (lf 7379454313395251101828) (lf 3490133) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 128104447402121) (lf 6644392003) (lf 811075)) (node (node (lf 29138736029715) (lf 3539327) (lf 29138736029715) (lf 29138736029715)) (lf 11879702699) (lf 128107668906181) (lf 1062978719843958954)) (node (node (lf 102814874558611) (lf 1106044) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163456660) (lf 14966972619) (lf 208915598770268)) (node (node (lf 87650737709102135901454371) (lf 12080611380) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916399648939) (lf 1794139) (lf 3227941))) (node (node (node (lf 1679533) (lf 3424613) (lf 1679533) (lf 1679533)) (lf 102816082665643) (lf 55530505183301) (lf 1603340847750594596)) (node (node (lf 117110136283283) (lf 12214902838) (lf 117110136283283) (lf 117110136283283)) (lf 97318524526761) (lf 12175328519692063703115) (lf 68726792429613)) (node (node (lf 6241361941) (lf 14228267092) (lf 6241361941) (lf 6241361941)) (lf 105015642742935) (lf 1728595) (lf 3318163)) (node (node (lf 88253503491431971867082756) (lf 128655343566906) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723570810925) (lf 999920078253867210) (lf 3309873)))) (node (node (node (node (lf 1597603) (lf 3277117) (lf 1597603) (lf 1597603)) (node (lf 3154436131) (lf 125358956118106) (lf 3154436131) (lf 3154436131)) (lf 11732696719070832541726) (lf 14832803997)) (node (node (lf 139273) (lf 3506545) (lf 139273) (lf 139273)) (lf 4094042157) (lf 1630279) (lf 196819158614054)) (node (node (lf 100615985504407) (lf 139271) (lf 100615985504407) (lf 100615985504407)) (lf 12282388643) (lf 6241755205) (lf 16040935630)) (node (node (lf 6375858207) (lf 119856968712216) (lf 6375858207) (lf 6375858207)) (lf 66524279021593) (lf 1531274456545771588) (lf 3211535))) (node (node (node (lf 1122439) (lf 3490121) (lf 1122439) (lf 1122439)) (node (lf 31339370061861) (lf 1015920) (lf 31339370061861) (lf 31339370061861)) (lf 1548449) (lf 1827025)) (node (node (lf 82814444134824463330082835) (lf 3375485) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1433647) (lf 44535120437257) (lf 13355938164705535475754)) (node (node (lf 7969822186296669536392) (lf 14228185172) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11363446580124630417428) (lf 6376005711) (lf 2023603)) (node (node (lf 10805813401) (lf 11275272232) (lf 10805813401) (lf 10805813401)) (lf 34638710399003) (lf 5570617367) (lf 3490073))) (node (node (node (lf 237573) (lf 3473751) (lf 237573) (lf 237573)) (lf 128104984289417) (lf 14161584323) (lf 15772459235)) (node (node (lf 29139004497941) (lf 1106053) (lf 29139004497941) (lf 29139004497941)) (lf 12819226795) (lf 8560262142083443769540) (lf 68727060930667)) (node (node (lf 120407194820755) (lf 10201735192) (lf 120407194820755) (lf 120407194820755)) (lf 34638441930775) (lf 16040845519) (lf 1711436585126035516)) (node (node (lf 15235063971) (lf 116560447045686) (lf 15235063971) (lf 15235063971)) (lf 102816351084699) (lf 51133398278171) (lf 3408169))) (node (node (node (lf 647185) (lf 3408231) (lf 647185) (lf 647185)) (lf 129205167038635) (lf 97926681079912863791333380) (lf 128108474425541)) (node (node (lf 117110136348821) (lf 14227767301) (lf 117110136348821) (lf 117110136348821)) (lf 797232803100295312) (lf 129206375243971) (lf 130307833036972)) (node (node (lf 12684861595) (lf 15302008932) (lf 12684861595) (lf 12684861595)) (lf 7010591510958326464662) (lf 5704933395) (lf 3449251)) (node (node (lf 125905424130211) (lf 12483280954) (lf 125905424130211) (lf 125905424130211)) (lf 12685107373) (lf 999919527894007962) (lf 3506485))))) (node (node (node (node (node (lf 286739) (lf 3506487) (lf 286739) (lf 286739)) (node (lf 125905692598437) (lf 13422690376) (lf 125905692598437) (lf 125905692598437)) (lf 12685058205) (lf 68725718605853)) (node (node (lf 1302673) (lf 3391851) (lf 1302673) (lf 1302673)) (lf 837765199746654370) (lf 125907840311491) (lf 130307497435301)) (node (node (lf 7822230220957885309060) (lf 15301910628) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3557187603) (lf 129207314768067) (lf 8523751535)) (node (node (lf 14832607389) (lf 983057) (lf 14832607389) (lf 14832607389)) (lf 9076653868811560468630) (lf 6107586579) (lf 3178761))) (node (node (node (lf 303109) (lf 3309887) (lf 303109) (lf 303109)) (node (lf 100616656707747) (lf 14630764634) (lf 100616656707747) (lf 100616656707747)) (lf 12819292335) (lf 69825364451407)) (node (node (lf 1319057) (lf 3539315) (lf 1319057) (lf 1319057)) (lf 11879686315) (lf 5302198343) (lf 15638233256)) (node (node (lf 819742003734659206) (lf 11274616839) (lf 819742003734659206) (lf 819742003734659206)) (lf 1482805) (lf 14832738507) (lf 1657386792662171728)) (node (node (lf 12819095707) (lf 10201563160) (lf 12819095707) (lf 12819095707)) (lf 101717107974297) (lf 121510599237829) (lf 3358995))) (node (node (node (lf 40134926082057) (lf 3457359) (lf 40134926082057) (lf 40134926082057)) (lf 10920724719606218129416) (lf 1597507) (lf 999920078052524192)) (node (node (lf 10403111059) (lf 3506557) (lf 10403111059) (lf 10403111059)) (lf 3154468903) (lf 128106595147973) (lf 130307900334251)) (node (node (lf 50029859659795) (lf 15704342535) (lf 50029859659795) (lf 50029859659795)) (lf 103915996995733) (lf 7449731143) (lf 2023606)) (node (node (lf 2885984291) (lf 109963242962996) (lf 2885984291) (lf 2885984291)) (lf 11584834534455804051498) (lf 188022797156374) (lf 3178785))) (node (node (node (lf 1286289) (lf 3277149) (lf 1286289) (lf 1286289)) (lf 8560118009301034123400) (lf 8338874188302428700867) (lf 1053967672365564066)) (node (node (lf 83418980732527781374738436) (lf 10200743941) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8781505959783715651750) (lf 1663051) (lf 68726792478765)) (node (node (lf 1286173) (lf 12214255633) (lf 1286173) (lf 1286173)) (lf 11437260579666835947542) (lf 12396576851988690042896) (lf 1720444884026638398)) (node (node (lf 29139809902627) (lf 12214796342) (lf 29139809902627) (lf 29139809902627)) (lf 855786745484361882) (lf 122610379350219) (lf 3244331)))) (node (node (node (node (lf 1335429) (lf 3277113) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 119860995244116) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 34638576148511) (lf 12839492372788972978204)) (node (node (lf 1433735) (lf 3342701) (lf 1433735) (lf 1433735)) (lf 1053944579064422562) (lf 125908377215173) (lf 1062975421309026468)) (node (node (lf 30238650343447) (lf 1089648) (lf 30238650343447) (lf 30238650343447)) (lf 3959840803) (lf 1679437) (lf 69826572574767)) (node (node (lf 4228128799) (lf 1032209) (lf 4228128799) (lf 4228128799)) (lf 66524279136309) (lf 14698569923) (lf 3178765))) (node (node (node (lf 1351813) (lf 3195205) (lf 1351813) (lf 1351813)) (node (lf 819747502366670982) (lf 15301836900) (lf 819747502366670982) (lf 819747502366670982)) (lf 860289795624386718) (lf 12913288357382577569822)) (node (node (lf 1543675923) (lf 3424633) (lf 1543675923) (lf 1543675923)) (lf 11879686309) (lf 113812943986883) (lf 1925227)) (node (node (lf 10330428896601853558792) (lf 12214255623) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 33538661834789) (lf 14832738501) (lf 1657386792527724592)) (node (node (lf 14966841503) (lf 102265856147496) (lf 14966841503) (lf 14966841503)) (lf 12416622761) (lf 8117540287063797563540) (lf 3178773))) (node (node (node (lf 110512261243017) (lf 3375445) (lf 110512261243017) (lf 110512261243017)) (lf 97318121824393) (lf 6644342851) (lf 6778806339)) (node (node (lf 14161240211) (lf 3408255) (lf 14161240211) (lf 14161240211)) (lf 7449468967) (lf 119311039013061) (lf 1071986469458690250)) (node (node (lf 10404368998033204142098) (lf 983047) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163571348) (lf 14027448519) (lf 25233924152)) (node (node (lf 3422871587) (lf 128654940913716) (lf 3422871587) (lf 3422871587)) (lf 105016045559987) (lf 119311307448473) (lf 3359011))) (node (node (node (lf 1679493) (lf 3514795) (lf 1679493) (lf 1679493)) (lf 10994736874783114616866) (lf 46734412128323) (lf 55531981545509)) (node (node (lf 117108257235091) (lf 12080021509) (lf 117108257235091) (lf 117108257235091)) (lf 11215841098488869093392) (lf 58829979607107) (lf 68727060930637)) (node (node (lf 4093911069) (lf 13422362641) (lf 4093911069) (lf 4093911069)) (lf 135802505339063) (lf 14027448521) (lf 3219847)) (node (node (lf 55528357437477) (lf 116560715481146) (lf 55528357437477) (lf 55528357437477)) (lf 68723570860085) (lf 122610245066907) (lf 3178801)))) (node (node (node (node (lf 1597575) (lf 3440955) (lf 1597575) (lf 1597575)) (node (lf 30239724216359) (lf 14228062292) (lf 30239724216359) (lf 30239724216359)) (lf 69823216672815) (lf 121510733455565)) (node (node (lf 1695919) (lf 3441009) (lf 1695919) (lf 1695919)) (lf 4094009387) (lf 8412670170696942895236) (lf 7449665575)) (node (node (lf 3691241495) (lf 1089660) (lf 3691241495) (lf 3691241495)) (lf 12148170915) (lf 5436448837) (lf 69826438324271)) (node (node (lf 6375596059) (lf 100065759117336) (lf 6375596059) (lf 6375596059)) (lf 31339638497305) (lf 51132995624981) (lf 3293453))) (node (node (node (lf 188423) (lf 3375433) (lf 188423) (lf 188423)) (node (lf 26940786663461) (lf 15704490090) (lf 26940786663461) (lf 26940786663461)) (lf 1564833) (lf 1827037)) (node (node (lf 1812127763) (lf 3539321) (lf 1812127763) (lf 1812127763)) (lf 15906218149) (lf 1646665) (lf 61030076801099)) (node (node (lf 6789122479188201341064) (lf 13422362631) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538930286613) (lf 1695823) (lf 203416228479026)) (node (node (lf 10805829785) (lf 125355600674856) (lf 10805829785) (lf 10805829785)) (lf 1531963) (lf 990910679573102740) (lf 3211543))) (node (node (node (lf 237585) (lf 3359063) (lf 237585) (lf 237585)) (lf 97318121808009) (lf 97322144410151951708749891) (lf 811043)) (node (node (lf 46730922074131) (lf 57349) (lf 46730922074131) (lf 46730922074131)) (lf 12819243183) (lf 128106595131529) (lf 1071985919098699946)) (node (node (lf 120407060603027) (lf 1032199) (lf 120407060603027) (lf 120407060603027)) (lf 1499191) (lf 16040714443) (lf 208915598770236)) (node (node (lf 11208532131) (lf 12080627764) (lf 11208532131) (lf 11208532131)) (lf 103916399583387) (lf 52233044189259) (lf 3309861))) (node (node (node (lf 918828892453732484) (lf 3457381) (lf 918828892453732484) (lf 918828892453732484)) (lf 129204361732267) (lf 55531042054213) (lf 1603336999258325028)) (node (node (lf 99516339658901) (lf 12482723845) (lf 99516339658901) (lf 99516339658901)) (lf 11879702701) (lf 120410416455883) (lf 110016382146554406048989228)) (node (node (lf 6241624093) (lf 14630469649) (lf 6241624093) (lf 6241624093)) (lf 135802505322663) (lf 696403) (lf 3326211)) (node (node (lf 88255274378863047984037892) (lf 12483166266) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723570810909) (lf 999920078253867162) (lf 3375413)))) (node (node (node (node (lf 873787397950718084) (lf 3162431) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3691307043) (lf 128657491050586) (lf 3691307043) (lf 3691307043)) (lf 11732696719070832476190) (lf 1826911)) (node (node (lf 270353) (lf 3359091) (lf 270353) (lf 270353)) (lf 7315267629) (lf 43435608825923) (lf 196819963920422)) (node (node (lf 100615985488019) (lf 1187847) (lf 100615985488019) (lf 100615985488019)) (lf 12282388627) (lf 7315497029) (lf 16040935598)) (node (node (lf 10805829787) (lf 125354526933016) (lf 10805829787) (lf 10805829787)) (lf 11511025036863824265240) (lf 1531274456545771540) (lf 3244303))) (node (node (node (lf 1237127) (lf 3162443) (lf 1237127) (lf 1237127)) (node (lf 26940786647049) (lf 1032304) (lf 26940786647049) (lf 26940786647049)) (lf 1515697) (lf 1810649)) (node (node (lf 10134659219) (lf 3391869) (lf 10134659219) (lf 10134659219)) (lf 3288719403) (lf 1477224663142154308) (lf 13355938164705535279146)) (node (node (lf 7969822190145161576584) (lf 14630469639) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11363464594523139899412) (lf 7449747535) (lf 1859795)) (node (node (lf 1319069) (lf 11275305000) (lf 1319069) (lf 1319069)) (lf 33539064487979) (lf 6375923735) (lf 3162395))) (node (node (node (lf 368669) (lf 3490135) (lf 368669) (lf 368669)) (lf 6789194545579406164104) (lf 15235326147) (lf 15369789635)) (node (node (lf 46731190542357) (lf 139269) (lf 46731190542357) (lf 46731190542357)) (lf 16040452267) (lf 7969930299079227113608) (lf 62129722712141)) (node (node (lf 120409073901723) (lf 11274616849) (lf 120409073901723) (lf 120409073901723)) (lf 34638307680295) (lf 8781650092566125297862) (lf 69826438225983)) (node (node (lf 11476983971) (lf 119858981978166) (lf 11476983971) (lf 11476983971)) (lf 855787295844221098) (lf 12765570287955625001034) (lf 3424553))) (node (node (node (lf 385055) (lf 3424615) (lf 385055) (lf 385055)) (lf 102816082649251) (lf 112713432342723) (lf 128108474425509)) (node (node (lf 6641530511650192507012) (lf 14228168788) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1466419) (lf 129207314784459) (lf 130307430383788)) (node (node (lf 14832345243) (lf 15704342545) (lf 14832345243) (lf 14832345243)) (lf 9076653869361651925158) (lf 745555) (lf 3482023)) (node (node (lf 99517413499043) (lf 116561655005256) (lf 99517413499043) (lf 99517413499043)) (lf 12685107357) (lf 1810525) (lf 3522869))))) (node (node (node (node (node (lf 548883) (lf 3522871) (lf 548883) (lf 548883)) (node (lf 125906229469349) (lf 13422755912) (lf 125906229469349) (lf 125906229469349)) (lf 851282596235411612) (lf 68725718556749)) (node (node (lf 1433745) (lf 3441003) (lf 1433745) (lf 1433745)) (lf 1053937981860438178) (lf 125908377182403) (lf 1062977070778040516)) (node (node (lf 1237015) (lf 15704342533) (lf 1237015) (lf 1237015)) (lf 3959873587) (lf 981897982156300482) (lf 7584211023)) (node (node (lf 8117414157133615939732) (lf 1187960) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1515577) (lf 14698586323) (lf 3211529))) (node (node (node (lf 565253) (lf 3350935) (lf 565253) (lf 565253)) (node (lf 100617059377319) (lf 128658162139236) (lf 100617059377319) (lf 100617059377319)) (lf 12819292319) (lf 69825364451359)) (node (node (lf 1450129) (lf 3252619) (lf 1450129) (lf 1450129)) (lf 11611234469) (lf 598087) (lf 128108407095464)) (node (node (lf 1253401) (lf 11275395112) (lf 1253401) (lf 1253401)) (lf 33538930286643) (lf 15906480331) (lf 1657386792662171696)) (node (node (lf 14966579355) (lf 10201579544) (lf 14966579355) (lf 14966579355)) (lf 12416639145) (lf 119311307415701) (lf 3391763))) (node (node (node (lf 79790579942186610048679940) (lf 3178833) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 97318121824421) (lf 4765294659) (lf 1859683)) (node (node (lf 12013723795) (lf 3539325) (lf 12013723795) (lf 12013723795)) (lf 4228243499) (lf 128107132035271) (lf 130307900137643)) (node (node (lf 50031738740763) (lf 15704580202) (lf 50031738740763) (lf 50031738740763)) (lf 103916265447589) (lf 7449862223) (lf 3080313)) (node (node (lf 3422855203) (lf 116560312827956) (lf 3422855203) (lf 3422855203)) (lf 11584834534455804051482) (lf 1540282755110715414) (lf 3211553))) (node (node (node (lf 1417361) (lf 3342685) (lf 1417361) (lf 1417361)) (lf 8560118009301034107016) (lf 1613893) (lf 1876069)) (node (node (lf 83418980840616371454885892) (lf 10201636888) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1450033) (lf 58829979623499) (lf 68727060930661)) (node (node (lf 4093878299) (lf 12215001142) (lf 4093878299) (lf 4093878299)) (lf 11437233557518980268054) (lf 12396716465226540220432) (lf 3162371)) (node (node (lf 55528088969251) (lf 12214829110) (lf 55528088969251) (lf 55528088969251)) (lf 1548349) (lf 121510733439179) (lf 3309867)))) (node (node (node (node (lf 1597573) (lf 3309881) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 125358553464916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823216705591) (lf 14832853205)) (node (node (lf 1695879) (lf 3285391) (lf 1695879) (lf 1695879)) (lf 1417261) (lf 125908377247941) (lf 1062977070777794724)) (node (node (lf 2080579607) (lf 983045) (lf 2080579607) (lf 2080579607)) (lf 3959840787) (lf 5436448843) (lf 8523735147)) (node (node (lf 6375612447) (lf 1187966) (lf 6375612447) (lf 6375612447)) (lf 31339772715033) (lf 14698569875) (lf 3195149))) (node (node (node (lf 1613957) (lf 3227973) (lf 1613957) (lf 1613957)) (node (lf 819750800968704134) (lf 15301853284) (lf 819750800968704134) (lf 819750800968704134)) (lf 12819341497) (lf 14967070927)) (node (node (lf 1812111379) (lf 3449251) (lf 1812111379) (lf 1812111379)) (lf 12685025453) (lf 109964519030918) (lf 61030211084331)) (node (node (lf 10330428900450345598984) (lf 12214919222) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 33538661834773) (lf 15906480325) (lf 811091)) (node (node (lf 8191210140627843104918) (lf 109962437656616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12416622745) (lf 990910679573217428) (lf 3227925))) (node (node (node (lf 6198790635083801870468) (lf 3391829) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 128104984289447) (lf 5033746499) (lf 6778806307)) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449600047) (lf 128107132035269) (lf 1071986469458690218)) (node (node (lf 102815008792731) (lf 1106040) (lf 102815008792731) (lf 102815008792731)) (lf 828761849185206420) (lf 14966989007) (lf 25233924152)) (node (node (lf 6644097059) (lf 12080513076) (lf 6644097059) (lf 6644097059)) (lf 105016045559979) (lf 14564270233) (lf 3178789))) (node (node (node (lf 1417373) (lf 3375461) (lf 1417373) (lf 1417373)) (lf 10994736881380318609451) (lf 55531042021443) (lf 59930162274341)) (node (node (lf 99516339626131) (lf 12080685108) (lf 99516339626131) (lf 99516339626131)) (lf 11216124826914795126800) (lf 12175256455500821782594) (lf 68727060930605)) (node (node (lf 6241394717) (lf 13422960712) (lf 6241394717) (lf 6241394717)) (lf 135802102669479) (lf 14027432137) (lf 3227907)) (node (node (lf 55528894308389) (lf 119859250413626) (lf 55528894308389) (lf 55528894308389)) (lf 68723570860077) (lf 122610245001371) (lf 3211569)))) (node (node (node (node (lf 1335443) (lf 3522875) (lf 1335443) (lf 1335443)) (node (lf 3154452519) (lf 14228095060) (lf 3154452519) (lf 3154452519)) (lf 69823216672799) (lf 121510733455517)) (node (node (lf 927837191354318982) (lf 3457393) (lf 927837191354318982) (lf 927837191354318982)) (lf 7315234859) (lf 8412670172895966150788) (lf 196819964149830)) (node (node (lf 84022336846697872777953286) (lf 1032197) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12148170899) (lf 6241787981) (lf 8523735119)) (node (node (lf 4228112407) (lf 102264782405656) (lf 4228112407) (lf 4228112407)) (lf 66524279119913) (lf 46734814781461) (lf 3326221))) (node (node (node (lf 319495) (lf 3424585) (lf 319495) (lf 319495)) (node (lf 22542605918217) (lf 15704506474) (lf 22542605918217) (lf 22542605918217)) (lf 1548473) (lf 1827033)) (node (node (lf 3422740499) (lf 3187075) (lf 3422740499) (lf 3422740499)) (lf 15906349229) (lf 44535120453701) (lf 61030076801067)) (node (node (lf 7969714099905612644488) (lf 13422878792) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11363464596172608782372) (lf 5436465227) (lf 2023651)) (node (node (lf 1319071) (lf 128654135607336) (lf 1319071) (lf 1319071)) (lf 34638710399027) (lf 6376022087) (lf 3277079))) (node (node (node (lf 368657) (lf 3408215) (lf 368657) (lf 368657)) (lf 128104984289445) (lf 13356277955) (lf 7181459523)) (node (node (lf 46731190509587) (lf 1105925) (lf 46731190509587) (lf 46731190509587)) (lf 16040468655) (lf 128107132035209) (lf 1941613)) (node (node (lf 120409073885339) (lf 1106046) (lf 120409073885339) (lf 120409073885339)) (lf 31339772796951) (lf 14966972615) (lf 208915598639164)) (node (node (lf 11476967587) (lf 102266795671606) (lf 11476967587) (lf 11476967587)) (lf 105015911276699) (lf 52233044189211) (lf 3227943))) (node (node (node (lf 253969) (lf 3506533) (lf 253969) (lf 253969)) (lf 102815948431523) (lf 55531042086981) (lf 1603340847750348836)) (node (node (lf 117108525703317) (lf 12483338298) (lf 117108525703317) (lf 117108525703317)) (lf 11879702697) (lf 129206509478091) (lf 130307900350669)) (node (node (lf 10805813403) (lf 14630920282) (lf 10805813403) (lf 10805813403)) (lf 135802505322647) (lf 6107603027) (lf 3350935)) (node (node (lf 95119098552483) (lf 12483231802) (lf 95119098552483) (lf 95119098552483)) (lf 11658617006051033448476) (lf 999920078253801626) (lf 3391797)))) (node (node (node (node (lf 1089541) (lf 3211583) (lf 1089541) (lf 1089541)) (node (lf 3691372583) (lf 14630649946) (lf 3691372583) (lf 3691372583)) (lf 12819325111) (lf 6376087631)) (node (node (lf 401425) (lf 3391859) (lf 401425) (lf 401425)) (lf 4094009381) (lf 4899528771) (lf 1612349146315407398)) (node (node (lf 711652314142883974) (lf 1105937) (lf 711652314142883974) (lf 711652314142883974)) (lf 12550824099) (lf 7315628109) (lf 16040706222)) (node (node (lf 10805829783) (lf 128653061865496) (lf 10805829783) (lf 10805829783)) (lf 11511308765289750265880) (lf 1531270608053633044) (lf 3260687))) (node (node (node (lf 1368199) (lf 3195211) (lf 1368199) (lf 1368199)) (node (lf 10920724719606218145828) (lf 1015928) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1515681) (lf 1810641)) (node (node (lf 10403094675) (lf 3416479) (lf 10403094675) (lf 10403094675)) (lf 3288719399) (lf 1477220814650114056) (lf 13355938164155175485482)) (node (node (lf 7969822190145161560200) (lf 14630838362) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11363464596172608667668) (lf 5302214727) (lf 1859763)) (node (node (lf 1319065) (lf 11275321384) (lf 1319065) (lf 1319065)) (lf 33539064487963) (lf 188022797254726) (lf 3195163))) (node (node (node (lf 630813) (lf 3359067) (lf 630813) (lf 630813)) (lf 8560118009301034123428) (lf 13624729795) (lf 15369789603)) (node (node (lf 46732801155093) (lf 1187845) (lf 46732801155093) (lf 46732801155093)) (lf 12819226791) (lf 8560262138234951729288) (lf 68726792478821)) (node (node (lf 120409073868947) (lf 11275477032) (lf 120409073868947) (lf 120409073868947)) (lf 34638307680279) (lf 1712209) (lf 210015244632158)) (node (node (lf 12013854883) (lf 125356540198966) (lf 12013854883) (lf 12013854883)) (lf 855787295844221082) (lf 12765570287955625000986) (lf 3457321))) (node (node (node (lf 647199) (lf 3457383) (lf 647199) (lf 647199)) (lf 129204361715875) (lf 117111478853827) (lf 130307766132933)) (node (node (lf 7822122132367603810436) (lf 14630469637) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3691421747) (lf 120410416439491) (lf 1957999)) (node (node (lf 10805813397) (lf 15704662122) (lf 10805813397) (lf 10805813397)) (lf 9076653869361651925142) (lf 680003) (lf 3514795)) (node (node (lf 125905692565667) (lf 119860189937736) (lf 125905692565667) (lf 125905692565667)) (lf 103916399665325) (lf 51133398294605) (lf 3359031))))))
set_option maxRecDepth 524288 in
private def p2460292 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12c23c80d50259035e119884f0fee247446f80a7014602643a388a9115a1e0c3bd8879112a1a6434b87250e4e08442238515096e09741c38bd70eda1dac3c7882d0012018c23c830501ae15ec19c81750b392f5e15f80990fde0bb25eac2ff06c92f4e35f86bb0a2613ba5e8c0db06712c3606f8b0c94cb299443c4bcf923a237c04c8109021a29625e6c78d00c52f2e1f38bc997521d5a5e3cb050e952f163a586db14a329444564bc38aea037c2ce4bc188ea19c252aca550f1d2efe1cc874a94e71da45394bbd8e8e2eee454878310aa2ee625385be976f1b7c3a94bb58e8e037c5d9c8b310a616725d8c0df06712ebe3388a5110e52eb636d8bab8ea62ea65c488bc907b22dc41e4ba788b2148c24b4ba58b0e17d25d1c75711762e863c188c914b92e7e29585290d0d2e761d3837c973714b42484b998a5a125a5cbc395172b01140984b93876606fc09e47db8fb61fda5c8c4810d152e3e54d8746971723ec5c58b14971b167c5c5c84f17131de45c3c8ab0e8d2e1659887469073226441c477d897e20e43be88b10e8d2e0e36b8686970312342da4b7f8e962c545becaed11552dee57685a296f31e0c42a85be96db1d4c5adcae111751f6e45f87da95fb2b042df4ac5915e21623fec8cb10a91f16559886e80b7041c487811111e2016c1cd839911d223b43fe87c5122d1ff618883870e6e2d6c3a383e711560d2c3bc820710e22d8a3e2cafd08122db202dc90f158a23b4088810f122e016c46e8025004600843a588a9115622cc3c187790efe21e446487f70f760cec56481310e6206cc3e287690f3220743fe841905960b3c34f85bd0ebd2dde041841916eb1e7c4478822958b044456288f10742245c39d890f0e9622a43c188791192242c083870515ce1d7c20485bd06f62bee108869c958b0444478890f021e041c5628916903322e440c4a7d94fa218a562c025004600843a588ab11661de43bf87f70f7604c457d8ac511d92bee02d88dd03661f143b4879915f52dce3288b71894e1a5a5b7c65b0e852b16564833b11ea0bf458c841f074e0e14474821115892db63a388a90f0623243b08705121514f629d853c95f70c443fe8409070a0dfc1088afa90d322dc4344b6b85ee110a5b4c31307f20d2a3d1c0830eee1e8a5b3c3ed078d20d643c88cb10692d960af85fa96c72d644814b6185fe0cea3eec8af0fb92d7e570886e96bb1c5c3af4b5b870e1d1c4558779109e21c445e88df003e2c5447d8b591206081c1a58403080a01d424789130d1a1b5c3aa4b59804e00945694b57891a1a1a527ca4f0ff12d56527885096a71c145a8c6490d2d2d3e324869a969b2c5447d4b4b8c921c1434c4b19883e2c625a4c761168f299446447b996821ee25a2c2df012d2d0e3bf88b30e9514f629e875e968322fc3fb4b3f8c3a2cf6577875e967722fc4384b3991662cde43687ba966b1864599c4890b552cc63bd88ac8f7b22dc3de4b2f8e0a1d82596c5fd0be92cae18983de9653020c0a6879b0f7f22e43df4b278dce2aba592c78311922c8e382875e964316fc2a2875e963f1c2c3af4b1d8f0623243b14b1b8c5e140c2fb4b1986320dfa58bc8c90f0622443934b15804e008c5864b13840e1a843444b1191622a5434c4b0f891e01d2586c5750b3d1f7e3be87de95f70e8c57d4b0b890616aa584c78311921d7a583c74d0eae2c164558b03917e22f2580c779117a1d5a57fc77910f52bf618883a106fd2bee4748ac5804a0084120cac504811ff646e88d50e9622a43c188c90ec61d842a387fc95eb161c57a4af995720cda57bc78311921d8257ac60f0be91ff638c80828f031e043fe4af3909e1de4578c8ab0e952bbe571874a90a71dfc42947fb90a621b43fd4aed917e213a575cae110692ba638b876095cf1c143a78ae58ec22b8e4548ae19196232256fc48100392b76373890295b71a5c56ccab311512b5e54d874c95ab22b4457889495a7192433a47d7914e1f5a568c3c510231e0c4084acf85fa1cd2566c783159722a43a64ac986022b1e012802306752b163ef877d11621d3241dc77f10752b0e25585bf0a8e1a5a560c859157f22bc4674abd8ca21cd255dc57d0c3e12ac2df4ab98e9a2a6654c87f6956f0c041f68336956b194c2bf87349567232c43c4ab188ea19d2557c6490ce52ab637686ef00c52aae07985ae9553100c03a4aa7857a09aa552c68b0d1214bc2484aa385061b52550c64b0db21aea441c8bb1196220a54fc5050506007254ec27d07c92a6e4388a99917e22aa54bc11502262962401c803152b226443f4a93866e2a460f1868c951f034419d4a8d87be06b42fa4a8b82be17d2544c42307bd21d63be8874950f04441b24a8584320d8a541c76d01b21dac0044a6d801207c45364a818b1e163400e4a7f8d9e1b5415b852700e929f645c87c694f71e6c53cc06314ef1db43c74a758e021a62539c767001129c633085050da529be0048a6d80c61d9c45b878c94d71d341b188a914d3232c3ff4a6194c21e62533c85514cb1e0c531c8a90e8d298645b884694bf0c4c1fc83de94bb103c3b04a5b895a13fc2324a59843a087c52bc00901061dac45c879a94ab1db4529c79b010529463a98a4f8ef62302526c7350e92227446588a89497117422c86cc94930eac09e4a47840e1a2a522c02b017e05e40b0808500e9) (ReplayFast.packedGroup 6 0x68c08e85f5142217f46164b2d927625cc64e811f142203145968c2c95bf173c56f411d8632047264ec11f018a0f942fd82810a06025a56fc6a10232013413184df03f62b7a649cc930d2d326e50c8705074e28543248747180222ac45888bf113221c445e889f10fe2d4c50b85b70dce1cd4339875503c60cb45b489c695032a0450a4c1d87ce285c373875490f3307443c4c998c8e19243288a0f14221204280846495032a0450c4c978ca2284264ac57d1419324e39785c295032a0454fc70514252a061d3831906fa089418c837d042224ec47e8747180222c43108899141a21fc34c8647150104760ae811d07ca2a7c2fd4c918e4e323e3aa8c8d9606224a53fc3e507ba05ec53f4c8b870e0e344e38c8987f2110a332c8790ffe1a6434e87310b7a0d9a066c0cd0cc9321e33986770c9a11e21c1c307081e0f1a1bdc3830e760dea642c4a70e8e2f942e24c83882e32063158762983f307c52e4c7f8a7216fa218c43708620df263ec6db0e4931ee3a48ad90d3531e61a7834b030203fa63bc42702360dfa552caa5005e1a2a63ac89f0e692d1601f8b4498e70c0417f89d695ff129c39a8aff0d2d31c645b879898df116428447c58d2e1f143384c6d805600bc2d94c6b8106045c3cf888f0f6d302e45f8c0a98d30c0419b4c678dae1d4a1e1c60f07852fa605480a309362fa2632c64918552f0606f8bc090a322bc4284873915e21ca540ca810e8521f6373887c98c7230441bc8af106d3186328870f17e5201e414880698bf191c34b4c5d8d960f9262dc20704b93166042806518af032c0b04c558dfe1b3a629c44318a310243b04c4f818a0f7a42dca9510b52b365668878989b2b8c3af4c4b8e1e25fa55fc7350ebe2afc4504c498bfa311e3738baa90fb1d4c46088af10fa2d4a622c7050d2d310e37f876097fb10241be477986262dba1e1c98f0bfa0f0c1f3898b0eae230445788ad0d6b1d1c4c343c3931625dc2fe89870e8e22ac3bc86210afa22ac45688a9117e22bc4658861119e1ad42ef876305fa050420483c317f93106468872b187f226444b4b7d8e8e2df42cd4c3d88ce166a61dc4a716a130e638284a7186f2bf43af4c3586c21a723cec79d01052b6e56d874697772eec3a64c33894e30c62df885b113221fc34b4c2f86221d0a616c6db0ea51d6600c815f0eb1220e44186ba984b11fc35147798ef21b5c6124c2b8dce19c2614c3ed0ead309e36b8c12984b22f43a94a518e921b9c5284c2397da1a72610cab31175307e39288c9919230764658890983730443a94c1981f204fa60bcb5b0ead30563a98b5b0ebd304e528874898232c9445d4c0f8c3a30363828c00981721c45574c098e02194434b4aa38cc62a8a603c31907b9301607983508ccb19943a14c0383de2aba600cb470ebd2ffe5a38bda97f72fec3664bfd87be25aa5fdc6ff0ebd1dee43e877b119e1d7a5fcc71f0d992fde36b867097eb037c19d4bf384321a625f8c2190e6a1a6457fcaff113d2fbe1b188cf100322bc4004bed919e2ece457887c913b0ea409e485f81be21765d9874c8d6b217c44e88c90bba1cd43af84e50c8e1ad437f86cd12fd201642e886d10092fae17f87838f06227439a4665802e00643324be989ba129c4b74be787361d325f2c7fd11512f8e5798b8897c304442e04b438b822d0c42e4bdf8aea166a5edc7030ebd2f06460877b10a22e262ba859c8f1b018c277883d0f192d565c78672959f1d3c54d8672909f15d452647e98e9622a43c188c90eff1c3c3af47698c9619ca3acc5090bf51b86437867286931c3c34b423796aa1d6211ac3071509035e06b898682d708d439340d79712035a073c70f0d31035e4bf864b10e2227c45e80d712be07bc4b186e1109e039c1f3834907420fe44b3898b12d61b7c3f486710eb215cc5ef40e781ae257c42781ef12c6039c1d7895a81cf261c06b895f109e0e1c3a688b30efe1eec45487830ffe1b842c881ef12c6079c44f81e312fe192c48e88df17b60d4417e8311159e259c2bf858102220d9c0048bc1046e1d9c097876902d6039a5edc98701ae257c42783870e9a22cc3bf87bb0dc207bc4b180d1178204445ed447388e619c25ebc57f14e52f061c3812d008a29ee2e4896e909f1b844c380d712be07bc4b181e314f6256c1cd874d115222cc3c1877f0ffe1eec427834b06a60bf418880d112ce04441b382370259213e1f388bd109d29ee05280a3010a248407c834f026a0c5c1888124909f2f5c4bf46e192fe213c44f88bd01ae257c0f681e703de258c43889730c9615d456781e3131625cc37085750c96247446f809900ca238c36f8671178211bc4b785cf12b629ec2ce860900c61e343b48767001202ac07f835107ce2f3a5efc5fd08ce16ca5eec2190d352f6e1d089668dc3192c37084770ce12f6625385c297af262c5e7c6df0ea929ee48e88df0132035406e8a6e906308641b347e9860e1cd23d6c64b0eef1b64338476b91721daa3b9ca7b01051db608885c2896f1fa427787771085039e3d680e681af25fc32589830db21c04119887103c6247446f80a70146026433889870e8e22a445688b30f061dec3bf8879112a1eec34c86970e4a1c9c10881c3088e145425b85390532097406b838712c607cc1d883a30f9e1f443ea895b12ce1da43b68773179e1d9c3c388310012)) (q (ReplayFast.packedGroup 6 0x11ee013847a88f3009c23c456581421592024c0210091011e01080468acf02842b3404b8042012a071c02301c52cb61d68b2c954f00bc5cd44b3805e2e62020c041096512be02084ae896301042584495805e1252029c03b00a515c6054857081fb00ac07e41018056040207fc02b01fd040e015810285f7029c17d404f8076013a028c03b00a10a461488aa6823f00f408f4123807a048a117c03f045d049601e8124892300bc248410580560412116c03f045908c601f8230845700fc1154497805e125a249c02f092512660178498841f00b4107420d805a0832105c02d041531be2918c6e974f00bc5d347678c92194c32a800903ea1d9c45b87ce991f013409e4c8b8a0617ca08eca13023a28643828a15157b10245a4489f917e227c55e4a8787162a1a444c89911112a06540874a98e318743224c4f809a04fa60ecae117b51fe645787f8956b18845064885917e2212556c6f70d9a148c3434a8189b222aa52ac1a707bd22f613d83dc915b31c404148978e0a1caa43fc2ab050d1ffe08887f7894e324a08ec11d14251e6615083368ccb0fd43ab4121859e0b341b1411d823a276c50a812113fa08cc4b888fb127219941c383b3075a26644e382ff177e22ac45888ad115222fc44c88af119622f43fb8897119e1ffc50c811106ca105420b8a1710aa1c143af87990c522954556485581b60fd419c482f82e60ce2332c665142d1e663aa872515020fd41f98563105d1e56031886b0f29199650c8a15023a276c09089fd046625c447d89390e8e22ac45888ad115222fc44c88af119622f444f889710fe233c42a8c830e0a1d843af84150c52020c3cc88b70fda30743738a0f165a271c17f838d094e2ad43328a97192530763aa872705360bb25b2c6210afa16fa56fc6d70d192a3e36d875495031c9c3aa83f305d929de647872494c32f6c416cb5b18591e6e3248a0e8ed71dac0044121823a276c09083ad138e0bfc50a83b313320e1c25a823312e224e43a488ab116222b445488bf113222bc46588bd112e233c3ff885502220d9c1b282cb1432105c4168c4d0c52020c5098a170f321e6c45b86ef0dda1fb464d82ed0e551e6e50b87250f361d4a42cc2ed105f018c53b87ee905b1d7434a85c48f77229c417479b8a2e326a3c7c2c1057e0d8a0d7c8b9105904be45788590b810486090811d13b608cc4b888fb127204bc17382f7088210e450981af141e2cb44e38a150e8e22ac45f87f714321e6c4cc878f142d1e6e59689c7023a276c50a838d13b6271c17f86a11276013409a80d10676078c131823106f3077c0ee83dc835f04bc50982e7023a276c25a8971127228543a388b1115a22644578897119e06bc4cc83931432285c3738a510e5a1c9c64185170a7a15943868a60835f04841bc412f823a276c0d786a1165a271c17f812f07ce10ec3cd412f823a276c0d78b2d138e0bfc3508121088606c450a838d0e8e22a445988cb10da1ffc3dd812f04ca08441b3811106f226623cdca1519161d1c45588a9117e232c3fb87ff066e2b7c0f1821104ce0d9c0268111133106be5078a1514261d1c45588bf117a307408e89db142a1d1c459886d0f76284c22181b10f3604be021804d133204441c9812e824304744ed81af165a271c350810712762d9421c8a810242013450a85cf151d2d9608e89db035e2cb44e382ff0d42041c49d8a15071a1d2445588a9117e232c3fb87ff06ce08441328adf009a110c0cf8122835f06bc21c893b023a2a04090804d14261e6c50741af835e286226cc8bf117a1d5212dc2a707b906be5098a0f0c92096c08e893b0e0a285450b86e7035e0484091801701221d1c11888b110ea313a0d7c11d13b601340df81af19161d2212dca1309b2096c3cdca19142a1c143a38b65035d136650c8a15142604744ed893b0e0a285c3cd86e71332048c1c981ab033e1d1c52881af0bfa135c26c86448f372854509811d13b625c447d804d037e173c645879b0e911e3e1c687491162226443f8705193e22b445788cf112e22ac45f87f705fe1d8420b84150f1d327e10e86550d31327636b868e993728644b889390ebe1d8429e8565033610545304c998ade19125bac7070e12020c5ba841c94c329840414c4f941e097c0f1867316cb1b9c50b487185060f723f8c61d0ebd1f4618983dc8f371c1432484b5046622ac45881af117e226437486eb10e2225c43f8b4b16a6084410f849b04ba078c33a8467088e11e426e882f0abe229c39587f105d91e3e38287270e561bbc29e80830f3622e43c787d1155a07d406d833a951f0e343a482ff115622a445f88cb0fee1ffc1b3821104ca098c22081e3151e04fa56fc3e708722b7a596c20716d12b7e19b81e304bd2a061908c4e835f192445588b1117e2264438889710fe19cc393869903c60b9c108825c823b0e9c08e837b0422285450c81af13fa129c3a388b1113221fc54f869c835f0e9c08e837b044a089c5408a1514321ce454f87471162226443f837b042224ec4b9869918021a7430e86210936283456f8097036e05740d74adf8ca2284449d88fd1932140c5b2801c86f301340df85cf027904765098a8106f2041c1d38a1514321ce418c893b11fa1c1464d8a0f0e8e300445588b11152187431088bf1132232c50688bd10fe215450b8c930936129c4fe8adf165a) (q (ReplayFast.packedGroup 6 0x354618083e906721dd405787c30299353e55c8cf68d6f0c0446088bb0ff21e9c40883c7078a074435b826d00ba07ac0a680d90679351e18083ed1a9a2ba446788cd0ff22c0c3d58d1907d230a41e386071a8e1ef45e64d4d86020fb43c988ad0f86353461487550c0e18245e68ad187d20a5c56887f49a9b0c0446088bb0ff220446a383c69a971adc1364d4981c20cf26a3c3011a320ce46a2c0d90299350e070833d0b3a07946994d418af603642ce47a5952a1e92590c629164134fe2a285be95fb18a457e8b5c9a7b0e5c18083ed115622a45818b410f5630a43aa8cf718d2346419c851f03ca03642ca8bcd0f221dbc3c187bd0fc2195c0a68d3b84da0f22236c8ad08da294a69cc705139d11b65e6846d0ed534de40b8a529a6b193c326876a9a6715e42bd876a998b104c66246e18f061b82698c31b063a2262697cb470ec534b60a085f49a5711d42cd872f15610b0e16182cd047d34a622687ea9a4f15ec06c885c88db15e4236859a9a4b041c68e4d2388ea19da690c5790cae1e9a68fc66304f21b3a68ec5750b81346e2ba87a69a330c041f580e10671345e00a8011007d345632a87ea8d7f1aec28986be9a271efc3f1826d079202bc0a64d118cb61be43464d0f808a130a686c1ef157231a2685c1ef0ced34263828a3a96530b245944d078aa631ba67eccfd078d34163298d038caa295a680c70314b933fe3b08cfd8f52234a67dc4670b3d33e6173872a99ef0e5c1f4c30107d133d619d85978e5e165c33a4cf38e0a2972678c44d08f533be2bc857b14e533b638787608b0b16143b74235881e08d2675c74915c6251a674c5830fd5339e10b821314ad33960f1868899c7119c3458687056a082a1f4c3e903d60cda670c4f1107a2f325bccb7911511a46348875e99bf103c1b24abf8ca21c3c55f4cdd8b12121c2324cdb8fd62e1a66cc651144d335e174872a99ab1c3c5134cd3882610443b94cd18e7e0dfa667c3970e9133360a48a6e99971dac664c7b5022d331e3d7879092ef25dc00a8011002620aa004c47b001220ca65eccbd029533162088c6a9987251c660c7eb119932fe23b859a90831dbc4204cbd8f7e294a65dc8cf166232e63a48cb7996e0e441cb89c0996f26a41c689aa996b0c1c1b1455784ea1b422a7c54f0aae1382659c28314fd32c607d8caf880a0d32656c1110b8932ae65589ab07362652655c39307222642654c9e10dbe277a653c39b008a0912652c2dd05c20782651c0950aa61b5445b82849943155c2a984649937155c02040e78ca2039a4abc957146e1b7c5174c7b928e278c5ed89e098ef28dc51e8c758e021ae2522c1a702c1255e51b894b145d254e32486df0ce1253e44788611297192c3384923924628c436f8a28928f103c3b1494381221c7a49fc02d00560d3a49dc663126f0c543a149338b1219843a1492f89121372495c1ab0249249e1a68353062a0832028c0a300a1248e36d86e7144d2486488898700e9247e2c3865b090e14142d986cd116e17e437b8a44917f26ec4fb89d1117e28aa48ac5b1030616aa480c3170b161d0a475c0f9027122fe1f686e7117e238e527875491b70c8c01e803f06f5235e0388160919700b401583528b7716ec1b348af83ae22ba45fc1ef156d22e61a7834d0566083245bc6cd05561b52457c2a704150076486801c914f23f445748a591e6229a451c9151149228648888a291332464450488f92122262436c8f9111d21ae477886c90c7239c4354861920a218a422c8eb10c120fe47b88449057240441f409791c6025a414c8e31055209e4708828807700a401d403191b200c2029c01f104d01460148052809f00a4027404b80520142019c09b0065011e04d80468093026c025403380660122023c033008d012e019804a812f236c04b4015802a025a009c013012d00460088096803b252c00e48af92760072453c92f003922964a9801c9147253c00e48a192ae007244cc9470039223e49b801c90db24ac00e486b92460072431c94300392186493801c908b24cc00e483f927e0072415c921003920a648f801c811b023400e408b8116007201fc03f003900ee01d801c806300c400e482791ae0072047c08f003900f601e801c80c7209c0314009904e00223e5c8270f951e2e413878a810721ac041477190d61dc23c9c88f0f251dd644787748edf229c3b7480b914e202a3e9c8a70fa51ebe45387ae8f13229c3c4481d9172218a40bc8b9107d1f8e45c87e2902722dc40e47e1916e1f823d9c8b70f651e9e45787a68fd722fc63a40bb917e02ea3e6c8bf10c11eae45f881283a7232c0e9479791961e5a3d0c8290f411ea641488168f3f21b43cf45499132152222ac89908a90b4644c82d08e6b229439a47a791421cd23d2c8a30e691526422854888ab20ac22a42d18fd60b420e9c7cd03a502ee3d380ba8f431eac05d479f8f5202ea3cbc7a50175020e3d080828f271e7c04140638f2e018a3c8c79100c51dd63c9806280131dd400447718ee200223b7c76f00112dd63828b748f8b19243e24a97806a2a5a52cc03714b1033606580cc8eb3163c3ac4767804a1d9a5cdc64918f52ab632d8aac97331c045b942f1875231da177c09f05dd06ce04f82f0813b02740d940e580460392176c09f05d907ce01281f283eb00940fa4117806a045a110c0370441) (ReplayFast.packedGroup 6 0x37145e6877514561c2c3f087b11c160cf4072800515a1382e0f1823b0d1a1cac2468561140d3716301860519a5363e2c88397072a268c70185870c1e034407b80ed0b560cf40f181ef145637ac243848f1142248432f8d8f119a2c0c3aa86d70d521a226c7ca2b0ebe2f6c37f8a330df2247a24ec3ed060235e4563833907d212746bd8763119e23345628b3116061eac3a48c29078e261450a86090c0e16543008bcd0b821ef40c84d7b9af62c8c46788cd16622c0c3a48c290c0228526bdc41107d20c0456383ed1646233c4668b3116061eac3a48c290eaa261450a86090c0e1b6c6ba4b798e9215d45bc4d7987da0c041da87f50f02204457088c7116a1d8c3af8bdb18521d546ed87490dfe1c2c51986d70dda243c4a68985117e196c66981691b1d12761f68301158e0ce40688e03093a1d8c46788cd16622c0c3d5874918520f1c4a689851442365c30181490bb6356432987a6893b0c041f6833901a22adc0f283e9158e16441da8b23119e23344688b3116061d246148755129a261445f8a210bfa365c30185b5179a1dd424687e10f62281c6bd849d01c933160a4814301c92eee51c8397130225241f683011776284c2ba8ccf115622a45a087fd15c20ce45d88d1d1abe16fc3b18947198a1d7a5ddcdc5072e0fb46868a2906020ce40688e03143e2eec502848d0b6a17f46bc4bbb8afa0e5c5dd4e098c961e9a703c6530fd538165298d89188134d669a8a529c07161c30785ae9a6b34d43c14e0197662b146f247fb8ff6167a5e8cbd1137937fe42385649bfb1eb45af8bda9bf730fc3924db3814236ca6fcc5cb0b5d37de2088df58e1a1d826f9c18b013937a601c80350b85368e381876080671e140194d498aca018c42543eb86020fac6a44d15872e373267bc39715e12f4667b8051147e28ec6d18a09115622c44548b41187e20e45708de917a20e5c5a083e9147634545734df18b96161c30785f30c8a140c27e85709a2b188451189a5037e18745a08913131225441808409081e1d7468a89e7142e0ea42e5860f027e1914068855f1bde0ce25e8c39707d2244c4c48951008a2f446f98df115cd37ce29e8543098137c63ae8cd30ac61c9428e8d0e9bcf22a45708da899ef37a451f8a3b1b4622ac45888a915c22cbc61f8de7081e279c4d283a90b9e06fc3ae8409168233dc1cb89131312254430e86211446345450b860f1bd61914516855f1a1a37be39583e705ce110a68ac62916822bb41808d191b2a350468a4de7968233dc61f8aed16760e5c489898912a20c045e886291b1236546698de7145a18845118bc3142e37b62e48deb8c1e161c6ad4de99b52233c5988da29bcf07bc374833b0ce6034c69a4de5894e378e34b872f0b7d310638682e9188137861f887569bbf1bbc6eec2eb0e59376e1f78dd98dde1d520b5cb4b0dce05ac5574dd785421d52620cc410ec137564e7870513a9374e08b85c09ba3103c5734dcf8caa084c34c4dcd8e962c9659288a89b9711646e4c5230925321e0d78a7903da321a6e3c5751771371654c8cce8d6707443594dc381c211c46694dc18c0e18246db8cd29b2718a46694d758f2a1f9c1f683011ae934ce1f687f50f022b84463875f18521d5438586070c121bbc66944e98822104c6c48cd30dba344a24ec41108260fb418083951b4e215455b83391b1221943c881e501a615843b7849d09d11ade52987031b250b2618088bb10220f1416483c711821fe46da80830f26294c3f387c30d6e15ec699814d03ca3522527ca4f18512ec61ca8bb09b7f293c19c4daf8f4e33c42d04d75956e35d46d74dbd891a16c26ddc57f0b7d36e611d872a9b6f0bac37787269b6b008c012833c9b67027c3954db1958a171a6d7c3c903ca09b26d6c5750b7d36ae67989e69b532c8c51d4da7872a2f441f48a789b4b126c2324d9b948a17e22a4cd9b0be513a653c8bcd14a629cc38584e90a91368e6678a3e8dbb158c36e87249b4313c42f14d9f8e1e28d26cec045097d366e0d385f89b3305e405f80fc9b2f0c046cb4b2986020ce41e383c501b206545944d959b12365428b8a789a2b10442098aed08da15d468a4d9787d620ba6cac75d1b121c9428f8a789b271f8c1364d9183ca0cea5e8c30107d62f426c7c3c904d21b3a6a7c3971a9d36364588a950d39362e1f78755052e0f1266bc70d19ad3626209841114a5151629e85450981337e1838cde9b0f03c40c34d858b9a356a6c1c40f14d708645354d8192c6004400a801310d535fe0f686f3155d33162a28cc49afb22ac45487ab15c20f1c2eb87629af71eac5684191832202d40a64d79978e30a26bbc2cb0582090a6bac1931aa12b4605780b307921fac16386b28fb70c041f68c290eaa147c568886502d205cc1e383390ff220523dcc30107da30a43aa851f0fb621940b7817310aa1ee409848658c161dd443247db83d60fa414e87db048935ce0b98d7195720ce26b7c51f0c16219c6a780629adb004c4224d6b80262282568c30115a135a632d868c9acf1c3c519491f942a161c4c389111456358432d891f01ee03b42d586cf1142123c13c80748d671acc13640218046008402d812c9acb072c1e44d63891a1a3a6b0ca150b0e16ba6afc0b3015a17026aec4c312d9356e24685aa9ab331a41f48d5783ca29ba6aac581016a17026a9c4870b55)))) (q (q (ReplayFast.packedGroup 6 0x1e543af87b50faa233c56285751ba61e9c19e8781839207d235bc9b9182226ec4dc85d707320fb41808c290eaa376c36b86ed0dce1b6c4da89b70e0a1d7c46787810ff21ada3c0c75f11a230fc46687cd119e2b14208840f08262494474895d0c0a29e43da87ef05da37142be872b0a7214dc2e385e30292045a35bc65b136223a44ae89b310ca37ac0b986a919ca0cf2357c5751685175e5e3892511d225741f68c290eaa376c59e84e98dda1c2c669849d8e922a646cb446988d22334597446987da0c0458187ab18521d546ed85d7078e1bb41f4c16910c90b26432862519a5051e29c869c80bf2f441f68147093a1abc487894d130a017c1f4862108d20e544d185cf0b96281c50a862b0c5213a445d82c915ed13a62ba83ed060230a46ed86090c0e1dd453c87c314a637dc46788cd158a1eac1e3819117b111a635783e9130a253448783ed060213a446088bb0ff220445708781156e0ce41e38df715d228540f2819508d2294a274c6af0f6e0fa64c2894d121e1d7431083e9072a268c2e785cb140e28543148e0b1182230c4288c3f1b6e37045ef8dc317110fa63ae8985129a243c1f683010d6e230446188bb0ff230fc4088ab706720fa40f287db142a2ec468c89a30b9e281c31484e88fb718a45dd46b7930a253448786b70f7318a470546b7930a243c50a85c90b96281c4d180450f71017e02f86b70c4212743578985129a18741f68301144218ac31487db1176204457083c70ec205041648af514291f6e5108395134606fc4c2894d121e0fb461487551bb617f437686e70db619145158a330abe1f743048a791c091ade02f849d0d5e26144a6890f07da0c043ed86250c4e175c46088bb0ff220445708ab707d20f146fb876103ca1ada2ebc6270c4a0fb41808c291bb6175c3018605078e29e43d48a5311a637da3edc49d0d5e26144a6890f07da0c0451087db118222ec3fc8781067228540688e028fb7127435787b7930a253448783ed18521d543ed86ed0c121e043fa862b07da0c046a38d5119fa37da3c0c3ed0602204457083c71bee2ba40ca8d4c80bf127435787810f6e23043fc8621093a1abc1ca89a30f6e22ec40888c3187e23040df875d130a2534487861d07da0c045108629118e222c2ba878300be1c9437686ef19a636e41f5405f8aea25344c28d89144221442088413121e0c042af86450c261844490828f15a2145402f85a11a4219645414ad19b120c046a18cd280bf1efc180805f0a2a168406c8d13029a07441e4488b942a183c44548c7930a253448785fd1b82222e322855f111628ac45fc6e70e49222e3ee8c7d14651ede4c2894d121e0fb461487551bb61b9c36d8a3315d6222c5154781893a1abc4c2894d121e0fb41da88bf0f6e1e044638c290eaa376c36d8ad115d728843128dc495a328cc445c5fd130a2534487861d0fba18a46c747dd942a35845d28deb1b3206fc6f847b78d5e0fb455b81e50f6e22ec310881106020ce406883e90822104c4c2894d121e28847018a151a32036431485751b121e0c68986570ed51ede1f48985129a243c1f68c290eaa365c3768d928d5f0fb418083970e9222ac45888a916062d043d58c3f15c230a43aa8ddb066e37dc37686db03ca2cbc6cb830107da36d43ae8db3179a35d43f085d71a7512761f68301147225244858981072e34346678d4f115622a45818b410f562b8461487551b2e147c3ca888b0dea12741e286af0ec112764558b0318520fb43aa851f16820e5c6cb84130822334c3128d3d1add051e5e883ed060212745688d15121e25344c28aeb0ec6233c46687dd0ff22b145988b030f5630a43aa8ddb078a0f1c37686db02d229e45e687b50f7a1edc1ca83891346172c50a814718c7064468e4aeb9a2a26144a6890f15d60e544d185cf0b96281c50a85751646233c4668ac5160631062df84a31c152bae68a83ed060235e455b833903ca35ec2e485cb140e268c0228bbb0e161584251875f15d613025ddc411082626144a68d8908d31e744c2894d121e0fb42e485cb140e268c0698da70ede1bb42b184690eaa318c6874ad187da28e44a4890b13020e5c6868ccf1a9e22ac4548b0316822b8461487550ec61d7c6cb851f19a61e54389888b0de91ede0b4830107da36d455b83390e9207944c28a79179a1dd442487e10f6209b403e808105d231041628d510aca090c3008045198912765e88bbb07da0c0424e8397072a0e24487894d130a1edc3b188cf119a2c0c3d58c290eaa376c1e283c70dae1bb437386db04d205a453c8bcd145628cc3da87e10cb6051c43286cf0aea1b4c2aa87a703a2247e13682bb0e3d051e562857d028e05243d3811703a2171c2288a728f6f12741cb8395134626144a6890f07da0ed43db87f50f0234cc57088c70ebe2f6c61487551bb61bfc3858a330bfa1b5c3738dc5123e28823dbc411082612741cb8395130a2534487838907da0c045688a150aea2c8c46788cd11a22b1458187ab187e30a43aa8ddb1c16182430386db0e161dd43ca87c30f6e1f9c6e986011c1a0cf26e9c57501b2374a706c30103ca08ec136872b079214e40c885c69c1730a46ed8d8f8c12181c6694ad1893a0e5c1ca8985129a243c1f68301076a16446c78a210afa2c8c46788cd11a21e9c58187ab187e191c61487551bb6180c30286d70dce) (ReplayFast.packedGroup 6 0x5c45c4406d8016003c00688a3119620fc18c88f3062621ac450838d1b8623f400e8d5d11522b844558b031a1a238446c801f0ea61d540ba860707e629e448c806d087a18743af87630e1a1c2c20b8a52887b002c007800d119620fc4508d0d062621ac18c88f3071a35744558b031b8623f43a9860110562464470875507e6007c0ba860714f217f44548ae10e8217d42f9815d1b72140c04b843d0b9e37ea21ec00d001e002c450801d1a1a232c41f831310d60c64479838d1aba22ac5818db9037e1d4c2fe8dc311fa180441587410bea0f6c1eb88a914d20bf40158029027e04dc322843d020e157c1b38bd104221bfc172406d801e003400588a11146232c41f831310d60c64479838d1aba22ac17e873f00d600bc036802d0df61a344a74dfb91f2003c006800b003a238446c8097057615d46418a53093b18a424e4db98016003c00688cb107e0c64479831310d622841c68dc311fa34346ae88ab16061d4c3aa83f302ea181c45487fd14d20bf44318d4f91c2007c2ba811117c20d9453a8aeb0b85232e4658d4f11822cc46ae4d4f919634343aa83ed11de0c444798db91231232e68683871a9e22ac581875507ce0fb44654df1844e10941bd4deb97521d526e9c1bf026d370e007800d001622843a0802f005616cc2fe88a31a1a304a6e0c1130f3d36e6007800d001635744558b031a1a1d4c3a085fd18da23f4303875502ea22a45348ae10f56007417e88e111b2007c2078d8b128e37dc574836514f206645294d0d801e0034005801d0e7e00bc0168d0c9197232c4774db58242294a6d3c41502421d826c9cb031ac21d4a4a7c90516062cec007800d0016242436f864b0ea6253c6bdc5930fd535e61c388e111b2003c006801f00160eb41d9886b10c621f406f8bcd067607a467787830cda167a6bacd0b03de35be2cc833a9ac32bb43f586690b353576007800d00161d2c4504d518c4220aa6a7c00f001a002c6a6c7471141351e0f78ace9a8b06b40d383e09a8719343278a728ff711d4558833b0e5e1fea69ec7051921238e47183389a7705ac48247238e460912699c219108934560b5801c9a2711dc687c46f14dd343636b86e70d1a241267ec783117533962a985f88ed307c43b44ce18df21bdc03a4ccf8432194c1b381130edd331607c834c906b20d42604c8788c215340204c7d895212ac52b4c638b861fac42b4c4188ae010261bc49b094e137c5054c1187be0aa41f24bd18e4a2b543a4419d833a1912162c2c5039609aa5ddc2070d112ec62b28c8710912d0e3988336961f081c37c86f706960d3c0c0807495e31f343f585df0bc2114c35886250a263382536c1e914d921f61f988798de61d523e2c64f06061faa0b5c6e70c921c140b587610ebe066c43c8af10d2e1f1443e887b1766009c28d8b3b1606225455787551b661c943938175053e1e545e6853d0fe622b4176803704762e6c4a64af18e0a05ac3b088790ebe19243738af1112a224c4398b3116062abc3388b590ea61d5428d8175053e2bac3a3898495d700e45754af18e0a05ac3af8543094e00e43b08879033619243738db30e4a22b44238af10ce221d446187530a2e1592578c5430a2a15920b5c7050c921b9c46788cd11a221cc5d98b03187e2abc3388b59169605ac3a987551b661c9c14f851b057e05d442c4aeb94f22a6243cc7050dce0b2c1608b4b10f21c9a568ca690f060d941b186530212043452c4aa9875e2da254cc5431507066c5294a7586ca0b2c1b3449f8afe127c2e149af81a60c1419c495d8b5e16c40c28b0e924b32c455449218d42013426f48d38ca229d2463c6810d0614ca445c013002a00f2408c1bf027d1f6e2be87da8fbb00ac01785b48fb718845dc47b98142026c6ae47b78c4a1d7a274c62916b911a644f8af087d715dc2ef42c98c42288a0e8cbd100be26e416489bb03a224944ae83ed060211a427488c111761fe44088ae1078a0f1c6fb876115d206543818a530f7e1f8c149833d07d60364310814c89d32494474895d07da0c046148ddb0c0e182453c8b85102a233c1e38df715d2065452944a381be2efc54c833888d30744474895d07da0c043b188cf119a2b1458187ab1852376c1e386010c0e18243ba87c318c5074649288e912ba11a40e84293838a0a4c13641d1924a23a44ae83ed06021d8c46788cd0ff22b1458187ab18521d546ed83c5078e05a437686e710ca1dd43ca87910bb605243d887d50f4e07440fa876f156e0cf42288cc50252171224ec70b094630da164c9b9124a23a44ae89bb09d20b2424e89b10e8e22ac58187b8893b2494474895d0602172c4c8862907322efc45588b116062d0461f8c291bb621546ca42c98eba18744dc892511d225741f682c9073226443148621136612744d88ba91c151ade19e8d45079112760df89b90c1e19142af849d14ed175e6fd88c2893b26e437386db136a26dc6f58df085930b245e3892511d225743dc42c9978e2494474895d07da30a43aa8ddb0dda127416444e9937626e449288e912ba1adc2eb89b109d20e644c885cf135e1d1c45588a90aea2c0c3fe8c4089d30fb43a588ab11522c0c5708c290eaa376c274875e8baf172c2eb839913211ade4dd89b90bae0e6435b8c11124a25744748d33081e104c1f6830118521d546ed8e0b0c0e1824373870b14f2)) (q (ReplayFast.packedGroup 6 0x33860058ce0961f002c587495d8016257268bc00b1a2d32ce0058cb2811b002c046408b8016022a01ec00b0079236e00588da811f002c047403f801600fa53fc00b14fd31e60058c7880eb002c03a4d75830a05f41f04d61911e355e3a388b1152a2e626a8c6210ebd353e2e680fc9a9b2e644364d3b8a46141a692c17b02c1342e4678b311a99331e5a38a5c993b0a9c1424c6d88122cba62fc6211899316e1c682ff15f12f861d68c5a950714ec5414af18e062d22536c47708de29b256fc5c30a8617020c7c10f0b82063c09541e783da079c5374a4f8c422c8a4a7c1e906060cea49fc3a706f500ae015837e9257293c55b49198346047a482c62117b5036e3028756803f189c3b1400f87ea036c19f400d83a221aa005c919129e007c482800f001a002c68a409784560b8404b490d8afa2432488c37d0702109c08f490d8c42170247ec785008d23e630e8d2491e7192434c48e18c421d8a46cc6530caa1dba036c5f300bf156c366402f831a063c3b1402d8752047a00fc01f122100ae16f822a80530ea40df8442803f2434007800d001600a442288f9005621ac3a488a915c222c454a8c3f003e0d5447088d9005e00b448c870500be2b9c3af819b00da23cc20c8bd1104a1b5c041868d0a86317a036c00f001a002c0148845005e00b416582e90d321c9c3238ade8057007c036802b005a0e841a748f980da0e1c1cb893e91ef2e1444a48f3803e0d5447088d90ec214f43af819b16ed00a600f802f001e0034005802d074e00743a388b1187e2a5447986a111f2129c5cc888f0cb61a3436b801f074e00a401688fd04ba084447b869c921306dc32248fd85ce1c9c47bc705123123ce0178029005a1a3c34582670dae196c173890911df1c0439348e7861615ec3f548318c9219c2408c6010ead1fee66380e28fbb15dc300859c8f1f0bfc41847138fa607d2251c5430d2d025e16c86ce80d707ac6ab401f922223dc036802b005a007c47783f906a1007e479891911ee003c006800b00d6211404b8905003e228a177c713115904de29e8564803f0e343a488a914d22b844588a9511562c0c17f88e1005e003c006801f001600b410c836301ce1054447865b0d1a1b5c3a98755003a0fd41f9870517a21d7c34e851715d5025e007800d0016228c0f7838d05fe0ed4470801f0e9222ac45888a9116a2cec5818b410fbe2b84534887d06760cdc1fa813714f22f343c887ef0f7a1eec3d0809701be034c0a584a30e5e351c33a86e7089611e4653878f05dd1e8620b836503321d8a09bc6f11a1602ce28d8752812f0e340f782ff0e9222ac5a0833707ea0cec1da87bd012e02cc057814a81670e343a488ab160621f400f82ff16820cdc1fa88e10ea61bc43c887af06762cec05985971ac102ce47388e1005e00ac007800d003e002c45380e50b9602cc578882b0c1e161c2d6409791ce0e340f782ff0e9222ac5a0833707ea0f9c19d8b0310fa22a45348b3b00da238446c802b0052003c006801f00161d446a38d751a16192c327864d114e146c4478a7314f202b41b28a750812294c1ee83df0a6a0a040df85cb012e068c09b44a385fe236400f87eb0f8a1934539810901a61e82035cdc30bfa24644a788f3071a003c006800b09461d2c45487fd00d6172c4318c6d0ae6161c6a88be080d723cc48c894f1b86128c3ee8905071a1d2c4558c9d0bfa0bfc007800d001623f4300882b0ba223dc036806b005e00ac014800d001600b41d981bf026a049449581a90aea02440ae87eb07ca17dc32382870d8e1a323eec38d0e9622a45348ae1116220e44558b4116062bb459d8c9d11f208cc17f88e111b200ac014801f10fa1fec47e86070c1211d46bc8a790fba1e1c4738047037e130c09a853d020e320c53a8a528ff7327447c838d0e9622a453488b1152a0bfc007800d0016172c431811106ca19242538c850eba1a5a251cc9d11f2003c006800b1022218c251890c8fbb238446c801f0c0e037c3fd8475179a07a4677859e89470bfc1c6874b115229a46a788ab1682215457088b1187e2c0c2fe88e111b2007c6ec87dd11fa181c2518a790ea234ec3858db49bb30fcc6ec4d4f882e04341b24d3b91c2236400f875f0ec21c940cd84150ac2158c3b94c9d801e0034005801d1a9e32743508d3a993b0e340178029005a138c2af816b0e0a241464e8bd090230ecc4084e0f8e962f965f285c29a9f0e3417f800f001a002c2e785c90e96218c47e88a90946181c3048a690ffa0fcc6a74dc3929e23cc1c6802f001e0034005802d003a2944482874911562c0c6168753111e1b5c6b44d8b9842039a594c5870b6523de47b894f801e003400588a291ef23dc48888f3165223bc48c8dc3129d35f63788acb8c0e1d4a4a7cacb081e0c1c036802b001e0034005802d14d20d8c4a7834e96532464007800d0016383c45083ed081e0c1c47088d9003e2a043a588ab11522c0c5a087ab15c230a46c58761128e2ba46be8d970a3e2ca44324811805600a44084e0f871a2442217c34f085e0d42706c80706cd382e3258a4c8eb71b5c3ad481b8eea206c1fb4e058d2e1a743298a969bf70f9c5404b1184320e4458887489b8701b41c3838d127f24fc4774db987f20f726aec7010ca22fc2699c705003934361cc84a2929f0eb469948cb8a2a145c5ef443d82ea) (q (ReplayFast.packedGroup 6 0xa8c21e870d032e1dca72ac98b0c0e39cc3a988c110a2263c06e898b0aea39bc4b785cf1ca939ce4c586ed130539c630487569cdf181c238859a9cdb04fc09e80bd020539ae315898e9cd315d45be4e678d0e1a3412c86a89ccb17743a984e50dae1b326c9cd9308f5037606e89869cc716343a140dd81ba1d1a730c70d1a7f10543b040dd91521ff457088b1187e22ac581898b01ba181c304857512b6164448e809911be260c4c78be91642174425a8d3f0e1a397c52988ad14f2211c37781370eaa0a6c3964e5f821e18ac2e04d3f91522b844588c3f11562c0c4c5875f0c5634fc72ec6ef0eaa38e614d87269a7f22a457088b1187e247404c88df00c629e44258a53026e37d439545478a8e34fa590c7fd15c22c82545c58f15151c8e100835081bb03744c146b58e321d8206ec6b50aea256c4c580690132237c45588b111522bb458187df10722a543fe859d0b362f0c3ab875301ba119c28e896305461b5c373806312f620cc34681e3040e257c4c78e39094e01142e184c102521c8a71cc47b089a111c6224e218e8e2c963108b249afb233c46688511606166c3a98b8388ce2e0a62cc0cb18b20c7c4144d0f8a76151c3924c4b8a0a17ca53dc049026129b622d8742929f1c7c367484d84d21fee32886ba8dcb1c145a4466f869e02f463c4509818a17d2231c46300810cae1c2825106fd083e3a38a9b0ce901a64c5898717520cac034865b12fe17f4107432b930e01a419589730bfa15d44bd8b7d0e8e22ac58187530cde397a195c3c300d102a60af83e280d3312c05280a900d2191206bc6df0ce501a662589870e7a021c042808900d2035c32d865d0cbe142441485f312ee253c4ad832b12e603b42d9884d159a29b2195c95b0afa197432f88290156196c4bf89870132237c300832b109a1d2c42e88ab15da2c0c44f8bdf10221d4c28e843d065e1b943fd484d814e02940518087070e04d408c896704620e441c6895f17c2258a195c601130e191c04380850112034407587dd10ba3604426832b064e1e0a4a7c0d70cba197c41489870e7e029c0518127129e0e1c1cc839b12c6257c1038267069e1a8407985d0929f021404380890e7a312c03480d70cb6197428485f312ee15f44c3865f1052019c143897f0e7e1d2c4a788ab116225cc44f8a9514da16cc05f80f31b020bfc180896712d6107c1f24a6d8cb625fc246896f1732260a4a7c6010cb625fc4c3874b11562c0c107cc2d1305035e4c38087010a02244bd80d70cc619844148747015622ac581820f070e38e46c08a7b12e635f44c3874711562bb45a08b0310fa253c0708575123a026446f8d0f14da397a687c0e11676191c48e809911be19c433a86e71c41253e2ba891d0132237c4a78b890b3e18243038d0e94f70224043808501ae198c72e89870e8e22a43fe86611052312c39e85b3017e2e944bb857d14f616fc310898e94f7129c53d4e5d92f6261c3a388ab1676191c2338e5d0ce138e606b86610cc620a44c3874711562bb471c820f0e7e019c1d6820d086e0d4272fc9870e8e22ac59d8e5e841f25ec4c3874711562bb459d86610cc620a439f820f1c720d3c0f18e5f964e260a71ccc4b0e7a021c042808901a202fc07985f512e61f744bb420f92f6198c043808500ce02246c0820f1c72397637389829c73261c3a388b1152a22ac5818b3b0cc2198c41480ab18961cf4323891d014e028c04c8087010a237c044875316aa19c460181f103d2119c28d895f04ba084434d844714e62f34304860512e625dc2d980bf0be9035e4bd89870c8e25fc06b86df16a9312e4c78c4b1c7225ea72dc73f0e6e0e9c1bf4c4b930e263c30e8c010cb6312a72ccbe9131d395e4c78e5597d2261a729c57d177937963a388b111522a543fe8de4975f1b9c5d74e5197662e62727c6010ea5393622e84969c97057c2fc4e4988ba124a723c57d198223826c8c3031b2139165708b1e9c8704fc09e80bd02492fa65f487471c8322a45708b2313052fa63a388a915662b840428087011218844bb80a50c3a02a4322860f12e615d44c585fd0c5218ac48e809911be1d1c5be88ab08ce2bb45818be90b3a1d4c3ab81710a3a0a8c53c8a530e3238fe34e82cb0ec138f607c85ae9c7719d4398833a9883138462084e29c7305ac4c147d981061f641104c89814e02946444e37883e38d40bc8a5e9c6b0e841a645bb8e6616ea6e4ca4b1b910cae3ab88c110a22cc43d3859d06561d2a719c9d713f631844f9402b80560e02718c2830da538ae1a7834b030238aa717c31306960ffe1ff840100e938b618a865f069e0d2c344868b030214bc715c2b700e938a618f83211149389e14083dd05c61b3a6fac2c11be938963a987570dda0fc45e64e238e760f7c1f28185055201d26f1cab30ffa378a710c2a10662018c5e687eb111a19ac0e486f50cae29ca70fc65f0d1938762c7858d11491616298818500e9160e2c18584997b178c2ee819302d232f270dc5b30d0a0d42239c6f108e538661f683f30832204c5e64e1792ce004c00880151149385632e865f1149384e01380250ced38463a48a9b0f5933962c38ce51749370e4ad8013002a004443149118e821ce44884c8789c6321c26f40c3818604026ddc701139936d62698aa69af30d3c0618c78924b111c6dd400b80162492445c00b1115) (ReplayFast.packedGroup 6 0x16ba77bc201069d3ab63188eac9deb0ecc0df81389de7077c0ec82608e2b0c5c18a889885df1c541774ef187522c625f2c57517ca1d1a777c0f506993bb630085e09dd7101420180749dcf3b9c2fa4ee98b0e2e94773c5f302ae3b9627e80749dc72444112803e9dc30aa41444edf83f61a2a3bdc70f0ef6039a76ec1f906953716100868c8f6f233c46688850f4e0ef435d4067915622a45818ae11bee019c6e2870b0f6d37162098ddb1b8a22b4712406791522b846fb88ab1606376c3b18ae90c4e22b452980671c493b6e5d48a8e9db309fc0094ed7844a1aa276ac42100253b4e1fe83fb00e93b4627387729287024c4a14ecf894e18844ff4ecd8f560e0a543c27707b916160768a8680cb01942c24e2380ca388a715c0651c5538be0328e2e9c5b0194716400b80ca002a445c065111533860328ce0961f0194587495d80ca2572659c0651965004e032801280230194008401580ca005253fc06514fd013e032804e80970194025407580ca01d2765c2a310353b262bc857b14b13b1e51188e11485185e03286170c2a01d2762c7410b12162c1a781f90079035e32580d69d87197432f88a09d830ad41a84d6b80ca00546b54bbb80ca081c5dd868b0a5e38aa559cab314d22f7439883669d7f2bbc47043ff80ca0ffa75ec0650016331275dc2b7056a0d4a493c0f5075e249a6b6c065002a35b252ac1ad14a93ae62d785b30b92124a75bc0650c32186c03a4eb58da61b3416e82849d6701940098011002a20fa758c6cd0da2198c48ac2db0509216e032848d1ab61a1c34589150a620ad403a45c5894e2e6442d85c48a170254140850a9d5f006c28082869d5b019427e80750c2605442fa4eab83f63292754c321063e21aa747c1a31d1d3a9e13d86ce9d4b37f44e64ea3939e272c0b589d29d430e4c4e04e95835a3a5274fc219043a07ca74ec2c50fc22f3274dc8cd14b93a66207830706d53a5e3f588cd0ec9171e3158763032e171a74ac62f1b013a4e4e18307138133f667e87529d2327d437389f09d1f03140b04e8d80ca00444454dbb9b76273a3d2c7a518113a2e113837c9d13019400980150022228a020c04109be138429484969d0f01341334e8585c2345e0328d168ed30c940e846e38dc61da238ec06502f201d238dc71b012a1c725d8c0a1176138661fa8e1883a308cc0e841e7804a079a63ec03918f93a0e19281d099cf00dc6734d47872e351a651c55b19450d263288348950702845414a9980722a62718c6631c6137c61d38df08d670a5c3594cdd8cba337264ec1d7193924660628918968b01945a24d178026345a740c01b008139fe32984a90d2d39f62078cb49cf70f9c068834c9cf3005c1008c789ce70f9c62d4e6b863e1d0a72cc0d30675395e47b87249cab005c07e4e418e5e1672706c01902c1380653c8a8291c70fb44714d9581f20ec41a74c8991822cc45df4c598bfa2eaa605c3ed0ea92fa61038881875a0d2a261ce0d110108f6691823d09852a460eb820c950f17342d7498f83c6168c068835293170a0c367498787ce37aa4c1c22506f925fe00b810292f70ec42e680f9189d25ce17f836692df192c36c8b5492d71c643b082cb11e521e61f7887892cf1d1c60588aa92c70bfc543495f803203f24adcc170ec1247623b8b7c91bf1b7c3258bcf0ce620a61f380dd83c60d2a052c1d50419028e3758bcc813308c412e4065930e028c4b9806512de172472c40898dae2a42034c069128d021e2e58c18810b1d7c034ce01119d019e302860314f101964c1898f130e1d1c4548ae1165e028c4b98085010e02244c780dd0c4225dc2c3862b0c52261c5f485cb12b618dc4c1898b0e8e22a43fe8ae1116230fc4558b411606029448e809908121d74032896b0be62e940af806702220e4c730849f14a62074034897f175a1b6c36e875502ea182a034c15f123a021c04288df0112141462c882903820a0c3b583dd07ce0fe44d78d8080cf25ac4548ae1116230fc4c7898b130601a4043808900ce37d439386d70db625fc282882907870a0c4a74067923a02645bb4065814625cc4588c3f11562c0c4c5898f13060294034891d0132021c042806700ca237c04483b50822376c4568e251b2a05d43aa86d70db625fc5d28161002e0a144a740dd930e1d1c720898e814f005c0b040a581460f0c4b940a38aea261c3a388ab15da39ac4c780dd1cae261c4c585cf12de1d1c4548b210ffa2b844558b031caa164404c88df014e18244c18e7312be259c4b18bcd0f6632244b5897b17b2049c05280a300ca041c08b81350156040a735c987131e1d1c45487fd15c239ac73bc7631ceb065c2e04c8991be026453c891d19a637dc3b1862b14a5258e6ec8ddb12c625ac4bdc41f1911257e3a388a916422b8445887df187e22ac5818b3b123a026446f8c831cc2294c53c8dd90dde376c4b1875512d60f9c14d829f06261cb4691897b165a0d344af80d10b3e12ec1c882449ce7247404c8087010a237c04483a9075e259c6c08c831cc237643b940a7931e39cc314862b1306263c06e89871caa262c48e80a70132237c3a388ab11522c0c57087530eae0a8c1f3843d179a22b47308df712ce25ac20f80289ce7262c06e8e570b9e25bc4c789871caa247404c88df13061d1c24e88ab11522c0c57087fd0ea61d5c3af87630b82))))) (q (q (q (ReplayFast.packedGroup 6 0x1714269847f011a2aac7528e108b8b119c30e8f571e8e1aac7d885c51d4a18dc7a14ea59e761d8c4668b03119e21cc7b08f3316ce0ccc75289ca9e8738f42d7804b01e603ec12e808d0406120c03a45c59e8617126fecf8f08ce10947d7861d0c5e37f27dac311069d3ebe7d284359f1e3ebc637854b08693ebe2c38faf0bed3ece4f4838d13a93ec61c38f609f5f3d6c2d74f459d122184447864b0dbe3d127d6c3a11171238e4fa88e3139d3eae7ad8f1c9f533d8c7d3c587012a31bc2f94fa589a61a8a7c3c0c5023d3d8e7c383751ec53e8e31780149f43004400e4f9f91463cb444c4f6388123d8a6fecf0b002a004444788611bfa00727b1c4671ec62e9c2338a8b0be6163445188a1111e21843a38a9b12a53e7610c88d297ab2004598874917aa27927b0c86f0b8a1d8c4678b310e923d827c3c3751f0e2e9c7b6842d1f3a235c7cd8f3e9f3b2e9c2fc87390e8216342c7803d007e10cc1c04f9b8b1a163c04748d7802a004446b84969f0f2e9c1ba8d9b0be610242338f629c23290470889d49eb702fc7c34ed5860e15d46ae4d9b8b1a163c0464777945a28d43bb8a3a96cf248c3aa4b1d82d628e22e2c95714851266267852909310f0e262845709290dd62e2837507863e3c76a41fd83fa0ae22e2c37507863e3c00982db05c6161c6cd865f0d0612343678f5b18de3c742f98141168a004c16d865f03c20b8c18d831505fa1b3c204861d0b9617143a38b6711522c7452145c59472281c51989e5134604442e24b678e8e22ac45487ab15c21d8c4fd8b6713a93e465048a351aae28ea7c7c1ad034a2e92708ca2f146e28f44f4838d1c213d6e2c380171f1e3c727abc9231eae28b2799c9230cee1d544f883ed1395366e6cd86631f29366e04883c30b0e006c00b8f1d02c23e1c0388f8509250f0e1ba8d9b1e66197c3418f5b002605740d685f7078631ba7adc31f05be3cd613e81e09e67366c1ba8467174e3cd47994f57946a1b6451d4f35835a3b52799ce31063e10242fb85f302ba0f6439e8b4503c2078c7ab4d9b8036005c799873d0cf6125c5d380711b3617ca799c3751f22133c2698f5b0d061a8479a8c6f1f2a3ccc0094f99932229ac4ca4f9585c60b6c3674f3588123cd47ca861d035a004c5a282db03c20bf418a831b1f2e1d8c4678b31197226ec4fb81d183a227427cbc9bf148227541cb89bf148229ac4f44f958bee05440098b4505b607843a085f29eb70dd400d8467092e2e9c7b680711e6a004c17186cd03c610247abccd91eb6083c7ab4f5b9eb629027abcf57145d21be437887515c222c43b18f938e9229027c8c01b092a124432f868300e2148c79acf351edb06b40d285f69e6b005c0098b4502c20b6c2fc874103c10dd679a8f6d06ea134c0498587002e33947c7cf870b5d3e364fd89f102d627d27c5c31b1ee603ec0fe80749f0f05e40b043759e6a3db47c386830c5e161c645858701260254216865f0636005c672816100de0a241ba4f8995c233b27c3c0931e6a3db400d8017092601c40b08ce49f0b134c2d74f8386022d9a7c0c9cd173227123beca39140a129c3be4f6d80363db427a854b0aa612447bfc4d308693df632886989ef715d45094f79947e28ec51a89bd13ce3dde3808f758ca22c427b6cf350c5e3db27b9ceeb1ee30e841a54f6f8aea27b27b3c31b0036124476b8f669edb024c00d80171ed717dc7b4c16100e205dc24884d3099e19127b3c1e100e60a227b1c61d1ec53d965138a01094e0d227b1cf591a5e3d6a7b0ca3314563d7e4a98a3e9ebb0ebc6624f5b946628ac51f8ced16be254a7acca4114861d1c54d89569eaf33647ab8cd5041e359a7abc761119e21cc59886751eab1d1c51543758e8607841ba87449ea70d4455480fe9ea31a742538a029e9f28f43bd8a309e9b129c5024f37845e078266cc64919b13cd679a86831e6e3394246848f07b20f440ab807505720be43544f378c5e3cdc7a5c4d3099e10d27a4ce310e36157279bc01b09223cdc2918e310e3510d621a86449e6b3cd467283d102ae0f64351848900ea1a940fb82f905713d1e51e8a311452192c7a2c76316be19c27a1c86f10ea2b8445887471466368c5204f358c5e3cd27a0c22503c13cd65d3801b1c621c6c79a4f3f8c5e17ca79ec7450e853cee51d8a43146a37f45164f3985fe357279bc01b0922148c29484af0ab93cd62f98587092e125429484c50ab93cce31881a10c891336266852909213cc61c3838d0702385a797c7270e4a1d543a9856302ea0a6c4324d058a2e2192568cad10f0610546824f2d9a2a2182795c1a3018a0492794c07100e6101a566cacd11e5312e2c68c4a9e4f102c2068a529e4b081c1d683529e470c5418f89d51e430fb44fd4711842e1c4434c4f0b80263c2a3d2c6510f493c7e3738b549e3b161c6728c6f0bf13c6e38a83509ddf01d47758eee9e3314b47754f17861e1e0a78ac73f069d2e0e61f88390e4a2e0c25e4ccd84060d4a0a1c14319993c4e1d4837a9e230fb45474f0d80960972784cf091e193c3e20f83de9e1b06b42ad82e31e17004400a88989e13156c0d682e300253c1e1f888589e0b109c5a283110742109474683809e0703540f34f018fa61e4277fc075091e16aa77ec5710c892ce61cd80450e9e2ce40964241873601141204efb855a0bea77cc5cb1d6e) (ReplayFast.packedGroup 6 0x21dc1b68377085e04ec6dd81d09f7327b450c8e83138d36ee7de874711563edc5818dbb0ea630a47dd8f329d6710bc2ae8eb31f5f36047418f0a9f5b2a547ce4af395e62f7a7c7c3a51f693e1667288770e853db618b842e9e97156c00a4f4786223eb248ac3750c1e2452758ceeb069939267758e349b93116421a487786360c74047455799b221dc5c38f570aad33965d78c6f002210d621a85fa975f024c0d28c6f0bf521de5158a3f175e28e243aca0f1cd228aa429c87710ea214c458874717be285248ac3750c6a0dd45d384b3003210d42c685fa8eef285c7348a3e8aaf2cec58187530eed10d60be81a502c10dd62048375086a155c48a867b1f2a33942438f8f1b9230147244dc99f2a2a2c774808f04f6253a672c435122a19ec7ca855706ea102467281ad180a37242408d0a9b9333940d68557086a245433d8f9506ea10247df8eb10ab6005467f4ce5886a245433d8f950aae0dd42048c4b1516339404788991ad61b9400e4d1587fe0d4248ac9151f1e155c68a8dc9180a10d41ba84091e8e11fc724c899011e18747244f479f1e301430e85870812372c75885f90dfe156c78483d9002a1b4c43686470eca233c5d98b709b9310842ab4d15922a3e3c2ab843506ea312c545808d10c2023c7448d15113124562ab843506ea10245d38f6d155624546e48eb10ab600546854eb18d9a1b4439e83d90bf137261718a4b011924562f985f70e7a0f6436945578aae372424383751f1e10d433d8f950d06123c48a8ca3081233fe0088d0a922b161c7ca8409174a17cc645814102c2140c41f806f122a1b3c45186ff085a22640058d8119fe3e0a6e4c4350aae19ec7ca83751b92328c0d68011002a1874752c4091e8d372621a85570cf60dd46258f4b11ad322e2c78c8b002133960d2808b0b1e17d246bcfbf1d4a1242437c5f30bea3efc0b084d3099e05dc32245578aae0dd421a88d71f1e161c2c28dc900320044672855b1eb63e144374dc98c3a155c1ba843511ae3e3c2c384091b9211fc04788991c9334bc6b54dc99b9617e40b0807100de392475a486f9b923ac424945858b0e17cc2fa8dcb1eb63e122abc375086a235c7c7858708ce0b8c7ca855714963724323808d09a613542c285af1eb62e9430e85870b5e03cc16a82df0812109421986a504ba078c4378fa794562c765208b1d147d21be7d388cf0ec621ba7d3c873166219d43a489df07262672437ca2f1f6621bc33a4f8995c2251a46bcba71eda155c46b8f9b0be6328c2ad8e4d1d6301cc75848d7974e235c00a85f9092e1cf4752c0731d69155e17185571d61342e44c861d1a15392e4528899111e00744228c1d9f3a17165f68cec886b0dd42e28683086a307475284091c9618746028fa31e8f228469788989c972a2c6a6858d1142226444787471f1222a2685cd0b0ec5353654586ab0be5307604a82db05aa366c6378aab0bf202341e88157090a3d1a602c0110aa62aae2c78e4a886b1714555848f090e3a943418375081210d4216808d180a353430e8c1d1efe1d8c4668b030e8e3c464fb8a33147e28e478889d09eff29047d987489a9b171455583751d4a3dfc21ac48d090e3a942048425086a18744728f970ec618bc4678011176600746a6888e886b1a0c247800b091a10244728f97086a172c7de874711523edc5708ced0e0a28c27cbca371416355c51e4f439e863c82602ceeb062e30127bfcfa708593b563a388e480170c441d0800b06953a5651a89e718c226f26aece9518e63a0c4f98f6f13ae26b46ae89f49d2b273c4e189c1139a271c76a89a895573a543a28aaa9bfb32e40e84c1d915622a45818ae10ec62f864fd8faf14852aae74a85c506ea1024555861d17c230747908dfd1e8732ec3b14be186ea171474a8ea5085a02546378d9b0d062f842458eeb08663d0a5f0cd9b05aa0b7c34186a9075a2f847a1804b1dd61214046831701d610ba7a1c3531eb617e2555cea5085a366c33d8aaa9c6738cc4d64f2193f627a41838f969d2b3a942e286830812109479087390e760db47a18f7f0d42122c7b98e949eff3efc2fc81411eb63ed430e88e50e8e22ac45487ab15c21d8c4fd8a431f0627527a1cf7f0be53c862128ea50b8a10247dc861d1f863a5460ec6a111ca1d1c79088a9146a290c60e8a3a9e431d1c7a188a91f6e2b846dd87631e413a563178e951e163f167418eb283a327dc52081d113753f0e3178f049f8315d45c64f439e861d1a7dccea50b8a1a0c1ba8fc10e8216342c78fb9107e228445388a3007e00f443583ed06020e0468683a910c53f062e2867b06ea2aaa7bfcc6f0a963dfc7dfc52308b212427deca43147e28ec4e989a507322b9a7ddc70513e93ee67b983a10a463ed47ad85f69f6f22ac4548b0315c21d847d8c9fb1f5f28dc51e8f1113a93ea677583509ec727dc4e88301078d3d1e15c80749e8b27e45218e8313a53d0e45588a916062b843aa87631e6523965208a33140e33b42538bed0691008601088e49e6728dc36d8a3c9d4b024c6378f6c9bfb28544fb8a3313a20c042ba8cc18ca233046764ac9959223d2555c7430bea17cc06586aa8b8b0dd420484671ec6161c7c785c51e3a057c35585f30c3a10843178f0b002a3d12355cc6f08b2023a2e2cf631f1e161c1ba84091bfa10b416f82d51f5218747ab84671e8e)) (q (ReplayFast.packedGroup 6 0x24246fe81d118e63ee445588a9196e2d0457087fd1fa61d142ba884f171a0a143a088f9086e17d430e8f431a3a357c2df819711b60c8c00882bb0d222c6e4c6865518f9236e0e080131f9a0aec37f8b3d131a31f221bc17b18ad0a1633d87430d0619ec2c78d2516360a1218ec0cd0d0619ec082831d0d5210dc79484910b0e23e479f8f0d050a1cec18d88da9e1b0e9c00882271be20bdc08c8f0c9e7f23e43188f550be910de775840306223acc2918fa30da63ad439c81dd17390c76066848d0d42122c7758fb903a21a842458eeb001a134c2678909020a119c7e188f90e8e15d44548b8d0ffa034421b400d9a620c6c18e800d107d23e62818f3e886f15d408284d3099e24247e186a10d0619ec1428017012e10dc0aa85f511f2033a21bc10505523a3c21b837a855317d4067861d020e1702142c3771db20aa414243778d9e3a141bb871e9f87163c6928b1b005b1d0439c837f005a3f0a484c63112113f9e1e2819302993f0e3a08739070a345c7e1803e9fcb1cac14e87249fc70f241e382c704d93f86253869c8fff27ac4eb87ff132d3f664ec89e31aae27827e9cac711d9236e617831d074e236a7e1c7410e7208a41c24f998e8232946cd4285811a0a12365c0df171907ce78081f28b0b2e340b98b7c892b0c1c4f24433822631f20bfc0bd00790336066817f0e7a161c2c784b3092e125424c8ba700e201cc26986cd0da63ad40ce86311f310b561d6834e833b058476c855b0bed05fe16a817f0c62124c2fa84d3099e06720bfc0cd05aa041423385850c3a18bc35186a51f4e3a2426984d502fe1cdc39f8663011a10cc24485af1f4603c436486cb00ea0bcc17282271f8510ce30e8467174e17e42198fc39fb21d1a796ca0f03ef3f4c50b417f9d120b542338fdf174e3a247ef84fd1f4e16bc7e186ff05c20b5c7968749070e09740bf807503ee023405e80c106f63cf20bfc17f0302110a7e1cfdf09fa3f3436782751f853f7e36682dd0da5161616a85f30b0a2e9a7eec38d073226527edc9f114ba277a7ecc8ab11523cb459d8ae118563f5e38289e3128e27d2796c8ab11522cec570875f18553a260088e88985728bc3248c2a9d133a240098f2d1e152e3e5c78c649f4b088c0f04c6580223a24009886118ca00727aac0910e3e3a4a445c15b011503362338f57019a161c2c784b3092e125424c8ba700e2134c66c8f990c3a3d522abc88b0867089c1be838507563e1a066c4670d4a155c0668fa508653f56101834a975f277c0b589e2819b125c5d380710be617e42a48a451d1e03343178baf1be21d127aacf59079a1d7c4678873166219c47aa4fd382d6284a2abc5fd0aad10ce2198f1d16be16ba7e8c9fb148627547e7c3ed07913f363318ed90d9d3a4e0a8815b1d2601d27e1c075050a03c40464fa38be62d7c2fc4e939a3e022a639cc731d250dfe1bf837d007a08a47464f998bee06740b04f61875e04f27afc40f13b52d7e0d38f5a92971a9c1d18eb304960dea36fc9f7145628cc51f89e50dbe251c5af894a92a73d843a48c2511562cec4a9488b8022222c68b83849e97103c4f24c2593f2103c4f34953984a103c4a94ca993f228d44f3870f14b9254e4a989f0984b30944ef495392a627ca612c9e11952252a249cdcb092614b42f94baf80220582219c5f30b0a024c63743cd8e0a0f321ebca0516e628c21e6c70f14610dd6317855c85ab14b43078496820b10cc6128683020a16347a58baf08ba11641ba852d0c2601d420f87450e860f5c1e685fb1f460b6c16a82b8984b04142198f4b184a3d7a7a5c45d08b216343698f9514960f642fd81ad1e953d7e1ba88538bfa119c3d6c8531ebe283c50987ad14213d7e42988751cd23d7c5194f8193be0e344e54f7384f61b4a219c3750c1e10ca615ca2f147a30ac5214baf835a2eba736ca33140e28e451f8db5985a34566108b988b4b0c4c68a443386ea1694082852d08ce12cc553867b0d061354350861300ea10cc651cf9504f6307636786d30a061c7a219c6130bfa102460e841f122a3de465b8cb9115622a45768b0315c23dcc3ab8f810866328c0df8e6c9947168c19780df1f3130762198e2e922b290451989bb147230744f2443593c21b6c4f1442d9cd2229a082c375122a19ec0828f95085a006c21a8ca3035a0052216c105122a19ec7ca83750a5a10b42f386cd0da61c7c7cd82791f7910b61ba860f06ea041448a867b1f2a1a0c29685fd08ce2a9c3508fcd085a1d147e18db49f9b21dc6dacfb91cd207422d2c5a51b693f2e4fb8c2913a110d62c684349f932bcc4534fc7872229aa7e1c74312760c5c04544358032141421a4105820a18d41ba4fbd8c2601d27ddc74703a13e162ba8a169b931d1c520410586ea041400c858d1b913e065088ced14313dce4e78c2d13993db61a8834b074a03fa217c42f1dd603fc790c3af069504161ba860f02093ace1d18fb49b773e044e74ce5946a28245cc8a3a913b3bac7924105922a1a0c33d8375154e36d426a84c5099e1a84082436d93da3dbc5be41058a5a1024082889d08663394775834b01820db244ec409113a33966ae8f20913b10242178f6d06db0c5472541058a5a0db40c188770206041405e81bf113921de1888f7286ef0784046436d8e361094213836d0e82179c759436d884a17f42048ce51f0a) (q (ReplayFast.packedGroup 6 0x2114447801d1eee22925d2c3130a462e9c1ff868307ba2cac2d2815f0e3a09ec13b86aa82b7056c08f490982fe00aa46bc5871f463c7463780931eb50db67ef806d17f103363a085f90a92315a005c00b0a5a17f4066836d11ae290451c870513ee1a0c233848d0d4228540e8887713ca2974467885117bd0db600580cd06da235e3078aa686db14b42fe868308ce1234350890906da21dc46b80d10e8e22ac4548aed15c2168c50c8a1319e6276a46bceeb11ae3ea2484ce691f71236e18b88a091af0d4c18a8317070e3f2241dcce70d3510fe74a8bed195110de4f989b711b6278209ac5cb1c79031e2fb81610b1e17ca006cd171d1a0dea005c135001a033400580c684a72a3c4f141b18db61c9a0ceceeb1101048e63d819d13e5031e12986a1091a0a2421b848b0d06357477581b1024a048c0638f20886f27dc7a589148363122c24686a10512357477586830512357426a84d3036206fc7b041b1851235741e684cf09a632ac3a38b3d116222a4459861d152a2b8459b86451c6629740d8843f13c627844ca8353181216f4068812a851328f45208a37137e3ddc4f4400b826a00340668683020a0a2421b883b0b0e002c7d585af0b963e1c78e400b819a0414341800d026a0a2421b883b091e002c2c3840708ce174c6f8893f1e3a08441278ed7007e3d6c14681550b5e01d414782b907ce24242c885cb11ad24265198d8b1e21235e3a388ab116222cc5818b4110722a5459b87b919ca36ec3ab87550a3e226c46b839913421b6c4cf48d780421a4244dc0e713e520ee257871b1f7e1244038852910763a3c1ba8f0d005a17e241dc5291f7e37c449f83751a2d1ffe4fa8e83139d11064f98e83139910de14486a886ef20ec44d4289826a00340668683091a1a84245871b10ee3d147dd88ab11522c0c5708fb1079a1d7c30e84cf098a134c08282890bee19142ae8f6902ee10fc21d84410022031403a837b05b20ae2144c4cf09a631bc04a85530c8a06f40df843f0876110403a82b9051a005c0ee811f06f50a1631885f6826b00340498c6f019a041409a85870a91094e203863903bf0f347ec8747116222a454a8ae114ba27cc4f58b9913e9056e0d58376826b024c63780910d0619ec233828503be1a8424880730a520a2431881b7121217dc0a0815b0346022c2a485730e8207842e88251049e094c09a844301a20f9c20384370c7327dc7a588e4886f1d1c7ec8b8d11563b344f644079f2e29021bbc1a30bed0c8e2ba8a18863b3f5c3af4285812631bc04886830cf6077c3508f670116163c2a441df8d52134c2678908833b2f6c4fa40cb9482282c3a384a71b1901a67418d5e801b003414280cd0d0619ec082846706ee1aa40ce848f0b0e01b468580cb174a1d143a186390b0e1d143a1861d00da077c1918fcd00261bfc16b8c8b00ea06f418e844301a20e1c20389f7140e290403489e4880f0bf459e84371e46290a0efc93b11ae1c52065c58700da16442e98f5b113a16bc3a285cb0e86012c0658c57064605940ef8fcd00261bfc16b825d070e101c4fb8a4113a227944d1840f14ba04445ea88ce880f31cc3a388ab116222a45818b4110722a5457087fd1fa61ee46998761184a101c3ff8d8387da357e52e89c09a67290c79184069a17161c79f4639818200442d78639063901b6281806c991709d458dc2f50571236e183886f8722360a1bbc0cd091a1a8426784d3001a19ec233890906ee23e4437861d0e8a1d0c17e88db062e00447dc8dfd03a232dc15d88a915c21ff458d8fd71679236e17e861d11b63ee46fe832311523f340098ae10ffa1bfc15d875f03a22c6e2ba8cb716fe213c7a18b8d1a3a16fc6af81971635236e38a831511af20fc452840f1a1521be066848d0cf617d47b4874501961d0a1bbc4cf09a6242406686a1091a0034341867b0e82163c43783770a0618bc7b5486f8b1e226441f88a1003a211470e83911ba10dde76c8376801b0334341867b020a00340ce8587091e1aa447c8f3f1e1a0fa418d8ed71db207821f4c03d007e24fa02fc50300bd0c767ef85ef030e01d413a82f3057104ee18883a30695003614280cd0d061a8424588771e8a0744350848b0d0621dc006848d1f72133c26a84d30cf60414233890907d2187431787470aea39a445588a9171a16143038b410ffa008c0688d5f1bd216fc2e08107063a0e1c094813b06f6370c1148096863b21bc4fd89d507da0c72437c61d167a1bfc3668fcd0bd617bc0678d3287d3133c26989090916123434181050c8a06f42208075057209d413c8c8b011e00b4437431d931a27ec4ea89bf09523562142c31d019a19ec23382850d52067424783e8886f2cf46b889d487d33bac2c38f3f0e8a1d0c21b8ba507d203043bec6370b5d101e3aa87570a3e219437782a113c6316c4e743e9886e2e9430e858711f216441f385d306463f3437f8407121e26144fb8a07147e290451c89e50ebe103c5d188cd11a22c0c3d58c3f1bb63cbc7b1851f07d1101e30e8637024a16441f385af030203f42038b93051e010c3a3877d115227e45218f8913cd1df63a3877d115622c44548b03168230fc57087550eae36cc3af851f122e27ec4ea8fb30d23365c432419d9f7e124446b86cd0da63f7c0388017033a024c38f4285863a033423384d3099e1234350848b1dd6) (ReplayFast.packedGroup 6 0xf2082c3491465002e0bb852d08ba002c24b858d0c6a184c5d385fb003239342fe8467020a05840498c7b0f5904160bb852d08ba002c7268ba70c2601d47b988528017041400584590b1a18d42fd801902ee05f40b08091012614b403a845d0902006c341867b0bfa119c3548c7b051a39b43bb82f917960ae2082c45d0c6a05dc29685fd020a119c12d807502ae06146ba83df0e820c7c19085fb0d5614142818281011610b212dc67b0c6a05dc08282f3098a133c24083d30e36096c2ae85e70bd21b7a12dc10502ee19ec179848107a601bc22e86830c6a14b42fe84670eb2096c216815d04ee022a216cd6b002610b2179c45d02ee14b433d8635020a3efc2488f730b1a1c6c36f815d08ae01bc17980150c7e15724a7c9b10432276a431cf7d1ea10f4e7b9827b0bd2140c13b8c1107a60f823f4ced307b91b7e2fd827718220c8435546d19372278c10c8f4e8c6b18d40bb46a79da60f8222ec60f02ed09de18f827707c90f56317863100290bce341848504b73b4c179807482ef096c22c858d02ee17ca145cdf505363802142c575142909461c889da82ef096c22c858d0bf20a1422e827d0a9204141288019148a05dc69284670d4a1874317801505ee110c1c383ad074e38444a986de84a3006c00c84590b1a17e4522806f051605dc2a48d2509021c6c354862f002a0bdc221825105c90f0e5dc874685e709cc58d428584b6116422e827d0c3a119c1428fa7170a233c54e8f58850b096c22c845d04fa1c6c2c685f902ae15240828481090a1aa43178075002a0bcc769827307860ae213ec58d0a9201b47ef801484b709f4142800b04b604143538c4d10c61fa44a78aab0bf2023404783d50e3e1b42431c863020a002c13e86a7189a119c62e894f15562e3a62ec27d050a01b463d827d10c6041400586a7189a119c2f783df06422e3a626ce310bde124a56bcc5b1149253e39f85ef18b921c618f887090c71a9c13e828504b6002c082867b0d0601b456b87e990c6148c3c6c8630bde124c036861d07a60f9413d828100ea06043c687e918091e36450878d10d50f4e19083d3011a253a56bcad717ab187463d85ef07be0c8475488a10f1b007444c878d1b992b5e18f828306f20782431c5f907aa1b4a249c31f09251fa60d580ce8d4f09f4142800b04b604142338a8b0be617d4773850302ba09ec35383fb07ba0c7c75488a1011a1e3456b8c648d4f002c13e82851dce09ec33d86cf0d0617cc28186a705720b5c38f46a784fa002c14283fb1dcd09f6431800b0fd20a1408286a71a0e152413e4bb9879a3132553c22506fa09640f0427d8c3a0c7c2338f3b154e2d9c1f383dd04fa18bc0094aa7918222ec4398ae112ae2a761e6875e8d4f0c7c3538a9c90c7002c14287e9020a19ec18f87430d06218c3508883153a341c2a48aa70c5e362a553ced70e892a762f985f50a46055c03a4883863e1a9a431c31f0d52122c4418d0710c617e2441c31f10c617d23f4c2850016096c0828d4d0c3a341c55588a110d6223c3f4878d807a00fc1c3838d06f622922f6c15d07c916965ed8703162d14a613b81e0899b1b6c4418a8e8933163c3a087390ae621ac01f886d007a00744478385094e387417f87a48787092c17242858b0e13341e18ba70932163c39e800b020a1a947cf8d0b0e360a141ba8e890b4a09f4111825705c9135645588b11606221461f852889a72dfc47d44cd8016161c26a84d31f7e0a142c787410e7215cc39e825b020a119c26688a110d600fc436803d011a014c413808f1e62129c1c2874d1c3a22ac45888a905fe20e454a87fd113e12f45dc8bd9111e14ec36686ff1c091336005868309aa134c2c384cd1f7e0a142c38fbf153a002a294ca8f185a1b6c0ba87270d761af414d86570f191356341858f0b0e1d0439c825b0016119c26a84911f7e01c408182850a52228401d88a710d600fc01e808d011e3cc43a688ab15da2c342f645298b0e3efc0058285092214a454ec4af0d5216943178f48950f221435d494b9bfa16963a0873d1ab913562c3858f0ae6119c2d284d511423634453486382ae01d4353c3fb150d135626a858f0ae6096c23385a51142229c435803d171a037c2f6cdd310c516962458741001604142d2862f0c6217b454e80128b4b133c3a0800b020a191421d81bd1d1d124e14183e484b7002c0828313154e124c29685a90c2e0ffc12d85a48b4f0c4c1fc8f5c89270414553858700162f5426985a71d9a0c4c09a8dcb1556056c4a584930d4e3c340fc82d49e1b1874450886d10c622940888c849d9b1a0c24785a49d1f2a1c03a4bd5954e002c0828ba58b0e16bc5d280f301f60c4c351848907fe01d41ee82771f3d2e9607980fb0b0e0c4c341848f1c5e0ffc03a838707ba09ec13b88a1111e353430e87e98fd22262553c00b020a2e9429684b3154e0ffc595815f17a937f64508d6190da358400e4d5d8026088c6c54ba59aba125c038800b020a2e9455584670d4a2e3c0fc8aab1abd2e3e450808d011e022c5c74d9792d61dca142c15d050936360688b8c984330845474d8b9e6a004a6afc31307f23d4a6aec00b020a2e945558bd51a672cb43544d0b9c62023c63dc6cd1fbe1c7a637ca8f11822ecc4694bf99fb227925eac68306261a8424583ff0b4a0f7459581570e3a3db413d82771142)))) (q (q (ReplayFast.packedGroup 6 0x17c36b811d0aae244c4c48a43146a274c4f38a3b079a0e3417f8bd10e8e2cf457384690a7622c40cd8ec9152a234a2abc05f05561b5c1da82910d5204741fd80a9051e08cc1e68bf90e8e22c45728a95081236ec44182ff079a22ac4588ae516062d0461f8a95082e10543aa87531b7629140ba8607071a36cc3938fd310b10dd618c871b0bee17cc0ae87390b1a0f6425783750aad143e15582b70a1d14de521829185222752287c31907ba101c20483cd177112de18c8f0e868f22ac4588b03152a1d4c74a4277894e28220d6c08f01160234435800d15ad02a619080a880bf002c13b865b068e156425b85e511320c842c7815f0a1e017c63d84fd0a6e3e540d68f0a8bcb163421c45598ab2017c63d84fd0bde141445083210bca14de29b83ff07bd17967ca81ad0dbd0d1e32d831f1c620a0c1a384fd0a061b3c0ff80750e3e055c7ca84928ab315642c6858f1141156621c850f114112de13b865b001612dc189868d041208042ac84390d56187402f8c7b09fa17942f783ff1c4e29545958c051d4915662c6858f1a1600743a384fd0be21c1445483ff15c2314459544b784ee196c25b805f18f6141429b84091f2a06b40098cfe8a6f017c63d85050bde17ac2f284fd09261e345ea44b78e8e09dc32d800b11522b846b484b70b1a163c68585030be214dc14184930d9e3e5438f45378b1a163c68585f10a061d0439c81e310d6023401e801d0e3e1c143678761115e102419583df1ce6387225bc00b04ee35a432d84390a1e342c25b84fd0a060a0c0ff86cf1dce01d438f8f951ae9143e190815f0f5a2a2c2fd8ca31f2a13f428180750d06004225bc00b0872023c046871f0d9e09ec35544398a0a1194366855918f50d1e718828303c2140c36782e10e3d09de13b8a4114860d1c32e865f11322e1c51b86511e6628f45818885185a31dc2fe84e515550d1e1da8a4105222754005868d040e26fc3a38a37147a1c043288f33122e263445588b11606221461f8a95185a2a3c63b86bb1b6e1a640ba85111d390a4651b8a3d0e0219447998917131a2e1c5818885185a2a3c6ec8c770d7605d428887950fce1fcc16288d3152a2ecc45888950e921c9c1cb82bd05d909de2e983cd087209dc32382910c3a2a7446788cd11a22ecc4428c3f0786243c4a68a39147e28cc76181050ef61b6c05586b90d761c9429b850f089e13bc0e5884085230c4c1e6829110590bce5b68760852319f41898291070e2da2148c3cd0e920a4445486a115c230443b084090f590a463a488a915c21d8420487ad0eed09de21c83cd076a002c2e9868d040e09dc30e8a9d119e23344688bb31662221461f8747137628e451f8a33020a373c36d86510b4a1ae435d8725052214dc287844f096d09de21c800b0d1a08041048313068e28e451f8a330db60bcc39c858f04ed0bce51f884511422e9c42288a1062617f417985e90ea61194460849b176604121a3c3cd157a0d1a48ac6170b652116189815f05e62a2a1a3c201040e0c4c1e683470e7216342c78845111e00f401f8651070a2c4470e4347840e1aa410083130f5a254c10483cd099e17d42f9815702ba01d427c8845111e0234328828716220f744528347001910e621c86a1122a2e3c39f83cd186220b651c8a3f14663b0c3d68a8b081217f4416876098631cfc1e68c11157a1eb2608c65f0cba358248ac4390d420f345c7891508122ee63b088cf16623b525c7c61d153a233c5d98b310e8e2c6e5038a39173228ca1e1c61d0785245621c86a1001624543a0831f06421a341028b1b1142133c5d34b1b8e822c6c26785f496370c8418f874102ae01d45c78d60922b10e4005891516361a340fd84cf151622842c68ba78bea17cc0ab84f900e9245621c86a1163624540f181fb174e0f941ee815f02ae0f9c03a8bcb0b1a2ee47c84bcb90d60fa456b4ba7850e366c3a187ad174e17d42fd85251c452e9e1438d9b174d2ee627c85f30bfa2f225d3c15700ea0a1c0468b8f89f2133c2f94b1b8872002c102868c948b26044858a05146200744f1865101ce0d2422288e7094a296221cc3cd0ad210e432387370e7e197c3bb815f0f5a0f9460883df0c3a09a414383e7153a0b644678b31148a28e451f84cd1465291659e8cb9070e0df23bbc7771d851eb60af8a8b1822133a3bbc65f0cba1cfc39b864702ee00fc42283851622385221cc569001610e40ae868d115e096c18f83e48ad30f343bb87ac8873245400586a9148a082c18f88af07ba0f940bd80750416075445786a90e3615a4009843905c9296e2c386170b66353c2d54569801615a2522c8af079a1c6c03982ad056607fc0f287ad0d4e0f740af8741063222844a9822d05ca00520f2c77707ba1d041908319045a32e417288b1152a254c00a8d6d03ca385a4a9ca5b011d2456005868c90a72c0c54747ad8812107c48a443b887619122b4c56909ea133c299477788121d8420f8cba84b722bc12d820a8eb30ebc777468383521a0a36fc0111ad51aae2678ee68d07060c067467b8aea2f6231ac3191c51179e0ae84231655133e3088fbc898b107c78944978c1e16aa22ec41f06f510b616c837a87a71c3c61841e598c2223a0e9c1e50606084c0e942f38bf614941ff828d96560f8c16d828684ef3b0c3a1868d0b1a0804450425b85660f820bbc65d0cbe) (ReplayFast.packedGroup 6 0x1d244548ae10ec2066c0344439812e155c1148c1c80d31ffc38289ad13860e5c3a488a915c21d844588c3f11562c0c4b4893111ea01a41aa84e91bda3ee421c86d70eaa1d4c393860705d2386221cc65b0d1a22bc36786d30a061c7c15d8b7680d31ffc6398cb7197222c44548a9515c229a41958e831a7201a2195c9ad13ae1c1410c875f06ce16f434e41ad8e8e00b400686a90d061b441aa82330cb6092c2048439035a1ce43a0858d0b1e0cac01e8ed7173910e64548ae112a226245048a3b0e0a13a42ac424b91522b843b086a7060234e20d6c379005a003435486830da222a43fe8ae111562d0458183550cb6102421c875f1a720e9c18083ed181630a404486d70bfa0e642f2868d03c607ec125833d035a0dec0688119020e16cc68e8998887310244558b030466196c30e875d08721d941f68c0b1852022436b85fd070e1a342f985f503c607ec10284fd0d7e06b23b2c96112521d944e2408996822c0c6058089156d1b4611989eb0e8e27d4382896912620d5445888a9152a2b843b0875f0336129c5b886290d3a195416587d88873312c21c85fd18cd1a0e3548233001a196c016837918e61a0c36887470ae61a9c207892d12ca278c4ec8c390e0a1d9631485588da331cc32d8747115622a45818ae10d4e1024612840f13c6270438283ed181630a43af86d70bfa18742f2868d0be617d40f181fb040a13f45e586bf82aa01d2353c8a915c21d8469c8d0911562c0c59883ed18161b5c2b34683805a27ac4fa89c313ae1c141c68749093322c44548a9515c21ff41a3c76104a7129c61a87f6801b00b438d83470d42094c1db8683070e1d1c35083cd06f222ac45888a915ca2c0c3d58a9515c210246dd8ce5153a0c041f68c29181618742fe86d7001a1cf42c6868d03f61262006c6a106f217cc2fa8141079209a4006868d1822031472d400d83c607ec1258257127e0b940d180c5001a13fc0d64683879a1d244548ae10ec210244588a9511562d045818b3d0c3a1a841bc8dbb19ca30a46058ab70bfa1b5c0f1868d0e7a30442848e5a84a70edc3a383cd115622a45818ae11952360c52e825313c119f64e2838d13b111064e3838d13b50ede4f589f51aae27ca1a3c3cd0d521ffc7a28441068e0d5433e8ded1f723d147dd857511563edc44f8b03076e2a3a33ec4410ffe1b6c1e688f512d226b44e18651072e1d245e88b3d115622c47db8b03152a066c5478c2d0e22145c70c46798bea30bc0778185019e0dc41a645ef811602341d0800c8bd7161c07d89148ad305542fa44d58f46212c26a4567902a233c1e2876104d231522acc4a711622a545728b710d3a104420986550fb1155e0ee80968a6f0fb418083c48a530ea44c945158caa333a287c3970736264a26ac4bf098214542b344c98c561d92257c5870c1e04d221bc3ef07e20ee435f8cd2885f1c742fa43c3935a0e444eb43798cfe002a1bac51f10c90d1e65c88b111522a545708e33068e27344e08c6113510d1e21b870f14ba1da44d5429187da2e8a0f2c7050e4d017e76984b6805b017c016815b99c21be437b81571da6133c0ad861d03ca1b1c28185050d4e0f8c6a2840908420c7c67f41e5955617e43a0858d07c60f7c1418ea482b73b9c2fb87410d8e0f8a016c05f0d0200b40ad83a116d1056e016805f0d0219fc33c81e50d420c4c14886fb00e2149c2988aab02b6357a148c3f9062601cc03782ab051202a4204842f084610842c3822f0a52392c4a9801484271d2457180fc83cb34cc016415b8b0e3cf207ec3cd0ec100b638d805f0cfe19e436b80fd0d42079418c841f05121bec038850d0a4e14c42958aab14b60a44487894d130a28e45208a3f146626ec4e88a150aea00b430e8b230b4a1dec55f88cf119a0bac109830517662c0c0828c2d09521824537402d9556107c18c85f70be6057439c858d02b600b445083790aba132421d429180be19fc07e86790d42079418c841f05121bec29885270a561c6c1da82911556107c18c85f70be6057439c858d005a15747cd84c902b610ec1bc415b870a0df41d4815a85130fec15583dc83cb1c6c36b82890ad20f340f286fb00e2143429385311556296c1a385f30c3a1b4454e88cf17662cc465c8a3313763e744f243479ef2174c2b98741068e28e451989bb13a23ce44f24347879a32dc65c8b3d115622c445483471606221454a8a690eaa0f9c0ba84d30c520f74134837512c2273c26a89cc86eb0fcc3fd897d128a26dc4f08791193e2c4417f8cce83cb01cc1fd82b1055602a41ee86a70e820c7c0ae8953045a079417286de81fb017c33c86a901fa107c28784070df6149c298852b171e0c641ba85f30e721634553849885230f0c29b40fd81fa0a4430e8a39148228cc5ed88cf17662c6a148c61d0522290c4e989e7079a0e3459e4291876a0f0c14840fd8d521c6c02f868101fa1bec29385310a562aac2fb85f302ba1634257855d129503f6354805f0cfe1b5c03783fb055602a42ab89d113ca0bfc07e8a331472279451f8a41130a243c08e85590bfa17ac20488e48bd7194451c8701140e0f743a085f309ca17a635c8e51110d15663288701185a305467e88c1118622ec2bc857b176630fc57080e71a1e1d8420b8a588aaf0fec02f82ab015201bc33f855701fb161c30785b30b56172c07e45578d52)) (q (ReplayFast.packedGroup 6 0x554191834d0e8e061445487fd055114264df8a4313f628f45208955122e26344ea8301072e0fb46b88ded0e923ee445580e101b22c0c5a0875518521bb42ca8e071ab110e64df8a4313f628f451b8f33035a1c0418883a108722c0c5478c2d07ce17f4284834c88731c0443d84391ef9142632888850d721aec27283bd1f4615cc44f4439912622ac0d882390e9100f60068a43005a27ec5208379007a10e432d8509040e0eb4346824b0dee33843a08715113a14140c18fa28a1329044ea8fb31efe022445544398d423e5a21bcb85110d06b65d48be0807b00b400689fb13d20c1c5208a43147a255448b898d0d5226fc1c8874914d622ac206840b1606376c01e8707115a38946f68a19020b18243038bcc807b08641c889fb060e1d244548a6906ce22c454a8a6b0816103448b898d193e10cc34e400d86f200f40828437001a0c441d1824a801b003421b86a1140e00f451c8705005a0e9c2538439119e23345628bb316061eac5b8869d0caa08440d6840906f6041c3fb4439801a10dc3508a0706f228fc01689f714721c1401e810513a2129c1198355130a253448787611bee13a42098d890f26020c40687f308720fb418087050eaa34f446082ed0ff22b145d98299156e0cf46498129073d10e632d86d70dde1bb43468a7903f608140b28ee51d6910de01e802d001a27dc74189d1074200f4006802d13ee3a0c4e88311020a196c1bc843f0bca031410482011d6a228427e807501de32ba082c03d001a28e451f802d146604143508a07086e081c18883a306960f9c6108b98886f281c5198a391a2a3c42082c00d147e00f4016810483bf042c63e410593ee3a0c4e8831113761aa451c8a330db6194438283a1020a23345818885185a2a3c35c85fd07ce1edc272834d0ae63e8a082c4b5147228cc36d86510e0a26144a6890f153a1d846fb84e90c5637b43d18a15109615d404c887b1126373c082872518fa04dc187860719f902665818885086e2a3a01ec00d14721c1401689f7147e2614487837913ca103c52e88cf119a23445d98b030f5630fc64f803d04661a8450381ad040e18e432d868d0dae338460f872702ca158c1738ddb0eaa1e541f387f3075a3c94176824b01ea0aec18a804b013106b64fb8a3f147226144878f1113a23f2c6ed86ad0cb6302c7c185370a3e1b5c0b482690d9e1b4c3ca85030fce247a01ec00d13ca28e4382802d13ee29744678bb3193e234461f88cd1606200451f8985129a243c35489bb096a08646db8e990d321a7432984ab022a044c63e876b14e60ba44248e250e4e1cac28f8564801b00340d6831106f200f41d1824b03be1d1a125c2070cb62c3c34641df91522b844588a9511562c0c103813b07ce3acc350837901fa102467287550dae1a3432e865f02fe396a01ec1df001a06b401686a9007a1d1a062c3110d1a0d3c39b865d0cbe242201ec4b506220de44548ae10ffa092c2848a3b0e0a1d8420483a11bda285c2ba843f0cb60c442f284390d1a0df41bd820904021ce40bf803d018a133c15445098cb60c441bc85090dfe155c2f2868d0d9e1b341048201193a13f403a808d01de3922284c65b11522b8418883790ec21d7c20484110826187428485bd0dae1794346820904023ad427e850300ea17bc0aa858f0cf1142630e831106f20e8421f865b0622179421c868d06fa0dec10482010e72133c284801c849722a457088b1152a22ac1e680fd153a10442098559122626244de824b146915664548ae1153a104c20883cd116230fc25a85591b6615a42dec8ab1606376c4588c3f1b6622a457087550ea61c9468783f10a2e04dc4238849115a235453c456991562c0c6ed8413082222a457086ed0db6251448384e9115a334c6f68e250c1228422acc3cd11622a544558981121626e4518824b9b9e0d242db8c7d061e227a0efc1ad005a077c35086d083bf00b44fc81ad001a26b43a389f50e0a0de42e988ab116222a45818885152a2b843b0875f0c3a077c12585578d021bdc43b424b8cb61794346820904023ad4267883f09fa163c2b4807483bf1c144b4889b13e6085c32886db069230b435c8a99085e113c288881709dd06b6006802d06f206b4350824b03be1d1a21fc6810dee38aa195c0f506a5077e0ef88a915c20cac6d58a3a865722a4570832b1fae1d7421f870513c510fe18387051f8e26e2195c8a915c222c454a8c3f11562c0c52e87610ebe26ac49688f112ca278c2088db71b9e0cac3aa87530e4a343c1f8851719a50cae4f1896511e224b432d86d70dda1794346820904023ad445284fd015601d40b2879115d61dbc3298696849727d44d689d707861c1458887490e6222c44548a9515c229a419541df879a10fc0ef824b0e8d10be6878543112a2ecc1a4424b879a22ac45888a91606221461f8ae1153a03f452e89e1125a23c44b289e3086a19445478d0f086d077e4d689f31eea275a0d6c00d005a0de435481df035a28ec61286e4835b081c688865b0d1a1d1c37b86d7115622a45818ae10ea617f40d68741075a2c3a0d6c24b035a3f5a125c75f035b1874217889c80d30a6c575400d805a003432d81ad0d423d140348ded1f723a0c49488ed12c23d143ff8fbb115622a41258575160610442098b211bb622b46c78e2480d31a843ff8379135a270c3828397167a) (q (ReplayFast.packedGroup 6 0x194c32a80d90332332a4f9c2011549260e7ef8c9d0da52446400830707061e9c1e281910d66087c74c403f8622163c2c68911007e31e207fc0bf02f203fa1bbc37709811ffe3ff8a3c92df28ec3828a4292cb28a43828a2e926f197c49b49539fb628ba494c3cd0e0228da45bc0131f4120d641a869691370c5473c46a388ea282a063c07100e613f430886a3018d175e2eb8752855f0044157403f83aa00fa435c3111e0a0dfa433cf5f13d9218666a8a2e89eb024c038861109ea031a3ecc38913a11eb6088838f06cd1e5e10282b88f17082434646d1840e3aca352c51b0da11a8e2678ead0be5092e1d6824a8d07194463a45eb9eae2eaa0d0c1a1035204f22dec3ad1d6116b617c84428aaf28ec516896f146914260388531018d125e50b8bc313a510fe4f6894f196a276a157c013002a218213ec6610a0a09f2127c06f0bd502a613d80a914e222620fbcfa3165106ee3c58832834716dc3af413793860e644cb40a984f602a2081c2b3055e097206ac0f71c0502f636381e0816f06ec627400d801a3e9c3a380b7147a00345178a430dce192448b898d0ba622ac59d8c2b164e035405b8a43001a28bc51e88ab16762c9c61586e70c92255448b898d0ba60c9458187550ea60a7c0ba851b017a219206ac9d503e22c0c3aa875307ea0cb428d8d7b10c902f658187550ea60a7c304881b12522f3205bc00d1f4e02dc5148705180202dc00686a50d463e9c5168a290e0a25044bc8903096a187406a89cb017a26741cc8749115622c44548b03187e2b8408185870c1e17242fa8d990b5a002c36b875303ee1d52081c3990e9222ac5818dd911522b844588c3f15da18a44bc8903141e1a0c31c8bc31bea181c3958a79109204da05eca2d0e0a2d1c3a3876108120ecc2e7804d037e04fc09e80bd0c3a040c2c3860f087e03dc03a82f9088617d476981a31eb5040e4e588ab160637644588c3f0c52187408186830c2637d4322855f0e55035605b800d0d4a1a8c7d38a290e0a093c3a388a915c21d8420480d50b9216f421f84971c063f6c7c5847f01e6218206aca290e0a3e9c516899d0e8e22a45708761081222c454a88ab16060eb431586290c3a283c06a85e50a1227c46fb8ddb0d05142618883ad07f238dc4a987ad10d503562ba870515c21d8420489791206277c7ed8111193e39841fc8b2b17ca31f40a0830b01aa1e5a127c3ad095e06fc2e7804d141e04fc09e87470aea034408388b111522e345f28c3f15c2119c24d876109ba1424204856f049e3bac22143578bfa23443228c3f0abe1c920fbc1750e4e1c943b0829b1bea145c70040b7801a3e9c05b81f71bce1d1a0fbc00d1f4e1a8c1ab800d1f4e1d1c0fb80b714761c144c489511226192400686a5046622ac45888a9152a2b845a98b4b0a86155a2acc06310ce18322abc5750c5612a42ab85588bcb16342c78ee28a13173c28445598ec21fac16581cd0fb1155e4738a588a130eb40df804d027e137407a855f0ade1cac03a82e7116d02de0068fa70d4602dc1abc3570e8d10fe244849686af19242f240b7801a3e9c21f8747115622c44548a9515c21ff44b5876316ba07dc0b58949121626043248f7b1a3a16fc2ac87eb06ae065c05b8556887f00347d3874703ee05ac4c0800d1f4e22ac45888a915da2c0c0598a9515c225ac21f88a915c222ac58186490ec2226c284443f82d6252448589810c921c5c44d843e92c30a0c0f04953840607e42678ba715163e7a22ec3a708b9252e2e68e3c925b33bc78b8a72925311bc2c987eb061e0c34539491f863e0f8a16dc2db07bd24561808782921315d44ed48e596762d0467a87ea91bf005c07f48d5977e037c5bd88aa916f0eb4101825c91430cc45c6489b8de62d5414f875491130c6c4c14883894e32b23bbced30eed11ce239872f1cdd21d6198859e90d703fc1a9419d80e6080c189819c90a715d44e348458cc2141445b48418cc60c7c659482d9c6221c440ac4fd1da51eb619087ac901b1c5c255869684f3185c77441fd84f207f23dbc0111ad91e363048de08eef0f7c1ee81570d751d9610b871911e51b4628f86708d7f3bac188841f1c6e0f7435dc27b00e91a9e308853281672c0c59d86f1016620c2284c64911562cec1bc88a915c222c454a896b16b22c0c576875d11e61a5c01b85088d072c0c5768a0f128225e4481843f0c0e21d433cc51d0ea518e61fa8e708bcb22ac59d85e5092f161c2e484968bcb119c5fb800a8b7b161c2e4860f0b5611fc5d24569854e2a422accd1d109e15d40cb80b70b7e0d7c2abc08318fa209418684188a13150c21fc62b14a629e421cc609087a1d5a1bcc4770de219c2154cb3b1606237a0d6c9b517e6277a0c2c8cd0f6e214a065cae1153903165d48c0a807b27d452e89e2805b2224468400d86f200345208a43147a00f4062802d040e0c441d1813b04960f9c76d8a36805b003406286a1007a290c01689fb147a29044aa8917131a0de44ea81ad0602196c3a388ab116222a458187ab152a376c6058c290dae1bb42fe8e670bca34c406586ff0e121c1c36782691fa214dc0c981690ee5032e3fe8a0b094e032c6f187f704221874083837b0702102439c8d2d1f05031601e800d005a290435484390a120e8432d831106f210fc2f280c50412080475a889909fa163c03a85eb01de) (ReplayFast.packedGroup 6 0x2b5c1324041808201345c94133943605ac50f404180821a841d9826702360c442598cf501a203d409985bd095a119c39a8fc11f4d16f62b6856f1d1a109468544ad809a173c0208267062212cc3508107095a1372259c5cf076603e476285b10b7a14b44a542678b9e0ecc133897b01f23b140da85b1129604942968c5c84cf173c1d9804d04ce06fc721426780821a842e78107076601340da8c4f01ea099c256c49b06e71cd45f28fa684cf06a4685826702fe11f42b784dc84cf06a468581ab0d42006c2b784dd09661912020c5cf076601341b98093023606d4538897b04ce006c02042678b9e0ecc1b981b5189e03d408d804d0126310413382030ade01d21b9c5cf07660dcc0df8c4e86e7173c1d9804d01d603d40998d0702fe0dcc26f84ad1d1a049417b8ba486e705fc23e8eeb00ea0be41b94d0b9dd616b403a4373968a0994221837304612d1604a809105ee09945a284429a133bac66680749a0f04940fc822504c533d60df8cf499ff00640924cf5876633962e78c4e97ff0e641828e58976f2cec06b81e90dc62c0c3258bb7179e1a9419683f50fd61e442c188648ceb078c4c186470ce9298e4eb8c0b1381032e51f8bff14c628f430e80ca97ff18745ff4ccf809a1a84538418d831a062c1b24bff94862ffc51a46a394321a8c5174c9d993a2852665c2090d1122de00a88b69987232c5e8851d0a3e2bca447c0150022004c4474cbb8aca1c9265cc2e9115932d66878c7f0e492b2e3768aca820b376c0828b8499530c1c64f8e7f14de32a4539821f0816044c1b548f38e1223ca56bcad703aa08c2659c9e3071a273a656c38d19590f263c88bcd0ede32a40898a74854f05341e44287854e0a1a657c20707620d2a656c2ff109d23ce10f88f2995322b4539811315bd328e01c803517c9327650384751455323e74f836298f300d46354c778e8e10ce2ba88ab11521fac3fe86551b5a10cc68e49fd94262e644fe4c7582aa361a632c9bd0dce26e262ec3170b7931560328ec096a32d445164c518d423b7a4c9cfdd1d42264a626c20504bd30f61d98c8e986b080470f4c319476273c1f689f4985f0b9c0d8445f88be326a615c9cd139e2a3c4e9476d841234422f4c6510e021b6c2f441ff8cbe07fc34442f587f60bd422144c38986129c397876c8987129c10c838f0222130c5ee4c218dae1a1c7ab4c17982e1d7a4b1c9d513d2258c4d34c15982a284a2f2c5e51431307606b8c1c983f28143818a02805b1ae40168760983b348c5014c158e062842608c2d307b930165ea89a497f30a0453f4bf793e227ec4fa816b13f1169636d85a497df06f40c34be18cb609ec67086d297af2f04343852700e92f564d0816b13392f2e03283e297831a2c15a868697731ea44f4497d947a1b9c51749459d4627523b9c907128a25f43b94bb1920625044bc8772975f14c437d4bab8e0a29125d3c38b17e92e9611382649657197c73542db85b60f8a58ec063106611ea555c31908523a2a2e2c5c5069129165f7876091b736fc3ab489986161dba436c07100de1bea41bc65b062608044b043ff955622620ddc31307fe38bc1a6820901ea01d2005c68d00161a22024c049037611ea405c7630ebe102437f88408feb198473147a9975e279a219c11508651cd67968a188d6f0c1c661412f840e1a843458a6b1776120446d40c78ba6031c30e8a15121e26144fb85750c6218bc36f8a41147e28e438289111d061d7c4f28df1119e041c09745e59786269a2b3c011002a004c43642978e022842063c00d052e28e44fb85d30c9228ac3288a3f07da28cc32a86530c8e0c0450a8575129a261448783251482074438287691222279406381270ace1b5c60588c111761fe457084e91bee1d842098d890f3a1dac40580d9073e0ce22b3c3ed0bca049c2e98575130a243c48889e5074e1c14180894d0d6e281c24e87351182159c3aa86391bb21bb46694735894e20dc5d98a450d3a078c108868f04c6119c02184be8d6f312c0df83a70b9e01343228c4f172615b408d817f1d1a3f3418d8b2a8bcb15d42fe8613099e1d5c670820511821a3c4288c3c818f0c940e883a713ee268c2f28a5b018e17f462588f90bea24646f8871f0dbe3a4c0a88ce0852f2c7451589f7060228542ba8a3f07da1e0c39a87a711761fd43d486b70cb629043aa86d7052d2e7617c820515ad1ade1928f10852f233c4fb83ed060225344c2890f064a174c3aa8fcb0c7213a42b3860719a6362420982a1052e1efc35b4b8f8dd607c455741858db606125c2cddb1c49235e20288d6964715dc776440188022c8a5bdce1317612bf63148e44956712ac57e486b874221aa146c3130519249e10c8ab291af01bc493421b8caa086a2f7c08f0bdd16a62d488d696db0c7c6c547118ca21c4206ac5cb01a9074e32a81d296b30c047e74b2b8cbe3aaa594c3971b212c8e1888e3696371cf47cc4b0f862a3bda572c0951d5d2b8e22c8d3a80cb0adc0324ad787663a1a10dc70904361a6255bc70714a52a9e0578fe295231cf42c68aa494e329ac103826784ce098c17b82308277081c09d4a6f8b022f5a535c2011c591c561038bbb0d16120438a4a5b978230a2488c705081e1d8446687ab1606233c1f68ba30c12181c6ec8c0b179a1ef43f08910948b129c2ba87f9158a1e9c19e8dc70b86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xad410647b78e8235e23b2c8b1115230fc5708727007b00f451e46df8ea6290a31ace13120508de3ee8601046d185e0d58e428bdf108c00845bf80e201bc20280f51e4a1bf22c7c9a7072627a22c6c58f0b1a022a046c9e307262682045c08b0119023e1d68cb11dd62e92046c08f011a00420d2c1a5088516e629086cc82a305442fc4567837e173c61e44c99432180451244bf942a180451044339b12132452943e9947e305c52043d38b92356a167cae114d2251c2dc8cde858315dc67e42af91c22b0448642978c2e252a11fcc611006014a11ac3b1199d07de30b81f683bf1d7c1678762831f1a845ab41618afa2bfa086c62107a500ee6a889e880630a5c509401d8a5e16aa00aca6d0d0d004e085876a8023004400a801311463c2c00e87b70dbe005400980110e8e22a45348031107e0fa402988a50bde102401d4053872208d2018cf0b006200ee2df803a8063004c00a8011021a229c36f801d0f6e3c2c3a388b3166e22a43fe8ae111562d0441380531d1a345c20480310ebe1c640b088a50bde13146c08dc30a1e037c59486af0aea063c0ef8dac82c33c2c36f801d0f6e1d1c4548ae100621d7c38c8013002a004408688a7104e014c1c886af06be10ca018c013002a004436f801d0f6e3c2c3a3882700a600c43ae81610066066c1da801500260044413803108322094314808282c31b7c00e87b71e161d1c4588a951b9e10240b087bb00260054008810d114e1f7c4558aed00a600c47468d170eca085c20a8699114a1cbc32985ef098a1dbc6c08dc30a1e03646938d770b3e181c022847a82c3004c00a8011021a229c36f801d0f6e3c2c3a388a915c222c454a87df11562c0c413805300623a3468b81611b020e5c31c83e9076a0abc25f875f0336159c10b841505821a64452823f0e5e13140f58dc30f22181c5da456790421e7420c8219070912fe36f8f0b0e8e22a45708013002a004408688a7055e1ff441380310e2e1c643ae879d032e34721f4cd81003a3f120b0c6df1e161d1c4548ae111622a5400980150022209c01881611e1600743db8015002600444138031081217bc70b8219082a105c1c2879c855f3c2c00a80130022209c018816180761d8c57487190c561e72086c6df003a1edc7858747115229a457088b1152a00540098011104e014c0188161072208641c282af0e620bfc183830b06122fcc6c0883f0e32169c6e183e90ede1e7420b810d06d10fa60b082af0dbe00743db82190e8e22c454a873109521a6a157c6df003a1edc785874711522b840b0839107d229a4455801500260044413805300621fac7e38415055d0e165ae87170a861a72157c7a10a2a13a43ce416187d21b7c00e87b71e161d1c45487fd15c222c454a8839115600540098011104e014c0188e8d1a2e229440283850e6e13a40b0841f098a17bc6e1850f1b02397c31a87eb0c920abc68385670fb6129c022882b097e003467146358e620c0c182876f19ce1e7438c869882c300540088013114a0e1439d86df1e161d1c4548ae10c6a00540098011074217bc658840902c21d8c470861d15ea20aa31ac0150022004c41f801d1f5d0e1600a80110026229400e87b71e163a3468b886b1b020e143b4883e870b107c31a8384900b1b7c3a388b1152a3c2c73f85bf8e0a22da261c7330e5e2fcc3ae8fc687d31cbc36f801d0f6e3c2c3a388a915c222c454a801500260044413805309d216042bf83e90c5616dc41d43e98dbe130c7854033915229a410c839111622a5434c873106ce0d8c0cb86530d3a373c3fe87df04a604440898c7d14e600cc6bb42618afa188465e85bf089e13c201dcb490dbd00767858015002600444518013002a00447cf86df0e8e22a45708261003a13a41f4401d8d421b7c3a388a915c222c461f88ab1682004c00a8011111e1dfc310882b1bda229c01d82e7003a1c0c0d843e984c21b7c1f489770c42130e60688b687d31a8436f8747116230fc4558b41160612d400a80130022209c0298ded114e00ec17382f9003a1c7c3828acb0e562ab4393856500ea1bbc424816514f109862b386df002a004c0088747116222a454a8ae10ffa22dc27484a7104e014c0188705181a1fdc73f87610c562a5c20483e9114900ee00a8013002200ec68b826504c20e1c1d683a70766078c6c08e171b860bfc5fa438984320e2417f8111098620144b9492f8ade24ba683c01d0e0a1d3c4548ae10ebe18846f6882a9a071cdc37c8ea68caf15fc32b87ea952f044c54b869d0d361c246814c998b96354a54dc619193125ee1888bba911b1ccc1cc83388deb1cec39c80fb1c351ac61c8839b13d2269c2dec3110eb1166e2c484870b66019434640d78e9a2a6c06b43ff84fa0ffa057cb0315da15dc40887530b360a8c0b8851d179a1dd403187b11066223405786b101c60cbc2de897b0fd51ac600380b11b2502be57685770b3614743e6847508d61bd42de80e3016202bc3f586b1164516f6576859b0a3a35042de8a728a8315042784cf58c4215f461c4c95941211d45164c5d8aea3252252c219094a1c1c34e45138ea61d5c28981671d952e967ea807481471ba4051478f8f1e27a256cc20900e92b5e25084a514ad25ee6a186570de916f63e283030dea19643f544b394320c8c2cf40418b9e0102256c74715b22d3a133c3b3009a) (ReplayFast.packedGroup 6 0xfc1c3800d0df2133c0ad8ce102ca1bdc36b865b00d228fc4a68a41121e26144fb8a15018e1c144e88eeb04fe26ec14582e506c61d7c46688d1160630fc6ed87250aea2acc6be86071a910b966fb82e9162d0a2e2ba8a410e0a25342538c3906c637dc10b8c2284ff16fc4bd812f028f012c5384069807e00340ad8ce10df21bdc32d84cf0ba61b5c0a38069194624e20a3c38713f6290c3a388ab1606302c4ea86b1137e081c44e87150d162a447df8fa280d30e1c0b286d70e0a2ea40a3898913f2285c7c287471566303445588b1115201a43158aed187e2b843fe881d0e4a1c9c3b08df714ba232c1738409037a1e8c306837f10962e2424b89d30aca03646358bd8828f1c140b286d70eaa051c47a896913da1d1c56588b11152303461f8ae10e4a1c9c1458760828f1b5c3a987051bb6051c28b8e56828f1c140b286d71716051c47b8db2828f29e43a38069916222a461f8ae10e4a37dc3af8a830ec100fe0ad85d319c2059436b803f006e051c03486d719c205940ad803f006e051c00686f9099e174c37b857504fe28fc520890f130a27dc063870513a23bac17283630ebe233c46688d1158a2c0c61f8dc71596376c53c88490e4a2acc2b24363930a243c520861d0c5618a462588ad020a22ec5708a5d13ca0c441d0836285cb085c10f89bb13ca081c43b427f8aea1d2c45588b111522bb45818c3f0ffa2c5413f89fb148626345658ddb020a29e443488490816343c31681990b8619ec172440b9b5a371c25582e58d2a32ea13fc74b115215d459088ab15da2c543fe88b1152a30fc01b870515ce30346d98cc30e4a1c9c0cd82cb115a1e744238bcd0fae15941758253094e2e9c11041479216051a01fc15b19c2059436b803f121625240a3c981147628f45098a3913ea2f1c3aa875307de181c5e6874911522b84435886719a6320445640ef82aa022a01fc15b0ba633840b286d7007e01a650a89ed142e286447d89710e921c144558bd116061d4c6ed8d04807f056c67081650dae00fc47a896913ee27e44fd87490e0a22ac45888a9167a2c0c61f8a9515c21d5456587270d3a1d8414d8df515d500fe36b8ce102ca056c034800d0df2133c37b814701de29043a488ab16061d5460583e7007e2752077c6d702b6051c670816500d2003437c84cf0dee1c1413f8761119e23345988b030e921d5460583e713a200fe18883a10eb229ac1a6803f01de27cc7d1427f8dae056c0a3870519c20594034800d0df2133c37b827f05ca22ec570875f0c3a312c06389d106220e84775836394d62c641a642e5930a243c4a681651596376c6698575156509fe20887050e9222ac4588b3d17a22c0c54a80a11596376c34e8b7f15d5051e5218951131228fc4b7874917a222ac45888a9167a2bb461f8a9515c2343c34e87611bee104c45688cb094e37fa034c069028e290c4f38c25060e09fa0a3c2e512aa29044c6891713d21d2418388ab116209fc5818a95081a102c08288ad0e0e051c5e842e585ca2794183840f04fd0b963828749115622c44548765167a2c0c54a8ae1013e37d45658ddb0d3a1d8452e88f115d501a647a896913ee27e44fd87490e0a22ac45888a9167a1d945818a9515c237d43aa8acb0d3a01a43b0427f86c6201c45a874917562902114c27f002e003437c84cf02b6338436b865b0e721d1411481e10d0a08047a281d105ca1bfc36082e305ae17cc2fc87ff0c3a05ec0148747181a18dc02788a9186e378a172c9a901aa3ee43ff842507520b941bd82e7020e1d1c45888a917ca30fc3fe84a70e5a1c9c68e855f0e0a18744308a0a9353024408f842505ca0dec17383870e9e2a0445588b1186230fc393870513f602244ea499183f63e92437ce83138221bc4d449278b0e141424381f691471b5c6f548678aea2c82190c31f064121860df85cf0c89164e39787530b2619c23fac391116222a40198a9514d21ff44938bdd022a1cbc39885150a8e04843ce410d894e15f4328810c89d703e47c743e59b62233a1bfc40508850b7e16f822e86db30144d342f189d63b4216cc861035905f64338a1882c714c4032817c823326a41cc8991196e0e1c0df89bd13722fb44df8e83135a0a941f383fd1da60fec08c87370e72058c71089b282c726fc4dc816b136a133c76d89b709fa33841b6411993520e1c65b8399137a26e44df8e83135a2fb44c88319037e0a941f383fb1da60ff41788ef106fa046410882d902c60dfc63789b686ff133c18c837d04220dfc2b5862f11f21d1c13c8645114a312c39e88b10b9e075476b8aa5152a228c4da437f86321fd41bf42d987ca077416c822a854b0c642218c11054a0f72608c31918220bea5f6c41f137e3a0c4d64bb59c1226da5d3c6550fd6073434d432b87620caa4f9c505011505de5f68bf28057006c32f89f2802b00ac08c8177002a022a5d2c315062e022a594c0f5074a0d3258cc0ef01150c86190808a95833ab42a44a978e7a2a2e36785550da529b61d38b1892ef14b42d8494b940a28240b58a00923f34e46a8417d87be0a240be8074916f03c404548a785fe2e9a452cc4b1516022a451c16b1e9a2d3a447c283123d21ae38c84110ec120fe3298ce8876f0edc4fb483b8b161624045873d1057123462848279d6e3bfa0cfc19f0c89208634486870412201624780749007)) (q (ReplayFast.packedGroup 6 0x17242d885b50e7a17f43ad868c8897112c694492b8c0a2c1a0ffca3d148600545178c49148100560068a430bfa07fc32d8015146e29045e28a3c83ff07fc00a85fd14821d2426788ab040a2c0c633800a83ff28f400a85fd14821d2426788ab160630b46338a37001607fc0f18209056602a44954b179f66290200aca41002a1b5c552cc5914850056520800d002a2c5c3474015802a27542968205099d14b64df8397148100561c38aa5161e2d2410389bf14820e441cd800d16522d0c4f489a700ca0d0c29686870e6e00525a4cf1506a601940054aa59482060c5a482010412081c03a89bf0a6214b41cd800d134e2a943434b49870e17f45a4834b0e7e002c0098a3714862eb451e4b4980ca003478c868e96873bac594c387069a0d4c1888207163f27a41c889be962f2c5c3078a18962f119c2fe8e68951305745444b0595aa166433b48eb8b9a23aa57ac3111ee12b560f1898d12aa03441a983ad075e26fc78189a6958310847ef84fd0eed2ade3a38ad50e592a9e3438bc10df52a9632e80ea9527193c186c30d0f052a4639f82fd152505b60b68171026124ae4df89fb13aa07441cb892a949329244fd4a8d8566060403a4a8596b6393a538c56f0916138a531c3210e8524de07c8936949330a44ea49fd97d627a206ec3e701ba2c9a4f9c6cf0da61554283482f8c02188460b442b905e1caa214c3dd085610a400849a9812a024431949918c0230b445d8ae112092626087810b14ad25a6045834c92bb24a451e49539f16022a4a8c96f0e9222ac5818b3b17ee1b9c4a8875518162ee41f3894506222c9c0f18f7092a31d244548a6911562c0c59d8a511bb61b9c31a875518160fc4183816b164e1c1c3248955131a1a9453c87911e4e1f4c64748f38e9222a45708bf71772254c01e8749116230fc6d988a915c22a544558b031676297448b8a4314a2376c373864911e61a94393875517e63c1a2e0c5c105b617d42fc8553002117060ae8a8c844702541118b6c8a8b0fcc6eb8b42827b04f451e8a05147226044a485cb0b82041c5c980430e8e22c4454883915c21d7c0ef87630a8a065c7a684d48b8328146428a38827b254450f8a39075226e40288747037e172c25788a9027a04fc3ff89cf0ffa041c068841f054a0e5c2e083e70e6635c24a8ca391ca62812081c425002216b4113810291d70ebc47549378b3608244ae85b1069a121c5d2459b869e166c1a9493181ca0014553492789e2177248ec70b0c4a2cf22cdc73f0b362e92206c65f0819240639f8ba5090e1a3247bc60113b905560aa871e91cb18143c848c98e122ada45ac49b0f491c865cf8570897b11d42538c3b097a1c84338486f93fa2842424c99b01be2832417c8c91aa1201e6cc85b08f3315f4311810f0b811d960a083ea859b1a6c16686968e2b1d1c4548ae10ec6065c642435d86ba1faa332c6050cc91bd60b781308dd7317c3a740af8c0202ba213c62b1ced1096212842700211b1e18383911c151a5639b8cd084c322a43fe88ab0f9a15f41308d55000e36820f8cbcd014607c433b44a396ba1c5c251469387e61e643aa402f805e027233cc747160a18e230dc38d05fe1e82306c2ff071a0fd44178b068b7f192459d8b030fd62c9c19687548b7b19b46b741a99076216a00bc1a9002d168649d808a8b1718a458f4515950a1cc45f9449792f61b44535840d8cba022a205c7310d260d9a145c1e905161f121b8c6a512390dbe37581ed1a450d8e3a588ab1606181c33c8af2862f02cc6cb40af95da02bc3ee4297860a036419d428b8e5e1ccc472427f88f6168212fc82703fe03b212ec5cb0b5e0404076424f8d0617543a9422981e61d0a04cc703013107de398851483c3161c0fb40bd862a02f20bdc3111651057e2c38296820316246a940f38b120402045c0f30115054e0a9808a82b3056404540e981d2022a076c0ed011503ae075808a823f057c04540c18182022a080c58b011502fe05f808a8193032404540ab8156022a00cc0190201005e00b811e824b005c092415b936618044d8415599c22a5a025c1fb04ba097c350804a82a315dc2ff847116f903c607b861b1701033e0268a48818b03443ee40bd84020782034c9011266022a01fca4312de2d22009c15b0df2338436b84cf007e161c6f680d5124e23e403480bd018e004415d80c513a228fc4a68a41121e26144fb8a071346302c38284a7118222ec5628bb315c22bf473f869d16e21fdc21981cf0025031637c803f19c2056c49380c5011605540788af50c6e380a062c6f9099e00fc2c388f9018e004405e8ce102b6249c6f680d500d2003436b80cf19c21be4267803f0b0e23e406280c70022196c3a189910451033e0258151019e3d120a8c2f71de5033e18d82fd196e1d1c54088ab11623c8c5818b41187e1c144378a631fa636cc49880331359031e2678ac0818b1b1c0a88ed8817b1be40ad803f124e161c00684cf19c21bdc32d824f01f61a14062808b062a29ac49b83510e8a05ec1b780bd0bf1031607d858702aa0c5c4808e2b019e0dc43a240698b0e1b5c51d8a3913ea1d1c4558b0318161d544e783e7037a1bd463a8937011500fe006815b0df2338437b86d70cb600fc0348a3b147227d406380c5139d031e1c380c7137225ec4f183930b7e2682063c3910736278c2de89a080d3) (q (ReplayFast.packedGroup 6 0x29cc5828dc082c701ec4fd80dd13d20c1c5208013122e263447c81630dfa031c27e85090a5e004430e82bb03c231dc50c416380f6037405c806f056a0aac2018163075a07140d28e0d1e35069604881a70a92312c3618ba5034907167d18f5b068214143618091034b3cdc44541638562100c75d8f5b036e069206ec0b907420c445208013145e28f436b874711562cec58180dd0ea902e6520807b13f602a64ea809b80aa2e1a03dca41122e263403d86d7002628bc04d873f0e820c64189832113d23ecc4ea8505015217f42f985f907b61b5451e86ff0e920f545e888ab11620aec28b8b3b168230fc5c78c030c1a216439340a99826290204dc07b01361cf433086630d861b1408f8bcb0bf1026e03d86d71482026c1408421130e0f7204dc07b0136163405481630eee229427e85f907aa047a054c09b0b1a01ec36b8a4108463c2c28180a90daa0f3c1ec8aa50b8102a6281858d00f63c242fd86ab03ba047a04dc07b002628bc520828301522a8c37f81c51e16156c51e86490136107c4f48b11137e07fc47c85f70ae60f4405c825f83f2220204dc07b002628bc36b8a4107ba0a241fc827913aa026c78f41c5884617b2054c6c10a0617bc420407b80f60c7c331882d1c622b0421185031e1501ee054858d038a133c190811f00f620542e041dd8a0a21141448f0903fe17ca054c3fb01510716330850504fa3dcc2674193825a062c098418f875a2da20a6c5c90e722cd2094c0751d6e2cca05cc9d51efe27f4454409b94322904191809b11821d541968333109d026e59887a701130ca43a5407b9c620ffa03cc587189617cc5d284fd011d015602b8055147901662e5828480ab2c0c60583ed0eae147c03d8059004a015c02a830112921da403c80890b2218e403b8f7b0fd5022602b8a1f12920ed45818c0b07da1d5c28f805905421b5c01280550f562d041808a1310ca172c0b48b59038a0224514800d0136380a044c2a1004a1eac5818bcf0cd63f8c3f587e70b0215fc3b8407b80b2009402b805516822c0c1f68301147225244d0876918161d5c03c83991a1a2154150837480f301645818c0b05420fb43ab851f004a015404488e480b32d0418083ed067a008c634805700aa1eac5818a391292302c3ab83990a3e05cc02c8923145201e435687750f2a2f343d887e71262165406c807a80b3015c1f68b4118d228e41cc89a1071a278c180833d16061d5c2fe8949076a0c943ff8a3d01a2008c1c387ab00b2284c0df859501b21fac6728a051e9a19543298bbd17ca1dac3158cc880b337e439e87390e8203cc0fd80591e81015e02a87ab16822c0c1f68301064a0ed46058757151e376436b851f0dce015c2c880b90c0a0534634833d004629e43ba87950f621f9c498839902520e544a68a411e2228ac4dd865b031e281c2be849d1b120aba0a6c0b90f562c0c1f68a8f1bb21d5c605851f00aa181401287950fce097c0a485db0faa1dd43d881e300ae16443738b4106020c941da87eb0f0208cc3b481d112aa14b45178d5906721d24228844b01a224c4458875b1072367450540b980ae164458183ed0eae302c28f8dd900aa2d0405c8293004a05341cb8690829b02e41498b0318161b9c1f687571bb22a3c3d5814c81730ed41928b0318161b5c37383ed0eae015c2c8851f1bb201545a08301121e28847888a2b0cb6003434481e3067a05cc4324057960601540c9890f142a04143f087bd0c7229040ee83ed0eae302c3d58b4106021da405c833d0b2a036402b87eb04d20f1a0c9c1dd1606302c3738dd907da2a3c3ab87ab0526064c50c8769029b02e40b48b5904be071438987e4817300945818c0b0dce0fb43ab851f1bb22a3c02a87ab06021dd43ca80770f861f543f387eb03ea097c05c814c83270a4c0128b0318161b9c1f687570a3e376454780550f562d041808639020a1e543de87e10faa097c02b8339072e07d4002814d838a3f9a02bcb030c720fb43ab8c0b0f560c042ca80d90fd605340c9805685272c0c1f687571816147c6ec8a8f00aa1eac5a0830118d20cf41cc802302e61dd43ca87910f861ec43f389310b2a03643f5805704d2255446c42698822104c35982a680af14dc7c180570d65077658183ed0eae302c28f8dd9151e01543d58b410602174c4088605097e286447d89390eea1e543c887b10fce1da40448c69067a0e64498408996060fb43ab86051816147c02a87ab060202240ee425f87da0c041e38b59058e0a4a0eec0770fd503564a6890f14ad02262ed8583038a2d6203dcd430fd501e643e86ef145101de1508f010f01016613481dd17fa0f1202bc07d029901564c2805900aa01e403d805700ee02245d88b0318161b9c4c0409b81a20cf40f1800b0d1e196c2d4408996060fb421587570bfa302c36b87c112e225d42c380890732256400685cb1932035412f8e0281131f044b8842b12ea37b44b6898d013601ec03c807700b2015405080570112191c32d8773094e1c3c41a40898f8225c40448467091a1d2445888390f7110ae4c0809f01422634382842a8f832c0c614857506020fb43008b0318161b5c4ba8b4115da1fac3e080d9067a078c3358979001a33ec34747c186021fac5818c0b00f201dc02a87ab11ba1f043f2814d0d662d6246ec3010fd6246c46e88d88f0319ac3c0475b891a) (ReplayFast.packedGroup 6 0x324071839113c6004c2e789e713d20ebc0df88f10082276c066827913ba09f477587470c5218ac45588b111522c0c61f8ae104ea21842af856d19ae1e4c4568823020a0f0c20c8a890ec2368c00886ff13c2108442088a484eb17f42678c4704ea277a13ec56f0c22191213cc0cd01c60e4431089e8819b038c1c889e3181a27a2064c0e30722278c60789e880f306fc07c8f5d11d6100c0d58cff1df20494064401380820c4c1e1827d01c60e445dc8035013e004c4f18ba50e7e23c42408687001a277413c89e88027173c0df8ba50e821cfc1d780131dd60d0c1a2847d0a4e04fc2328bb909961a2a009c9e3174a0c4c4f4807917720a144ee8013099e13e403880cc850b00d404f88f104f101e61d781bf00f2276c5d2873f0562110c204828509022ee2142c9e90dae278c5dc87051782003447b82f284fb038c0adc39113cd01e65d287410b9a01e2071c15b0b9e09fc02089ab04fa038a13fcba50e8201e607c807881c701044d98127136226fc18989ad064a12d431089bd0aee1804071894684fb2e941898041137a26e413e801300e2184427c80cc84fb09f44da40138902004a13ec16b137d09e6033874680271cfc006868700262a9a071c09f137a26e447488cf119a214458187cd0eae1d4c56585df0bba0a8c0b38c650a261e4435b81490f5e1eec22980e304fd09d6104834a82bf05ac4dc415b8082057c0ad83af0696078c4da864918ca2d520afc04102b626ac0af89b1075e0d2c1a6820101a203d407589b90e8e22ac4588aed152a09d400689b30fba26f213ac4810cba1a1c5eb89bd19c21f744db89b3181216346d2415b808226ac0af82751dd601044de83e71752122c3aa87570dae17f40ad800d037e15bc2e786a70c8a117c26d4275808226f41f389b50e8e22ac5818c650ea9057e02083af0b9a03e42d38f5d069e26b41f382b31dd626f4183815f091226cc2d885b50afa1cf407985fd0a6214941008757130626d45da88c080730cd43ab4035806a253201bc3e5149d00d613a894d006a00e401b893504f22f9449c4037806e00d401c8747116222a454a87fd0d361cbc5ec4279929a00dc01c8ded095a250213ac93d0afa299c6f442698612226212fc09f0ffa34740898ae110ce1d8c0ef835f1a690566141827b02b2053c27d807483fb181c65f41dd8d42081c1a5873f17222e920e2c3df02a7054c03a41a78e72172c77c80f7104d06960df83a70b9e1a842b3804d189e2e7408d8a7100ea06040c18b45002215b42a78860818f0e8c3508496814302a405040b98d4225ea054cd9503f203ca050c0f91b2a080c77c409f930a1d1c4588c3f1302263404f80a1112d01ee23f85aa80f311fc2d8406d8ec21d7c0cd862900da294c6a8897480db354449e40159bea0bb2005ca4100f602e400a81a700161cf439f865b0cc628bc0368b8704fa27ec59d805513aa023c04584fd05aa16cc233867480db2904005865b145e191c0d3823300f627ec48b898d14321d1c45588a916762c0c02a837900da1b9c51e406d8eaa2abc2c983f107de2a4c0f9400b80f627ec05481a70172005413e807b001601b4101898309fa3bac0d2406d802a02e4005858d00da069c1d6827d038a3c2c7ef84fd1dd60d4c6458b1900e9002e0d380b9002a01ec0fc827d174a002c13481dc801707e413e8ba5075a2904318825f00f2100c50c80c70ae61edc00582d5008203443518b8c83bb3f346528f0a834f02e400a827d00f627ec52089bf147a058c4ea800d03fa09e436686cf09fa140c0ee8d1f03ae069c358887704ea28ba0eeceeb0b1a077213cc27d174a28f452086470e7a196c33188f9145e071478582791f462c6427e80751dd6322c0f18f1e84f322e47a3838704eb254447941fd948201ec4fd89bf147a058c4ea801501721bfc4a182690e3e3a1413c81fd0c8e196c33186c916223e8c7a389e883fb01ec05c8015148227ec4df816313aa250c134871f05ae0b7413e8ba518f613f477581fd057232940d241fd948201ec4fd89bf147a058c4ea80b9002a250c1348c7b09fa3bac38f82d705ba0b8c742800d04fa078c0fe8275145e06540d2427583c6290413a8a3c83fb3bac52080bd03fa28bc03a86490dce06f41bf8387159d09e616e8a410e7a163458d80bd03c628bc13ac6491e3d09a613e8ba50a0623e431785f70e7a13d47ad89831f5107863938cb5197107760e28f0b04ea06920e2c88b0c6217d20d3c6cd09fa3bac367827d0d1206540eb81a580ea2c640778bee832b196c665416380aa33da00ac60f002903761888e34815302a45204015802a28bc52085fd00f627ec48b8955131a28643a388ab11522cec5768b030ea61d5c52486f10de60f9c1f88bcd01ba19a4237892d0aea2a4a06eca4116fa168c2bc8ad50b2d02ee00a8a2f0bfa02ec52040b98dae02e42fe875311822cc46e440bb988e28f205cc013145e1b5c03d89fb147a02e406e89e902c602ec2fc85050d862e9479e40bb860e29042e9891712aa26342b985870b1a28640e08747115622a46238cdb16762c0c3fe86090c0e19343aa810507ce21a45398b050226347456f80bb032a18b20b1c07b13f603744f48307017229040098a2f147a1b5c48b8955131a05040b185730b0e163450c81c10e8e22ac4598c4719b62cec58186090c0e19343aa810507ce)))) (q (q (ReplayFast.packedGroup 6 0x37d439344ad8cba197c0754497812a0e9c2128b6a83d707ac1f98c5a892b07e40c7447d82ea0a12236ca33139a0e344f0445f92461d4a219cfdd15f110ae5438892884732dc4dd87d913c90ffe1008aa882431cc44548a69072200cc0fb812104bd0f9639d87391c7a03e44bb8ebc87bb09e412f438f84ea03d21b4c24301e909a639c8eb7003a01d20f0c111071e0da201ac03504d1027e01a809f03c1035604f80d480ef027c03b43db813e3412057c035013e02ba1ecc035013e26220f8c09f03e10f5601a809f11910bc604f803505e10f4601a809f16ed0c5e04f8035062d0f3e01a809f0fe9028e04f80a28797027c01a843280d7027c01a806a879300d404f8ad6806700d404f8032878f00d404f8d12878b027c01a8bb683e7027c0f9437d806a027c6544105813e04121bac09f18f10d8601a8a6e801300d4004435f813e21621a9c09f12210d3e01a892c868b027c2ac4343813e206a1a0c09f006a135204cc09f006a02620a1c035013e050a177c035013e0bba194c035013e2b42033c09f006a019a17dc09f1d950b8e04f8ec885bb00d404f8cbc85ab00d42c142d3813e3862167c09f1709079e01a809f03cd0b2601a8a8283ef00d40fb42c3813e2a6215ac09f18f90ac604f8aea855f00d467742a7806a027c6c44293813e00d46694285813e219213fc035013e11b213ec0350ed509e601a876e84eb00d45394261806a027c529425f806a027c3ce4243813e00d445641ff806a027c3d141dd806a027c3c94083806a027c04141db813e1dd20e7c09f0f29018e04f806282bf027c3c84123813e29e207ac09f1799038e04f8ce6819b00d43b340cb806a027c5ba40c9813e296205dc15f1369005e1c0801706f901e624a89f680870eb40ee401383b603ac32e820c801b1734071400b819a004c02084b5037e173c005804300e614342b780c910c218744d482fb001a09fc03c400d875e0c943a488a9001a2b841da83f90196110c05d84090ec61322065c09f006a1d244548ae11446290c51d8ec71906077c48e89051a6e098205dc74911561f345818aed01750326021850d0016173c0df80cd00260ebc19284b50bfa18643a480cb001902ee06480ba81970ed43a488a915c222ac3e68b0315da02ec06482c91b51032604f8c5d160e1d4c06488fb156a283476581670bbd032613a8b068177027c48b8a4314321b7c13c8b068087173c77580e3001606fc0668013008212d41d78749001a06ec0218a251486286451e8a2f0c022942021c035013e1d244548ae1116230fc4558b0315da31746418735162a219c02189b31446287c50d83630872398437388ad108e2f342b28ddc808700d458a8ae119061ff4310890d04be041c51680c5027100364548ae111562c0c5768043001a041c09c80d1017605f44708a0c817729a45708b1510ce02ec4f787dd13f102ee01a809f19060c1c4a38da70c420b244568105143d010e04f8b03122e28945218a19147a27ec300881115962bcc6ed8a51060e0fc42258b1c801b1ff45348cdf121a27ba005c5cf037e003413e84af019a004c02084b50e9222a45708043017600442b686450192002c64181fe819306fc00685cf008612d40208013019a12bc13e8eeb017600442b686450bfa0ebc0dd80c901a22f8c39a40c986260d4c09c85691e560f8a05dceeb0312179c005c035013e1d244548ae1116230fc4558b0315da002c4fc89fb11ea26b44f689f51cc2219c1b187a314a6212c2b284390191002e04f80350ffa29a457087ab0ba60ebc183800b19be369c2078e7d01ea2972005c09f006a0c1c5818917148628640058323147a3ccc51b8acb109e376c3a987550cae19640ba83c88087173c0df800d019a004c1d780911c86010c1d781bf0b9e09f47758293095e010425a80cb137e290c50c800b064602ec4fd8a3710c20c1c36384d709a2213c5178647154d032e04f8035075e3bac14982bb0e9222a45348ae111561eac2e980cb02460c1c66f8e7d081e29743d080f5820e2ba409c879301060b3c07a87c30fce1e0c03a81cf051e352c0c8c3c50796059c0c84123813e00d415d874911522b844588c3f13f227b44fa8c8310ce0d8c3d1884b0aca2b9c204875d19f2110a065c74911522b844a382430ec5003606680130c3a18bc3188011001a032c5218ceb13f20fe421082810fa100361d7862f0c6200442e781bf1c86010c30e84af019a004c02082850e9222ac4548b0315c2251c3af87630dfe090c1f38eeb07f21d547488123001a2ab2121c4090e9222c43ef8293088626b44f682e70d5e0d84121429388420a263e882d308850a1602089bf00163e4c51e8a371f5a22c213ac09f0e9622ac5768b8b06c609e2066c09f13d2173c4f383af0026033458383e701c6276c3a488ab16061d4c5768041135623c419289e30dda09d413cc43d1d9509d604f8035160e0fc44ed874911562c0c3a982a307ce22a43fe8ae111621f7c478890917c6219c1b1842701a2334c53c83530ec2294c0f182c281c709fc7ae40cd8b9e06fc4f383af0bfa03344ee860113b603e413f8079183216d42688860819b17f400989e70e9222c461f8041135612bc4f489db0c12181c01a809f13c623c460686290c561874430855f19ae294c064cddf14f1004e00981bf0b9e03240668f5d15363baa066c035013e) (ReplayFast.packedGroup 6 0x2cdc6538755160e0a7426f828482673ed422885af03aa1ce400b40a588063adc77581bf01f2172c60c85b509120142025ca21070e00e40e38a0d009626cc1cd83911336277407c85cb0a120f94275831101ba0acc0528430809700e40e38a0d1442012c4ee8393133602f607c80a10e823be42018524809712b401c81c7141a0e1c18880a1011e186422884950a5a07e4112834b0266092c206804b017a0bdc770413382662892256c039038e28341c38a2111fe172c4cd8747072622ac4ee8b030622023c28684ad0ea61d541f3847d053e0d2c1038967143512b650f8039038e283437386db1436092c50e445181e62c2c26441c7838e27bc2c888ff18ba152451288ab11522c0c57087fd10ce109c50f844b9bee090c08241e588ce2e320e3c039038e07945968a1a83cb00e41da8325144223fc50f86490e8e22ac59d837916061b9c6238b270eaa182414f8342838f28844d9839b0722266c2f389dc836b19242518316807300e44e440cf836a033a01cca21071a0e5c50f803913fe129c3a388b111522a545708a250b161c14606876116e21a743158655059614ba01cca21071a27741cb89b30732266c01c81e5143e2c0c59d85cb034a071c50d86e7088f19cc199875483cb22ac2a44039941a28845c38a21072e26cc1c689dd0732266c50f88ff15da2c0c02a84391bb22b2c01c89ef0246107c3a388b1115230fc54a8ae103ca1d543738a2514363034382806d034a3b3c71f41e587ce1d4401482e703ca289201cc039171108d63508207095a25ec11a433182260ad2197ca210e9222ac58188ff0e0a1d4c5e8851708f909fe0b8834283531a8432d81a8838f191c3248a1b0d4206a203bc6ff1bc501ae035899b0bda22ac0e18a1e80d72884093874b141a18243038a2111fe22ac4548aed0ffa2a0419782a10b3e071c19880d90f6a01dc427806b08a209fc6d6432f8c12181c45487fd11562d042c8859906720c0c1828a810542071c07a87b504ea111c492827f9c1e066408b426f944222ac581863915da22a447f857517be0d8c5c4815f065e1e0c22581eb8caa09e20e9c8ab16822c0c17f8693144228944548ae114d20bfc6d3861b11562c0c31c8aed0b2223fc0f5821d03a609840e38d2704fd074e47f8a21144a074c4548ae114d20bfc6d388ab160618e44588c3f0e2e14f450f8acb06be1caa0f5c8ff144228944548ae114d20bfc6d3861b11562c0c31c88b1152a0e142ce41d391522b8453482ff1b4e186c4558b030c7222c454a805515da16440f5821918c20e1413087e3038e09bc69381d304fd17b63a48a208a8f22a43fe88b1187e151c6878c7f17a10d9608a836503361aba2dec74b11522c842cec24306c603d218fc31f12c1144e6cc8a8d07c5051e1d681468357197c415419f8356067a27ac0f30b5616bc24488b700e91326079851289730b1c3fd444d974a01a2196c4f5152107263248b4f059a14ba003cb030f9a3992000c00700020c6a0e3c1c70c06180447d8122838f23fc5068607024501de50686090c0e2c0c47f87eb00ee1d520e1ca21141a037c576859f07322d042ce86090c0e23fc5df88b1152a070c5fa84b90e62111c34b87050991070e5108a0d177e22c454a80df15da23fc2cf81c3088e11346228a248387037c576859d0c12181c5818399168237640af87bb0fa6048c3e380f503860ce44d781c704e9070e5df88b3166e037c1cc8b4115da167430486070b3e0cb43f585bd039211ec0e181f489730e6406f8bf517fe0cfc181827507e603d20e1cb971be62ce20c9ca1f1682283406f8a2107321ccc19d888d07e621542bd85790e5e2c0c57688ff0e8e2b2c45888b30bda048c0af8a95166e09e40e1869b0d3212e40c983d48bdb283406f8c5d0b3d179e0df83a507f2107c15240579156015c03389c8828f081c4bd8bbb0d162e942408146895b12b478a45db81061fca170c2051ac50b7e0ef83d0845f02b41b2422d845a08bc16f82e11081093e5d9824e86370c6c23d45d587e20a4a10ac70d042a29122e0c56500c6212a2d8ceb70b6908ae0ea822a899b28fc5198a390ca21c0426644598cba11643434315862a1c8a2d4c895118206c436e8c2d151e0a6c23e4597991a1d5a2cac7e304c1093e36d88871182093a2c1c2750f9d156606c80e1071d153e019874c8a9b158c1af40b781ee02da08dc73d0b5d02de1d980b6819f046c06742ad84c60ab413243ab8756313a28ac7050a2915263a38a2085cb1c34172453f8e1609821bbc04706ed14de1898db88a5f097c3eb82208497092c247808e89bf05cc37a431b80c620ca00bc31b002d118e24684df09c615342318c8710b514b60fc8eb28a4b0ec46664513811616ba284c0f9126e2c3c07944f5890e0c82054c7410151136e56c887689af042c07144d581f610343c5807489a31cf46e280f2899f081c3508d62899703dc0c344378b9a16d2217c6630da510ae297868510ed000e00181cb8ca21c14217875f119e23345d988850d2e14fc3414003968e2f6c21b842b0dca066c12f87d703fe210c13087050d061fec00188c111862ecc5988c3f01ce1d243938359039608e411040038eaa1d4c0ba82950a221754091800309dd10ae3288705099623446d18df5058e10ac0d844cb8e0a30fc54a8727057e039a25fc705116222a461f8ae1095f)) (q (ReplayFast.packedGroup 6 0x7214ec663063d0a5e4058a9c84df13b4273838e845f198c4c5404b856a0c1402540b1816208ba134c72f0cda2e3212cccdb04af102c2e14241860a09e2106c2cb07a10756398840b03a7042419441c7882a1ad20e2c3f906260d441a683ad0419070e1418a96836f0c3c13c419388ee20c20c6c8a915c222c454a87050b16129c5b8816d8d3a19542974159894e054e12188fd0681043e2e583a50a1101ee079807b09e901ae35082e080af03cc03d84c880730a0432d8a7e803700e400d855b13521c7a00dc01b1449012e2c087ea8037287c00d81591446012c0a986e70dde1bb450d8057021e05b4035818d1da6012c50f8a2100721bfc00d89c911fe2b9c3a48b3d160e066c45888a907ea30fc54a8ae1024603d43f7819313ba105416482430e560e1410c80148327288400d89c900961d244588a95033606fc01c86ff11fe0d541d482a505a606941658ecf0d39063603581591446054c0b681bf0036287c36d8a1d0dce286c02b86ef018e28342a48a21003627244558b030eae012c693826e818f01cc03885cb1d6e0634322406b82b2288c0a9816d037e006c50f86e714361b6c50e865b00ae1bb437788ff0bfa01ac2c885cb050a19140808165018e01cc0c6c521104e38c407940c78d7627ca035c1591446054c0b681bf003600e450f804b0dfe015c08786ef141a18242a488ab11522b843fe87610ebe066c063818d1da6110c16b806b0aa21c7a063c5491446054c0ac816d0096006c4e483a9018d0636506860900721bfc45588a915c21ff43b0875f033600e450f86ef0dce286c36d8a1d0cb601ac2a8852118f505b6510801b1392287c02586db143a1b9c50d865b00ae043c37686ef11fe266c0c6816d07ce3b4c0c981b7141a2efc68688ab0e66070a0dbc591091e0a1434681e31572003a0c9c04b160e28820c6c99b1436196c01c801b139217f431e818d032621c475b80f304f63dcc1f0855515c6201a0c9c99b0096288447f8a0d10922efc42e88ab0af2064c5768b030b4618e418d418d8bfa288400d89c907ce32243ab416d9442006c4e48a1f00961b6c50e86e71436015c08786ed0dde23fc4cd818d141a21245df88ab15da2c0c5a081c302da18e42bc888d00c61d44419847b0b450636510801b13922ae432d887101e606340db848713e60c8413d81c4836f1a342d981e301a2366419d82fd07bd06360798071091e16cc4af8d9901820f7a02bc04b143e288447f89ef00ae1d220acc6d71446054e50f80390dfe006c4e4804b1442304c3a488ab116222a45818c3f15c237643aa83f5038d04ce4588a95187504b617f8da6807300e450f41178e2219442518c6119da1dfc036c19b07a100e651180390036272447f818d144a04b4455805716062d044f78841022e37640364117809605941fa87570eaa18e40b986d70dce283419f8a1b01e60cb40f1865b16de1a34681880480db063409980390036272447f812d115622c44548057160630fc5708a690ffa27bc42081d30dae1b9c50d865b0d9a1b3c14081d500d61d5c1f3806d07be0c8422c85011496004434681b704b6096412b844280db0a0413d8159002213dc572815280d723fc37680f50f66048c5a0804b003627242fe8751050a16440368e6103be18742ba81c300d6266c19b829710c20c0c13a8117093e27fa036c2610e1601b20eac28104f628840c4861b0022277427b8ae502a6017a0e9cb030eaa1d4c38281c79442012c47f875f0ec2074c25781c683a7012c303832e831b063451241c782460b245e8418d943a1b6c0018a208267006c4e48a23144a23fc096805713de190431f8132831714ac2dc416d8326070a099ca21144a04b4025855f02d61c1450d8bd10dae1b6c50e865b0d9a1b3c2a585210a0e09ec2858ed3020201d40088a0d029e074c25b89dc825b012c2f64039803604b401c8a22825b2884512840915ce287a087c40915ce288206bc4210bdd031e0e989dc8037006c50f409d887216f200dca23144a288402588ff0e9205ac5738705115622a45988a1b167a2c0c570819b013a277418880d713de18a42258a0d0036031c12589ff0b52287206bca2307f22cb406e85e70036029607f84b6813b28845128a2300961c143a488a915c205ac50d88ff19e627bc596854f136501160c6809c80370e841888cb11366012c510801b198a03741a5899b01a2078c0528f8b09b603cc0458803143615a4096804513fe11fc2d585fd14a2287a022ca210742012c022824117ce035c10888b3143a2cdc330810e825b28841d0804b0b921d3406b89ff116628740228241166e1984108810f825a041c1bd84250a021b4a052c1e31336012c51088ff0a1a02942e4810f13fe01145f388b111661f7c59b8ca7025a05b4098829b031602740ed87c8814b18641d083111962012c510845103aa075c1008a1b0e9222ac1548a1d002e1864039873904d216ac291842e80370e844d980a5009e3bac2018eb707ce14344cd813301a2043c228801b07f227bc0e389ff0ade24bc64d843a838f14342c8804b144223fc5f38045115622cc5818b370262287c6ed8b0702de0a12087c591009628842e489ff17ce01144598b37026204b40878b0702de182c53e809c8267266c2868eb70b220e840258a2111fe3ed40f181330b9227fc5f38045115622c44598b030fbe) (q (ReplayFast.packedGroup 6 0xbfc1c589a3037e02546708a3f08da359c38d801d071e09340168075175e15ac29386450aba016445a402d8ca21b5c03982f9032e0bcc660802d0bfa18042b9852c803b33846b38a3f037e28e436b85cb0aaa209c00e82f903be19fc0cb85ab0bfa0bca0efc1bf00e60be4626819703be084430e877a849b1874273860114c1025604889d10716268c0df8a39162e024c36b8423070e01c403780950df628fc1268e430b96173c02c838f140e07664878cf506a6137c27384af03b109361738255049a1c1469e872707da22444fb8ae1053a293c11840378c4215f42538036812b0e1c048807113a20e2c4d181bf162e065c0b28a39121e1b5c2118233147e02543508262812b0e1c048807113a20e2c4d181bf162e065c0b2890f012a108c119826704c7281c38284a70ec2233c46688d117662c0c61f869d1bb21c9c392821f0a99077e0df87050ec20d5c17941d98652055c4fb41978812103c2218ed313ed02464f189e901222cbc5a389e4812327944f384091382264c2118387037e02443a388ab11522c0c02a8ae10ffa275c0ec85ad08860b9c17b8b170b4a1d7c0ef846d0e1621c41e88189032e004448682318aae11fc105c4af03cb139c19641d993ca279c5dc899308460f9c76987550dae10d432d81ab071e20442558bfb162d06ae76985cb0306123c07981fb0d1902464f280910e8d060e1fd83fd104d02464f489e7138222ac5818dd911522b8402a819b084608cc0488df5002a106440987ec81231d744f389c1115601544588c3f033602441f0872b0ac20f4416588b1152a02447f083e0827f176c00a409193ca264c0488423070e173c02681bf027e2e4c0c18bb90d420cdc13181fb02fd060e211804d0b9e0e1c0df89e5030615bc5c98107027e126c26382ad00ea03dc5f2838e8123108c1c389e5030615b42e781bf012206ac74082308357108c02685cf13ca0e1c0df8091027e03441188bb9035624841c7890903c9024602680908307264c211804d0b9e06fc1c38b1703b2060c048c0911c85060e02685cf172606fc30b85cf009a06fc09f8861030608c45dc81ab12fd07662e7804d037e04fc0ec82f90f521a8453884e104c6138c03a81fb08ae03a20ecc2650d421ea2036c06d00d60764113848d0b921d244548ae1041628dc1e68d510493132423b83d28417089c3a488a915c222c454a804f0ca2082c34b849b09ba157c12482270e9222c454a86510d2e30fc45486db0e56244c4de8a4305d20ea4197406d80d60764027848d0b9201b4113874911522b844588a95187e19441058697093613742af8725049328f44dc8e83022d01b6113874911522b844838a37146226dc1e68a9d01fa3a0c31484bf075201b2113c325072e0462105c70f12b90766192848d03b209242e485b483b3123412483d30e7a03cc72a886d0d1a01ac457807100de082c0ec851303a101ae41d83d30d4220ec2e4885b049220ec2e48dbd01a206ac39f865d017e089c75b806b05560adc36b83e3099e0e042318a42899f133c41d8a3b1462273c2ad88e288c713247108248870309242fe8eb7184e01aa124c5fd146628e451f8a4114c218842644227870e06ac32e883b0b9236f40bf80bf0e7e1cdc35084630bfa133c16989930702089c1248d630dae019443f83e3170e2c0c09b875313a5133e350883b091a133c523873f081a16cc62a8bae85a71a8402682d28ab70c044fb89f50db6304c2fe83d28aab20ec2aa84768ab3047c27e430d861a0d3a2abc4d309be01d22aac6510afa18846198a06851b03fc46f828c87bf057427583df0e8213f22a8c38b1345153e30e84fc8a97145c51f45498ca2129c631453184321eb2135c2c704d514be46f83148a5b139419645258cba1d0a1cac3951345148e1968b5f0035148616a815e8a33038c34c451794661b6c51c450b8d421a3a003c6010aee001a284c6870d1a1a844574507822a048209bc325073204dc02a89a48a0b1d1c4558aed1195140e39385190e5506ce34d82cd0a5e00141ba4015802a06ca1e7c4a7079d0a9620f82a480071b6c001450180de2f8227fc5d30c65006e2fc801a89fb17d400d411f823e006a077c0ef003513e627f801a89ef185400d415782ae006a0aec15d003513d62f8801a89db13e400d44eb8c62006a273c62f0035137e309801a89a7184400d44c98c1e006a257c503003512b6282801a895713f400d447f8b1a006a23bc587003500fe01f8a3e825b0e340964215882a08521d4c3910a9d0a961d482a4874f0fbc2ea4331822a0cc2081c3a70205116e2ab8a3e82531724094445987362e521ecc0230ab1016e02d83d888a71c146f243c7804e0f1a0f9c02503e50026013800887471d1c51f40b78b9a02da05cc3a3017110a618c84288447024411140f18b9a03c2220c6a1173910c61d68d08885f172449743b18b12326217ac42105e908d61d88234832b1be40ca43e59716243a09bc13713ed0f8633e8a068787134c48743a59f0228aa1c7c44114290cfe1e189f6823304644dd433789022482197cae1095619443bf8ced0c5616dc48a83d0865b17cc00d43298bee006a18fc5fb00350c6e51d8c0d147d0bf632e845b0d190b860cb80ca85af084414e42d38b9a118a143c3e703c62bd20ebc1d7050d09ae2ca826a8567114c13c42a98ab61544322401d8a62) (ReplayFast.packedGroup 6 0x172c1d88645064201f42a5865b049a06ac0d38a5514c613fc07982a9045d01f630e85cb121e076c3e1815f00aa1f3417f82330e4e0d7c03e8415057e0dac083857d0226391c77a814b01da178c0e082b28363031c4878063108628fc04889d105fe007404a842304660e1c102828508da152c69081b109de0d7c15e86bc82cb08cc1fa860504c6059212ac5fd012a06fc0638a3f13a2243c00e809108460e1c730875f0ec2297430e840913ee099c12a855f03e2191409185cb0c120e3a12ac61d0812099c48781270466099412a42678bfa06fc28686070c063b4c50a85ad034e0ec423b8b2b0ab109961fa860514ee098e102854a84ab0d7c15881230e561e1c1bb421b818e3e9a0f8ce610ebe0b243b041658eaa324445d8ae11cc21d8400a84170bb5017658b80c7147e281c51c809113a20bfc4878095084608cc0b285610ac6086c1d286e70ea60bcc46088c3082a105c43987f9187e020c12187270fe60bb402e828f07e60a640f8833d08ce327406885cb0b61086e0638a39162e086c2b18561147e02444e882ff121e09543af8a6107d2233c46683f307ea2ecc3e6815f00c6327c41f884305aa249a12ac0c714722c5c310821b818e02444e88a3f052227dc04a801d08460e1c1028db508d90596063809113a228fc58b8095147200742118387016b0a444fb81bf121e08cc2eb854b0dce28ac10280b502ca23344688b03187e37bc3ab41659cc21d7c313862502c902d62eb829113ee1b6c37786ed05fe243c20480d70ec2256c29a88cf119a23441fa880117661f3461f815f00c61cac421835f057e0dac10d883f05aa09e427880b50bc1093617c83fb04f61e5a102c65b037e067c06b81df07f616b20efc1bf0aae06e42558ed3005a01d20dccfdf1c62004423f84eb0659067e25785011c6208c20b2c5d70dde1bb404182610fe6048c17683f50b2e1caa09cc70d0a7d031e048838d13aa32cc69c80c7074a1d1c45888a9152a2b8409c8b4a818f108c048838d13aa34e404a819f037201d406380b707c212643a340c781220e344e9819f037201d40b289d5196634e406388ed071e1d1c45588b111522c0c61f8ae1159633cc17d8e39068506e6048838d13aa34e40dc819708d906e632d8091071a27546598d39018e0f9c4768747116222a454a8ae1193e33cc0e3875f0ec2270c2048359082e21c434c869d070a097c329849b04f202ac24284fb08ca188423f419f884602441c689d51a72031c1f3801d05f2081415c819f08da09ec66389c2833f02441c689d51a72065e3a388b111522a545708f7d02730d643b040c7818e02441c68dd4818f04e404a85cb037e1d1c4548ae1116230fc4558b03084602441c689d5003a0e1c52e89c313a61d7c3b081970c3a1024322855f196630ac39588bf05ce0e9422180c71da5065e4ea8eb705f217f475b8ba312b6270c20483fb088504e6048838d13a602441c689d519660e3c4768bc90c0e18242ba8747115622a45908b0315c21d547308c830dde0da2092cae110ce320c13040f78ce219dc327829f03e5025604889930aa2274200ec095003a3e9a074cb3b1606111a04ac01d01220e344a2402d82ae223c0c3847f01d212b400d401d812200741c689d51a72024400e838d005a11b465989d50006274a016c095071e00744c9802d08460e1c37b8ce10df206e405b80f70ae2172c75b8125033e04e204ac091003a0e34476842313aa1b5c119809519c232cc0b2819713a5053e23f84fc812b025400e8091071a27542078cb3082a0d6c36b874718022f9445588b105862bb45818c3f103230ac393843d05360fda04ac091003a0e3423689d515e232ca00eca3f14722c5c04889d10716268c01686d708460e1c0df801d00220bdc04a88cd029e31b4221414f870e1b5c4e88a3f01220e2c4d181bf005a0074008842305ee02544668a39162e053c58b86d7147e0f9c3aa88c511762304032838713a202441c589a3037e00b400e801108460bdc04a88cd057628e417f83fd1da63384295852708da368c5ed835b082e187432285cb00b20e3c59087a71a42264432c832901aa050406c879e812b2c0c02a875513ee0f9c2108442803b024451f8a39162e1b5c00e83e70eaa22ec57080950dee3b4c0a7ccf313ed025658b86d7147e00741f3875511762b8415b8065012227441c589a3037e28e417f846d0df6368c5ed852b06b618744308645140e01642a4401d8846024401689d10716268c58b8a39147e02540df86d7070e16b40a78ce108da2ebc0ef88cd16063c441ef8e4f003a28520efcd0113ee24141ef414f812227440168b17147228fc04a86d7029e23343828a5d1aa227dc26f83de829f02444e8838b134606fc58180550ea627dc2fe814f07be132c727838e812b035c4fb8055119a33ca016cb17012602441c3802d13260e3465981bf13a602540928ce1000611b2092c5cb00de03dc77c8139024a03ca04ac423012200b41c689d3162e32cc47686d704660e3c04a846d19c2059469c81978e8e22ac45888a9160630fc57087551596065c3934095871e0244016838d0846274c4c981bf162e32cc47682330d5a1c0c436809500ea14343a38bad115622c44548609160630fc5708a8f0362065e730829b06bd025658b870308460e1c17c82b7157a110a016cb170122108c1c38a3913a2))))) (q (q (q (ReplayFast.packedGroup 6 0x180c609405d82ea1b9c05187310c96193c3d0805d0f7e1f8c40c881d0c16018413683f7081e064466f40d394a21b9c3a488ab16061d540ba891d00ce180c1a1874911621f7c61f88ab16760a7c17586770e5a091425d8b7a814705d433986a5053e0a12023c0471f4d017613081390a7a22fa026c57703d5011e02389c7141e285c50986e70f36351c1bc89b0808f251402680a3120628b45008a29145e1d1c4b28c0d0cf222ac45888a911662c0c02a8839152a2b8459b8dd915961d840af81cf03b6048c0cd8789104a1f24017818108320b0c1648bb100ba13042528047071a034a0c0c76102070b2c7f040a3809a083c4a2404d928a12d40268749014622ac45888a9120628b45148a2f160630fc57080550c723764565896515ce048c3af819b103e02040928418810302046fa8192809b251400e822707320db42e781bf019e159c02683ab020e03442ba8373171a126c23384dd0ada15bc008810300ea060424b40a384d21d244558b3b16c622a457088b1152a2d044b78a3b14862b343b08b510ebe19245c7896b0336150c05182e31a320f42134c74b11562bb45a08b0310fa09a459d82f7051509a6398826886f3047404d89ec84d31cbc327864d03fa09a2070c3f50c12038446d43418692039c67682cb0569038e3a388b1152a22a4570896b094622ac581887d1072129c007857f0b022d3c3998375062e090c1a080e304d61e141cc804686eb18ac38a42dd8f8a25ac581887d016601543e686210cca238407a831705ba09d422785c683df15fc2c081ee84d70fd46b98b0683df018c07a883304ea11e4135400f8e8e22c454a88a915c225ac25188ab160621f43fe8b4119b61f1421382ff060a0ad418b85c303920dd40f78397001d0b36303847111a90ade3a388ab15da15d473788a90ffa19ec25388b1152a2d04581867907321b2c085846b04ea016c07a85450599083e15b86490e8e22ac59d8b63041e15d43e242b79f0a282464a8649056e22ac1d1428b8e9a22ac145820f8e8e22ac581887d167619e41bc80f5055e336c18283c71142083a1bbc3770e8d0e063a588a90ffa2b8421385bc86ef02bc455435d865a12b4148435b8222243216cccd905b109be3288dcf04de1ae21acc48701dd0d5e62b831e806300c44ed435393b233cc4f5435193320e644e341ad8e0a06b219ec79907a10cde0d084fd02ba004208cc50f023108fe4f18a31047e26e20cbc3cd142628440be89db032e2b9a19ac25f04c209e409185ff1a810cbe1e686ea843f1b6410f42f98a9623bc51941eb907e07ac3f5426987b209a419d40319362325c0188b1085c70b8c1ae42f7804e008c0128e3b11d90bce0ae84eb09f90bb646585c085ab0f045e942218ade122c11042c183360832154c5390a762de214cca150aea0a620c9c5030551028e13082430246028c0c942bf8a3a147c5ef4221895614ca0e6c1cd0441099e2db8266857311bc1ee421f915622c44548b3b110a1f1461f8ae10dc6087a15bcb3b15da1fac43a8ab08567158c28f872c8563192425e42ad82ae01d2155c4eb00210aa62e0872a853b18ac08a86ae8537081c35442999cbe268a10fcbdb1b461c0c687819b043d0a4623f8558851f1f8407a40d381a60424095424186060902135c1e9041d099e3e2804a84cb198427d86cc84c7188414b80f284ab148c3be832c84972b9c10d422f923e275210fc26b1541086e4708a3c83cb335458441c389f20792054c0f9015106ae2288074835324cc2d083508153122421b40178e7203cc0548225002d02264398b310f4e022433940e5833639d2058c0b101c90686257832c82cb2e9476e808a82971cfc331866112d1031e3a08edd01e502d610389010495025630082c08123015474d401d818e00745204059835201aa00ec0c71f4e031c00e846d147e28e404a842300b202441c3806b071e1a84220804d13a2243c4c88575037e173c5388557189e390c03a81a103020d4c1ef89f6803b00740a5821a803b031c7d380b500b2031c00e80950122108c350865b16ae0e3c3338a3f147212d44e8890f070e1c1414889f702ca06aa0d8c4ab18f506ae527820482cb0bfc46788cd17662c0c6ec863915961d5c07a815f066a1eec0b285b70e5e0abc10e869e82cb21446d740b5818e02d47d3814b80b202542e780c7147e28e44e8890f003a0244211838703520e3c2ba860106a608144fb40b580b202542e78423009a0e1c0df8e430126031c51f8a3913a20074048814b0dce28ac3508c410e0a157c05a414b818e28fc60d8a3880fb1cfc330811f07c5017664f805d0ca609e202ecc9f0d321a5c10f83c880b3031c51c8b170e0a01742fe8095037e2c5c0638a3f140e28e404889d105fe243c00e8423070e086c03e83f31bb21bbc64888c1117629dc14c87f9158a2b842af81f1067a1d7c3b08a5d0c3a0d6c4fb86450b9601641c787a70c02036424f820504fa1964236407d8bfa02540df8b17018e28fc04889d105fe243c00e842304660e1c12a88cf119a23444008055187e27dc03e82650e4a1cac2a586ed05ce0d7c32d8205049a105415f860106d6285408385cb076206ac0d38ef50886298c07681c301ad01f60638a3f13a22c5c12a88cd00aa27dc4688c3f110a233c40085fd012a06fc00e809108460e1c2af85610ac605940d88601142a) (ReplayFast.packedGroup 6 0x38c0c584a70c3a01da08bc2330e9222ac5818dd911522b844588c3f16821c1457380e505fe071c3068ac703e21bb45658c1307b61c92072c8a915c21c143af819b000608cc4558b031bb222c454a8c3f15da0ed406f811d162a033c3f7881f002a106431481810872064a06fc8a915c21c143af819b0c3a10244588a9508ee132407183d31406218c165818c819f37645658639024503360078001019a23b44ea837913861d2469c8ae700ce22ac45888a9167a1024209841116062a5457087fd0c5239fc22589c708ee13241e989c5094e2dc43fb869d0caa041c02d82110a520dea066c001019a1d2445588a9168201545348ac9135a033c63989d704323f1c01982e112e503361198001019e31cc3a480cd04d622ac45888a916062d0402a8c3f15c229a46ec8ac913f613a43d080450e0a398409f8502819f0d54066c749115622c44548b031682015461f8a9515c2376456489fb0b161c145738b3d0c560f446fa82cb0d321a7439884a704d6064a022c7051cc207c2000c9cf0002089c3a489b902c6003c45588b111520ed45768a9515c229a43fe804513420b0451e811709d228c406681910e323542066c9e3147a13a420f8319076a273c14b8a131ef62f0c72f85fd009202bc23f887110820a0c1fe8154815f0bcc105801080930ed415d803907a2310a022c9cf0002089c3a488a915c222c454a8163076a22ac00789b9121606fc0228a131ef602bc51e8117058628c44f1865b054a0ff41fd8ce1033e077a022c9cf044e1d2445487fd15c222ac00789b9121600bc55d857d008a278c17f8fc70fd6039409040458b9606fc152818304c628f2017c5cb037e11dc264818304ba0a943a28b2a8003273c000801d071a0e644d0802f034a28143a388ab116222a402a8a9515c21ff44fa8a3d09d21f6c073802d146100be4e780010732268400e890b008e1d1c51485910b9622ac45888a9078a015454a8ae10ffa28c44fa8319083e28f4107813d08ee033c071861d02350006119890b139e003c3a58667115622c445488b315da2c0c02a8a9515c21ff459b89f5040a26841a4811d01be02bc31c8a3d00023dec5e184e906c62c342fe8045005e129c15b402f88f6012441981310f9600ba022c44509522494707861d020e0a44112845c8003273c485874b115628f45818639134222a45348ae111622a545a0800f0cce278c17f81c70c360a8400082cd03ba0da2000c74b11562d0445388a915c229a430d81c705fe2c0c31c80df11662cdc4588a95008a2d7438b854300021cbc2bd85790d3e08742c181f480031d2c4558b030c72037c576885f0b3e1fac30380010199077638b84a3193e1cbc329838b0c0e217a022c1dd04be1f243c4804514f50d261a48a3c80b3172402c4349840a26843a588a90ffa2b844588a95139e22ac02a800f09d20a5c1ad81910e321baa14bc9f508ee13241e982f3140a3d341ba83491462082c06b801101c60aec30e888307a234ba102ca3d139e1d2c455805513ea003c4858297023a02bc1ca89e305fe00b45188f7b113d00b61d981bf040a1be4670855707fa00b21cac297024e273c3a588ab00aa27d44548ae111622a5441c800f046606947bd8a0509d23d341ba8e0f02a6041c38c8afb08b90a5e09389cf0e9622ac02a88a90ffa29a457088b1152a20e400782330b960164502813d13c6071c30d84e91e9a054a09eca0513ea0d5420f813d0c3a18a43ed80e708ee038c518411b899211dc54e82970ebe082c08d86ff17f200421c7c62b08261d8a1c5c1cf02be1f540fa8bff04f10a861f98755054210ca0b1c9f502c626e20f8c12306be07c43954379803a27044e78dd11385062e32d841f063229fc13d82ad0dee13dc24784ab031614ca156c2ad00bd0dce287839513a10cf643d832709b105fe32e852309fa05fc2a984251cb50c8604d89fa81b70fc406d4303920e278450189b7079e1d3217bca850ebd0bbe2bb860106c61d2c75f8ab311560e9c58040098aea19445768885113e2c345e186b906060c1428d844900110bae58188850ea61ae42fe852c856f2e9c15b42dd9412367c5b98a3484e73b4c03a827308510b0e3a588a90ffa2b8421388ab160618e45a081c7195a15142de40af95da18045e180ae85830bfc29840e799da1dfc16080e685171e64121411b8cc2046a142c41f180d09b61778d3f048509a63bf877b119a0b14543400f801e272c13480468447198c1114269945228bc4b28a2d0e9222a4570875f0c3a000c5138ae7081222ac02a89f1149e11dc071c4c9048a0cdc25684ab0502038a122c47709920cb208dc0ed023507a62dd8b9a801f011c2c88245128a1d244558b3b16c607a40078a3c83d319243a488ab160621f459d86e714a216fc59387550d4a07a40ba852108f9003e2c8800e81c70c843f4400f8e9222ac59d8b630c92038c1358733001d038e0b58749115602cc581887d01c5083e32484a316762d8c10742678de61d5414f8672803f1d244548ae111622a54455801f07e224aa00fcb0310f2192425180b3062e0a4c00f424593a619243a488a915c2290c4588a9512d622ac4898a3b12de2d4c5738b3d0336099a0f7cb271479038e32480e303de003a107c6490afa1fac18282dc83230cf447041398e660c3c21382b503fe09845b2884304fa13cc22a40618dda)) (q (ReplayFast.packedGroup 6 0x28ec1aa800701ce28d200ac00113a600944d2839914761d244fc823311522b844588c3f001e25bc5218b3d0ec22974435819b0b1600d41218a090fda211c02c8015142e14142b2402580720ed40008a3b13a60094113874911522b844588a95001e26f4489896f14862cf43b0819b0c42162c01980e7008e279a01cc0011e8a009601c8025000228ec4e9891312de290c02f801d13ce1d245738b3d05fe22c40cd84150c52188454a825f005a39fc64f8279146a1604234405f8002290c01c80251476069450487471aae0dd44548cf5007e2bf4023c007146900e60008a2d12de00e450481330e8d00e60008a3b008e274c0078025003a25bc5218005145a0ecc05b874714860ed4454821f15c228d45278038804b0004521800113f2009451d8049003a3094573404984660d540d28035141100960008a2d0c92274c180896f1486336c002c747116222a454a8ae103462d42000c025000a00044a289d5000627340248d39003a1d1c6068e21115218ac3148ae1000e1d82024c025128a00044ea8003139a00144e1805f023206fc0248e2100ed01fe16785df029209d203bc5cb128a196c4ea8477099201dc10589c50d521c846388452809323b402489c680ef11dc2648d8480bf23b400e8355046600d44e281a500b20d44024c8530e8e2acc60688ab115218ac5818ae1089500d63a388a906ea2b84435818c804b0004002801d06aa089c1cb8399006a00940248917134e15f402f8a2f0e8e069445588b11152101c5058aed16062a543fe84a71ca62f646ec866515762e9c311810703661174536865304221a7437f87091a060cd40d3811c80bf1924373808911821d5419383330dc1012601a8e21000100ee4448228802b3f9400a872a806b00141cc8227003a009401a89a7007600b40d28406807700d40028001145e192437380e9170d00e62648477015e082c555814d04e500d6002801d004a0e64113800106aa0e1c001816b006a1d1c38288a901ca2bda01ac41f008e267451384770992038c0df80af0c3a0bd45558453055a0534500402586420014000801d0e0a0094606862b0c521d1c1138355115622c44548055026e2a5457081a50ec227ac08183d0804b026c7c64005800a1d244548ae1045e001400089d515ce34e459e819b0e9222a43fe8a6915c222c454a8003139a23b4066800f0c5239fc00389c1038e327c130825f04fa00d42c0811304b1001e32d88a915c210241da8355063201241e884bf0dae001a011c4ad19b9001e0cf8c7b002212ac0ae805e800b03341da800f0cce00043a488ab116222a45818b410f9a2a545708a690ffa376401c80610cca018c003802301ea057c03b883d0afa39fc12081eb08d21fac03f809f000a07dc01d4005800a008c0af824103b61ec40e787d50246207c4d581f502420e2c089802516c1027e002802302be09040ed87b1039e1f54091881f076a199c11981f502420e2c19d811d015a2f6401289d905a62652012c0b114ea1072011c023004a2d844784077807203340008063000e1d244558b030cca01846ec88a914d2048c1ea807713d226fc08a878e80ef00043a488ab019a01dc0074007801e0ed4031874911562c0c33280611bb222a43fe88b1152a30fc3e683550632107c48b857d024603d40af881f0fc220f404f89bf000e39fc6e7824104f211a4138807f0836045c30f826105d2085c1684117922e394c55d80df84c20ba40c9407f8afa01fc31181451b41001e37f892907aa210432d862314fe394c003827b1416286475b85c900f5027e3a488ab160619946ec8061001e245c0e787d502be048c2be88a90ffa22c454a8b410cce08cc03b8e7f048207ac00281f507160cec4d380ad034a2f6450540778dfe24a41ea865b0c46394c0038a0b00b20472031cb250e9100e60008749115229a406683b5022e037c4df8917007227a43c782ff006604540658fc68073037c48b8117137e00043a488ab1606376445487fd11622a5461f8aed019a003c3338319083e01dc50c83230c722b2c06780f500c6057c41980391b9e39fc120827907b2349c2598d7108f61d446e3867b0332027a01cc6ff12520f5442080390cb6062453f801104f608c206fc11700021d244548ae111622a544558b4116060334007866700061c14573875f0812187406f835505fe2b1c0988033023504c623b84c901c60f4c18140df8e0a000c4588a9511562d0458183b50cce037c08d83c311522b84382875f033622c454a813104d61cc418284e91cfe1462098c8a915c21c143af819b11562c0c6ec88b1152a30fc04081230dda13a425f83d081031c143af819b103e10641658fe10101046e6ec89b111d218e45658e7f0241037e4548ae10e0a1d7c0cd861d08121ff44588a95005e11dc26480df01c60f4c4838a03133e218c2748e7f09ae1fda08bc0010e9222ac5818dd911521ff453488b1152a2d04066800f0cce08cc08b891702361d144f4860d026228645658cad0ca60482098c9e9076a11dc2648b2b07a609745058963134e220c129819b0195046e000800f019a045c48b82330e9222ac5818dd911622a545a08aed1152199c18c841f00ee2864565811b1cfe10e4090c1cf02be1f54120884f0caa0f640fa833a82371bfc4948841007200b423f80af0bfa179203bc41f08ee13241e984071416) (q (ReplayFast.packedGroup 6 0x28bc3108965167900be0168a2f14520004264847700063034513861d048a12b425589531d7100b6000802d0e9222ac59d8b03147a1b9c59382870ea900b63a488ab16761924581826716c622a457088b1152a2fdc0b5896b005a1cd47bd878d070100b6000874911562cec5b1801f016622a457086491606099c4588a95004a248c36b84a312d622cc59b83a1062211dc2648135041600bc1b6838f062e0fc4583817302de04ac083810b06f61a540168c7b0956023a017c409084a1d8c30e81a0805b084404b8b9b03820ad2014c009102209fc3ee40258e9222ac59d86491606099c4548c130eaa20c41f8847d08de03d42c9830c803b000410181f91d6e06aa00cc16907050026192800180be00040128a3913a228fc520802f13460dcc4dd8029142a15d40048a0719ea129c00c89f7005a145c5198b99067a1e9200ccab30e0a0c0402a8aff10ae21ec46686530caa1fdc6fb805a8013000401789a313a200941b989bb0052285451c8a410e0a017c333801d06aa12d401b89f700120064310803a806f15d45598705121e28fc180805514b6215c4668607084e1d8422582a7118206bc4288d1b19e22c32017c0011482017c012801d147228fc0df802f140e01dc4dd81d1006e0a941f38ed30072145c5198d150ea901de000802f140e129c51c812714821c14012801d06aa27444878a3f046600a41cf8a151012203c2ba80cf156630e446088bb0c562ecc5708e3f010500be0df800114722904382805f004a007451f85cf034a26ec0e882a5005e0f9c7698a15105e15bc0008a3914821c1402f8025147e134c02586450a2e28cc30e8c9104721dea02fc0011f4d011e1fd88bc804b00045208a3913a2243c51f8fa70e0a009450a8575008e27dc02f8a4f1322188430088cd14660bdc1f487cd0cb61b5c37686ef07ea177401d80f509ca279441e8c7b05fe14d441f84f080bf00044e88a391482009450a804713ee15d43828fa7147e017c50384a7093a30e431580770a2e28cc5cc80850b8a21ec1e88885097101de5038a39142a15d461c862b093a129c382890f147e00b44dd803900da279417f8219042a1a74130887b1606033a01cc4d300ed00b65038a39142a15d461c861d147e00b401c85d10aae01dc156807513ca06f40ec8efc80ef196c37b84ab033e06e202fc00113a228e45208025142a011c3828fa7147e12d403b8517146602144f2800900be26ec2c5875f0ec2039c31583d117660ba444a82f8810b19442ba890f147e0bfc070889f1a3633f455f88cd1182181c315862904da376407a4009800228cc51f8517096a28542ba8a390e0a199c4e8890f13ca06944d180091566215c44988cd05321d841e88df5058e1ca426687fb07ea0fcc443885105d901de25a800113a228e45208025142a011c4fb85750e0a3e9c4878a3f003226ec025806d13ca0bfc10c821501c22fc45228655082e01dc44a88c1119e36dc067858b01bd01de4008bb312e60cc434e406d9da60ab413d82848097134c025405f800228e44dd89d11482009450a804713ee1c147d38667121e28fc46788cd10a21fe45d98b031b9e39fc6ec863915960f640af87bb048211ec19c8b0d07ce268c0df82a4803300b401c855700963b4c03a81bd02ae061c44780c30032030416d80ae80971bdc1104047921e28fc180805507da23341c78df70b16112c46087f91a360ce4329865501b2035201dca3f0c0229043af83e9119a0f9c3e68765096d00960008a4114721c147d389d1147e011c01489bb005e009428b8a3300da19445038b7119ea021443d84770c3a0baa012c0011346011c5208a390e0a27440128a07071233d404289e508ee187420f80e2804b00044d180471f4e290451c89d10492293c31088cf119a2004581802505822792012c0011f4e12342e4865b148228e4382841f004a17f41e985b501e63664249402f800228e44dd870513a2243c51f802f149e15f431088cf119a2ecc58187cd110a37643328037140e00ec28b8a33113e0c141374037949e233c5d98705094e00dc34e81070422086426289e48077196c078848d19c214243698a8b0d1a139406b85e30282124c12d40298002011c7d38a4114721c144e88a3f00b2281c0148cf508ee1324042861d065a13f427281571b3217a42d98a33091e00e403a402994821c1401489e50e8a0bfc01d8a330ca215540b084c91656097201dc5cb094e1c140168039149e00dc75b88cf020e0ec45d98ef501da1a740fd82d68053172c3828a3f083e00ec51985551732060c5d98029112a30ba01dc41f06320ecc32d8039034e00ea023ca4114721c147d389d1147e07444fb823300b201540488a0710f623342538b71071e37dc2c5816c80731be41264025800228fc1f4875307ce1b5c2848284802b1ff457089a1043615f4310879906b62c8416f400f93420d6c4f14007843222ac45480330fd629a4383850706cd000601c8001002a26f451d89d3004a26941cc874911522b844588a95001e244c4b78a43167a1d840cd804713ce293c2c58006808f29a4570839905fe0864261838503a625ca01cc0011e8a00560008025134a005451d89d307321d2445487fd14d22b844588a951156003c489896f148600fc59e8a4f0b16066c00389e7022204b464f8c930816012a003ca43076a22a457088b1152a) (ReplayFast.packedGroup 6 0x139c15540b5937e0e6c4d340b393b60e4c4cc40b1932e0e4c4eb40ad90f206d2049c8ab16062bb4049802590220f9c012400f801e28f2045c001186a1a1c34684d10eda3adc2d985ab0116135427d8641118d02ae004874911562bb4583827f0b45027e004892319aa305460f8473013d02a63518956812723ec04940a795ba18d204fc47501ed027607f8430813714bc00040939432024c4f64097800211fc0fc87b68127019c509407580023adc054807480ff07b41a140638e9a22ac45480630fd501de00089ed0c02204473d8b8880c729a43fe825680a70a2c07a404d96260002010c001091a03e42e68dbd0b6a03cc26880650629001e4858377142500160038a43000a018c51d40058002001c52189f9000a25bc51d80210e922cf457388b1115218742048c25081e10443ef8a9515c20e847c28b21079639fc40b804d146a00e40168eeb09b621dc50481bd02f60dfc0f18035134a0b9c653404d8e9222ac442865105aa11a2016c00100963bac26d887701ba137c0bc8201029d00860038a3b14860014124874f11622b9c54a8c2500b60b72003c0050042245c4fd802d147a1d24455806115da2c0c3e68ddb00a61ab40038a190c0215dc08288110f1a20f41f3815f004a27a4183883f149a013432a814900fe1504591400780a628f43a48917006e26fc02d89e9060e15f4003405b80020c441d08cb10076136a029ca3d0e9222ac4428b031e6628dc4ae87530eaa1fec3418651077a1764526402d804227ec48b8005147a1d2445588b111522c0c54a8a690ffa376c01689e9060e014c50c878d15960414091836500af0f541be405384921d140118406805b00040108a3d13f61d244558b031bb622a43fe88b1122e00140168a190f1a2b2c082812310d2014c25a84a71b8e19ec20381990cb600e41ea862d1dd60aa409d86a91705014e0108005005a286451e89fb0e9222ac581878d122e376c565815f06461eec4588c3f15da014c01c8f3312ba1c942a382ec80a700043338eeb09b621dc06e820101a22c64259844508f500b6000824900ee101c01c84da804300b401080530e9222a402d8ae1081e092a029c021005a0014029874911562bb45a6806705de284a029c00107420c4465884db065e00ee000848f00e6196c37b808109a204a2010c02d000a008401d8039079a026c1f38749150222a45d084348073134c0388038807700040168021000a1d1401d8053075a081c775809b0126137c5f4889d06561edc04b8ba480a71d2445588a915da2c0c5708a69169a015c1c788670896278c02989b88137001401680210e8a00ec04d8749032e22ac45888a915da2c0c54a8b4d06c6022204dc0010086084c11f840f00062782049c001000a01d41048eeb005a00843a2803b0cb633840ca8d110e9222a4570831d0c3a026c3548fbf09222fa463d82fd01260d5a04dc00100ea0824688865b001612045d28fa90e86237c23f403b8492008c1e68749116222a454a8ae107ae29741a98b7313c10086000802d000a0e84010803b00e201bc20284df02f6037444d871d16321d2423f88a915c202460488097895a148a048c54f153900ee0008005005a008426d850d09a600ec3a488ab116222a45768b03152a2d3404480398cb600e4255809119c231ea048c09309ce029c194408995c20f341eb886f01fa376c3c68867052500ee2698021009615bc1e6803b0dae149c59f80010652218407f8dfb01b900ee000856f0916012c2698021186a14cc276808515de000405583cd153a03f430e841310c21d2c45588b115da2c0c54a8b4d007603741f38629011226e45188dcf06810226547844b142100ee23f803a810b0004103850a804300042c88249021e11dc264807709b61d24286848f115622cc2d98b03166e103401080810dae1d4c3aa83ef08f90206000882105361a3203bc001099211dc0de840501f6061c2d9831506b1008e00084c908ee196c49d820b089a12c4011405f800200e426d405b91e2019c4f1405782fa10fa02ac4ad01dd00ee07f84fc807301cc32d8ce109563ad201bc001075a081c2cd80fb19c202d2016c0050e9222a4570802d1ede1ff44f6842711562c0c576843906c622c454a8c3f11ea27d4573801f0b7a048c7308080805b22a457084e90ffa22c454a802d149e27d2016c24913d6129c1ba89f50e0a2b9c129820d0d39009600080c501b9007e3828e5c80332a4c3248a95101a0c3c213837110d60d0415c8138800b006451687491152290c570864911622a5425189f910d60e3c12f891312de39fc0028cdb152606da00cc02d003228bc4f889df081e2b9c5144019801200b400c891713f627a432483070e9222ac4548b3b16061fac534826703d208741b087cf1d3e07ba00cc01f005a19243a488ab116222a459d8aed16061eac54a8ae116c6099c4b584a3004a0e3c18b83f10f1a1d5c00c89da804b275c7b789ed053a027200fc0250e9222ac59d8b63003e2fda012c00108ee132409a802d0e8a19243a488ab116222a44598b3b16061eac0598a9515c22cdc5b1826712d6128c5fb8025124624ec017838f062e097c1f887d70eae05cc0b4816f070626544ec84a708b21a6c0e481cd1ac900be00085c900ad00b60168a2f13e2240c0178a0f0e9615d445588a915662c0c570838f089628a2017c02d005e)))) (q (q (ReplayFast.packedGroup 6 0x1043a388ab11622cec5768b03152a00d400b8a2f14522b2c00f8bc90ea60bec0b88e410359007e0048001000a169c00c85e70082182400b89df00161d1c4548ae1145e28a473088ab16062b2c4da839114022cec01a8a6911622a5461f83b5008a37ac00f8342808b1bbc28a84a5082e2ec200bc001003200142f3800b0b4e01043a388ab167600d400b8080806b029c4854017802e182401a4017988e005a01ac00915da2cec2398475000a0ed401a86e71bd6348c03f80f6806b2bb459d8473137200d44f18475167608643248ad31736239c25081e6808323ec50c8a0f007a284c4ed874914a21b9c45588b111522cec58187ab187e2b8453487550012398402e4017806a005a00cc0190e8e22c454a800100820362012caed160600a200cc001008200142d3811d024e0064003801b8c0215dc00283b50e8e311c5be88ab120628042388aed160600a43778e4e803300040048041000a169c08e8233076a1d1c45588b116762bb45818c3f003202a4491845f16ce18d430486070686027c14f8e5d183a28a200cc001008200142d3874711521ff457088b1152a20e461f88ab16062bb459d81bf023a08cc093808116c615d406a8b210872109c73784a70cf6041c00c8bb9038e054c00f80448033000435f84d300020fe424b8a6d0e7202ba00bcb0718260a8c00283b50de211d4055400d800237ac4148b54800b0004012800d000a005c0328051070e006444d801b1956030405a8747115622a45768b0315c22d346ed878d1596019c02b803901fa162c149406593620e6c4cc4057800211fc26d8eeb00de137c06e871d01222c62028c005132e0e6c4d6403d84a226c201ac9e3072226e2012c001002e00940058005018a2c7c19f8127001a00d43a38391115622a44ed88f113c627645818ae115fa0dd42254025804a290c00c803b07460c6c45888a90c422a54570803900920b72012c0190076003400b803d122e27ec4df8a19147a1d1c45588b111522bb45818a95020a0144012803880a3245c4948a371b9e39fc328834e807b000400c803b001a02241888005070e00f43a388ab11522bb45818ae1169a01240338076809315bc01c84d3153a1874430403d803200ec00680890ade049c4858a1306ee1d1c01c84d311520f344308ae10fe100ee000831109b601bc3ac401b93420e6c4dc4019801a005c0028bf70e6a1d1c1f28575115622c44548b3b15da2c0c41c8a950ffa006452189bf145e28f43c682b1164e19246bf86e704762b0c1768ab680331d1c45487fd15c222c454a88ab167615d400c8b030f1a020a006c001002e00141c3800d016a013c0608cab062232c400d84db005e1d1c45588b111522c0c4428c3f152a2b840008619091e143400283870d5200ec53583b7079a03f454e80f307ae104c20885b31bb610346108deb1a1e0fc41dc87fb0ee500be00086190b9215bc217802f0202326c100843b15e9006e00b8005001a02d40608bd5073602ea006c017000a0e1c0068051000206fc043400d8002008400688d7080601d200bc233000a005c02480930036163c0598747115622c44548b03187e2b8418e803d0f1a21ac0468cf30e0a007c56588f10ec2048c1af82c90e5500f605880048037049c00280170092027400d82330e8e22ac45888a915da2c0c54a8a690ffa2d3401a89fb13d20c8c50c8a0b147a10e433d8e6f020a376c091811500ad00d63a388b1152a22a457087fd00ca20e4435803d06a633cc01a403d940a00f47bd8717084e0562032c9f513ae27ac382834680370004103838700161a8402180c311361edc059814707ce3bac32e8f15091602fc06880850dae149c032823700350276024801704662fdc39a809d0127033452140819296282a024c01704660014024858f019e016401b83cd0e8e0edc45888a9152a2b841eb8a5d006a0d4a024c0bd0001005e0008233000a0e1c1aa8311002e081c040809313f2290c51d803f006a01242048a090cde396c05c40938002020400b813b1dd60f9c044848b11460212044c50d0e8e22ac45888a901262bb45818a9500722d342038089076d0206000801702763bac20283e70da20d54119805900b6103424780810dae101c6f589f9141200d451d401784662fdc00b87350e8e22ac45888a916762b843fe8b630aea02745218019945a192400c409d801215d43a388b1152a22ac5818aed167622a421c8083145e28f4593864903fa099c54981f281072cec5b18ae11606219c1c7844b015a28a2029c001041612bc26f84d3013a0c7a00bc001000a0c441c380171962023c03981290e8e22c454a80d900020c440478005070e32c400b807302522fdc041874711562cec5b188a90ffa22c454a8b030a1a0db40518407145e282c51e80a11876376c384870701b6014a051c0010622023c00283871962005c03981290e8e22ac59d8b6311522b844588a95160616444a580df079a33647ab8f650bd62d9c6a880a281bf000445487fd000a0e1c00b87db01430004188808f0c3212ac12a40838002002418883550466049c02080a1073a1cd43a3880f115622c44548b3b10722a5404180d481b325bc13b8b5081ab28bc50582b11479020e5708867071e21ac04140cf97720e4c1b640cd984a00fa062c15b1379030e4f38393134903064de839b1349006600c8cda816f) (ReplayFast.packedGroup 6 0x3c4f3800b1eea28d2007c00d0006290c003800500ca003c027807100b6029c51a802f021a2822007c003001a00140328a43001e002c5328e94801f11dc002805100e2009c00e8637104d000e001800d000a0e1c003803100ca0174655841f096e0a140088919085a075a001c74911522b840068007000a00d4001800f004a03f454e84090c3a1d1401886210082055c00f809b08fe149408f401f8992007a012c00f0e9222c454a8c3f115622145818005076a245c7998a37147a2574609875511a61fec3418e5d02ea0b14288828e801f000c3a488a90ffa22c454a800d000e001401a800f122e269c4f48a3d0e8a2dbc08885730066018c2e18adf0f321cc4184830b09520ad406487090d31003e002800d000600d43a28b6f00661d2445487fd000e003c03088ab16062bb41da8065001600945a688111c9e0a8c014403388fe020c032822c804b1d244548ae1142623ec4ed8a9f123a2b9c730841704be26c44ed800713321d244548a6911622a544a78b11193e1a7432982790212102a001c0030b220052001c74911521ff44588c3f11562214581800d000e00940018033122e269c2038f33146e28f44ae8c130ff61c9c34182491cba181415e879905e100ce01280030e9222a4570800d000a2a741e6861d1aa2009e23b803100e2028404980a7096e006c05f84f709da0cb2012c00d000a019400840038006284a00fc477018e2cac32e8290803b01cc00f806e802b00140188007014a0282005c00500ca002c008c005002e00c4003809300a2107c25b822b12320dea005c745001500360068a2d0c92290c0088a17122600141da8a3b063625bc01f874715b6066c45588b11152150c54a8ae1169625ac17183d08023003400880cd148500460068005145a25bc3248011137a007458889e6802300c423b84c9002a0bcc056809d023e078c0e1845b002e004200ac03505b602dc27e400d800a00540068007003a32ac3a688b1152a0b643a688ab16762d8c5818cd9124600141da8c131bd6099c35281750011005600a800706da001400683b5003a32ac5dc8749115622a459d8a690ffa2d8c007835b0f3226fc01982190196078200ac00d0e8e22ac5768b03004a1cd421c857516762d8c00283b5002a26fc517897d1afe07f40048754802b00943a38005002e00c44548ae1002a17f4057847f10e2223c20484f50ec21bfc5514025801a001423b8035006200743a280c7018215a403e401d80620a142b48092802b1cd43a388ab16062bb421c8b3b16c600141da875317920afc03a400d801a001408e801519b2248c00283b50e8e37ac4558b3b160622145b1845f0c12181c00e4015800a005c003800d023a004c01a8015012e02bc05b855700a6035c02340158e8e22ac5818601002a1d4a00ec00904ce0a545178a2719aa1fea00bc4210502028a00ac5770c0200141da874717922df445582a3004e1474012400d800e004c0028031018a00d400a80ad011a022405d801d016a1d1c45487fd19b2005c006899d145e0d6c4ef40b599b2001401a84f709da0cb430e8747001a22a40f28a2e803b001401a8031002602b404480bb12661d1400bc005006a004c033809d0062001c20f84b7123224fc12384430c86007200ac0150e8e22a45708923000a25f45278c0d08ee187426480af06ba005c1114089811202d200ac007000a0ed405e897d0e8e005445440bd92461b5c0028477006a00c400980ad011a022405a80bd09ee02ec0d88e27066e120c65040cd8c420c6a001ca1900062842063c03508ee1d0a03ec66300f900061468000818b031c00040c18352000205ec14b000102ee0b28000817308d400040b5838a0002059c779000102c62f38000815b125400040ab8eda0002054c42b0001029e26d8000814714dc00040a181ba0002021c0430001027e05c8000813b063c000409395ea0002048c1950001023e58c8000805700ac000408d811e0002044c19d0001021e3688000810b04bc0004083906e0002004c0090685020643b800080ff3bac00040779136000203ac00905f501c6200800080df38bc000406994d60002033ccb100010196596800080bb2da4000405187420002022c0fb0001010652f8000807b0c44000403586260002018c3f90001007e1048000803708040004019840e000200bc1f90001004e1d6800080170004189865b045a20dc034400780020ebc002831307f2001c1a68caf037601cc1a5801307fe03ac0058a43037e179c062874911522b8400b8f78801700041d7800506260fe4003834d01a232bc0dd80730696004c1ff80eb0b4e002c0df85e70e8e22ac4548aed15c21f7450c8031002f0004038800507f20c4c1a58ce11c4e099477d86ff18a5002e00083af000a0c4c1fc8007069a0ffc07581bb08fe06fc26982f30386035c1448010800f000400285a70032001c48989bd145a28ec50b8a43002e15dc2f380c50016279c3a48a09192a22ac45481510b0a2cec570836f1cc2048c0924017800200142d38019000e285c51689bd075e0fe42f3800b0e8e282464a88ab11622cec5768c3f1072005c4c78d2a802f282451d8a1706de244c00b83451f0a161200bc6e90ac608f415940078002006400285a7024e179c0058017000e006c00488fb13622864507803d01a5005e0048001003200142f385a7076a)) (q (ReplayFast.packedGroup 5 0x29047d3806513ee00360018005002a001c28b8a33039619442538b990b8a026443d4009800600047d38a41001226ec3548091001a279410c87450aae008c50a802b004a11fc00b80ae801b000c00a8fa7000200243548091140e2904028806908fe155c02d8a150aea30e430e835d09fa0cb402a805e8013001400a8007000600045038a410e0a3e9c032803713ee285400489e500f233cc46788cd158a2ecc5818c9f159604143c68ddb055e057c3f5865304f2044c3fb400980063e9c00c806500720202000c003002a001452087051f4e000400689e5001228cc328801113763184127800a8023000c002851700ca01ac03c80108013000c0028015001a27940008a410e0a3e9c32d801b142a180400989bb0c42354417b800b182e233437786ed0caa1f3400440138006004c042401b8cb612342e4808b0156338475b80450b69003600a8005000600045208fa7001a28cc00d89911429006e028803d00b200842e48067009e029c039856f085e1864094807b08c2006c64d843b012500360018005002a000452087051f4e196c02d809f142a26ec30086211aa20bdc60b88cf119a1bbc3768bb30f9a373c0044001800600540028a410e0a3e9c1248a150aea00a400f8a330ca200044f2801d13ee01944dd8c6110f62a545d98b0311a2225456587531cc236dc006401d800a00543288705030a33ca000c003003e3e9c1248051005a009c0188071003a000405040278006001400380151f4e0924028802d00ee2904014801f1466009c0e589bb0ca228542ba84b50e0a27dc0c282e501fa015c1c781ff013214344258893197500b60018005002a3e9c013801f146619441248a150aea290438280b1007627dc0c28048804f01441248065003202e4043809f012e020403b80ff09a605fa00fc0031f4e092450a8a41009601fc02189bb004e012c03f8043049200b401d8081003e013c34080a90c6e18ec2714029800a000c7d38249142a290436b85170cb6012c02689bb003e009e4f287450432009401980b2804b000c00a8005000e279438289f700f233cc20788cf119a20045628bb316060dac082811506f9007e03f865b00a20284053803b010201b403b8983095a023a004c015000e1c142bb83eb02ce00241dd8143077e194c74b4015800628e2008c0951429003600280070c12003c0e787e7001a09a2007c005000e181c3048122801b18ac3148260801705dc3af40078006243a002ca3f0007001c00189a51486244c00680050016279c061874d116222a454a8ae114d225bc18d803f082e01944de821909862c441c281d50d39002e00a8003001a001403289bd12de) (q (ReplayFast.packedGroup 2 0x140008a0719ea2902002c003000a00540038001140e290438280090a2e28cc3288011137600344f2800b18c221ec54a8bb31606234444a80fd1cc236dc36e8725185a2a3c164800f08f9003600280150006002451985170002281c52087051732003443d89f7110a00c442682848023000c0008a070012) (ReplayFast.packedGroup 0 0x3002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460292 : (runProg 6 (evenMask 217) (s2460292,get4 s2460292 0) p2460292).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  intro h32 h43 h44 h51 h52 h58 h59 h61 h64 h96 h107 h112 h115 h122 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u112 (R u96 Z3300 96) 112) 128)
  have u126 := (R u128 (R u112 (R u96 Z3306 96) 112) 128)
  have u124 := (R u128 (R u112 (R u96 Z3309 96) 112) 128)
  have u120 := (R u128 (R u112 (R u96 Z3310 96) 112) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2460292 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z880,Z4106,Z880,Z880⟩,Z1513,Z2335⟩,⟨⟨(R u7 Z297 7),Z3792,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1045,Z1722,Z2580⟩,⟨⟨Z471,Z3922,Z471,Z471⟩,(R u57 Z1223 57),Z1890,(R u51 Z2807 51)⟩,⟨⟨(R u70 Z676 70),(R Z4007 u120 120),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1372,(R u57 (R u43 Z2080 43) 57),Z3339⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3609,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z919,(R Z4137 u124 124),Z919,Z919⟩,(R u96 Z1562 96),(R u43 Z2394 43)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3837,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1076 6),(R u51 Z1749 51),Z2689⟩,⟨⟨(R Z524 u107 107),Z3942,(R Z524 u107 107),(R Z524 u107 107)⟩,(R u121 Z1261 121),(R u70 Z1935 70),Z2862⟩,⟨⟨(R u71 Z720 71),(R Z4028 u120 120),(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1402 96),(R Z2142 u58 58),Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3665,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z975 u52 52),(R (R Z4166 u124 124) u127 127),(R Z975 u52 52),(R Z975 u52 52)⟩,(R u128 (R u96 Z1633 96) 128),(R u128 (R u112 Z2478 112) 128)⟩,⟨⟨(R u65 Z402 65),Z3876,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1118 7),(R (R Z1824 u44 44) u52 52),Z2729⟩,⟨⟨Z580,Z3965,Z580,Z580⟩,Z1298,(R u7 Z1973 7),(R u121 Z2944 121)⟩,⟨⟨Z792,Z4048,Z792,Z792⟩,Z1439,(R (R (R u43 Z2193 43) u44 44) u59 59),Z3445⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3735,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1000,(R u65 Z1681 65),(R u121 Z2531 121)⟩,⟨⟨Z440,Z3901,Z440,Z440⟩,(R u71 Z1155 71),Z1850,Z2759⟩,⟨⟨(R Z627 u69 69),Z3983,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1339,Z2017,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z840,Z4072,Z840,Z840⟩,(R Z1478 u125 125),(R Z2301 u61 61),Z3517⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3582,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z889,(R Z4111 u126 126),Z889,Z889⟩,Z1534,Z2348⟩,⟨⟨(R u71 Z303 71),Z3806,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1054 u69 69),Z1730,(R Z2589 u122 122)⟩,⟨⟨Z477,Z3930,Z477,Z477⟩,(R u57 Z1231 57),(R Z1901 u69 69),(R u51 Z2813 51)⟩,⟨⟨Z686,(R Z4011 u126 126),Z686,Z686⟩,Z1377,(R u121 Z2098 121),Z3353⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3620,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z935,(R Z4149 u120 120),Z935,Z935⟩,Z1571,(R u43 Z2399 43)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3858,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1091 70),(R u51 (R u43 Z1760 43) 51),(R (R (R Z2698 u115 115) u120 120) u124 124)⟩,⟨⟨Z530,Z3947,Z530,Z530⟩,Z1271,(R u70 Z1944 70),(R Z2883 u64 64)⟩,⟨⟨(R u71 Z729 71),Z4032,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1407 96),Z2161,Z3408⟩⟩,⟨⟨⟨Z163,Z3690,Z163,Z163⟩,Z980,(R u1 Z1647 1),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u65 Z409 65),Z3880,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u7 Z1126 7),Z1833,Z2738⟩,⟨⟨Z599,(R Z3971 u120 120),Z599,Z599⟩,Z1307,Z1979,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z802 1),Z4054,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1453 u61 61),(R u112 Z2260 112),Z3472⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3750,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1004,Z1694,Z2547⟩,⟨⟨Z448,Z3905,Z448,Z448⟩,Z1170,Z1863,Z2765⟩,⟨⟨(R u6 Z642 6),Z3987,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1347 u59 59),Z2038,Z3318⟩,⟨⟨Z854,(R Z4076 u127 127),Z854,Z854⟩,Z1486,Z2311,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z898,Z4118,Z898,Z898⟩,Z1549,(R u112 Z2357 112)⟩,⟨⟨(R u71 Z311 71),Z3826,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1060 6),Z1741,(R u51 Z2606 51)⟩,⟨⟨(R u43 Z484 43),(R Z3934 u124 124),(R u43 Z484 43),(R u43 Z484 43)⟩,(R u121 Z1246 121),(R u6 Z1914 6),(R u51 Z2819 51)⟩,⟨⟨(R u7 Z697 7),Z4015,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1384,Z2117,Z3375⟩⟩,⟨⟨⟨Z88,Z3639,Z88,Z88⟩,⟨(R Z950 u115 115),(R Z4158 u120 120),(R Z950 u115 115),(R Z950 u115 115)⟩,(R u128 (R u96 Z1617 96) 128),(R u112 Z2412 112)⟩,⟨⟨(R u1 Z376 1),Z3862,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1099 70),(R (R Z1797 u107 107) u115 115),Z2706⟩,⟨⟨(R Z553 u44 44),Z3951,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1277,(R u70 Z1951 70),(R u57 Z2927 57)⟩,⟨⟨Z739,Z4037,Z739,Z739⟩,Z1415,(R Z2167 u122 122),Z3417⟩⟩,⟨⟨⟨Z189,Z3710,Z189,Z189⟩,Z986,(R u1 Z1656 1),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z421,Z3884,Z421,Z421⟩,Z1132,Z1838,(R Z2750 u125 125)⟩,⟨⟨Z610,(R Z3975 u126 126),Z610,Z610⟩,(R Z1320 u122 122),(R u71 Z1994 71),Z3178⟩,⟨⟨(R u1 Z811 1),(R Z4060 u124 124),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1457,(R (R Z2273 u107 107) u124 124),Z3489⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3776,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1029 u5 5),Z1704,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z454,Z3909,Z454,Z454⟩,(R Z1189 u32 32),(R Z1875 u5 5),Z2770⟩,⟨⟨(R u6 Z650 6),Z3993,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1358,(R Z2060 u120 120),Z3325⟩,⟨⟨Z863,Z4083,Z863,Z863⟩,Z1491,Z2320,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3599,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u51 Z907 51),(R Z4122 u127 127),(R u51 Z907 51),(R u51 Z907 51)⟩,(R Z1555 u32 32),(R u112 Z2366 112)⟩,⟨⟨Z315,Z3830,Z315,Z315⟩,(R u6 Z1069 6),Z1745,(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z503,(R Z3938 u127 127),Z503,Z503⟩,(R u121 Z1255 121),(R u6 Z1921 6),(R u51 Z2824 51)⟩,⟨⟨(R u7 Z704 7),Z4021,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1391,Z2135,Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3656,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z956,(R (R Z4162 u120 120) u124 124),Z956,Z956⟩,(R u128 (R u96 Z1628 96) 128),(R u112 Z2468 112)⟩,⟨⟨(R u1 Z386 1),Z3868,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1105,Z1803,(R Z2721 u61 61)⟩,⟨⟨Z576,Z3957,Z576,Z576⟩,(R Z1292 u58 58),(R u7 Z1965 7),(R u121 Z2937 121)⟩,⟨⟨(R u96 Z777 96),(R Z4044 u120 120),(R u96 Z777 96),(R u96 Z777 96)⟩,Z1430,(R u43 Z2183 43),Z3433⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3719,(R u6 Z257 6),(R u6 Z257 6)⟩,Z992,(R u65 Z1673 65),(R u57 Z2506 57)⟩,⟨⟨Z431,Z3897,Z431,Z431⟩,(R u71 Z1148 71),Z1845,Z2754⟩,⟨⟨Z618,Z3979,Z618,Z618⟩,Z1327,(R u71 Z2003 71),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u65 Z826 65),Z4065,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1468,Z2281,Z3505⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3784,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1037,Z1715,Z2568⟩,⟨⟨Z463,Z3916,Z463,Z463⟩,(R u96 Z1200 96),Z1883,Z2786⟩,⟨⟨(R u70 Z664 70),Z4001,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1368,(R u57 Z2072 57),Z3331⟩,⟨⟨Z873,(R Z4088 u126 126),Z873,Z873⟩,(R u96 Z1508 96),(R Z2327 u125 125),Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3577,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z882,Z4108,Z882,Z882⟩,(R u96 Z1518 96),Z2337⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3801,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1048,Z1724,Z2583⟩,⟨⟨Z472,Z3925,Z472,Z472⟩,(R u57 Z1225 57),Z1892,Z2808⟩,⟨⟨(R u70 Z677 70),(R Z4008 u120 120),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1373,(R u57 Z2081 57),Z3341⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3610,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z925,(R Z4138 u126 126),Z925,Z925⟩,(R u96 Z1563 96),(R u43 Z2395 43)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3839,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1077 6),(R u43 Z1751 43),(R (R (R Z2694 u115 115) u120 120) u124 124)⟩,⟨⟨(R Z525 u107 107),Z3944,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1263,(R u70 Z1938 70),Z2875⟩,⟨⟨(R u71 Z723 71),(R Z4029 u124 124),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1403,(R (R Z2143 u44 44) u58 58),Z3390⟩⟩,⟨⟨⟨Z141,Z3670,Z141,Z141⟩,⟨(R Z976 u52 52),(R (R Z4167 u126 126) u127 127),(R Z976 u52 52),(R Z976 u52 52)⟩,(R u96 Z1634 96),(R u128 (R u112 Z2480 112) 128)⟩,⟨⟨(R u65 Z403 65),Z3877,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u7 Z1120 7),(R (R Z1825 u44 44) u52 52),Z2732⟩,⟨⟨Z590,Z3966,Z590,Z590⟩,Z1300,(R u7 Z1976 7),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u1 Z795 1),Z4049,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1440,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3446⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3743,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1001,(R u65 Z1682 65),(R u121 Z2532 121)⟩,⟨⟨Z442,Z3902,Z442,Z442⟩,(R u71 Z1156 71),Z1851,Z2760⟩,⟨⟨(R Z628 u69 69),Z3984,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1344 u59 59),Z2023,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z845,(R Z4073 u120 120),Z845,Z845⟩,(R Z1479 u125 125),(R Z2302 u61 61),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3583,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z892,(R Z4112 u127 127),Z892,Z892⟩,Z1545,(R Z2351 u48 48)⟩,⟨⟨(R u71 Z308 71),Z3816,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1055 u69 69),Z1731,(R Z2591 u122 122)⟩,⟨⟨(R u43 Z478 43),(R Z3931 u120 120),(R u43 Z478 43),(R u43 Z478 43)⟩,(R u57 Z1232 57),(R Z1902 u69 69),Z2814⟩,⟨⟨(R u7 Z691 7),(R Z4012 u126 126),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1378,(R u121 Z2100 121),Z3359⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3627,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z947 u115 115),(R Z4150 u124 124),(R Z947 u115 115),(R Z947 u115 115)⟩,Z1572,(R u43 Z2401 43)⟩,⟨⟨Z368,Z3859,Z368,Z368⟩,(R u70 Z1093 70),(R u51 (R u43 Z1763 43) 51),(R (R Z2699 u120 120) u124 124)⟩,⟨⟨(R Z550 u44 44),Z3948,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1272,(R u70 Z1947 70),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4033,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1409,(R Z2164 u122 122),Z3410⟩⟩,⟨⟨⟨Z164,Z3696,Z164,Z164⟩,Z981,(R u1 Z1649 1),(R u57 Z2493 57)⟩,⟨⟨(R u65 Z411 65),Z3881,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1127 7),Z1835,Z2745⟩,⟨⟨(R Z601 u5 5),(R Z3972 u120 120),(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1317 u122 122),(R u71 Z1988 71),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z804 1),Z4056,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1454 u61 61),(R u112 Z2262 112),Z3475⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3756,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1025 u5 5),Z1695,Z2548⟩,⟨⟨Z450,Z3906,Z450,Z450⟩,Z1176,Z1866,Z2766⟩,⟨⟨(R u6 Z644 6),Z3988,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1348 u59 59),(R u112 Z2039 112),Z3319⟩,⟨⟨Z856,Z4078,Z856,Z856⟩,Z1487,Z2313,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3591,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u51 Z902 51),(R Z4119 u120 120),(R u51 Z902 51),(R u51 Z902 51)⟩,Z1550,(R u112 Z2359 112)⟩,⟨⟨(R u71 Z312 71),Z3827,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1063 6),Z1742,(R u51 Z2610 51)⟩,⟨⟨(R u43 Z490 43),(R Z3935 u126 126),(R u43 Z490 43),(R u43 Z490 43)⟩,(R u121 Z1249 121),(R u6 Z1915 6),Z2820⟩,⟨⟨(R u7 Z700 7),Z4016,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1385,Z2122,Z3376⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3641,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z951,(R Z4159 u124 124),Z951,Z951⟩,(R u128 (R u96 Z1620 96) 128),(R (R Z2434 u107 107) u127 127)⟩,⟨⟨(R u1 Z377 1),Z3863,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1100 70),(R (R Z1798 u107 107) u115 115),Z2707⟩,⟨⟨Z554,Z3952,Z554,Z554⟩,Z1280,Z1952,(R u57 Z2928 57)⟩,⟨⟨(R (R Z763 u32 32) u48 48),Z4039,(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,(R u96 Z1418 96),(R Z2168 u122 122),Z3422⟩⟩,⟨⟨⟨Z190,Z3713,Z190,Z190⟩,Z987,(R u1 Z1659 1),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z424,Z3886,Z424,Z424⟩,(R u71 Z1139 71),Z1839,(R Z2751 u125 125)⟩,⟨⟨Z612,(R Z3976 u126 126),Z612,Z612⟩,(R Z1321 u122 122),(R u71 Z1999 71),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z814,(R Z4061 u126 126),Z814,Z814⟩,Z1459,Z2276,Z3491⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3778,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1032,Z1705,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z457,Z3910,Z457,Z457⟩,Z1190,(R Z1876 u5 5),Z2771⟩,⟨⟨(R u6 Z651 6),Z3994,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1365,Z2064,Z3326⟩,⟨⟨Z866,Z4085,Z866,Z866⟩,Z1499,(R Z2323 u125 125),Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3602,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u51 Z911 51),Z4133,(R u51 Z911 51),(R u51 Z911 51)⟩,(R Z1557 u32 32),(R u112 Z2368 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3831,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1071 6),Z1746,(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨Z506,Z3939,Z506,Z506⟩,(R u121 Z1257 121),(R u6 Z1923 6),(R (R (R Z2853 u115 115) u120 120) u127 127)⟩,⟨⟨(R u7 Z706 7),Z4023,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1395,(R (R Z2138 u44 44) u58 58),Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3658,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z962,(R (R Z4163 u120 120) u126 126),Z962,Z962⟩,(R u128 (R u96 Z1629 96) 128),(R u128 (R u112 Z2469 112) 128)⟩,⟨⟨Z391,Z3873,Z391,Z391⟩,Z1110,Z1812,(R Z2722 u61 61)⟩,⟨⟨Z577,Z3958,Z577,Z577⟩,(R Z1293 u58 58),(R u7 Z1967 7),(R u121 Z2938 121)⟩,⟨⟨(R u112 Z778 112),(R Z4045 u124 124),(R u112 Z778 112),(R u112 Z778 112)⟩,Z1431,(R u43 Z2185 43),Z3437⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3721,(R u6 Z258 6),(R u6 Z258 6)⟩,Z996,(R u65 Z1675 65),(R u121 Z2519 121)⟩,⟨⟨Z433,Z3898,Z433,Z433⟩,(R u71 Z1150 71),Z1846,Z2755⟩,⟨⟨Z619,Z3980,Z619,Z619⟩,Z1328,(R u71 Z2004 71),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u65 Z828 65),Z4066,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1471,Z2283,Z3509⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3786,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1039,Z1716,Z2570⟩,⟨⟨Z466,Z3917,Z466,Z466⟩,(R Z1212 u120 120),Z1884,(R (R Z2803 u120 120) u126 126)⟩,⟨⟨(R u70 Z667 70),Z4002,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1369,(R u57 Z2074 57),Z3333⟩,⟨⟨Z875,(R Z4089 u127 127),Z875,Z875⟩,(R u96 Z1509 96),(R Z2328 u125 125),Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3578,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z884,(R Z4109 u120 120),Z884,Z884⟩,(R u96 Z1519 96),Z2339⟩,⟨⟨(R u71 Z301 71),Z3803,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1051 u69 69),Z1725,Z2586⟩,⟨⟨Z473,Z3926,Z473,Z473⟩,(R u57 Z1226 57),Z1895,(R u51 Z2811 51)⟩,⟨⟨(R u70 Z679 70),(R Z4009 u124 124),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1374,(R u57 Z2083 57),Z3351⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3611,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z926,(R Z4139 u127 127),Z926,Z926⟩,(R u96 Z1565 96),Z2396⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3841,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1086 70),(R u51 Z1752 51),(R (R (R Z2695 u115 115) u120 120) u124 124)⟩,⟨⟨(R Z526 u107 107),Z3945,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1269,(R u70 Z1940 70),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u71 Z726 71),(R Z4030 u126 126),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1404,Z2154,Z3401⟩⟩,⟨⟨⟨Z161,Z3684,Z161,Z161⟩,(R Z977 u52 52),Z1640,(R u112 Z2483 112)⟩,⟨⟨(R u65 Z405 65),Z3878,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1122 7),Z1828,Z2733⟩,⟨⟨Z593,Z3969,Z593,Z593⟩,Z1301,(R u7 Z1977 7),(R (R (R (R Z3050 u107 107) u115 115) u124 124) u127 127)⟩,⟨⟨(R u1 Z798 1),Z4051,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1450 u61 61),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3469⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3746,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1002,Z1687,(R Z2537 u115 115)⟩,⟨⟨Z443,Z3903,Z443,Z443⟩,Z1158,Z1852,Z2762⟩,⟨⟨Z633,Z3985,Z633,Z633⟩,(R Z1345 u59 59),(R Z2033 u48 48),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z847,(R Z4074 u124 124),Z847,Z847⟩,(R Z1480 u125 125),Z2304,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3585,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z894,Z4114,Z894,Z894⟩,Z1546,(R Z2353 u48 48)⟩,⟨⟨(R u71 Z309 71),Z3817,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1056 u69 69),Z1733,(R Z2592 u122 122)⟩,⟨⟨Z480,(R Z3932 u120 120),Z480,Z480⟩,(R u57 Z1234 57),Z1905,Z2815⟩,⟨⟨(R u7 Z694 7),(R Z4013 u127 127),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1379,(R u121 Z2107 121),Z3372⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3633,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z948 u115 115),(R Z4151 u126 126),(R Z948 u115 115),(R Z948 u115 115)⟩,(R Z1586 u127 127),(R Z2406 u48 48)⟩,⟨⟨(R u1 Z370 1),Z3860,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1095 70),Z1773,Z2700⟩,⟨⟨(R Z551 u44 44),Z3949,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1274,(R u70 Z1949 70),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u71 Z732 71),Z4034,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1412 96),Z2165,Z3412⟩⟩,⟨⟨⟨Z187,Z3707,Z187,Z187⟩,Z983,(R u1 Z1650 1),(R u57 Z2496 57)⟩,⟨⟨(R u65 Z412 65),Z3882,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u7 Z1129 7),Z1836,(R Z2747 u125 125)⟩,⟨⟨(R Z602 u5 5),(R Z3973 u124 124),(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1318 u122 122),(R u71 Z1991 71),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u1 Z806 1),Z4058,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1455,Z2264,Z3477⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3763,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1027 u5 5),Z1698,Z2551⟩,⟨⟨Z451,Z3907,Z451,Z451⟩,(R Z1184 u32 32),Z1869,Z2767⟩,⟨⟨(R u6 Z647 6),Z3991,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1355,(R u112 Z2042 112),Z3320⟩,⟨⟨Z858,Z4079,Z858,Z858⟩,Z1488,Z2315,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3593,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z903,(R Z4120 u124 124),Z903,Z903⟩,Z1552,Z2360⟩,⟨⟨(R u71 Z313 71),Z3828,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1065 6),Z1743,(R u51 Z2613 51)⟩,⟨⟨(R u43 Z493 43),(R Z3936 u126 126),(R u43 Z493 43),(R u43 Z493 43)⟩,(R u121 Z1251 121),(R u6 Z1918 6),Z2821⟩,⟨⟨(R u7 Z701 7),Z4017,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1389,Z2124,Z3378⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3652,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z952,(R Z4160 u126 126),Z952,Z952⟩,(R u128 (R u96 Z1623 96) 128),(R u128 (R u112 Z2464 112) 128)⟩,⟨⟨(R u1 Z379 1),Z3864,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1102 70),Z1799,Z2712⟩,⟨⟨Z574,Z3955,Z574,Z574⟩,Z1281,Z1958,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u96 Z771 96),Z4041,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1428,(R Z2169 u122 122),Z3424⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3716,(R u6 Z255 6),(R u6 Z255 6)⟩,Z989,Z1661,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z425,Z3895,Z425,Z425⟩,(R u71 Z1144 71),Z1841,(R Z2752 u125 125)⟩,⟨⟨Z613,(R Z3977 u127 127),Z613,Z613⟩,Z1322,(R u71 Z2000 71),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z821 65),(R Z4062 u127 127),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1462,Z2278,Z3495⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3780,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1034,Z1707,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z459,Z3911,Z459,Z459⟩,(R u96 Z1191 96),Z1880,Z2776⟩,⟨⟨(R u6 Z653 6),Z3997,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1366,(R u57 (R u43 Z2067 43) 57),Z3327⟩,⟨⟨Z868,(R Z4086 u120 120),Z868,Z868⟩,Z1500,(R Z2325 u125 125),Z3563⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3606,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u51 Z913 51),Z4135,(R u51 Z913 51),(R u51 Z913 51)⟩,(R Z1558 u32 32),Z2382⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3833,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1073 6),Z1747,(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z512,Z3940,Z512,Z512⟩,(R u121 Z1258 121),(R u6 Z1924 6),(R (R (R Z2854 u115 115) u120 120) u127 127)⟩,⟨⟨(R u71 Z714 71),Z4025,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1396 u32 32),(R (R Z2140 u44 44) u58 58),Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3661,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z963,(R (R Z4164 u120 120) u127 127),Z963,Z963⟩,(R u128 (R u96 Z1631 96) 128),(R u128 (R u112 Z2473 112) 128)⟩,⟨⟨(R u65 Z396 65),Z3874,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1113 7),(R (R Z1820 u44 44) u52 52),(R Z2724 u61 61)⟩,⟨⟨Z578,Z3961,Z578,Z578⟩,(R Z1294 u58 58),(R u7 Z1968 7),(R u121 Z2942 121)⟩,⟨⟨(R u112 (R u96 Z781 96) 112),(R Z4046 u126 126),(R u112 (R u96 Z781 96) 112),(R u112 (R u96 Z781 96) 112)⟩,Z1433,(R u43 Z2188 43),Z3441⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3722,(R u6 Z261 6),(R u6 Z261 6)⟩,Z998,(R u65 Z1676 65),(R u121 Z2522 121)⟩,⟨⟨Z434,Z3899,Z434,Z434⟩,(R u71 Z1152 71),Z1847,Z2756⟩,⟨⟨Z622,Z3981,Z622,Z622⟩,Z1333,Z2005,Z3231⟩,⟨⟨(R u65 Z830 65),Z4068,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1476 u125 125),(R Z2297 u61 61),Z3510⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3787,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1041,Z1720,Z2571⟩,⟨⟨Z468,Z3918,Z468,Z468⟩,Z1216,Z1886,(R (R Z2805 u120 120) u126 126)⟩,⟨⟨(R u70 Z668 70),Z4005,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1370,(R u57 (R u43 Z2076 43) 57),Z3335⟩,⟨⟨Z876,Z4102,Z876,Z876⟩,(R u96 Z1510 96),Z2329,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3579,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z886,(R Z4110 u124 124),Z886,Z886⟩,(R Z1532 u126 126),Z2346⟩,⟨⟨(R u71 Z302 71),Z3805,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1053 u69 69),Z1727,(R Z2588 u122 122)⟩,⟨⟨Z474,Z3929,Z474,Z474⟩,(R u57 Z1229 57),(R Z1900 u69 69),(R u51 Z2812 51)⟩,⟨⟨Z682,(R Z4010 u124 124),Z682,Z682⟩,Z1375,(R u121 Z2096 121),Z3352⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3613,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z929,Z4148,Z929,Z929⟩,(R u96 Z1566 96),Z2398⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3854,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1089 70),(R u51 (R u43 Z1754 43) 51),(R (R Z2697 u115 115) u124 124)⟩,⟨⟨Z527,Z3946,Z527,Z527⟩,Z1270,(R u70 Z1941 70),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u71 Z727 71),(R Z4031 u127 127),(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1406 96),Z2158,Z3403⟩⟩,⟨⟨⟨Z162,Z3689,Z162,Z162⟩,Z978,(R u1 Z1644 1),Z2488⟩,⟨⟨(R u65 Z408 65),Z3879,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1124 7),Z1831,Z2736⟩,⟨⟨Z596,Z3970,Z596,Z596⟩,Z1306,(R u7 Z1978 7),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z800 1),Z4052,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1451 u61 61),(R (R u43 Z2196 43) u59 59),Z3470⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3749,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1003,Z1693,Z2541⟩,⟨⟨Z446,Z3904,Z446,Z446⟩,Z1163,Z1860,Z2764⟩,⟨⟨(R u6 Z641 6),Z3986,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1346 u59 59),(R Z2035 u48 48),Z3317⟩,⟨⟨Z849,(R Z4075 u126 126),Z849,Z849⟩,Z1481,Z2307,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3586,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z896,Z4116,Z896,Z896⟩,Z1547,(R u112 Z2356 112)⟩,⟨⟨(R u71 Z310 71),Z3823,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1057,Z1736,(R Z2593 u122 122)⟩,⟨⟨(R u43 Z481 43),(R Z3933 u124 124),(R u43 Z481 43),(R u43 Z481 43)⟩,(R u57 Z1235 57),(R u6 Z1909 6),(R u51 Z2817 51)⟩,⟨⟨(R u7 Z695 7),(R Z4014 u127 127),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1383,(R u121 Z2109 121),Z3373⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3635,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z949 u115 115),(R Z4152 u127 127),(R Z949 u115 115),(R Z949 u115 115)⟩,(R u96 Z1614 96),(R u112 Z2410 112)⟩,⟨⟨(R u1 Z373 1),Z3861,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1097 70),(R (R Z1796 u107 107) u115 115),Z2704⟩,⟨⟨(R Z552 u44 44),Z3950,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1275,(R u70 Z1950 70),(R u57 Z2926 57)⟩,⟨⟨Z735,Z4036,Z735,Z735⟩,(R u96 Z1413 96),(R Z2166 u122 122),Z3415⟩⟩,⟨⟨⟨Z188,Z3708,Z188,Z188⟩,Z984,(R u1 Z1653 1),(R u57 Z2497 57)⟩,⟨⟨Z417,Z3883,Z417,Z417⟩,(R u7 Z1130 7),Z1837,(R Z2748 u125 125)⟩,⟨⟨Z609,(R Z3974 u124 124),Z609,Z609⟩,(R Z1319 u122 122),(R u71 Z1993 71),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u1 Z808 1),(R Z4059 u120 120),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1456,(R u112 Z2267 112),Z3488⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3775,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1028 u5 5),Z1701,Z2560⟩,⟨⟨Z453,Z3908,Z453,Z453⟩,(R Z1187 u32 32),(R Z1874 u5 5),Z2768⟩,⟨⟨(R u6 Z648 6),Z3992,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1357,(R u112 Z2048 112),Z3321⟩,⟨⟨Z860,Z4081,Z860,Z860⟩,Z1490,Z2317,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3596,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u51 Z905 51),(R Z4121 u126 126),(R u51 Z905 51),(R u51 Z905 51)⟩,Z1553,Z2362⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3829,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1067 6),Z1744,(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨Z495,(R Z3937 u127 127),Z495,Z495⟩,(R u121 Z1252 121),(R u6 Z1920 6),(R u51 Z2823 51)⟩,⟨⟨(R u7 Z703 7),Z4018,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1390,Z2126,Z3380⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3654,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z954,(R Z4161 u127 127),Z954,Z954⟩,(R u128 (R u96 Z1626 96) 128),(R u128 (R u112 Z2467 112) 128)⟩,⟨⟨(R u1 Z382 1),Z3866,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1103 70),Z1800,Z2713⟩,⟨⟨Z575,Z3956,Z575,Z575⟩,(R Z1291 u58 58),(R u7 Z1962 7),(R u121 Z2936 121)⟩,⟨⟨(R u112 (R u96 Z775 96) 112),Z4043,(R u112 (R u96 Z775 96) 112),(R u112 (R u96 Z775 96) 112)⟩,Z1429,(R u43 Z2181 43),Z3427⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3718,(R u6 Z256 6),(R u6 Z256 6)⟩,Z990,(R u65 Z1670 65),(R u57 Z2505 57)⟩,⟨⟨Z428,Z3896,Z428,Z428⟩,(R u71 Z1146 71),Z1844,Z2753⟩,⟨⟨Z616,(R Z3978 u127 127),Z616,Z616⟩,Z1325,(R u71 Z2002 71),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z824 65),Z4063,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1466,Z2280,Z3501⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3782,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1035,Z1710,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z460,Z3912,Z460,Z460⟩,(R u96 Z1194 96),Z1881,Z2785⟩,⟨⟨(R u70 Z661 70),Z3998,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1367,(R u57 Z2070 57),Z3328⟩,⟨⟨Z872,(R Z4087 u124 124),Z872,Z872⟩,(R Z1502 u32 32),(R Z2326 u125 125),Z3564⟩⟩⟩,⟨⟨⟨⟨Z35,Z3608,Z35,Z35⟩,⟨(R u51 Z916 51),(R Z4136 u120 120),(R u51 Z916 51),(R u51 Z916 51)⟩,(R u96 Z1561 96),(R u43 Z2393 43)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3835,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1074 6),(R u43 Z1748 43),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R Z522 u107 107),Z3941,(R Z522 u107 107),(R Z522 u107 107)⟩,(R u121 Z1260 121),(R u6 Z1925 6),(R (R (R Z2857 u115 115) u120 120) u127 127)⟩,⟨⟨(R u71 Z717 71),Z4027,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1400 u32 32),(R (R Z2141 u44 44) u58 58),Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3663,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z973 u52 52),(R (R Z4165 u124 124) u126 126),(R Z973 u52 52),(R Z973 u52 52)⟩,(R u128 (R u96 Z1632 96) 128),(R u128 (R u112 Z2475 112) 128)⟩,⟨⟨(R u65 Z399 65),Z3875,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1116 7),(R (R Z1823 u44 44) u52 52),(R Z2726 u61 61)⟩,⟨⟨Z579,Z3962,Z579,Z579⟩,(R Z1295 u58 58),(R u7 Z1971 7),(R u121 Z2943 121)⟩,⟨⟨(R u112 (R u96 Z784 96) 112),(R Z4047 u127 127),(R u112 (R u96 Z784 96) 112),(R u112 (R u96 Z784 96) 112)⟩,Z1434,(R (R (R u43 Z2191 43) u44 44) u59 59),Z3443⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3733,(R u6 Z262 6),(R u6 Z262 6)⟩,Z999,(R u65 Z1679 65),(R u121 Z2523 121)⟩,⟨⟨Z437,Z3900,Z437,Z437⟩,(R u71 Z1153 71),Z1849,Z2758⟩,⟨⟨Z625,Z3982,Z625,Z625⟩,Z1334,Z2011,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z832 65),Z4070,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1477 u125 125),(R Z2299 u61 61),Z3512⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3789,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1043,Z1721,Z2579⟩,⟨⟨Z469,Z3921,Z469,Z469⟩,(R u57 Z1220 57),Z1889,Z2806⟩,⟨⟨(R u70 Z670 70),Z4006,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1371,(R u57 (R u43 Z2078 43) 57),Z3337⟩,⟨⟨Z878,Z4104,Z878,Z878⟩,Z1512,Z2334,Z3572⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460292 ok2460292)
