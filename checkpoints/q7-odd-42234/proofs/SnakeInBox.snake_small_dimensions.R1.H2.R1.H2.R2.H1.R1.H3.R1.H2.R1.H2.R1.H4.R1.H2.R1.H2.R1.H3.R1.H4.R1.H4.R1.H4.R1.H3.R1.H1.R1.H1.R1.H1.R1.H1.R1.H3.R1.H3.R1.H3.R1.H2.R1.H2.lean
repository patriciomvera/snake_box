import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s2115161 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3326245) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 126454038577176) (lf 125905692565667) (lf 125905692565667)) (lf 954875284611965060) (lf 1876069)) (node (node (lf 1302663) (lf 3457353) (lf 1302663) (lf 1302663)) (node (lf 129204361732267) (lf 128657491050586) (lf 129204361732267) (lf 129204361732267)) (lf 119860593524939) (lf 131407411962059)) (node (node (lf 84023517438318590189256710) (lf 3457393) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12550840499) (lf 186922681532436) (lf 141303419363561)) (node (node (lf 12684861589) (lf 10200743943) (lf 12684861589) (lf 12684861589)) (lf 33539064504349) (lf 990912328639266970) (lf 3162371))) (node (node (node (lf 1122437) (lf 3178801) (lf 1122437) (lf 1122437)) (node (lf 6912548903) (lf 139649252048936) (lf 6912548903) (lf 6912548903)) (lf 98531217785703672605851654) (lf 196819964190758)) (node (node (lf 1204243) (lf 3490133) (lf 1204243) (lf 1204243)) (node (lf 3288703013) (lf 136355548954736) (lf 3288703013) (lf 3288703013)) (lf 14832738501) (lf 1639371844128178220)) (node (node (lf 1261025489527668744) (lf 3277179) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 103915996995749) (lf 1761367) (lf 3080313)) (node (node (lf 10671579287) (lf 15301640199) (lf 10671579287) (lf 10671579287)) (lf 8523341883) (lf 14832804045) (lf 3211529))) (node (node (node (lf 79791760533807327459983364) (lf 3522871) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 22542605918217) (lf 125356808634426) (lf 22542605918217) (lf 22542605918217)) (lf 1477220814650114056) (lf 1071984270166769830)) (node (node (lf 29138736029715) (lf 3277151) (lf 29138736029715) (lf 29138736029715)) (lf 4228259887) (lf 13893198023) (lf 69826438291503)) (node (node (lf 10404224882845128286226) (lf 1187973) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101716973658265) (lf 119311441764553) (lf 1040475)) (node (node (lf 88521290481808) (lf 12080021521) (lf 88521290481808) (lf 88521290481808)) (lf 1144019321196232862) (lf 69825364418639) (lf 3326223))) (node (node (node (lf 1417349) (lf 3391811) (lf 1417349) (lf 1417349)) (node (lf 101716705222793) (lf 119860995244116) (lf 101716705222793) (lf 101716705222793)) (lf 128106595131529) (lf 136904835899561)) (node (node (lf 117108525703317) (lf 3359079) (lf 117108525703317) (lf 117108525703317)) (lf 8781505959783715651750) (lf 132505178579145) (lf 140203773485263)) (node (node (lf 2214830107) (lf 14630821978) (lf 2214830107) (lf 2214830107)) (lf 103916399648939) (lf 6376104027) (lf 69826438225983)) (node (node (lf 1351717) (lf 15704342545) (lf 1351717) (lf 1351717)) (lf 1613893) (lf 6376103969) (lf 3473689)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309863) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229469349) (lf 139648178307096) (lf 125906229469349) (lf 125906229469349)) (lf 8412670172896167501956) (lf 128108474425509)) (node (node (lf 1695903) (lf 3195211) (lf 1695903) (lf 1695903)) (node (lf 102816082649251) (lf 126459138850916) (lf 102816082649251) (lf 102816082649251)) (lf 5167996997) (lf 130857656139978)) (node (node (lf 711652314142883974) (lf 3252619) (lf 711652314142883974) (lf 711652314142883974)) (lf 12550824083) (lf 121510330785989) (lf 141303419314353)) (node (node (lf 2214846491) (lf 12080021511) (lf 2214846491) (lf 2214846491)) (lf 103916399665325) (lf 6241869901) (lf 3227907))) (node (node (node (lf 1105927) (lf 3309873) (lf 1105927) (lf 1105927)) (node (lf 6912598055) (lf 117659824472116) (lf 6912598055) (lf 6912598055)) (lf 127008023060679) (lf 131407277777123)) (node (node (lf 1234000593027235859) (lf 3424599) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 368677) (lf 5436465223) (lf 69826572574827)) (node (node (lf 119309428007063) (lf 3359103) (lf 119309428007063) (lf 119309428007063)) (lf 101716973625493) (lf 188022327394326) (lf 3080313)) (node (node (lf 14966579351) (lf 15704342535) (lf 14966579351) (lf 14966579351)) (lf 8523341871) (lf 6376087639) (lf 3326217))) (node (node (node (lf 7379382255801213173892) (lf 3473723) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1333088032240467976) (lf 136351925076026) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 128106595147973) (lf 128108608659657)) (node (node (lf 29139004497941) (lf 3408225) (lf 29139004497941) (lf 29139004497941)) (lf 7449600047) (lf 16040714439) (lf 132507192090855)) (node (node (lf 120407194837147) (lf 11275378728) (lf 120407194837147) (lf 120407194837147)) (lf 101716906541208) (lf 119311441666201) (lf 745531)) (node (node (lf 2885984291) (lf 13422362641) (lf 2885984291) (lf 2885984291)) (lf 4228358177) (lf 140202699612375) (lf 3178773))) (node (node (node (lf 1679533) (lf 3178821) (lf 1679533) (lf 1679533)) (node (lf 6789194545579406164104) (lf 131955623329876) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 7969930299079227113608) (lf 132506789159081)) (node (node (lf 7822122132367603810436) (lf 3506535) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 7583703087) (lf 1080978823225868432) (lf 9372026984762366017742)) (node (node (lf 6241394717) (lf 15436128358) (lf 6241394717) (lf 6241394717)) (lf 105015911276699) (lf 122610379350219) (lf 141304358756543)) (node (node (lf 55528357404707) (lf 16643981329) (lf 55528357404707) (lf 55528357404707)) (lf 55531042021443) (lf 1585318752055590944) (lf 3195163)))) (node (node (node (node (lf 1335431) (lf 3457321) (lf 1335431) (lf 1335431)) (node (lf 8412526037914533249156) (lf 116559507521576) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 47834058006599) (lf 127558718603428)) (node (node (lf 139273) (lf 3178833) (lf 139273) (lf 139273)) (node (lf 837765199746654370) (lf 139653278580836) (lf 837765199746654370) (lf 837765199746654370)) (lf 6241755205) (lf 1071985919098699946)) (node (node (lf 1253401) (lf 3449251) (lf 1253401) (lf 1253401)) (lf 169328817643556) (lf 121510599237781) (lf 1153054011731607728)) (node (node (lf 2080595991) (lf 13422362631) (lf 2080595991) (lf 2080595991)) (lf 12685107357) (lf 6241820749) (lf 3350935))) (node (node (node (lf 581639) (lf 3473717) (lf 581639) (lf 581639)) (node (lf 127005338443943) (lf 128654940913716) (lf 127005338443943) (lf 127005338443943)) (lf 1035945575462789254) (lf 131407277777063)) (node (node (lf 14161191059) (lf 3359067) (lf 14161191059) (lf 14161191059)) (lf 12684992683) (lf 6375989319) (lf 62129856897103)) (node (node (lf 6789122479188201341064) (lf 3473791) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 828761849185206420) (lf 119311441649815) (lf 136904835801273)) (node (node (lf 2214846489) (lf 16643981319) (lf 2214846489) (lf 2214846489)) (lf 8523341883) (lf 6376054863) (lf 3260685))) (node (node (node (lf 630801) (lf 3350935) (lf 630801) (lf 630801)) (node (lf 101716168335497) (lf 119860189937736) (lf 101716168335497) (lf 101716168335497)) (lf 114912455614601) (lf 132506789404841)) (node (node (lf 83417800140907063963435012) (lf 3514795) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12819243183) (lf 5436465225) (lf 140203907735783)) (node (node (lf 102815008776339) (lf 12483338298) (lf 102815008776339) (lf 102815008776339)) (lf 1531963) (lf 136903762026649) (lf 2097340)) (node (node (lf 12013838499) (lf 14362001425) (lf 12013838499) (lf 12013838499)) (lf 175926021685296) (lf 140202699579599) (lf 3326229))) (node (node (node (lf 647185) (lf 3162439) (lf 647185) (lf 647185)) (node (lf 8560118009301034123400) (lf 125358687682646) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8560262142083443753096) (lf 8855486620552901755048)) (node (node (lf 1677910035) (lf 3309933) (lf 1677910035) (lf 1677910035)) (lf 91882494582086001678942224) (lf 14698602707) (lf 9372026984762097385646)) (node (node (lf 85837127663781805736280084) (lf 16107217008) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 855787295844155546) (lf 121510733373595) (lf 140754602934462)) (node (node (lf 55528894308389) (lf 92369177608216) (lf 55528894308389) (lf 55528894308389)) (lf 55531042086981) (lf 193520221159456) (lf 3490077)))) (node (node (node (node (lf 73733) (lf 3195179) (lf 73733) (lf 73733)) (node (lf 2751782947) (lf 126455112319016) (lf 2751782947) (lf 2751782947)) (lf 56630151012419) (lf 127558718357668)) (node (node (lf 1187977) (lf 3375445) (lf 1187977) (lf 1187977)) (node (lf 1053944579064422562) (lf 139653412798566) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13758980293) (lf 7181475917)) (node (node (lf 18143619751945) (lf 3162491) (lf 18143619751945) (lf 18143619751945)) (lf 1387141674136010772) (lf 990910679573217428) (lf 1859763)) (node (node (lf 10805829787) (lf 14362001415) (lf 10805829787) (lf 10805829787)) (lf 1564735) (lf 14832853205) (lf 3514795))) (node (node (node (lf 1630343) (lf 3408183) (lf 1630343) (lf 1630343)) (node (lf 1035923583082487942) (lf 109963645616186) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 40136939708425) (lf 1071984270166999238)) (node (node (lf 12013756563) (lf 3277149) (lf 12013756563) (lf 12013756563)) (lf 846773498580123812) (lf 14027448523) (lf 69826438324327)) (node (node (lf 7969822190145161576584) (lf 1089543) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 20804255782) (lf 999917878962176150) (lf 136904768684216)) (node (node (lf 2214830105) (lf 10200743953) (lf 2214830105) (lf 2214830105)) (lf 140200551866527) (lf 8523603999) (lf 3211535))) (node (node (node (lf 1286289) (lf 3473729) (lf 1286289) (lf 1286289)) (node (lf 128104984289445) (lf 131954818023496) (lf 128104984289445) (lf 128104984289445)) (lf 119311039013061) (lf 136905372803301)) (node (node (lf 99516339626131) (lf 3424613) (lf 99516339626131) (lf 99516339626131)) (lf 16040452267) (lf 7583965261) (lf 140203907735727)) (node (node (lf 837756402579759250) (lf 14228168788) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584834534455803985946) (lf 1117012018962530456) (lf 2089087)) (node (node (lf 15235080355) (lf 15301640209) (lf 15235080355) (lf 15235080355)) (lf 175925887369248) (lf 1144036915530088606) (lf 3277079))) (node (node (node (lf 9961593105864873607174) (lf 3342663) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58826892337187) (lf 136353804124246) (lf 58826892337187) (lf 58826892337187)) (lf 120410416455883) (lf 1925227)) (node (node (lf 5838675991) (lf 3342703) (lf 5838675991) (lf 5838675991)) (lf 797232803100295312) (lf 1744981) (lf 7584210993)) (node (node (lf 14832345243) (lf 17046741118) (lf 14832345243) (lf 14832345243)) (lf 4094124085) (lf 120410684874907) (lf 17249067249)) (node (node (lf 95119098552483) (lf 116558433779736) (lf 95119098552483) (lf 95119098552483)) (lf 117111747322053) (lf 15772475619) (lf 3178789))))) (node (node (node (node (node (lf 286739) (lf 3162407) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 128653061865496) (lf 125906229436579) (lf 125906229436579)) (lf 1026932878649892996) (lf 6778560549)) (node (node (lf 1433735) (lf 3490121) (lf 1433735) (lf 1433735)) (node (lf 102815948431523) (lf 131956025983066) (lf 102815948431523) (lf 102815948431523)) (lf 128656686547147) (lf 131407411962027)) (node (node (lf 118207768879251) (lf 3482023) (lf 118207768879251) (lf 118207768879251)) (lf 12148170915) (lf 1531274456545656852) (lf 132507192074449)) (node (node (lf 14832345237) (lf 10201653272) (lf 14832345237) (lf 14832345237)) (lf 4094074925) (lf 999919527894007962) (lf 3187075))) (node (node (node (lf 1220741) (lf 3211569) (lf 1220741) (lf 1220741)) (node (lf 3154436131) (lf 102266661453876) (lf 3154436131) (lf 3154436131)) (lf 98531217821735768159698950) (lf 196819494158374)) (node (node (lf 1543675923) (lf 3539285) (lf 1543675923) (lf 1543675923)) (node (lf 4094042157) (lf 139654083887216) (lf 4094042157) (lf 4094042157)) (lf 990906280989769924) (lf 1639368545190641708)) (node (node (lf 101715094462613) (lf 3309947) (lf 101715094462613) (lf 101715094462613)) (lf 103915996995733) (lf 52232641372183) (lf 3080313)) (node (node (lf 12819095707) (lf 15301927012) (lf 12819095707) (lf 12819095707)) (lf 516143) (lf 14832803997) (lf 3227913))) (node (node (node (lf 79791760605864921497911300) (lf 3359035) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663433) (lf 126456320278586) (lf 26940786663433) (lf 26940786663433)) (lf 1477224663142154248) (lf 1071983720075411622)) (node (node (lf 46730922074131) (lf 3318163) (lf 46730922074131) (lf 46730922074131)) (lf 7449485359) (lf 14966972619) (lf 110620845065368920025317422)) (node (node (lf 10404368998033204142098) (lf 10200743941) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614280873) (lf 136903762043093) (lf 1040443)) (node (node (lf 88521156264080) (lf 12080783412) (lf 88521156264080) (lf 88521156264080)) (lf 139650795946142) (lf 69825364418591) (lf 3424531))) (node (node (node (lf 1679493) (lf 3424579) (lf 1679493) (lf 1679493)) (node (lf 128105521225897) (lf 125358553464916) (lf 128105521225897) (lf 128105521225897)) (lf 128107132035209) (lf 128108474212521)) (node (node (lf 117110136316053) (lf 3408231) (lf 117110136316053) (lf 117110136316053)) (lf 1450033) (lf 941365585509941392) (lf 140203773485231)) (node (node (lf 1946378261) (lf 15301640197) (lf 1946378261) (lf 1946378261)) (lf 103916399648923) (lf 6376087579) (lf 1720444884026638398)) (node (node (lf 29139809902627) (lf 15704662122) (lf 29139809902627) (lf 29139809902627)) (lf 46734143692867) (lf 6376005665) (lf 3490073)))) (node (node (node (node (lf 1204357) (lf 3375401) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 98967321215016) (lf 125906229502117) (lf 125906229502117)) (lf 1630279) (lf 125909316706469)) (node (node (lf 1695919) (lf 3293515) (lf 1695919) (lf 1695919)) (node (lf 129204361715875) (lf 128658162139236) (lf 129204361715875) (lf 129204361715875)) (lf 5436448837) (lf 130857656139946)) (node (node (lf 963853893275631750) (lf 3375481) (lf 963853893275631750) (lf 963853893275631750)) (lf 837768498751226002) (lf 121510330785941) (lf 1153054011731804368)) (node (node (lf 2214846487) (lf 12080701492) (lf 2214846487) (lf 2214846487)) (lf 103916399665309) (lf 6241869853) (lf 3252619))) (node (node (node (lf 73735) (lf 3375413) (lf 73735) (lf 73735)) (node (lf 88859811084653856798556166) (lf 119858847760436) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 127008023109831) (lf 128108608643271)) (node (node (lf 10134659219) (lf 3473751) (lf 10134659219) (lf 10134659219)) (lf 499757) (lf 6376005711) (lf 62129856929871)) (node (node (lf 101715094446217) (lf 3383707) (lf 101715094446217) (lf 101715094446217)) (lf 103915996881045) (lf 1540282755446259734) (lf 141303956185305)) (node (node (lf 14966841503) (lf 15704580202) (lf 14966841503) (lf 14966841503)) (lf 8523341855) (lf 6376087631) (lf 3178765))) (node (node (node (lf 7379454313395251101828) (lf 3195197) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1333091880732508168) (lf 139650460008506) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 110514274869385) (lf 128108608659625)) (node (node (lf 46731190542357) (lf 3440993) (lf 46731190542357) (lf 46731190542357)) (lf 91277957943850287122169894) (lf 16040845519) (lf 140203907735787)) (node (node (lf 102814874558611) (lf 12080021509) (lf 102814874558611) (lf 102814874558611)) (lf 136351858458792) (lf 136903762043033) (lf 1702429935492874298)) (node (node (lf 1306066984232058915) (lf 13422960712) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 4228259873) (lf 122610245099679) (lf 3195157))) (node (node (node (lf 918828892453732484) (lf 3195205) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123428) (lf 136353669906516) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8560226109437932765320) (lf 136904835670185)) (node (node (lf 7822230220957683957892) (lf 3539303) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3288703017) (lf 14430150867) (lf 9372026984762366017710)) (node (node (lf 4093878293) (lf 15704342533) (lf 4093878293) (lf 4093878293)) (lf 105015911211163) (lf 122610379350171) (lf 140203773386943)) (node (node (lf 55528894275619) (lf 16644186232) (lf 55528894275619) (lf 55528894275619)) (lf 46734412161093) (lf 193520355475488) (lf 3244315)))) (node (node (node (node (lf 1335443) (lf 3506473) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 117659019165736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 56630151028807) (lf 1044961022799544484)) (node (node (lf 270353) (lf 3211601) (lf 270353) (lf 270353)) (node (lf 1053937981860438178) (lf 128658296356966) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 630853) (lf 7584178277)) (node (node (lf 18143619768341) (lf 3473785) (lf 18143619768341) (lf 18143619768341)) (lf 169328817643540) (lf 119311307415701) (lf 9445818464106941382832)) (node (node (lf 4228112407) (lf 13422878792) (lf 4228112407) (lf 4228112407)) (lf 12685058221) (lf 6241820701) (lf 3416479))) (node (node (node (lf 1122439) (lf 3506485) (lf 1122439) (lf 1122439)) (node (lf 127005338427555) (lf 131953475846196) (lf 127005338427555) (lf 127005338427555)) (lf 1035945575865442438) (lf 131407143526599)) (node (node (lf 10403111059) (lf 3391835) (lf 10403111059) (lf 10403111059)) (lf 11879686309) (lf 7449731143) (lf 62129856897071)) (node (node (lf 7969714099905612644488) (lf 3506559) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846776247694688404) (lf 118211661586583) (lf 140754200363224)) (node (node (lf 2214846489) (lf 16644104312) (lf 2214846489) (lf 2214846489)) (lf 8523341871) (lf 8523604055) (lf 3293453))) (node (node (node (lf 368669) (lf 3375425) (lf 368669) (lf 368669)) (node (lf 128105521160359) (lf 125357748158536) (lf 128105521160359) (lf 128105521160359)) (lf 128107668906183) (lf 136904835915977)) (node (node (lf 83418980732527781374738436) (lf 3539297) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040468655) (lf 7583965263) (lf 132507192058063)) (node (node (lf 120407194820755) (lf 13422362629) (lf 120407194820755) (lf 120407194820755)) (lf 4228358203) (lf 136903761928345) (lf 17181671612)) (node (node (lf 15235063971) (lf 14362484822) (lf 15235063971) (lf 15235063971)) (lf 175926021685280) (lf 140202699579551) (lf 3162391))) (node (node (node (lf 385055) (lf 3211591) (lf 385055) (lf 385055)) (node (lf 8560118009301034107016) (lf 126458199326806) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1663051) (lf 9150634525732254580904)) (node (node (lf 47830433718291) (lf 3342701) (lf 47830433718291) (lf 47830433718291)) (lf 97318524526761) (lf 14430134419) (lf 9372022478413690945710)) (node (node (lf 10805813403) (lf 16643981317) (lf 10805813403) (lf 10805813403)) (lf 846779546229620890) (lf 122610245066955) (lf 1153061708313116862)) (node (node (lf 55528894341157) (lf 98966247473176) (lf 55528894341157) (lf 55528894341157)) (lf 97926090784102505085681668) (lf 15504023779) (lf 3359011)))) (node (node (node (node (lf 172037) (lf 3244331) (lf 172037) (lf 172037)) (node (lf 56627600613411) (lf 128654135607336) (lf 56627600613411) (lf 56627600613411)) (lf 56630687883331) (lf 1892455)) (node (node (lf 1319057) (lf 3391829) (lf 1319057) (lf 1319057)) (node (lf 1417261) (lf 131957099724906) (lf 1417261) (lf 1417261)) (lf 14832738507) (lf 7181475885)) (node (node (lf 1261025489527685140) (lf 3187075) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 103916265447603) (lf 972894631594852500) (lf 1728691)) (node (node (lf 10805829783) (lf 14362402902) (lf 10805829783) (lf 10805829783)) (lf 516155) (lf 121510733455517) (lf 3547567))) (node (node (node (lf 1122313) (lf 3424567) (lf 1122313) (lf 1122313)) (node (lf 1035923583015338118) (lf 116560715481146) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 44535120437257) (lf 1071984270166999206)) (node (node (lf 14161240211) (lf 3342685) (lf 14161240211) (lf 14161240211)) (lf 1433647) (lf 14027448519) (lf 61030076833871)) (node (node (lf 7969822190145161560200) (lf 1106053) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 20804255766) (lf 972895731106496662) (lf 1153058409375531192)) (node (node (lf 270365) (lf 10201735192) (lf 270365) (lf 270365)) (lf 105015844126878) (lf 52232909938767) (lf 3244303))) (node (node (node (lf 1417361) (lf 3506497) (lf 1417361) (lf 1417361)) (node (lf 101716168319113) (lf 136352864600136) (lf 101716168319113) (lf 101716168319113)) (lf 128107132035269) (lf 132506789388489)) (node (node (lf 117108525670547) (lf 3457381) (lf 117108525670547) (lf 117108525670547)) (lf 12819226791) (lf 7583965257) (lf 140203773485287)) (node (node (lf 981871590655615122) (lf 14362001413) (lf 981871590655615122) (lf 981871590655615122)) (lf 105016045559987) (lf 1117012018962432152) (lf 8523735135)) (node (node (lf 12013887651) (lf 15302008932) (lf 12013887651) (lf 12013887651)) (lf 4765294659) (lf 1144036915530023070) (lf 3375385))) (node (node (node (lf 1302673) (lf 3375433) (lf 1302673) (lf 1302673)) (node (lf 10994736874783114616866) (lf 139652339056726) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 129206509478091) (lf 909419)) (node (node (lf 2080563219) (lf 3375473) (lf 2080563219) (lf 2080563219)) (lf 1080961229026328720) (lf 51132995510293) (lf 62129856716849)) (node (node (lf 10805813397) (lf 1187847) (lf 10805813397) (lf 10805813397)) (lf 4094124077) (lf 999920078253867210) (lf 141304358969585)) (node (node (lf 99517145063587) (lf 117657945423896) (lf 99517145063587) (lf 99517145063587)) (lf 125907840344261) (lf 15504007331) (lf 3195173))))) (node (node (node (node (node (lf 548883) (lf 3211559) (lf 548883) (lf 548883)) (node (lf 99517413531813) (lf 131951596797976) (lf 99517413531813) (lf 99517413531813)) (lf 1026937276696404100) (lf 195719848296484)) (node (node (lf 1695879) (lf 3539273) (lf 1695879) (lf 1695879)) (node (lf 129204227498147) (lf 136354072559706) (lf 129204227498147) (lf 129204227498147)) (lf 128657491853515) (lf 131407411765419)) (node (node (lf 118208171548823) (lf 3506545) (lf 118208171548823) (lf 118208171548823)) (lf 12148170899) (lf 121510599237843) (lf 141303419363505)) (node (node (lf 14832607389) (lf 11274616839) (lf 14832607389) (lf 14832607389)) (lf 4094074909) (lf 1810525) (lf 3195139))) (node (node (node (lf 1351813) (lf 3244337) (lf 1351813) (lf 1351813)) (node (lf 56628003266595) (lf 109963242962996) (lf 56628003266595) (lf 56628003266595)) (lf 118211393167559) (lf 1612349146650951718)) (node (node (lf 1812111379) (lf 3359063) (lf 1812111379) (lf 1812111379)) (node (lf 401453) (lf 139654620758136) (lf 401453) (lf 401453)) (lf 1695823) (lf 1957999)) (node (node (lf 101715094462601) (lf 3342715) (lf 101715094462601) (lf 101715094462601)) (lf 99517816152213) (lf 188022797295686) (lf 3080313)) (node (node (lf 14966579355) (lf 15435874311) (lf 14966579355) (lf 14966579355)) (lf 516127) (lf 995415378645057692) (lf 3260681))) (node (node (node (lf 110512261243017) (lf 3391803) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786647049) (lf 128655343566906) (lf 26940786647049) (lf 26940786647049)) (lf 1477224663142137864) (lf 132506789404901)) (node (node (lf 46731190509587) (lf 3342687) (lf 46731190509587) (lf 46731190509587)) (lf 4228243495) (lf 16040714443) (lf 110621361578709332567638062)) (node (node (lf 10404369013426501156891) (lf 10201636888) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 136901614280857) (lf 119311441764505) (lf 876635)) (node (node (lf 1335331) (lf 12482723857) (lf 1335331) (lf 1335331)) (lf 1144019321196232862) (lf 105785658223678075989245982) (lf 3490067))) (node (node (node (lf 1417373) (lf 3457347) (lf 1417373) (lf 1417373)) (node (lf 128104984289417) (lf 126458065109076) (lf 128104984289417) (lf 128104984289417)) (lf 128107668906121) (lf 136905372803273)) (node (node (lf 117110136348821) (lf 3424615) (lf 117110136348821) (lf 117110136348821)) (lf 3288719401) (lf 1080978823360118928) (lf 140203773452495)) (node (node (lf 2214830101) (lf 15301910628) (lf 2214830101) (lf 2214830101)) (lf 103916399583387) (lf 12765570287955624935450) (lf 141304358887647)) (node (node (lf 55528088969251) (lf 16107044881) (lf 55528088969251) (lf 55528088969251)) (lf 55530236715075) (lf 6241787937) (lf 3522841)))) (node (node (node (node (lf 1335429) (lf 3408169) (lf 1335429) (lf 1335429)) (node (lf 6641602578041397330052) (lf 102265856147496) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 47833655337027) (lf 128108474179749)) (node (node (lf 927837191354318982) (lf 3342667) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167055019) (lf 131956697071716) (lf 129205167055019) (lf 129205167055019)) (lf 6241787981) (lf 130857655943338)) (node (node (lf 963857191877664902) (lf 3408249) (lf 963857191877664902) (lf 963857191877664902)) (lf 1482805) (lf 117112149942421) (lf 1153054011731804336)) (node (node (lf 4228128799) (lf 12482723847) (lf 4228128799) (lf 4228128799)) (lf 12685107381) (lf 51133398294605) (lf 3260675))) (node (node (node (lf 188423) (lf 3391797) (lf 188423) (lf 188423)) (node (lf 96218610196643) (lf 125356405981236) (lf 96218610196643) (lf 96218610196643)) (lf 963883583378350214) (lf 128108608643239)) (node (node (lf 10403094675) (lf 3490135) (lf 10403094675) (lf 10403094675)) (lf 11879686315) (lf 7449747535) (lf 62129856929839)) (node (node (lf 119307280490633) (lf 3408255) (lf 119307280490633) (lf 119307280490633)) (lf 846777897163571364) (lf 122610110881991) (lf 141303956185273)) (node (node (lf 8191210140627843104918) (lf 16107044871) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4228341807) (lf 8523604059) (lf 3195149))) (node (node (node (lf 237585) (lf 3277117) (lf 237585) (lf 237585)) (node (lf 1333091880732491784) (lf 116561655005256) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 119311039013063) (lf 136905372803303)) (node (node (lf 46732801155093) (lf 3473761) (lf 46732801155093) (lf 46732801155093)) (lf 11879702699) (lf 8781650092566125297862) (lf 132507192090831)) (node (node (lf 120407060603027) (lf 12080685108) (lf 120407060603027) (lf 120407060603027)) (lf 136351858458776) (lf 136903762026697) (lf 17248788669)) (node (node (lf 11208532131) (lf 14227767313) (lf 11208532131) (lf 11208532131)) (lf 4094042145) (lf 140202699612367) (lf 3227925))) (node (node (node (lf 253969) (lf 3227973) (lf 253969) (lf 253969)) (node (lf 8560081976655523119240) (lf 139652204838996) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8560262138234951729288) (lf 9150666052579048063176)) (node (node (lf 7822230220957885309060) (lf 3178861) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 7583703085) (lf 14698586323) (lf 8855513644349823500462)) (node (node (lf 6241361941) (lf 15704563818) (lf 6241361941) (lf 6241361941)) (lf 855787295844221098) (lf 121510733439179) (lf 140754603065566)) (node (node (lf 29140078370853) (lf 17046683665) (lf 29140078370853) (lf 29140078370853)) (lf 55530505183301) (lf 1585318752055590944) (lf 3277083)))) (node (node (node (node (lf 89070240841860) (lf 3522857) (lf 89070240841860) (lf 89070240841860)) (node (lf 8412526040113757855876) (lf 119858042454056) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 56630687899719) (lf 1044961022799544484)) (node (node (lf 401425) (lf 3260753) (lf 401425) (lf 401425)) (node (lf 1053944579064430763) (lf 131956831289446) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 761933) (lf 7584178253)) (node (node (lf 13745439023113) (lf 3506553) (lf 13745439023113) (lf 13745439023113)) (lf 169328347742228) (lf 121510330671253) (lf 1153054011328954544)) (node (node (lf 6375596055) (lf 14227767303) (lf 6375596055) (lf 6375596055)) (lf 12685058205) (lf 12839352759550854397980) (lf 3449251))) (node (node (node (lf 1237127) (lf 3522869) (lf 1237127) (lf 1237127)) (node (lf 783718705347707014) (lf 136351522422836) (lf 783718705347707014) (lf 783718705347707014)) (lf 1646665) (lf 127008828350631)) (node (node (lf 12013723795) (lf 3178845) (lf 12013723795) (lf 12013723795)) (lf 12685025453) (lf 7449862223) (lf 69826572574799)) (node (node (lf 7969822190145161576596) (lf 3539327) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 846777897163456660) (lf 122609976533143) (lf 140754200363192)) (node (node (lf 270367) (lf 17046683655) (lf 270367) (lf 270367)) (lf 8523341855) (lf 6376054815) (lf 3326221))) (node (node (node (lf 630829) (lf 3408193) (lf 630829) (lf 630829)) (node (lf 128104447402121) (lf 126457259802696) (lf 128104447402121) (lf 128104447402121)) (lf 119310502125705) (lf 136904835915945)) (node (node (lf 99516071190675) (lf 3375461) (lf 99516071190675) (lf 99516071190675)) (lf 11745452199) (lf 5436448841) (lf 132507192058031)) (node (node (lf 120409073901723) (lf 13422862408) (lf 120409073901723) (lf 120409073901723)) (lf 4094124075) (lf 1117012018962530504) (lf 1802428)) (node (node (lf 11476983971) (lf 14630469649) (lf 11476983971) (lf 11476983971)) (lf 1441185969645944864) (lf 1144036915530088654) (lf 3211543))) (node (node (node (lf 647199) (lf 3227975) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 128657222615126) (lf 1400875) (lf 1400875)) (lf 12175328513094859710530) (lf 9150666052579047833768)) (node (node (lf 2080579607) (lf 3285391) (lf 2080579607) (lf 2080579607)) (lf 132503030849705) (lf 14698569875) (lf 1974385)) (node (node (lf 10537361557) (lf 16644087928) (lf 10537361557) (lf 10537361557)) (lf 855786745484361882) (lf 122610245066907) (lf 140203706269886)) (node (node (lf 88253503491431971867082756) (lf 102264782405656) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 97926681079912863791333380) (lf 15772459235) (lf 3391779)))) (node (node (node (node (lf 303109) (lf 3309867) (lf 303109) (lf 303109)) (node (lf 3154452519) (lf 131952670539816) (lf 3154452519) (lf 3154452519)) (lf 56630687948871) (lf 61029808136231)) (node (node (lf 1450129) (lf 3424597) (lf 1450129) (lf 1450129)) (node (lf 3288703019) (lf 136355146301546) (lf 3288703019) (lf 3288703019)) (lf 14027432133) (lf 7584129101)) (node (node (lf 1261021641035644936) (lf 3195259) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 101716973740197) (lf 990909030104334484) (lf 15168323762)) (node (node (lf 12819112095) (lf 14630469639) (lf 12819112095) (lf 12819112095)) (lf 4228341807) (lf 14832853197) (lf 3383707))) (node (node (node (lf 40134926082057) (lf 3473719) (lf 40134926082057) (lf 40134926082057)) (node (lf 1384489) (lf 117660227125306) (lf 1384489) (lf 1384489)) (lf 1477224663142154308) (lf 8781695141208057757862)) (node (node (lf 7748434236364146507923) (lf 3211615) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3288719403) (lf 14966989007) (lf 61030076833839)) (node (node (lf 1269787) (lf 1187845) (lf 1269787) (lf 1269787)) (lf 20804059158) (lf 999917878962077846) (lf 1153058409375531192)) (node (node (lf 270361) (lf 11274616849) (lf 270361) (lf 270361)) (lf 139650796044462) (lf 69825364451415) (lf 3260687))) (node (node (node (lf 1679505) (lf 3522881) (lf 1679505) (lf 1679505)) (node (lf 128105521160357) (lf 139651399532616) (lf 128105521160357) (lf 128105521160357)) (lf 128107668906181) (lf 132506789388457)) (node (node (lf 117110136283283) (lf 3506533) (lf 117110136283283) (lf 117110136283283)) (lf 16040452263) (lf 101553901283135817486237712) (lf 131407411994831)) (node (node (lf 981886983818403986) (lf 14362386518) (lf 981886983818403986) (lf 981886983818403986)) (lf 105016045559979) (lf 1117012018828214424) (lf 8523735103)) (node (node (lf 15235113123) (lf 15435874321) (lf 15235113123) (lf 15235113123)) (lf 5033730115) (lf 1144036915261587614) (lf 3408153))) (node (node (node (lf 1433745) (lf 3408201) (lf 1433745) (lf 1433745)) (node (lf 10994736881380318609451) (lf 125358956118106) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 129207314784459) (lf 7449960523)) (node (node (lf 5838659603) (lf 3408241) (lf 5838659603) (lf 5838659603)) (lf 1080961229026295952) (lf 186923151433796) (lf 7583965233)) (node (node (lf 12684894365) (lf 1105937) (lf 12684894365) (lf 12684894365)) (lf 4094124061) (lf 999920078253867162) (lf 17249018097)) (node (node (lf 125905424130211) (lf 119856968712216) (lf 125905424130211) (lf 125905424130211)) (lf 125908377215173) (lf 15772442787) (lf 3227941))))) (node (node (node (node (node (lf 548899) (lf 3227943) (lf 548899) (lf 548899)) (node (lf 125905692598437) (lf 136349643374616) (lf 125905692598437) (lf 125905692598437)) (lf 1026937276964839556) (lf 128108474425541)) (node (node (lf 1433759) (lf 3162443) (lf 1433759) (lf 1433759)) (node (lf 129205167038635) (lf 139652607492186) (lf 129205167038635) (lf 129205167038635)) (lf 1679437) (lf 129207851638955)) (node (node (lf 118208171532435) (lf 3539313) (lf 118208171532435) (lf 118208171532435)) (lf 12550824099) (lf 119311307530389) (lf 141303419314385)) (node (node (lf 1302559) (lf 11275395112) (lf 1302559) (lf 1302559)) (lf 11658617006051033448476) (lf 6241869909) (lf 3219847))) (node (node (node (lf 1613957) (lf 3260721) (lf 1613957) (lf 1613957)) (node (lf 6912532515) (lf 116560312827956) (lf 6912532515) (lf 6912532515)) (lf 127007486189767) (lf 1612349146650951718)) (node (node (lf 1812127763) (lf 3408215) (lf 1812127763) (lf 1812127763)) (lf 4094009381) (lf 5436465227) (lf 62129856929895)) (node (node (lf 119307280507017) (lf 3416479) (lf 119307280507017) (lf 119307280507017)) (lf 103916265447573) (lf 188022797295638) (lf 3080313)) (node (node (lf 12819095703) (lf 15436144742) (lf 12819095703) (lf 12819095703)) (lf 1040447) (lf 1826911) (lf 3293449))) (node (node (node (lf 6198790635083801870468) (lf 3440955) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1333091880732508196) (lf 131953878499386) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 119310502125765) (lf 136904835916005)) (node (node (lf 46732801122323) (lf 3375457) (lf 46732801122323) (lf 46732801122323)) (lf 7449468967) (lf 14966972615) (lf 110621361574202983892762670)) (node (node (lf 102815008792731) (lf 11274616837) (lf 102815008792731) (lf 102815008792731)) (lf 136901614182553) (lf 136903762043081) (lf 876603)) (node (node (lf 2617548835) (lf 12483436602) (lf 2617548835) (lf 2617548835)) (lf 4228358193) (lf 122610245099727) (lf 3522835))) (node (node (node (lf 1679517) (lf 3490115) (lf 1679517) (lf 1679517)) (node (lf 128105521160329) (lf 128657088397396) (lf 128105521160329) (lf 128105521160329)) (lf 8560262142083443769540) (lf 136905372803241)) (node (node (lf 6641530511650192507012) (lf 3457383) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 62125695688745) (lf 1080978823360086160) (lf 140203773452463)) (node (node (lf 4093911069) (lf 15435874309) (lf 4093911069) (lf 4093911069)) (lf 105015911276715) (lf 122610379350227) (lf 141304358887615)) (node (node (lf 29140078338083) (lf 16107315312) (lf 29140078338083) (lf 29140078338083)) (lf 46734412128323) (lf 193520355475536) (lf 3162395)))) (node (node (node (node (lf 1204359) (lf 3424553) (lf 1204359) (lf 1204359)) (node (lf 8412490009117514285188) (lf 109962437656616) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 56629748359235) (lf 127558718603460)) (node (node (lf 1187857) (lf 3440975) (lf 1187857) (lf 1187857)) (node (lf 129205167022243) (lf 136354743648356) (lf 129205167022243) (lf 129205167022243)) (lf 663629) (lf 129207784521898)) (node (node (lf 963857191810515078) (lf 3424633) (lf 963857191810515078) (lf 963857191810515078)) (lf 33538661720085) (lf 121510599237829) (lf 1085498367650955440)) (node (node (lf 6375612447) (lf 12483354682) (lf 6375612447) (lf 6375612447)) (lf 12685107373) (lf 51133398294557) (lf 3326211))) (node (node (node (lf 319495) (lf 3424565) (lf 319495) (lf 319495)) (node (lf 127004935774371) (lf 126455917625396) (lf 127004935774371) (lf 127004935774371)) (lf 1035941177416278150) (lf 131407277777095)) (node (node (lf 12013707411) (lf 3539287) (lf 12013707411) (lf 12013707411)) (lf 11611234469) (lf 5302214727) (lf 69826572574823)) (node (node (lf 119309428007061) (lf 3441023) (lf 119309428007061) (lf 119309428007061)) (lf 846777897163571348) (lf 122610110881943) (lf 141303956054201)) (node (node (lf 1318945) (lf 16107233392) (lf 1318945) (lf 1318945)) (lf 4228341791) (lf 6376087583) (lf 3244301))) (node (node (node (lf 368657) (lf 3309885) (lf 368657) (lf 368657)) (node (lf 101716168335525) (lf 117661166649416) (lf 101716168335525) (lf 101716168335525)) (lf 128107132035271) (lf 132506789404873)) (node (node (lf 46732801187861) (lf 3490145) (lf 46732801187861) (lf 46732801187861)) (lf 11879702695) (lf 1712209) (lf 132507192090799)) (node (node (lf 120409073885339) (lf 12482723845) (lf 120409073885339) (lf 120409073885339)) (lf 136351858360472) (lf 119311307448473) (lf 2097372)) (node (node (lf 11476967587) (lf 14228267092) (lf 11476967587) (lf 11476967587)) (lf 1441185969645944864) (lf 140202699612319) (lf 3277077))) (node (node (node (lf 385041) (lf 3342661) (lf 385041) (lf 385041)) (node (lf 8560118005452542083208) (lf 119861129461846) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8560262142083443769480) (lf 9150666052579048063144)) (node (node (lf 1237015) (lf 3195245) (lf 1237015) (lf 1237015)) (lf 7583703081) (lf 14295916691) (lf 9372026984762365821102)) (node (node (lf 6241624093) (lf 16107044869) (lf 6241624093) (lf 6241624093)) (lf 855787295844221082) (lf 121510733439131) (lf 140754603065534)) (node (node (lf 55528357437477) (lf 17046839422) (lf 55528357437477) (lf 55528357437477)) (lf 55531042054213) (lf 193520355377184) (lf 3326235)))) (node (node (node (node (lf 1089541) (lf 3162411) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 125355600674856) (lf 1368103) (lf 1368103)) (lf 47834057990211) (lf 125909249589412)) (node (node (lf 663569) (lf 3342673) (lf 663569) (lf 663569)) (node (lf 1053944578930204834) (lf 136354877866086) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 14027432139) (lf 7584178221)) (node (node (lf 18143619768329) (lf 3539321) (lf 18143619768329) (lf 18143619768329)) (lf 1387141674136010772) (lf 990910679573217476) (lf 1859795)) (node (node (lf 6375858207) (lf 14228185172) (lf 6375858207) (lf 6375858207)) (lf 851282596235411612) (lf 121510733455565) (lf 3482023))) (node (node (node (lf 1368199) (lf 3359031) (lf 1368199) (lf 1368199)) (node (lf 1035920284480454790) (lf 139650057355316) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 44535120453701) (lf 131407143297191)) (node (node (lf 14161207443) (lf 3244381) (lf 14161207443) (lf 14161207443)) (lf 12684992677) (lf 100949364644900102929465414) (lf 69826572574767)) (node (node (lf 7969822186296669536392) (lf 1105925) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4228177943) (lf 999917878962176198) (lf 140754200232120)) (node (node (lf 2214830105) (lf 17046757502) (lf 2214830105) (lf 2214830105)) (lf 140200551866543) (lf 8523604047) (lf 3162383))) (node (node (node (lf 9887797121271134814212) (lf 3440961) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716705222821) (lf 128656283091016) (lf 101716705222821) (lf 101716705222821)) (lf 128106595147913) (lf 128108608430249)) (node (node (lf 117108257235091) (lf 3391845) (lf 117108257235091) (lf 117108257235091)) (lf 12819226795) (lf 62127843418185) (lf 140203907735759)) (node (node (lf 120409073868947) (lf 14227767301) (lf 120409073868947) (lf 120409073868947)) (lf 4228341787) (lf 977398781112287384) (lf 17181671612)) (node (node (lf 12013854883) (lf 14630920282) (lf 12013854883) (lf 12013854883)) (lf 175926021586976) (lf 1004422578034032798) (lf 3227927))) (node (node (node (lf 647215) (lf 3260743) (lf 647215) (lf 647215)) (node (lf 25841543503907) (lf 131955757547606) (lf 25841543503907) (lf 25841543503907)) (lf 12175328519692063703115) (lf 9150666052578913616040)) (node (node (lf 47830836387863) (lf 3309935) (lf 47830836387863) (lf 47830836387863)) (lf 132503030833321) (lf 981902380739747986) (lf 7584211025)) (node (node (lf 12684861595) (lf 17046683653) (lf 12684861595) (lf 12684861595)) (lf 1548349) (lf 122610245001371) (lf 17249067257)) (node (node (lf 88255274378863047984037892) (lf 109961363914776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 97926681115943859833552900) (lf 15369789603) (lf 3522851)))) (node (node (node (node (lf 565253) (lf 3457327) (lf 565253) (lf 565253)) (node (lf 56628003282983) (lf 136350717116456) (lf 56628003282983) (lf 56628003282983)) (lf 98530627489893313900199942) (lf 196819964190790)) (node (node (lf 1712273) (lf 3473749) (lf 1712273) (lf 1712273)) (node (lf 3020251173) (lf 139653681234026) (lf 3020251173) (lf 3020251173)) (lf 14832771277) (lf 7584129069)) (node (node (lf 1261025489527685128) (lf 3219847) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 101716973740181) (lf 990910679573102740) (lf 2039929)) (node (node (lf 14966595743) (lf 14630838362) (lf 14966595743) (lf 14966595743)) (lf 4228341791) (lf 14832853149) (lf 3178761))) (node (node (node (lf 79790579942186610048679940) (lf 3506487) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663461) (lf 119859250413626) (lf 26940786663461) (lf 26940786663461)) (lf 12101424440460528091144) (lf 1044962122311188646)) (node (node (lf 1220629) (lf 3244383) (lf 1220629) (lf 1220629)) (lf 3288719399) (lf 16040730831) (lf 69826438291535)) (node (node (lf 32437673631771) (lf 1089553) (lf 32437673631771) (lf 32437673631771)) (lf 170428463366166) (lf 999917328870719638) (lf 1040491)) (node (node (lf 88521290514576) (lf 11275477032) (lf 88521290514576) (lf 88521290514576)) (lf 139650796044446) (lf 52232909938719) (lf 3293455))) (node (node (node (lf 1286277) (lf 3547567) (lf 1286277) (lf 1286277)) (node (lf 128104447385737) (lf 117661971955796) (lf 128104447385737) (lf 128104447385737)) (lf 119310502109321) (lf 136904835899593)) (node (node (lf 99516339658901) (lf 3539301) (lf 99516339658901) (lf 99516339658901)) (lf 16040583343) (lf 114912858317001) (lf 131407411994799)) (node (node (lf 1286173) (lf 14630469637) (lf 1286173) (lf 1286173)) (lf 105016045559963) (lf 1794139) (lf 8523604031)) (node (node (lf 8338730055520019054755) (lf 15436226662) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1450199766641705027) (lf 6376104017) (lf 3424537))) (node (node (node (lf 1695889) (lf 3424585) (lf 1695889) (lf 1695889)) (node (lf 102816082665643) (lf 126458467762266) (lf 102816082665643) (lf 102816082665643)) (lf 129207314800843) (lf 7449960491)) (node (node (lf 5838725143) (lf 3441009) (lf 5838725143) (lf 5838725143)) (lf 1080961228892078224) (lf 186923151433748) (lf 1657386792661942320)) (node (node (lf 14832378013) (lf 1187975) (lf 14832378013) (lf 14832378013)) (lf 33539064504365) (lf 999920078253801626) (lf 141304291852528)) (node (node (lf 99517413499043) (lf 125354526933016) (lf 99517413499043) (lf 99517413499043)) (lf 125908377247941) (lf 1053968771944571042) (lf 3309861))))))
set_option maxRecDepth 524288 in
private def p2115161 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x20b43c9880d0efa30fc4b74c13803e00642a8855312ae254c6098bcc990b197c6244c139136227c3c9879710fa236c609844499071b2c59c4beb803a00645f54c81833e06fa63fc9271019304e6398c1298fb0bbc1d383d096cb2d942924c7b922222a263cc5b315d214925fbc92b11492f9e3308bf512c6254c61a8c1117cd2f865fa865317ee2f825f5cbeb049131de00e8019187d31d615b8330987f0bbc1264be18cbe30fc5f04c738cb2312261fcc3f12c52eb600e801b0e861d044a7895f175a0e34392890d0f26226c5e68c6912ad212e48f884a98e30e4c3a84c6f882a187a625c5f50e391f8e62587e312e531b60ab80bc98d70e34634c5990ea91f8e392801b003224543cc87e31899319e00e801b17513196104865d18c717d43084c61803e00646214c5f84422f0a3e0c33707ad1e4603c87910f81312e07c8c4a98bb0f5c62dc6fb0bdd316626d85ee98af2384495887a98ab0c64629c3770ea1314638c868a989703bc625895a989f055c2c14c4d837a0482625c937003e007400d8019002e06f409087dd0fbe1e4c3ca882d1136235c46583150a02252c4ab84eb0a862d0c2d385eb0b0a146406e801506061c742fb8c49986a258a60fcc1f0a05311e44d8c45924e23225fcc5850e9d2f9e43e880d003e007400c8bf9049211144a384db17cd310e26d844498830e343aa4c3f985a30d261ec15706e920563cd8814901f24444074c3b92521e7446a860497472e8c5a34c398b6e1d8a61bc06b07fe185a61ac01f003a1812619c6af0c3d30c620a8622985f1abc3104c2d98222032615c5d118531b943b64c27885218e2612cb8d118d308e60a87dc97631dbc5d8877098430b6c0464c1f913a30762f88c1b8f2a232a60cc64d0e65305e60a885497c3007400c866b17c13056493882c97f3007c00c8bf9088a304e26d896e9823249c46b4c0f958e202a606c8d10fc5302e37b85f098132d2c4634c0797f61c8a602c6650e65300e1fc8516980320dc5ffc92b10a52ff63ca890e8fcf246c3f34bfb921e244442b4bf98c9a199c5fbc9670442251a5fac66b17292fce0d583c297e316145f7c3770ea52fb6180836e8fd3247c3f44beb803a0064110824d12ce0bbc326896e97d30f5c37e85ee97cf199c4b74be5871a0dba5f1c32b0c2d2f86124894697bf1be41e84bdd961e18825edc3ff00d52f66280895697af1e5c4084bd58b8e11fc2c14bd38da21dba5e8c5a10e9d2f3e2a18738979b007c00d85009797150c5e4c4eb0a752f1e563882a978b169c29c4bc3803a00645e0cb5704912efe2e5853e977b0e343a84bbb86722ee65aa8836976f08243084bb58d4a18ea5d9cb17062120d63cd88349763174c36c808c975f2eac44d4bad9752252a5d5c793121a1c925d4c727121a249c4168314974f1e644504ba58f26235c3024ba38a022e8646d8b9f9206227a5cec31511422e6e4688832973321f45cbc92711352e561a1873897270c543028b9195fa20c25c7c3fd0c312e36495892896a7007c00c8b5312a61c9c489879711021104205863f0be62e2e5c2896297131ca430f8b879696242a5c2c01f003a2e0e3028b1996321c9a5c0c5c90a7d2dfe209861e96fb2204481891296f72d5449448079212201a5bcc79d10852dde00e801b06292dd62148b5896e709345abcb5710212dc61fe847096df2dac4094b6d8c8e1cca5b5c79911052d4e00f801b16a610a44868b590f26255c44d850096d315343994b67883a149425a861e96cb22a4488892e96c710a431f4b618f7621d6484887496a72d445a94b5f882a11022ddc5bb083a14925aec5f315552d6e205861e96b313ac2a0853a96af1e5c489872696ab1e744858726962f1c9c58b882c96a71ca44b94b518852194c2a3863f0e2e14ea5a7c221062a188c5a6c82b169724ac4704b49894201aa5a3c3ef0c092d1624d874e968713ac2a185389677132459d4b418dce13240464b3f851e1a4259ec22f0caa18fa59dc2df01192ce63bd876c966f17ec00a4b3585120dd2599c7650e9d2cc6177822103e22cbe310824711c22cb6495880a96570d7c3a94b298e360d8c2be4b278bee0052592c27f06e12c8e1dc83b701192c861f084fc963f17dc38e4b1d8dae2c6e3bc876c9633235c58bc92712192c5607f80fd157d2c4e19c8621162320f4587c90311cd2c363db8078961702f4584c0bf09fd2c1e1dc85d30ee92c1605f831496071eac57a4b0186de06ac2be4aff82ae15f257ec79711b52bee07c833a95f30fbc27e4af784420ce2574cae911492bd634f805695e71d943a84af18f2620b41894aef8bf21c72576c0c709fd2b8620a83ef15c22bae27e8ae98f3a2262573c6170c1e19841064ae590562b8e3ce8ae1914a1492565c00903e62b2a56fc4f500292b762ce806a95b70c1c184801495b31ddc3b84ad78e46242c486879d0f26238441686210622085c0f081de95ab1ee43c3c0570f0e1eb2569c6a70c412b463c08008959f17f400a4acd80122b2e02b878112361eaa564c90b158f24ac41b4ac5871e1d52561c47f0b9a15ea560c4290a6d2afe1138229157b002403c8785123e1ee255dc7b900f12ae605f80bc956f13cc00a4ab5845e18fa559c1e10c2d2ac606e851a955f1c6c27780e3002a2ab60fd833095570ff43074aa981c6146a553c023015a05d40ac807b00d5) (ReplayFast.packedGroup 6 0x13fc2c286931ad3279c6b3cd531a29359605f855101c614444f589c30e4224343c9882d1ac70c646b0c3770ea9357e1a187349abb06cc2f74c7f813e027463f87110c9a1a946adcc6f13bd355e0de8c588a0f141c08889e300fe017402c89410d26279c6ab877d13d606f4392890f0f2a232c3aa85850a2216942f580e90ab213c42d380ad1ab3120c2c14d578a0e1d426aac7790ea1141e08885069aa71de43a74d51962e0c626a7c93507a61e6e3cd885c8a0f278c03f805d00b225043a38745138e275c1c680ed01ce144428380ad1a93120c2c04d1f8d72187a67dc377017e0c9c18c89c29757278c0f08cfb0f26238c5d589eb1a9e35244df81f11386347c180838d0659353e5d58d2713d5353607c89ba9a970fbc6214d49813a02641348273042e199c32a89e715a6277a5d5cbab19f5351e35c86209a8b1a943104d43867208fc1e84d4187ca10342204d3f81f2047269ec0f91a770e6c19d4ca9837a32a269cc60309f934de2c287549a6b16141f0851c9a6708843114ac98e4e2b2419d4d3187de1402697c64d0efa1cd2696c3230ea934ae19d811f1a5320dc49587da9a4f278c39787311a3134963268cd49a471df43a74d218602347e3a389c69a3b1ddc3a74d1b8b321d3a68cccdf19b1345e2a3854313960fbc4e74d158e7e27ba689c1b70192046a688c009100a1e1648f87849a1f06f41ec4d0d83762b5656a80789a1703e42944d09854e0a841ec4d0781f20cf267dc9e319f63362682cc57087933ee67d89e30e7e3402681c1b5074a0f5a680c77913dd33ee4f1860319f61d3a67fc62116ab2d544704cfb913633ec2cc874513ad33f6064831299f7161467cc4fd139d33de066850099eb06f42f74cf386f20f4a678c379062133be3bc871099db276c675ccd913c533a632b863899cf1b443884ce58f56015a671c6f30e2133860f88b4699bf027c04e871499bb1a4c4f38cdb8da2187c4ef4cd98d26279a667c5a70b5a333a66bc26d137d335604f809d0da21c3a669c5531376334606684fe999f15ec4eb4ad18f062b42666c4150a49332e39080cd199324545d384fe998f03341894cc588d6272a5eac4f117a9330e38e8cb70ada1d3a443c91b110d330624c8406997f13b42be4cbd816a042265dc2330c7d32e6119863a996f2d142404b7388562dca65ac4a1080132ce250840699631b543894caf806a00e429f899a98ff027c38a4c558be618525ecc03d02412f0e53d854314d92eb627885830af614fc059859f02b12b762cf8adc9717109c31c4b5f8e2e146a557cc7f105920465f08aaf1716251c5e1895317b2256c00e80190e4e244c3cb8811049a0bbc4b7801f110211142678b5f12ce0b8c5d6871097b32f845e189530fc6250c077801f00360064394890d12261e4c3cb889b110211042058bd9179315145e44bc397c22abc5e1894b003a006c62a87249827193c31d4bc397c22e2c4a387e31286007400c8c9b12ae153c0718727121a244c3c9879711ae2044124824d04420bbc4b3896f0c9e2f0a5d6c6d1175a25da5c5cbe117161f8c4a1834117c2326c4ab80e3003e0074392890d0f26235c6098937002e08241988cad860a32ae181801499530e6c1e94c55921a1e4c4168c54994f07f4652c5f70c21328e64d895699431e4c46485ea993f1c5c3084c9d975e14025cfc881173e140264ccbfd0e4132064818880955f2f845578b8b98ce252a5b9c6d30c712d4e2f9860e955f2f843f18943003e006c5578725121a244c3c987971136220428089570a9e254c5d68c61190225da557cbe10fc6250c077893d126e007c00d80170e4a243448789130f261e543cb889b11962204280895701c62d4c4ad8bad12ee2dcc09b8135035e32645c5895300962d7c55789670a321614250817f00d631842f8896f099e1b4417b8c878ca21c3a5c5cbe107fa2e2a5b9cb7319031de44b74c5f86022bba5a9c01f00362f84392890d0f26226c2808957121e1e5446587e3128632046438341128e317c5a9896696e72f843f1894306822dcc4a34c9b975e2f3264cc1af0a36147c276858512be325e2d485ea992b102c3214c818fc6250c07180ef127a24dc00b84eb0a7614e428d85190892131c250842f0806192c025813302fe3202649c2030c2132461cd8c8f842e0ce25afc01f00322d7a646c2c307ad322639187991229321e3f1894301de038c27581350a3214e40d785850b4e17aa639c2b700d52f0e00f801d1786304e3028962978724dc00b85f307fa185428d820309de00525a9cbe101de2f0c10b8b5296e7007400c82ef16e52fae3cc88dc97c325cc3f1894317c2007400d8c73182631dc4a58315105a1e4c39b880d068e2fac4a34c77868a1cda639c01f003a006c5f3894b062a20cc3cc8733114232325f3c3450e692f864b9801f003a006c6438be112960c544168c7310612f864b98c8718ee1cb439587e3128603bc49e8937003e006c00b8be10a02255c071813717ce012a63bc01f003a226c44f8c738f261e5c40688db18e618144b789630cc231dc4a34c87990e3222646c55117b132264b987e31286007c00d87390aa2154c2a5895712a6256c28088990f3a22944948c8912ee0e9c39f85b312d614943b1840b082a1a944b38c8b8bf218e2644c77712e5321e4b987e31286007400d8019068a0d1c4a58947062a)) (q (ReplayFast.packedGroup 6 0xe9c3b14ddf8efa193438a4ddd813e02743874ddb813e02743be864d0e25376632c87149bab017402c85a50ad615a43c584f10b0a27bc37a89cf0b4e01fc03e873f13c637544f58dd9139637144648793113613f41f083ef13b617d430786890c8e1bc26ecc9ef0e86271c39f89e3139e37444ef86af1ba2277c2a3809f01323764234846f07c2372c6ebcdd709f937664bf8941081614d456d871d159e02f405f84ff0c3e375e5a588989bab1c9460d8743138e1cfc4f1852112f6023c485890d121e1e743c9879511c224a444d88cb09fa179c2698dd513be1abc3b186210c3e0b141da83db083e2d865b080789bab25fc4a085f91ba72b6c38e4c1b9b8a306c3904dd1813e026421486530a8e11ba6e7c5470e71373606683149b9719ac4df8dc9844218826e2c4db0bcd37063a089d69b7b0ce4497883b922220ea6ddc92f1b3b2444472484383e20c445c88b468f3317e4344478b80fe01ec2ee807b00fe175c2b48d9d0b4e1e646dd878b0e3225fc4a08adb00fa016c4e382910e8e1a3c4f1478b9b3a15644e789eb0aaa01ec03f85d70abe274c2d38585013602644bf80591282004c0e28307060603ac4e3810f02621c944e1897b127a027c04c890b121a243c3ce87930f2a20dc42188a51136215c293852509fa13fc05180ff08160f6c1f080cf001211ac3c4878b0fd6206c0a189c306960e6c1bc86690cae0ce41e8835913ce277c114874705da09ea6ddc9cf13a6161404d809900f625fc02c89410eee37046de8013060603ac4e1810f026226ec6dd85569b7b1ddc39a89d30b0a25fc4a08dc513b6235c6e486db13be2b844e58553137636f400a4dc98e3201f402d876f0d220d9c1484dc58e32274c4bf805b1282191c32f865913be272c4f3841509b61494452879d10f610f41f08015060a2b9a6e0c719139e274c03e897f0e6237042a98be7068e272c6e18dc5046a372430889da9b932b841f789df09fa18fc44c8dc788162b8a6e2c9cb0e32274c4e7807f12fe075c21686110c7e276c57089de9b87016c4a081d1041937064e789d31376155c6dd89c30602271c6dfcd271b7234f26dec305138636ee6c48cd29b7322b46ccc8d1107d1e666cc807b00fe175c2b58d9d0b4e16143cc4db5825e04a405e4d95802617fa3ccc71d13a601ec4bf8db513d61ddc3cc8aef0be62cdc4ed8507017a235c39a812902191e664e789d300fe25fc4a089df0f3217dc21980151b2a272c2ab84150a4a2294455879d0f2e226447384ff017e02f409487350cc2188c11089be9b2b027c04c85530cbe26ec23581bd07c213f4650cca111351e664ef89cf13a6276c57089cb0aa636dc4dd87310cd619940de89bf13ce0bbc2f588c9119e1e4c3cc889b10b613fc1ec83771b2936de04f809900fe25fc02e89410866101c2354db5939e274c392897f1282242c486890f0f3a1e4c3ca88a51136232c293852509fe13f42f385eb01de028c05f83db091606ec05e8acf002a278c4bd893d011e07142fb800913b61e043c18da58f561a6c02b4b3792fe250459b4d9d939e36944f58d9d0b4e161404d80991b6226ec0998db3817e332666487249b6306f439285eb1837306c4874da580fe01ec6d287770bb936966d287369b5f102c04f8099082a272c32f846913b60f846d6c1f10c0936ae177824a9b4b36744e985a70b0a01fc03d85dd0eee36944e183451b5326ec6d3c0f9037a149c452879d118e17aa6d2c9cf013602646c589bb026602fc27f88a10f3220cc6d0cc53062536762d3807f00f625fc2ee8d9d13d61ddc6d0810c9b47366c4f54da181de274c04d809900f625fc0878013015602cc05a813b068e26fc6cf883f0f3222b42934d9f80fa016c19e833b04420e641d3839b13be27bc4e3876f06ea1b6c1494d9d81de274c6cdcc890a4d366602e80590ace16926cbcbf71215365605f80cd065e270a6c9c60f13b536463a289e29b1f01ec02c80bb02b5322664488ac9b0f1e740778d86816f026c04c807b12fe04cc05b810e9b1b01644a080b101d5362e06684ff1b13226407c879d1b0f22942934d779aee0c4a6c2c07f00fa016c3b7876d0ea21d3c6c2835d0522076c0ee8cc30d11361603f805d0d1a360e2b484809b0301f403d8d75871a0eea690c09f013a1b2c3884ce393c6235c3498d7499bb1cfc4f148d793c6338c5d589e311ae1a4c4f3866513962d1c66e89ce91af23543ce88d70cca31fc4e548d78e561d3c2c289e711ae1e4c4648d21139e15342cc89cb13ae35fe26d8d7d8b52179a690c58511b61e5c44f87310e56141c4f1860100fe01f402e805b00b2250427c84fd0b4a0fbc4e586530cd6334c37689c30eda34841988567041e074c38e4ba393c62e8c6bd866519b135ee6b987771a32278a6bcc6a50c3d35de5fb882a9ae734544f14d7189ea05626b5c40b08d5338e3498ce313cd2e8e4e589e317562e8c4e78cdd19b1349e07c852699bb3374671c9e3013e027403f807d1ae61cac3268ce299bb349c4f1809f013a1dec39a864d13be105438886a51aa633742cc88e713ae1e5c2d488ab0a4931fe3bd88e118fd3596352876c8a0f2eac05f8507137635944e78d6b0aa635c26bac9e71ae71df468c4d7193962e8e1f78ba29adf2c645a34d6b9ad627aa6b6c92b105535ae4f18bab0a0e26ec6b280bf139e1c8448687931136) (ReplayFast.packedGroup 6 0x17d42f986ec8a0b275c68c810d00ba01643c585a5160a277c4eb85851cba183c324862f139639542824e5d821a017402c878b0b4a2c144ef89d7128225fc2c283fd0a12272c38e85050a6e14e431780b50c22074400a450593a616a42824b0580b201742d2807f1c8e01f430d86ed13ce04344eb878b12fe161472e89cb160a10bc284853713a6398e2d48e61882a371472fce130a492c164e589e70e3e183c30b867503c208244e18721183624342d4892713a620b42758b050a35397604f809900b625041fe860f0c2e11a43318e59041a25044bf807f086600542758e5b860a1c7272cc07f00ba073c240868e9c8f275c72386cb1a31395e32d8aaa9bb3027c04e877d1bb139562758536973722845cd83129ca70fbc728cbaf09f9356e3b686a51ab6393e36886db19d5393607c8d27074e36e419d44f7802613da725cac7113139265de89c69c8f36444eb4e458c96183a721c33b162a0ce23ddc7bb00f1390620a85289c7f10546854e398be636a6322860e821b275c3c5805900ba16142d2810d0a8a153c2a889d3139627ac2d4874113de1416393890f1222232c6e289e70ef238e43b6410d821a161428289eb0a86274c2d48da89c7b232c48888a91a4d38ee32388d713b536a62a18da913a538e635286d113be38de20a8e358a4a22ac48188e70c3d14164dd85850a0a279c394890f1c5e24444e988cb0a82272c719c4db19b706f42f845058e8227bc4dd85050f161de439489131206239c71789d30a7e1db420586a519b538be485892b114a368e2d48d26821b043468cc74113dd2c3665e871c821b14143c58585021a271c6d185410a8a150c4e589bb13d62c342d585af1c661db471a871d1c5e277c31486db0be6278c68c89da9c6b01ec4bf8cbc9c671de439489e7121e136c60ec1bd183938be3b8876d07321a94077897b011e01ec4bf893d0212028419d883d1206239c310861f081e2afa6d1c9d30b5203bc29388ad11a220fc69d410d8f160434467cd8f0ee10436077807b12fe233c4e9810d0b5215446d148cf873203bc2a18ac913d51e7646888ce816f0e643c5872512161e7441b88a5016e38bc4e98e319c4a14e2717c585013e026c04c85a91b62149c2928c1b137603bc2058de5139502de2c2850b09d602dc4e989bb1c5b16a46d84e2b89d62b02714c1571ab12c9e59389da9c3f11a44e54d8f8ef2363a3cac795017e20bc1894d8f8e9a1e2c03e807b00b601643ba8e2706da0dbc710815b1b1e004c70f871c9c4315bc0ab8e210e39389e4bf894115b53896077833a9c471a142414e2180fe01f44bf8941166e2b3c3764e1f8d060a4a70ec1f1137d386e04d8099068a15447034e19882a14943cbc8ab0f2e239c3114da98aa236a270bcd4d067538562f986109bcb37940994e1397ee231a708c669137d1e4e110833c8f171e4c3c5807f00f616642eb4e0f8d4a1c42700c07b12fe048c05581088f271e4c7004e0d9252382e49588fa9c131bc43444e0781c604ea702c9db1c071a4c4f14e018f1601fc03d85990bb5379628a846896171a9c30f47939616279c2c2878b1bca27ac2d38723121e1e544658dc5139615042c285a716161e2c6f289eb0f262c366d889ba8f071e0c1148b0c8f2716142d38b0b13ce1e2c02e85c91bca27ac391890f0f2a232c6e289cb09d6027c04c807f12fe25043c98b5908d2040c1fe801513b6120434989e30bfa1c740ed868e8f2727ac391890d0f2620b4485879d11c2172404d809900fe25fc02e8941081614d42148133090202fc07180d71386005418989df13ce187c35286a706f2278c4e38b3f8bfa2cfa6f2c4eb00fe25fc3bb85430e6e1ccc6f289bf068e19ac33086551c0210bc29d4e0180f625fc02e8941021202ac6ea4de58eee150c39989e70b4e37944ef8e0113b6197c4e584db05de37e44808797119a179a700c9df0eee279c70089c3165b07c41778221048e2cb46fa4e018eee279c63b89bb037a08841778e010ede1a9431088e10f3a214c62983d89c031ddc6ffcd810ea137de1cc876e9af3102c6bc4de58eee150c39989e709d637443238de49bd302fc6f44de59396136c4ed877705de37dc47e8793105a276c11e87371bca26ec63b89c31bfb07c46fdcc53062137de3bb86ff0d261a946fb4de582220d246f287509bf31ddc37f86a50d4e37de6c289e29beb20dc47083390c420e646f9c6a50edd37c606e83329b4b0d3c1984b0b8f16169c2c2809f013a1de46908d550e2a1c4435286d113be278c2758da513d6150c32c86650cce1cdc4ed8b0b137d36964bd893d011e1c84485890f0f3a1e5447088cb0c42187c2f385eb095206ec0da8221045226fc03c86690cba1edc4e589db0f0613546d24def8696038c1a74ded837a26ea585cde5138607c4585882b11aa181467d8de987c2146a6f2c05d12820c9c6eac4030a3535ce6ca871c96171e744708dc88f17017402c878b161617242d24b0b8f16273c2d3805d00b227bc2d284f10ad215ac6ea89e71ae62c2c04e809f0e221a946f285851bd237ae3ce89291bc137a646388d512161c844f586650cce19644e589bf13b60fbc2f58605037a07c44dd89c31bcf152c63b4b0b9bca16144bf89410e021df434489eb0e322b3c3908db1121a26ec3c9810311362c2a6f2c09f013a377435287150efa27ac6f1cb7b1bc3))) (q (q (ReplayFast.packedGroup 6 0x22045ad878b016e274c278850513d632ac29f871901de22042a389cb0a9626ec2cc89cf128225fc2c28acf0bea17f405980ab13b6345c74c88db168e078467689c3019a0cec725850299db274c3c5850513d602dc2788cab0a7e03bc440854b13760ccc19883770e9a0d0c4df81bd07a630046cf48db91b6240c44f84fc96b713c429f854b00f625fc03f805d16b532ae4e9850513d622042a3897f00fe32ac2178ea10bf217cc6764cab816e274c278878b128225fc38e8cab0b062b6c7474cab816e274c278850513d61c74440807d00b625044bf807f00ba120c56d89c71cce151c4bf807f085e017424186db11071d0c4f748818a0a27ac05b89d309e21e2c03e807b128225fc44087770ee20eec6e9807d0a0a27ac4408777016e274c3c5877109e201ec03f897f0eda0eec29b87330c5e1c6421786651c421bb434085828fbf24443ef488193de1e2c05b89d30a0a27ac27885370a72166404d809900fa01ec02c894112fe0f0c1d388830efa22046558e9f0e3932ae05a8cbd027632ac075488193ce27bc07784f100fa016c4a0897f00fe1cb419d8e9f11021bc47338cdc910313c420589cf128201746e889cb0802136c41e8903110210f474f83ef1b25220e3c580b713a613c428289eb0b32273c29c853708160e9c07787331d5a3a846e8864713ce272c4ed84db07de10f419d8d9911053ab64ef840b01de25fc03f842f0cca279c19d8b1118653aae1e98c0106753aa6343858290ff244443f4e2b8a8238aa753c7010d113a2e1cc8e249adb1ae46e4450593a63a2c4f780b709e21e2c2828d6d0a7d384641b833a9083217c42045058a0a279c75089df081638443528b889d4b17d43074ea388162e22708cddd0e42244c48188e713be102c4bf807f0c4610bc1108e109ccf1c7434581db1ccd3a8605b84f10f1601f402d894112fe01fc02e8ea10e3a2b6c747858309061b2434581db05213a8631586331bb93a2e28289e7016e13c43c587791baa1dc43b689df07321a9439089131216240c49588e7106e187c2058e250a7d31b62058c1d81de14fa5adc109119f02cc6ac4505919e14142a089cb09b615144dd85850e4230744874b2781460cea467c0b709e21e2c03e807b00fe017474588cf16b62c9c71483ba964f25044bf8b2696b7233c2828e8b0e42244c48188e700fa01ec1e185fd12fe01f42fc823b13be250456787190e3e02dc278878b013a026403d807f16b614fc205842f0c4615242298221137e09c4136834d065231b41dd4b5b928225fc5678719016e1e2c03e807b0166160c1dd86810d0e1db43a68372919f02dc74587211226240c47386f509e21e2c03d8e9f13de1dd446786a5160a276c70185f90d02277c5ad8bac9d3f1c644a0897f0e861cfc4e389e3159e055c2c18e9d8d0e0dd274dc6af0d52277c2fc89e29d333a5474bc399119e3a4e1cd89c69d173a2c3c580b709e214fc0778721121624ac41b8e9306760e644678e95874e27ba467c78b119d3a4e278853f01de3a4669d89c69d1702dc4e784f1128201742058e8b085210044e584db0e42244c38e8903110210f41f789db1c02183c30b864b1b853a3e03d80591d1b02e40ac4e8b816e141427887211226240c473871d13be102c38f897f00fe10bc2a48453013a02643118217044226fc138826d063a0d32593ce03164d2df65be843c9cdf13c438e4e2f8d4a1a2a70ec3ef0a0538064a0897f195a1c726f2c7751b1f0e6419d4505816e13c43c585390a0a27bc6b6c721121624ac41b8d1981de39ea59bc0b306dd14163c580b709e21c84485892b106e14e4077833b07320e6c3b8810d9b1e271a05bc05900ba169408689d7013e026c04c85851a3227ac6b689e7016e274c2d48c1b0e4238bc4e5890b137624ac45285250a4e102c0778de4816f1e2c086850513b634644f5809d013225044bf805d09d614e405b89df1c56100c28d8727017e02ac4868b37002a249c38e882d03ae0c0c0e88e01138609a470e8314816f1e2c08689d71a3227ac6b689e70e8227bc275853708161c84489890311ce187c35280b69beb07c418a4dd58ef21b443b64dc1961e22aa6c8c09f013225fc03f8d81886611ba6b6c9d71ada1d044f78d211b2135b63bc8e6e9a3314144ed810d0f1634646e089ef0ee21ccc3b68dd50da2199c4ef89bf0ea20ddc6c089c303e208841888d6d1be9375603e807f0eda1dc439b87331d161bb44ef89e70d4a0e644a0805d0ea2330c1bb8d810e2e270c7418857122220bc47283131b9602fc6ea4e8b93ce276c744c6db1c053a1e73588589d0b027c04e8e0e9d070f4c1e881bd05de26ec1a389be90bb217442f88d30bd53a064df866b08dd34664eb87771a3139fe0778e7d826626ea73dc3a7067539e6489803d120622042204e778c8e18ea73ac65f16e139ce1f08e509ce3074430b40b7816e1dd2737cd1913ad2dc604f809916e13966234840b0a49141628289d71cb23642736c6ff1cd7240c4804e69882a399626d843c9cb301fc02e85f509021a22723c3010e391416086878b00fa016c02c894112fe01fc02e8e47160a14144f58e6519861bc4323860f0c2239642d2850909021c743478e6795b60a42661c05b00b201fc3bb87510ee236041cb835d06b6330c3474e6580fa01fc37786ed1cbb1ddc5b645059c8e1414582c07d00fe) (ReplayFast.packedGroup 6 0x127c3a7489d8a4214146a9489b811a2c8c2e98770906f26cc046482d885e14fa3dcc4830afd1ede61682488f5b246c3db47ab950a153452842778046009c28e410d93b6043444089eb016e14142cc89cf0a42027c04c85850e42394413b890b07c20fbc4dd85591256272c23488a50816342a13bc9df0a0a02dc2cc89cf110227ac2c287211ca22434487890b07c20fc41f783e9124e2444495889b105a232c45284ff0f5616cc13b89ee8f57272c08889df12f6027c04c808f127a149429385e70bd6102c05184a902ca11ac210865710e626fc48f87ad0f96015c068878b83da1e061c1831084ef02dc3c5807d00b625044bf8dd513ce380c2fc86db0d1215b4733410d8a0a02dc2cc89cf110227ac4ed897b011e24f42c2810d0e423944489890b07d2240c495889c821b22044f58c890a0a102c05b8599110214842c289eb114215542ac89db139e027c04e80990e423944486891307c20fc4493890308d6226c47384ff04ee27bc08687790cd226fc38886a51b9104362c28505110202dc2cc8521139e27ac45085590aaa102c4ed8e5107e2026404f83e108d61c844868927113613fc13b89ef121624ac41b890f1222232c489890311ce106c20e89e7021a149c2da87810c421ee44bd808f127a1a7c3c1c0570f061eaa3dcc97b011e24f40628abe8f031c844878911119625ec04786b300f21ee448f87ad1816023c49e81bb15e90436282841b083a1e2c4bd808f127a161429180a30bd606d455f862106721a941cc839b021a1dca13bc9eb13b61c8448789111196244c48188e7121a249c3fa841b083a04444bd808f127a16cc29385e70bd6028c0da81bb04ee279c3578b150c4109de21a897b011e24f437a866909ba26fc44888931236247c3c087b70f5a1f2c004807900ae034410d81eb04ee072a46bc4fd17421812450c9db139e25ec047893d0e423944489890b07c20fa4481892b1ba6227647388a516ce3604311488191ae279c44089df15be227428280b70b321e2c4a0805d0b0a22844e18beb13de16cc3578e35080e374a5f5c7771bfe1dc2450c9db139e026c04c894100ba22844f78777195a101c6e9861f11c6239c4938903113622ac27f8529017e033473f48a1813e02642d986af15c2272c71a840b1ba611bc1f0866b09fa26fc4508beb1b5d31166e0852495bf227446b85051102277c290809f013225fc03f858515be272c20a8c4513de32ac2d98e5e988b235c440878b00fa01fc57586ed160a330a5cccb11067123961f7843d11532e6427e489d91521ddc05b878b0ee20e6444089df11ae279c2c28599139e227447188e111ca249c49589111136214c62289db09fa0fbc6e5489d91ae279c45487770f161dc41cc888113be141463f889b113a249c4888855188a276c6ad8dcb9396154c6e589ba98ff235c4f380b711521ddc3c5888113be32b42c285050b3231fc4e74dcb98a624a263fc09f0132187c27e840b082a0f844e58dcb08d5311647f88570eee1d441bb8e830e6a197c33089cb137e136c1778df8925306f41e948a98b0a141405b8599139e235c4f3894100ba27bc2d98c7f0e56387c4978929188a244449583e10802227445488c70a06154c29385eb022626ea70fc88113be235c4f386af0a0a334e2d98de098ff141405b8599139e161446b8c7f1386387c4978929122224ac44e88c719a632ac4e54e1f8a0a22044ef88d713de16cc4f38cdf8d5e378263fc9ef0e863922575c7770ed9235e2828dd90efa276c5758d2119c6235a575c0b70b32273c6ec89db0efa141444089df0b0a27bc66f85b30cca2b844e548d793c602dc2cc89cf1bb2276c282858511ae19944e583ef15d631fa708c77b0e65374e04f80990816105470f4d81962a14a26bdc2210c49345647d8cc585de1bfa656c6a50d5e1db44f74adf8cbe360246dc56d0e392206440878b1a2a220405b85f911b625044bf8adf0ada2b6c441c883138d311604f8099125e24a4488892b1152231c2928dc50816331256dc28f0d1d236e05b859911b635ec44085f90a0a161438e89db139e17e4290894112fe01fc02e8407159e270c56d89cb085a0fbc31c84fd0d921b6c44d8c4519552b6e04f809908e211ac2a98cd3081626ec44c80f9125622942944acf928225fc65648db910235ec2fc80b70a0a01f402d894112fe16142cc89cf0c1e18441f084fd113224ac45288db0db627bc2d9852508161d0c31f89c7039a2b6c56748db8bf218ec46d8e669b3f153473a4d999222227427e4d93922222726bdc6531396191c4ed864d1102141405b878b0b0a16644e783ef09fa226c49388c9195634563bb8ced8db61db2655c9e713de16cc6e2488193c62204323864d16b733644ed48819102235c4f148db839a2b7a46bc8db0e65220646b88810be635ec4ed48d7910217cc4ed88d70a09236648888d89103141471d8881161b1df466f488193c6220446dc7771a29220628280b71c7633ac4ed8735128225fc440834511b6185418e8203159f2b7c38e48db9376141407c8521016e16642ab89cf00fa01fc2c283e1088e13f431c88990dde24ac74b8e109103141471d8ceb13b6270c3a880b70b32273c2c283770c1e18441f081e109fa228446888330621141605b878b00f625fc4e984f10a0a27ac440854b195614fc58689d30f1614144f580b71956)) (q (ReplayFast.packedGroup 6 0xb2a3a5c9210e95207e48e874a8fef24643a547f5924a1d2a3f9c9230e9512de44784b687bf21941ef47f190c20f7a3e3c86307bd1f1643383de8597207c16541cb8fea072a3e1c7f703951efe3f981ca82e31fc40b840a98f8602a23dec7c701511ed63e280a880f31efc03c47b18f7a01e202bc7b500ad1ebe3d780568f1f1ec402b40098f1e00223c6c78d00111e263c48008962b00b458a4abf805e2afa6d7c0391b5d35ce05c8d72919f13d44674e2989ea38a2779c5f51de536163bb8d849e331a9c637473b868e1cea75fc3471d7d2f961808be4997717ec65d4b4180722d02080c02d02010bc604a82f081a7006c06941f5803a07d20fbc01d03ed08ae017822a883f00c420f44238062108a210c03108410fd600f83f487e7007c1f94b3d8bf62cf2020c019008100fe00c803e89bb025c26e40438032010a068c01b01a1373e32f8dce9d930abc7644f0f813a3c3a690c7791a4132d60138cb49967009c6594cbd806a32f2273c09f09cd10ce01c8432885b00e42164431807210c2217c039085d10160138404809700cc02544e9813e13a2271c09f09c5139604f84e481cf008c07340e9804603a2075c02301d50be604e82f885fb027417e42ff813a0bfa0e0c09b0381011e01980468387026c0e140498066012259dc0391675042601a8108821700d40854239806e08e211ac0370469043e01a810e8803009c20040ed804603b217dc09d05f508560128214837f026c0df4237806e08da11dc0370475101e01384068807009c2014409804e1022109c0250425083e012820e84230094108420d804a0832765c0231d953c5e24c84829983009c6604f158cc21ce2789c0f915913c460fd820505253c3e15682fa9e1b11fc2bd4f0b88fe1a3a784c42b0c853c1e23f86889e0b1c3425f87149e0711fc2fc86dd0d113c0627885369dff011409d4efd842e3bee205863e9df3245c3924ef7862220be488882e9deb081c3084ef38d123bc624c860e9ddf06941b74eed8182046a775c28706d91eb63d680789dd3128430b4ee78c3a0ce21fbc443088a0f6c1fb4ee585920b1c19c4e9f9d3e18623d9c05711861eca771c60f07c210f2480c90112062332770c0f9067a36e42954edf842e3b76077833c8f0b1e140044edb98a20db2436c90910d93b6616082bf06713b5e146836c9dab078430c4ed386ee0db2768c3771d9f02fc189486b923e21aa766c66b0e691cee33585530e753b2e056817501d53b260e782129d8f01140984ec583ae07541b64ec3888e183a760c6a5081618e275fc0450aa604e275ec5850bd53aee07c89f89d73154c39c4eb7855e0db275ac2270c413ace1fd86188c2707f43094eb1851e0db2757c30106d93ab61f086049d4313c429c4e9f83c20c4259bc309166d3a662e487749d2f1a4c5334e0b8cc21cd2470ce0b11c13a0e3358dce9cff19ac39c4e7587f6183a733c0790f5a1e7a724c5f90d1538ee16a868a9ae702ec6b94bff80f21eb44104871923621c21dfc1a703562d0a1dec3bf010e0ef2452c1bd1a4e0f4c5ff88a49c4310543908d970a5536be21684bb09921c3a6bac5a30b4201aa12dc25d04b611c2661c5b10bde12a42924bb180ce01a41cb4b238e462ade5c3862291cf0cc4196818101d1226e0138614905b226c41680810106262c4738d751aa9239e6d7882d134e226c4c5877b113a261c110876f0d4a18844738903107a35541c6898f121f0e6c19c489d8cce357a416ccc3113a1dec5d8882d05a21b643bd889d198630144878710886f10dc2f3482d913a330c1cc889b1b5e1dec602808d0ba6069c3b686a5121e20b4217853d0a962c8c55b8e210cb22a245898a169c431dec44d8ab7113a388255bc7170cce1cd41a1894d145a2adc657c1fd0c212c8e661889d011a174c3bd8c831646226c65786670e6a0d0c70fca310e8e288a657ccc3113a02342e98daf034e1dec416876d0d4a2d0c5918399195e29945088b1384422c4a657c89d0ef630146d78caf198602342e98c831aa6387c11c871b0e2e35540c285a500c601a455b829503be078446b83ef14ae1d1c51c4e218e6a0d246aa871507260be270fc5851aa520b63bd85d3034e330c6d78c05105937fe1108df99732187a657ccc3113a1dec29085c909e21dc43b68c83195e1b640468dcb834637062be8af58b061674241489b9b5e330c3bd8c05113a148444d85c909e21dc43b68caf0db202340d3882c91372bd444d4daf998622743bd86d11baa3064326876f0ba614b43208c21806e308257accc30ef61b2c6aa876f15ea0d745e5ccb70d19226e661877b180a22746aa8bcb1b02226c4cf87451355360636c8d5b876e1dba661c5d1163932b601180270a3530162a38c0497972bd436c86d70d9622743bd85211aa62f2c2e484f10b3a1dc4657808d185b068c6ac4bcb9aa60614616877b113a2bd436b86d906ee32b40348061056e330c5e589a30cb231fc399850f1969330e04685d30ee2069c5a185a4979700d401c89931796261a656cd53030a0c341cb4cab83e20fbc46b4c7f8cb21862616c77b113a2bd436b830d0cce1ccc2a3890f0e9e1c540c28c0b856a0e5a57ac77b0eda1dbc2e98af507762fae168870c95eb1dec44e876f0eda17442e98665121e2bd25e5c8431796265a57ac3bb05a21c4256fc4eb0a861462487c4e31143) (q (ReplayFast.packedGroup 6 0x40e63a885f50cbe1d3c30882b715b940de4bc89ef09f229744218a910ea217d45d8874f15ba0adc2008616a06b1d0c3a38a9f14421c944868c15130633c454881e10bea1d3c30b85851ce540ce1bc9010a063184432c864715463dbc54c50198aa64062817cb9b09fd40b62a484290a7540ae048809504990b0e16182c7048d409e392890d172e409a814c7ad157633947ef83f10a05409e3d687bb157633947ef90230f1240960638cc8a0470f9c27e4d439216245c563879b1a853d9e19d8ee51ece0402810c0c70a01407e4648dc49b0f361c098501d8a8e3dda80dc0cd1c39406632f8732a02f22043a750158aa63dda809c54708e140460668929201f305c189500d8bfa0a14345500b86f240260da83d2a00f07dc34e82f0a00b0e04801c0cf062540067b587431fd53ffe00780369ffb00f41254ffb91ee1bd43614ff992761a2a7fbc5f50c2d3fd601e84449fe717cc32286109fe32a3c7f7c69315413fb60f88bb29fd7346c5364fe981a61f343dd4fe789863c5a7b0c58d1ec13f9636486389fc7191c3084fe187c22aca7efc5930b221e1a3f0cc810fc12f1e5e389829fbb2e4418a4b9d819a2e746684fdb839e185a7ecc4db19893ee62c88fb89faf161c57c4fd58d42015c4794fd387b6108a7e8c69314393f3e3498a829f9b150c3994fcb93ba269456a4fc983e237a27e3c1bd023d3f163498aa29bd3304460a86051bd20c527e1c21f04362af27e0c7ad10d13efe2a285169f7b07846784fbb8b123ee626a85e69dc732047714fb787c2183a7dac723152d0dfe1bf81ed06213ece43888689f630bbc6874fab9f563ebe6ba874e9f5b2a6c26d8a569f5717d43a882b10d161a3c2628cb69f53221c6724fa7988e13f27d0cfa10e493e96571890a9f471e742f34fa19b8e242a7cfc74f0ea22d147cb4f9d87ea03443e8886e9f370f840f08c549f3317d43a787510c1e12847cbc1850b493e56066858709fd3e4e0f086109f23134456a4f8f97f237127c6c2ef07a13e2e1d8833a9f1313242164f878be6191c31c4f858c92183a7c1c6970f0d3e0658b89829eff193439a4f7d81a60c4a7bdc7cd0f5d3de626d84429eef194c3994f75812e024c2f74f73982a37ea7b8ca710b5229f24ebc9d7001e00444564f6f85de24da004c3f5001221ba7b6c72515093dae3a18f698e922a1a7b3c7d70f753d9600488789ec716447b0c3f109f93d7e51585a914513d7653a86db14e5260e1bc89829eb71d0c7acc741147d3d5e7ab85ad0b6629ba7abca7b0b522a1a7aac2810d193d4e25e84c708dd3d4626c84d315a93d3e07c852a9e9b06940ad4f4b807a09327a4c07f00f6176a7a3c2d905ba077a7a2c2330c853d0e147868a9e83130c3444f3f807200d429d4f3d897a139a79dc1a502b13ce628389da9137009444d4f3789b600f42214f35944234cc54c4f338baa132c2ed808703521bc4317853a9e63132c3788f2f810e1772796c5fd0bb30c0c38e45d58bb202242ea4f2b810a02042ee4f298a4e3c9e6dc833c9e4b0fe42344f238352043a790c3030e3a074c196404b8132012a78fc4ed0a32145c0728f1702b2160278ec00b001a0c2a78dc0f913f93c3e0ed84810d213b262fe8014936f146c0c18516855b0ab4345499b80260c144cd49b38c76190c2298676935f019c0ac49ab804a008c19a49a7807200dc32149a38d16185c49dc1cf1275267e2b48688933703744cbc331065e0adc107499389da11f42b4898f8806145a4c5c54d130f194c39c498383e20c424bfc39b07a125f62a689618cbe1ce249dc2af041924de1cd822112570ce4493cc0107a12496110824b1a4e0102491c8811a4500564b88014923b257448e491b92b2246a48cc975123124464bc8910921325b4484490392aa240a47ac94d11e923be4a288ee91a325a446848c392ca230a459c949116522c64a888b0915b2584456408d9282023244ac9411129223e49f888e806700840194029927200a2428c01710a124860128ec8923f0b34787404b8042012a023c021008d0126010804880830244020403f812200fa021c091008501060158040807f00ac01f40438056010a046c93b01190046008808c801f003c0464015935e005248ec99b0029246e4cb8014923326cc00a4911936e0052484c9ab0029240e4c9801491eb262c00a48ef93060052468c9a70029230e4d180149167261c00a48b1931e0052456c99f002922564bf8014911f25f400a408381060052040c081002900e601c8014806f00dc00a403380660052014c0290029214649b8014810b021400a4035806a005202bc85100ad002642880089003214440047a990a21ea23e8c8510fa11fbe42887ee80f3230c03c488b9186222a3d3c8c30f4d1ec647a87b08f1f23d43c7478d91ea1e32444c8f5112921de47a8876904f23d441347a591ea1e923c4c9090f111ff648487fc8faf24243eb47cd92121f323d1c9090f45207e48f881e90cf247c4774865923e222240cc91f10311fee48f87fa8f97247c3e547f792361fda40bc91b102d200e48d88028fa7246c3e947c792221f1a054c91101511fc649387f08397249c0e54863924e22ca422c92710891efe49587be90bf24ac45847c390be1f0a3dec85f0f791f9642f87e48f8b23443e2417191a205c23dac8d10f69218646888ac87bf240c1ef42cb9206) (ReplayFast.packedGroup 6 0x22ca8d4c61712c93596006800b1b2631ec6ce84fd07de2594323866111a222cc20a8ccd0442169c6b28624a34f0c048d2c74312a1468e68e897912ba16cc726894500be008c010800d00161d0445691a1234604c4099872f0e9d468e38d8f23021e06842be51a18e3606fc0cc918b0af9467e26185809d57017c006800b1e3a0c6c8c38eab11dd46760d183baa337253418088b0a3331ddc02f80630b9246548cbc5a50e9d465638d854319593aae3bb8f1d12a2003400589ab0e6e0ddc1cd8eab0b4e465c8ca891ca32f03e419d883f10c2349a8cac1bd0b4e003400585c90a86151c41688ad12b2255400a85871b8a464e88183d29d573c744d5895107360ddc3bb87350e6e1c6c006800b15d61dc416f83bb0112069c755891d0a8e14fc317842e9d5706f407c8eaaa3231d1c4b6518f833a1dc28c3c7770e6e008c010800b230e152c791918d8262462e0cf81bea30b0d148c28395071a1674440806b0016008401189510e6e152c3a18979230e3c8c2e79189837e04c28c3caeb0ee20b7c1dd81a7033a04c28c2c9ab0ea6220456e518381c60cba8c0c37706651e5e3cb852898af315c221517f844203e420a803d1a1622ac4578bd70fca2104125811f07960cfa8bec41b083a2af28bdc393072a01aa5a4c7510e9e0e4c1ca8b4898e71d443a78611030a31ca8bcc745153d3ebe1c78faea2ef314c8b8517587320dba8b9c5a70a4945c60668b9b0a0145be19d8af195e220e28b6c39b149545ae1b782b106e945a619d915d074a1eb2565c1eb15953f962fc8fe4a2cf00c43c3915ea2cb17443728774a2c7068408451618bf624228afc4b1032e2aea8aec33b058a0cf28adc40d0a514566060831297b7146428d818517b5455e3319155808a11b28a9c3f921d945460088034a29f196c5c7514d8d9218ea8a5c023004e147a8a4c53b228f131c2175145899210ba6d4c3ff1b51450e04b8091088a27228a0c0cd20dd0a7e0e4829f04f544fe0638788a0cb006c00c8be116ee41944a1513d8fca22ba89dc7e7014d44e617483d0a26f112420151358d2629d2899c68922631304216512f83e20922896c097012a1bfa895d02b03e22762894c3eb0879449e01280270c2d4496018802d0a51448e02b8896a2431a4c5474f858be63e12847c5f3211d447e4c18a7c9a87350c82d511d8c9a1ce2804d0091575446e2fa8aaaa2331e84020821d0495445e0de83d6a22b086c31050b98bf2192485c868aa227145c888c4990805443634f8786a20b15f484a851ca0630e844944da18b0a35825aec64916b92d7e2a6865f07fa2d7c30a4d438e8628846d08d430efa2a8c1bc82ef221a28843be8aa305de0de48828a2106f20c440f08747153e17d4818510f85de25fa886ca91221744144c151098d3a1a7c883c7a30f5d441660a885512fd440e3cd88d2a203136c20a852521ff434c21e50fd8bce063c2f850fb827a160a774c5f51dd243e62fa86170c2243de32d84009a871d0c5108aa506f21c944868c1519e20e6c6a150f5881a1492879c1bb02da17aa878c3fd21d943be3498a9ea1db13ac2a08516a1d7028c08050e98a8a1462873c4ed0b321462872c4ed0b32418a1d7c3af1575438e2a98960a1c312642c050df812a25fa86ec6110c2e197c20050db89d613b47ab50d987fa146a86bcdc514a1435604b8f50a1a72fdc43d50d18a961ce2867c0ef0a4d261e2a989869583151c56050cd8742432e1bc8f8ca19312ec27250c79e761602862c3770625430e2a69062a1832b7c84a8cbea13b42742bd50bf8f9a034a85ec617217724ec34750b99276184285bc593216b033c27f50b389b2179a858c18b067542be3d986a391e21a8a856c693153942ae1bc8928a153136c6e281690bdd429e2fe871ca14b085c64a50a3807a1102850c1a50179427e84a8580a13b06942c0509b8bde12342f55099a126147284bc4950bcd42560ba80ad01cd3f4e01e84431fa611127bcc03100563de44c85093817e42466b08312a11f1924613508d891211d2845cfdf157542267248a66a10f1e6c1eb5085876240ca67ec38119f9420e1218624a10300fc221507f89a21044221507d84422eea83dc9c3001e004447a50799f86188283bca5d1b8a2a8a0c8c4eb0a35029e0c880a7028541d62688411087d41ce0cb85b1157541c63c788b8a0df2c5c189506d802222ca835c01112313dee7bd80d2a0d3028c293506789a217ba3f1c01b00321f8c08e50659066303408e506387fa145a830c1e31599417e3f38ce4a0bb12cc292504b8f5a412c55d4da19b42416e3a18a36a0b328cc3578a2ea0af28c43548a32a0ab032c0905053837a27ca828c7ad15763f7c66484fd07e20fa467280c50f09413e3278c26a09b1eb455d8fdf1992032c061904b99ca408c3c25049885214fa823c5b30a4d41160ca833aa0873f7c6685041906630345d388311902033401e83ef15f22f6481fc5e5088940e63d68abb0f761e246728fdf204540de0ea8290978b03bc5e2503581fa2b42800c80d048d36868008f6b0e8640d450480cd1b4220cc5d38bf919a140d63a18747153e288481a8aa512f227bc1bc811113da26d44bb8351206e10d42a98f77153240e454881f1130620c44198afd17ae2e9c3a786050b0a2b741f883e9053613fc06780c719ca1ebc568903d8f46086c81dc0410491))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc43b686a50da21b6436b88d1047602340d385390a7e102c217845304de37fc4594bc5860225447558bc50ed93aae4ae8d6500be008c010800b1e463aac8c689449e271b6436b808c9d570034005889b1e2624626b2c30112a20e641d889790ede2f16365919091372f144a6889b13560c047558b73a34a25e244dcbc5129a0c044a88d65232a256438c800d00160d141a188ef11660e6c7ee85470e62255444d896507de2dcc00a82ef09b6445c7fa8b6b10b52dce6b28fdd0a8e25548ca89590e321cc444d896507de00340058bc5129a0d0c459834511de00f4397830112a20e6c03080631c1e25a45b984e3238e1c4c31d82cf05f1471e36891c18e8625e28ccc63f0daa08d27eecbc5129a0c044a8839b001a002c1a188b3068a23bc6b2919512b23f74396919912e2301432c864d12aa2594468803d07de383e1108339107a2f5c6408b0f0496111431082e3099e383a8ccc00b001a2f144a6834511de35948ca8959037a3f74396830112a20e6c1a188b305de46641eb896910ae2db4329887f12ca255426d83ef1fe946665e2894d001a002c1a188b31fba1cb41808951073635941108339107a2c3c617862112f21a948cc876c9fbb35948ca89590e32226c4b28733178a2534180895107360034005834311660d14477877d001a002c00a91c705de255488b84db007a0fbc42b8dfb90fe11125e2cd651bf61df45e289450a9646b439691c71fba25528d6c05f004600848bbc13b026e04140df4fdd9aca46544ac800b001a37ec3be801509b610d45e289450a961ddc4bc85210e3224fc49c889b0e7225941a388b305de0e9c7ee80c719c2235446f8c11158e1e6c47e833b07ae1bfc0c586b51ecd3f760f88fdd23592f166fd8d65232a256438c8bc522ee151c395895511360fbc4b25177801600346fd877d22ee240c8e38d65232a2564066800b001a37ec3be80150cbe19ac3298965116623440f882ef062a20c45eb91b6a2ef2f146b2919512b21c64031802507de47025e2cd65232a1c640318025238235948ca8959001600346fd877d019a45dc4aa8bc50e5e1cac8ea88b3208307c48208314a3ab0184010802504de09cc16782fa978b35948ca8959001600346fd80cd037a1df400a917712aa136c60f8585178a20cc8484bc58e3630343ce811b178a17ba8bbc00d0016151c8e3865f0cd625944598b9383e22e4a6fdcd651bf61ccc005800d0a9623bc8ca89590e32226c4b28547019a25541f781bd23aa45dc00a51d59bf635948ca89590e66002c006854b11de20b44bc83a7239f314c808517789b62fe460f4dfb9aca465438c8063004a47048e789551aca46544ac83ef001600346fd91d322ee23ba8e9c54b23a30d1c39b4dfba39e25546b2919512b2002c00688b303e2338446f88351bf5473e005800d0cbe19ac329866512ca22cc468801503e21d441bb8311106208848e6cbd723970bbc12351b985de46de1108246a35b33844aa51a38ee225e26bbc0cd1aee349a8c2c39915f535964ae871b00be009c0118021001a002c8d18585236e46146b287370a361d344ac89ab11ea47144a2901f827604dc0cd81be9acb46144ae8d6512f2002c00691b72346161438c91cb12b2473400a91b912d2473c4aa8dc51196364c8e891ad203e25928e8c71911362be44b251cfa36e1614006800b130e194c47787350e9a26ac8e288f4a3730034005801512b246dc73089030aa623bc8dc91a4a39b25648db87190efa1cd48d6866512ca407c4aa51cb8aa22574005800d1aca25e447791b71c99470e3498014a30b25746b28979001600348db91a30e3646146568551238546168db85850e32009c006800b004a25648c2877d0e5e1cb400a861712ca471c4aa91c987de3e9c6e251c7804e008403190c988da432423851c5837a3284668518580c6017c2d291b7001a002c8c291c39c9a23ba8dcc00d00160c046c588f4a36b0c044a6501f801a002c57083ef12d213f43268b97203e00528c2c9590b0a1c64030800d00c6002c0129185068e23d445991b50e6646e48e0d0dd12c946e6006800b03e2235c1f789030cca194c00a88d10d5e2cc28dac00d00160d1c45987190e62154c44d8955195625926b2c95d001600348db91a30b0a1c6402f80230042018c3bb91b9236a0c0447a8f231aca47044ac85a51b1617342e78945011a0edc8c5876f02661b9c398855311a2226c4aa8ae112c947066b2895d001600348dc8777236e1c6c38c8cad0a9a1544398895511de03e469388af10820cf419d821707321dbc35284cb085a18fc8c4ce3711a135964ae91b52346002c00691b91e461ddc8db87371aca23448c4854d0aa225544778415199a03e4457884106760e643b786a51c694626006800b060223d42c2805f0046008403189590b4a362c2e7918912893596005800d0eee1cdc39a895d234646e479191b70b0a008c01086470c9a194c4b2801512aa136c8e089590aae359409888cb035e17a28e0c777001a002c2a888ef01f2349c45788410d260cec4848399237f1b6c3b751bd81160eea8ddc653085946e68da87770ee20d6c3a851b78e36003400585a70b6616a44bc88ad0eee2bac3b882df236a0ee41b4808d098a160a8dac7771d561d42893c719224d46ce57681f303d646c606791af87e20fa456651ad80c6009486e51ab85de) (ReplayFast.packedGroup 6 0xc6c4bc873f12121c643a78d830d12468e1d386a50ec50c6e006800b0e0a005438c8061004e009430b89650d2624248d1831b0e9e360c344868f0dc646461b082909b07018c6c1431ba3460ddc006800b0e32017c011802100c61d948c5868b0d120d84261848112a20c2c2e785c907360c6c0879191026225128d1c71900c61d443aa87650d12360e2618d82a29b0034005837b0706466a893c71b001a002c2c285871e392f16373808c9357136c2f847b58e36003400587b501fa03c448e89451356246c2a28cac93571ed40788945014603bc4d5800d0016226c48c91c7121a305402f8023004233242c28587115a1d4c1bb83132342253418d813093570034005889b12321ed4078894501fa247405180ef0e361c6401380251356471c4bc890d172e33242808587115a172429c854912aa0fbc8d447b5801a002c38d87b5238e242c5638bf706760e648a68bc51206449c48d8cad0a82257429385a70b66468a893c00d0016226c48c87b5238e242c563833b17f2449a5e2c00d0016226c48c8705002a136c5e2895907de2fe47284bc58732471c48a879d0e36009c011851d0b0a179c2d38771178a25e28a6c719004e00948d44eed818e0c4a3daceed12b2003400591c712162b1c19d8bf7122a26ac4bc871b229a4784293891d234e161c45685c90afa04f41cd87b51162031c8da51e1a38e242c563833b1dda45344ac91a72383169c006800b0b0e22b43aa839b165222c28d3ceed12b20034005889b1232471c4858ac7224e0cea8a6c959001a002c44d89190b0a449e812894d06020e6c4a84eed801a002c44d8919238e242c563833b122a30345fb871b004e008c656851d0b0a1664456839b11620c0447a91270b5224742a288ef037a3bb2893c00d001636c429390f9928a151448e4eab8f0e065455d49ab8eb22096382889b0efd1c16006800b1136246402f80230042469c4bc8725121a242c5cb8ac71d5625648a6912712ca0e9c19d80ef21f21c1441280fd014603c448e8501199225141f78587120622b42a491a102651c168d389791356002c00683a711362464392890b158e0ce410b87190042009410c8227129225a4328826d0e0a18ea87cd12712ca3aac4ac800d0016226c48c8725121a30545cb91a712f224fc00b83e909fa1d0c87c88b110460c047ef878111e9209649c80170f12209487cd14d1d560034005889b12321c9448b879b12162b1c4868c15234e25e437a8063004a1cfc3a18909116243e4180875512ca23d41bb83a706720c441e881f3047e3b64178514d9d562564006800b11362464392890d182a2e5c38c893f1272009c00b80250b0a185c4b291c111620c0447a8aed199213f406783f107d245343c487af0f0307cc3c0514d8016003438c8027004a185c4b28eab12b2161444d89190e4a24345cb84fd07de240c8d389790e7e24241d3890b158e0ce410b8219044e25244b48669229947068d391c09d57003400591a71d5625e28efc2c705522b528d3c77913554656146868a9e3b09dc48d49aba38e242c4d591df232a25e43b7876d0356169c006800b1136246438d805f00c6469c2e485d1011a360478e831b0ea616142d28db1195a15144a251a7a3be46544bc876f07322b1c19c821706762fdc3b685a7001a002c38c893f1272005c4ae80fd01fe1494205864311a208a4113917ca32b1c6401380252352471c4858ac7122632048f583a70672469c8ef89ab001a002c44d834b232a098c334865112b2255446883ef0e22133c21e861d23c147ae005800d23be1c648e3890b158e47a431d88d1122e1e6c0108025074e0ce4110894904da0b8c62983d0a3d3085c8f2c3a70671477e8e391df12f21a94489890b161e47848f291e78e7e25b28f2c6a5001a002c36491e38c3e23428f0c40b158e2e34006800b0e360e9c19d876301de169c291853f1239477e352800d0016226c48c871b127e24e400b86d10db21b5c36588d1011a25b40c387231226242c5878ac70c42187c20591df0ee20e640d3853f1d6a08a419d895d01fa45f28efc00d0016173c8eec7451159476e27d8314a3b31b2482751d7837217c28e3c00d0016226c6b2c725123126ae006800b1aca246c4d58979232b00340058eab804e008c38d851d0b32361e3a088ac935726ac8e38eab232a009c011871b001600346b2891b0a3a161444d891900be008436b876d0b4e17448c5895d0e4a36c44858d871289471e01380230e36002c0068d65123614742c2889b123200843b787710db21b5c2d3808d033e06a40988db111dd35966298d64a32b02346c08f1c9d570ee478e4d65801a002c4d588f5113624646b2914111dd3596006800b135623d46b2897900be008c0108eab232a24748e38131231f462c8c781bea38f14bc0828f130ed94656006800b1136246402f802300421c944858917158e2fdc3cd9195026203bc29385a71b1e1dc28cac1af07a60e648c587709d57017c0118021203d3596006800b113624648a08945001a002c44d8919004600841d387251216245c563879b06760f4c5b9c0ef035e04c24d5c30113562dca5e2c71b004e008c006800b0a3a16642d688ac935735944d5837700be008c0108bc51d56462c8c88945026214bc8d65191801a002c44d8919231b06f47eecc0707a53aae5e28d65001a002c38d8021004a)) (q (ReplayFast.packedGroup 6 0xbb421e8413204d48962908277128a24fc0118021001a005c0059225067603bc099854b0a8a24644ac8725121a245c60a879b06220c4c1e983d10ff60a8405181b51fbe1f540805225801a002c41d884110ae245c1e88d65001a002c2a5882d235a00541a391aa8ff70f4c0da83d10a4209dc4a2830d00460084006800b01de04cc098854b0a9215141a5891912aa256411e8725204a24344858101182a2b1c3ea831106721fec15081c71ca607da5e2c6e51789482e18d8061001a002c1cc839b11620db49058774a44713c46c34807900e08aa910c79b19e5487e16f83c2a43b0a341db8374a43704cc0878f23034e1dc290cc3a501fe0cea90bcbef0621485649f8939002e41860f69060a0070e14801496d9272005c19b81c712d9484e5fd83d28b831704908c4110a49483e0d7813299e70e6c679520b85b202343708292a3ab148418d800d001603bc08781a10676069c1cd915b86de22c275ec03f1a81332e0118021001604dc09d8cad8336043a612c6550e7125b68ad87848fb71d144b64277801a002c3ed8919061a04441a68021004a06f4392890b122a245c5638bf7181a1e6c612833907ae085c171826911660bbc121822112e204844b480cd123647ec13b88ad0b0a36c42d385ad1baa25e2612c00b001a1f6c48c8725122a1e740de8399074e25e46128db10be2169c665891b23f622b42d4891d09d632b43b885410ef2255426d80149997003400587db123230946654e23972e3342612c00b001a0e6c45883a712f20e941d183990fb62464392890b17ee0c6c49f8939002e018c2c2827712b2482c8a085870b22164c48e8377070622b43c385c906da13c455d857b0eea12947114277801a002c8fd8277115a13ac6d1895c97b316c483347db8016003475e891d0fb6151c4aa920d23e2256406681bd20220ddc3a8800d00161df4395872f002a475445982ef17b20f5c606885a8fb7002c0068ebd123a47c44ac920d241e40441c283830eee25e43be8015019a06f43ed80ef01ea03c461292110bd6169c2d6853909e222b2908c93f1272005c46588c711a6364c417883b171a1e6c18a833918720f5c0e382e92095309649f8939001a005c00585871fbe22b4278853b0a72131c2d385cb011a0aec7a88abb0bde309461c520f8016003475e891d241a47c44ac80cd037a044418692070e6e1ccc4b283490cce19ac00a895507de136c8088bf1183d483618d805f001a002c1cc839b074e22c44bc87770ede1dc42e485d10ba63d3404682d906e91f6e005800d1d7a24748f88959019a06f418d805f00c6046c3ee87db182a2b1c189833b06ee0de41cc83a7116225e41b787770ea61dc42b585a49d7b06f4006800b01f2482c48d91fb115a16a4726852712f231ec3bb88cb1d7a1d3a905c0f9037a24fc00b80cd02361f743ed8b97182a2b1c5fb8cd106260cec8ae85270a5216442c992098706459a5cdc0cd17363342903c7370e6619841a45041819a4102902c11d1a520cf2770c4151dc1480e19e8ac7118d48062608642876b0ed48ffc0f5067512361f6848d0879365e3928d970a5147f601380250cba18628fdc027004647e62cc91f789da14728fac78f109947ce2068abca3e3150c8f7c4eb195947b643a8420a3d719044b451e1999a23428e3c0ff0a4d4706563833ca36b14fc2a0842ea353088467f51a1873e402a8cdc58509fd30e635a8c3882cf0f5c0b383d0a24f0ba477286fea1f3122c24684fc9b071ed41e9816902ca13fa3dac16f0e0b05ac27f431ba1f2003400591c712162b1c6c1833b01de0ce418d8705002a1c6c49c80170f6a136c4818f1d224e435407f80f5123a25148a6c5490a71449e6c1800d0016471c48b879b03760f4c1be838523353c7610b80610042009415d821d04520bec4a489690cae09b23dacd83238e245c3cd914d0b0a1ed444dcd6107a11ed602f914d0b0a002c0069127115a468444d91c7122a1e7478e8959127e005c87c8fdf0faa242c5638d830672085c19d80ef17ee1ed438280151272008c010802505c63b64177894904da46a42f781b5037a2aec4a28101026614842928555083a195c4b451a9a29a16148e38d83122e1e6c2f091a79ac20f4a8a6c00d0016471c48a879d1e3a256487c890b158e360c19d80ef0672243460a8b970f6a1c1400a8719127e24e401380230042005c01285f10bce06bc0c781bd0376251409891a71db20bbc1e68949068223d418881c7209616c4080914d0fa9469e006800b238e242c56389131cd61c1400a8719127e24e40138017004a1bfc77284b51576453630b87870d3a259287ccd83001a002c8e389170f361c1400a82ed229a0f4278ec71b004e008c006800b195a14742cc8585115a17c42f381bd0b5243e26c1c31b001a002c8e38705002a1c6c1cc83a712f21dd435291a7104a360c2c28f1ca34f00340058705002a226c48c871b004e008c26d8903234e246c656851d0b3215042a78585115a257471688eea34f0e8c49f8939074a00340058705002a134c55d839b11620c0447a889b12321c640138017004a185c4b2869f1ea23f7c0678cc89b070e9c4bc831b07321dd4352800d0016471c48a879d122639ac38280150dfe20941e58585238217ba412c9150f3a244c73586ff079617c218dcd83063620926c1c00d0016169c8e3890b171a) (q (ReplayFast.packedGroup 6 0x2b1c3cd831106260ce419d83d1014608fc3d2ced901a61f243e787ad0f4a00fc83f49518fb609dc4a2805f004600840058777231e486a1f1c3e30ff71fec4ba830d00c2017c1a883970eee1d423fdc30d00c2017c1a8839706f20e6c3ed895d04ee251401180210e4a3f7448581af158e475409943e3861a018402f8351072e0de413b8945001a002c3fd872512ea154c4aa895110722e5c60a900306220c4c06391870eee0d1c3a988b30b0a13f41f583e32429254613b89450ff61c944ba855312aa0de41cd835100be009c006800b004a0ce48c38731068e22cc43bc22112d2315442189648ff70e6c3ed895d04ee2514486891312162e5c60a8c81158e486419c87fb0aa625541bc8311038e0c4c06390030fb62574186806100be0d441cb8277128a24fc49c800d002e002c8c38777068e1d4c459858506fe0874120907f20951fee1bc890d182a0c443ed895d0736242c5638339038e085c90c9003122e1e6c5fb84f9127e24e4010800d002e002c01289190aaa0f4417182a11db208fc81389490b6209b42928657083a23423edc277128a00340058c5b0a96246439289170f361f6c4a8839b06f21d0c6798979035e48923edc00d001609dc4a28c5b0a9624643ed922d12b21c944868b970a9225540438089004e009443b81a3034a06640aa88ad0b0e13f41f789650ff60e9c4bc87710eea1de430b86190bea18a437647fb801a002c13b894518b6152c48c87db020a48b44ac9025061a008c0108131069608f4392890d182a400c48b879b122a1e744858ac7122632045cb854912aa061c290833b0ff60ce243bc277128a1f6c082922d12b200340058c5b0a962464392890d182a400c48b879b122a1e744858ac7122632045cb854912aa061c290830d004600848ad839903560ee40ce833b067225e4098834b0e8208f445684f10afa161481287fb8ff60e0c43b515b8fb6021c18d8061001a0dd41b7829306ee478c1d389790ba6456c3b851e384ee25143ed922d12b200340058c5b0a962464392890d182a0c4c0638311122e1e6c4858ac7030e148449f80171e9a0cec1e881af02020a843fd8fdf0fa9456e13b89450fb604149168959001a002c62d854b12321c944868c152006245c3cd890b158e244c5878e6b0a9225540c385d30eea1de40d686a50db600540d788d109b63d341ec8eb5224e48aa62dc277128a1f6c08280870636018402f8023004200340058133035e462c0ce81990a7a102c62d89790ee21dd4352915b19e622c41ba91ad0526244c36d8b0f23c5456e3ed8277128a041401080230266067402f918b18b625e43b8800b001a215c5fe915aa35b0034005915b8eee35927a6c31b001a002c1e98cf306ee456a62dc277128a1f6c082800b001a017c01080230266462c9118538832315140c847db84ee2514006800b0fb648b448d47db8fb625e41d3805f037e09dc4a2831b00460084006800b0e821cfc456890909e2316c2a5871d189646b409985f912ca0d1c07788d111660cec0f88839162630443578b4712e2240c3be8c0498b7316c3ed8979074e017c0df852104ee25141868023004200340058919204a332439280cf121a244c4858915122e2e5c6408ac70f3a1e6c19d83390ff603bc1c181330262489c2a4834b079a255411e85eb0b7221da62dc00b001a1f6c4bc8741115a13c439f8909074e017c0df8277128a008c0108c5b235a04cc077833b107221046088c15122e359418d800d00160d1c62588b312ca07c48ed860498b7002c00687db12f20e9c02f81bf04ee2514186893f1272008c01080170a962464392890b122e2e34563879b067603bc098834b18b61d8c2dc85e10b6e0f4c1eb83831db2422a62dc3a712162b1c19c8217122e1e6c5c68585001a002c39f89090a423d3462d81b5234d3d363528c390d7e25c44b485f90ca218ea62dc90b158e3b944868c15074e09dc49f8939002e3d9c55d80c71fbe0e0c189494187063f7a3edc00b001a25042e488ad0ba2023402f8f4d06361d24458921d0fb5250613b8945245a017c0df894100c648341bb920b18b625d42a5877715d61dc43a98b3b1e02169262dc385070609dc4a2922d12b2148418680230042003400580250e3e489c39282e3079a242c563833b067203bc10b8133026215241a58955047a09b491788ad09e2316a918d107007d48be39289150f3a244c640890d172e161c81285eb0b5e21da62dc0ef0e4a242c5638ed9122a1e744898b0f063624fc49c800d002e002c38e853f0c56102c21788d1094a2c74113861f204e00540ca8c5aa45b15148f752278e3e148413b8945061a24fc0118021002e1c9448689131216245448b8b97182a3204563879d0f360cec19c83d701de06d409981310a920d2c4aa823d10ee000c06390250a020c542c883ef0f5e1ff40fb4877927e24e400b81010faa1f647ef87870f4a21dc26a8fb907d6408c01f8785087e089c2588422a41b017c0df8277128a24e40068017001648941cc83a3074a483490587710eea24643a687790d4a2f1400a88d10e4224344898c151cd62c3c18883131d6a489c8a58959200648ac37f82a921a948ae39089150f3a244c587893f1272005c1e582ed1ea2409c2f792298962187a913c72112263204735890d182a24fc49c80170a9215144aa895909b6400c41286ff09f6) (ReplayFast.packedGroup 6 0x10d421684e307c625241a386278f4a15521f1c08d12f20e9c3ed895d061a0034005823d06961cc4320871311a2005420a82210d5e37e2046c7db12ba09dc4a280230042003400583e31162189c3fa8807107a20fc7358861128221dc1db83b9011a043c09981310aa60d1c397873112aa22cc11a896d0eda169c2638ccd23d525b6006800b0d4a3c4c7ec801492a3136c37f49418c4e09dc4a2855112a121de43b86270fea09dc4a28023004225b40998941026125b64038841122e002c3ed8f23235a1dc24a0c72f12821dc243bc807107e2184005800d0c4e1fd43ed895d04ee25140118021021e04cc09885530e5e25543b78771178a169c8f04807801600341f188b10c4e1fd43ed895d04ee25140118021100e04cc09885510aa61cbc1a38955116621dc02f806312da1d4c1cc83b70772169419c808d0b9a08843b686e512d121de005800d0c4e1fd40118277128a008440381310266154c1a388b312aa15444ac87310e5e1f6c4ae8027004a0ddc4b6839910ee0ce24b6c00d00161dbc3b886a50b4e25045e291889283017c03185cf232d201e313800b0fb6043c79181a715b11fd602f8777231d189e005800d0fb6257413b89450046008448c8725122a1e743fa86271236452c2c28807026606bc8f185ea900f1fd4005800d0c4e246c8a589190fb62574392890b158e245c3cd8b7307323c8c8ea874d0ee1189e005800d07c624643ed895d0e4a242c56389170f361fd45b9880717ee243460a8b97127e24e400b90030c4e0cf42938529241641cc4a09187018e13f44b683eb24120c42313c7db12ba002c00683e311622464392890b158e245c3cd87f516e60e644039219122a1e745fb890d182a09dc4a2831b127e24e402f80230042005c07783370266189c0d781bf0332330c2f5836f15760ddc5ff8fde96e709dc4a2805f0046008419d80ef22b604ca403c277128a008c01083a31db245741eb80ef241d1fd63ed895d001a002c48c8725122a1e744858bf7158e09dc4a2830d100e25643fa823d06962dcc78e83a3043a0ce278ec7db12ba1c944868c150f16400c4858ac7243224543ce8b97001600341f188b1127e24e400b8abb204e3f7c3c3821921f20ce419e86270bcd2dce01180210b62330c5b985268feb1f6c403855512b22574006800b12321c9448a879d12162fdc56383e3116225243fa83a30672085c1148f1d12d248442d38dd48feb25243ed895d001a002c48c8725121a30544038959200615544858ac72432245c3cd89150f3a2fdc1f188b10636018401080250fea0cec19c80fd042e423491181c7044e0c444b483770cae09b490885a71baa247c17d9225876e0db2908c6570a4a102c908864107722f12911c72512162fdc49f8939002e409c2d8852522fa344620b8d11045542361c1831105430a841e847f58fb6201c2aa843512ba003400589190e4a243460a89592006242c5639219122a1e745fb8913161e0f8c458893f1272005c1cc920b01fa0cdc313852508164844468917d083a2aec3c887e910ca05043fa908d0edd486e5d987c3070609f2846c6a51d691fd6006800b12321c94486890b17ee149420d841d12262c3c4318b970eb200340058779002a188435387f50b0e159484684fca423009c010800d00c6002c32b846b099e179c2c388ad2422173c2e68bc5011a48561188640a4231dd46ea86e509c9189e1cc872512262c3c18d8061001a002c2d385a90a4622b431389690eea2f1437386db02aa0a4c1ba46278c4e48363528774a4171f6c4ae8725121a3054801890b158e486448b879b17ee2e5c49f8939002e0cf429385290b5241cc2d887e90f76051443a87bd230e13f41ed8abf0841461e49f80170bc23f7c7bec38317ff34241884941927e005c189894109fd1ef606387bc900f1f6c4ae800d00162464392890b158e48645fb8277128a24fc49c854f12aa1e941d1918717fe000c07e833d0a4e14a42d88415100e1eea5ffc725122e1e6c48a879d12162fdc4868c15127e24e45ff907324222aea5ffc4f9127e24e43e58f7d17b22ffc9054f7d83760f247be520b8f9613e449f800d002e002c4d580d306260e0c3c391fb09aa22b42d485ee9357014c1c2831307b205b44d582f0a30f002c00687a507461f6c4ae89190e4a242c5639219122a1e745fb8277128a0c3449f89390046008411e834b230e41cc55d841117b22dcc2955187861a08f41a5800b001a1e941cc84f90fb6257448c8725122a1e744868c150f96482c8c383850626478c879520b801600343ed895d12321c944858bf70a4e478e2d491fb1159461e3ed895d0e4a243460a800b001a0f8c4588277128a0c6c02f8023004203bc07e813101a606fc0cc831306ee0dba3d2c00d0016246439289170f36242c5638277128a0c3402f802300420cec07787fb0f4a08f41a5813122b706bc0df819d18b706647a647fb870a06ec7ee47a58fb62574392890b158e0cec07e833909f2486448a879d17ee24fc49c800d002e002c3d2838323f622b42d48fbb0a4a1e1c3d78411081a2aec11187888f4b1f6c4ae872512162b1c19d80fd2432245c3cd89131902243460a8277127e24e418987a507a10f8e3ed895d04ee251449f8939001a002c1cd837907c6246c3fd85510a9e24644aa87251fba2434489890b122e06ec0da8c151902)))) (q (q (ReplayFast.packedGroup 6 0x5c07c81b11a4e0cfc29484b1043240e2031c08d001a002c2a48062928b189c006800b011a0cec07880fd128a152448e431b801a002c03089190e4a245c3cd890d172e189c6c1402380c2023402f894d0636008c012854f1b492b6601080250cd209b208bc00d0016018448c86270e4a242c5638339127e045c24a80170c4e0034005806112321c9448b879b12ea0f4415283d302d21e1c41189131902249c15f8b7305e2256412183ef207d045e313800d0016018448c8725122e1e6c4ba83d1054a0f4c4858ac71226320402f894d0636008c0128bc515b20fb4247844504862524198834111de045c19d4ad9801a002c030891912ea2f143138725122e1e6c1e983d11226320456c8b7312352f16006800b00c22464392890b158e189c19c4b7383760afc0da831b0046009402f894d0662249c030893f1272005c67287870f5a208c178823d04860d3c916907f12b92b66006800b00c2394c48c4979972e2be24bac05f129a0c6c0118025230125562f884ab09b925060518acc924f003400580611232189c02f894d0636008c012833106661ca41bb89170f360f441e982ef037a25241a089448c4f0034005805f0c4e253243bc5f1100f1bf41ec406180be2534006800b00c2189e1cd880711610186006800b00c2005402f894d0636008c0128331068a23bc1a188b306660ddc0468877123a47c42a3895912aa06f401e84db07a6215c42d87df10fe1e740908627088921de006800b00be253418d8023004a0cc41a188b300c20054177834511de0ccc1bb80f9124e0cea030c06112f2017c4a6831b00460094199838d23490186046831b0046009402f894d06621cbc030800d001621dc1cc839b11621dbc6c087711e261b2c14981a506e921de005800d10ee20b448e48778016003443b88d100be253418d8023004a0cc41a188b304420d1447780f9067e20ec4ba4877811a0c6c011802500be2534198882d12ba002c006834511de03e43978877128225d642b833312d30ddc494494190760cea43bc39917a5201e18d8023004a1f6a3fac8ef01f20cfa046c05f129a0c6c011800d00160094046839b11621f6e1c68332811b017c4a6831b004600340058025011a20ec4208857122e1c944ba833106660d141bb892911dd1e9624a84fc811b0034005808d10ae2ff46b2808d0672085c19d80ef00be253418d8023001a002c012833106860d1445988ef044203e44b4891d16a247bc4aa8959007a216c3ce885710fe1f7c006800b037a048413b801509b63fd4313c4fb0be109de3be8c18811b0cec077805f129a0c6c0118021001a002c012833306ee0f4c0d7813300c706f4477405f811a25e41d3862700be018c49a879b16e5018e3138277128a008401187db12ba02344bc83a700be0cec0778133035e486466585b3127e24e4006801700161d8c3a08ee516e622b442b885b23f620bc63d8bfd0f3a25643928975198617ac1a38abb11661e2c7ef405f8c4e018c3ed895d011a25e42d983a704ee251402f8023004220fc41d886110ae149c07787a50265189e3ed895d011a25e42d983a704ee251449f89390046008400b86270fea1c944ba85510aa625644aa8807107220fc41d8b97182a21843ce8857125e360c29385c11f7242343b180ef01fe1e1c0988abb035e3232403c277128a189c046897900c60e9c02f802300420cec0778131035e06fc0cc8807126a1e6c7a6480780be189c0118277128a00843ed895d011a25e41d3833b01de04c40df8199035e03f419c92190fea1c944ba855312aa018c2d9831b127e24e4006801700161d0c3b188b11dca0dbc7a6837710ae20bc63d83110b8214940e391f28feb018c0468979074e09dc4a2805f004600844858917158e1e6c19d80ef02621e960d78c5b037d189e3ed895d011a25e42d983a7061a003400587f510ee24641a5872512162e345638bf70ec60ce439f86a50a4a189c484840b0c3a1e944b48263100d21de3fa87db12ba02344bc85b3074e09dc4a28027001a002c01285510aa60d1c398895912aa22cc43b8339044225a462a896507de07c44a086a518761d8a4b6c8d90c09250631d85f923cd21de41f883b10c224bc66685250ec625a420586a50c811fd63ed895d011a25e42d983a704ee2514006800b042e0ce441f883b1082218449789170ec61c9439f86a512ea149448483470e62102c645823680c702344bc83a704ee25140118021001a002c3fa8087034e06740988063042e08d419c834710823be448c40638fea067413b89450042008c0d38131010e1f6c4ae808d12f20e9c2d98061001a002c03182f9068e098c48c872512162e345638bf70ec60ce4292873f0d4a1874205890912d2201e2fc863c80c71fd40ce8277128a008401181a7026604c40c380890fb625740468979074e16cc49f8939001a005c00587a512aa189c2a883470e5e256445980630d4a1d8c4978933105e20ec63d879d0f16400c19c85c11f72087456a47f58fb6023413b894500be008c010800b037e043c1e1921f026604c404582d105b61e94313872f00c71e9403189548c4f25540468979074e1f6c31347a58fb6257404689790b660e9c13b8945061a0084006800b004a154c48c834b0e4a09b44858657171a2b1c5fb88d107c71d8c19c861d0a49018e0468979074e1f6c13b894500c6) (ReplayFast.packedGroup 6 0x2a9e390890b17ee1d64290807b00fe17749219241022201f403d807f0e82275c02d805d0eaa32fc553838d2129490e02e8525080e374a920c51900fa01ec03f84ed247f1d044eb523d81c61462591c7231646244c20a8b0f139630bc33489e69d5f0e34757503b92162b1c19e80fd01f20ce40c98913161e2f5c31084151dca45f43d681e50f3e40ea91dca4b1ada291291cc301065a0e2e1c4838b00d548de3c888f8a46b1b8c3ba52338caa2e52917cb4b0c3d48b61a18345008d488e2759222a45717dc30b522789ea172c0a9857ca447150c28b521b8602460a908c17302b5482e1c78750a41308c431d51fd9c562dd48fdc1a90211467e276919f197d47ce06791e723e3311c27f51ef9376004400788eea3d713642c88c5aa3cf06ec2c985eaa3c7060407351e18d4e28c28eeca0b145e28cc7b78a22a3ab2bdc53951b388ba32d28d6c09d013246ae136873104d146961768ad4a32f0f6c292519180fa01ec03f84ed0a4a16a44eb51738df233563aa837707b120663948915181a243460a8b97047a10d48c789bb0a9220644e94b498c020c3404f809d0132016c5a48cd513be1c845918913042e2c3c136861f0426248435281d30d161c3c6754cd599aa279c391890b158e2fdc70185f90db6309c31d89d3042e0ce41cc91730ee92d262058b4913be33544f38e030bf21b6c31c4b498132027c205846b07c21804086809d00ba1c844868913122e3044587879b0c0a07845d5826d1a42085c4f386210df2101c3aa854f06ee343c4dd400b80162d227d7c00b1f5d45ee005917aa2a3002c8a84c73801631ca5edc00b17b53ffe0058ffe986f002c61b4fab80163eaa041c00b01053cae0058f2a8103002c0404035801600d2042c00b010900de00580369e7f002c79f4039801600e24d3c00b134d35d60058d7491cf002c4734add80162b72573c00b15cd01ae005806a90331c944858ac724322fdc4898b0f121a2e5c48b897b011e24f432b866913be279c5b38e030cf2464420d8e4307460e6c55d8819103e161c0468e51204a0cdc8c3921b22f946463928913161e242c5fb8b67158e486448b879b121a30545cb897b011e24f430f852916461acc19b8227211a41428c7c08f127a410e06681bd12b2048482187a1008546260c2817906e1461e8d984fea0ff100c28e4f4d8d4e38da789c54f01cd361e005871b006a00e46c380151e9a161483f89190e4224543ce8f13123a14fc5ac85a71b8a240a789c00b20fe24646c380151e9a1c8448a879d12162fdc04285a109ca16644568585006a00e401985a91b8a17ac48181af1e26425c69388eea12f153c099507f9e4641fc48e4f2380161c6c791507f80163d342d180810b4206fc0428d8709ca16644568585002a00d401c80330b5241fc4818f130a9a11bc33588b305de04cc47781bd0bd6234c3cd83d9222e0ddc1d387510eee244283fc00b1e9a166445685a90b0a361c00a8719006e00e426d8dc51196233463d8e6b199a234431f86430caa1a948d586fe9e9b1d3c83f88ad212e1ddc7a65097801624643aa871b212e1474041914b0e32021483f915b0d1e4774484515b893212028a5c2b12321426615a82faa12f2c5c84c507f801602043aa907f0e9e361c38d8895212e1ddc48c8721121a305484c851d22960c2c8bd83950932431a8a5c00b0e360e3c1b183910b021264035509986ee02fc191831311e9425e005871b010202143bf85dd1e47150c79f4d878016020401a8039010a3c8c3a787551aa61df41bb891112320e9c6c3907f0bba2f248c688eea0ff1c6c2be8b29207f05dc0ac4d879b0e2442791c599115a3c8c6aa8f4d8e822442791c00b0b3222b444a8d75071e3c763a488b09e27060c2d285150a2211a277cc2af052135960058d649bf305e40ad4da58bf21b6c3214d658d4a1abc4d388d099970cbc1998343041d32362fc86429917170c1d5876298b716cc2f34acb87e20fa45654c558b3213b484c463d8bf21b2431e4c3b96ce106c23b87c4978b2b645b98bc497ff14a42588526978b3f0c55d8247054a1e1a5b9c21f0586188256cc1ef03ca2b324bac1eb062925c607c811a92cb17e436f919492bb1de43b74959870607cc18c494d882a25262d48524928b172c29c493f885e14fa2dfc0f70b7e149a175c2eb03de091a49ccc11168d249e267846a8feb06f408d462795a200fc207844086370a9412641178ef21dc2046c5a90a4d018e2bd84cb0d11018637085cd0ee9017e16882fa804f1dd43808770804b0f44011c79b11450036162800c802f071c188400d857e0f42005c92712e2005c4b2800b23fa2522005c00b001a008c468862700c241f448c4023802e25944938971004e00943228c54804336e42944017801a002c0308919124e25c4313805f129a008401287251216245c563879b12ea0f441e982e3022e240c031895d002e19a456c8273042e0d043fa40178c4e0034005806112321c9448b879b12ea0f4c08b890300c625741e882a5122a1e7449f8939002e22cc01182e512b20c6c0da808d0f761ebc2d8848f212d0236006800b00c22464392890d172e242c5638bf70c4e245c3cd897507a60f44152811712062514031895d11660b940118959063602344898bd700be24e400b87a30f9a010406885010c060fa412482190f110236313893f1272)) (q (ReplayFast.packedGroup 6 0x3ce449788cb10ae2c344f585f313be17dc44a85f513c601f403d807f0eaa359c390837713ce244c353924d22462c3c4f789bf0c3e18842e486630816275c4e5858709b6103c20989cf0bde46b45e48dec960b3ce42f985f524921bcc4f38cf913a6232c58689eb013e026458285a71b8a36c44e589bb0a922dc42388e73139d2c1667c89d30be6277c2fa89e324921bcc4f386a7161a27ac38b8b051d4614da582cf390be617d492486f319f2141466e89ef160a1dd41cc89d310ae17dc44a807f1d0226ec0de91a699f317cc03f8521086617d492486f313ce2c344f589df13c6027c04c8721121a244c5cb8b0f1e32272c23583e107fa33e2379c09f013a01f403f870f0e2a1de43795249961a27ac2f989df0bea278c04f809d0e42244c587924913ce196c4e58d670a0a105430f8d1f0d4a33bc4f74d678bea359c4f15249961a27ac2f989df0e42244c587890d172e17dc44a80a10bea278c300897b127a1a9c30f92490a0a02dc78c841b0b32272c4e784fd0cc6124c1fa89bf10d2445456852498be6277c58689eb1e721c844898b0f0bea278c35386210c3e102c46588570bee225438b875506ee448c4df866313961054207841313a646b429f91b58b4e37128d6c0a1011e24f408189bb157e0e940d883d2a24717cc4ef8b0d13d617d44f190178d4e46a279ccbfd161a1c844f54e9b82ae0dca740c7170a92040c49f4e058bf21c5c8da4dd381ae156a6ddc1651b6f448c26e4d4f9126137268bc9df0bf217cc7024b0d961a27bc5d1c8811a392c365868cdd13b5248e49189e6961b2c346a7872b202d2c365d18b0d13cd338e340857a97472e8c4e1888391021d3c3aa8777071a220a5d1c6011a9e220404e809900b60c345d18e030bf217f467182131a2e18140f889bf0e9e1cbc395827299c7274c4ef830d19c6272c20a888100b601643a787550eee27bc1cb8e9b186616cc6dd8dd299c718046a788810a9a36dc395874e974718046a7888112f6023c49e805d11ba237c5d388351d023ce44e78ce31396151c2a989d31376334406685930a022e8c2fc85fd112a36dc050872b15961d4c83fc3770631338e02e88811a9e18047408f39139e23745b583ef20fe26ec2a589d309b610f420a89df0bf2338a83fc05d1102353c3008e811e72273c1f788dd174e33da79cc7170a9a41fa740c8dd16d62e9c46a8b4b061a18046a7805b00b23ce42fc85fd13be084c74089cb2492150c2a889d31376105426d86230886085c01e91ad137d492602c830d1d02272c05f8d31139d3a062a9854d01d9353e49189e72492276c6a785f91c05353e02e87171102353c4e785172492100c4ed892313ce14641f09017013e026403e807b00fe277c92885fd112a037483d877713de333c926892f11b236743028c3303e23a02928d24913b6248c6754e8188163a02927c5db0a71353e80b8d4f0efa279a926ce9b0e7e278c3a18dd3138d333e38b807d00f601fc02e85a70b66274c29c85ad199e275c241857d0bfa02cc44a4d4fa492276c27c901711021c5c03e807b00fe017434989e30eee1d542fc85fd13de0ddc4ef8895080e3a6c6a78c33161e24c43a189c71ba6169c2d68aff13ad374e2fe88950e321c5c03e807b00fe1d8c3a0839913ae055c74e85809a9f1c5c2058dd313a614dc29d85a7020626ec1d381bd1a9e1d8a667c717199d492e0ab8580a493405c3bb89ef19bb17d466e524785de136c37f924591fe36746e45243821a1d3a673c09f013a339a920cec504693e86276871c9dbf16146644d638732323a6a6c72312162b1c4868c15013a026c04c8bb30626078405f826d1dbe04ca553c09b013201ec6c8450d8a1a277c6b18d4d0c8a279c32589bf1f422a9c4e5897b011e24f407f80fd0e52242c5c68ac717ee46442d990f50b822af41d986b70ec5464610c91e48b832fdc2e04d4d9f422a9c4e589db021a1c844868b971a99358e28689df1ac617e466e4d63954e272c7d08725121a2e5c6b189db021a35366a689cf131f01f403d807f00ba1d044eb84ed131d39f61b287549a9b03bc04d809907de35326b1cfa101de1c944868c15172e01f403d807f0c1e18441f081e1232241ec73e89cf248202fc28a8d62a48301f403d807f21ce48fa73ec09b0132140405f80cd1cf94646308860f07c203bc04d8099040646444e78d4d8a0202fc0998d4ca323225427780dd0a32439c05b50798be63eda7d0c72112162fdc8234e598b0a16cc60d4aa78b661c844858bf70a4e14345538fa10e42242c5fb890d172e304407789df0cae26fc2d989db013e026c04c80f9137604cc83c83e11cb141e605f807d00f601fc28089cf01c636b483d4fa18b66027c04c8fa108dd3e967d287249b2304e409d80ab021d2a9e28689df013e0264324846f081632242d985248a1b25ec04f8099011e24f42d98721121a244c4858b97161e2e345fb850d1646272c55389cf0a4e1494205841b083a374c23783e10cc6196c28089bf13ce41a43578763032641e2591cbf719991436086850c954f186c2908d910cb60ff44f38dd30d5e48ba286c5b313b61c844858bf7121a3044290807f00f6186c047807d127a2a9c4dd92430a1a1464071907b1b362b8c20d8415083a374c4e583e11b2218140f889bf162a2c8a286c09b0132464466685271ba6272c077850d212d) (q (ReplayFast.packedGroup 6 0x1e6c1ea848d00fa01ec03f89bb2282270c1c689c7206236c44f785870b92275a4bfcb0d13d6141c3798721122e1e6c4898b0f121a30543d2848d00ba101c086809f013a02642388469081614d430f8623042e1d541bb8bdf19ae08844df82690cd207844f38bb30df2270c1bb838d12fe271a66bc9bb06ee2c340de83d30736271c1c6834c97bf0ddc04d809900fa01ec03f8139026602fc193831320f51e9624687170a722f7c3d24ccf836617aa5efc6f3161a27ac24687170a6e102c283809f0e42244c58786230c3e0174203809900fe186c21784710a72040c44a82210bfa26fc4f186690d4e279a3d2c9bb0f4a01ec0844b5b8b0e275a3d2c6f3021a2c344f58507139e0f5438b807d00f601fc059857d13ae161c6d843d58b4e123437989db161a27ac30d8507139e1c5c03f8721121a30441ea89cb168e10bc29b848d0c36141c37989db161a01fc5d5855d0bfa3a0444a43d5999e2c344f58507139e1c8448b879b12262c3c4868b970b4e123438b897b011e24f415483d50c3e188420584b1038e14dc2a489bb17be08a482643d58de6333c4ed8603161a27ac28389cf0e4224345cb87a5096a333c37989db0c062c344f58507139e1c8448b879b122a1e744898b0f121a2e5c2d3848d0a421c5c4bd808f07aa188c205853716b622f45ef8abb0d8213f42c385c4999f10d437989db161a27ac28389cf0e42245c3cd89150f3a244c58785a7091a148438b8b8307e20fa466786230c42102c258841f0a6e2d6c4394ccf8de62c344f589db0a0e273c5c183e907e210d439089170f3624543ce8913161e1234290897b011e0f5430f84b1083e21d45ef82290f752f7e379810d0eaa0ddc0cb818f07a50f561638bdf032e063c1ea85b913dd0f56379810d0eaa0ddc6a989e70df20f525efc4b50d4a1bcc086875506ee169c4bd808f15762d6c66789ef1aa61dd44f3839917bd2d6e379810d0eaa0ddc2a489bb16b6279c6a989ef0ec224a25adc507139e1bcc4ed808f127a1bdc34f8fdf23ae1e1a246c6f313b62c344f58507139e25ec047893d13a61c844868913121630445cb8c81161e2fdc5b38b5b13962d1c1f78415199a0aa427e85010c3e188c294848d02da0b1c7554b5b80fe186c21986f30a0e0174203809f01322d6c2344c55816615f25adc6f313b62c344f58507139e274c39089170f36244c587890d172e0434047893d0eaa0ddc5ad89c3071a271c1cd8d8307a20a9462a84fd170612545d587af00ae19e43fe88f30d422d541778621038e07d262ac6f3021a1d544ed8b0d13d6141c4e789d30e420e344e3839b12262c3c4858bf716ce2b1c4bd808f127a0fa47214b5b8de604343aa8377161a27ac5ad8bb296e30a941e84b5b8de6276c58689eb0a0e273c390890b17ee244c587890d172e24544bd808f127a2eac30182a903d619e427e8501092a033c06387af19ca1e24443858718752d5637c889a8a0f2c344f586f3021a1c5c03e807b00fe2dc428c80bf0a0e17f444a80dd20f62c66391890d182a4242389c21704d9141e4f186f313b631544e98b1919b21bcc58689eb00ba141c2018b71013e0264237842913be102c5aa809f013a347c30f89ef0d4a1de43894b1998aa274c4f187170de604345b8851900ba141c2018b0d13d611245ac853701562d6c33489bf16322dc428383e10de6276c086807b00fe18140f887551aa6270c2ed838d1e3d31564f18b71161a27ac379810d0a1a27bc6a98b5b8de62d6a5b8c6f30a0e0f8458689eb13b62dc45d58b8296e32c344f5805d0de6141c201854113a611740868717013e027403e807b00fe1c844858b8d16e227bc2ee85b3249a1d044f389d719c61c3a5b8c6f3021a276c58689eb0bf2277c28383e10e422434608875506ee18140f089170f36244c587805d0806153c4dd845d013a026469089e7037a45cc1ec862105de085c66b45078de604344ed8717013e026403f851d0a2e141c2fc8c5516e211ac876843296e32dc4379810d0e2e14744ed85170a0e17f444a80d713762c344f5807f0e4224543ce80ab1396156c70285a71e9234846ab89e698ab01ec03e807f16e2275c379810d0e2e14744ed85170a0e17f444a80d713762c344f5872112162fdc0558c551c0a368c4e94c5596e21bcc4ed810d0e2e147428b85070bf22c3403d807f1e92175c69090ed0cd92dc6379810d0e2e14744ed85170a0e17f444a8b0d13d601fc03e807b01ba41ec390890d182a3152582c599016d1bce2fa8b7100f601f403f871700ba120c58285850de615ec66e4b718de62c142c28f3910ae2c344f585f313be17dc44a85f513c61c5c3aa8d670e420ddc4f389130d4e448c58789bf0c3e1884331840b13963c64207841313a646b429f46f3960a16142fa89e30be6277c58689eb16e2274c3798d6713ce448c67c89bf0cc6272a379c5f316e2274c2d38b0d13d6277c2fa89e3011e24f437989e70d4e1c84489890b1c6a2c3c5fb841b1bdb10743108cfb962a149a67ccb551e312dc62d38b050b0a3ce449785f30bea01f403d807f16e21bcc4f3924d13de172466ec9d70b0e273c3aa85f313be2c344f585f513c61bcc4f386a70e46244c5878621042e243460a8b050b0a3ce447f885706ee33744df8cc505de17941ec4cdd8e2e027404c827104da07843058cfb0a392dc62d38b050b0a) (ReplayFast.packedGroup 6 0x102c67589eb0e46244c640843d07de273c300810d00fe0174344868b085a120427585c9190e15f2363d2370d8d33ae7448ceb231f248c6c289ee9d13248c72789ee98270f5449189ef18263a244f34f4f87aa085c8c78f4f107e210443089170e4627ac32991a50c7d463e49189ef07aa085c60989e701f2463a8d2c40b085214a44e94f4f842e0cec1cc91231e9e27aa8c7c9d308523a267448642a247248c4f78601021a34727a7c3d5124627bc60989e70e46242c5fb869313c61b6c3ba86430b4e102c2148f4f13a5304e3688c12a14b03bc07c8b7513a5419e300810d0ea9303e19e8c0f0491417601e81bd05de136c2f788cb101e21fc12686031fe93d461f88e509e730a9415583d89da3125424785f09d430f2c1234e858b6e419a6edc7a100812fa610a81de954f0f5403e807b00fe1d0438e84ed13ad248e4bd808f127a0e9c49189bf17d22c4c4ef8ddb13d61c844858917171a2b1c3cd8aa70ec647944f385b70b7208741778ddf8d3a1eb40b38b0296270e9c5894ddb9bbe376c4f34ddf813e02746ef4ddb97d2248c4df83a705de376c42c88531cd62e3437f876309b616cc4e58dd113a5376e49189bf05de180408683a711352fa65f489df00f601f403f874113ae1a947428ddb13ce1aa44f18601021a0f543a189c70d161d54147836112fe1c72742c9eb124626fc300810d00fa01ec03f8ce320f607c46eecd611765338e3a18c41138d2fa649189bf074e1abc11089e71d0a1df45dd89ea931f2b1c19c4923813e02744c789e712461a945f489eb0cce1c3a5f4c9230d4a263c4f3872512162b1c5fb8be90b6614948f2861d1bba19444ef4be980f601f403f898f13ce248c352872512161d044eb8ac7121a30544e98be913be1ae44f184f100f601f403f874113ae0e9c3ac83c307aa1a2c64387430676271c077828f17ca225483d8309017a3b441b74c8780f601646438013051e0562643c07d00b622540ab829097d3027c04e8c8695af13cc38e4923931e279c49189eb16f62a9e1d3807d0eb201ec1e1860107aa01fc3b1873f0e861d042d385b313c6271c4eb810d13a613c42be815719c622541478eaf0d160db483d86c906ee2b5c4ef49239246263e37a83a70eb2180455389eb0efe1c8c48b879b131e06f41e98377021a1d5a4c7c9eb0e46242c5fb8ac7171a0e9c3ac860113762fa44e7898f06761d8c07785a70b66436c4e985450a71263e4dd86a50d5e277c0868ea113a6151479c898e9d430f542d98525214a47925f4c9eb0e46242c5fb8b8d07aa13e45f489d30b66143429287630aaa102c35286af19d2277a5f4c9bb0e46242c5638b8d047a01f403d807f17d2272c2a48f3906761d043b180ef13ae169c7504f3987aa1a9435789df18ab195c6134be98e46244c640890d172e023c49e84db07de4172553c6f50eb218041ea809d0136026403e805b00fe220479c8aa717d226ec1a3854b02763a045ca86550de21a4c4f1868b0eaa0cac1c6903704d12fa655386011e72273c1d3897b011e01f403d893d00fe06f45f485a70b6e16e42d689d718aa215c46583d307ae0a8c1748abb1fbe17c426d8f5113960e148914c5589e20444440807b10fe463c26d83ef087a102c29f8c550211463e41787df1b2608f44e5918f224719ac2a38b9513852fa60de83a7224624cc49a879d0f362fa2891c3a707aa01f403d807f0ec61d0c3a086a50d5e271c4eb89df09e2195431d871d045e3f8e1848894954f274c2d98aa71c9a26ea553c6011e72273c4e9823d074e023c49e8111068e2a9c2a989cb09b60fbc7f1889910f6417627e8445007e1a7c826cfdf0f413f8e2d983d5171a2fdc3b18ccd0a4a1a944ef840b0caa18e279ccf391396136c7f189d3209a26ec2a88347154d41362d983a7037a1bcc818c8c70bdd3f8e440805d1e93100c9114f3991020e9c1ea809f013201642a68bf50cd611bc39c840b068e26ec79c89d309d62b7c07380af0e393ce62d98afb1b723d3a78fc0bf0626038c4e14ea384063f8a748c2c715753a3e378868a9d03026c04c8059027604e405580ea9c0b0ba48d24d69991e18ea571c41515c621ea6b3c3c303aa0dd26a6c3d500ba1a9435489e30d1624ec86e4d21896a417257fc4f515fd347e1018332987f00f461f4d1787aa15f438e83011d1d338e05c8e8f19bb0c1c44a4cd985de0f6266bc6430c72094c33b4bdf874e2bea586c48112ff13d444a47a5819a26ea379cac715f512368868aba87ab1bcc1ea89df0bf2278c0868d691a2e0f56379810d161a27ac1ea8721122a245c3ce879b12fe27bc3aa8d5306ee279c24689bb0a0f06f45d5448d8f4a2c344f586f313b6141c4e7810d12fe27bc6a989e71c0617f444a83d5091a186c03e807b00fe152474089cb0b922d6c60d4bab900e17ba4bfcb0d13d61e9424686f3021a141c4e7872112162e341ea924d122a1e748f3897f139615244dd807d00f601fc3aa83770e86271c1c6914120f525fe37989db161a27ac28389cf0f4a1c8448a879d121a30441ea808f127a2d1c7dc8bab055219e47ea47a58f4a123437989db161a27ac30d8507139e043438b807d00f601fc390890d12163044563897f139610bc5a3853b01de1d541bb8bdf19ae41ec0f889bf0676353433683a71aa627ba66bc38d1d212f7e1bb8b0d13d6141c4e78721122e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41ec39089150f3a243460a871f17660ddc18a87550b0a02dc2cc85f11c0604644dd4ab3813a274c4ef8415021a276c32e89bf06431ca41108ab685cf1ca4591890a813b0b9c08689db13ce19644f5864513be1c9c4858ac70cba26fc1108913161e47944f78d4513ce027c04e8cee85cf04344ed83d500b6136c19089eb0cc2191c4df89df05ce215c46588ff15660bbc37f86a50d4e2b9c30b89e3039e1a2a559c9df137e14842829223139e136c55989bb12f6023c49e82ef037a1bfc68185f11e721ac4359908a956704344ed83d5013602641a2854b0276185c10183251d110b9e19089eb021a276c33086470a42141491182e71076203c08689db0c8e277c33089bf07aa08846c689bb007a2acc1244d8d821a276c33089bf0c8e277c110809b01320d142a58edd02710b9e41d89df137e10d404d809900fa01ec03f907b04420b9c19e89bb01de152c0998d8d085e14ea727c77f0e9d0c862908505021a276c1ea807d00f601fc3aa861706ee07841908e4f04063b4a190c1e106ee0f5403e807b00fe1c741908ed3976641ea744ce4f0e39380e08689db07aa183c30b866304ba15547404d4b887a177c6664c8781c6304e1a08330976b2b7c0558b4296930a9c15182469387075c11a4819842e2ed2401c0bf181a0482298c6470e710b9e11084db007a203c41d887f0496092419e8ff508860b9c0f183db0826380a086d1231006180402d810d10320e641cd89c70a62270c1c68eaf06020cb4491c1cf041d14c649189ef190e20641cd89c707321de44f3810d137e0bbc4f588030e42244c5eb890d182a304c4dd83d50136026403d81f10d26091c5d9831513c6085c1108377017e277c098813b0db6190c59b8531021d206649189ef190e27ac39089170f361de44f3810d137e0bbc1e8837720cd043640c89c7021a352c4e1410d9692085c4f588030e42242c563890d182a18040868c131376026c04c833d01de424c0984b499032271c40189eb0c02027404c807d00f6016c03f826903c22d241cc8d4b20f6084c4908bb3060e3b4a6a5c601021a31025a4c099013a200c13481e11032271c4f5872112162b1c4868c150c02043460989bb01360cec0778131017e0c54744481993d6200c390890b158e243460a8601021a304c4dd809d013602641cd83390676085c07782690262078467889c306561d52401c9eb124627bc6438721122e1e6c4858ac7121a30543bc89e70c02043460989bb013a026c04c807d00f601fc5a489c707360ce419d821701de3c7c4df834120f633c41bc8cf303c207ac189800d037609b405f80a30266200c40c8d4b1395200e643892313de1de460989bb0c02273c069854f0f9219b4401861b04553c7e48b879b1ac2443a5a4c601021a2d24744cc41138534968fa838696930d444f58721121a3054300830d069608f474489cf20062d246a589cb1e3e195c4ef892313de321c4f58721121a3054801890b158e244c587877913ce304c4dd897b01360264047893d0d261a7434f8d250f5e339405f80c7026603bc19e9169044e1ac43c490a58832187a78fc09f013201748524d4b92263204643892313de1de44f38c13011e24f41f784db088a442401f4b49924627bc64389eb0e42243460a9003061a0d2c11e891319021de44f38c13011e24f434e869f0f0e1e8401f88191a96272a40cc92313de27ac40c8b489d13248c4f78c87061a0d2c11e89eb0e42242c5638913190239ac4868c150ef2279c300810d182626ec4bd808f20ce0ddc5d98f1f1d1215142a789d31396486426d91270c0610f42228411234b399c01f4e898136026403d85191d1204ca8c7c54f0a3145ce07183329e9f03bc749c4f117013a2627784eb021d34968018923011e24f44ac8cc90b22161c675c7b30fe5339e1e983d905820bc2609cc1313ce248c4f78779190f18049214c13924627bc300810d182634744f54c138e42245c3cd8601021a304c0de875506ee0e3474983d298271c8448b879b0c02043403e807b00fe41ec60981bd22e5304e60989df0e42244c34e8b0f0c3e188448b879b122a1e746068601021a023c49e869f0eaa0ddc0de8bab001a24a48b383371a25304e0888ce713963a247a789c319d6349432b8c13231e33ac4f58ce713961c8c4858ac7190e10a468389d2a31f0f54321807d069e08d400981d7039a239a727c4f31129304e318862f182534966758e8919ce272c49189ef0222180472791a499d7248c4f78d2519d53d3e49189ef1e9e1b6c8d3918f13d5469e49189ef1e9e1b6c74489cf19ce272c08886010e3e469432b89bf03e21c8c4868c151b9946961ea809f01320174613855921493d3e7a789e2a14b101c2384f4f99ce272c49189ef013e027434989e70da2193c3874e899d1227ac67389cb190e42945dc833c9d13248c4f78ce71396194c2a68d858eee1cca673cce713ce3a244f5892313de1a4c4f186db1b093a2649189ef19ce279c26d8601021a06f43948915122e1e743cd85ef0b4e1a4c4f186db0eea0e648d34d0196b6273a673cce712463402673c92319ce27ba643cf4f1396085c1ea8e890c8618ec2058c870ca219344df89eb0432087401e8727122624546408c0d0886110426883e51f8e380e4bd808f127a03d40788abc990f279c7018f4f1396279c26d821707aa248c4f78e890c86) (ReplayFast.packedGroup 6 0x1ee677890c80b301644e5810d13b60f5403d865f0cc6196c32489eb137e279c4ef82ef0e42244c5eb8221048e078430b83e107fa11743d2407d841a185a03dc10d13b60f5404c89eb0e4a24345cb8c150a0a273c05b83e109fa1614308807f00fa01ec04e907b1103078402e47a580fe01f403d809d20f627ac4e78725121a0d2c44a8e810f49026608689db07aa3e4c04c409f8236026e3f288a2813304344ed807f00fa01ec04e907b00b2272c6cf89cf07aa026442b809f0b0e275c04d89bb019a06f46e68cf31066271c606811b01f2274c7138e6e81370264497810d13b637644f380591396367c04e85531d020d1c4df8ab713be37445b689d30eee27bc1d385b31a9a1d8a04cc07f00fa01ec04e907b021a276c02c89cb1b3e273c440809b013220bc41d8311062a37341bb80bf1376154c099875301de1ddc74a833a813f04344ed807f00fa01ec04e907b00b2272c6cf89cf013e2e744dd409f813a04344ed80591396367c4e7809f0132154c740847108de0d1c1f0840b137e2adc4ef8dd116da274c3bb84fd18f227ba55bc10d13b637644f382ef0442091c5d1880b13de2b1c8f2497f87c218624bdc3fd0a3922565cb8500910702fc1974505821a276c02c89cb07aa2aaa04ec8830a0a02744e745058a0a04344ed83d50c1e220c4f58725121a2e5c282810d13b60f5403e807b00fe0f8427e8acf0b0e275c38e8c9312fd141644189eb021a276c02c89cb07aa198c32d86490e5226fc4f389df121a244c48b82ef04422e5c5eb879b048e078430b83e107fa273c27e85850eaa0ddc1c6910f138d027608689db00b2272c1fe89eb07aa2c1430786170cc6196c55b8729137e279c4dd891705de06f43cd8cd480b7004c10188e680b3016404e83e1021a276c6ec89eb00b627bc6a98585160a39444e7405b821a276c02c8dd9086a016c67189eb0a0a2c14290889480b704344ed80591bb227ac390890b158e01f403d807f20f6016c32e8645137e277c286c3a715ed0c96275840080b704344ed80591bb227ac1ea861103c2016c08689db00b237644f58721121a305404e84350a4214342aa850f00bb3584188405b8a0a377202cc10d13b635ec02e843507aa016c02c8b050eaa1d3c3bf897b0c8e1844192871d1c0207447f18396864b13ac192497b9af601744f789e709b602741f089df0d5e25ec27589e313a525ee4f3805d13de277c357807f086a02742178d7b160a1d3c3bf875509b60f844f189d30a8625ec56f49e3882a10f4917887a92f70f5402d80590a761c7470080ab19ba0e5a49ec3070e3922562aa850c80bb01745d189ea80bb2c344f18d1513be279c26d809d07c222546bd893d07aa016c02c8d0109d6380402e8307072d24f64f38b0d13c634544ef84db013a0f843908913190210f420a85050ea9017658689e31a2a277c4f384db013a0f841ea805d1a0222564e9808f882a2df4392405d912a028458689e31a2a277c4f3807f086a027421784db07c20f544bd808f00fa01ec02d893d00ba2b3c18480b520f6271c148872507361a3c34589131216245c24086a51cd632045878ac70f362e04893843d1d6a402c8be89d29a2b027421a83d500fa016c03f805d0db61a243458401090213b468a8aee961b2e8c4f58d17161a1d5268bc9e7174627ac34a8697021a276c26d83d500fa01ec03f83771a2e277c6c689bf0c9618445db81e11da536364bd808f127a0bbc3948913122e39ac3cd8cc507b21ab43558d0d836a343268bc4db013a0f841ea805b00b235144e98d7b1a022b3c68b4d7b813a10d402e84009a8b3c6420a8d049a2f389c1cb4d1583b6225418482909a0313ac38e4cef972e13f2586cb05139e1614739809c9567030418a4aa783c22eca192c3d500fe13bc2168895039a18fa04ec09d016f04344ed83d50c1d027608689db07aa02744e980b713d6220432c86610c8e279c4df89df082a2a9c30b820315661494440810d13b62acc20a84db00fa01ec02d807f115631ec5fb8c81161e232c2218f19064a371401e89e3052226ec1808c4b1c3625fc6804ab380fa01ec03f85a70b52275c4bf8d16954f02dc4f5809d13a604344ed83d50c2e04344ed865913ce19844df864713be10541ea893b154e2d2c78c89e30d161a946bd4aa7821a276c32389df082a19644f38661137e01fc03e807b1b86016c10680131276136c1ea809b0132016443d8443007a26ec19288e910c2149429485a901de275c38e84ed01d604c43988132864b105426d887b088623ec1ea8f1913c61a2c35290830dfd046626d86af245e345205bc09d13a610d408689db0e3e02dc325864513ce046419289e3156627bc28685550ab6396455b8dc3154d2ade08689db0406038c28e84ef11292ace08689db07aa01f402d807f00ba1b6c34586891276073c1488301161a312a192c9bf09b610d41ea805b00fe0c941068725039a244c2168e6b0c861a94662432593a604344ed83d50136026403e807b00fe080c34b86950e42244c48589151cd62b1c3ce8ab30b52275c4bf871d06020c14192831d138e043c098839b1c2d2ace26d897b011e24f485485ef19ca06d466286ad0d561eb208cc10d13b60f5430b40b7821a276c1ea8617013a274c4ef84151566279c26d810d13b61c7c21a867504121c844898c810886078403f807d00f6)) (q (ReplayFast.packedGroup 6 0x1cfc53a52918e2e30da947c74114dd3d7627584ed14de3d74946c74114f54a2e38b868a9ebb3d74944c779250f354c942c75125030e3c6ba4f5d89d64a043928913161e13bc48e84ed0e361c5c53b869314ea1a2c4e786a50dc23d7465b86210ece085c1b68eaf03be0ddc5538a289bdf0cb46f78332a5071a4c53b528189d613bc48e828f14ea13b43a28a6ea4ff1c5c3728775098e190a5b8c2ab16e10a8615382a0a4f3153c28b83f90a321bac14d927911ea418c51680e107c2288c0ae81591e761d3c044857b1e2e17f414287550d160ddc93f8a350eee416a93fc1c51382252c3a18a370d961b6c5198a2f17063dbc1cd81f51fba1ffc0dd869d0f6549f60ad806b034649ee1c7828306d949e605d922ca4ef1b34367800ea4eb49d42fe88b2a4eb1a2434782d90d9a41b2916c0d7231d016602c922ca473016491c400b80b2002a7d7c0591f5d45ee02c917a98e701646394bdb80b22f6a61bc059186d3eae02c8faa80230164008400f80b2003a6bac0591ae92b7602c8adc968301645a0404780b2011a024c05900912cee02c8b3a80d70164035527386e60db40d18df8a4e30c4418a860502d6124c3d7526f884e1902936c05900fe003c00880390c8149ae02c859b0b2e01aa934c0e302fa05fc8c1871b0a3104fe3d7813f0f75499e15b8212a4cb05dc0ad52638bee2462835c05920d520de02c85cd0b9e20da930c5a70ee1497e3c58786a4bb0e9c551525b96162c4419d525989e604221c5c059071536de2f390f31b6d495e02c865308d6119c2a98046a4ab3c0c04e52538a6e14fc2a48108a4a301641c8838f06be01ac56e847d0afd41b602c906ca49b1314924c4f10b063a4c2bd924382f235ea91bd1f50a7213ac27980e8a3eb02ac08451e1876e0db416c87749ddf06ac77747b78f6e18128d6c41309a2110a8b0c22103e2181446a88df158e205441a8339048e0f1c18850a185ba08d24c7c98f101536262cb858080bf16cc726402380b2017c3a791270b0a1d441c9917b071a35d424d8f5b1476292c011916122c61dc43b788b10b4e132c371800f2142174c05f80d5147a13fc6c489f4a2c71a3c34482d90521458602c802300be1d441c6874f224e3d6c525917b09360e4c6ba85fd0d1e1a2416c86e112821dc479685d309ed008e02c805f0ea20e343a791271eb6292c1c98d75147645ec24d848706ee002c2c2915f22c21a9416f86e10db61dac8a58a431282069c0d18023002607142fe83031e5a1a3c27b89bb0c2e29048b1898d129e271427e84ff07d202fc19891ad13ea0d141a08a49235228328d6c0cb01863be28b1c899172e2d2c48686210c3e1c84110840b1492283429e83430a96239a011c39922a21a3c38b8719116202f405f80d513ea06f427f802307a5250602c8011001e22c202fc0590e9e449c2c283511ed61d244ea895f133a1d441bb839322f635d4243849b14c2017c5429163073245848a5915f0d4a1b6c53f87211226242c48b8e51161e2b1c3cd8cc907a60f4430f8eb5067606ec17683db1281457e344915f0d19458e7b5876f0e923dac8df8a7f06a21a9436586e30dc2452c4eb8721121a244c48589151ca22e5c5878bf70f3a13fc310861f07b6458c3b851a796ce45f61cd8e42a2c7061c4af89d50b4e174c2f38a6f09a641a455f405f80b21d3c89383511ed61d243a8839322f6126c6ba83770b0a45848a5805f0ee246fc3b785a7099629fc37189d70ba629bc730839b1ede29444528a150e7627f202fc37706a2017c8b1868f0d120b644df89cb22a21b6c4dd801314fe3dbc50a834304d20cc439b812d11cd458e02c837706a21c5c38c85fd0bf222b453f91510d1a0b7c370800f034e068c11d80bd1ede0cac19380d5142a1cd4134866b0091458636586890d1a1dbc8afc5fd22a30b5c148514b948e1d24541512780b216748bd8750a24723a443085b31999428638c871703524282884c60f0c3211c42fb8045041943fe260848096c7195c5b1508386120c1c47a50678dce1dd26bdc1a11af540de2dc8aba9e8b06ac7a2500b8c8a18ea7ffc3ef08793fbe324863a9fc7053c1b94fcb850e1a2a7e1c4250a6d3d160d1857c9e3f01141344f0f96ce390a77ccad116053b4e3498a2c89af135c1f6843c9d2b01142ac4e898926417a740c6d70ed93996083808084c3016413080469cb303e44f94e279a86288a70dc1b521a9385e2a389c69c0708bc1374e01856e0db26ecc6b91625374624d84829b8729040f88a0c9b3f069c1dd4d8d8b0615ec0bc81589af702cc0ac4d4d94aa345e1f78e649a2b0164007915099c728cc8f08a2e892f12e424b84e499bb03343fa41c1837e07040bd8045026d324e16b868a98f31744370876c984310541f784db174743fc6664b8b85be1bb25c0c0f9019a06f457d8d2902352bc65788afa961b11b4237849d080d2c16022827295b701141384ad985ba01fe02c807e8dd701640ba806a8dd31ba404586ea959f007456c4acb803a2b2a55bc03122f927be0178fc293d71c6478749e792ce3f2a4efc4cb1e81276e018915e93a717ec7a249cf8bfa2b6a4e5c2d5206d271e260842e937f076c8a549bb839e3be244ac0b322c51e962fc91608a0b0164008800f11a10f565c5809c821b1b6c34540b79fde2a7204ec059001e00444d3409980b2308203fc0111ffd) (q (ReplayFast.packedGroup 6 0x17f49ea50c7810e2cac276801326a205649e08067277e100a595d371218e2cac2fb860d17d24f940088155035615fc78b847d051e100434586490cb61bc29f2c30705b64e9614481de97d30edc1dc80109657431c183937107c2101c660840500ce01a422e846126de06ac008809905124f94595866b18824fa45f44b2b835600441db82890132169c4e7830700260e6462080eb27d2077c0f0821504ba19a4595810f026e4bfc9d2872314f2393450353a5921a242c6088b8d0c0a4e943b14b2b89e216043bf8b2aa7d31c5c9f3c75506be16029f2c289060e17ec32b81df188208529f1caa127c342b454753dd8e7e2a2a9e7c73f15354f369c18a94a78f299c5348a6514221aa458950c780264f1c38b8607080e330403390c70af54f1e9b893c70892118422e83e1279a1834324866307f6197c32d93cf1e2e4f5400881ab27aa00440d181a70a7a4f742be53df9a861ca452453dd8e364f54008819d034e0e6411c81df050a01ac3aa917b06ee06048ee813327b34da45cb8c1527b229ac67b8a06a7b31ca418989170f364ecc9ec80cd27b741f450853d9a0fa27c29ebca49147645044fa53d585be324a9e7d3c3279e06ac008809905ae077c38d858127a705dc3aa53d194422a6483e8aa4a79f15fc0a4801101320b5c0ef871b0af54f362038cc1278a019c1de801302b24f2e2bf93c98ed21d3a9e3c405080217dc306806709324f0e9e193c58356068c2bf53c38026004404c815905ae160438d81dea78305d40ac4c3194f62a646188a5ca77f117428c4d4589b635129deca2f145228c478c8a24a6e34dc49ddc08b01120eea9dcca191486432c51753b7826e04e40bd80eaa76b40cc51a53b3948628bc8558a00a763291c519903314094ebe5348a3319ee28129d6c45d089214da9d5cccd14e94ea62e6857ea74f07c450d53a595161ae454453a38e7e2a729d0c9170f361cfc4948a02a7334e6451b539f8e422a3a9cecb8315214e6e54b8a19272e2a229cccaa514422a449cbc1f117054e561a1832ca72716cc53853918b6629ca9c7caa30b6629da9b8d37127014e169c28a7aa71b2a649c5c73f15254e2653b8aa3152a2a6c9c386b91c694e1e54a841514b14e1652e8aa3153e3d3454c53838d262a4a9c0c08b01120f0a9bfc23903bd4df62d98a78a6f717ec38e5379865a0ccc1a080e8a6ef2a345c18aa0a6eb298c533869314d144d6538913514ed4dce501869313fd4dc62e6936f08f24a5a9b7c57f26db0d7c3aa536b8cda10142fd8fa0a6d320e44868721140e2bec53c536794664d967698a30a6c70e44035536188b212742004d659aca1abc35487a511a14d7e1809094a6bb2afc19c535b88fa1a227f1c38b1fc54d6616d83c2a6af0684059810e875f04ec78a804a875b0eb41d751478e2e17cc29d91470a714d560d985eb032a047a9a9c21f26071af4310503b80224c0a3edc3010fb52d861108913161e1884259890b158e40ec19e83391dca107c0c98b60a6a313b48cf8f170b014d3e96b8332a69b14749a5c0bf20dd380e0fd8e02a6930a1434753478db61dd29a2c71d06060c1401c53438e320cc29a0c5f30c72190c3258234a67f13cc083853ea67b17e436d8c26a67717cc3258caea67308243258610a66f01742a2923ca66b151499680e30a3212846ba917b2667081419a53318a6e14e421581051a294cbe0dd81bd24614cb607181909c37386c1eb532b8b0a2d52994c5f30c9618ea971c42925c54c9e660846aa643174c99053259c562dd42e985d11a294c8e3bc92b8a643174403f529b8be64a6a98fc1550a094c7634b89e6a6371b644ae4fc38a823f0a98cc82919cd4c5e28d89b701cd49be32b926ea62b44d453853138d2629c2937c6e524dd3f3e53e8fcf15014c46461930fa3862422986d0ef15454c2e56c863ea61337a4486530790ea1eba982c1810ead328665084fea5ff4bfc5515303801e2442980c4cb03560b7c008431b85420c6a82ac1b720a94bfe54f869315214bf62798910a5f71b7c36e8d14a5f31b4c36a8d14a5ef1ff43d752f58856003c01c52f3801e004448e52f1a4da027431587170a7d4bbe1be90d4a5db1e7c0214c07980e4ada975c69315114ba6138826f05660bea973c6e10ee94b962fd803491cf239c0748065041d4a0e9418a70a5c7195c32052e1897610b296fc6e50dce345296ec20b0c2d4b6e0258555026d4b660988173037d4b5e182830312214b5607c8cdca5a71a3434481dd052144a687c9128a5a30bf415c52cf8b0e3322965d2cb0af94b362768cbf259715ec0a7847d00d54b2638b8688a58f13d446852c597ce31dc2a98670a5870f44960cc1706214afe2a18e549dd70e3c77552bd8e8e1d1451f52bb8a9a199470852b98ea21d3c2d0917a9f4f161c1f78fa71af94ade17791169f1318ec7c4863ea56b011c23452b385160042958c65708594abe58b8cf0a55b1d2451e52ab8e3607fc954c39306654a9e0ea829501163d1c952c6430c76192421652a38dce1dba02ec4eb00ba28f4276874914dd4a863a18a7aa53f1ca44858ac7121d4a4694f8393072a4a4294fc71b0666142c3aa529d86e6068c0ad4f5d81160f0a02ec4eb1eba29c4392890d182a13bc48e929903c208041018d7500ba28a294dc64907a94a6638b861707fe142494bc755252b0e441c7806aa527) (ReplayFast.packedGroup 6 0x2b4a53d00d010152969e08332a9470e6c83e54a1947228f46668a42a87f50fc9f7549fa6a2439ca4ec1a5278132b620d8524933704ec4cd8cad026d526e2bd943b1981520e8888403094215eaa1fd4451aa550f60078158a87715ec9df80891e2d18b614b82e10c5a1c721e0c3c10d5e1aa454951b3952a29646378a7687832a5435c8a9a80f746cc03d83c10942526ca1d943d0c0e1834323866121ba13b493594832901313e6278084a8770f0425091b3293601eca1e86070c1a198486e84ed24d650fca41943b0785523e27692bf291e14eaa1dd1b307821284a1e86070c1a4374276943b24d5520e1db9482a88b1284a22549b8cb21994201543985ae0b4415c40b7a6ea50e472880b6a9330a1c34754979ca2518aa4aca9d143e376454b51b3878216648d9543b8c1a181c03d82d12875524e32e8669080552462d98a74a91f171c68a548d878650fe0d5943ea9171c74a44c309290f0c1c79f5485a83a1c844898c810e7e428aa23c7190bfa511a9fcc00f27f1520e17e943a9e0317247804f0d86023c328d9c3c100f632cc65a865b236651b2a40d3d5050e1a2c347847f0de151fe1b58582a8fb069c68a546d95ba0e3ca25c77f0ea14f7e3bf800aa417482c56e51b3878232cc65a865b0cc61924230860d0c0e46cc03d946d27be0edc17e947115ba494414382b8a7bf0edc17e83b90b0a0e641f0947d09ea15bc087944b06964edc56e93df071e0ae41418918a8971c6c250858507c20e2ca2f837300d60a0ca258918a8fb0edc17e8add28770e3ca1d82b8a8db1724a36547ba0fa286a770cd43141a292c51c8a43147a27d411085b31dc151e6a0f8a7aa8ef15a434484cb0de146ce28791b280f701ec1de547589b6278a03dd43d0c0e18341e084a100f6166486e547398024adaa38c5690ed61a22a2bc91b1ca22462a28c32d066a0c14074407b8782166403d50e18c0e3c0c3258aef0db6503c4e1864280f75144a1e86070c1a0f042508cb52366118432486630cb6438403d54439ca2246a03dd3d50b0a0e641f0834b0776367c0ce81392886215c03d8a3b142229a48658a2680f7510c42b93b100f61ca45249457143d43861cc90e10e3615b4a2f86890d1e01ac3b382b10ea1438638e8f2d060a23448708918a8df1c747968305010151b665a91b308923c02a35ca4d1b8a29a2a34ca6d28cf28dc8e28a08a8cb0c0c1828f3ea8c7299ca30c73f14d9517e0c1818506655146a2885990781517651e80f913e94ef69de8a32a8a350f43068607078232d432486630cb65142a2dd4231a8651667288a3aa8af432c51a54559476514e3a18a6ca8a3128486e858507c2512ca27ca49289b1d1c54e544b8e4a39444898a6714d229945089449961e4fea9efce5114d2284460389f89e170a1400885fd1e151bce6a193df147a27d4379890aa88f02f404054458b32101aa21c83b17fa1c8c50f8af7152d50f61e08599287951060998348a87f02240d18f170b0550f665983c0a873298c7288a8ea37b4f3454443c582f2068c0ac43c1a37a0f041e28607287150ee1b3871ca8731d541c7839106ba01ac24c868ea7f3141483590e1a0fa22ca786c38b06650f161e083c509da1d541c7839106be43840354b2b8cca194c37843c1a37a4fe430393d516564fa41e093d5197e3c349fa4b2ba37a4fe430393d5165606ac1e0c3c10e9d2cae8de93f90c0e4f545958399282e198c32f865b286a3c344598919002a1d541bb94378e522fec7c64f0d89ea3c3400754358346020427a857ca82f5094a0b8400a7f346f4595943527d24fe43a793bf07831da41e053bf89da15ec2be911127824efa9fccb2b237a50d49f484ed26de444422e851927824fe465f543599824f149b7942f27fa15ec265840700d2457aa17ccc1135e16042038717282f01a48b1536f85be3d548af51bd9656505c8de942f0e9e1d541c7839100d612649b78769078550ce488873f121150c657f94130af550be0458f172496020aa16c00f0986492e27a924a9be30c146f84e79954a29745108a9914f6282420a8e790e4d428e52b8a1b152629d48518a02a8571d0c52154298a7e14dc2a58894a477290c91d8a0ca84f1bbc04e5057a0ae28daa12c4990801508e52494218e862a928ead1d5142546f68de83bca83f1d0c51e50a3882a428aa0ed3a31549506e3f18942a37b4f248de5419947a349c4fa541781123c5c9e254159a86292a8decb2b237a13d49e18081077546f62be857b034646f478b5413810a3c5aa08cdc31445503e224842ca81b2904a05c74315214f9e1a0832e878b0f14660936f0e9e1da49f393c5078550265fb873f2757295c9d58a92a80f003c00a5405801e4c42a01d1c311854fee1108ad2a7cf0f146608b2b27864f9a9e5d0031fa90f1666093c516564fec9e583c4a80329149ffca410d26291a9e5ccc1278a4ffc4d793caa7ff17342bd93fd89ea02124d7c00f135e101a9fdccc116564f0c2bd93f9a7920ef29fbcd7327eb40fc3aa53efa7de4fce3a193f18e7e29129f7ca4b27db1d1c54f53e5a7a635ea9e0c0ad27814f0e27a8082a6e314ec2ee445b88b6127420450c788921012595d37116564fa400893e5218e2cac9b69350a18f4dc459593e900220b5c16f90c70bee18343458f1726a24f4c9e153eb8a5a10b29f4c1ab034632fa863d0c727cb)))) (q (q (ReplayFast.packedGroup 6 0x4f6418881f70ffe1e9c01f94f318862952a79d1250c422d9c1148078a7b328947348a2ea7af01241a68268a75b0f8422e846107fa198c9d68ecb1953477409993d707364f62316ca1f1ede2a5a14ac2590e9e354c3aa860d0c0e01ec1f0871b09da13c427a8ca9052a40fc2b985a70b9a1d94a0794a90c5a100433a8bb129e62a7452d8a9714f23d3455054f38e4a242c5fb94bb193a02fc60994190e8e4dfaa70ca731a4e28029bfca751a4e280a316c37707c21174230866307f645ec31690af9492287c54b8f6f154118b6394890d1216245c5cb8bf70f36043c8ee834b276e4ebca0c862d29e515ce3ba92770afd0a56276837704b21834303807b00c20a543248663215e1a242b98774a15f13d47a3801112821414a70906c9953096427884ed09ea1c6c3aa83771aa61834303860100f60f8404385cf254e020484c87750cf24d1c352937f080219d4a128bb10d1e15fc13a81d5027a32a45248a5b152e29e455084db082a0e6c21e835916f221ea654c7251226242c48a89171cd632045fb8c0d0f3632a46098341017e09a464e803b149a310c5344ca9a83642bc51e8ca913f542be8578a05270e342a857d0af149a299471f89f8a15f394485794f509b6177c69389f6a6ff021c38d860d0c0e4dfaa7ac2a50dfd53ce4fc8fb1142142be89693771ca216448574cd999b228629bfc66307f64dfca78c685050a15fc0a4806aa9df296c54b8a791542136c20a8d059a0a1892953c5cf010e022430686071e2e15ec38d84ed09e213d43ba80810dda1924318840103be01a495354ed801e0534a62806a96fb136c20a8b7ca9d72ddc4a554e9961e34caa73c34b0261539620a8d32a9c728f41cd91d4a9c33dbc00a54df9d1a1c72a5dca6514be33345264f478e363d1c9e15213819a327214ad425282e535c0084259a42651143a7877f2976021c12c871709da330414a868f137613d404081d504ea51142038405038a1184243875506ee431c278921300f60f842e794bf0afe19bc5d89099027a08f418682690682537c5248a79140e0e6c1ac8afb1076211aa6fc721122a3034a0d94b5138a290451d8a4728b2164ca6dcb830d3e4bde97b81f4a6ef32740b68e50852b511412c84f509da101ca5d80810e361c5c9098e4f010e01a414a808900f60f842e787750dda18c40ef81e126ee4f84a6d9400a9bb0bbc50b54db970652f63a38a8aa9770964276840700d2019c66084f50e2e5114a5d86890d1e53648b154bb84b213b4660944509ea101c03381590afe169c202846108ba1d542789213037e2ec49f194bb01d20c9c6c854bb8e42242c5fb91350a4e03bc09994191a4e0a5aa54c09d13a6269a12cd44524261d3c3bf944504b24274660911108ba439c05f80891e2e11f43aa837722f644dc0c3807b0b9e52fc780857d2952054c84a86a5010249e40e2906f12e627a45248a9714f20c4c418882b161e2b1c310861f1a7650be114936981fa2ada6c4cfed118522966938a0884b30964a22921300f63624336845d08c21124452875507f2439c3a793bf06ee45ec05f93c103021dfc1cb919f0b921d9415a82b1296250bc5248a35123248b41cd8313182a4da2a17d42f245a003c1708729042e24344858c15158e0c4c19e8e599cb228a2a17d06f11e93cee0558034914b51142038cc100ce15ec2c094af02b235ec2d38f3b027a004c2e685c9285e1b8c346875504ea0ddc0df81332976292453c8a0707362292a5dc72112162fdc486884528320e6c1ac4d8984b25114909807b1e0652ec6c48677277e117422494bd297e17729b5c34f132d0966a22949b24260964336845d293e101c66080670b0235cc0ac4e979aee281a4d7ce9714c518b667b82978e8e280a12cc259288a484c7274259a88a526c909807b0b9a172478b8581295e18b43aa90e70e9e05dc22e855b0eca3a34a1e84030cee4dac38e823100d22ec414b834105c209649a1462da81e101c20289af00ce01a432b86e71d1a0bfc4e9862ca9b3056495984cb0afd535e34482d90d1d53563a18a40a9a750ac35794d18e86291a79dccb3080e330403380690b0242746bd8f3b002614ec79885dd0d1a022c1484f558dc63d52a67d4b1010553360fc81dea99706fc84b54c9810e1bc4a5354c7810e1bc2a62c6e305021a2aa61c1530101362632b8f030bf252ec888840329061a246c480670dbe0694a1e54bfa97e4d1aa60d00d00d552fe2fc8f03237e173c3b28da50d160b5404e54bd8bf23c0c29b8b750b96345497d868b0c860a044e554bb8bf23c0c6598407198201a4347909d2566458aa5cc6e70462190aa5bc205065950fe197825d066550ee181937aa6e350ec9a8949d0a3149de2628f16a42750fca228d53295a4dc4a49866900ce01a424c840529061604a57909d0eaa04f479d90e706ee49dc969868d011609d42ee8545296e1d0c52489f50e4206f41d39212a96f292c55294b58e420e6c486884506b152b638b84ed0e9e33047535371a87e52b4224845d288a354c1f0874f0eaa1c049b883f921ce45eca548181072e4034a598f2b01ae4e64379c3a70de54dc6a2284071982019c034857b0b0242749698f3b0166022c9b854b38a7602ac79f54b18bfa4acc34553498bfa4d22a53c14902a6529c03554af8af652742c054ada22219cca55c6c90f3152a62be93bf0dd6) (ReplayFast.packedGroup 6 0xddc276840700ce03ac202845d19821c5c03d93a90ae606fc1ba85750eea1a9412981df03c2097477f9367176645c2129c66f042e094c77f9367297e45c65359171140d52fe390890d12262e5c58793af0c4252169c18a88a72f246447a88c3272e22ca73cc4ed04aa10143278e4f09da101c0348295080a195c10a864f218e330427a825900f652fc73c9310a84f1a4c4844fb581060214040942684ab13b412a845d09e2155212acfb504a9027e07c809ea4ff0d942bf4e798e361c5c2b98e791d8a49fc9d24fb589da0a5427a86490802019c075864b09e20f847da8919123623d401a8c9d0696033496d88ee9f6b09643aa84ed0c925094322860d00f6273c7278e798e361c5c9d4837503be15d431887748d73546400a44318e361c5ca8b425589da0a5427a951b0802019c07583e104aa2464019891b11ea00d40408c9d019a06fc09988ee84ab13c427682590eaa1d3c14a84f52a36100403380eb093a509430683e1139e09546a9865d0e02012c21885a7231639e409980ef2146242c3948fb514b629e455286b91539428e2d38bf70a4e29d439f8a7a9cf3521473c4431809613c4276837709ea03ac218871b0e2e15fc2668155274a06fc10b810f026613c473c941d0e52541c4898c81161e428c6a381bd14010956276942504b2273c278875506ee0a5427a840100ce03ac38d871700f60f8433a8e4f0ae64ea40df837503be15d410b825304aa1dd409d86a529de1c844898b0f277a188453291411401546e12c83fb252d3ade1478374852b096403d8301052a546c250851524d60e2c75b8f0ca807500c3d2551f8c0e1c72a8ec3010bf607ec11793a4852b096403d951b094232cc65a838b0c92197c32d8bed02ae0a52a8dcc4104b1546667c8908aa2f004411693a48ae705542e78572aa1729945088dd914cd4ea61b282890ae64ea4a8553a5a74a0042a85c5cf0021541e1d38fdca687273c04290178d12535c37842958c1a0c0433183fb07163c341b68bed0dd60a1c1418919116624244689017002909661f082592a16018ca22874f0eaa1df41bb82951762100c335865323ba350c3d3ca41141a4584521429584b2018ca22874f0e561d548bd849929b2018ca2282590eaa0e548bd8499052a0e4c3a7872d2a16101433587a70e3a52bca8393428f4f1c5c3d393eeaa2b350ca7d94d10d262902797c08b1e5d536627694af0a314f5e3578b128f4f194c33294d71c121a248b1868f09ea2cac04494d880c7542c12c86070cb2191c33087a709da166468d875507fe1c7439583770a3254440c080af00c601ac6c393d7201a15f4a3c86a50b4e1d0c5068a43044237841d38dbc8f4f096432f86610c8e196430686072a16437465a942500ce1e9c3aa829506ee39bca3c87431472290c91d9123147951e65258a9915463dbc5104119a82a51e46a18a39141a290c52384150231544e6e48a0aaa2313b4a5793511e2e02249e0550f945e5404505550d95263dbc50d4e09a9ae018c704550b84b21ddc68d874f0ea212846598add056e181c86e5509951228644c18a2eaa0f074c4cb550594ae4fec50752d18ad21dd493b86e30d0a4b42a81c82b158e5402a2ccf6f14253a360f888d699df0ccc196834501d10a5638d8581213a3a3212cc259052a166465a86630c9216141f0945914922a5c50f8a6b2a0233bc41c54598b321614a2c8e5114ca528c50855018442243a61bca0d2352290a14ac295186e4fba6a5ca6d0e42242c5fb8913190229ec72884151a9530de61b82590c8a0a547274c7d8e42245c3cd8743141a31f45234c3784b20a5461b865d1c9d30de3a787552a020ddc30686070cea1c04753868b09325094158917b09da30dc0bb81810afa439ca1187291216245c5fb879b1a8628e45218a4b2a0615144fa83a71251540e2d38ccd1479540632d877e970f350c5c38728a9ff1d0c52454fd874228e235cc6b91c6d53ee3a18a44a9f302cc01a54f796d624125c3cb8724752efe2788bbea9bf0e8452154178352505aa64d37d154951d60d0853ea82f06842bf540f82e63a32031c47f00c54f662d98a3ca7af53249e052a7928246ce3a1903a8f4f509420094170d121a3ca6b80670026536404486f0852b0964303807b0eaa354c14a87a7254e32a40bb94dea203291c3a38a9a995315f42c085cd1e2d1e9e14a82590eaa0ddc3a78d530c1a181c03d83e115861e9c2d385cf0b921d94a07871d29621a2434594bf0932247c15889bf22f601ac4e582bb0106057c0c0817d014202d465484010cea13e49eb811122022a5452c8aa105ce29da880d1b314b62a5c8808a78a3671ca4489891719021e6c8a191b3149e26645398a2909b641bc21e80d308261f2c51e93ada3422aea8d9c729122632048a1890b17ee4f6489285270a4a41bc07f80d30f921eb420e841114a932a61f0845d08c20ff43318ca88f4f0a5456182590eaa0ddc6a9860d0c0e180403d83e10afa4d1c2bd8177093235ec035917b0536531415882b5287a1a2c0c3819902a61a94040871d038a075c9d68675085e08f474993d702221e9c52d8a9714f251d45504c43969631ba3d3c72912262c3c8d9872912162b1c4898c811cd644b43d38a3d149e256c5398a2909b60e6c69d87ffa0de10f419c80a30826103c55f47a7921a244c4858c151cd632045878bf7225a)) (q (ReplayFast.packedGroup 6 0x12ca7350f794263724539460daa3643dc306860704a601ec56e838f294a198ca7792d1293153be03d825315ba5494a5694ef0ae2547aa92c71b0ade45aaa8fd51b21ee52b403d858302ae547c1838775010a548e04186ecaa43136c526551b8c1a181c2b3825309424374a8b551987160c046775517a1ee51b41295443a0d60044a2150f78ace094c25090f6aa17088450842959e1a0c0415782949d1f5264143857108fe4e9c8b58e8f06e1541e01c80350a7953be2c193a722d60c24a0954bf8c8e194c20454ad84b2094c2508567294a197c20354a58ace32d4129548f9532288454f8a4b27f62c44a80545b8d26298aa2bc2b105c1507651c8a0f2a022952a0bc2d905aa190a9efcdd9143d2c961c78b24a75f4f7ca2d53a9850e2b722b3c59904a50966129856b0ace161403d83e104b2511456e85992a3e4e9c1849456a74f0c1c1418374a74b150ca47538d89961bba7a6ca6914ee35dc5024d8994ae286c5188a672082280a682d03f294911861cd8a4086c7289c0f88a1085ff28c45338cdd14050a561c5836c84ab12f4265871084a7094c12c875504aa0e3c93f42558eaa362412a825304b20a5403d85a71fce492c2c0909d029e0d8c1b2838f0e9e1ddc395872d0efa1c74a8f918b1a0a4dec0ec86e908c2171c00882e105c60bfc3358f4d1f8b1cfc7e24f4d953e3eb454d83c10dfe38367068de088c30e3c035837707c2043c7a6840501d611843358137271a351c9e3873f1b5a28c27a6c3e121ce0fe48f18d9100764e849d2873f14ba29ec7a68aa2a74b2a5454c8a5509b6502443d84449f8b3f1454853a195262a7c52b8a75078245c68918c6ea18f1dec6c04dad94ea35dc5014d89a18e1d5412a825304b201ec9cd8391071e1d3c03587770e5612649258d059e7e3caa595c6f11656191c88842559a0a0954129825900f636b49cd8d890eaa45c474e924b0b02020c04283650d1a2ccc3784d8984b2341412987551b12524c24c858106ca1a3493dc7010e9d36263aa807b04b234146d6939b24f6094c14a8d88a737273c2bb8e969b130ddc8b88e9d2496246447a8d8911653a7638c85771d393ac61838eb09d1f0c241b080831d1d49ee3aa86071a0a094c12c9171a2e2126494a51718b0245061b2868e9d6f0fec94a4e97860e3ada710c5cf0612055c90e942c9b5b431c682d14104aa3a5c8b88d0504a6096403d927b0b4e3f9c2c0909d1b5a19a420287551f5e0d94380870926e600442e38e21283a1c84a04890a9c4338845525373845a0b82710c72312162fdc4898b0f14ba2a644bb89ed0b4e177453d8c31094a388487a8b149b5b3a5c682829507c24e649d18729121a304439f8a8b146236b450d527b84b245c4183825300f649ea8a0ce4f1d2f354c12c82531952053c0aa9171060e004c6828255052a01ec1f0866d08ba11842248f012736169c2e6801105120db41bb838f00d606fc1fc80eb26ae4d9c099914114d63a5c53c51418e4624345cb93af135e45049b9539b860e49ee93d927ea2e3094c12c94311fce492c484917104b2094c6828d5328623f9c92593109a0b09641298607127a341293fc57b0afa12640a7806a9a0b094c12c94311fce492c4848d051aa645c2682c25904a650c47f3924b121234148b8c73f1221341612982592862095465485c902ae053c48e8919002a23444848cf912060fec562806a84ab096403d82551e0625946828307051e0044870c15506e9341612a8d050bf2094c12c82951dfe438432b84051b0e1c72870c3e11dfe4e5a5d2cba51219431e1298259158a4b2a77fc3090e393416129825504b2259468286451c9d341603d86db1d32438212ac25304b20a5468282550c9e1944888924b0c623bfa851ca9d151628c47f68a1a9dff0f849cb42559a0a094c12c825526a2055c31893109cf3131c26586428c6317ec49e42559a0a094c12c8295080e101466090c700d2195c9258581213a15ec10a8e4f0b9a18c438c82548c634c442fd93a50c6252a2682c25304b2181c682825526a13416324825904a6181ca1282550b0115ce1838fb484ab1c741b1875484a7096414a83e109da13d412982550ae61014660866b1a0a273c47a88c3258e45844594d058ae613b414a8253080a19ac12a83e11a0a4e346a393dd0e7e28c48b08a1a9a8f2a445109161146d341668e82528ae713b4129825509ea13c438b825907c21964330865f284a15cc4e7868912064b1c48e801511661a9420a84db044234122b9c71704a613b430690dd00ce13c412a865f284a198432c84f5052a0f843a787770e561cb42b98a57152629d454f8fad0782278a2b9c0eb0096351ca0b93b70ae5351e0df83af0ae71cfc22dca991442297453d917f1411095632386530809094e27a84ed04b20a541f08255080e101422d8cc1218e019c034845d08c203ac73c874f0eaa0ddc1298d53295a19a4380821527324e5c6a387210ae60554a0b857f231604cc1d393a08ae713b46a384f501d606fc2b94d47a7464e622b9d3990ae61cfc518457389da13c43908913161e24345cb890b273615cc26690a301de04cc9ee950b176633dc0f889f08ae71c6c38b93a5042e4f745d98d47274d094e12c87550e9e39e42768255198213d438b82530d121a3c9a1876524fd094e72783e1052a1c6c27a82551cf20964988866f0eaa) (q (ReplayFast.packedGroup 6 0x7bc4ee896714322a24532807b2ac21c844868b97182a1d0c7b18a431b7628bc0f88bb3055644fa0f7c1ef170e0a9433984350dea01ecab0821f12c62764531874314824a5c39089150f3a244c587890d172e161472885e7091623b420455719a86290210fc07b2ac2087c5088721121a2e5c3a18f63141a36ecab88a0aa0db003c83655718e4224543ce890d182a26f44a386790dea479cab2c7811fa9087e03d95610cf21bd43a1821f139a255c51d8dbb144e0d8c390890d18223054188878b0c0a0e142498fd49b7745eca94830100462b7438082872aca1a3210fc6f50e4224543ce8f75043d23b635f84a90c3d10262c28add09fe17ac2f3829b1b75087e3908913161e087cab3890d172e3d8c6088c35122a1e7433c88ed23ce0e9c20455658ae20dcaab0c47d09c216742515363a63e3bac9b15529a2f61d52204c90b171a1d0c48b879b0ec6102435f9008a63f0dbc1b6814f2ad107be5c382a50ce6169cab281ef272213c4a158cd5a5960a1c1c78e9b11a217f4183951f2a524c7c1b941ef8b4e07bc2d98a1309e233543a18a0c99ab4b2c143838f1d3622cc2fe83072a3e54a41b9815520d907be39181ef139a19e437a83a7081233542d98a5f0b4e41fc4fc85492ac141fe48a879d037a3b4266ac5b912262c3c10f95670b6e2aec433c8670d4107be48b879b122a1e740f78097012602542f8858519a907be21a907f121a30444898b0f2ace30d448b879b17ae2e5c0f78b70a0ff10d483f556f89ba17c2ab6c0ef023541fe4898b0f043e559c4868c11186a2e5c2d985b70b72557c83f87ba843f087c3608620aad708841255569850e01aaab3c031005e188aab2c5a7170e0a945448a170e42242c563939309e2558ca808a40aac74b2c143838f1d36230c8cac5fd060e3ac4a8f919506e6068c00852cb95ba4b2aa4bc47d094541fe43a955c854b2e1c83f873f054a525c2cc874318822912a4bca93151625ac4d489e1061a299c390890b122a245c5c6879d0f361d0c8f383a70ec61afc360949716e24022a4bc3f10b22525a804c7871a4a4022491c2af12450a9639f8a1b15262e1c545896b1352278433984350e42244c48a891717ae2c3c5d3879b0b6616dc2dc8a752ac6299c0f7875b0c42445410f82a4aac7166403190ec854b2dc482841ef8b7216dc3b083a9222a557c3dd81ef054a0aac3d1824d1a1e0102ab0c90b158e244c58782210c460cfc20580ef0a79557e2dc9050aabb001c10d841f0c454f2e7ef9271837617c283fcb870dea1cfc4f089a912d62a2c5498a31143607c4391807b121a305483f88ed14cd44fe35088f12ab61eca476c1f10e46243460886050926244c5878bd716e6245c3cd8c15227e1afc47683ab16e24f2a476c7ad11da1e04350513f83e21c8c4868c110c0a0fa44898b0f182a44543c59271227e0c5283fc59923ee1d5405f907eaab7033c1c28318aaaf47dc2a790949bbb372450b4b998e32185a5c3cb87154a018c5cc85f51bba185c52581e118fa4abc51b555581ba47da63ed5572aa92e1e6ee94ff00c62e642fa8617170e31f41038add1c9d31f65c38ddd28960ddc63e5559956e187aaabc2b70bea080c8bd847d22c55556105955395ba1d52aa8c7431475553e3a18a22970f018c6ee8b87173217d430b820b04062b748b1952d8eaa11f48bd4b999bba4fba5c3cddd0cba018c5c385f50c2e54b43a78751056e2b725c3cb8717312aa62768aa8aa9b14fc2298538a1031e8c840554ba58e396c4685545832a5512aa4d4b10069551e35289a2aa8b063c08f4d6d836e2b525ccca97153a287c5248d6d04420ec45cc5543874e2a92aa0d42d15fd54fe2e68e80aa7b37242824ddd80f637742fa86172a6e51b4a968e8f15ba1d541c8806b08fa492c9a14e8f8bea0adca408e8f0ea954b62fa865d0e023fe2a36d20b0e9d37766ee946d1c9d52fe18493d189ea1c729d7ca9b1f1a286a6eec65d0cb6377438c85f70c124ebc55293d118821f6c2c28599017e332453653d1954a29743948913161e242c48881572a5a28dc5108a9f15324d4c48880a1136a25dc4f6837504ea52fc9e882211a660e9431084b3081e2af26eec07b0c2e0784a9b93af146e2a94a9e820115ba3772a9ec65d00f6185ca9b893b041a0adca4ace9b12214ebe32e93af29294f7e9ef8a9caa77242ca04d40929231cfca485539860e0dd4170815500213a6e1848e9aaa6f31041058adca75f19749c583a7275d54d64e7828f03be11fc345953385ba1bc21c5c30102ae0e2c57f553189da49ac28e8f130a2d54be03d8616aa5b0e649e8506b801e41aaa95c71b06e946563679194aa534f5476b4e019c020832a93c9c70a7d24fe68a893eaa3f11fc3668688aa2f145c28e80e30ab553de8b5926aa97f078c10d87be8717160c24d838b295b2fb41b982d705254ebe39f947a8813245c3cd8b7084a717dc01a407b84a61284031807b0b3252fa203d4f71fe901ee03194ad04a6161403d83e1080e4d1c0138599016e018c12985990c9232d2203c06304a6166425095170812195c32784070b0a0f849d7551784a6166403184070b0a0f84322864b275d101e12985990942545c203551b94ba254455154ef8432409a2b3d3dd1521018e2b380631966094aa73ce5114c9183654b8a1f22c22a3a031c60d00c552961d8916ca5a3) (ReplayFast.packedGroup 6 0x1bce51b8a91153e2a94391890d0d3630544da897713da29b434c86f30b263394476866914ba0fbc6b78d4b03d6327427880c70af62b44239958e91db28dc5488a21273207c48ed46f3954a2a7c391890d15221a6451b869b122a1e744898b0f17ae30545cb89b512ee27b437a897915da1bca382c1ef153e2e1c5488a99154a26d44bb89ed0dea16142cc859d15ba167c536829b0e4224344898915182a2f5c587879d0d321c1451b902512f21bce52e866914424e640f8935307d21bccaad8ce50f0e2f144388ad1112623b42da955c8e0b07bc5368aa50e4224345cb83010e0a0dcc1578b091e191c160f78a99170e2a441a88a6d05362a94390890d172e1a641868705060204f40ab91952b0219ca8cac30d0e42245c3cd89150f3a244c587829b06a226d44bb89ed0dea10d43348a2126a61bcc8ca81bb02e20f4c05f839905294656672878720121eb4449819711d91bce35d861f09621bca382c97713da1c146924effa32a2b7477f93a38e021d429beca370e4624345cb8c1515f20c4452e81f10cd228828cacaff12220a3c8ca527b860e0dca77fc287201a52525c8c60517220c426cac2d706dd35c62bd8d710afd208e13f836c86c3365477f41ef86c24e8c5c3836103de49ec9ee93ef0cd2208c276859900f631043aa83770e7e4d3451848238e421bd42d38823122a1e744868c110e7e30d44f08a671ade0aa49be527b86c22e1c9ee836124f64fba9cdd213007d4df67dc86a112f223c42c987b2a4f72e1c0f7866906c24df457f927b09da32fc2bd814f2222145c8fb8c4101ce1c842a2953aa4f719a437a88230e421cfc4868c11186a27845338d6f055249ec2c985911fa94df62c285990e424f7493dc90d172e208c39f8af914cd208e39f8a568e070fa49bb436186c2208c38194fe99ab01ecab195288e0701ec3838cd508fa525c92587032ae933563839296904707bc1b094ff2b0e2b749658aff0e2e567c48c4361a6fa07bc5c38cd506c25354383929708fa492c4e788c28e0f2b742b4856b27bd0d86334954306c22954a15896713ba01ec33c86f5188228bc390890d122a30445cb879d0e0e29943aa91f706ee4d2a383cfb92b2d0d86334954300f60d8427687550e9e47dc1bb87070302525ca94806b071e4d34aa743618cf219a411e86f506c21d0c4a789c51472562c51d4361aa861c8448689131216245448b8c11172e30545878b8d17ee1e743cd95671eea0d84a5d85cb2a3e208c23e924b1235208e48d942d051a4a5474d4361986a19e437a8f632b2e208c3b18399273649ec1b0936308fa5662411c6bf0d82208aaccd24b1205208e62086f51045565e57c8b470b26565a411ca250f02400c3c3882315760bc4681556388fa128c383874e86c31c6434583610ea9550e2c28add0b3215a42b58721121a2e5cace93df871e0a1ca4c871906e533569be81ef0cd22e1c66a8a8914a61c844858bf7199a558c5384cd5ab3219a4aa193df2856335438b92c72b3f1d3c14787010d154f7e33495992a8619e437a8721121a242c48a8c1117ee1e7461a8f750e864f7c51c8a3b07de35bc7dc959ea7bf19a4acc874f0e024f7c57f92cd09e224746668902aa871c844868b970b0a550cacec743272328e457c8a3aa6fb4e449be93910b4e07bc33484f12b3a15f42bd847d138e1d3c38094a72a3e2464059853eab3b2b74a7f958785ee0e3cac35391970e07bc9c893930b4e558e278956329a9566e1bc83d0a723169c9c8959980f613b42cc8cbf0af61d543a791f708fa1c0437594a7071e4f029c8c66900f6566c9c8872112262c3c640890d172e304433c86690dea30d4ace95910eb631bcacc8a5eab3f4ddcacb559d8b66293aaa1cadd2a864f7aacdc5a709e2566c2cc8cbf0af6145c8fb847d0a8a54a484a559b8b4e1c844868b97182213c433c86f5186a4f7c3a18a3914762714accc3ef1ade2be49bb84952b2f0aa47ea5595812e024c2f853dfa5960e3c17b828703f24f7c74d891aab272c543115591812e02444e884150885563e20787f0ab1b12cc2568ffeab170fbc6b78721055224345cb8af926ee12547ea558984521882ac3c2871d3607e448c558589da145aac1c389040a0c041965581840a4de2abfc0850905547e2fe951f00221b3ca5841f983f20a1415c557d807e1112abdc0d5182555e623e89ceaac307ac8284fe39fc611f43474fe386023f8c03555438e2e15b4a4c53df85723a6c0f081f91ade240a6dbc20505711bce8f3860d8bce1e1c254889311d907be0f78a9727be01ec0f78b870ce6558430685990eaa47dc0c0874300d60e3c524460d83de53fc0f78b870ce601ecab086f3146a55e421a86f5143e2a3c0f88a6b152e27a44b995430c1a0884589833907e21afc41c883f182a1e7418a878b09f636da379d17b2a521d4456e8701050e403437955798b4e532427894ff25960e3c1438e9b12323ac4183900d06e6055490f55778196046aabad2cd123151fea3f868caae7172c146800ea59b17f47a14d5d80ae1e1c44b8d5ca27f1afc20e861e9abb2aec26e8d5c91db2aec26e81b50bd91bce74d8918854b49ac96641ef970e19cc15281ef11da13b42cc807b0eaa54a428b90ed23ee153c0c0806b071e1bca6ddc041049923b623e84e107f2165c251421f812602541eb41ef854a19e45c386730dea))))) (q (q (q (ReplayFast.packedGroup 6 0x69c09c55d989e215f40d0954c86a70fa48c38bb306a6390aaebc6ed0ee95756aa68d7b1ab151f62bd847d197e529c93a53bf88fa529a93ad3bf2b1530b60f795a5185a292493a865b14b6197450f8a9703de1de4a3e55d3aa022a5aae8c7791a3551f6a3e8a792b9f1054ae6d5012b972c4469955c987763a62616c1ef2b4a49d432d81ef185a17342e785c90ef2354c6aa8add0b3a0ad427187210e22244cae3cb0f2b5930b693a865b00c607bc3bc95751aa63554ad48add0b3a167c15a82b709c6185c38887170db2009c61695a6a87b06640b9943cab8b126c2c155c3aa160ce2ae0ccf106fe468480281e3204d56fe65f91f703464f0214cc5f7053156f62fa93d52b731a2c4dd8616a4eb07bcad29274a9ef0c24a7b5275a4ea07bc52495b92b7a4c6c41b55bdaaea5132adcd27503de1de452495b9106e1daca2695bb85ae1a342b4874eab7307bca2795758ef255d209fc7fd027d56464ee9591139156de56e8c40ab6b03fc56a55b38a46188aad8c011118549d60f792752b4b354c56e838f1aa951f62e4947d2b49567ead88a52a9ef15aca7b5587884a0d8492953f994e256744ff5391ab3e29d293ad3910cd207bc9fc872112262c3c93a8d5315ba31c46aa837721461d1c5218a0d0cf63722a3ec4f12b0e5534a9f80270db251f2ad8ca89199a29c2ad7c747294156b635286d90a0a004400792f318de240a9c8c1ef27f2346c390890d172e49d46a98585272156ae5328a5f18de2932ad4c08901161b5c1dd8772ab4f50f46ac5391a7221d1c5458a6715f2295a9c8d3911481569627885c92b0e54fc01386d9127e568e2e481a70346565c2c155a1aa02285aacfca032b3b06f44b8559986f24d32acbd54d2a4d563e9668082ab1713b42be93c10a3949d693a866903de1b2c9fc953f1aa62b742ce82f709c61c42abac6cb0ed94fe63bc81ee9d531c5c0ab8ea91d3549d6aba81ef0e52243460a927515ba354a46dc5fd0d161a240ed88daa4eb07bc365900d27f21de4a9f876d0ede173c93a85691aa549d69b7907b001e250493a898311854fe60f786cb201a0a1c345868d08fe562c1cc83b707724fe2ac5ce9d004d561e2e4876cab032c3c5638bf71e1f0fa4787557583de55be3bc8708aac70ee45f4955f801e246aaaec103006950b62ac8468a1fb17242a495070206553261dcc3b15a13fae30185009a971acc37b90fd15752e1ea4a891083df352c5c381ef154a19b4337877f00c63faa905c0c715953fae3848a370e422454606890d182a2e5c548897713da10d411e920b1412410c7f5520ba41629b42cc942ca4172a443a78709146e1c844868c15172e26d44f6858524164094525900519e22b2c27e4d4b970e07bc6a5877f0e8629049058e4eaa871464aa195848f531ea44375543a12a4d42a9dc73f14cd547e278857d2a9a02cc81f54ff892e139425f8688a92b0a1c74d545188362c52a25c693148950b627691958a9e145a6a5c1ef1a9646543bf94ff252a4e662ce874ea31f13b48c74d4b83de1dfc6a5874ea6fb0adc15a8268a3b711f494a4fc1a52a53426a5cd4b03de166456e829b232a0e3ca688723121a244c4858b97182a39ac5878b8d29d6534c7e0519583de512a7e0d12d0e8626345218a3b0c420e9c75a8de104523f027f1c91f05e61a2c34784c50de13f0661c955e9dff0814a284d4b83de2f1266ac0672a512f163bf870896130e64757497989ca11a2384d1270e9d1c16102806a8ce70a3c0ef46279c4a14f21b2d00315a909160bd817d065d090e3a189f4845b053c9bc41ef83de2a9412284ed0b321d541bb807b045a4d3451b422d848a16643aa8d1b00f647dc38484ed048619a41b281ef06565554a8b80e3064e171c2e5804904d240ec1168036848b07bc121866914ba08f41b285a7170e2a4454c8aa5136a25dc4f68a6d07de35bc3908913122a32043ce91e71f720aa467287af0f46091451b81eb193a031c0668626848b2e1c0f78a91048619a452e8aa514da0d9439086f50b4e24543ce8fb91ade0aa44bb89ed23ce1ecc47886a10cf21c149f7424383de2e1c55283650ce610d451085a715222a644da89ed0e462434489890b122a245c6088b0f17ee30343ce879b00c625e427c84ed0b3214743aa90ed0a2e02fc1bb8a7b0a9e28240de918d1a1e426c2f781210236064c1608245048618143109197095a3f041f9497983de2c24a0a897917892c260f78b87154a19cc3918a6d086a1c145848a368e0b0d941c68c4115ba15a42b593df0e092c265488a2103e22a644868c110c0a0fa44898b0f136a25dc4f68b611e6923b62a7923c8de7083c0e981cf1fc50d960f78b87152223b41b286f306ee2a9466a8a371fda41bc51080bf00c647dc391890d0cd229745cb8c1112ee27b437a8a6d27de19e458485912b2d335647681ef170e2a441b286f3178b33549f746f3954a16142cc859d22f62c221b2c8ed03de2e1c54c86f311da0e441c781ef15ba2bfc488929500f60e345c384ed197e54c42bd874f06ca0d7c0aa867308f21c04384937320751bce94a838f15ba2bfc4889579071a1bca476c8ed0eaa25e60f78b870b3225e2449cce50f0e1eb444981b52add2c265368a4b146e0de49be4979954a29b42c28a4b15222a644bc8e5314b925e6390890b158e19a4a808a2091db07bc77f87050ea9) (ReplayFast.packedGroup 6 0x26245138a2907d245f2803c723121a500448b879b182a0de4837839b19e20de410f83d31e1f1d1c0b28a8b1352482c5334f0bab3628c240dd59b20a60f5a3c1c7550afa0adc0bb806a814f30b4053866f0bea018c30b81e118fa1ca44898bd70522242c563890d182a33c4a8742919486291c0faca0d05de57a209fd07b19e22502053c0a700c617d4af3861715ba078410481fd0eaa1c841cb890d02ee30542be84f5116233c447a40a783de0a4437186e10cf2157c0fa87170e3613b427884f50e42244c4858b0f17ee3c2c053813f0f0602040fd8cd526f254a41bb847d0afe1a3c09e827529691e0e3aa8357aa520e540b0c47d1ae104fe3528759148627144a08a3d030e53cc3f940a783de0a4437086e303ea13b42788f0b0e42243427a8c2d047a19e42af8f0f014e02043aa81c5030e1a9433c855f06ee1c8448b879b0f060d5c09f816107a5029e390890d182a53ac48b879b12162b1c83d80110736206c44780151186246c801869d211a34ec82f80a69e1f1d64afb4f0b89da1c844868c1509ea1c6c38b858515ba167c2b6868f269226ec15888b1010221449bc907b1e1e33c240dc723122e1e6c4858bf7158e244c587890d108a30545cb95b520f507d60f782910d4a30b4336823d0cf21d642af81f50afa15ec09e868108fa1c7403d87552a5202e481f95d90e4624341a995f70cf21e0e391890d182a53ac4858bf7158e244c5878685145e270451486210c3e0e6c19d841b0f051a16391890d182a245c3cd890b17ee2b1c4898b0f108a2e5cada4353aaae56120fac1ef05221b8c3708c2d0b0a166456e829b03ea0d4c390890b17ee2b1c4898b0f185a19b40f786e10dc63cb434286a510362076a3786812bd9206e00785050736510c97988c31236223c428862106760fa43c1cb6716291a16aa68783020e34521a9c6a51482253c4c68a43148e271451d89410e42061c4868913122a33fc5cb8b0f0f3a089c114861f20a2134c25885e683eb2b742cc858503de0a4437186e10d4a30b4336823d0cf21d642af86852bbe1d443908377121a57dc390890d182a53ac4858bf712262c3c5cb829b0cf2157c1a98187103628b451789c11312289c514862116ce3ad40fa481b8e42243460a8913161e33c440e839b20de1c8448b879b12162fdc5638913161e24344228c15172e0f4c803881a86a71c844858bf7158e244c587890d172e3c2c1a9500782ca04fa40ec01703d618845444783806a5532342c74d15ba16640f782910dc61b8433c8c2d0eb2157c40e8721121a57dc1cd8721121a3054a7589170f36242c5fb8913161e21145cb829b0d4a1a1410f8a2d145e28cc4c48a27145241ec310869d16ce360c0c387829e1f1c844868b972886230c4478029230d1a16acd837919e20b8c0f082b904ea1a1487d8358903b07bc2cc8c2d0cda19e43ac855f2a9a03bc391890d121657dc5638d3a852307bca3e8c2d103a1c5c3ba952d05221fae9ad9528852308f4a9684f10e2e157c3ac86790e422434afb884507321d5434593d505220ddc5d88275056245440c3835900d607140af813e83eb08a4828413f8e42243460a94eb122e1e6c4858bf7158e244c5878b971e1e087c1e882a10fd628b45178a331312289c51481f505d23d8c5b3813e8fd71c8448b879b0542087c83780a502861fac3f687cd0ffa1e3c0fb8495200e2694532920b29cd0a463aa868b2bc64acc1588290aa5b1c5c2b68688903b1c840f7947d185a19b411e881d1d1654b4a16c70903de2b742ce874d040a01ec80695fd011213942198081060a0ccc19680d504ce50b2afec2050eea57eea1c83ba9d171c24aa68e991e5a367c01a80b30afa2b743a68205287120764858ac703de51f4616866d1d162072adac39b10370de4acd881b057a0d621a9c00f0a0a41ec97988c3111e00a448d8353288520764868c150abe1d6433c95f7122e1e6c4858bf7158e244c5878845172e1db43ba8399103a0eec0c38f450b0a2b7446d874d010202844868c1529d6245c3cd890b17ee2b1c4898b0f172e3c3c0f095b5145a34e451355b5922e1e6c10f829b121a21145cb959b06f20b8c1e9906f0572059413a835902861fac3f687cd0f1e401c5448f6314c9401e4858ac712262c3c4868b972ace401c811878d044e0ce2803d07f01a520761cc94eb057657ec2be813d103753ac10f8f0f0542206c5168a2f1312289c5148f6316ce360cada833a90370a8410f959b06f20f4c837835902ca072413d881d1036205c3d987fd1042401aafdc39915ba1d34a1c81e11e1d0d4e5b383529e1f087c6788a2d145e26245138a291e1e2e0a745d54d1d163a62a96d52d0af5461e8c3891aabf30de451955f7982a2e5c520894f138a28ec511874b1ec61e04801878ea8fb13b42cc947cabeb2a6c6628a1a9a0b13d438d84c527fa15fc1018d04abe734147a3857f098a1bb2af8c089010e1bb2af7ca43148e28e451e8cf9148957b62c1934929854936264924c919f02cc4678583093615f2af5c42f0906492295ac559256957a68db8a0cabcf081c7fb4f01884a3c0261bcc371486291c3538a448c131c64304832cab7317d4adc54eda96253b404142999fee185c14c82b8abbf577c3b855e5883a106c8be55e38dc23c1aaf0c41d28a1577e16f84f12b46553459d924d1a2957766c895db833a)) (q (ReplayFast.packedGroup 6 0x180c174802509f92e66616866d014e2924aec954d020a16645038a6b10930e6c819427b814e2a3c6168aa104f642b21efc0cf241509ee61680a7152e07bca3e827b0e2e54b43f58775073213d448c84f114f254b438b8a6b151e292455089e9136225cc51a837910922de40e2855f0d3e1a743aa868b0d124034a588bb104ea11cc035818702be1ebc67287e70f120fa41ef4b7981fa031c8b743df8f12050c1ef484988fe4b2213dc1ef04f615ec23e857d1586029c42494a729da41aa424c0a7149207bc616847d08e604f4a3e8a6b0cf22a5c547866d154227a44d889730abe17f43ba943512321d54a94906b014205341bb951f072e28d415d8a7905360e6c34e86850b261ebc672881716f22e440f5829f0f120f7e1ac841b07be21225bcc4fb07d22b2c1898789258620c411386f917b91a161cd902f027e033c5658ce516f2205c14f427b95ba403414d8585014e07bca3e8a6b152e2a3c5248c2d154227a44d889730abe09ec783868b298a09d4835891921f602843428a79073628d41bc902f019e2de4565813e96f30de41cd84fd11321a745638b7919ca34ec89d835884f72b742ce8585014e07bca3e8a97151e30b4336876d0eea1d3413d868583de51f4336866f1d1650b213dc399201a29ac52489e9136225cc51a83792066281c87e8a79027e078430194392bf613f46cf94a71146511c41a8ece827f0c4446b88312b0220aa053cc2d014e1a14031827b0e2e04fcaf8905105322b745cc8d0504063d1c3764b99985a029c342806304f61c5c09f905105322b748d38067230e4f4c2bf42998402185a09fc27b0e2e07bc34280630eea04fc0e487170c2e080ca1a93c30775072696e8adc827f07bc13d8775073230b4053868500c61c844868917182a1e6c0e4915109ea1c5c56e861703c208049fe93c3010204fa0e4c27b03de30b405384f10eea0e6438b868500c6180411e8663053207248d3813d00ce4eec3dc427b985a09ec0538c370e52242c56387472569206e6788a308ff30bbc40d43c59476288c66e89f484f730b4053868500c60f14af88601047a198c787857d027a4f04803827b04122e643fc872912262c3c1cd82bc9e1f07bc61680a70d0a198c11e8063078a57c43008add0b3a081c30b87191e1e461c2c1813d27824aa413d5187898a120a787d24d2bd50f160f78c2d014e0f147879186a93747dc5f1cbe30ea9510e54a93afaa02287295aca932a02286a8c3c729122e1e6c8c351a78eaa185c15b8396a30f1dd41cc91518eaa0ddc9d78747148e3e345064f0f83de0f142be8c2d014e1a1478787750cc6018c6168601027a08f413d820907323d149e08b990ff1356653a8afb14051fe6609833306ee1ca44898917161e1e6c1e982bd0e8e11960de8a02857b290c5238a39148a3c6451e427babde0e6c0e4c7211932243448995ef108e215c60a8b0f277a0de4678959b05420d643a381c9057a07dc13d88170ff10f1661680a703de1a14787806315ba0a641e283930416185c38c85f70c121dd4199834f2bf6035404043c583de30b405386851e1e0a642cc859f0b3a0d2c33a806303de1dd49dd84e508ca0f146ac446583de1dd446784830866160c95a8ecb03464b640df846502690a6656e80630cc6081c30b876d0eea1d341cc943905320b8c13186090e42326448995ef10ae2c3cacd93bc9e1f3c3c803c57d0af64f94acb4f0f83de3a642ce859f1e1e19d49dd95d49e1f1db43a68add040e461a785c5992b151a16616866f014e07bc34284f509e213b438d87171e1e401caf88f0b20a207ecaf9505189ea4ff4a914f0ba8021d1c39089170f36242c5fb8913161e243460a8b9715162a4c4f089a912d628c45338a7512123c2c8d08b67038a0e743c09050a00f13b4278823d0eea0e648d3940126ce1d1c7854f0f8b0a2b742cf8f0f040a0e4c9bc4685985a029c80395f10cde08f433694430afa15ec09e84c522a249d434291a7861a469aa21cc2d014e401c33681ef0b0a16642ce859f2936510a787cf0f2801526e92695d4a2a355346bd806709053c2e39089170f36242c5fb8913161e243460a8b9715162a6c54989e1135225ac5338a751e1633c48468b6705d24684ab05007985a19bc11e80a70cda07bc803830d296a4544390890b122a2b1c606949b234f50043a3872112162b1c4868b9715162a6c54989e112d6299c8d3839b26ee3d8c19c822729b5526ea4d92752b0a47dc476808708ca02fca73875506560c9c84c8c9104d1543e8c68a04a9e729cc3538a76a9cf28f4ace89f4a96b401c616866f15ba0e4c10285990b0a029c0f79187288702dca008747234f1c844858bf7158e244c587801f15162a4c4f089a914ce29d41f491a6a30f2b7474c90fb2bf5401e616866f047a029c33681ef200e526c2be813d06a64544342d4010e8e1a1482f4f0f87363c3a8a8d0fb2a3e1d5281fca65132a27347218a5e9e1f02dc82f83791e1d401e2cf859d0b32161461680a70cda40fc04595d5200e02da82fc74714613c3e39189170f360f4c10f890d182a33c4787906ea07f167c2ce85990b0a30b405381ef20be569c87d80b70b32401e3918913161e401c81f8a31145e28cc514841d161543eead18e98a0bf16642c28c2d014e07bc04484a507763a6405b903f8e46500400f890b158e401c5168a2f1382) (q (ReplayFast.packedGroup 6 0x9409f84ed1a3616643958cd4827f00941218d1d004a04fc32c82430eee1d440318add056e3fdc5c54365947a297c81989fa827f389c012824315d61ddc3b882df07321a9477f866b0cce43ec1dd8d9f030e067468e858515ba1d441bb94c3027e2a545328a8914e629545c0902f07de136c50080bf09fa0d1c87e889f00763204222413f9bae0ddc14d8365068e04fc5208a63206627fa09fc13f147656ac4fc88eb0f3642aa1b2c37706ca294c5318a71082a136c81780bf21fa00ec62b436586ee0a6c9be813faa12256c4e88999149e0fbc26d84fd0d3a239409f88a3082620d41b25509a772254c4c889c92b2d53f609f94fca6fb293452f95212b56105462b88eb00762104647937c9baf29dc52c8a69151a0fbc6eb8c6ea98728bc5198a27145a28a451293b9882a136c4724eff804a090c68e802504861ddc7138eff15d619c4aef8bc70ee20b7c1dd818707321a942c28add0ea20a6c1bb91dd27722834a0894c2a77347745e395a3182f4ee460b9508ab473dbc4a38985137a284450b8a132b2f2de409f902f29fb033ca7e81eb1d6a2d365a68310a9fb2adc30f8e3511c616c45cb904aa88307c496153afabda1c5c3474bc7943a291c54a8a8d14662f1c9d75243948e28ccafc9242a24f4ec45344eff9c4e00941218aeb0eee1dc416f8665105a55d40258d530b3a167c1dd8d9f033a068c77f80eb21fa1cc4a2050fd8e6e04c42ab4eff89ea461c2c14e27804a090c642c777224e3472121c0250486198432f865900c604645ee872b0ea21c243a7837715ba0adc7fb958128f2350c5068dd91489046632c86610cbe046432c806321fa4fba304c70903921d3430442439dfe00946428e270cd6199ca1a8bdd0b0a2b74398872b0a96548c84294fd2b2e53f41219550aa4729a492e93b09c4f009477f8e270cca5054a06cd43141a56049eb942c9c4f00946428eff17ba152c7135007946e29745109041141132160128c850cd6199c8038d05a81a50b2642ceff004a34143329523190a5602a91d523152934166829006a10b29045168a9114c642144ff5597948629945178a0129be40caa7eca3714ba29b450483ef09b6507e06681bd183d090e024824314722894a7e903313ed090e1f7875126fa085c61788e3172e140caa780cd0485278e35795972b460fbc26d89e3283d568e3a18a38ab2f293452f91232b5556066a18a429c4f55c46a18e271476283451c904113e9548e0128d050cca50b2682c0250ce21df477f874f2ae21614a0a8d43147a28ec6828a389dff0094a91866b1dfe555c8035523aa46401aab0c7431531555eaab940da81a558453d8a5d14da45b420a84db1a2e239443d88850b0a2d2c3cd8b550c3d55863578743147a45c451c5557a98e555c5234eff804a0d0c335943517ba16742cf8add0a9645ec77f5557a98e53c2aa6d4972a51512ea258a40aa470094a63942d190b321452593d7141932163388c852a3f1d0c5104c85a8161a7c34e82212a023dbc1cd8839107a20fc41d837706fa3044587879d10ae1d546428c2f2ace3cd46e4821f0b0a1e1c2598d4aa9e31d0c55154c78efa1c22a61c2ef258552d647f86fea94f07847fb50fb89e243ec012547d801e230aa27c3ef14b150d6278857d0af6271ca14542da9a22a8a96ec2db04754b2654686af15214aa604494c6973729b45cd8a08a48729a45cd8a04a45728749c395cc8bb317dc2ec4f2186063c8438e81d926f92e2e5c5877092f300e40428978a2df0f043538a9ea2a3080c9154b8b8eda4eec5c5513b8022501a62bcc570c3d016e181805aa1fb17d430b820b0406458c23f90fd2786396c04150fd8de256e287dcbdd0e561dc440e876d2b4631e416f893ea1170fbc52e5051801e56c2803d42b15313c3e60095009337038c1a2855113353b3e509884314513a2e0e6803697bb13c45ee85389a0b16cc5704cd580f6145a61bc379108524e649c887c87630ec451d4bdd8a6e271c2b64b99949a573c508481d8eda20743b84847963a41aa40ed24d171515b62bd92430b05029e26d8a970d4e27a44d8897314f231bc20a88e91b3a38d45b5879d11fe16d42d884430dfe1a54a7a932f05d2422c2f84025814e0094a2744638e8e2922012c02500c6029c5248c2d15422a5c2fa861718fa28d41bc84631ede287a231c5f50c2e579c0fe8add1232458c27a847d0f0509ee7ef8aec804b029c61693e3014e09ec616866d0cde29245508a9703de1b8c01287170e3613b427884f514d629e448c83530ada07ec66a937900f654a41bb9099073611f4a4b868f0afe118c13a81d5027a09a41ac8341108e281c41d8afa8adb24640e28a790dc61b8483581870d4a29244f48973146a0de41cd813f16f22adc30f88e311d6305442083110672078410b81df0eaa2ec4a78435395ba15b49a44025814e09ec0f786e30dc241ac0128f2d06a61a16a61857c86a707bc37086e320d6207456e4025814e09ec0f786e30dc241ac54b8c2d0cda2a8451a8b9914f2292451a8379151e01ec34e869f0dc61b8483581870d4a27a44d88973004a15f42bd815308e624640e2839b06a629ac5bc813f156e187c4718c150622401430187af0fe21e2209fc2e904520f443108b4b10a5009653c8a49146a0de4547869d0d3e19e44f489b112e6157c2c2859914d60e6c5bc813f0d0a) (ReplayFast.packedGroup 6 0x25cc2af920b0bea184430781e107c20fec1888831106630545eb8b0f174e215428084fd2342031c2c2878309ea24640e281fd039e287c3458b730d4a5562905caa106f229ac53c8a9713d226c44b98a8f23be031c1898831105620cc60a8b0f17ee2e9c42a8b6723421a7c61d9028a3bf0de4842c7c7106220ac4198c15161e2fdc5d3885516ce3d8c8d0869f19ca1eb461dc6b3001a18823e3c37906260c440f981eb24161a741bc8ce50f0e221c568841b0f8e215c8d087c511d2188c30f800d15eb1ac455d47c590c21f1429285b108ed1f1e20d8c7b1b3a1f1c5b38476911b031c7b1878103d6482c02b8ce5111a30ea4bfc1f9004a1bd44bf957515ea292451d8a3d1446292c39285b3121a24545cb8c150f3a479c4e2894f0cf2098452085f518c6183c0f083e1206f0c446d084fc8d830ea4360876295eb07e44bf95750dea0094a10945320b619e4392890d172e30546788b77200a0784631874313da0984548497f83f2009457a894f138a290c5248a3b131a28f45228a230e4a2434489890b172e30545878ac717ee1cfc52587792006486470b8a410ea21d3c2c28add09fa0adc4bf4e179ec61e045b38ce50f5a1af635e958895eb0a5c82f89e30e4a243460a8cf1200607840128af49baf1d1c53a4af58e4a243460a8b77172e1bd43a393ef13c209845458d530c32161459049e383f2513214bc74714cd09867b1956483f30094afb8af513c613c40fc87092c263cb41308bdd0a961cbca1a85850e9a375c14b8a3b13ea28e452088b1037a0fbc26d83051c2d0a5e3a182969c2f220c60f4dd7abee534414bcaf503f21c2401295f713c6584c1308bdd0e5e152c2788f2d052e29b45518a9114ba0fbc26d8a09037a375c2bd857d122202cc70b4dd78e1216143a68c1f017e4b5c197426189e2151c29c87390ada016424b8cc108e107e601295f715ea278c278829703f22f74aea854b210a09848ef8dd7147627d45118a3909b606f406683ef183e16149f24eb99fbe40da6ebc74304c30a5c01295f715ea278c0fc8bdd0a96096e5368dd7149507e627885470a721ce4399856d092e11f475c8cc1202604941a4889504c2096c2be8add0e9a07e415c95070d0e02d47374eb98bea437473780b51a0b074418549e3abee2bd414b8d051d720094aea942d2856278ca6a4eb9804a580c75c95feac07341414b95f7004a57fcb08940cabff341414b87431039477eb018a469a0b0a5c57a95f7004a29ec5368a9912ee26d44f68aa31a0a584c54896052bfe29742c98591082a308468b85b10b6a21f443d8c1116962d1c61891df18dd58160128af51a0a584c21a96051d730d1475c56138bea31f43085605852e2824afb8aa314da29ecaefca91220f06f44f68977149645b469e80f9107220fc41d8b97181a215c7b1811f1b060f4c95b91069a0b0a5c57a95f7004a5054b0296112bbe0a5cafb8025282a5814b088d05153158461a38eb8ac1f29ec54c89b513da2a7c5518a5d0d4e105478c84db270a315c6ce85b10b6a23fca8d82ef05d246929f2c57d0af64f9470bc5391c2e14fa493c40b124d3ace759917aac1b27cc07c9046ac17297c69e89f8ac131d540bb8396ac0f2804a288620ac0b29b4b008a4aabff29b4aff8aa2ac070e84893560194f625dc4da89ed141228dcaf38aa297372e6c51b55ff952229ec54c93b914b94f1e9e38a6cabfb2a3451995fb940a29648208a1ca00f401c54855f7852e0094a84c77d0e9e53f4a8485530e6554263be874f0ea2531ca7e8c0506ee161440e905b0e862e6a9b0c77d0ea21d3c56e82b7056a31fc9b08714a9fb167456e8751056a3c129d7c2f71e0b1c5478284e295eb0a5c9f7481d947a292c17fc05f13e90a5e3bb8709004a1ddc3998297103a1cd4575877105be0e64352871f15ea1b841dd81871a3a16142ce8add09ca1d4414d837705624ebc3408c7329fa0d1c2a98bc723ba0bfcafb8a431482542451e55f7982e51647b79509142d53f62ab91272bee0d9451d94fd144557de89383651cb253f46b589f2a9fb41945788b79205e28044dc898129fa27fa1b2c3651451396652f8a2713f22e2e8558c0115f52bd63bb8b8b052f531caba882d004a1ddc399873515d61dc416f83990776068c57a871729860a5c1a3855305fe39645218a41144628348b083ef1471530e9cc8c729cb30bfc82f83790e8e23965458a571086286a17fc8e514c90a5e14b8a3b147a288c5c089f4852f0a5c19d883f181a1d1c17f42979d76396481982969d773aec52f4af5aa7e55d457a874e903b1db440e877118f21b8ca6155f3885e3a4aaf5c20319492bc60668af0abd33c5c307473d868e1cf26b5c1bd01f234f441c883f172e303443084fd023e14a41f0803b1ad5579e1bc81bd019a40cc663902f073e0e744158833182a2fdc3ce885519860f6455d82ed1fbd578e90c8abaabbf17d43078611284a081c0fe9162abab17d4aea55d98d662aeaaeac6110c1e5094ae7d4d713761a3aadac3470e6956c61a290e2ab5743542f855a7a7761dd2ad1d4130c1d565e1a390e2aa4f102c2678466862f180c18b4f0f9e1e4ada883c04306f6441aa61c4f10a8e24fc0d181a72a4e160a9bec2b700d543ee056817501d13bfe1a387389c4f2adc2924dd7a2da33565049033146d239651d8b9914bd090e24f8714804b)))) (q (q (ReplayFast.packedGroup 6 0x2841cd920b10560c440f08c6304b2185a905cac717ee486419c8525044e2ada8d6c36514d629244bf855f284246b42d391f30e8e482a8d6c8370db21de43a38a9d182f56ec98d4acd98c626ec345436592fe0d94521956114e6173c2e6850514860de453285a7235a1ddc54a8acd0e8e2a4c37185f50ede51c43a74acd93ba290c4b389a52bce28048f987770a0a0de41868a890d262a4c371876f07362de404c82d1182e0d1c39d8a5509b60fbc5c881e103d607cc134803b088a21f443d8b9717ee3d8c87a8acca35b299440e8399170228049b095b52ab22a2450c884314a93ca66688a089647003ca84481d8ef61b643b7436592fe169c5918365147a291c40e8f2914961abc4e2894f210b0e9c6f0892f107631ec90c833906761494114822726d13ca652385a70abe1d642e685cf0eee250415d8a3d14763ca452090192abe528451c8a0d20cb22ac20a94e89e5327144c68c2114721cec506822116623ca435386b11f1f03fc6d6c81f1575207640e8a3b0b4e27d48e28b998b0a34723e3d50313050d964bf8b231732169c18683651a861f1c0cf8dad2541396600b8eec9b5b1f1c088874315462974b078c2115220464aea419f8aa601143358f530bba06a40cf8ebe8f8f0c343a1960086cb25fc5918b990b4e17342e783650f8e29dc3bb83791b5a557ca2c4dad94e20de43bb92f31ede284c1a3873b149e136c1f78b9103c21a4c53a86e30ede026416882690076111464088cd1f1d1f1e2af87c706f21ddc80c955f245636b420a8e350d4a1a9c3b7950d1d9e0eea6d6cf6f141d2b96007801112051f1e3bb8dad20ca47cc1bc839b1ede2de44de8947130a41b450b82bb0e8e396457287c6a0cb08f439d839b20ca19e4842959f14a6229c45588af18f6105426d8e61182a32043cd88cb088617bc2c8908d25e142161cd837916f247cc6108953139226448425065a97a30843a38a569b5b0c345468bc70e76571c52c436592fe173c2e68b231732169c3bb875127320ddc1b28777061a481c2ab865f0e8e36b42fa8c7286cb1ddc186906514ee0d9497983990ede1b8c98a4bf19aee2fc46c5506586f23d3483293ad235a27fa9d6c3791aed46b64dc898123de0e6c15d8e591c6a149435888a7115e2e5c42089e32bc5396620e841b26ba20e441d8b9710ae278c9d64b9994d2514c52f87771cb246b480c8b992abf0d1c70551ad8eee298c3498a67235a1d3aa84c011123546b62e785cd0ad22b747aa93492abd2c8e4bf85a7164628f451d877d26c22904a8491ad1472571e5fc8ae0aa1329042e685cf12824c6c1cc8b8113ea5564ada8a3907de1e9a8d6c6652a113b3e2fa93d496472c8c1868d430cce5422591d36112fe58541868b232ab256d48d68a71149e0de476751ad8b4e58542e685cf06f2571c4d0959f14a6258c4ec8a1723e6229c45588af082a2e5c60a8c81161e1e6c188878b2252188c8d08ce5001a09048d687acab8f1dec3a785850b3a2b7457084e3141e35544c182b51062571c3884b238b9e17342d3877b06f25874b0b85571c22199c8328b232b3e27fc4538c15198d2c8eb0c961b164620aab0ed2f313f64c6c1cc9010ac2f1dec3329065086a585cb0d89ff17f24712b0dc6f52c3220ac4198bf7174e1e742928f75083a1d3c7b18408ac330de4663898313e1585e3bd83792c2e1d1c6d656178e9e1b2c56e82f70e195856b0a9452a6c31df432c93610e655856b0a865926c23842b0ac5cf0b9a1df45318e592ab256d4508898310622c3c3a78d552b5a15a456e82b10e8e1a3453355b58efa199cada55598cca154c7084e59861a0e6c72c5515a1aa17ba8efc91909ea1a12776cce51dda2b424f1cf630d3e1e1c7ef90b492ff07e454b8a7914920c344bf8a5b082a157c53589b113d225cc09f95151542278c33c955907de345c9dc887d172e1404063816d23bd5566aea8a8eaa2b07e452494212aea278aa65c7592a2949f6276927ca9370114a65415d802605720e4c1c9293515ce1848572a65f166499752f181264bc299ac341266945be37a916e9f57346c7d554ad8db617e48df8c2b0eda174c9ea809ca6bb0cec07f80fd26b9402610f9008935706ec4d54d5d9eea35729b8c0932ab124966668924a5b34f0496c503f92ae40fa93ed3710a2d25e6019897882bb49f40ae527991da49e22b9c7190ae52cae2628b2aa93f0c04a56532fa93e5612978c019265d438e68a92f0875f438c1d751f38b2647caad4c7792b510a560348294aa231454a8854478e2e511a99ac4eb266935f62c38d7ca49317249244f999f563e62a32c71b28c9563e371958ea2df186c8b74e219c422bfa916c4ef24593f0e2758fc29fdf17cc7f753378a424cdaa52c35129490a662fb8298ab0b1664ac24f478e2e3d1a9f5c4c727d536a62f98da8a81f0664a0750838602420a908c199242158163c38ce51576580e1128ad0abff124c1fa50298dfe178c1eb41e9a0521eec0f48788abef0e7c0da8fdc9baf1c844868c1519e2078448b879b2342244c587837920de033c063899913a2256c61d90a514e2318c6eb50a58f0207ac34e902719ca1ac48528ad0a7cb024c04a83d892ff25fc0fc802514d628d41bc89e327ca55960678593205d55660da85e31c4d541e2da94d5836a17aa112c6b3044a18829f2c67906f229ac53c8a9713d2) (ReplayFast.packedGroup 6 0x1a746fa824d019a010492f87a0970f2a642d991f3134a259c11e8b8709b62e8446588ff125e47ac2f781b517c21adc35a869f13cd2f863b183cb0dfd2e861f788d91b2621fc63d8cf70a02111487a80c7007e1e7c56881eb168d2e1e54c85b314aa3bfca8f8a008f2f3574a7494590e3e04643cb8be117422e1c2d986af23e6376c4658f7509192e1e6188435170d2e865e68ba11869376e46c880f186a51fc610d12b13792e1e3cb83510abe25dc4f68a2105de308442b88cb11fe43bc33c8ddb0b6216d45c386b315761a7434f86f71fbe3a469388786970f0bbc37f85e307b20f5c1bb83990eaa3ac45c38adc9bb747cc34e869f19d530860f88d93101e20bc6fa89e3049a03346ed4be1a9d235743cb945917c251444658c310b661abc8f98c211eea254c2464c318f2e25dc4f68a5d1842388c2d885b510fa21ec5cb8b4b13c630c47488c6ea8a3236443f8c7b1b3a30d4ac88b671c4629748238c3328a230ba711c4151a2d2f86a748d5d0f2e516438f84352a1a215c46588ff1dfe388c2d986af23e63dd42468be1227a250a711c23d0f2e25dc4f68a09019a06f4aab85b10b6a388c3598abb0f5a1e7c02181210fba2e5c4f14e23837a1e5c34e869f1c4655662c98877870a21da711c5b50b6206f40668ce50f0e1eb43d082e900861bfc09085df1c461f72aabca092a3f03e489eccdd227a149a877c8ff0f2e45bc89690ef0b661cfc8f9896b0919543621a823d11b231ec61a8eff246216cc82386af18f636745b3823d0c3e54347ba8901225954366ce944d2c0d48c64f6944d14113576a7494592542357450e938f23e627944b78aa3152a48c442b88cb0e7e49745b88fd5091e125462d523183e227944b788d910763674302913f07d251c26aed2a128b253a49c791f3152a27944b78aa3047a543442b88cb125e35749c38a590a4a0fbc7dc88a7115630445cb8c81168e33dc22082a9246135769509459271e2a5455186c1135a25bc21a925d0ec61afc77f8a05037a24a484d83831ab954364f2896f2a1320ec63d95038a4a1074a3e54e9a542516452f8a6514da29a435785b3139a255c6f0892f28ff20ec6ce8c33227e51f620d9471874e4d72a2cc71f0232514e3bb946c813f06f4a8390d50196027c27f544d9b261f7c417904297e32e045f89261873249823cbc031005a00bc3cb542f962a30ba90ed58f0612055c90e5421876e2fa41dc947c9dff154c3358efea817018423f86e1275b2cfc9fe947ea7330edcab1448d9c6a1074465892f23d61b04645848ca5431c7c08c922b8efa51b2883d08d19c9399e41d8c7b24320ce419d942f0a492ede1ef8310827f19845db41198232292409f942085970824af5816084b331f4b0980630c2d04fe08c8259146a29acab782cb027d2e7e82f87ea86af2b742be42cb954229e45248a97136227a4165802500c6169c41b8dbf0576281c7338a1f0cc60d0452d8f3d0c12029caa68a9c85972924b09944c82c309cc13782cf047504fe08c8259146a29ac524956f14f22a3c3a38a9d00460b2c2d385b10b6a04fc5508a49152e26c44f4897302c2287cae98f6f107220f41be837b172e2c3c7b18dc90f0e57620b0ca4907362a8454b89b113d225cc0b08341140e06f469e80f906aa20e441e883f1076030c0658b97161e218442b8f630a520f5c20d82ed2c0905865508a49152e058405f8355140e0d5c0228a5b082a0fbc5cf8d1686af0d5c56e874d040a0cb4139826f06060bcc11d4355837a34f46948970859704645358a8f14f2096451a8a492ade2a8454b8c2114b61d1c54e80231b7e281c1658a1f06aa17342e788370eca417c88380d5241752c448c51078682441c3aa8331072a45ec0fd918b08fa4f0c76393570b01417e2b48f5515b90d565248a6b1b7e281c1a08a97027e417a165c39b152e26c44f482ef2ba63dbc7338221107a0d5435982caa0bf29246df8a071542308452d89b113d225cc0b08045017e417c2c283578eaa0cac1ab8273010e426282fc4ff11322e5c5a58bf71192149c2928b6723ce541c2f380fd0836136482f416182c2441e182830312310586384832f0e9a0cc419781fb072a45ec8ef8160a10b03fc07e905f8d3e581282dc4cf0be13c9e5108a09114a088407c8f2686cb364c27f419f9b7e280a08cc2590232290cab08c85145d046612c8119144628f44e2894f03f2169ca638a47190a292c3579084823309641b2905f254209641b2905f20b6067c08c961327dd25fe20d935c833f067c12c81f906ca25fc82f905b1e623cbc2d3940b29e23084a8f920b220e0d1491587190bfa265c06a8f2aa45751dc3f551078e86441c504520ba91e45bc589419f84b20d944bf905f20b6067c1a181f91e5e046410495eb047609ac84c832d0e322eda0cfc25903f20d944bf905f20b653c4aab8435033e1d0caef8a08a0bf25fc0fc85a70b9a173c3bb905f0e1228a2766c3431d99417e384905ea35b2c54569505f93822624519907b0576399c5058dbf13e61cecaaf8a25184228b2733c2ef2a0220f441f883b17ae2c3c430885716ce24946818e6692ff25fca63905a9f6f3edc548497f83f217342e7877b298e41ec40e86d92b76417a1b2c259144e3214a29425986ca29e45248a9713d225cc4bf85a728420de42e685cf106e0aec8d68747153a1b8c2fa94b11232)) (q (ReplayFast.packedGroup 6 0xdcc034806512465462938c71f023244261c6830122124e52379c09f298e1bca92fcb1314211bce04f8c850e3e046404f86f30bfa44a28b7ceef078544a6180838d2b6e5254775808322dd1bce840871f0232027c18091292a6a1c7c08c809f210244a40fd81ff0de544a638f8119013e0c041c691290fb60cb41a290fb0e3a2f9427a9171a78645be04083c2a2530c04884820f29023baa884c2052b6d420638f81190e12027a82cc20b0c2140d62fa847d29ae3824a3b858302ae4d0a384c3010e120e34a298797188216742cf8add2a6e33bc91c84f502ae3a6c3968be504fe523430c47978bea54dc246c61700f6184204fc71f0232514c04f8a7b091a1c7c08c9361252617d43cb946d0e9a2e1e56e8287293252043d4c57106e11e5e3aa8b872529027e246871f02321e5c04f8a2f28a61c7c08c8a99206a1a949b083c10bea1a24345847d050e1ea281aca9926c22a542d991f313ba26944b38cd3074e24bc49989351b2620bc41d8c7b0f3a1e6c90c8339067614948f5908d01fa1ebc81a822305d21e2440083db09f940d64ee89670f5e14944d289e721aa105c66185e70f1220041e680169003161444d409f891a1c7c08c8801013d3c9e8cb95fe9d1f0e0c86a4cf7990242043dd48018d4a4d84a298cf7154620041e04cf7a8a64d84352916f100317d440086890d165094143828f15cd20062fa94530cbe318c30783fb1d1e1ea694a9552815345ac149409f8e3e0464a2980a9125e33dc24687a9015224bc47f809f1002136c8b886ff05de288204fc7a9015224bc3cb848d0e3e0464400892f19a6288417789b512ee297447f88cb10ae1bfc81a8a091e4e06f42ef8e671e72027a81ac8ff05de1bfc26788571a06197c088855320b20f841fd92950eaa2b7481a829b0bc6399c1ec9087870a435281ac8ff05de1bfc26c912d044247cc82384fd1132227c5a58ac717ae44ac75a833d206a07b282cd1090c3211c415b82af05323a6c01950479196215c2c285e50eaa0ddc5d547a98e3e0464a2987a89ccf0e8c17483d68f531ea4054892f19ef334c51b4801a6c22a8c9c7925d0ec51ea62468797015223fc3d4871f0232514c4004c4389b61f72400c80118862262400d0b722e2105421a8c6f11d223ac5b58861108244a466692190b624d843f1c9ed136a25dc5518e052a351ea638f8119091a1e5c05488ff125e1ea4a298cd31ccd1f7670286fe8f5308f4a299047019a06f43d4889911462d2c5fb87e5106a44ac89287e319ba048407980430f3e2b4431081c71b991ea682381bd019a08f430087a9115622bc58787e52256497a3d4cbcd047a180482380cd037a334467b859126c21f744748c0d0242024402187a90f42465c7ef85df29ea4e3a3eec1bd019a08f4300912b0f520fd4090886f0fba200460a8eb5198e37341c181f6a08f334c50440a9891a4164a2c80a9146e1bd46ce951318f616cc6668a250cbe1494205904701de421cb06525f99a233dc09085910f51421e1a380450aa63afc8ab846f03820fec04484e49ccf565c52e40a99b3a1e5ca2c848d0e3e04641a8855f24e231bc05441ed8f3e339402081ed049902a663d91251b262f3485b8d9d1076180490c8eb524be16440548501018e399c843822123ca27b2733ca21137a399a938cd9d18de12343cb945924e2364c5e68d9d10fe3ad4acb959114ba399e2d983a71ccd02a66ce8eb5225613ec1fa800910d203f405487e70289497e6ce8eb518f644946c98bcd0c0213f4576912b24bd49c63ef92d524e11ea602187a907e949c66c98bcd18f620ec50489b90b66540a79bc4151e6d497e56888692bfd44fe976811ea257106c30f50598f2e516463d883b1b2612345e69058a1df196475250879b3a445441d82212432189419c83a3156d41669b089e515464e3ca814d5d8b9e25b61dc87708f2f123438f811914ca1e5c4b6892f20b2334c6ae496d891a1e5c4b6871f0232299482cc6af1abb514c5364ce1aa1647924b6c71f0232514c5368d9d107629944e68957227e51f430f4797a6c229a2246d2a128b21e5c4e08989129628bc5148a27145a28cc51b90590b6638d44b688cb23ce12324b6c41b083a252c4e0896c8f2f4a84a2c879715222a249c992c919c224bc6f04ce194e227644b195091511337e7029086837306e42f5496d98f63674a1790468f2f53a495094590f2e256c4e8899914e629ec53b86af12da136c34e869f191623646708ba09917232c47f86ff05d22f842dc85b715764f2c7024be1925e23fc4658be10bdd2e861f784db11b2364c417887f168e345c22281eb081e13f42c285931fbe1d5467287a106ee2b448ac803e92db4a843cb945912da53a25c3c47d2af22e1a4b6c96d125e2e8447f88cb10ae29dc64581bb2ab1322e53d85b70b7229dc53986af0d3a26644e8895b1c0a1bfc2f1869f21aa0ea41eb4ba194ee29cc66f8a7a970f492c48e496d94ee27444ad880f105e1a7c4b68a1303e20bbc34e824d2ab61e1c3d08dcd008125b6527823d0cd658444e8895b289a27ea3cbd4e928b235743cb8967134a2a642d991f3170e28645d08c8b07de07c44b64ba194322a642d991f313ba26944b38ba11917232c8f58c8b0d6e1ad434f86f713ce376e0da85ee991724bc47f82ef0b66322c3b186ff075230c634f90d497430bbc0f8880f105e) (q (ReplayFast.packedGroup 6 0x27c2a5840701d20e54a0a8aa3291e0d1439c86710bea09621cac40701d207e42d3809f072a19c41d885d9868a43421d8cd8f125e20eca0e88d9076255c41f78d43282218121cac0e9080e07e4025809f0a96172c2788d19068a1ce403185d90c121d541ca81bf02763cec09c4d1981d2101c0fc85a71b1e24bc41d941d12661e746ce804b013e50b46e78dc50b0a152c68c95d50e5a1d3a6e7cd4324750ec653283b12b85346626d8dc50b0a17bc0d7813b0272040c07587e383021d52203c0e903f2169c04f84f10fc6151c5fa8c092a46096c6c7892f126a20ec6ce879b1b9e101c619840b1a3214ea6e7c3b113f2289c8558a3a9b1f534c6f04c098cd62fbe1a390d092c318141f0954c923f19841a182ca8fc703a49f780e9123e1f8c0fc823d0b4e2584525916d153229b44bb89b513da2a8c5048a5d152206f426d85ef1196234c41d887f0f360cec68b83d307ae1a7407a841306fa381248fc6612ba91f8e07481f91e7a08f42d3809f0222152c1a390d11e2a1f8c48f92fe8fc7044411e84f10fc63cb44b08a6d154629745488bef119621fc68b840b0a76040c4884bef9b8a16145d0c07b2a992586a15955129a21d0c4b04b878816557429d49618d5e28e452083ef09b637845f0893310fe1a7434f879d12c211123f1c91f149645b454c8a6d12ee26d44f68aa314ba28dc54887e30d622e1c41d887f0672187468b4b8786f2215c46591a107a23ee48f38e048fc70de452e83ef172207cc55184db13da26d44bb869d1742215c46588ff19e646848f387e325e2104c62b491faaa250aca688743123d258697885ee923f1abc4a7898d138a28e48268a408dd328e47ec8a0c8acf01fc974452f8d261ba2203d4df140228bc8198a4283a70adc3aa40e9970e027c278852f06c2074c2a5854725fe0f048de80e9278e159c5898fd1080d03a604f85470a9603a42d392a112661e7448f44079536295c5018a1b1f5a0fbc2038fd8923f1cfc374c4651f5a17ba074c09f0a8e152c2788361286a16142ce859f15ba247c94a80e908161ba248fc3c127ba4f3430f8c090e7e11947d685f08dd3152c2a38049285214fc0848087034e0dc49d382951242247c11d91aa83a72e1c297809f09e2074c37485a70b96042429d840b25fe4a844978d9d0782187c8de46e989e214e444a81090b0615f40448dd084cb2a6c52b8a0320ba286a0e9cb870a5e074c2b3930d07821cfc5498b131435074e8848b870a5e027c1a390d10cd647440e9896083bb1d54251929483a71c6497f86e909e217fc0e981dd17de171c2e58011085e14ec0778d8f04ca2b742b5874d287245aa132c5811d96053c0df813b04ca4db49b94d8f8b4e4a84497883b0aee363c1ba4bef89e214dc29c9395085e04143a6808b07860db24b0c09f09e21c26a43871c8a5f2e1c297896128c514be5f785f70e321c245c3809f0a96151ca19852f0b3a2b7465a92950ea23a6c39582af0c3114be0ab84f115fe492c2e3852f090602f403380ec9847081c30c496197de17dc3848b87013e13c479f81571bb2169c6118dcf069225848a380ef28a228dc54c8a2114ba2824110803d202703349024dcf89e217dc79f81571bb2171c2e5800f0e32040c8a380bd1b9e197c80c812b28b2492c78b84972025308e04f8b8717de13c42fb8f3f02ae37642e385cb001e169c38c87090cc23c5439983471846516656e874d04fe3a6a611c15724961d5478b83770722186407681e1017a03bca288a3714120c446118cdca8a34a84a17c92f107639ea950c3a72541376627885370a72233c260858297df2e1ca31809f09e21c745c38bef06120c1c48488b31222376446853d18802183a96acdc52a0a2952470c8e127f52fbe04f84f10e3a4b542a5854717dd4d8677a8adc97df01243308309060e184484180371222020c4778207074e4ba48088add0e5e2fba96ac4f12915497e44a8582970f027c2788b871e5a44a25c3c09f170e29945348a6d0d5e4d8496a925ea7970adc10a539589e214dc4e3857aa5930b4c1384b87970e027c96484f1272a1c749e5854720694e56a368719272a055c9a18bd506e655cc75453958bfa3b24459939512214f2e9b084f10e3a57f48038309060e22cc9cac8d11aca2c4a9b0d46d0a9613c481a8e6f0bfa3cfc0818157268614e45ea95731d354b2604f92c925a94d662a392ed8cd61cca96ad46d013e2e1c27892d50e3217f497685471e7e055c9a18e9b1d520dbc14685cb07854d0e3a6929508fa492a976c09f170e4b542fe84f100921014976872f1e7e055c5ea84e7085e4d0c29d85371d3606a41468d14a5db17f438c84f125da055c5ea84e726863a6c754836f1242247c2e5935904d14d0e3a6949725294bb679f803701061cac97452d589e21c7418390350e561cbc2a3804902c2248410994991fc61a2c23f953304e141361f784db0d3a1a7c6458d9310fe111401f904d09f94b261a3854b09e21ce433590351cde17f479f810302ae14ec5ea842ea06b13c4a444b87a06a17d494a8b870ea94a4e3d49498a4e33c444915035aaf217d423e903527fa405a379c2092729027e379871f0232027c180838d18824206009859f15ba07fc67746f38de642042ff871f0232027c18093d10e3e046404f838d0de642049389293188215bc72352a187821d8a949c301293e) (ReplayFast.packedGroup 6 0x359a9b1ca7115f627fa949ca7b15f62822918ca3314d257ec5464f299e5229b210ad22b042938a60ab8e2915fd45c620b8ad0a1c315bc3aa4fb58afe0c1c2ce8add252a15e61418372842b08549c085789c5357147144b3b9f1a2882578d43301322cec31d4579813e2bc42f9857895e308541cc809f297e3ed4183937b1cde45c498590e10caa191c329804b085a52a43218155034e06740ea837326ea0ddc1c8838d252a03ac2ce857f168a1cac0998d8924624a4c57850e1842a027c7da830726f645c4985863b01320554870530b85be1bba870c09f042a3ed4183937b22e20e6410b822f03aa0dcc1bb90e1154641045105171a4a20d4c3aa4fb5a97e45c4a5f871d1f6a0d9c3458081243d085691582148217042c0e181aca48300dc01c863ea02f15f40aa803928653b1654d943515151ea673a806a8ae700444774215813e08543d484f10b3a4a542b9842b0a7e2cdc72690168ae7167427885730bf238a47264573973615cc73747a989e22bfc2be87a91c9b17ec47747a98e3a0c1c01c9428842b027c10a87a90e3217ec042815715fe45ac56e47a98f52027c10a808b1c9a194c9a7842715ba4904a928b3d0e3a0c2404247a9842a027c04580891c9a194c1ea86dd269e085c21387a915fe02147628b3d06ee4bfc870c73f15360e9c50d904185de24aa726c2151c9a405e04f8f03278d393610a87a9080a393497084c103b9393657f8215010a1ea404f8b3d208208543d484051c9a131480b4e4d842a022457f809f1c9a021408790e1167a012c3d486431d8a0ddc1c881bf01d61d3c39581331b1248c49499007a00e29b2949c69327b9438604f82150f5210149e68639202f12fc0ee4e4d95fe1b7496680849aef1954118863e95b74c2ca5442158f52027c10a85798bf215e42ce8e29247515e604f8aff2475085604f8d7715b61ea404f8aff228215e432993730e363ed459486ef1f163d1c1b6838f1d5e0852594c63b04660754870926c8af3027c8a08aff0f52139c594871b085a10147da8cd30dde405c2bc81dc99a7190ca5481d521c12b6e3d4809f0caa334c56d87170bf617e4726859d288a13947148039006611aa726caff0af650c401c8033092e11aa56dc09f15b635de56e95250e3a15cc5cdc59d252a2b74143929295b7027c66984350caa08f43d48aff22824dcc38d8fb5167a08bc205863b0d4a1bbc04390171f163d1c169951d029e0db4a6681e115b601ac1bb848724624d8c6bb8b9b16ca28a45ce89fa9aef39346bb936394be2d945365231a71e3d345194d779aee29ec51489fb074e40426bbc59316ca25dc4da89ed1aee28dc2da85b10bc248c4702885707b12d962d98b649c9b29c454893931c9a27fa8a0cb290e364d8c23e8755228215fa594c71d16521d52669c7a9013e334c2fc923b1c52167457f523b8bf6500a669c09f0caa503456e95250e3a0c1c184923a96cb2d9466954359a2e295aa06caff281950ce31f8ad90c71503632a842d167a48ea3d4c09f0be61ea4278893d0e3a3bc618488ee993f17cc77847a9813e191c2f987a9269e4f34045925f2482327a9e6c4c5098218e2920c59d252a490264fcaff0af63a2c64f534f8c76132431f525f8be64cec9b093fd15fe15ec23f95a28f53027c32385f324be4d3c9e687970f514f3632385f31d6e4f1e56e952526e715cc38e47a9a8da318c75b874d12761ea4347534f8be64c369b08eb78eaa3adc307525f813e191c92f809f0c8e17cc2ce93d0a4bf17cc57f8ef18c2210b4745863e8f7315fc77887b8a47710b401b863ea1a3160c0ab836921a21c72902c4c5235724f46274adb8cd60d1c56d5041871a4102218c08701164f0c0fe8430a21317dc04150a7a14e43462fb8084a14f32bc0424c3d861230f2826ca7114a62a24a728a169b133624545504186022fb41b6814f02ae248c67750179f1654ac2be4af194f62bc451b4d7794da29ec51b8d7714113e2e57f828901053c3e16982cd0d15239639f8a6711ca28c2578caf1141107e61a38f14813f027c07485c928a607e26ecc4f1189601841b48bd49b2b25ac4d489e115a930164b189a113b22b52477c039006a14fa388c91b1166240c46188ef208223d2074c0e9298e027c6ec81f90b8e03a43be8c050e9e167456e94fd09c6199c3a882b50e221a94a0a8d430762290a49ec5f712791c266ca837284a714e408182530e11376691580e89ba31c5438582d305f1373e2fb891a8c130ddc5c84407860e429a1cac0cd0241074e27885370a72271c92f40e981d2101c0e98395149645b454c8aa314423c3c5044395880e074c07481f90b4e363c497893510761e6c5c383950d5e1d0c1d8449d88de11b424e84e4872b537c50c92b71401074e20380e9013e13c42a581d31496505454c8aa3144251e4a47950105de08841bb8f2d107a2f5c5878623048e102c0f094b3269d074e1ca809f0a96101c07481f90b4e363c497883b03a650341a287390c122e1ea218a468c13363c49a879b125e367441d84f1170e1abc1d895a10c12346634992b48c1313c47968608970f537c50c8a4305de3e2c1eb80ef035e14ec22b81388c1313c45c38c3287632c4c50641d381d207e42d38d8f125e36741ca8407013e197cad8942d03a6350ca7d958127f628320e9c5c70bea318c737901703a208342b481d2872b))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c1c58390e28c532ccc2f9899f0b9213b43148dd31c9a39c4a8d860f0ada143c29c4e71933e2ccc31486e51ba6172472684ed0c5e49242b88dc09c9b17cc276871d0af615f493b8e710172562c01c94749ba717cc276871d0b9224f477846299666267c31485991d3217cc276871d0b9215ec2be95232b7e068c05c90e300f65462314cdd30b3218a2599c599133e1724276857d166615ec888958b0342489c5df80391c9a39bc181929e9667267c59985c909da374c3728e291c9a16642be901702aa2ca26e9c5c9247613b4583926d0b32547a599c599133e1724276857b0afa44443148b330c5e51d493a4b338b925472314c4ed0b9218a24cfd52b0b32374c599899f268e1b6c2fc84ed158656fc216807b0c71267e6e984ed15de1b6c2fc85cd0b9e267ca06842d295201ec05791f6aa57374c59984ed2a56520c9a385992b7d54ae6e986db0bf21734a7e86db0bf210b471dce3b1b49546e2f993cd2bd1374ea9a85f32a36374c599948f09da16642bd952b279a3c5aa9ac599291e374c59984ed0af64444a8b929eaa6717ec040529f89da15ec888857d253e3c2aa8dc5992a3601ec27685f30e3a374c599857d0172562c7388080aa5713b42be95172b1605248d3552389da15ec04580871e2e562aa8dc5992a355476adf8774aa37523c2768dd30af64444a8b857d166649d494fd609011201a42414dd3aba2374a7c8c4d51f21374e6e9940d253d540e3738231085a1902a06c5f32a054a7e6e9929f0b9e173493e926ca53f523c59985cd085a374c3738641042e4f8c94f94009ba716642e685cf2872374c0078015121249f4a7e85f3042949f63b28d1a9ba717342e794391666523ca0685f300f649f40418dd323ed50362e685cf287213b438e8d87015e02e4a064b33966617e436d921d29fa3c1c9a383b9013953f62e685cf013953de06e94de966716645994b53876e53dc0414b339aa616645a98b3309da18a62be8aff280a1c74314936d0ee950161838d8696a713b42e685cf28722d4c2f9871d0612361a6add43901052d4e599807b0b9e1734a1c9405291e173c2e6943909da16640418157281a374c28b4b3389da2d4c6ad8b332905356e2f9893d2a361c72599cb530b9a173c7f38b29085a50cc2f994fd2496020c599926c96a713b46ad923b16a61b443ba83b924da5474a8fc57b15fe5462a8ed26d09da49ac318808502ae160c25c84c10c8208d4988c2f70e1d2d4e5a99310aa370c2492053119ab648ec27685990afa15ec57f8155262254669e685fb01094c46594930fa61e41426adc5cd0b9e2d4c98886d10ef2356a988d585291e156c2cc85cd0b9e2ca4276851d01ae4c42a86ca8f1836294aa84c39b13e954162b684831b82019c6bd55038b9a173c86354fd8b2e100aa7dd2f323de0d544a054e983760f4a6adcd5b24d9537e1808f0d07120abc1b954d3837a27faa66c6e52b4d3dfe3bd8f7e8217055408554bf9b8a283aa4cc1bd13e9525e219849ca91f1ddc68d548d8aa207e2a44c4ed0b9a11fc6275487837e05ec0bf8518a9031b8ca58547f87362502a3ed06d1ede2502964c56715b24b22a3bc0d70a352aa62a88345155201ec39c54638a9a2fd2a2cce130bdd514e2a891d0a8870d0cac14dcb87761dac6e55431a3c60dc2976c54d25d950362768ca923ed2da632f8b689cf3193473c52098dbe4822863c42d2865239e4738996806f00e401b8083248219042fc86ee91cb03b447287771ab92396076809f11ca19343bd90c72a7e39e6368926c91cb03b404f88e50b92173473c8653287250c4a065439802210b4a1ac6e713a5503607688e5013e39e432385cd281a01fc828801500723694a134e7981da23942e6809f165239e4a18c00f281b0edca01c77725454c2e1a28986965317ec183801117d21b9c5944e79813e39e4915c5f3248139e607688e50b9a027c3bb8e79076e4a8a73cd051002a490434987a491cb03b404f923b261623949158e790021091612281bea457027c32380ed245618a4575522ba616027c076923b2456027482880150db6509a985c09f01da48ec73c800ea4770edc83348e591ca0044915c09f01da39e63728aea91cb027c92085f30f4a00540418085042b1a4c82840ed813e085416985fb0bf203b40aa81ab19a504962f987170852151c586853b0e72049402340eda456027c07682d30be648ec0ab85f90bf61c6410a8f2b1e5e1c241c6809f0ca60b4c2f9923b0c5619542fc8717042a169ca36872b0a76040c80393dd0e7e0992076c09f05a617cc2fc85fb0e321c5c10a8e790c66131c01c926d0bba055c21485350a5a1c2405e873906ee0c9c0c080ed068e239497f4e79813e0b4c2fc85fb0e32085473c808b010a055c795c3c3015139e673c80992616190273cce7924da190404182d5187939e69c682d9187a020a669c08701020c2405442d3a4560b4a4e1c4c7099618e2169c215013e270ca5f8e79060e4dec737857505a6021c0d58e970dde2ca48dd8cd29cf352fc10a8e7909e23caa73cd4bf1386020473c53c79d8a299a9b9c52514ed39e604f871d297e0854920946d0bba1cac81a42d380220a241ba8af105be194c21689d2815302a41ba42cf85a60b3c31d4d6785aa0b6431d49c3842a027c0458e79098e132c31c86551ace270c38e4d678116022438d93fd0aea) (ReplayFast.packedGroup 6 0x1c72248c4910916179a683c6570462020c2fd863a8fff18a404784ed0ffe48b47d783f92a224d4428c814d08ba117c03585c9291e1c941a6936712162b1c89a8fe90eaa1d3c1bb82b5056e0ac43b48fed05c209cc10b8d0713e13fa623093629f5f173427691f7295e3c4e2418f0797621d523ffc6290b9e1ffc9fa93508fff023c8fb87e30ffd3bc6337804708d5315e03383f90ffd2f660078ae380224c3a562c71d116f17ec04147ff89da145c78991f68c5317240478c410eaa0ddc94a838f07220fe4a9891f9245a02fc392890d122a30546068313062f28a4ace89f2811f023c3ff9575291e2b8c56286290ffe009404784ed116e0c5c2cc857b0afa11f40a4815300d6080448c43178b3218a4a478ae3152e2a3c45b808914b62a8426d87ff09da315ca418a792a2e105451a8bd90d4a31bc47188e9182a2dac8fc8755087a02fc1bb831697b3023c3ff8bd8916f18a456287ff004a22dc0474e9d947231bc51e4ae3811e1ffcaba8ae29cfb17d45664e7183461dd2726c20b1fed2b8e5718ac5011e1ffc314802509da3cb427685990d0a22da6e9c1530b053516370847f167e522262bc57d085e06847494c1389da441215fc4db29ea254467f869d0c3e0afc67284130f592f66276857b277e15f2571cac50c521ffc012808f09da16642be857b116e11f40a4868502a601ac2fe875504020ddc15a82b722221c748fb851703ae039c096934d04da4772562c08f0ffe264e15288bb8b322b1245bc4ed0b323c2ca4183ff0f06318a3ffd5d1291e172431485a7011e1ffc52d8837152e29e4550921d0dc6105426d8ae3087a0f842cc84ed23f25614a57855b08fa035c07094c101051ffe2cc874f0b323cf4a4785c90c52173c2e685a7011e13b427c855f0eca2ccc3ff951707c222ec88888b7295e53642ad8721121a242c6088ac71326294c4b081e10d121c64609941c93271c844898c812b2224543ce890d18220b9c4ad899925e629dc5388dc50576136c4b08495087a17bc15484131a1922de4d289dd14aa29cc54a8505057622da45dc07b2c2522de26d8c1b0e42244c48a8c810f3a10f485485ef082206d445d47ff811e2ccc2cc85cf0b9a17242d38629291e315c23e87ff0ab6561487389930bea1d5403d818119491ffe047948f0c52169c2e485cd0b9e1d945998c5708fa1664276811117b222dc1f091110bea1d5403d861106ee07843ff8bb3144922de2cc84ed23f2035c070806b201a22da5ecc4f9145e290c5ec83e12b31315e2cc94d90ab613e42cc84ed295e47e41f0811117b2315c52c89911392293c5128a3915ca1c841bc82bb12162454afb906f17ee1e74879906901a61f243d686b1083a48ba62bc4f90b3213b4a5791f907c204443ff8bd891771e4445d84950b291ffe39089131902564448b879b12162b1c4868c1529d60b9c53b8a3d145234ec26d91a107360de43ff4bd9934a277452a8a73152a28bc521850509b60de439282bb183657dc8378913121605b46408bf7087a41a42088fe896671d943b485990b9e13b490e9541080e361c38e8e9d0d1a39f42c048d194ee34f450241d997ee38fa047c1d9011e18a4a4784ed0b32346c3bc857d0af6271c5998a5b152e2a8454e86a709b616644f489b109da29e420a8f190d2e1a5462b88e91b3a2dac3ce88ff087a25447ec83e105d24bc4a8b91f90bde2f6484a85b50222469235cc2f7040a09ca0ecc59903b10a26100927e83b3574431484ed011e15ec4e3857d1666523c0ec84ed011e15ec31486b9004a0a2446892771e2e02241dd8774994b01ac3aa82b70c210a2688882888d73023c0ec84ed0afa15ec3148aff02aa501473e936d06da4a5423c850525e62b9400886b896674e5429f8545112907660ec84ed011e15ec0458f17010e562c36c899f876e1dd20ecc08b09da023c2bd8f17010e15f4314948f23f25614ac58175015a0edc7c58eaf01ce1514097812d03b2442404186170c1e07f433a41d9876e021c045866d0e42244c58791bd0eea1a94964861f226a41340ec8693270d240e9758a9491eb06d470248d189da545c8fb85170ab6035c30785f7116f22c4acc88f4811f574404741d9952629d452b94e51435023e2cc88b703b2523c2e48629265e156c46883e1011e296c53c8a9d1542351454b408fa91e17240ec88b7265e156c46883e10c5257bc3a38a9314ea295c7d6808e91a313b4a8b91f7295e038406b91a70bee1d545d8957e8403080465248b783b23cf42e48629291e13b468d8769127a22dc1f08fe72496242400a891d1206351446848b789da47dc28b855b01ae0774a0280830aee02a20ecc59903b2173c3148dd327ee4d42144d51727c61c84af78913161e56649de41d98b32523c3148b33133e1c647268dd30bfe0a241b6837703b2100c24385c90b9a169c27684f90abe3abc7d7876527c654e439082e31226242c48b8c8117ee1e6c9b391352b22319c5d983d920de02fc83481650a32156c08880d30f9e1f343c788b703e61654a868a8c9ba718a4a4785c909da47dc05f8dd327c539362e785cd002217fa6e9d5170e4224344898c15161e42449de4b338b9e17342e483b717d220dc28292f3001e1ae4572499f8c5213b438e8361280918a64cf8629166617242cc93470bf213b4561857d2b7e068c03d8af096671b6c2fc85c92476)) (q (ReplayFast.packedGroup 6 0x5342f9842d0c7105362e485cd2a06173c1b0808f009615541a582f31b2248c46c4814d10821a4c48b939e85e706fc0be8754829b48c46c486931fd102e62e685c90b9e50e49e18361029a01ec2f991a70e3a019c18580b91a9105362e685c90b9e50e49e186e706c219dc118843104621c7445b87551762120c2c0814d072e0bcca2b44318e3210b43214361876e0d843b28b250e9d0d861db8575011e17242e685a7164a10c42518b3502ae0c2461e924b090632a4384848706ee0d8430c8b3312752cd61db8b250aea30845c54b2595ba15ac59245758e3615d459a93c298430edc79e808f0e32442420281dd0aee2cd40414b8b8e3a2c7e183808293e34eacacf91bd0d26333452c44a388620edc2e685c9094630f421682d50c81128e2e685c90b9e356a218c5cf0b9a17242519439060e19b433a8431163d128e79e808f0b92169c9e1807b252e121c251857701060c2438483770e3a27c433a8b33847a2ccc52d8a9d1542029c5354b338e422434489890b122a30547358c81161e2fdc3ce9591277a4eac56191e7166603bc2938a7312b626645278a7729e62b4c58584db002e103ca7a8eec96674d2c05e4ac394be29a45268f1914c927c62f993e306121c844858bf713e202fc05e80ef0a4e44d24f8d06f26cd1ffe60a8b9709fe0c4c513468584da085c67f42f785ee0ae2314c045212d141e738858288bf0ee43ba44498a9e455218bc04504d909ae3278c2c83931b443278640834330844e0408faba206840478629062d068613581a10026023c18b83fd07c20724a4784ed0b3215f43428e21245a49d405c80ad15de439c2a0845f089111766b3868a84d707242e681a10b9e003c371921d0b92169c0098317011e523c2cc922d04d611741fe859907c21c8c4868c150eaa01ec1bb84490a0e117c18980bf21cd141e48b879b122a1e74519850713e518b668789f488930d34224845d946a292453c8a0707362e2a224c75506ee499c0b091dd13e21e9a135c08f09da17e457780af21ce111c22e86388343072422481a109da351469641d78dc61a2a0d0d48f011e0c5c1fe84490ffe0fe41f081c909da16642be8ac302aa052404081a1004a01ac2fe875506ee0ad415b871d03ae2ccc84a834d0a3209ac2a08bc723ba1e9c31689f18e4224344858c15158e0c447f494e303e234f44f84b33804a13b42cc857d0a9e463c93c8539017e525c8378045215d2b0e27684490b3215f418b808f07f24f4c0acc06b117605623ffc08f07f20ff40e484ed0b324d1c2fc86db15864fa4578913729511126a4785c9011e072418b844907fa173c2e684ed0b322ccc3ff8d8d069a424428c845f1e161d9437192c90ea614145e3837728f93c2e905872112162b1ca6792f323de51fc57d4d8d80f60c5a3ffc599011e072422485cf0b9a17242a7874f00f61d94a4b94b1006511262e785cd0bf21b6ca5494fd134e11243ff43178b320c5a696c08908fe363268cc34d04d50c5e18b81c909da15ec23e9529062e31ac04746138cc6184a18bc5c90392023ca4784ed0b3256148fc854f166652bc23e9529017e0c5c5248a7906aa281a65cc0af1b0d0c5e3908915181a539cacc831696672ccca3641c9811e072468c862987f21664a9441c99a3218a40e484ed0b3215f47858cb909da16648fc95551e1654cc6964d19811e523c78983fd27c6023c78983fd0c5254440e4948f09da16642be90e70af6548c8c7854108be117478b9609011201940ac80131f161c84485834d04762b1ca008fe925d234645c34f8b9e2613b40e485990af63c5c31494cc9e270724047859918d539c62608dc0997357c47384c6b89da46546094823876e208a62bcf8b244918a663586289757185c0f08ba896a70ee40aa916a8c5316640e4808f15fe315c94b45979c861a9c89541c98c52165c2cc81c88b2f165c3148599011e0ff47d74597811e18a41fe8b530b2e07225a9d48f197220dc5a9948f197220dc550808f0c520ff4276906323ee153c05f9095140e3c4c184870906ee523c2e48a790b4e06f44b887df10ae232c5d54f1389da023c831854f07fa42448fb4cb98b3232e22cbc56b0b2e49ac047830129be53dc1c487090a22173c2e6801112f12d4e1db8b52997318a40e48cb89a7f17cc38e41c98b92023c27690630a9e0ff4aaa91f7017e173c2e681c9221232ee62094fa997313b4314808f07fa47dc831854f212a16042e68f130c52346c3b4808f07fa47dc27690630a9e42542e785cd127a32e40079405015132e6047862907fa47dc05f84ed20c6153c2e48cbb19721c9448a8c0d272132ee53b8a050e4a06f448a8c0d12e132e604786291a361da41fe8cb9059a0b542e484ed23ee418c2a78f85017e169ca47834d0e4a244c485891519762c3c5fb8c0d1a7e405c69390f699770ff48fb80bf09da418c2a78cbaa123478c3aa5017ab3a53ca69fca0127f627c265dc915181a243460a866304d609c40f0803b062a28a469f89f2997330f465c4629a91e4f8c93e862896a715ac93593a716a532e6276851723ee153c84a94308c53166431447ff916e32e2314c5cf0b9a2f6404787ff0c5255541fc95288c5318a42e7808f265e405c9a8845d088e020c65d93f6a02f13b404787ff0c5217248fb88ed017e1ca448a8c0d27f24e44a7392830d260d545024d2d9a5a) (q (ReplayFast.packedGroup 6 0x149420589d32786173c2e682790be61c7418294a8861723d42f742798e8e4ffa119c5f31fde1924119943327864d1207dc3b7060215d45f28157158902e605c830b01f62a7451a8aa1152e1a9c0478a6b0b4e172453c89e9136225cc21a82bb1c6a2cd45cb8ff10c0209e429388ab115e2c3c4208ad31717106c20e9169044e48644348ab72bfe408213cc601172e1a9c71a841b083a27a44d8897305762c5407f80fd15a62adc55d88e911d621ac3ce88412bfe2ca427e82791fbd2cd63538e35083610744f48973114e238c599d1ad0a4d03ee2e4830b0b4e03ec53b8a9b14662a54392890d1226242c48a8b0f158e2fdc3ce85250a4e172453b841b083a023c4b789ad13ca29a415d85a7162a2ca433f8620965310745cb91f3243203f455b8abb0396079c7ef878706c343e42f340fb8b9203ec1b08b2594ea2c7e3a38a3c95732234549436181f60c2c04782970b4e1c844868913121624545cb8b0f17ee1e745e68525224a3dd456383611526579452243618b4e2fdc2938361111b1d1c5214297852e28ea07dc5c90616169c3908913121624545878bf70f3a3dd407d894b19c628bc514912b1bda48ba306c41d19f503ee04785a70b921c8448a879d1eea245c3cd890b17ee24345cb830b01f6299c53a8a93216e1494293841d0b9229d44d4896b011e299c1a882bb0eb2157c60a87f70fe601e4a8381930b22441a07dc08f0b4e172439089150f3a3dd46068913161e39ac4868c15172e2ff41db85750abe02e421a830b0ffe180415d860d111a29cc4ad899929e62b4c58591e7164a24f407d8cdd13f62ae458f84d30bce2ca42f74ab988161c844898b0f121a2e5c1db8ab9010602cc59b80b519520ddc87b91571766198c0228db503c2058258fc41f10e621e443587912bfe06d427e90470bdd03ee390890d182a244c73589150f3a169c8f38575127a2e5c0778ab901f6134c11385e70bde1bfca7a8591079a3bb255cc3db157103ee21a82bb083e21cc43c82270f2203ec3c2488d811e1724185855f0b4e02e43ff860d0e4224345cb890b17ee169c2938525179a24543ce8f7512262c3c1b08721121a2e5c85b890b17ee169c2938525224a2f3448a879d1eea245c3cd89131cd630541db8575086a223458f84d30d56330c20b85e716531bfca7a83cd0b22396258fc721121a242c5fb8527122e1e6c48a879d158e244c7358c15172e223426986ab19861bfc1e58338911b03bc2929125179a0aec49e888d0842465c55cc0830a02055c1848ab8911b21cc43c87912a0e064c8468fde8c1b023c2d38721122a1e747ba890b17ee244c58785c912ae297c3068a648fff1fe488093650e4224543ce8f7512162fdc4898b0f121a30545cb843114ce25ac4d48a7515162a4c522881b216e0de4446906e88631a4c21847f98e4224543ce8f7512162fdc5638913161e24345cb82bb0ff229a44d6896f14ee2a6c5198a8d152a42dc7b18b670d36339490c87ac8ff34d941a88721122a1e747ba890d172e1d643fc8a6712d62a2c85b869f1ec633aa3fcc721122a1e747ba890b17ee244c587869312c629c4544860d8a4a112e2938361abc22b4a185c0b90dce0c2c1b08a9d154228d452483790d262a3c7f782170462287c1cd904086c30c2c37380b9011e17242e785cd0b4e0d843248fef0be6085c118823328660d2c39293c30106242c5638bf71f0a1c742258447015e02d419c813707365062218c74714810d861b0910086ff1d1c52343618b4e1c8448a879d1eea1b9c4d78e1f0e42245c3cd890b17ee243460a8b9705760d844b589a914ea2a2c522881b216e14941bc81eb03e63d8c6728787234241bc55d80c722e10d86390890b17ee0aec1b08657046210c21b0c9170f36244c735890d182a1a4c4b189a11482285c8f991a106fe570486a86ab19890c2e05c836106164f8a1b0c3b70aea173c2e686491652020c1848d3e8617023c37380b9086a172415d85a70e4224344858915172e30545fb879d1eea0c2c53489ad12de2a6c5198a8d26e63d8c85b869b0816183421b84a314390c2e05c830b06c1128e32b9214886f07c46fa84fb17050c2e2d385c90e42242c5fb83b70dce173c2e6830b1652020c61e82d508631904205852522690c2e04785a70b9226bc1db85750dce195c185872112162fdc4868b97226a149c292850101de102c05f843102ae0c2405e443193a64e5a185c08f135e1c844868c15076e15d427d830b158a055c384837706264d921b0c5a70b921c844858bf7076e1b9c2e785cd06c22ca40418c3d05aa190420584310a4a29d2218c52526250d8605c83b7011e02dc18585a70e4224543ce8f7512162fdc48685750cae4dd4562836102ae1c241bb90a286c3023c1db85750b92169c56281570e120ddc76987ff176602fc05e80ef0a4e26641ef8a7086170c2458f40b9811e17242d3836101720464390890b17ee56bc9d540b986c2023c2e485a70172161418585f30b0a169c047859f0b3a462c21b807b0862185c52d8aa1146a29240f08dc506f23bdc46544378be64f42218c08f0b92173c2aa85a70c961c84025890b122a245c5fb879d0f360d2c6c8924328320e6c3fc94be86174f8c179c721016e242c48a8bf70f3a179c7d682f314b210dc9b942f38d2654320a6d52114d102e60a693c90171053637385cd0b92) (ReplayFast.packedGroup 6 0x242c5fb89150f3a3dd42ba8ac70d5625bc53b8a95073610744bf46ab8062157c3ac808f0b4e172415d80090cf2487408c872112162fdc48a879d1eea15d448b879b158e244c5878e6b121a305437186ab14e6256c8f3839b06720ceca71861d061620745cf8a28903b293c4ad837906220c4c8d08dd7014642943318a708d5700c42af8759011e169c2e482bb001219e490e81190e42242c5fb89150f3a3dd42ba8ac7121a2e5c5e695e50e4224543ce85a723ce242c5fb8527121a2e5c5e689170f362b1c60a86e305760e6c19c80fd01fe005c5cf8a2e802f00c41bc908d2196005c68890268c2b157c3ac808f0b4e172415d80090cf2487408c872112162fdc48a879d1eea15d448b879b12262c3c9b9852514e60e6c30f905f16a915d64c68a43147a1494293841d1f1d113e004921d0b92023c05c81190576169c52f8a6505eb28ec118c9cd12ae0e6c394890b158e2fdc19c833b044e03f407f8e268173002405c817f8dc61de460b40b981722a84004808f14d6172490e8a490bf21b8c2d3817f10a621ec17a8a1f2972102c11842f5a43a2924371905f05e908c62fc920904624ca432b8a8f1a2e296a17ac39b21961fac51a417f97ee2b1c53c817f0a4905ce6478da481731c940b980090b9248742d3890b158e2fdc05c8a4726e605fe205817e817300242e486e3243a417c17a8a3d0b92242c5638913190217e42e6839b0672085c6d2863b0172102c5388d17149e195c2278ba105c111461bd90d485eb00244858bf70bf21b8c2d38525081638ea135ca0d2822472a0b9c1730e4105fe6488da482e700242fc86e308ba002482f86e3243a242c563808f147617242fc85cd07360ce410b8da501721fac2168657033d02e67f7842c8013023c00486d90172027c40e877b0c9a2faa05cc009017230b436c87790e1a0b4498d40fb8e8e28ea05cc0090b9e173405c86450be62bc498d40b9801255bc00480b904d603ec0b9817f297a1d1c54e8a311f02286a170ca7914523e04509417f9492288ca088bb306ee35520b9c6d905ea08c4251817304da114438741738db2248417087690e1902e62e480090b9e1734a1c93c3017203ec047819f0aea0d2c0b987471b1105ce02585c9011e15542e785cd1b2206fc0b9806702fe35222baca49148228e4a088d6e833f29ac51d8a63144e3e0450840fb876e4c6a05cc6512a05002600480fb011e239405c910081f7023c04f85cf0b9a191c2f98af1280502e607d808f0012239404f85c90b4e15d453a8a8b148a02e430a930b033d185653a8a4513c226a44b58a310c2a286caf38eff140502e654585c9011e2394522809f0b9a02e450d8615190a28c230ac2ef06f207c49618399280515d6004808f11ca10c2119c379125503ee047800911ca027c5338a3b01f6516c047809f0dce173c2e685c9046610b47c340fb8dce289c1bc945b0c8e17cc31d821704620e6c8208a1081731954a81400981f61724047800902320edc2ba80b927c61026180871d13e2498a004c5c901f602e404785a708121aac539895b13a2266452f8a7514ee53cc3908913122a39ac587879d16160c2c5278a730e4224543ce8913161e24345cb899912b6180487b8eb50412198c7598b3307c212441ed8615001202848844b339a6e13f2185d1e709b63ee44a8841306151aae05c84090c0203ec186808f0576169c3558a670e4226a44f08b3315251aae204860101f602e4186808f0576169c3558a6913ca26b454a87211667244c4858915161e2fdc3ce8b670a4e149466691e708362c1639089150f3a242c5fb8d2701fe03f455d87cb10d6034464e849107e91aae2e480fb1666169c390890b17ee24543ce8f75121a2e5c5e68913161e102405c82bb0d5632a24f8c15717c91aae390890b17ee1494293890d172e2f344898b0f13e210d439089150f3a242c5fb89131cd60c34a7091e719d6134c3558cc50dfe286417182090cc60d045824ceb8e42242c5fb852701fa03fc69391250a4a2aec3dd87cb10ea03442109197193932a6292852701fe27c4610d1e714aa3ee4208931c966703ec04785a714ca1a9c5c4841d08361c844e689571226242c5878bf7166510262e49135011e169c07d8721122a1e747ba890b17ee244c587890d172e4dd45e685250a4e44942048a9b15262a2c8f38b67158b3d8c47ac41b2109102607d808f0b921c844858bf70b4e02e49ba890d172e2f3447a8435122a1e747ba8913161e2b1454a8a8d16ce1a642048c4106fd2b1607d808f0e42242c5fb85a726ea149c292890d172e2f3448a879d1eea244c5878693151227c65b3841b2359274e5218b67235923d6390890b17ee27c207dc0b901f623d45248aa113a6023c2e48a790dce173c2e685a70be608cc2aa943914b64f0c26d871d073636fc5038c21143e012c1778ac5035e17bc88183d69843192ca814ac5860a043c099831f1b21274e9f188f5817203ec373808f0b920aec2d38721121a242c48a891718222e5c5638bf70f3a1e6c47a8a67153629d452291e70a4a149c20580ef13a64f0c1cd937f01fe0ce410b86430e3222dc2f980d5151602f47b1856b2a5201a41508a570946286c1079181221d0a865a384110542365247ac0b90dce17242e785cd11ea44d42f9823328724f0c38e8305123923d605c80fb0e42242c5fb85a70dce)))) (q (q (ReplayFast.packedGroup 6 0x486458893fa973f0c041c68b9e8ee71dcc1db8009133e0b6461e91091d5e1a94225921d06a20a8415d855f0e422434489890b122e2e5c7358b0f17ee2f348928c17195244ac67d89e5146616d42d8862118de42dc3d8861f14b21fb42918615028a1ef44f78a1c99f71c844898e6b225a2c3c895890b17ee44944868b97179a180415d8c6f16ce33ae2da8791157621bcaff8e510bbe53d47ef4ca9857627745498a95145e16d42d890b71842295430a8a191923331434b90d498431a546214c178542112c390890b17ee44944868b97179a24543ce8ac712262c3c3b983b70012267c16c8c3d22123abc352921d0576149c2928f75182e486475a9368982f1c844858ac7152a28bc90c8721122a1e748f38a93121a2e5c5e689131cd6305415d8c210c2a28643fcc78b21aa33123b9c44b076e4874150808f0576157c390890d1226242c5cb8b0f17ee2f348928c910d4a0b6475787730ff22d9c60b89e393c22a6c5458a310b6a278c55d4c178e42244c587890d172e2f344858bf7224a1fe43108c6f0c3e30542da8ca913ca305a654c721122639ac896852312162fdc892890d172e2f345638693171628b23fcc9dd15262a2434c87f899230edc642c0090ee9305e5468a3317d742dc70b47f995262a2451785b50b621a6c85b8ad48ee714843fc444b854200243b9802508961b64194c77917d60ca2225c08f0ee60a840048025089616c45358c17190a023c51d961318c6289c0f092ae990b023c5348a6b147629944ca89cd12ae299c3538c578e52244c4858b0f158e44ac8be4c17811e29ac150877314760024012844b0b62273415d89950b6a1eec3d18a6512ae14840458a630e424dd4489890b0dc63204563960b0736540469e917d2b8600fc6a08433149a01145d0936f0ee92e8624b93268ee7023c1508a6514d6002490e83b706521dcc9ba4b9f98ae208c56e4773811e487453383b7065229a4353872119f2244c5268b0f0c42267c16c8c3d2212542c30ac6632619112e22582a1011e29945358521057605fa225c2a1011e29945358009076e0ca4534921d14ce1a9c5c483b7065229a44e6895714d61c84489890b161e2fdc225460d88361832194c6d90ef21dca150c08b0a421b9c004906705b648ec2e7861505ae3754150832915422a3c72490ac958b243448b8b970f363d8c47a43298b6216d404585210dce0b6c2e783990576157c19480a1116d23d66c1881c916f16c42da8725121a242c48b8b97108a2b1c5fb879b179a44946c1821f0f622aec3d687ed02861aac19c829d1a7a20dc672429d86f60f4414e8358906f1ec43e78725121a30545cb80550b22332482580d1038e33c240ec21f1c0a1e1c1bd83d08d571c944868b97148e29047b1910c8653022c29086e705b60e6430d82bb010e22dc0418643038a50e420584351b2e204419444a386f61e1a194c721122e1e6c4858ac712262f5c4868b97005a03f407c8d83043e01e455d87bb10121e8c020833904560c6c7ef904a85431854290800920ce0b6c1cc8dd50dce48ec04583290142173c15090672476292437382d70e8e392454e42a18dce1c94486890b122a2e5c5fb879d179a14947ba840b1b4a4404392890b17ee1494205852701fe24543ce91e7122e1e6c56389131cd6243460a8b971822186c15d94010672005c3a38a8b1ec60a8452b8ceb0946134c25995f48653148483382d705b60e64373923b010e022c08788b70c862bc420585250106173c21688a7115e2184683845308ae30543cd89150e4229245508a8f143e36fc1778983140e0f5c51a81af060604e4099832903bd1856290800920ce0b5c16d8dd50dce023c0458a690b9e173453145cf8be64a922e6c693211102e63d182ef1b7500262e785cd0012004400780390172023c04f85c9889e414403f8da5121239e48e1444f8c8e17cca1940b9801217342e780b90a0a20dc2e685cf0b924bcc008800f111e21442d3844f002a1c944858bf70a4a107420d872512162b1c9ae95a528fd113e2e785cd001e00440478b230e42244c587888f10a2172497985a712162fdc29380fd0a4a107420d80ff157e2b4c48489150f3a2b1c01491e722fa250422790510bea51b43838755252a1d949ad444f883a1c844898b0f121a2e5c56240b98012173c2e6800f002201fc01c8da5121202e43a389408173173c2e6800f0022569400a85cf0b9a003c008807f0072369448480b90eca51b205cc01126820852004c0090172023c04f844f0eee46fa2bbc5f90caa4822227c08f013e17e42e785cd0b920b6c57891bb1b490bd6390890b17ee149420d8913161e2d9c29388f5160905fe17a8a5e817300240bf80090172113c35587170e3217d42fe80830abe1d6404785a70b920aec0048679243a0464390890b17ee24543ce8f750aea245c3cd8ac712262c3c735890d108a30545cb80a10c2a00c42bb8a7312b629dc53891e70736540419d890f29c6089c30e830b0d3a2074a6d83db1df115de018855f0eb2023c2d385c90576002433c921d02323dd42ba80a10dc62f3429380ef23ce2e7c82f95e50b4e53841cd80d5017a04f42bb87550d1a0ddc13a8358973f149c01895e5152a28bc1cd80ff002e243a4f8c37717651aae22780b90d5525fea978c628d5718542af8759011e169c2e482bb001219e490e81190e42) (ReplayFast.packedGroup 6 0x3044563833b01de3a4c29c842f08aa11342a4826d12c24ec24cbcb350012022c16c82bd0ee61b8c4cf802505ea26ac74c839905b60b4456289d315721c649b7847d00120094390890b158e2e7c390890b158e243460a8b97132d324e8bd95291b6e2b724cbc4f12a020cec0778e930a7210bc5928549142e58641a78a0b132e54a460bc0bf23352e7e278833b01de3a4c29c842f164a152450c8c071401274e37189d2966b002404582d9057a1dcc371899f004a0bd44d58e9905b60b443b684f1011e1c844898915161e30344e9808315721c649b7849708fa330459a8e930a6e03bc0598f3b020615f42ae8ef1078a1d3456e820506652cd652184f1004a102c217862304422834592853908e203bc081803b1f8e27d2592c54908aa09c4136834d040a2b74a944ac589e2023c0128a6514c61c8c83e890d121628446088ac7067603bc7498539085e1524226845504e209b41a6896183c2081456e89609357002416c82bd0ee609e4047899f004a0bd452f8a77147a29c4539872112260e6c4858ac7067226ac83e8a13190248d4168936f08ce293c26d8d1707de11146b7861d0076078434244679982125c5d08e9508cd2ae637193d50ee9274e043808b296126ae0458432933f002415e87730dc6419c47bc5f91925233e5128d171459208651d8a411a2e28e215ecdd505791dce16c910105b21dcc0048821004a13c4045808f119e299c5228a930e420e6c83e890b122e286c563879b06720cec10b80ef1d2614e46e0842f0a921154501846520660f5c51882e304da08240fd8d730105233e39282d90ee6208400488cf0e8e23dc52148cf92262c3c1cc877507361a9401284f1010e022c5218b0b2352102c5068e930a6e233c084812702524b2247bc91312162c3c5638b0b0676102c7a748218ee613c416c80870116002404790670dce0b6ca828dc11d2614e49e0840b0852157441091010e42244c6408431278d20862f993290e3a4d14a0792d08ee70b6413c8b2485b323dc004923b057a4874045872512262c3c16c84f11c5220843b949039ce6183a3b9c3b71d321a940458009243a13c4714923b010e187c2058e930a6e494c084866d024e04a46e492c914363f446ee42d980122e7c3b9827924760af447b8725122a1e744858ac712262c3c735890d182a0edc90e82bb12b627444cc8a75145229dca79861f21ee400c4cf82d9187a1a4c53891090c2a293c26d830b0d2a104ca7a9167208a308247bc00924760af490e827914e6022c2788e291526240c410c93d01051dce0478009173e48ec15e921d04f2022c52f8a6514ce289c53484f10e421a9c7148913161e187c2058e9301de1a9c3908913161e187c20589170f3624543ce890b158e39ac4868c15132a27344ab82bb010e494c8d4833b149a0e9420987ad184220844d542cb808a0b2a2bacd970c3a0cf2225c8f70d890d5e675860c86531844103806a854316d48e3427980120a8413c82bd8db230b41944279854200243b9802504f20bd415e910085eb021c04586e30bea3bcca5894c529da4f0c1ab42bd811e14841508773023209e4004802515721c84486890b182a2b1c15e874705ea078440d820925690bd6225808b001218641f08f171ca216142bd87170e364f0c7a3877505b60b5c0ef42bd811e1484150844b02321c844858bf7224a24345cb8bcd12262c3c73586010576271415e8a45086a1a9c5b3912b19d6274c293427988960a84290808f0ee6046415d855f0e4224344858b97158e2fdc5e6912504f2279454a8a47121e278c306852484f3023c29082a10ee6046439089170f3624543ce89131cd609e404b8093225a27142f8839b265509e62af82bb011e1484150844b0ee60024012811904f21d6433c857511ea1c844858bf7224a24345cb8bcd158e0bd42da85b100f21fcc4f1c5b1073645f400288b68f8b0fa43e242f58abe1d6415d808f0a420a8422581190cf21c844858bf7224a24345cb8bcd158e0bd247ac72112162fdc89289170f362b1c4898e6b121a2e5c4ee8a4315123d8c1cd8d3d121e0cec500821701fe03f445b85250ffe134c20884b3198a1bfc52a8a1905c601141a082708fff2f3447a8aba8aeb1c844868b97179a245c3cd89150f3a242c5fb8ac7182a005c2ba87ff0126270467989c48fff16c42da872112162fdc892890d172e2f3403c8abb0fe61ffc4f18a2c8fff1c844858ac7121a30548028cf10552409c113890e8aeb44942908f7505eb1494af28574802f27745218a2f0736243c90c8379200a2de445b80170a4909e63b991010542023c290844b0ee60464390890b17ee44944898b0f190224345cb82bb0abe52145b3827913c229145458f631c461ffc17a85b5157624345cb8bcd13c70e6c56242f5861a27844858bf7224a24345cb8bcd122a1e7415d91e705e91ffe290872112262c3c4858bf716ce44944868b97179a0aec4f187fe84f309e43b9c44b0542002490e877315422a747f8899f05b20edc61e9109173e2a5c90e8a9d0a420aec59a85b5182e287c65488e327f532a651a8a1f136225cc5cb8c15216e0bbc35393fb0f16367486a94b4982f2a7411e8615014e296a59ac3b7187a44245cf8a35243a2a7435389e9136225cc15d8e351c6e2cd48f9841d14b6305430a8a1f182e2aec9fd878b11d243547ef8fa2982f)) (q (ReplayFast.packedGroup 6 0x243460a8b9703420bcc8288a7113422a2c4b18a17145a12946c192190d5a1e2ca77833885e71c8448b879b12162b1c4868b9707320b64252869314ea428c5188d8324320e0c34e8ee51b290b661dc8be9001e509a12ec2790012023c32b926d07aa109c4b0871708ce313a05bc053077200246ea8279016e042e3728bd8816f00246ea808f016e4dd44e993e1011e00246ea80b726ea014c1dc839904f21c84489891719021e6c085926d0716267c04285fb269e18e4745840b0fb64f1c05f8cc90d265374400410b811e0e34180855504f219dc12e837324e21f6c1c8832c816f023c0298399001237549ba810b15422a3452c8a3307de35bc39280b7193a07c40f9830f122616447ee8c810bca0b5e978844482174f84179827900a60e641dc87211226242c7358c8117ee44b47bc810b20a229c4545896314a628b425287fb05423082085c08f00123754029937506ea19dc0858aff05b2161405b410b877200246ea827915c6042c1af82d70e2e4ff411792011f690d7e183808482170d7c870810a85e700246ea808f132e4dd417989d395422a3452c89a787de35bc64e81e1017e1f6a179c0091baa4f8c004899706020bcc13c8053077249b41cc8721122e1e6c1c5899f010a17ec9e6871d1f6a15bc5aa499f802613d40ab82350b0639c4320438b801225849fe80852a3e0e2c0ab859d040a48e4a6f8391868202fc1c8499785e600246ea836906eb00246ea93e3011e09e4004805307320ee4936899f037e1554390890b158e265c025834b1b220dd24cfc14f0b3e2bfca8c857e86eb0dd46c449978e42242c56383b924da0e644cb896127fa160c7388c8f0c8125862fd8960932f0ee493681570216021438b8961845e4d3a179c08f0aaa014c1dc80091baa09e433b82f306020e349ba825d06e649c43ed832d017e0d041c88aa1151a29642b6c3ef19390e461c8872127c10e4648a8c0d27221a4c9fc425d8602053c0ab81bf26f2097412f832f1b2243ea1b5c7db065a02fc1a0959d13f10bce0048dd50cee023c2aa805307720e6413c937506d20bcc38b871b09ea027408789a7045e190c20584c11f6a053c765836b037e077c12e8135072212de53c8a351702281a1c8c7211226242c6408ac7278e0dd6349936286d319ec54d42f3811e00246ea805307324dd4085857d0b06161456e859d016e0a6c241801f05a2129439082f3121a244c48b8b9719021e6c7bc82d914e227645458a531b0616d435683eb15a90b661f788f68217055c1b4810b05af4dec042410b97d2509ca10405385ae1c5c029810b0c923adca928adc8217014c16b84f50e3600243ba86a51baa023c13c856d030e05546698b5317ca0dd41b782fb039e07541bb8391021612dc18b82d8896f195c16cd13526ea0b645508a8d143a3fb451942d9a14644843908c9b121a244c4858917172e39ac5fb879b26ca449434b8693216e285c7c68cc507464352029c2d709ea1c6c38b80090eea1b943528dd504f2014c64f807b057a05546698fdb06e90af600882d880a700243ba86e505ae10b427a871b0e2e1a946ea808f04f22b8c0aa8cd31f6a2f941ba836f038a11cc24181d506ee0e44243863f021619dc088823d00a629a44f289ad12de29dc5508a8d14b228cc39083ef20de2ecc48980b726ee031c0f98c811fbe33943d08ebd15a1014e9f089af030e1c844898bfd1cd632047bc84b700a6164c15e44b7a25a2584538896314a6136c62185b1082212da4b0c77311ef1a4c52b4773a25a318468b8c43082244d216bc0090eea1b9471482d70ee624f4324922a8ee700243ba86e51c52375413c856d02aa37022b6c6e515c50b5e00487750dca38a43528dd504f20b5c49e82d902aa334a16cc5f320d62b9486380150e46136c325891320da39ac66242d7801238a413c808f15c605542be8be50b0a2b7414d82bd816e0af4534944f15190af605b801f030e26bc168872105e6242c56382bd035e178c0d688251c490b4652d83ef151d0af6390890d1226245448b8b9719021e743cd8f790be2399c26d90d5216e289213cc2790012023c04f86e715d509e613c82d914f225843718e991d9e09e416c8a7912c21b8c74c82d705a200243b98a4907360af4278808f14d6021c47b89970ada2eb429b849708fa33042a48a071de240cc6498a348adb265c00482bd05b209e453c877314920e6c4b088f7004a13c4047840b133e14e4077856d092e3304238803b1356287c0228a07037a34aa4d5ca972b96574a4cfc9970ee6002416c827914f20af45508a490736258447b80250dc63a6416b82d105b61524503868d08fa2c9450f94732ba5265e16c800904f229e43b9896111ee023c371808701162f74217855d1d26040caa448f78dc623dc74c496185b21dcc524839b00120af4550827914f213c40478a6b01162a749f18961004a2a5c35389972a0a3a4c29c840b088e15245039033146a18641048dff143d265e278808b2a0a57ca4b0c4f1010e022c04790670dce25842f982db0c864ca4a828dc1268a0d2c025853925b215724b0c4f1011610a4a828e928ee70b640048279243a29e4278808b1c520af43b98aa1243a4f823b9c93d12310bd62f9900a85b30b640458009057a1dcc371899f004a0bd44d584f11d320e6416d82d1158a265c54a8a8d0e4241f4486890b143a) (q (ReplayFast.packedGroup 6 0x242c5fb82a113ba245c3cd8ac7121a2e5c1c68301061a0d4400486a50d5a2aec42587750732360c2aa8f8d05560e1a2aaca1904120cb457d834114010dae1c6830114ca2b4ca85820906d5085602982d9011e1bd49ba8215094a1c844868b97179a242c5fb8913161e39ac9758cf908c71a9c8968ad322562c2c114860d086f1a4c67542158dea09e4004821488631dd42188add2a4a4812218caff214d0e46376845f0a090d5e02980090e4a244c587890b158e0e442188bf7013a24345cb8bcd0c0239ac13c8437094a19ec89684630aaa28bc67c8b0b22562b4c11483568aab1c944868b97122e1e6c4898e6b094a242c5fb8c15096f360c8968bcd0542308484686951c0a015c37f83d7100221bc2f18f2709f9118e8968bcd054211442c990b709fe28bc062912b157e2b4a228d12d179a0a841d18abb0d2a3e0a21bcbcd0dea1bb422f8011001e141483d888f19f21a9c585912b15a62d9c114845088631bd40478957139a29943538b0b22564fec5699219158610745088abf0142373c30a4391811e014c4d7808f0e4a242c5fb809d19462b1c4898b0f1cd624345cb827900120e442528431086e44b43498a89145a33e4585912b15a60e8c228cb15171510de353948488631c9448b879b12162b1c4898b0f043e1a4c2cb8a8887231bd410ac6ed08be08521bac75506ee463215ec16710390a5e0f08246813b00c401685291331014e02980091baa440404e8a9d00a6118a05bc7ad15a203f45ff409d80a602dc00482791baa533404e829707220e6c392890b158e243c10b85cf0d4a0dd4213872512162b1c48789170f36244c735890d172e061c15e4375830e0e2c392890b158e243c48b879b122639ac4868b97057b360c3a38374813b17cc0078011013a4904352864905790e4613c8053001253344a08187148a28f44c6894f052e1c9448b879b12162b1c4898e6b121a2e5c05b84311b060ce410b8391084e283410e85cf0d4a32421c8c72512162b1c19c890d172e245c3cd8d83030e27144c6894f17ee3054511838b211a283410e8219072234848134431830e29144c6894f122639ac2f9839907461dd43528391084e283466286e90d2e192430790d507c24dda213c5f326710e460c3898d129e244c735890d182a2e5c51190b707161fe4506438b8be6192c9b087b902923c1c6524297811e014c14b40b780a600246ea9101016e4f82085c5b10a4902de0478053001253346ea8279016e26bc0858187086226a44f08a75148a2a2c1cd8725121a244c4858917172e39ac6408ac717ee1e6c7b183391ab2360c10b835f0ee6295c1ba80450cae0d049744375873626a44b58a1b2bea3e3410e845086bf0e6c7728d210ffd042e007801112821d1c48440b7811e0024a668279016e4d942188a4506f2428c32b8725121a305448b879b12162b1c0858431148a356440d959b067201140f082e30e250b66018802d1b2e266205bcbd9030e02dc085c39b289502de4d793670e4a244c6408f79122e1e6c4868b97043e10c453a8a451d8a2a2c52b959b08223d8c17487fe80a700246ea8279011e014c1cc83b9016e51b42f98767013a4a6c252810b06be0d2c1ba838b05b229a453b8a33170228121c5c4b714d50dd602585551b2206fc2cf817b15fe043c96d435f9c8e4ff4101848c85b315541a58725121a244c4858917172e30547358ac70f360b6410f835f12d626a453a8a1b1462360c90c833916e20874a77435f8e4a245c3cd890d172e0d4410f835f12960dd4505435f8e4a245c3cd89131cd6012c1af86ad05d21bfc1eb81af1b220da626d81bd13ed0d7e39289170f36087c48a8c0d12162b1c4898c81121a30545cb804b1ef20d7c1778f8d07ae059c1c181af036a364455d941b0d2a1e1a1afc21f1426283c4a38d8324322aec8468fdf0f0e0bce1f58e5085b3255c4e6899514be299ca908a27142233143fd92190d5a1e2c12ec69515a9042e325925e816f014c1dc80091baa09e4085808f04f200246ea805307320ee405b9375086a0d4412e82d913ca26b44b78aa115362a3450e835f0e4212944868917172e1e6c34c8d8307161c844868699122a1e744858ac7182a1a6c19c8437043a224a16cc2f30012375402983b9016e0974047827907324dd41a88369061a0b6454789d91516258c50b8721121a245c5cb879b06eb360c7c686950d2e349216cd0ad061a0e641a88721121a244c48b8b971cd61e6c89682d9094a1a4c4b589a914361a746c1869f06e90da60048dd500a60ee405b825d05e60e6489a8391151e26844b18a17145a1c843fd890d1226242c60a8e6b158e1e2c662833924320da21c8d0ad05e600246ea8053077202dc12e808f07324dd489a872119362434489890b172e39ac5638bf726ca0a848928693216e428c50d95f506720e0c1b4c21d21a90bce0048dd505e60da21c5c69b06eb402469282e507a10d7e1dc8be9280d0bce9f080091baa014c1dc80b704ba09e41cc83510e42242c48b8bf70f360bcc186835f20a229c44ec89a11516285ca6e84a505421ab47c6816700f2213c34b838686bf0bcc18680091baa014c1dc80b704ba023c1cc93750e42245c3cd890d172e0d44349896b13c2286c6c18f8d1ec61a7c69242f38012375402983b9016e0974047827907324dd439089170f36242c563891317ae) (ReplayFast.packedGroup 6 0x290c54a839b15122e5c6c188451ec60a741f484fd0fe2200420b8e04853b0cec07e878d016e1fb40a1829c86af11cc4ab89cd14ca28ec1cd8729121a242c56383392b860cec11480fd02fe2adc2d8903f0fe20f84307827b94c6119c1f28a4c84c334ec1e2425da8fe2504591800f0022141400a88510052223c392890d1216245c5cb8ac717ee1e6c6c18d3d121e0cec08582a1045203f462b883706bd0856029827900120854118d40b20d60ee4118845e842b014c13c80092816085497983b900c21dd4979823182aa3a5c11880810d0630f2118cb9b2281085602982310dc21a940048279042a0d4433c87590abe1c8416c891312162c3c5fb825d077209ec282425d801209e410a83510cf21d642af877104c209ec0aa8e97010213d412e427b801e004408582a1111e18841148dac84c314140aa8e97258e020412ed2cb26865252118c00900a608c43ba85f524a21a2c9d487548463002422f8053046209e4390890d172e2f344858bf7158e245416c83510cf21d642af87750732098412e942117d2003c7b1810b111e1fcc721888b08361f1212ec47f167e4ff412e426188be0854282847f167e4b1c12ed2cb050e1a32118c2790012023c11886e127322c8c0aa8e9728da020457f93431d522e6a118c00904f2023c22f8775164611fc9d64215a68e1b6c2fc83b924a902de3d78ce50f1202dc07e915c81f7059c70d40a7855e0a4a029c053011e03ec08c80a72b4a2a820f4cd5d108d029e004827900a603ec04781190dea05142528a79152e2a744f489b112e6029c41c88a711c623f415093fb143e07a451a838d06021a9c58586bd1d6a44ac10a8ab702be02849bc935d1e222c220f4ca9d152e023c53582a1001209e437a8145094a27a44d8897303d2228c41a9003042b1a5c35e825c83d3129485b82a10d4e114410a40a7894a023c08c8a9714f22e5c0538231115622bc63d8b0f0f36232c1a8808f14d626c44b981e90d7a16d40da83a523ce1552118ca97054207a6353808f14d627a44d8897303d220f458786971e321af489587bb157621b47ef86932bfe13f2116c20906820cb20f4ca35011e29ac4f489b112e61a4c54781e9073208542c984ff188202fc56e820b0fb508569ae8339000a001c1148697207107a65f284090ade3102053cb97094a2a5c3538a79011e29ac4f489b112e6029c45588af161e210434b8b0b0d7a3ad490c8ab704f62aea053ca79011e29ac5cb90b7094a2a5c353811913d226c44b980090542448430081e9143e029c2188399042a20f47358b0f0d2e1af486a86950fb9085660a8b970d4e4d7489588eb1b3a1e6c47f84b683d308849fd8b1103d1029e50f80a70cc6296a0f4d0b70d4e2b4c19c8d9d11fe11420a2c6ed08be41aa07dc053011e09e4004821501f6299c4b589e1153655bc6168725146224345cb8c15216e56940f48261151503ee10a80fb14ee569458f40fb842a014c0a28009004a03ec13c888d0e4a2434489890b172e30545878bf7179a0274150837f2ade1d1c4e28a2303d2400c70b8a4083d356a43bc94c30e2e045c6e5876c828b09e40298215046203ec392890b17ee02743928913161e1af4392890b17ee042c150890d172e2f3448b8ac712262c3c04781e90c4244ac6e495a5172e0d442af89e5143a2aec58a8abf0fd20cec0508399028a28cc180838d1d5e2f94788822c828b42dc0a287bc83d356944f2835714660c041c689e506ae28cc392890b17ee042c150890d172e2f3448a879d158e244c58789170aea19fc33e80f9140a07a4110861d162a28743f8834107d20cb41048a8c83d303f407c87ad0f922f34311841b082a148c55b91e70f8603440f48b0486af1c944858bf702160a844868b97179a245c3cd89150f3a2b1c4898b0f182a42dc2ba867f06ae089c19b908d204d0d5e5cb8bcd0c46148c5944231ab4a2a5207dc08f14d2569407d421580a6023c10a8a6712d626a44f08a7515261c94486890b122e2e5c5638bf70f360a840858231148a0e6c62b8d3d067245f47728d8306be001441b410b883a042a118c3510e4a242c5638a930eb2157c118830b84520e8c19c423192162fdc15089e1135236b210ac053011e085458f823105b2223439089131cd61a9c896890b17ee2c3c5b3912b15a633e44868b97179a08a458a84370a4d08c64ab89cd132a299451d86a718ae01dc2d88230842b1bd4029808f04f2002410a895b13a2266452f94f314e61c84489891523522c3c6068a1316162b4c10b82290d2e0d5c252830b14520c041c6931504121f6c19680bf068227ec0de811b01ea2aec7ef8cc886171bd4a798a73011e297c39089130d2e2c3c75a91a91426243460a899913a2256c13c800920061a4c813830b14e10d5e376845f25e50c2e0478a5f0e42245c3cd89150f3a242c56389131cd626644e8895b030e06d41d28d0325e60cec17180f5032a27ec18585eb149e1614331831715fe07f4042421586ae014c10a82d9011e328c3948913161e242c5fb8915181a0dac73583910d4e31bc5b384628aab426c1eb82ed20110e460478ca30e5224344898b0f12162fdc48a8c0d06d6245c3cd8e6b172e0c341a886f504f200244ee8391054212942aa85971b061a5434b8d251c0a0f422cbc38d06020e642288be502be06ec3da815719b208249bc45558e52))))) (q (q (q (ReplayFast.packedGroup 6 0x2c2c2c28356824f046400b8009163a09843908913161e19b427882791d321a9426491bd0c423a4c29b8dc9042e049c09492e914363f4450b4261802e04642158e9301de45940bfc3991591046608c800904f2005c278821502fe0afc0128261034e3a4c29c842f088e3a94004801709e209e410a811902fe098415f81a71d2610bc1bf840b0e4a245c3cd82bd0d4a0e2c1af42bd801209e400b84f1042a098415f81191e8a2b74806823b057a05fc0d38e93085e0dfc2c281a30abe1d640478521030e55d41cc840b05360b64a378db3288d0b663928915181a506c48b879b0f3a244c587912727660d7c35886b32b2a559c3c888c50b8a179c37d80fa857b005c00484f104f2085413081a7023205fc15f8e93085e0dfc0478725122a3034a0d89170f36242c5638913161e55d42058399030e27344ca8a3b14ca29a416c8ac513f23b94358907f05c60af455d431f952a3534544426182320024047801709e23a6413c817f042a0c7c5df80ef020a0e2c391890b122a2b1c606826082e70e6c0b9431f857e046400480171d321a9413c817f09e20854205831f06fe0e2c39189170f360d7a1c5c4f128de3cb43408dd311dd0dfe082914c86bf0d7c5c4839b27650d7e5c48a42863f0afc21742d98c3e299215fc00904f2005c08c817f2aea13c410a8187011e157c9a386db0bf20e640d3819d1e8a3a4c29c858515ba167446d840b08520a6c34584011cde51bcade88ef0aba09d405080af0e4a4b444868913122e08f45cb8c810f360afc16c831f06af296457c8a8c863f1c9448b879b043e243460a94eb122632044228b970536233c1bc900506b2050c74484fc85b3208452342bf947629a4531814d149a289c67984d725e2110a08cc017001209e427882150232052627881a70346141c749411984f2005c74c8009022e1bb408c84f1042a023ca828dc11d2614e4a1e81530292102c21486330072157415f80eb0e4a4b444898c81071650043a393c6857f0c0c7374215801e15ca0bfc4f125960a1c1c78e9b02fe3ac44774119802e13c40048e29023205fe5f488ee8233002413c80171d32045c376811902aa13c46e041199a2a2d0474940539f0a157200bc08f00a6085400b81191e06014c10a8009011e005c08c82790bf24d1c83581a307321b6c524808f14d655d41e28aa108e60b840bf8a350bf229e41bc9565057e2de416c42e1863e2a3a16cc379182a0c441898b970bf227a44d889731ec6260c50f829d03e607ac1ef858519ca477c568822f192a1fc215fc83910aa243c8658217143e18ec9588642853b2e5c60a8bb709f909ee359958884bb075411a40178012014c10a801704b31b84ad34173944e42ac4fc4017802e085451e8053001205cc2fa8725121a242c60a8ac7121e085c12e802504b2318c7de8a2884bb1b6c2e74173802e29c40048053042a09e4979808f2aea29dc39089131cd6242c563825d14e600945878c81121a211451e818714be26644e8895b0736243c8ea8217086609ec5278dd708ce28a414e871702e6427214ed46f0e3613d448e81fb06a6077c2bf8275027a35841ac427b9a2e0fbc30e9377057d097651e86db0bf2243c10b86430c7610b432b82e102ff0e44a374173abda2b7200bc053001255d410a808f04f205cc35286db004a005c2fa825918c6575430781e113760f8421983fb0e4a1a3c12e890d1226061c5cb8c15161e05fc27e85850eaa1e0c1bb84f5062202040fe91dc82ff299475a8356802f014c004957502e61b6c10a817f05b2009435286790eb2157c390890d172e2f3413d890b17ee0a8448b879b158e30541cd890f043e360c1bf8a9515123d8c00b807704460d7c14e4017952a23d400b435f979a11dc34f8fa884f71c844858bf705422b1c4898b0f138a290c085912b06be390a0bfc08f0e42244c58786db0d4a255c4e689951476299430f841d18ad05ce10a805304f20024642817f02e600942198e7d0abe1d64047821500a60024aba8279077646746cf8721121a2e5c2188bcd122e1e6c4858bf7158e244c6408bd705b200941e28473030e0e6433c8d83043e09ec19c837f081110c638b9447182e3d12204c2790776061c54a8b97179a30542af829d038a088caa5801684f7290c5238a410216388c7b18e051472119c5d08a0d007655aa0b9c21500a609e42fc8173159a01ecadc417380a605fc6428279042a0eec1cc85f90e4a242c5638d690e4a245c3cd890b17ee2b1c4898e6b0bf20024aba855f02e6243c19d821701fa190c205842d0a4a195c45b8ed9043a3b941eb8a1d033f178c37f41738e4a242c56381870abe05cc392890d172e29047b18a47122e1e6c10f890b17ee02746c18bcd122632045eb840b085a14942948d170cae16c407c80fd141a381445b86ab223105fe0048053190a09e410a83bb233a0f142398187073255d40478957139a28ec0cf802508662994394890d12162b1c487833b2b8608a411380fd02fe2adc2d88b150fe20f84ade827a878b4f14a968582833f0eec0ce8d9f0bf2067c18fd5bd00f62b320cfc5f9011e28ec392890b158e582c48782170c8618ec216845308ae195c09995dd033e0c7c5778391aa5a1faa1bfc72112162fdc085890d172e2f34563835f0672315c114861d13c614921b5d41105210d7e1cd83a31b590a765cb8bcd13ba) (ReplayFast.packedGroup 6 0x15d442b882f062602fc8738f6a8aeb0de48558b3b1dfe28222b9c309280915be0f083188aab20bc6638a6c8a0f103c2098abc8993127c38b90c2822b235446f8ac7102a20d419e8249022a0c520dcc58b037112de1ed841e88f3298c2c38a7c88ef28b453e85872389115e22b804a88cf2bec694959c88c7195439a445f87a20f4c1728d6c88a3140453644378bae00242ee41ef801207ba200c5870b521002218c2e5073a445a200c90d121624545cb8bf70f3a13f44a485e707c2249a1efc1e10c09039607283df0a9a0ff45af89b7040610221efc0e500ca4b5c20083df0666080c6ba8519081313bc48843df87be10040728065030a2f6c56f871709de04fc22d8ea31221100620492d701ca019c68d917b0801102627c8bc30a864b5c1ef8a0901ca019c7ab8da70b0a45ec3ab84018e5e0cba1efd48d009604ee07283450aa249a409d43c584422cba1ddca7b1eae39821c5c89f172e3204464844525e217c21b2ca6d033a0e2c1b28a8687172a8c5108a6d1522067452e80e91e06139c1c583bb0b0a1014aa643bb913e0e4627e8a6c87173c0c2fc8e6b19023f6468b86a508161fac34586432a5a505ca37807e86cb288452e8a911546161c26d84fd1ca23e9c44f8b97154a29ec7358c8111923f6468b8ff51b8a1a942058a090b4e152c2ec85370ce21c5c97e868b03aa190a1afc357184a027a1abc35706860d1c18f435786860d1c54382e10e650c7e076825a85c328dc5048a6d136a25dc0de85871f2a51a45ce88a3172e1df42d788350f36232455190031cce3424ad542bf949628dc290837907360afa16cca09037a27b44da8977298e2a8c17082d9149634f41aa8dbf107e20ec2d885b50f3a215c73383d3157605ac768881c85c345b416cc38d18d203b2115c22b100a20243c280790b62105c29242bfa526282441d885712510af62fa95d5057a132431786f1138e535a15ec5f50d121a2c4e394250c96185c0e7893b007213cc9a242ad83b6314213cc009147d09863b28767035900d629b853b0ba2174c05a80351a2a1b8c4f542598dc21b6c21742338bea185c105820322c6126c03542318b3216b451f41e9854229ea0e9c18d2161069e00493ee833b29b48458a9082ff4f3c551415386ee4d320a4c5991c9d04a6156870c824f003c0088908811f1b9c3b640618be64d12029c721121a242c5cb8c1517ee1e0485b8f6302160a8456a402583aa1a2a010c6551abd005ea2f8cee8013023c00b809f00121ddc57587710db6009402981490041014e32385f3298500860128021011e005c04f80090eee30a46ea80530e3613d40408b3d0e9e16142ce8127288a139492b8060824f2b741c9908080c3023c00b809f00122bac36d87770ee200946ea805309ea02040108b3d26ea2394a00804b038a1c5c0ce81a707321d3c56e859f053603ac87e834902661cc431f821700c22a34a6e8233145901864878839107a20fc41d8b9717ae218442b8bcd1ec613f40d0809d1b0633941f483ef15a22bb451240538012005c3bb8771011e027c57586db1852239413c8dca804b00840478017013e002457586db0eee30a46ea8279001e113c5714021811e005c04f800915d61b6c3bb8c290ee22d0431781490e6610b42238f85011e005c472840b00121ddc3b8809f15d61b6c5a081490c5e1ccc614842d202a00842268dd528022fe401287471ad629d2012ca0313fe1a4c502402194be28ec75d80212c15005e093800900a60964029812700c2005c13c800920d629240478a6b004a3a4c08281a7140e3a641c58849146900965248129004a41ac0478a6b09e20e6c0a996132baa28d41bf9033140d054e524839b081604a454b906b2aea2a840478a6b09e22a3c0a986a50c3e23a45b58d1714b60dfc503838b2769054e52495750252102c4d58a1f011e0e6c012906b14d613c474c876d034e3d1429c858515ba16743a6842f0a92403422a8a07123208ec97481bd164a0d3417182b3060a0f5c199814590ae02fc1b24129a0d655d4550808f14d613c49a386db0bf2069c7a282e11d261614300840b08520b4452d88a91a2d014e0938017001204a40308009002e09e483581491d32045c3768aa1153a049c278808f0d262a3c2f98e6f028a3a4c29b8053249105162f981491d3213c43178dc10c224d140a98d04824f01840478a6b002e13c413c8009046205fc093893d028a074c74980ef03d211e426292952afe3cec74c8e9b02ae040c1cc8293140e537c51a833b1a5233720f4c4f12355051600b84f1127a002413c806102fe08c4047906b1c5205140aa80390b063a4c29b80539e2e0414029417f8ef207a2093c23127c504662f986450c7101860308119002e00240948dd9024d04a692693bb1d31049e0308119002e002404484f104f224f40e98e930a6e03bc0938549112a32f40bf80a8824f005c00484f1023201840e98e9304f224f40938129020602120e9c4f1099213048688e98824f10ac372934080c3046400b800904f2049c5ea806128164672093c119002e00240448279024e4934ae4412784c20464044801709e2002409395870253023c2ae81d2824f046400b81270a923c02093c0090232005c58e8261011e1c84486891312162e5c6408b0f158e4dd40938399025238947494129811e002458e84f1081613049e3831f0af6)) (q (ReplayFast.packedGroup 6 0x17d45cd8ef3252d236e6818e671d1e0f6245bce85074e0f4c1eb82a31cce136c2f78eb90be122a620a91231865224e28d84a115bd22362fc86c91f9512fe24e84bf08dd1ffe38687ff0e1514d629a81a92865222e3a28a8a90db1d045484869819613fa13bc74114b904fe13b813e909f150c1a2813b01c645da425d0a10c7d2126816904f020a4be2423c4a10666517c28a85a4906f29ec5048dbf1495208602e851890372a1c53d8f5728b22532404c9d5001227b2402c3811e6d200617784db007a06f42f888cb119a203c43f8e6b1b56110c30e89508fff138c03482f88ff71d0453e44a386fa128a3fcd0ff0d111fc61a18d2e8fd71c5c27a9241045e3e22376c7e5023d10c601e81bd0fbe20ec43f811f2322110c7fa8fd301e20f6c7b242778b0a348a09fc6ed04ee151c09f8793298e19342ec843114121f763a089fc886310c43dac7b514d910c621887cb950e1f163a18a3e886319f43a08977136a27b45108a4b14ba067401e84fd113e228c5cb8bd719021f943cd88c91fea4154218831b26aa3e423dac74114c11bb637687938efa2ef2376c6ed2616531c3c98f571ed628f451d8a3f0f2b161c6d347939eb62822376c6ed068a34ba376c55704ed1a0e1b9836d0346487a33ec3a722d917fe78d8a6e827f04fc1018ff2859f529419c413f8be6193409f85ff0efa1ccc33e82cf0a9a1a0a167d2e1085a0b3c11a934e8d0719342f9813f0efa19f43998be70bfe3b0c2ab42cf859e32c233ec5f32332046231ac1190da6113a2ffc64d0be649042f984f31cb5026e04d812084d31284035419990d221bc3d68057096653d208ac17d033206fa083c54309d61d5c3bb82690e722fbc5ca81070cfa04542ff85a10b321d3431a87190bf217ec201851b1e7652cc5a1842b0bb63bbc9f746358a8613ac38e84030a3602bc98b45ff822a09a45f787570eee150c39c81070cfa01245ca868309d6488c56f91110ee617fc373842b0806019c03480e7176a02bc2ed808705f609b431a871c8dcf13ac29d853703521b9a2ffc40300ce01a40738013042504561348543020e13ac2ff85f307fe045456f8e15040e07f403580db1e7d045677a8d74820f150c1348bef0eae1ddc08a85ff07fa19fc0838adf0dda47d2083c89509d635d43a68207040218446318f3f0e32041c9f787091e5517fe1349223184635d208ac54304d22e545f787570eee1a0c27581152446146cac293170b4235d405f9095002602ac05794b316861c7420590ff0b4e17fc9ef87b5141228dc52581bd0f1b0de48078cf2822b09a45f78543172a0f043ab87770d060fe43c68b591686102c21287930bb60efc0d281150aea4fba08ac3c116b210943bb8b4308161e4c2ed81a5077e0fe408a8575a52a15cc1b741159686169c1e08b5908161ed45a181a509d62a8c51b8a4b22da04541bc8575288e1e5442b47938b4e0f041fc87770a8613ac87387730b9602fc84a8fe70f261ed45518a37149645b41bc900f0ae91ed66c7892f1b3a1d0c5238c3314851e4e81a9295263e1c241e1478d8a8609a45ca8bef0f1a439c2cc90c1035247d23c6c26917de150c5ca83c10eae1a0c3c687930b462b7c5da91e30b461d523c9c3c107f21e3495f90ff1f8622543bb806b0f6a2ed408380b5001e1e4c3a6870907791ed644a80ef07821ddc2a184eb1e7e039c28c874d269215e43898e7b107624bc3da92a08f2703bc3bb80b522d63d6c389478d81de1ddc2a184eb0b4e06a48fa81090bb61464045874d07862cdc389942f1b1d1c4e5518a37149645b469d8c010ae90f062a187130d0109a63ab86830cc219ac32a8269266a1ddc2a184eb0f1a35d456f867f01c2035c077806b1e7e1e4c1e092fe8f27101c78343c19cf60f0441e883b161e24bc95085a7257e102c30f938a8f1b1ddc2a184eb0f1a14ec29b80ef020604142d3879328a24bfa3e1d25d06751e4e3c987bd80f656123c9c5db09861e4a3c6c0690eee150c27589c7226e18ccac2878d25fe1ee639f8741150115e618385788f6f3d6c3c147b58e8608c23c9c4eb0f1b4d2479f47839ed2292a134c6550eae1cb433587770d06150c275878324461a04ac28d750e9a510ca5b871904d22d0c29d8f33138e1a249f742698f06488c6ba86550a8619ac34087570e5a1d34a5b8719040a13ac0248f2128861ddc3418cbd010e08ec1348fe327dd1e0e32a866b0cc21c4e389867e8ee7439c2cc909e8cff150c275867e8eaf150c27592ed1f9a1cdca2986610caa0d0c340867f0e27150c27586e70ddb02240d4842f257d1b9e8fa85190d57168420146838cce1df47e6468189d6146c98b80ab0cff45245a1467da3fa2dd471580ab020e439c2ed8f530996094497146338aa213bca3b45d78bae326455246158d3a2c0a2ebc435033a29b45488d930bae18cc0f886148c672a4453688d9168d18565108501019a56d450445d7886a06745488aa311b229b443f84db088a2d1c0f881f3105e364c4f6897709fa16147ef87550f420ddc663803e8b9f2fe427e45b598f638fa2cbc94d150d15fe3c98a98870321ec5fb894c822b1c7496b8a3714960ff454883e1086a13e42a6857f0cd6194c5108a9903e2088430287b7022a37a446f8041107220d43d0833d06220c543e580a30702034a2bfc54d0e3a4b5c51b8a4b0e661df48b68aa306f2) (q (ReplayFast.packedGroup 6 0x17e4a5447078e7e049a2e4c03720d61c944858ac70f4a1d7401b83390e7e049c00780110e8222b43988bf7171a00e403f8d6522761724616850511be1874383852511de4bca3d2c731006e378c83547318022003c2d385b30b5a4bcc45684f104291c462c38b9c8c7b17cc31f45c98ca218f22b3c0370e4a41aa0eecb0f0dee31ba0acc41524b503ae6228624806f077457281590022003c01c803301d600dc24e40eb8ace00de01b800913ae004400781dd15ca153448d85870aa647bc075891d25e5159e008800f03ba2b9432f88c30cd641b401b80eb086e056400a87770ee20e642b3874f196614246ba875118e20ddc17783d120f63f2442a4567807200cc4bc88a108d100de07584372076003c008815903ba2b942b38653006d159e008800f0e821cfc3a188ad024e22c44c9809e83bb03ac9798011001e056400a81dd0a0a159c454903a8acf00440078159002a077428284db01d64bcc00489d70b52253463d88cb1732179a0eec56703ba40ea2b3c011001e00e42e4444f80fe369448441dd8022003c0ee891b0e7e1e943a08d871f4222b20eec011001e056400a8039089e230c26d80eb25e613e47d388ad001203b442e40eb8022003c0ac8015007201fc48880eb0a8e152c398856703ba113c32a88c30e221a4c47381270602369442ed1b31161077607585670022003c0ac80150a8e2b9426d89111236027c4eb858703ba22cc33088c30fff0fbc3a9c4fd0d3e18d634e838a8acf03ac2a591ef0a8e2b94008800f1222246c0ac80150c6a141404f89d70b0e159c400906c8acf0044007873102b200cc2b3473181d600440078159002a151c57284db0a9647bc488891b0e621cbc0de8635013e07744eb88b30b0e357c2f8907b1196364c7ca4635801e00440ac803900fe00dc22786410db62b8a0eec0eb0a9647bc2a38ae50022003c488891b02b20054282809f16b620020c1c8a3106a05d66298cc681d703ac0ba817d8eee1cda075c1750eee004400780391a2a14f479f84f113ae244448d85870b4e03ac8e8834323de471483d40eb8022003c01c8d150a7a056400a8f3f09e2275c488891b0b0e169c38d803320da0bbc0ee907b069203ac09981af10ba05f2075c0eb03064c120bec1af037e484467983d702fa45d445841dd8022003c0ac801505de00e468a853d1e7e13c44eb89111236161c2d38de723de06f42f588d30f364adc1ec839928fe0ddc5f28df90ea505d6008800f20763cfc278923e82b300440078159122224f20acc011001e00e401987ff15ca199421b86350a9a11b41fc81dd115a1664276800f197e14640ba815883bb18d43ff8ae52576077231ad2f30022003c3ff8ae5123618d42a991ef00be40ec00489d7124f161c48e46358022003c01c80330ffe2b943328b0d0c6a027c7088926927b1ffc57286650022003c01c8d1500fe2d442a3809f0a7a38442ed47ff927a40ec3ff877d1a3648fa49ec7ff086a00440078e790ef6244428292f3082a1d4495c837720f624f4461894723de514c8368d3303e22d324a3c4351a1603e445588af161e2104ad68df7067524f63bd92b90cb2384439a874f0aa235d42d093af069124762d48da68fff24f4008800f123a230c3ff864d0a0a199c836891b07de20b497984152b9a22c48b0879320f524f63ff864d013e249e0ee89d68fff1df43ff8927207624f441692f2927b10d429095b50aae1cca493d23f0022003c01c8009013e03b47f293ee8fff0044007891d1186246c83687ff115a002404f80ed027e22c461b907a8fff0044007891d118641b448d83ef086a1ffc2c386a509fa22645a58741207639e4a9e491d886a004400780390c6a027c4eb877d0e8a1d3c0938cb521dd24663268fe49223150c2758f3e92131a4c09341dd8e8240ea073c3fd0072020404280830066039c32d8e5708da11ac38b854d0a82153c270906b25e647bc48481dd0a3924262c285991c5a275a073c085010602041fe890925e6039c2c285990b42275c4bc85a90a9a153c83581b39b6247ba073c1b30e2e0ff448490630a3a153c07381dd8eaa54a48f140e7817e0204042808300ce32ec07341b3810a020404183fd0366077403380690f522d7430b86630cbe1414836820d20d63104a5188b083bb06cc042808101060ff448492f3002a00e4447803310a213944bc846b0a9a153c324866320d647bc28281ef20da275c24087291226242c5878bf7129202342dd841b01e603dc4f78ad3024e185c0ee95ce83670214040808307fa24249798015111e214401485850b3235d42d089d70536183c7c289790b52197c30b85050a9e41ac0f0820b23de41ec64c872911962434489890b0bd606e42f38c15161e2fdc0d984d91566252486a8ce50836580a484d0ed0a8216844bc48f588ea1592477c4f111dd1c1e21b8009001e004401c8707274a03b495347078022003c461800920760e9c2d3906b11ea246c392890b171a4a9c3b18d65001240ec2d387250e7e049c4868b971ec60e9c48a879d23ce245c3cd8c150022003c44788510e0e310483d908d1fa923d6008800f20d610dc004903b074e157c44788510b4e13e447a85450e4a47bc48a8917037a36c43ce879b07ae0f4c84d816f0b2a0a8c83848f5886e13c400780110072345429d48df801240ec1d383c30e7e4a9c3b181270d4a) (ReplayFast.packedGroup 6 0x527c2fc8c4114022a645328a7f0b0a06f42d68ca08f4b01a42d28c408f2b1c1c00b801306020e34665806900ca1694a9443bf8c7a005c2798707177a1ddc180838d1be2150c08383bf12460f0c1b9808b0166493a227c707177a1ddc227875da51e29ea398c017177a0c041c684ef01ba37c4197820b0e5e35d428c444f977a1ddc3838f57002e049c180838d089e2a1c50487310f2a29b2398c4ef01ba0cbc39785190b0a369a383c01700262ef43bb80ed0a0a2bfc925955522523f9a31ec01700260c041c68be5015a0a5466545c99b4e280a00bc0171881159e7ab844f14da2a1c3ca8a08889f017c3ee43c78e821abc541428394022a546ab8a54802f2ef43bb8301071a141493980171aea0a0c1e34017889e005a286c0090a0b1664076412786020e341a2832f01aa0cb490d88e501be049c227c1cf078f02140418081006d049e180838d024d085626d8fa6831f16146204127a53a3aba08cc5430852194c71580e79ea6127203fc587239100a67a58fe11fe9004647b8a52801f003c0088039005241b4019850500fe005407390510be652a456d86a50c922b942b389131cd63f62073c0e720760044007807f002a00e4019844f0a0901fe073903b0022003c01c80330a0a01fc014906d006e41ac0e486d115ca04644618727121a2e5c60a8779024e41ec3a792b90b0a2be448d41278ef237f2073c56712162e3407386a50e623782073c70700661d742824033806e41ac014906d006640ec394890b158e1432019c03720d61c9c4868c150022003c07388c3006e41ac014906d006641ec39381f10622244c4858bd7158e088419c83c7048d00ce608803720d61c844858ac7006600dc835802920da003c008950111620e3418087db188237bc05f85851992246a019c011001e039c461802920da00dc8358721122639ac004861b007200cc0f08923041e1814034839307c212046aa80150cde1a4c272812708d61a3457286a51fb1039e00489d7005241b401b906b0022003c073891b0e4224344898b9717ae063c110858709fe02fc10a838d0fb6078412382ef1aaa44ea10ac011001e039c48d800913ae00a401b906b0b0e39441f08745024e17d40d98617090201a410641b38bea42f20c7c00f002222c401b906b0052528c83640e7805241b401b906b0022003c394891312162c3c56395011162039c7d5812727f64a1c89d40e7801e0044014906d006e41ac394890b17ee244c58780e715ca361c00489d70ef200544a693fb00ba312c09340298022003c01c807f005241440988505006e41ac392861b036600dc8358725122a1e74008800f031e246c2e4903b00723454979805d16b224fc5e488ac8367242c56382150672089c114833b17ee172481d8011001e00244eb888f10a2486407e8ab7129104c6325863c80531e943aa8011001e04c401b906b061a06cc00a8721122e1e6c4858bf7158e243460a8601042a00cc03f837724ce426418983d107a60c4413680bf05d207ac014892923dd00a60d78011001e00dc0c7891b042a08f4447803310a200a468a8629026619b42a283390676074c30d92f301fa08aa098c03720d600440078721122e1e6c0c7891b1b0e00cc68a907b10ba0ddc45091ef0682038c122813091430854494485d8eaa1e96008800f0b9240ec00489d71e3a172481d8011001e00240c7891b0b4212042d1815b1aea275c9ef88a083670044007818f1236172481d803720d6180410a800913ae00cc03f877925721d4483d837724ce06cc6ba85a1056a09b439286510cd2524c485891720de14145728bf70f3602fc4a6892925e606448f741b38b92354c81d418f8b9240ec00489d70b0e003c008818f1162172481d80090e92275a0c7c7a5210641ec01b906b031e332405f838d27ce06ca3d2c03720d6063c2e4903b0012275c10a8011001e00e44478851005201fc3a281271b4a1e9428280150e423324812890d1216245c72880cf182a2b1c3cd83e10672423411391af20a217d4307866318362b923d2c7790d9600243b78cb71aaa0d74346418f8022003c2e4903b0012275c78e87a5006e41ac39289170f3608541e883d3031e172481d800913ae33240b281af12162b1c4868c15172e02fc008800f0072223c01988510052345403f874506720cec76c81270146044c6d291ef0a0a04c4113834120f6423442e47a5806e41ac39289170f36242c563890d172e172481d800913ae332405f8011001e085401c888f10a200a403f816b0f4a1d1419c833b024e06540518da50a0a08a4113885da09612c425a8b888f4b0ddc10a8383054641ec84183d727ce06f48f742158b9240ec3d292f3006e41ac008800f0072345439289150f3a217448d805d17922d6410a88ada3de2b942d381bd1b6231642c28d532275217601b906b0b9240eca3f83990012217439289170f3624543ce890d182a004400789d710a200a48018587115a0f241e385eb0be2169c46d8117227522b62e4903b0012275c01b906b28fe0e6442e8725121a2e5c2c384fd07c213fc60a8011001e223c0148311053a078482886170bea22863a2812690bb41ec0078be502b605e462047a58b9240ec008800f0012275c2908399006e41ac01c888f10a201fc3a281271b4a1414392891312162c3c5fb8437129216a4306920d0c411d76008800f0072)))) (q (q (ReplayFast.packedGroup 6 0x23bc25ec6cb0ea21c2c2709294894f56d4019404391ca161400b809d006601fc333823d06a2289c53095b514be27344ca89f91d76349c0de88a7115e31ec39988630fca210446585572b3a047c689921922ba17a421a80c100861e7c3f387ad0282129c2b2407f905a1ed441691d3135500ce019809d11ca005c2c284bd00fe1cec8e986e5145e28cc5128e6114511b9639d91d3068e1b944e4899112a6295452c8a51149e47ccaaf8a5313c620e446492191afa238c13d8c308dcb382c37283ef09fa22645cb8bf7119221446668a7f1afe2a52428cdc514ed1b965388a8d1cc22a2223bc85108ee1cfc0c18a8088ef0eec55141838e822a7a03fc4bd0066027447280170b0a1b949ac8911030626244a589c1145e28cc5158a25127a06f403f88cb119a234c23b87df1b3a39ac3cd86610a16338c51886211616104c3a8837707a60e9419b95771841060e0c18cd0922328144fb8dc51196364c4888af913fe19847cc46e5897a00cc04e88e5002e161437289af13e627ec50289fd0e82398436a89f70cd6239400b89f3130226e44a189fd13f6161437289d307320ee41db800f094a1d14501850b13fe27744f1cb9709fe2786629829c93bb20e44538cad26b9274e4c089b9128627ec00b89f30b0a1b943b8876f09961a9421b81872be2142c4ff8e35083a106c4e9837715e5274e81780c7053a238c55f8620935f369c8e28a288dcb28bc5008d8b14e512f6019809d11ca005c2c2865508c61ccc1a389af0aae274c4ee84bd0ede1dc43728437034a334c18384f726f512f61dc83b7001e1b944b0926f1852131c25e934104a232cc23549dd8caa1b6c67685770bf246fc0d583d493a723944d549af91ca118c1a38033013a005c2c28979135751a44d4c741133f28ac8e289fc92f330ac4bc899787720edc00749799856265a019c09d11ca29844bc80330caa118c39983470aae1d045368c2b2732265e3b892a31237174c007403391ca02744bc8a690b0a299448d8033149a298452f8d7f1c263332019c8e514c21d045368c7927321dc43b786e30065246e472891a92f316144bc491b9236299a4bcc73b26b205d60ba89f892371d1453041759b4e297a04ec8e5002e16142d3809d132a289c4e6895714c216ac2d685af0b5229b452f876d0ee24e649ac91d3105a31e43528399149a27e45348a671c6623344698e6b0f3630841c28928813b169c47280170b0a05d43b687710d4a0b7c1cc83b9001e12943728b1d0dc2246c7af8979013a265c4fe85a913f5265e39d955f1ee213f41f78a510b52293a04ec899113e228c5a58ac717ee2bf46408835128e244439d955f1ee20274ac8869d237a0cec34f8c3504f6400c755497982220334668889911462e5c0de8ac70fca1e6c4648947023618f4a0d897892374d648e9891b11462e5c3f2879b119224f44a3891119ba06f4a0d802d12f306541eb89290be2399c1519086928f2a0c49fc745153524f651989f31c66289248dc91b1312252c4e08a2f146627cc5158a251462136c2d78cdb119623343ef8d9d1cd62c2c6109055019610e4281491b99a224464fe88ef8e8a280a0bac8e5002e3d5c4778a87146e474c5048f95114620d40ba8a08921338cc55148ef91ca005c2c287411eae28ac2dc85b7074e23bc54195b5239e27f2477c3a726b229444ce89d512be136c477834713fa03340de901119b6307c1c288d307d6337a477ca510e6e382c2a587fb13fa0fbca0f48ed944a333451448e78e822a6246fc0db0101230e54c8a212a02292a459c28f24f522c627780810e2e0ff430948ad88062ac404045358a7614d429b48a18c22183c10583ff00d5223e4e1943289eb2a442d68a7c810b13d404040838a7e14e4214855c810302040428083001d217628f851d09d6156a36aca7b1e522ba445246d38daa1b4c00743218642282a3d2c7430e9229ec0048a6e862f0c5c68c479589da488c56f871d222252bc9af85808ebb2ec42014731839a08d2383d26b11d91bce0f5800312ea0c440b58f7a8067174c2e880328c7b00b4017833c8c17198c555456797ae32046d58efd0881142e2fa845b8e9e183c2508c72889f2964502873b14390efe4dc89bd13d21cec4e440d994721d2452840b3a23e2852058c741145502b69dd876f09961dc2055cd750a164aaa00bc38d06022ef43bb877d002e004c06c861b015a18f405584ef01ba0efc1978ccb00b21cb439780690a3653dc20181511eba525a055c0ad0c7a2ef406c861b0e0e005c3bb812706020e343ca90fb016202ac38480b307860224777933f0a72151c21743c7878e1d8a059c5670eb902b606c861b0e0e005c0098bbd0efa1ddc0938301071a1bcc3988047016602b43848bed089e1d542fa8c4b01620cbc396872f0786183c0449497196902b6383873101662ef4093877701b2186c7ab838d06021bcc02380170efa052c05680bb065e3104396872f0b0a169424f84a108e2312c22d92a1271224bc4998d9d0f3a4b52059c127071a0c0437980470e621c1c00b8013177a13cc38e8c4b089e052c05980ad065e1f6c620872d0e5e182c2d2849f08e2451a227c38d293e01943d240d98e0e005c5de87770602113c279871d01b217cc428ca990fbb1d0453f40d9889e0c0400b84f30e3a1c1c0098bbd0eee049c1c683bf0f2a02fc87d80d90f4a) (ReplayFast.packedGroup 6 0x6ac3b64459801e10dc36c8b38889b4af452287491501095e53985bd14fd03a63be874f0ea20614399825700d64a5415a87151e0a15342268ac3001203a47f281a684af1df40c280690b42127c6e88033113a0e5a121c77d0cb2090c39a874f0ea2061415a806b0942127c63f82571ba1090e32c877d0e2a1ccc3a7875104860614782806b08b20adc63f45358a8e194c2148ac1099614d2573c65b1ce90e7e1ce839f06f64bba572c5f51fee25fc4e9484b909618e2488c1bd12212b8e0048bc4920335fc4808fd8927328a47af85b3001228da496c92d12712b6e3bb901895af4b3427040e781ce127429b853d01124962566c9f5141a200451c4ac9ab9e4f348ad4ac5835610da561c74f1f2e1d4255ec5f704192ae65888af692870c0c4a14ab38732301a558c03b08d127ae17783c493a7211c3aa49af80121692005cbbd0e9e1d440058185046526ae3bb87710ede57c44d4c4cb086d267e6dc8da292870c1404049398bea1d443a7818500d60adc86e4935926a17d4472929509021d5426280331ff124d62fa868f2b9e24ec94a80330ea924ce32a8bee925b1d3c5a284a1036524468c98e328813292c204830d1a85102620485f50c1e18441ff820703fa036e035808101b6168c28c44098bea102465784ed061a23be2fa860f0c22573c49d8887a2b613143454851952220dc2768409051e17d4307870b22b6273a41bc40718961b3e18480808d9b1b34367800e90371ebc81e91ae8fff138469f43178cd20c5a389c30106e51c2e38b86d58d16131434744f58dba3c22270c4f3010112fe3b6876f1b0206ac00744bda52a1df45e844678aa20d14071813680c3161c54384f9146e161409284f10dea19541a18b950086297402484db08ce15f4a1490fb08164b5c19881e100c2297427c8a91033a24e421e44678b8e172c29692c9242a003a1b2c0430aad049653d801708cd00a651b84f90dea00a452e80430ca64c2c2a38429008e049425f8638805328dc27c86f5086a00a42ec86550c8e2a443498365153d00a626d843509f2282471988cb1b26203c43f8029033a13f2014ca370be600a499c8a2080530bbc0144467906e0b6616c8f5680c72a8c0218a5d1532018c53683bb813e0eec18fc587150d018e53d804314ba2a6420a8aa309b60d1c4f689b512ee154439c81f91522018cac28a871eae206c4a681b5037638d445586b30d62320455d869f09ae1e1a031ca99082a0f8421e887b17ee018c4a48a8684b7382424c8ca52221010e335804314da153439c831f146e010c536866b0a9a1ccc3be8aa3020e29ec1a38a0901f21c4c12d958521ce0fe405f909508ce0e642ba425b837a29ec07c89b512ee2a1c7ab8da31b4e229c4578c7b0b163054420879b1196457490c8f7d2a29010e335831f146e13e4021834706ae28242a380cd14f6119c07c867d227a23947ab404389f20c7c021809f01da261c12d40439d060c7c7ab8042863f0c7ca318a6c863f0d0c7418a7b09f20c7c7ab80e9130e0b6218fc343002e292c25e84f9013e3daa021c4f9063e027c5438e8314f628dc2c384e10e761df40e080ef0a4e229c4578c7b0e8a21044658a9f067617ac1e480428383154c022866b1d7e0704044949689c32a1c2c39466863f13e44c384bd28d2161c18f8a86897b261c7418017106d05d61848ad68067239400b80330eee0f740ba88e500661ddc3be80170b0a12f417084e1133e239400b8033097a1ddc3a082e185c22a1a270c5ad150627f406685ad037a26744af85b9074e40441c2838309fe228c5cb879b1192399cad544bd82ea01fc47280330eee1df42c2823d068e30242a58f15184a12f427a84e10b5a2a0c528863589b61ffa270caa314ba067457c84db11ae07cc31a44bd91ca12f45518a5d0bae232c6e244bd8e822a0c5288a7f14fa1abc26d83ef1b322f82257ca9514aa4724544417591ca00cc3bb87b480ff23940198777002e16147ab807f28d205d47ab89a880ff23940198777002e01fc1eeca2b07871d0451b407f868e00cc3bb807f0786261ca30865511ca00cc3bb8f570efa161424483dd0be61d14253c69314f9122654184778e822a8a1eec2771b8a232c6c9869309fa1cfc7db43c380fe239401987770efa161477f867908ee09de13b8a50827b0dcc1b681a3078501fe47280330eee01fc3da409d893643fa03fc8e50b0a00cc3be8777068e3d5c03f895f13aa2a0c5378a87150247cc1d3809d172e305427e83e1027a24bc4998935107631ec3ce879b0a4a465c6e291eb0bce42342549471260e108209ec347074e02745cb83c714fe19544c385f90c1e294457c8a7c813b2a0c464892d1b8a0f1c528898714fd01fe472858500661df43bb8f5700fe229c464928d0a4e17ac07781af1d7e1d0483b407f80661ddc946835111ca1614019877d0eee2e5c27e83e1216e2bb45e688631eae1d3400b874113da2a8c54f8043070601fc2b2813d116602740a087ed0f1e121c7b185a5152201942fa8ae6813b07a4709950680ff12241ee8ce5110e11d426984af1cbe35f2021c9ed136a2e5c27f8c15053a0c4454881e10cc2318a019c04311ca161400b809d006601fc33384a70b0a005c25e8a29238a27ea25ec8e5002e13844f98a2b00be28dc7088557097a17a63a28a3089c323942c28d8b13fa1d0436a87330aae)) (q (ReplayFast.packedGroup 6 0x13cc270831f26023a5c9328eb08efb553c51b47158e2a1d144fe8a511002285238aca1b1406200452b46d98e8a299a2dec7770f9515ce2e88e80863f1384959928a85bf1b84371800e82130c7c536405b82e6009c2fa831d0c8e042404f805b125a1ddc39582bd046613842798325284a3fdc49d870b0d16120437880670936021c16f815b1d2e469a192c4e10366273c1928cb51e0d0af62fa89c7228a1a22119c5370a7606a47998f410bb5016e084831d004e005c00587770e5a1cac15e805b09c2312c29b853b060a47ea084c31d0c8e009c2a184eb1f56312c3bb810924461a044db80170465042632385f50cfe02d479181db02121a3c345808716550c760b98c630782150c275873918960c740e88cb90ae6439c47743c18bea183c63195d5284a005c85d42e1a2f22a1a127cc471c6505ce33080d902e6041c04f824f2baa1132127c0d9020e090c04f8f5a82e7041c06c866117de00cc0b985f50e9e041c04f80170eee093c3dc8a86849f041c04f8741049d09de39f8a86849f041c3bb82e084874d643bb804282eb009c2328a03150228c42c38f95238a2e5c2d688c9153e17c43bb93591f5905ce3308175195e020206cc5f301b205d499d808081d31ddc4bc40d98be619845f781070a42009c0b9863f1f0e35dc59e821709c214d4aea842701b214dc29f80810c224cfc05a824f25be39bc231867d01d22e5c13b824282e7041c3308bef085217cc30881e1041205ccaea85bd0db237341e08a228db327cc67889f48b7b10a44198c0d2836305442a879d174e009c0b985bd148e27144c68a3913ea095c0de8009116e292a2dec17307830f04004844c897b16ac82543c18cfa1d0c66a4173944e28ec1bc92c102e509de3a18257947e28ec4fa8f951445090e5e18cd5149503a641c91e505c10366990938c80730c1401c884a816717e48df8ced0356277c21b4027958203a43328027097a036401380e90cce090c332804b04ee0f044cd87c70b4e193425e825715821df458280b318de1a9457587830b7a2c32059c02701d2199c1218665009609dc1e0899b097a2b044718c150166009c07486670486199402582770782266c2d487c6804f095c13b8027158203a4332866704861df45318a4d14c2284436c8a5f105a379c5368a27141e338236cc4151a6623b44744257804e03a43268a65097a199412182770cce012c1e0899b04ae1c521e0c27709d62c2212bc02701d21934532827715821994333804b0486266c12b87c684ef09dc1e0877d25710f0613b8017004e2b043ee4277804e2b0407486650c9a199c1218277078212f45268a61142229944fc83632a1600f46078ebb105a1d0480343c1804e2b0407486650c9a090c36c8a6507821f1c12b87158e2a2a6236cc02715821b643eeca610f4b1d2451d46d981d22b04333895301d2199456080d901d21934332824307822b0436c89fd0f271d244fa46d9a2fe11663d28a3c84ef009c07486650c9a199c1218a1714a62a2453189ff078245fc538402784ee20b407486d90f261f1c2d38027163a0ee422c47cb8ea22ec4561471595821f1c2d38c8308991b6613b882d15821df436c427781d219945608277158221b400b87cb10da005c33e87dd113a0fbc074864d0cce1df45748a2115321c545044ae990da005c57447dd90da227400b8ac101d21994326877d1bce3d5c3ee858715f222645fb8743294122765608243113921b612180e90cce19345608b0d11ce090c07486670c9a2b04586886d078603a433383ef04862bcc1108a0f23ca351a586ca7d142a29fc5438a2b0442283c8f24b098aa203a4121877d1bce1cdc3e385a71686395409185190a36168489b46e78a6e14ec37381a923ea146a582ca71149e284c5398a3d2a02283c95c8a288fbb29ecae38a988f8f2b0412187c7105a1f7444ec86d14f91f76074864d0f8e20b444e8a9901d2193456087dc913b227407486670c9a1f1c416866504862c1446184bd033a351a582cac101d2199c1d38af716071d0450a489d8f8e20b456083dd0efa090c07486670c9a19943e3882d113a20b456080e90cce283c50a8af38e822882507c83d161e2f5c41c8c11044234cc0f8912f0872181244eca53144a283c52a8a5d03e208848f28f7310711f1e56080e90cca227425e80d9113a12f456080e90c9a199c12187c7148229c453e8a892b4220fc476c86112991f1e44e84bd01d2193433388ed147a28a450987c714e523b644e84bd01d2193456088ed15e6290a476c0e90cce2b0444e84bd11da10546998953942a1d2450640b3945602cc51f48ed91d22184666489d81d219343328667113a297c5268a1114ca4194a5d489d8efa1d3c2c280e90cca2b0444e81110c9a199c12186f511da26444a98a53144a283c4e48a55044245841f8881b106220cc5eb8b0f174e0bac310867b13c742dc7ea481b87e207c43c59003062a278c063880d103523b607486650c9a199c12188ed2b3e22ac587904c91db1df43a7858501d2199433383ef09fa22645fb8b03199a23b48b08a12960703a41f7864d0cce28bc7468a1895e71d2453f4ae99eb62b06074864d0efa346c04f489d81d2199c1a4877d0e6e03a4332855701d2199432686670efa12f477086d9815a116436c86cb089912f63be84bd0ea11c5601e8e0e817b02f404046d98ede) (q (ReplayFast.packedGroup 6 0x38c0ac8080824f1544009830509de18ccabd923d04121284456410f81c60d142a8804b0276381c233819b024e213c087899b060a0ffc8c1937d0661049e23383450aa2381c0cd8633265a043a081c1030cfd03b6043813c811f03b453b808f1466379c0938532811f023c3bb942d011e1ddc55180e9113a154c04f958518d20fe494a408f81da29dc6048a1d061a154c0748a9520322a345e3808f11c20884175916107c207c433c8a0f14d20fc42279003019e1d444188b4f252a1d3c5eb840b093e2ac4897444f93ca25bc7ea42eb8f162abc17540ed886a03a454a811113ca26b44b78489146603b4534809f15061d5c22782210e822a8c56d8a8d11c219e48b0858707e2206c418883317ae2e9c17589e28eaf03a42448a3301da027c38aca830c5f1ddc23b4489824e1224299ca470eee53c2244c55318ed03b629080ed061a03a4244873b141e2f1a244c5530eee2a8c3a08a832b0a31a41fc8fc081db154c0748a9503f2439456d8a1d24ba2a8c9c782211b7a0f1a074c0ed01d213e42998489151903a65198345261603a42a885c90a62012c4cd462babaa01fa299c533154618ac3a08a8300fe13b441b462b8a6650b2244c53314d2172450e8551154612241bb8c69113912260f8831110622bf43a08a831d5a5612076c5331546534407684888a671ddc07480b300fd05fe2a8873681d305fc00480e922950a2608192e4848b0a2431581030a7505fe0bf85f900fd05fe0bf854b048913ce18e807e848b2a8ca4594d082ff152c2788933150605fc1a282451cba11da122ca33143a13ac53484f115062a340f8824509e629641f7858711ad13ce3bb901c848b13c4244417f89c213c438b8245020a14cc0bf864303aa1a2c4a3417fa5be4bec0bf4245930e13ac2a5893300961ce42788a8309e64edc09b813901be462c29e862f048a576c3ba8476848b1c6c12241ab83562bc2388c09f0a6a01fc7818577001d18c60dd85ee8bbb0e9c51b45c98aa20d1c612453589e2152c08289448a0b14d461340398e320c0c01c44e79a864fc4a0a44798a72462c099432b93ea0c2602f8a3c851317ec040426589ce3cf40448d7082b30d0c556414f83020adc195839680ff01fc00493ef004e005c472850509da023c0a785430aa21cac2a6815927421cfc9c285a70af62bfc6099413051244420a7c07f00124fbc282801711ca13b4013851721ce0f849a880bf029e055c0aa9095037e09941848107068e3094031873f153629d454988a914ae043c75f430982ea3f145458b93143509961ff929682eb28c439f8a3682b301fc00493ef11ca13b428280172a8601fc00493ef11ca13b431885050a860204276800902ae0c2457f919f1e5e17747a280a8811f346c472407f85c2009c03f894702ea1134170877700fe023c2d380e9004e005c3a28a3114ea11e4501846502b21954399845b094e299c2a68fac82b3113400b874514620b8423c8a030eee01fc04785a7004e286c0ac8a8b03e209943888f770a9a299a23cc44d05c21ddc03f85c9004e251c3a280e914ea005c518876f0d4a405452b86e51436056423c8901151623fc2c281f1105e485a372c34708c5172622682e10eee01fc04780e9004e251c00b839907720edc3b5800f098e3e1c2e48745146229d454586e5202a295c7d68fa714ce514c50d82ef03e2314c96146e594ea280c4cf8d588b930b8403f8027128e05d60ba8a80811f1dc4614808f0772003a253ce3d0bdd116e3bb8bf082eb129c0acc7770c8e17cc22d407f85c2113401380170eee251c0ac8a930dca05d43a7807f0b0a172456d87fa8b930d2439a865f0e2905d60ac82e11526009c2268777002e28c44a38a8b165a286c0ac82e1089a1ddc3728a671502005c2e48a7523a605d2372c44d05c212f63bb8a0e82b31b9422680170e8a28ac17080270eee251c53f86a702b2285425e8b3116d229f20acca7f0eee009ca29875702b11b9622682e10e8a009c3bb8a7f128e29844ef89788b931d1422680171462009c17087770b0e16a437285c8941f4a143a74159a5da17fc53789ab14a20e640ac49df894e01fe0b9807f0e9d25e63a28a150d4e005c5158b3127f629f4471874f172e161425e8cd1203227f2170c7b905c11fee013861b013e1ee44a3897914ae286c54f82ef04421ddc3fd924692f3186c04f84bc91c3009c4a347fb8d4a1dbc3a883990f6b0ddc49545cd91fe39ac41d8edd0b9912f63a286a714a228544708fd888f3295c7ec8a1a864b13ac27887770f6a13c43bb87170e36138427984eb0dea12f423c87fb0e821d145108a99282a2a7c1778325051e50949458ff70d4a07841e247fb950e29fc377d3d71429173644f88cd09fe17c405f920e897b07142e686470c220f047458e77269e18fc377840b05761fec5518a37021228845368a8714ba25dc4da89ed05de136c771889f1062216446690b715da1e2c68184bd1b891fee32383c10f7117364bc847914d2289c5088a6303e20bbc1d392c328aa4dd41bb828f0d06173223cc9790ff616142c38479150628ac50a89b7874e07c41778d6125851fee3fd8b03016232ac3a08a5092f328dc0848a2114da06747468a9092a70a3c38548ed8e6624b4338489d8e822a0a436c217059d20b61cc87708fbb1ddca5647cb874e4b0a3e3ca6d150e1c44504478389e2) (ReplayFast.packedGroup 6 0x17362c693d714851326264858d804e291a264c4c914720bfc51d809f147e161c521821b0dea136c1d78a3d0b1a095c27e817f0a960f84506804b10a2088417785f50b9a551c37f458d85fe28ec04f8a3f14723d6c52586f50b0e227c5cb8e6b119238cc6e289f50b4e05fc57586a50dd1132651c82ff1476027c51f8a430992292c0138a470b1a0ebc51e87771bcd04de27f80bf026d0ebe2c38e62826f0d141d78137035e03bc90185f08b1b009c52382ff1476027c51f85870436290c024891f1599132617f809f1eb10ec61fe84e5155618640348abc85ff0bfc10d8a43004e291c1d8858d0a9a25f41fe865f00b211c423684bb09ca1324555458d941a088451c810f159a27d42c2803d22fe06f46d58a3d1026200c56f43b194860bfc5068027148e0ec49eb8a4a87631ddc17f8a0d1486009c523821b16d228e41d88a3d082a3eac52286a71bfe0e642c643b18762154410d8b691472009c17f84eb10a231e421785370a761dac2e994812ab921465218a0d148e291435392468763086c5b48a3905fe283452189f522fe28f42a1920685ff0bfc0838a3c85ff0bfc1a389f50436009c523805f037a292c0048a3f0b52129c26d8a390eee2da217fc027043619845e78a3d07621ddc525817f05fd0ec6705821a86d7384c4a6421b804e0ec43bb836b0436041c10d83b106d64bb451c817f13ea290c51e945d082a14a445588af161e210474e86a5230a1dba1b5c027141a0ec40048a3f0436290c523836b147219c43bb87331f9a154451e880513e90dae10d854d10a227d44568c77144650441b58f73101922b63bb83b090a30ec43bb821b0a9a1cdc08892b9069120ce1f086808763009c5258a43148e1abc2268a3f0436290c1d888330f4f041c195444d8e82292a10dc09f043611322dec5530a8e27d451e81bd192d086e10d809f0b79086e51d809f147e290c52087a70b0e009c5238777129e27144c68ecd258a28344fa81bd05de21446c9880f1ec613fc27e80cb01860fa456791cb0d3e086c8d7485190ae232c1eb92610bd51e9e5208a39004e291c3bb87a717f227d451d824f87de093c27e47a7804e291c51c809f147e28ec5208a4310a21e9c51e48518b0e4ee23d3ca3b004e290451c83ef02fe19c42ec87a7144508562a8873882ff20cc51f8347148e21443bb8eff23a605fc7058a39147a28ec10a8a40913b28e44a68a3c90a3292c7ad8833813e206c418c55101c20d1c03f8c690b32561487394d9029e0e5c03d82b518c609cc022911090372aa404f444d9eb6292a0d3c1a708991fee24a8f508fe307844f847eb8f5a22d42ca440597ee0a8213cc2791495099651f8265080a29242c28a41129e271434e869f1fbe1e843f84405947229041f7937714821a7434f87ea84cb161451f944b09f21bd420282648fe328e4a258a4107de1d543028377144613e404f85f91472136c0048a4b14820fbc4a789c5131a50440f886550aee066c38e89bf0cfa1a2c80886a5007e37ec64547eb947227144a784db147e1e1c3d08585289629041f784f90dea1c844898c81088a2d1c2028265144607c49cd4265aa525534033847d04c91e664a183328ee7151c5fa80470ca610a4073476b8ba2174c4a04757a522080c0ad47158b72333a383c69f0d3a1be4681816715a91b3e1778d031bbd18ce3d686148c5f17ec79d46078eee1dba04dc09b09fd166eab3960480c7009c0314035801200d22c6c02713550d7e004835e8adf13b43b9419b89e21faa070c4ed01c1037606e819a89df13b4383413f8fe204fa169c00905a50d4e36d879881bb0d4c042408181ba02020a5c14b010105460a8808081af035c04040d581aa02020abc157010102be0578080817702ec04040b5816a02020adc4ef0101028605080808027004c0ad4533941a50dc52344898a7a14ec2e985d1063d11de2c394d485e7163417944678b1a122c728430590a20c12227c0151409102632f911a87ab16b453f43b3842e190a12cd20904b10c162048a3684bf0c1c367425b8eaa18641bb856e84b3003c36e83d4827714842d4813b271d040e1d98ee50ec503a64388420811f16147274015802a29a40478a590206152c53b80e9013e2a0c2c38a950b522b84546874115461ddcaaf8a6914ee2a0c2c385a915c22a3403f8159804624b2081c0e9002a027c5418477002a03a404f808f0eee474463b88ed11c1005600a8103150601ec2a88103150613b40708009002a023c07490e700fe166406b8ec904b5049e24c8ca48207040c2a887411b0a2a8a081c5510e822a8c081877723a1040e3a08aa30abe00542a8808f14b203a454a8a1d0ce20ffc30387451536049c41f8861129a29dc27581031e7e340401a81db04b21a2a093ca950442296419e80ef0cfe29dc2d48e1881c303842cd8518802b1544ac28a83002a18bc39b401582b203a40938839182a0052093ca1d152a08845c38339097a497200ac1271466056450e8551002a146c05f8313062a57e40f081f1148e2a34507872d0c3100562a89585024e28cc31988e1002a066c849851e833716846ba9349050a1c2c24041598aa247442a895850e2904ee0048a82824f154404780e3021e049c09d851b0e36056400a413b811e043c09380e3068a15440cd871b0e6e48f45ca84a102761d3419a413b840a097c09d806a8337)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45fc51485430d021ce439b86710ef601ec1ee458d945e08844f9897d144a00f48bf8a29179e19fc32c80ef1466159e6d591c1101514d63ac85dd20fa28bc4f987410e8605d45158a230bf21c944858b8d158e1d8c57d85a7145213c49658fcb050e0e3c12f86828a1b01fc29a82d38bf21d043a18a2b00b21414169850d00b61e5229ac7590bba282c5178ab92a2514c68fa84030a35091638b824489cf1acc57a44638d262a0222ecb970b9d10c669e89fc88571d0c02c43f783c237ba1bfc3091f860dfc007432b8c460b1c30f43098ba2246a13cc2f107ad09ae2158c1c81331b4c04c864084cb033404d4257839a14ea10dc1cd0a7614dc0828289111d073638b8ab509c105fe2f385eb091e34320b4c6b10dee3a446a541278312050208cc9210d15038627f84fd15da46c2059c40b129101660bf80b30ca628e40138a4709b6191c5208059147603845258009147e3e9c51e86930fba2912070c17f0166194c51c8027148e191c5208655141a253c4e2898d0e2203841d3885711fe3f6435b86ce81c305fc059865300b228ec51c864714820fbc0b48d98816702cc4fa816902320384059802702fe049c2a3842901ce011c1288b630bf2069a093c059016627d40bf80e1004e291c0b48a391c66232c4668d93024e00243bb8257004252b4506821b2801049e0138a4713ea05a451c8e3311a61e6c4658d9300b228ec525867d0e7e4adc5228a0d00b60d0c520901b1445038605989f5004e291c0b487390e6a1ddc525867d037a0cac2a38a39009238cc46588d310761e6c95b83d7141a0b8c8f482708167009c5238059147605a40bf80b3144617645f3930b147a28e426d87771496316c9f988cb2baa364c57c8a40816702cc0bf854b0e661ddc5258933061a139c2fc8741147e14d478189410dbe1172059c027148e016451d8169147a02cc2a98a39024e136c5208fa707de28fc27e8009172e038452540b380b228ec0bf8a3d061a044439c8733068e1ddc52585b323e601fc2fc80b3039a318c85c86a50dbe2d943988efa839b10d40bf894f147a016451d81690eee292c2d98741147e01fc2fc8027148e2834177830d138a2904a0887cb11ae0e0c1f083f10f5e159c3d1859d008253fc12692571b8e202a059c739068e1ccc18680270166049e02c862a81c3232462d405981c201644fa8169020e04661328a3c81c301640238118816728e45238a3d02d205fc3bb8a4b09b616cca6585e70bf2232c466880f1cd609ac37482170d4a44cc321405982fe15440138a4700b2292c3bb8b6d14821a4c52294ad016501662a8817f0b9201649f885f9039a191c63188ef2b9e183c2cc80e1024d07360bf85c9141a009c52382ef00b2288ca0885310f9501660bf80590b924c2c0874059839a0d0c02c81198b1a27d40de8a0d02d205fc37a82ef04ca28f408c8a39007a38cc46588d30fbe203c3cd811f0f8236aa132c05f123a09e20e6c9f502d205fc697898b148e28e40e6873708c6150c5068a3d07ee09920e6c17f13ea0c2450692330a8628f40e6816907ef002448e8a3e861327d43bb817f131628e46978a4704cb292c26d817f0c36253c4c6867d00be4adc2e0843110ad0666796808082d316345cc8a4b02d212540cc420d863a3e220e6ca4b02fe17243d3416984ca28ec0bf858b02d205bc0b68a3f09da01fc2fc871d128619f4511900f07a506661328a3b033228e40e689f5041a0fdc506420d93ea1bd40bf823d008e046418441cd82fe099451d87590b92283433e82ef039a083426986b5187239b4498420d82fe099451d85c9141a0bbc4e2898d041a0f44298c37718d23d6a106c857107647943a0821d0fd507360bf8d0310ae20ec8f28e7b2432085c0778b51147906661328a3b02fe136c2e08851033217242a8876b100605fc21a86e90d5229142fc86b70d4a253c4e2898d0c662aec52087870c8e14c473b861105360d140e6820c8ed705fc1328a3b0332172450682ef11a61e6c3b5419990a2099451d85c113ea06641fbc1070611066626d8435129e27144c68a0d0dd200f435b88ad11a6221440184430c6606641fb48ad807a0bbc0de87e5102a1e6c0908c3f1a1e3ce41878d2490a3099451d85c109b6253c4e2898d120a241c3ce879b100638143b5c7590b0a19f444d45c1886a1ad42e086e911f61ad42db8dea8e231ad42db84351c1a1ba22e0c5b709b605fc2e4810713ea28f40de85c1206109962c2817f129e27144c684f90b0e16442c98a3f004e002403f8a471496159c51c84db0b7a290413288d511ba304446c879d11fa1dac51e88030c663a1435a81bd0dd21c444fa48038b72376a319cc430d6e18ca3b5c4db0b6617045f085ef0d6e06d431945bd8c8e57522b3c17f004e00245258a470ace16f49858eff1446504450682ef1ac21f2a2dec009149605fc03f85f90656141632984f10a09159e0bf865300fe17e401380091496291c3aa897f2c260ddc2b380d91dfe0caa2b3ca2303c200245258a0d05de1f2a264c9430e390bfe3239078843700f42f98bd70ace3e6c61f417f85fe28ec04f8a3f0b0e132417f809f147e05fc2de88cb18f6086c2a385cd947a16a4a0c421b85fe027c7ad8a4b0436132432f8d848b7b0bfc04f8a3f1eb6292c10d84c90cbe16f46c2417f8992086c2c686f502fe28342e68adb1495) (ReplayFast.packedGroup 6 0x38c63a918280b7027c084403d807a28dc1dd8a0914ba016c53d8a21004e2a8c0728a9105b24172072c02700fe2a8c01e8a37002e0eec504805b14ba28842fa809b01ca1d5c45086650c8e20fc461409b804e01fc5518a5d0b7a08ca01eca2114ba0eec504803d061a0bfc5369007019a06f404d810911ca027c2de807e85ff01fc1e085f514420eec5048a5d007a016c17f8885102a1c4432383491f110bfe1dd8a0914ba016c53d8a2109462a8c26d8f3705fe3fd2251ca2114ba0eec504803d00b629ec25190ef07c21102286c48b15310bfe17f8a98878328841dd8a0914ba2a440f883c08947102c20a891915310f060138aa3187e417440990db0cc90eee01383bb021e28dc510855100b6297453d8aa300fe136c17783c11532088420a84a3152217d42868617091a0f847ab8ba28a1b288417781e11276091c345880f0d4a23fc7ec44a384420b1486d8e18878301fc55183bb021e28dc510855114ba17e418281f11a86016412f871d02b60a3c34586a50d063f641bb8ef711fd0eee536805b0222297453d8a2113da25dc0138aa300fe136c1198137152206747d38a8711ca016433e9415061a0c742c285910b260eec5cb869f08a21ebc3e680d1014634ec41e883b1cd6215c5aa8fd88777297451089ed12ee26d441c885510fa23f41678d171fb208742088706863b13f444c889f172e2b1c64088c91a76345c2918dc4846708cc53642bd9532027c2cb423387762a6209bc647078104761f08ff680b7012c02d811d14da213c51b84eb0a9628840138aa300fe0bbc09b8a99057a283c1628a91063a1ef411942c5844207c47e49000857b01641bc9478826f28840138aa305de01fc4278a370a960c140f8813703cb016433e850c826f17e4275854b2915047627c807f023a0794084411d80b6288427c8a5d004e2a8c26d807f0a96012c08e8159063a191c54c809f044208cc00b81371c96230a119c31d0c8e17d401382bd064a08ca08ec4f9033a047427e41e591ca027c2519414823b009c5518a5d15221a7c27c819d144227b44bb89b5113e2e5c73588c91fb21a740b48a991d1a00a202dc11d1442009c50481bd14da297401e89ed12ee26d4551807f09b6016c548819d20ba3fd443e888510fe2e5c3f288150f3623fc34f90551f8e0484aa28dab187e4adc7ec80a3058a079425a90388e673164551411d823a016c03f411d89d6150c08e8733257e14ec0d491f511251cce08e8a211412297401e87330b42488a399c40b14ba28241f084a108822b7c44280bf0fca313208ec531023a16147a4453189d6150c95f853b035214c208eca21141213ac2a18a5d007a102c0138aa309b6110c4428c810fca2334201851b017e047407791b50a711c463888a98860b2a4432383048e2345fc53d46d38d161a3c262848086db1a9403f87f90c710b6e1b68683027a0b6c31d46d186863c52095c65f07fa2f3c09581908d530bfc27e466f8116021c21b923a8ccb00f40de84db181a2dac3ce81211fea38cc05f8d348cb329ec7ab84a68c57020419745dd94ae38cc50145d9802e10aa2e0c5fb010100460088a588b1b0ce48e6883c8a6b2a2454586a7151914361bc92c2897f242452e44a38bf2250c737448b8d921a2a22fc45f0e1215f42c084c3001d117e0aa8b0087630ff432f854d08e211b425d83b08787097c69f4349842e3e4c124431b86360aae6ba839305550c6e1a4831b17c60ed62fb808086931d5c190c51d06370ffca9442ab9aea082c3cc8d750a2a0aaa169c301188235d42cc820b13a60ccc155c299010101f6034807c82fb282c0be8a35055628bc169831b1456282c0be8a35055628bc02389f323521a941e18a270e4e242c48a8917158e2fdc3ce95011b46288c51483dd0ef2338c1a483b50a8219bc073840b06410f763b6876f076e0c221e1c6a5146a282c2c38db10b4e2c6c3ba8ab314650ed67d585f50ef21a2c49d8ff718c60ff433a431b855628bc0be8a3514160024169c5dd20f90aae169817d146a27cc1558a2901f2322404642ab85a605f451a89f3141627044a5831b14660bbc0de8c070e520e6c48a89170f3a1e6c687834905560ed40b5858b0372169c7158cc9144d0ed67688d24869327cc0de8a331382252c512893d1da2162c456431b85a60f0c3688779185652b425f81a685a705f451a8a2b05a62ee44f9800917be28da169ca2902fa28d45058a2b001228dc29a86a50bba27cc16985f91cde0c6c512904f180e28ca18dc6a51382252c4c4803d0e52244c485891717ae3204563879b23ca3b941da831b042e190c20584430882097c256848b14462aec251845e85a728ac004817482fb0d2450583dd0b8228a40be8a370a1a163451585d905a6415a2ecc349223a150c2e7cd4311ca01622c6c34907ba282c2e08a29078605f64f9858d144a00f40048f7f145628cc0de817d0a86289c2c3893d1196234c3ef880f0f36047c6d58337256d17064f9858d144a17040048f7f145628cc2d481bd09b6129a2e0c9f300be28da2c6c6530e721cd42a38a2900be16321eec3dd013e28ac5138a0b145e27cc2e08a250b0e20040138a328b8328bc1a48a0b0b9e28a42a385c08b9f0f7404f8a2b144e249c4f943dd941628bc1a483dd0a9a170639c87370cca28cc9eb858d8eee28da1eeca0b0692163451789f3144a)) (q (ReplayFast.packedGroup 6 0x1fc02d80290b9248cc1828a09020e18040de804314ba136c32c9585222215ba014c05b00fe018401e8029152219842fa86110c1e07f410383ff02b6036a014c0631532016c013807f00c200f411e860100862974084802909da5614888857b0b0253647988b3f02ad042653d84151546136c4da89ed150e3d5c09f894d1c6a06d40de88ab0d661ac467b406380b6041c01e405b804e2a8c030803d047a29b4031810900b607e4548804314ba067404dc4db0ea5016e02d8a0880c7027c32a835e80b700f404d865500b6018a04dc061007a0d5c39c406380c6009c01e86610cd629742eb88cb097d018e536802700c200f451b923317ea1b4404f819d021213f45cb88c9097d018601380610aa228240de854d14ba150c55184db00c61cbc68d865880c7026c01e807f0aee01842a68a5d1546136c2a88a09033606f432a804909f22f0c2a192e9042e03e432c833d057e20fc45d82a50f3a018a0cdc03d01361954030854d0aa201241a18e0300fe056c23b409b80c2154404d81d9146d026e0308551141206f454c854d14ba13e45e18543004e026c09fca871eae253470987328137018403f92b90e5615342a8804909f22f0c2768f2d00fe005cb098a910052292c01e8343141205841aa8d3d03c202fc41c91f718223ab2031c5a70e65018601e804300c604fc4658d930136155c536803d02e6009c0ce8aa307220424030809e8137018c09f88cb18f6364c01e8a3714ba29b42a58a7b03360af408484fd084e0672031c3650a96113c42b88cb14f62974536803d047a25dc4da89ed004e018c551807f0caa136c2fc8d7d150e2394525809b06f25294548819d1f1233cc10b91a107a2559418e82cf05da164441e92f11c0a320483a444f94f629745368d9318f6175c15e809b11ca0424354436594ba00f42ab8365119605cc2eb413f946e297409f81110a9629ec0cd8a87021235fc013844e833700f404f865500fe066c23bc5f9099104fe51b8a5d14da00f45048477013e04fc5518061097d11de084802712110d965048a6d019a06f43c68a4b004e239408484be83b32a6450484f90a8615345e18a5d03b2231c42981bd19e6292c013807f0e66169c4c98f56853353e429f41ab938606aa0f6c27503d908062fc848a83df0fd47d9842080f71c844868b9715da394485b91ae8053166403d8009007a027c32a835f11ca292c01385850cfa28245368aa3007a40cc014836480f7002401e809f0caa0d7c4728a4b00f6009c03f85f914da2a8c54885850aa6067452e84fd1132227c5638c811a2e102c436863e80f700242518a9903de166456e807b053211dc100809f0416081c38c8aa5144241f4a0a839902ae45aa0f7c00903de123401e44ef8d763722251c0090be6128c0a486450401128e004803d0be619849b0448d8cc207ba23bc61900f70f842c280090b3229b403d85f3013e3944552445fa2f60ccc05f8baf0a0501ee03d820195ba0804004848d26c2416415b82af282a055c22ec25f06e5102626985ab0bcd0eee38d8d1f09c105261dd8a4b02923daa1e0c5af08ed052657183bb14961dfc51b9415078229b40a48f6a8783292c1bc8aa509f21c944868c1519e20c4c0f080c707822a449f683fb8a163fdc3a7866319690f065258aa50e4a243460a900519e227b44da8acb08b90eee55283c115220eec54f877f17f227b44da8a0f14da1c844868b9709fe008c4f08a3687830eec54f877f154a1d3c3a8800b06ee4a5451b84a1154e3fda1ddc77f28da19e4170434983e21a7c05cc0b90f5d0bfe06b851a85d717f436942db856e060403541d189da1c740e880af21cd0b6604281570b02476c22f42c58b5a2a0a0f2c65f0bea1844307893b07f61b4a07dc65f01f6079403f82338bea318c49d860f03db221c34741e58b9e03ee2ec803c81cb17d463195cf0c1e456c1fd808b13761b4a01ec03d01ca197c03f85f50c2203ec00b8c7d046503ee5108027154600f4072865f00fe0bbc2fa861103c2183c1fd8409146e24d40f240e5804e00f40f6854d152203ec54c8a2101ca28dc551807f05de0b6447582db00b2372416286a50e2e3d0c0ad42db81ca350a16cca211522039451b80fb15322a8c0f88815237107b607d809f021229b454c80e5004e2a8c51082ef152228dc0f889ed12ee26d46a3822116620fc412382eb10261e740b440fb804e03ea0efc25f0e3903ee072807f0bf203ec38e8d43024b097c02c40fb81f6056c38d803d00fe17e407286531a86016414782db252a4f2c4e7868b07f2077c24b863724ad03ee03f85f91546039451b8a21007a194c54881f101f610a42a38c270a0a18fc42586dd0f8e085c56c91cb020a203429e8c15035606944c18e9700b103ee5368aa301ca28dc5108a9103e200f421a89ed12ee26d453d8125022250544728a871eae04248f980fb1b26203c4178aed09fa472c3c58219235d03ee8f98a2105de07c44bb89b510ae232c68185eb1afa136426981ed07060f2407d821d0b1907b651082ef13da25dc4da902f16760a741d1880d0f5a07b2092caa3146e282409288e500b20de42aa88571f6104967ab810928d1039601e80e5024a4c2c0138772824b039401e930b024903964a1803d144203945048017118619f441d8857004e4adc55140e581ca005c119cf6b00b103961a2809f09de) (q (ReplayFast.packedGroup 6 0x26f4049804d13aa01fc02789b9103631a42a88831252a439cabc80d6809f02444e8804d00be2022026c09301222744036806f009e01c4026805100c2279c03189e900b626f43a089ed0eee4bb44e4836b0251024e4e6809113a2024c03189e900c2027c49389d48127018c4f480931382005c030809f13aa273401389e501222744036806f009e01c4026805113ce016c1d78f5b04960efa049c06313d2018404f89d5139a009c4f2806d00de013c038804d00a2279c04889d100b626f404b8093019a26e41a381231afa0ebc46589c918f6433c0e0409380c627a4030809f13aa02444e689d1012e161c8f88d7c8123018403189e900b626f40488343068e27044dc8107013e08344ea409180c627a402d89bd020e018403189e900b626f44e6809f13aa024c4e4809102e62762049c06313d2016c74189bc81230fbc027805100b6025c2c3838b15f101860e8806313d201844e08017033501860488061139902460e8805b137a018c4f485c9020e26e402f89d080c302540e88093012e02444e881230bde0184469409180b626f403189e9012201c4037806d00a2024c026804f02e63a0c4998c05139226e41f780cd22861f84090409583a2016c4de806313d20254048809306860d1c4e089b9074e0f5c42b87df10762f7c4e88107072a27320e8c05b137a018c4f486550126025c4f688090eee1b946af89b9138208347e689d10246129a0a5cee70ec5045e155851d07fe45ec3cc40638e4a018c4f6814b012a024c48a89170f3a1e6c1eb83991eea169c08b41a19162418a0a5c9e5012a025c0a5872107320e9c489891513da39ac3ce86ff0d4a1dd42d38f7483371d0c4e2414b8e462fec10f413f829601aa094c5a91ee9048e2d485b31011043e64381fb02b5016e02d89e90e42244c5eb813e80b7016c08789cd013e27542c395950336232a087c10f03f22022087c1d9139201b4037804f00e20134028805b13ce009c4f2823d0246043c4dc880513a213ac40086650b0a216c0948754824707440ec89c900da01bc0278071009a014402d89e7024627441c09590824715440ec89c900da01bc0278071009a014402d89e7004e2794048809709d606848a1844307c2102c0c8853b02461cdc9eb824b8eee27b20e8c1d9139201b4037804f00e20134028805b13ce009c4f28091012626e440289d10a86074433f888501de1bb2106c091012627342c3826483b307e44f6877700120764352807f0c0e08343a88ac300d22d14346835d22bd08360fc89ed03b21a9430383990eee0254038806f00da0144026804f16d24ae43a88c0513820ddca2041d980da01bc0278071009a014402d89e7004e07644f241f980da01bc0278071009a014402d89e7004e279435781d9a48a44b20e8d143106656420d0c885102a04fa0cdc80f027f01b4037804f00e20134028805b13ce0254048956a826f3a1c1eb405b826e27a402d807e826f013c038805100de0134036805b1b2a1c8448b879b043e0e9c3a2880882530ddc9f2410981be41643d440618f360e9c10f405b80c227642fc805b0c1e0f8411e809d13d204240728c410b0a0aac72889cc81cb318c09490590c1e573c0728499284a35d4a9441298f2e31f2084c23d00b601844ec809d0a1617e463182331276002434580db8d921dfa04ec50b18c617e43bb80db046602740e880fb026d036e2fc860f18c6005cb098ac8813b318c2fc893b0d161b7c39885f90c1e18fc223820c80c304244f4806113ca0254049809d002e271406d83d727ca0e841bb81291011036e02d85f9012a024442b8859101e39ac06d4129802e271404980970eaa1d442c28777005216b41d085ed2206087a04ec05b00c2279430085f9047a27040d0880d17ae203c60a885911fe260c9f2912d138a0ddc3528fcb0eaa18e43448add0139042603089e500b617e404a80910e46244c7358bd701b744b440c824a80c3016c11e802713d201843bc89ed00c702540498723122e1e6c1d383d680c317e4364868b0e1a04a416682f880b701844f48653139219344f2804f00a201b40378071009a016c602823d012a024c03189c1034220344098bd7101e30545b5879d10b223fc8a183ef139a260c4e280db141d018e03089e90ca6272432689e5009e0144036806f00e2013402d8c05012a024403182170496204c5eb880f16d61e7442c88ff22860fbc4e6809501264ae406dc77707ae44b47ba87610051018e03089e90ca6272432689e50bf2024404b80631026203c5b588ff0886102c32186a52259018e03089e90ca6013c028806d00de01c4026805b180a0254048824b2056036c4a181e100c60cca06dc65313920ddc06d871b06020c8c4e2810922860f841f789cd0a361cac95c410986ee22143cd90de81b7194c0f080950122024c0318331068a1cb44dc80db110a1f943cd811f066e0f3a06dc9c922860fbc95c89cc80c7272403186032285018e05f8091012621f44428b970fca04844dc80e31a622732030c72112262f5c02d823d034240ac0f0806112860ccc1bb872317f64f92030c0bf2056024402d823d0342013c028806d00de01c40268c0501261c9c4868915172e303409089b901c63fac4e6405b8c8e19244e489e90bf2024404b872712262f5c640902b1fc21112021c5f923b100f64aa85ea805300f403080271546) (ReplayFast.packedGroup 6 0x294406185a70e3e014411e8aeb0d4a136c0238a7d07de29fc4af81bd1c66307c46580cb0d3a23646ce8eb500f50cd60618a7f0e3e01440b98a2b008e29f429093b91eae29443bb8ecc818729fc0b98a2b002e016438f8051008e29f40618a6f2772294476683258eee03de3a18028818729fc06188cb0e3e01440b98a2b06863a0c86b40c38e3e01440238a7d02e628ac00b80590686257c46c8d9310fe030c5378e8314a22d1c70e8d1703c202fc06584130d3a1a7c19a81f906ee0e2c48840c39b3a31ec6c9895f09fa13fc2938f6316ce0fa406180cb01ee1a7c245423384f60d120b9c0cd008e29f438f817314a238745cb88c91c6601420b9c0cd008e29f4668889911462e5c56387e5106a1e6c464895902e629bc066897115f60f2466341738e3e01444af82430e2a06f41d38e670be2166c17c4047886e011c098c7770051049649d8e00808f011c04ec0171eb5011e38f80510eb202740b98a15008e049407dd3d714fd011e0b9804701f504962f9809d02e604c450a8a2b086e1c7c0288a51064a3f6438e89070f36433409241318e3e014403f86af14fe191c119409d8bae29fc2f98647013a1a9403f8ef306d902762eb8a7f0eb23d5c537809d074e37845b2892f081620ec6478130813b175c53f8647013a01fa2ebc71f00a21bbc38f80510d5e186c3ac8f5714de017c6f089fd125e565c63d85d6886f1c7c21b46a3941e2982263d459199910de542807f004628ac0288159086e29f43a78a0f0b0a29840198a1503e22e744fe8c5305de07c442187cb14a200a480a8b2d14fd10de542807f02b229f40118a2b00a23d6c02c802906f20e6c3a78751086e16145d885f9158629fc5968a1528a64bb44fe891114a110de3a78751030a2ec41cb82b10da505667d581588117254c27040878116021c21b4319817e0c6225dc4c7246d10ce1fe846d08e212ec2194531894244dc298467f95be02fcab6867e87631a943578607005104ae10d86a2808f041c01383b10256011a253c1bb036a129a049c66301251bce331809321e11bb60718d750e9a1b42055c0ab02b51b962e88fc28dbf13ac87446d186824cca367c0810a310ae63aa82b91ae904ee09d8a76809f1514027412b82560ec2363c35f227d1aa638d810e8ccb01e441482f08cc31f34106465f97ee252232cc5f52b9e185a03ec64b00f9194e0da83ce8c9b153c28f463f94563abc51f463d8bee035231bc8b112f518ce5528cff1531185653c94c90b520024542460daaba14e22ecceb5068a187a2ebca7f0b9f333452845bd9c6627ea2cdc38529d105667cc866102b1165e3a080288a0b0a940ec407b968e0aa4282404d84b20762015c02b009a01ea1a4c04d069102e602680b882d30134015816882ff00ac026817e81c3013401580e089cf00ac02684e68b1b00ac02686328aef013401586ce873f00ac1cf456f809a18522b3c04d0de5155e02689dc8aab013401590608a0f00ac02685068aa7013401586c68aa300ac46d454d8056013445b453b809a564a291c02b009a46ba115c02b009a08aa282c04d25ed140e026860c816f00ac02680b689e700ac40e44c98056013481c429d809a00ac14e40538056013402944bf8056013462b44a78056013461044a380560134776448d80560134621448b809a166a23bc04d0056322a227c04d1fa9111e026947088830134a26442b805601345f543cf8056013470243bf805601346a543ad809a00ac8be43a1809a410a1cac02b009a390a1c8c02b009a2d821c5c04d00560eb21c0c04d1a490dae015804d159d0d96015804d15950d7e026802b22d10d5e02689da868b013455b4331809a459a191c04d1fbd0c76015804d204d0c16015804d20950be601590d4859f00ac0268f66859b00ac0269072857f00ac3c242bd80561e22152c02b15a10a26015804d15750996015804d0f750966026802b0f59092e015804d0f210926015804d0f6101e6015804d00f1087e026878e843701343d94057809a015a106c04d0f5d07e6026878683b3013467241d1809a27ba0e0c04d157d066e215802881b3273c24d82ea812f2b5c72340958cae17e412c40918a92212421482890a7501c610e8229143100c601187b8805700ac04b402f972e34e2016c6570852152410d402b80562664017802d067a20fc4309124805702544d2802b005a00c404889a100e240744c880d91302066c4ca83ef088222143f28fc6833703644c0819b130a02544d28071203a2644017802b0a8613ac60c89ad1b561994409419b81b2260404a89a500e200bc015802d004219544c48fcd2026265206cc095134a01c404889a1005e00ac016854b1bce26240cd80d91309066e32a873c81b307c46074071812a2694017802b005a009c4d680711266159c4c24071804e26b404a89a500e2267403f85f90a0a00ac0168981037a3de43768884812302544d286470be600bc015802701b226b44c28091203a18440f08f7916de0922048c091012a269432385f30a0a13ca04ac0952acd04a61da861682472d5c6d5409f8a82436204bc9b1177218f204ac8eb108218f2049cb8f040e35d2048c99d00e31ddc3a089b480df1c5c036c5f705fd018e2928a6e80c30ee41b78eb102a1016e147815080a32a0c0138a84809f0c249984019809a00640158ad4809b018403189e900b6)))) (q (q (ReplayFast.packedGroup 6 0x71c0108a850a421c9451f83790dea24344858917182a2b1c3cd8cf1062646841cd890f1a7642341e890ab047e0034051822b82020bc441387d8838f00845428379061a0e6c4af8a6f0e4a57dc486890b122e30545638bf70f3633c4189890f07a207848348217038e08fc00682e3142a08ac18b85ce8a8f00847b64543892613f2298c0ff0676065c6cd451391ea1d2a25cc50126ee0342257c3070ce50b6e84a82db06e511de2d38f5724d631aa22dc15b0a2e14641fc88df00d50b660ad86ce8253166412f82d8822f1d5c08b8513025111063568288886f3404275868b0d12076c4e380b50a7d103e12b8da480df153c03741ab8c8a06aa12ac2552b510f961ea8a4900121d2454243d5a502354a1e3c3b9076e003c36b8b1d09861a341ae8750876315cc6c0800f061225b21c5c38d1aa9074e48b879b12162b1c1d281d307a50db637c84e7031b0f440c683d8868f243460a8313122e1e6c4858ac7211a0cec494820d014642fa19ac0f506bd05ce2f283d902de154205cc111066a2a2454a800914fe259c53283470b0e05cc2578777086a1cec50c92c505de02e446584090d3e05fc3a8807107461ed21a3ca650eee044419a8a89152a379c8e9854b1432361433884350172215c177877700121a4c549875115860ddc5d883d107ba20b41a1c6e3061102e65178a19151207c44b3880f105e1a743c5900301710cd6004877702b201fa192c0791051096e28e80bf04b50bf651880cd140508e69e6842c846f08dc11c82dd25990bae36d8e4882c702940b1814083cb00240f2424f8eee165a0e1c587049d05ee0bd81c280a3165c02842d582a20dba162c69d03f109c6125889684df0a240778d1303f109762fc86db0c76095e345825185aa0972083c8e911d6218440a879b124a340c08342438d3e2e5c34e88c902d108561818d1e84230e8c12c41dd8bc60f620e6c5bd149d06a606380cf0a09066e25c931082e729cc2d985a90052002401041378e42242c5fb8913161e2d9c4868c11186a320433c8415199a3904637832b032a04dc12588f90d8a05cc21e83e50a7505ce39081dd122504de09b82c482bb0ffc9a641378d5e0f52098c5a305fe03ee2d08d750b324a540ae857880df0ff40378e5681ef16846ba8599050a0baa073d3090e4503660f88ba880f709bc159827080bf059c2b7404789ce3312010c04714fa009c5418463004e2a0c0108a1505de01443bb804714fa017c95c8a0f0ea228ac02c83772215017e02887770ea20ddc0138a830042285417780510eee2b0c5a2835314fe017c5158017126e016202fc04714fa01443bb8ac3168a0d4c53f8377004e2a0c0108a1503e20bbc1e292c307320ec2028c0290042285438f805f14c2014407d8f5b002e009c03f8a0f0042011c03d8d750e9a0a1c4b280d905fa084415c40c38d6a0a2202fc02900be161403d409d84b215ba03dc71f00a2011c0108a1514fa3d6c00b89b71455017e014871f00a2011c0108a7d142a257c7ad8017145607c45ce8cab05de07c43e583850706235c1f880b9101a202c5cb8ac715da46442914021813a00a40108a511dfe27f403d8655004e017c53785471d0610a412b81cd01ce14dc0d482510bb6132c971409d8042294477f89fd00f61954061813114c1008601085851a3a01ec32a809d17de27f40de80290e3e01440618a61004216442c9804714fa257c1d380f70b6e16e41e781370b1903de01483a700f6195404e8bef13fa06f40618a610e3e014426d804714fa1a4c2f78a811196231c2fc887f171a345c7608762813b00a40618a610e3e01440238a7d07de00842c8807b0caa08f45378f570d262a042fc80f7013a28aa07bc4db12be0e9c07b88c710a620ac43d854d211a0b5a07bcb8d17ee1d8c760852480f705cc53f80c314c201ec5288eff13fa03dc098c7590eee090c6af8a6f08b628aa07bc71f00a200a40618a6114a23bfc4fe8021008e29f4013823d12be04c451583431d0603da098c6af0b22164c220869f125e11dc0ec84d30bbe0f1c36083ab04b101ee38f80510186298401085910b2605cc0238a7d14fe161411e895f09b604c43bb802911521abc5378bef0d3e15bc4fe875508ee0ddc46c882f10fe36745a38d17185e071c207807a82e71c7c028804714fa29fc0618a610042161411e895f0cd629441f784db0b261644098877700521abc34f856f0eaa11dc106837711b220bc43f8d9d0f462d1c68b8445185e071c207803f00f701ec8ac82a482632fe401040c3818627f4a2982150cce05ca083c7a304c9030e01085850e9e041c537805f026100860108a610336514c4fe92ed14a20c9432a8a7f004e2a0c06180471c6606f446587df068e29bc454833500510d1e32a945325da150c34085310cfd0cd65418e3311a61e6c4658d9d18de1a943038751073225a2192c02114c2066c9768a51008e29f40138a8328a627f47e68a6f00be38cc01488cb107616d457d8a7f073246fc231419b804e066a10ac3470429066e0108a6102e72a0c083877714de00a402f89fd068e17240b988a914fd05ce38f8a510f5639fa061c0c3002e1ddc0cd40c380424ae45304021804227f411e871f00a23bfc52880470c6a29f2010c1731456005c02c80c3064a008207bc05f14dd030e0b98a2b002e016407b817314560d0c19a8a6f1d06) (ReplayFast.packedGroup 6 0x146c2a78a5107da37147ec85b102d2180c161855289e70f7c2d0917b00422a1415584f314f9132e0108a8507be0aac2d0917b14fa151c48a879d099627f499683e109e72e0c0f0879889974c8c54183df0b4245ec6ba85851c66128c5288a150a820814a32833287bf00940108a85099629bc99b89fd037a1c94486891718221e6c279851d0a320c841f0854114fa44440248c410eaa1edc0d3837707be4c8c1a983d9150629fc33682e30df20bbc3428a1489e700940cc8c41034d132e0108a850996038c3928915181a3c6c1f144cb804a14741f08c412a521edc0d383f909324c8c52883531506151c5be8a7e897f07e46a744b98c8a3a92211c5e70a4a12a40bf43bb87761f2459380d102d653a21ddc7d304b243ac163833e86f712540ec426daaba2f22084c94300422a143948a871aaa2a0c13689fd045a2854177895f121a244c4858917172e39ac5638bf70f360424537839b1a06243c69d9501221e059c10e821901fa29fc1bd82f90be6331438e8b550eae1614690830514c104264858ac7150e09b44fe822d142a108c52881092a0229fa084c5f31a7e192408483ba88472a1c29089170f3624543ce8913190239ac4868b971aaa2a0c4af84db1fb21a943aa8585055617c42f38a61036a06ec2d384b50eea17141cc88bd118a22fc279824b10ea408c1f586b3084610f2136cd551506257c0de84a3142a08241998ae5017e2a041cd85471226242c48a8917161e2b1c606879b121e34ec09080f51cce0f5c10b80f100760b8c136864b0cc629fc52882270a0e2c2a251c021150a0e6c603429388164d046d28767052618fa020c021150a1c9448b879b05de340c48a879d12262f5c735895f03c2080c123824d043a088453f87ff14de16c414482590f3e010426d8fd90946154c19186950be206ec00c44a385da340c34b8cc5055212d412382210aa51246255813e88a7083429187cd097110b60da819707a50fde57c803d00820f3412643f381c64f9a012c02502b50f8e05f80e30fea27f21eac49107e50f1e0348d7502b60ffc0a9c1530ea90efe3aa817908b90dd62f983750cde48eca0b84e10a5a522a1bac5f3052601a4032838f055e1d5430b89af0a120f0a03ec5f30db60d4c4b2868b051e4d0426090ff22b601f477943558be606ae6ea81ab0a5500160028003200640946d084a286071d54165cedb050e35d214cc6cb0ef20f1c3b7428b8bf213d410b8bba84ef198c3d441c78b4e1d7c313413f8b8a092446041378d620efa06dc5fd0d0e130c26082990e25016e02d8688804b00945408277004a036c09b8a2b0eae3f3a09bc0db004a3f3c0108a85014a28fc087c71b01f61d541bb8aa7253103ee2d180fa81b70084542854700ba4c8c3bc8a2b0ea20f540e3402580422a1406d80250e49036e2fe81df051628fa012c9170f3604fc06d8025059628aa012c0dd00422a1402e813f01b60e640128a7f03aa4c8c53e8a83026e2944087837513f9043e38d8021150a153c08780e3142a147c7c683e106ee0fdc5c142cb814a28fc147870b17d104fe54380db0732009453f8021150a151c4858b8d158e2fdc09f805d21b60f8a09fc407077a036e06d82cb21b63d5c09f8a870bfa008454283a701ee1a3c3458755098a456c1bb85170a8a46344fe42cb8a8e04fc06d8a870bfa242c5c691a30d1504fe06d828f0f6d036e09f8a2b059628fc0128a7f00422a142fe83031a021c844858bf712262c3c53780db12be2d9c3ba86a5097d0b2e1478eae827f009453f813f0ef22a0c3ac8021150a17f433c80a50e4228fc4898917060e4b347588b0f0f36340435282df06ee187c537818718761074124874a827f283c95c813e83ab03dc101952907fe3fda06dc0db1d623a5c0d281770025036e06d8025147e0b2c1aa876503a90d5626592a90bb50b2e51f86cb0baa13ac145cf2d0595075695c82ca81b717f47a085fd0d16076c06d8d010ba9036e9668a3f0bfa1a2c0ed828b004a29fc0e785a7061229bc3448481093625743aa8a8306ee2ec46df8f6f13fa321c50a402581b60ab4275802506a6036c36d85fd098243fc345842d22b6126c0ea863b06aa114c28f402581b61b6c2fe80251b490ab636d82ad15dd036e54380210f8a4b3406d8a0e86ab14ec51f86db017e008454280a5055a28ac0718aef13fa0d5402e453b8db64b32295c77917a503d60d880f502350d661f08c9c832f064c0cb852685970294515429f8d361a640ec423f97ee43d420a922f0a561ac429d422ba1f61f6a09fca2b014a28fa02dc28d050e016c007847b027d07b63bc8d550e9e128494a41d381fa0d120c4c0f504b1050e1d2828882270d0433182ca814b0e6c2a3890d182a33c40f083790626245c3cd8913161e2114089835107a60f448658a1505d21d1c0d381d314fa17d46318ff70c96198c53f8a51014a07b41ac40a582ca062405281430fda1fa412484e716fd074e0b2837912be074c14f8359031202940a187e70add074e4af88170add044e541837906a2152c1cd8547121a242c48b81c703a63054563879b19e20c4c4878d3b211a0f44006823f0146044c115454b80422a143929221122d0c5e37f82a9091e07e20e3ca3f121a245c3cd890b158e30541bc8021150a1bd40e385a70f6e375453f839b03a60c2c83e85b1211a19941e841c7947e)) (q (ReplayFast.packedGroup 6 0xa6453083b1150229bc7b1813d026e29441f78d6f081a1a6c28081eb035104f60188a2b014a28fc0208a830ef20ec4537928914c20a64540800514fa151c4858bf712262c3c4868c15172e257c2948525032a169c6ea842b14fd04de0188a2b014a28fc0208a830ef20ec4537928914c20a64540800514fa151c4858bf7158e244c587890d182a2e5c4af840b243210ac53f852b1ac60722020c00514fa1a4c020413184be04c2020c00514fa1d640188a2b0a8e245c3cd89150f3a244c587890d182a02944af87f7103e010453f856f070a166c0dd831318760f641b6816d0dfa187c1ab85ec80fb426c2f581d902da0e14189404192be008454280311456151c4868c15000a29f43ac80a50fee01f40208a1480fb07c406c831102d615ba020c759006228ac052881f0fee2a040028a7d0a8e1a7c48b879b122a1e744af8041008e169c9a383990b3615ba023c5e70c620dea020c0311456151c48b879b12be134c26d84d914a2076404a859b030e0e8c14440058eb200c451580a5147e001433c82990fee207c541804100fa29fa020c5f500422a140208a15026e011c26d8a510c16198c4818a60826f00c45158547121a30540528a3f12be16143aa8377252a0c44189848702da0aa40ec40478a8e24543ce8913161e011c2f385f105d206d414484e72451011e2a389150f3a244c73581370dfd01060188a2b0a8e245c3cd89150f3a244c5878e6b121a30540528a3f12be1e2c17780410eaa1614023838503b2136409b8cc4808f0bbc61d83d9031a06ec17c804680830ddc94a83d9090e06ec0ec4005806228ac2a389170f36242c5fb8913161e243460a8b97014a28fc4af8a81008229fc0028a150f164d4c09e8a8325121de46aa8d5314c20ec41bb8585216e29bc1888aed021610b40f18304827b151ca248912800b00c45158547121a30540528a3f00c6001454140639aaa07b432e83771d3d001611e8a81008229fc0188a2b0a8e244c587890d182a2e5c0108a8512be2c2c569869700c629841138695216e180400281d9041a1ff415281f707b640da031c021150a00c451580a5147e009403181098eaa0ddc0ae929480c71a9c2a38913161e2c2c48a879d1cd6257c2c2809314a2136c20984a70be1010654080311456029451f83551506010450a864b0be6151c4868c150c1e18440f081fd040e0c441ba8377077e09a43aa40418cf60bbc0188a2b0a8e245c3cd89131cd624345cb895f198a3f640b98a5116ba3e145908a6080630084542830d0346298416180310eb204f450a87251226242c5eb8bf705c62a0c17783df02120d4418087db065e07841a782470222085c1108a7f05d634fc0208215177a082c27080630cde0a4a175c13d142a0b8c54182ef00422a14392891317ae0b0c08487db03c2091c1108a7f0062248c1758fce821300c409e8a1507be0b8c54182ef00422a1439289170f36242c5638759058628fc0d38109121e34ec1cd84a32a02085c07783d713fa29fc0d785f90db636944d9863b08ae04ca171c0310ef2008c151cbbd034d04f60188021150a068c530830d12be1c94486890b122e2e5c563879b054604f427e85010b0a16442c98b2705c60ddc1e983d11aa606f454180d105da1982171c021150a068c5308725121a2e5c151813d16650a8e01882c3061a0e641cd83a3074a18fc51f8301071a1f6c10482a307163f3a151ca3f0eb219e4030828d103e275c2528288827b008454281a314c21c9448b879b12162b1c01882c312be0cec077813d06ee0e348bd83d307a2069c95e8487035e06f40dd802313fa1de41a08ec71506294417683ef025504f64a181a314c200c43ac813d147e042453e83ef14a2069c011877915060084542872512162b1c19d8339122e1e6c161895f287e4f9c4fe85ff0d3e06f4078933d07a629fc1be82270a4504f60108a850346298439289170f3624345cb82c3061a257c1a883010fb64f9c10489fd14fa06f47b183d307ae0a8c1c0816b02de3322018c2c300422a140d18a6112be2a1c3db803106020e343ed877f0dea31043928585121a245448b8cc9172e1e743cd84fd07c20e9c09e93e7041227f453e81bd019636c457c8f630be20f4c1eb85b7054612fa09eca87074e0b843db8021150a285483e8a7f12ca04f425c89228587008454281a314c202fc16187b71dbe3102161c1a314c202fc0108a850e4a24345cb8501058616141f0843114fa0fbc52889170f36242c5638c410eaa28fc1bb8327029e243c1cd83e3042e0f4c1e881bd05c63c7c4fe443198821d540d3814f1fed0f8e05f82c30b0a28543aa83df80422a1439289170f360ddc1c68a3f034e443c011877915050b0e0108a850346332453041a380422a1401283df0b0a068c071851113fa36c439285a7122a30341f180ef0a7217fa0d1c3df1aea0a6c2d0917b0b0a00940108a8512be0b0c54387b705c200c43ed829529be0a1c3bf81e1040a068c3698a150d9a17e4390868d14fe244c485891509022f5c5878bf70f3a036c5b98a6f1eae108a161c3df055629f49918a8308c60f7c6ba802500422a141618a3f06021f6c14a8aef040a0e6453f907d14290b0e33c84cb14de151c4858ac708620f7c2c293230a8e24543ce950712262f5c73582ab15061d646ba829b0b4245ec53e802512be1b4450a84f307c2) (q (ReplayFast.packedGroup 6 0x4b3402d41a98eae06a2250c55f0b49004e2af8012890b157c27b44818abe121223fc55f090100862c0802088fb15ec01044638afa00820abc1570041116e2b4802088af167c01044338ae20082218c56b004105560aa8020885b1664010442b8b3a0082206c5cb00410f9623f802087c7171c01043df88fa0082042c08500410f1e278802086f713b4010431786f610aa000c0010acd0a7614e902e84a71524129401d803a0c5a194c53301cd00d638d803483a703fc0e943218cba0ca20d4c2ab0641006e00d81a885ff056c17f43bf803a15521dbc01f0a450ed603494de82b317440ac40e58bea03921bfc4eb06fd0ebe2fb8612813f13ac04f43078b42454a07dc30701f5037606e815a8713319c170437b970a0b821bac58300410db614c895105250da63a180e6802b00541f2435d802a18ca1aac0150c290d3e00a885c869b00549b54083802a020a168c01505a10d2e00a92d0864f0054a114305802a393a17bc01519ad0bae00a834e85c7005450f42e1802a25ca16ac0150efd0b4e00a85588587005454e42b5802a0d32152c01506950a6600a8aa08527005452d427f802a156a13cc01514f109a600a855c84cf00545354255802a28d2127c015140d08e600a8674840f005454b41f7802a19b20f9c015151d07b600a867683cb271c34441e3a9a617c20e7cb7104f1056621285490a6d054611c86388293250c680413586121da476b40099aaa1de43a7813505321b2c0048185072e0ad41588255179504d63bc82990d9631c43a8874f22f61dbc24d915e82532c1c966828d001e138418484c12aba14fa08ec25f05a9041e13d85d880b7016c34540eba5ea4d02058c6c5014f092c47c408f871209fc389407f8a9e10ca036c06d15462824014807f1522029c51b80b9121a305405880bf01b20c541898a2103c20ddc63487551aea023c17040b98e4a00a2058c25f14121b7c07d819107c2168c2d0806d1546029c03f84eb2aba100c05e8b7502a22a64a4d8d46814f01fc548802906024cdc996838d0b320f84423872103c22e9203fc07f071a0b4a03fc0290a8a13ac51b8725121a305403f80bf218a016203fc01500de151427586df0b42168c12f80fb2aba451c05e8151290e04d409992d104ce0ca2036c0150dea052202cc0bf0eaa14540368baa80a300540a440058012001201bc1bb0ca5005600a80590e3e1d0c01b8028809700243a48004806f002400280150e920162019c1e1023900be0e780a6804f012c80f40178bce0da42f5401580fe04a44728021002a165c3bb83dd006e0d0c3b840158252239401080150b0a005a00ac12911ca008400a8033002f093c3a7401581d6005c013812911ca0054017877701723e7c1a9402f82522394028401581d604a44728017004e008438f8015144e28a451980b1075e00a4512877703ca1d3c3a88ac3145a00bc3528df306ba071a017ca0b05de544c1e2802f11c5005602887770ea20ddc00a40eb825223942d38f5715d61ddc01b8770802b009c00a80510eee05640758a63165a2842075c02700420564028801503c6258c5388a1729ba0884817892b018e0e641d283a31be603ac20e8345020e44520f1c1e3165a284cab2902f053a20e4453830b243216ec04e4015827600547a641e3803e00745c840b994ca29cc51780b91b16280201bc6e1006d07265388d7f14a5071e24d868c834728947ec8a0a806f0ee41db8036825312f402884ed080e04a20c6ca13149e3f6453b416d82da4f2c3aa416d8bfa12ba0aec1b507560f4a09bc3cf07b2399c1c1804c81cf016452440a5876a0c82014c0291549023e1c7828705ed00c66ba845a804b035c4104021800a0b840188a2b0a8e243460a8021014a28fc0128a7d011e1dfc727875106ee4a5418884a1294d023e00282e100422a140188a2b014a28fc0128a7d011e0a3c2fa8547121a30540738377252a0c4457383c703c2318c7fb84a1284a3a9c3a740e7800a0b840188a2b014a28fc0128a7d011e0a1c2fa8547121a2e5c3aa85851aea298477484fd12760f8432e860e811f001417085f5006228ac2a3890d182a0084347868b098a456c7fb860f03c20c441bb87510e021dfa012c021150a00c45158547121a305400280a5147e257c3c080250efe039c35181eb011e00aa073c021000a1dfc0188a2b0a8e3dcc4864025806228ac2a3890d182a1e0409b8a51172e029451f816d090e3d8c94a8a610eaa16146ba815d004a00140108a850a82153c7ab8db113f900960188a2b00422a1401280e682bb001417080311456029451f828703c207c40ae416d8dea00c45158547121a305448a879d122e1e6c0028a87027a1cfc4af844e827b0e142cd83130ebe43ca09bc005150e1cfc0188a2b0a8e245c3cd89150f3a244c640890d172e008454280a5147e257c0208a61004a283c3bf86f5027a0f841f681531aea0a6c09b415d85ee285209ec0050042257c54280311456151c4868c11172e244c6408a870e7e010453080a5147e283c3bf86f5122e1e6c48a879d12162b1c30281f3026e125426a8cdb18b6179c21e89fd14de102c2a281c6826f113c350859b037623c41d583a91d0a01e2020d0b71ec60fbc6b78af90552484c0f88323089e1e8426d957c800b00c45158547121a2e5c0108a85014a28fc4af800514fa010454192890ef2) (ReplayFast.packedGroup 6 0x954002804f144a0b2432b872312162fdc1228a291292102c3a28a310bf21b6c207424580ce013c51282c904aa1c8c4858ac70cae10a40be8549048a0b4c816853d09c250d418442d381de041419e92df07650b2600285e900ce013c51280050bf21b6c99e84b90c7228a4485840b0cbd013e002804f0bd1048e2c48122857f1a5c34a81bb094e07e4220404f84aa10d4033894b000a19e40048a3309b61ca44868915122e2e5c3ce879b057e169c49c934707322dc40278a270b0e3f5c17985f1037604aa027c0670bf24f5436d800909d634041648585009e24f2164c68b0eaa4f544df42bf801209545198729122a1e7403386db0bf219e430d894b000a306c62c85850b0e06f451389f304d228a436f8d010d16076c06b42698e5224543ce8c59036a306c2c284db0c6200147dd89170f36242c5fb89131cd61d644a48411091a154c1648b5483a34cf42148657081d068e21080d10fa221e202fc6f900bd064e26d8c590c6206d404e4067834600245198067145a095439189150f3a242c5638913190239ac517894b000a064c08f84db0d4a1ac40e880ef057e169c1af86310add07460d180091466019c51682550e46242c5fb8005145e064c4a68a29121a2e5c7eb8a2700ba252c4898c811cd624543ce811f0d661ac426d843503a2102c26b844304d2169c2b085390a8a24f2134c4db18b218c40da869f0031064e16982690d4a064a134c00504aa1c8c4858bf712262c3c517894b19fe187c13482bd8b52140a0c9ca25000a1d2451181a3001228cc0338a2d04aa1c8c4858ac712262c3c517894b0d621acc0c985af127216a42b0826503ca09a45138623066e089c9678e5107d22c9c15e4193834600245198067145a095439189170f3624543ce8a2f1296011c0c5819318b9011e35986b104b21a7c37b804685a7289400287491446068c0048a3300ce28b412a8723122a1e744858bf712262c3c48688630cf228bc3ac808d145209a430f832b0d4a1ac40f28a27259e161c15f8e5107d20fc41e085a709ce09243f4886502c6144a15fc2550e46242c5638de484d300143a48a23144a0afc20581a3001228cc0338a2d145e09544a58a29018a289c372899704d1031639189150f3a244c58792cf0b0e39441f483c1083e089443880c50add0afe20581a3001228cc12a8723122a1e745178005094a10744cb8a2904d2289c2c3840884d30c1c2a092951caa0d0c1814225883e21cc43c82bf044a092a0f2c6e5060e265c94a830283a314fc5ac8bc90b4e28946ab89f2834717a40024067800a019c00485e88253003498141218d762dfa045c4e10116265c75840f38c1e185c331893a80cf09545198a2f129600140338a2509b61ca4489890b122a39ac6408bf70f3a253451480f3023e1a9467181210b4e37142f78587037a289c2a289f2824317d43458689086e1dd41349425025256f208fc4db198a1bfc174811f082604842d782650f46068401b81bd092655f20d0c5f11da2048e2c583ce823f136c37f82e929ea3314221843d09264bc40d040f384aa28cc0338a250e5224543ce8913190239ac26d8005023e08f40918443087a03cca7a86ff09264bc417481a198b217c42d785ab0b160062079c2551466019c3948913161e28bc0918b0b146217d435281e501e5048e0028067144a28bc12a8a330e52242c5fb894d145224543ce89131cd6102c20980f309b609544a594f50dfe0ba409085a70b5e39541448a2706460bcc01b85f08243136c2f78fbb006d03ce08f800500ce289451782550e52242c5fb894d14521a9467185f5091203cc30b81fd09c202d438e411f800a019c5128a2f04aa28cc394890b17ee25345148913190239ac26d81a103460f843528ce3087a17d420580f38d12509424c805d006a1c72033c06704aa28cc079811f141600ec51782210245047e01d800508f20954022866313e606f4394890b122a2fdc606879d023e048407780bf05a6027c51385871b62169c0e8853885a728a449c89492a4e17ba079c0670076001412a847908aa03cc3948045122a27cc606879d037a047c09080ef017e0e7c51482d3192e161431b439f84aa00142a08a270b0e36c42d3853f03a30ebc2704067800a09545198479145e252c03387291226245448b8b0f0f3a1e6c079866303a215242a089f3144e06f42c392cf078236c420485f10196169c26784d908d60f3c20583d707b22c2c1cc839f06ee28c43ba8a2305be3ac408e41d1922a1e744858bf7145224e44a484010816289c235854f099e33d44f940f384aa28cc39489170f3624543ce890b17ee244c5eb84350c0228bc4a5800514160bbc2388a291272252404685bb083612f42a789f3037a301c68785bf037203cc2f7909b073e07445a48380897b28a449c82550e5224543ce890b17ee289c1698587259e35f472891e708ce044424fd0691f3911c62a4817c80cf001412a847900ce1c8c5198a2f122639ac5eb8b0f0342133c234840b161628c45198a0b05de282c7fb81e1236d06865058a33198a1a9467185f51345019e12a80050cc6432423884cf093e068451387210b0e100448a8a290f3a17c4033905288f309541f083fd144e161c72840678cc60954864847100ce127c30c81a103fa289c270955d259e02fc23c44b98e4a0952257c48f0dfd128e27586e680b7))))) (q (q (q (ReplayFast.packedGroup 6 0x5c1c6867d06ee037439289170f3600ec3a1949907a5019600b838d034d00ee8c68a08802f037400b80f700ca038c2a7894303520ccc1f981e1124607fc00293230eaa35d42d185a10156146c1f0803b02b20dfc23f8f548077001401d87491706290201dc72912262f5c0308713037e4d5c0998b8300762a3450b94dd049907fe032894307e603dc07181a90666248c95c80dd0eaa10b46ba85a105aa0814100872912162b1c3a088c2839b139424b86e10d1901963aa82ab1aea073407b80650ea90636180806105be3f2a07bc01701ba0634002831b01ee038c2a7894322e607843aa80ab0a360f845c1888a831b005c06e80f701c6153c4a19173063607843aa842d0156146c1f08741273905fe1cc8eaf0cf903de07b81fe829300847f3846281ef1d5428381a681030c140284071898e179a00bc0dd0eaa16142168d750b420aac00b834d2646020407184130a6e07b4394890b122a2b1c3ce80710e320c040a8814880e303743aa82ab069a4c8c00b8d750b42020429b8729122a1e744858ac701c6104c055842d0b0a2bbc0a487551aea02048b981e101560d3400b8aef01ba0aac99185a10a6e1ca448a879d12162b1c4898b0f1cd6038c209811101ee0a6c216858500c23bac411800f07321294050904d1706007c19c807102fe16a42d782cf031907fe0ff8754869b1d546ba80172572168421682d5040a0a563a0821c840b0c04775828701da4e0423f852a81031d5404081ff855635d40e6c94303fd02063aa801700cb03dc04040178eaa0aac2d080170a6e1d54155834d2646005c0718d750b4213a421680dd0e52242c5fb8065034d05265c394e31afe5072032c29518e2265c3b387690902133420589492269005e00b82050ea9005e1a680170eaa144406e82ab26461ca448a879d12162b1c4898b0f1aea161428384a3081605240328b87283a177458584db19b628020a4c5c10291005e1a680dd0eaa4c8c39489150f3a242c563842d0b0a141c1e280170b520732283c0fb01010d363aa842d0e8245e2102c34d034d07fe19981ff04090d3615585a11aea03ec1a64205840a0cca1a6c3011e1a0816102834c898f16a42d68a7a8987294c538894d151110565298a8d29a631621e2c8d1148d075607185288333398c20a8e19098e162c71a82c7036a1ac404e41178e820dea06ec1d505320e7c95c811703e60b8416a80050332141c6ba85a101ba1d3437682e305de250c8b98aef03c20abc10383c504421a9435986b1048e1a345eb847f10b2130c97383990aed14de201932c8a0f038c14c86df04f21d541bb838d22f6039c29482930a6e250c283453785321c5c35482e303da3dbc103815186a61b6c0a84507800a147457783e1040e25348698e68833307541cf92b905aa001412785370b0a35d406e874d123a09e44a18d010332141c10282ea83330664199453783aa4ae416a8c410a670014296c74901cd0756991802903aa0b663a0842c83ab31041b4414f8dca208c4cb8309264a575a08bc2ab073e1d540d481d5071a053c08b82d88a571b34346452987f21932209c3930da10e1e3a2837a843f41bc014421d8e92292a0dbc6b116fd04c60db83ce81a7185c0f08d5080e70ba41cf8721122e1e6c03983a3113501ce1cf8a8b08264dd434e869f12d6087c426820d0f9a0ba439089170f36242c56383a31cce0f440de846506ee1d440698073009e0e1c376890f043a286a069cb2701a501ce39089170f3624543ce890b158e244c735869f0d3a25ac06c906f14360ddc1bc83850eaa50040ec81f90b0a03ec204815b06be03bc0a183390a5201cc73382c7091a06bc23280110a9e18a428a81308a5305fc25dc5af0511050e1d18142868f245c3cd859b068d104e390890d172e00142c384fc857b2fdc15e4089800a004449f94850e52244c64084db087a111448a8c0d28361e74735811f08261a9c29a86b3032611942ee8b830b5e3b442c582a9003101960329335094610bc04484ba8a4701ac6ba87e30a310d0e2e983090dca15047aa8343296200c228fc69305310c163a083048a13165410f88b8860b10b43ac83048903126c24045078e3217f43154501a59a055a27bc009073d13d638c815706e513ce2f98e4483af0a340eb44f19d6a188430f82290a0d030e35b80c287cb17e436e83e48997132c34444ed8816233a26bc6891f96132e1ef806a898b329c04243e587ca1a22052c3df08f901fe30580930c6e1d541bb866307fa18640f088b1014a02fc03f8d51009e05d203fc09311620294379807f0cc60ff41618255049e09e412d882b17ee1cfc0148da3000901fe3318b5d008a01fa25ec15708c512e61fe8299040e182c30b82e303c227aa253c85f105512263aa814f0a39120e197833304120baa00ac779002911e63a2800486eb0b54238419b8cba329c0ab865d08c60dd422b842b0906461c0cd806a88e31d3c3a8842b252911ae2f9864b1de911562758fbe88830f1c69f401382f2004c0ff842b00d500be3898709005d023e1e38c41060250ec38e8457085601ac0ab83b5011e03543178083083f10341f1800e881f164c434440188fa527401043b38a9e300a1d7c5fb291501360dd81b500990e7e1cf80290e7e0b0a00ac0150ea10e7e00282d38e8a0b0a164c4650d2609160de8a0480cf09446d2404f80ce) (ReplayFast.packedGroup 6 0x5c00092890e46243460a94eb000a1d1448a879d12263204735804f0f0204bc5278a7714ea3eec60d8c590b1606d40fc81a914e6139c08f412f8e46243460a8781122a1e744858bf7158e244c5879289000a023406e812f022e295c0d48a550263486407e8047020d04be52c8fbb089d046600b800125121c8c4868c1529d600143a289150f3a244c6408e6b009e169c09d85610b5216bc0e48a4f14ea1e0426d85f103760464539811f058a139a08cc017251219bc57786db0bf24d1c7e5811906b60d9c17d82b8822f001439189150f3a242c5fb808d1292244c73582e700e103760dd858b192d01c662c82690822062c15f4001800201c406e8a4b1522045c3a4837a822f005c51b8a4b06f202e44868c15062602fc08b85410a321d242164117802e28dc52583790172243460a8313017e1e0448b879b122a1e7402886f5282a08f453d874923420de44bb84f9085a14642a78a09037a42ac67e80f719ce0e742d8832481bb045c06e807106d103763a0800101ba150400b8071085a146405f87431632288a06ec741002e1c9448b879b122a1e744858bf7121a3054038800109f210b406b877d16ee1d0c51e8a410eaa149c09e878106ee03bc07b8bb3062606bc0de8dc3017e18a44fa40d78e864f62038c01700e20dec275815b21b6071407d80d7146e00a44bb805114f61c94485891717ee1e6c4a48745153e1d5496683770d4a1b24366821f06ba2a640c39069001a0d1206bc11700e30004097802900a201c4183806d252a035c06e85851aea36c42d3874504be2a7c143813101da1b3206ec07100020c1c94b40d7825a0372038c017025e2a4405c89150f3a30344858bf7121a305402886f5146e000403880d6830324543ce81bd20fe06e425f85ee80e3131c53d894912ee10d445281230f02161464b8071037612a424784be81af29ec4bb8017146e13e421680d7024628240de80f90f02344c07b40dd8a82005c216812301b904be0978741025904be097839e82630a1c183868d1f8611fa097c7410002005c216812d024604bc2a080dda1da037428c412f800204b406b872512162fdc5638b8d0e7e29d41d385252432040c3b18305029612cc03c8ffa825b10b450782d50eaa008494a40d7885a005c3aa838f252a0fe423b400180020dec06b81170439035e00084eb21b6056c38b80d70052014452e8a7b0e4a242c0988bf7051e333428640d7822e000600b8001025a04bc51b802914962a441bc80b9121a24548378c150f3a1e043a48977146e13e4216818101ae28242d381bd019203da097c741025d060621686df08aa4444200412f825a0da400b812d085a1df43aa875d02a504b60008017025a04bc51b806d030206c20dfc5a70b5e14fc205861f065602c20d8ca9f005229740de8725122a1e74055890b158e243460a80510dea2a444bb878103522a64185907f0362062603e818906bd06c62d78867051106a62fc81de83031d14096416f8e9a0b2a099c539075e5572097c741025b000400b84f9085a035c2d3840d083e04bc0968a9f146e00a44bb806d15221c946d881bd122a1e7434d80f721e605bc837412d8002005c21680d7081a107c097812d073d04be2168a0f051a0b5429583df252d04b600b8001085a035c2d384f902ea1cfc4b58a8b0e46243448a8917182a1e743cd8781027a03dc23286df017e1d541bb818081ef17ac84d850881af03dc231847d0a8a4254888834e8003000406b821d0e82035e00081a7085a000404080170e9e1d541bb8bb102660e5c60582b1056e100c28e8517017e09fc096812f01ae17f4345870104e6350ca0880e71aa2288a000c081000210b46ba81a905b200a452e8a7b0e4a242c5fb894d111a2a620d4c001085a45e416c800082ab42542ba4001810200043aa9295004205540d2c74100510556010872512162fdc0aa8a5d14f6131c4a68a990d9252ac96688a52222035c28e41558e8200861ef8021022b14040aa86cc80030e7c08a8a9f0e8a045454f8017146e1c944868a9114ba1a6c53d8977122a1e744858bf7182a13e43aa8377252a121c18980bf0a32147413f9111022211f400085a721ea43cc8348504822b1d0400b8725121602043aa81a90a32147413f9111029211f408a815502ae4fac4d493570696502432881a483531d541bb8017017e06020d2c22f0c8106068378174826706040bb851d22220082098c387153d048e1d9929681ef0dec889847c81bb42540a4406586f606040bb81490a3900de0fc8142802f037400b838d22f6168401b8065266e0014956801701ba45ec2d0803703aa01949918729071a069c33c890b12262c3c02580e3800a16a44a78a47147208fc1344065802e45ec2d0803701ba4cdc1c9838d00ca4ae416a82950b420dec1ef847d0042021c0d286cd25a502ae26885ab0bdd00ee1e883d3036204c201bc01722f60e341bb80dd0076001401b83070156038c39240ab8e4a245c3cd83d3037a1e4a01bc017071a00ec99180dd06ee45ec0328037015654243948915181a506c48b879b0f3a00140de83d9074a0e6c51c8e3318b216ac0914037890e543c3948915181a506c48b879b12162b1c4898b0f19020f441e98f8d05d20bb40de81b5037600dc97889f705f206dc22183391402102c10b8da481c7242c5fb839b0b9902ae1cd8a468077)) (q (ReplayFast.packedGroup 6 0x11432b89610939045e5fb80050e8a4dfa044c01102b613ac38b800125120014044811705c207cc13c829906aa0a4c09782070db604748988b3e822f00440ad808909d600049448717000a0174391890b17ee048c4a4840b023a130c391890b17ee00140468811129216a408b8a55008e140c67f4123800a25242059387023b369436d822f03da18e2064c74514ad02261cf801100024a24002805d0112258c52980251519022600092890e46242c5fb801100ba001403985a9011a204408b88f680e724fc00240258b52045a008c00100e600940008073023a101c0d480110a8a09b421785d10c1901ee02685f10bde162c064404984f62c44185401180024a2408e81a903ee004420382990526005c0028049049e0ad40f982070d3a1a7c04488cb101e01ec171822105de3ff203dc16124ce084c03d823b25ba0b741814089837a136c1708e33011202ac2c281f9023235840a1822905d224aa08ec011073d046604485ef019307e425d4011800201cc0088025860e1b9494a8997004a0794203811d05bd009618392950a824a24291825f029d004600880012512005c391890d1822046462489170f3624543ce8913190239ac039804f000a294c5448a8d023e14d401281728113162c8eb40118232005c03980012512013c0028089004a032400840258a8a148420380250b42100c17f40c98e4624346088c49122e1e6c48a879d12262c3c6408e6b127e1a7c34e84db2706047c0db86b3032601342d781230be102260009289002e1c8c4868c110232312448b879b122a1e744858ac712262c3c60a8073009e00140448679030229644fb8a550d3e06f483f827b027216bc2d581370b160e14064856302e10606391890d1822312400287590302136c391869f122a1e744898b0f032e06dc13d869d032601342b085f0832f1c8c48b879b122a1e741418a010b5e16ac0de8e331cce1a742c589e683130e948ff41818e4624543ce8c0d12162b1c4898b0f121a30541228a05152a0c2c055907f0f0206242d7826f037d022600092890022005c000804f25121c8c4868c15000a304408c8c490f02022448b879b122a1e744898c811cd60fb449f852f0b4e16bc2d58133023e1a9435387750732166c3598d9482671d145494119802e00049448723122e1e6c48a879d12162b1c4898c81121a3054039804f000a04645298a8d09b605cc2a281330b4e306c62c8fbb0b0a146428b80bf07c20c548378445054e0f249788241067105ce5298a8d09b6258ca69841503c602ac2d785890247162c09b41198352005c000804f251201cc00281190a8a04cc2d381230e46243460a8781122a1e744898c81127e136c60d8c591f76161436f8455017e0f8406c82d682330464091c8f714b104660028389127e1c8c48a879d12162b1c4898e6b0a5e136c00285a70b5e16ac08c87750d4a1bfc16481a082330e644cb826b067501ce039835500024a2414c827903e6046400b804f000a05cc103839f0246229c292841b0b76149c47188c910720b8421a84f90aae486418580fd03a60e640a1810703d621ac35283d50c120c0a091c001023201cc13c8173073e07cc103835525120a6434f800505c2048c4a48e35115e31ec35986b11082232c90c816f051216242c581f88247005c027928905321a7c50782e1000a102c20e8181049e153c7e481231bd20b8c6ba85a30b421d340f08045050e073415c846f08d2098c28a901e8303369c69380f90b12162c45781d910820d7a0b9d28903e606a428f82c280e704640009289002e013c0028725121a244c4858915122e30545878ac70f3a1e6c0cc807314e229dc34f9135035229cc4ad830b02de161409c812313f504e60b781bd027217bc30f86fb02e505be2f585e7081213640264139837a06e42f7807d05f212a419a4073802e000408c81990e4a242c5fb8ac712262c3c4868c15000a1d14a75807302722a245458a0f0a4a106c2dd85031b460e5431089ff07321a940b78122808f1c944858bf7122e1e6c48a879d008e065c0da8c5c827307fc0008073002e1c94486818112162fdc0028199009e046448a879d0272005c392890b17ee0004002890d182a53ac04689150f3a2b1c4898b0f026104e650785250816023407794e10a9e048c7e48de90b0a35d43a68139143107fe0008073002e1c944868c1529d600143a281810332242c5fb808d122a1e745638913161e07560988a9280e7000400287450302005c392890b17ee0664292840b009e046448a879d158e243460a928903aa2a2c3c080dd1516001490c937f0a9e3f2450d8657008a112424e83e1094a01cc34e8d948303005c392890b17ee000400281990a4a102c0278119011a03bc48a879d121a305421a928912de2a343a287811536283c0ea8a950b760604502854f02463f246f485851aea1d3450e813983c2325c2f38287008a06bc26782b90272098c23741d58db617e40d8cda519d2095a0ccc0170e4a244c58780012512013c002813b0b5216bc2d58a710e8a158453a81a914e609ec392869f12b6061e12c89170f3624543ce856f0d3a05a42cd81bb070a201c412411980024a24002811905c20a4c0f9827905320d5409782070e8a06a4161412f89b6066208cc119002e00049448723121a3054a7580050e8a04bc5298a71151a0b9c134412f8232) (q (ReplayFast.packedGroup 6 0x12c1fe8b5d00ba01642fa8ff70c160784391890d122630545eb8cf1052101766a98d551aea0adc8a7404b8062005c013804f00020164038805d00da012c2fa8d010e46243460a8b77122a1e744898c811cd600145218a39023e1a943458689086e076c4e385a718b206f413689f480db1c8c4858bf7000a1d2444e8a4280bb009c025805c80cf17d436d868b06a60544898864b00cd0176013803100b201c400085f50db61a2c1a98005129e28e4391802500ba28f4577806d03b635d42d0828108fe13049a0407180b2009c0048031015a0012036c9170f36243460a80010be600c400b8027009e1d541bb83110626078405f86110dbe192c31682ef14190096012800480b3069c018c017004e013c000803107fa01640368ff705be078441b871b13e20182037c4d9025501660008027002e013c0378001004e4a24018807f16ba283c00b80050c0201c42c28d750b421d3414d80590e4a244c587807314ea53cc87b40738e4a24543ce85a901ba179c49f84d90e8a25ac0954059809e027c2a086e5132e01640aa407180020ff400b802702a6013a018c001002e009c027803100da0b7c41b871b25321fc4030406d8bea4b347e5815b1aea01b2018c0272512000401880710e2e056c94c80fb03fa1d5411c929507fe183a038c027000a03240008017004e013c0188725021235d414d85852512244c735890b17ee24543ce8071158e32040028081011201cc630811f18361a9435385a70eea17741cc85451c6101ce944807281131c9448a879d122639ac0028967152a2a4c26d8c1b081217c42d782be8103256c5398a7714ea1a540b4811e80e300142d4894d011a25244b38071152900c60138017009e00c4000406f821e056a036c5f50eaa0ddc94a83ff0a3a02fc06940318e46243460a8031078501962798ff88063056c94c80fb1101009e00080170102019401383fd1cae01bc8a787170912161404994151a8608c46d889f4804f019414a80650062000404080170e4a24340138c1514965054678865d03c2318c0d34027802e009c0188065085a0004040875500da2ec44858ac728560224206841f07c61d0c0d386cd09c617d4787870f0cba283433e8af681130dec231847d02ee271c6bd853e80db1c944868913121630545878ac717ee2ddc06b8743148628e451e8c6f21ea1afc223406580620004040801700ca01b41fe8e570cb601bc8a787170e3217dc0448725121a242c60a8ac704b6024c09283990e824a4a044c09f060e1bcc49d82da80db019401880810dea009c04487251226242c48a8b0f158e30343ce809912ee297454c806d037a02ac057830b016a062403c844b09e102d606080f1023502be3a2806481331d0403240898e4a242c5fb88e70e8229744a68a7a80cb00c4000842d06f60422018c031002e1df2018c017146e1d0400b837b025a05d2013c00101023fcc0f0802700ca00c4957844c80cb00043228ff31b522d7400b929504be1d546ba80fb08d60acc15787ff024a03b46d793810131009e00080811c7236a400b8a37004e1d04018c6451fe636a42f98b5d085a0dec3aa8ca5056e01940bb852304021b2423193eb13961902013c00116ba005c94a87551aea168c287851508d605f4152802680230e7489c4001800200c40088532806300040028011006200d63a48a408063004400b80af0002013c05a80890e462434489890b122a304460a8b0f158e1e746248781001200143a48a43148e0c2c01880e3147100c62758005060e1504372803508fe00c41a18f550a72399400740358dca0014183847f0a8213ac2fe871d03b600d46bc869081c7136c34e81b700f502d60088017015e000402780050e4a0e24489890b122a2c3c3ce8089001202b43a48bf7158e001451e8a430b5204c404640af802e000402780e3002229041bc808900122a342fc800509f2118408684eb1a020ab405a80af16ea045c8c689fe821b258c53887250b5224541a3879d0b1242ca071c089002e004400085f90012013c00280e309d6340415680af016a2dd408b8723121a30545bb89170f3624543ce8781015a1d2451c89f50d3a043208bc1910d561b7a086c4db037a399c055811881c7022400b80110002013c392890b17ee038c2fc86db001200140ad805d1292102c0d8811c81c71c944858bf712262c3c48685f90db6002433c80050e9228f407189490b9a153c2058de919d2370a056c749148d022600881a680fb1de45e98dd5015a2b12008c0170002013c002928900221c5c275815b022e022417081f304f20a641aa853b040e0a3c0e2807d1c5e38d203ec049083a074c04688a7115e31ec60a884111961a7434f835f009a01f2044c00100220174392890b17ee00144a480170022056c08b80010e2e022402e84eb0e4a2434608890b158e2fdc0868139251231240e2800502461c940e28913161e242c5638bf7011a16a4205921901fa08cc09794e0827303ec11b816c825f153c07d8045139e1d5424b8f252529048e54a808d0616074a086c28f0219045e1cf801109d6005c392890b17ee017400080052512056c0468811122a1e745638913161e022408b893f111616a43a281d4822f00144458005009e24fc392890b17ee2524205808d102216a448a879d12262f5c21a81170222153c34981231436037434e83488247) (ReplayFast.packedGroup 6 0x282402283410d72380c0414051922a30344858ac7037a03e436340318e8200c402880190dea0004a9d8725121a242c48a8917172e2e34563879d0f361cfc8f3896b15160e9c5498f630ec62dc408186bf20fa086c0334031a7ba026402887250062006437a8001121a24545cb8c150f3a1d0c8f3873f12d6291404780c9146100c630d80190dea00c4392408398820e34180949f08561bac197403192162e345638bf70e7e29d41d385250ec612cc01840518b5a014400c86f5000254ec2dc85b70eb60e9c9ee8725121a242c48b8b97158e1e6c39f896b15262dc4589830b1ec601ce03c8067809a20a40e74051a7ba52441e385a70032000402880990e4a2434489890b172e320456380eb0e7e28c41d3833b008203bc52b809101050146000808f034d00660288741003201441ba8368804710ac052401985aa027c01180670d4a00040058723122e1e6c4868b970e9e16143a8818506ee17d400c805102ba1d043a184712aa2291c4a78a23072e42dc14d82b1056e1b541fd86f106520aec17c882480cf1d3c3a881850bea1a2c34482b1168a01aa011c019013e19e416a80510002008c391890d1226242c5fe8c11172e39ac5c68c4900ce029c0578073151228b485b80c10ec62f8436083ab0186134c14482f9079e00741c18bb281831c8c4868b97182a42dc48b879b122639ac2db85b90ebe423406082e9095e04aa060c28901820c8c2a140c38b22136441240c1980a0f3ca7a838303b901ce0008051013e19e400c802305aa019c05380af0e4624346088c49122a1e744858b8d17fa034c29080ff0e46244c735869d121a304462489170f3624543ce8c150b6e16e407d85b90b6e1c8c4898e6b0d3a1d0c4868c111892245c3cd89150f3a2c3c5178c330d3e01cc04e82890496038c43c84db096e4dda057c72312162e3406b8a62814f1c8c4868c111892245c3cd89150f3a29a45468a33182a1fec09e80c080cf014400c82d500ce1abc3a0874308e2290a033c05105aa1d043a18471148d008e16a8023013d006604f82d500a200042fc80190016142c324864b0e46350c4898e6b00be1a943a084710dd2291a02fc68b0d1224eca128ff680332dec057809f00a2000402f80190e86030c0538a4100ce258c1d38de101da16442498e50814f030c00c805f015e0b5402880010e82029c39089150f3a2ff407580f101ff1d8c5f091e707560ea434f82f881e31a743af80ed8b7216dc2d38721122e1e6c4858ac712263204735890d172e1d041e380ed216e03c2076c33b01de020c29f902d09d9030e00c805f018602ba069c2d500a21c843a08bfd014e03b4390890d172e2f3448a879d01a61c844898e6b0d3a24345cb8bcd122e1e6c48a879d182a16e449c80fb827a1d7c078c3cf2051030e0288725121a244c48a891717fa2e5c735879d0f36030c9c98de081870b540288741014e030c076c5b709a62f82061c69d179a030c069c76323ce0eac1d4809c818716e449c83a701a5006605780510d6e1ad4352805f013e17e416a8725121a244c4858915122e030c60a8c81158e1e743cd80ed074e1d040538a2d23ca42342cd82170112190c529840b09b610f4221880307d60062076c05105aa1adc35a83a70e82029c34f869d0df20f5c02680eb8712252a061c0af00a21adc35a805f05aa24344858915122e2e5c60a879d0f36030c53883a70e8210148f58d83014e30148468a2c818724345cb8bcd122a1e7402886b70d6a1a7c34e86f71006030c071c04d064617c202fc0af013e0b54028800114c6017c06bc957074e378c3918c390b72244c48b80231cd61e6c513869d01a7166c09b83cf033d017e0008a63015e000402880d30d6e1ad43528957074e1c8c4898915122e2f5c3ce879b01ae0534401825900bd035e04f85f900a2000421480890e8633a410b8a3b00ce01b2069c6b70d6a255c52f87210b6624543ce869f0d3a1bdc02685ee815f2dec0008a69151a027c33c8051015e1d0c52380d30e4a019c486891312162e5c6408ac7146625bc92e87c30e821d8c0778041078e169c8248a5881a729a44b7867905aa04ec0118a330e4a47cc4868b97182a03267b180c18f02113a057c0af000229a439289170f3624543ce890b158e244c64086a5151a25bc04f85f90c3619e4028925d0182085c16386430112102c52c8fff2b1a13540138b710b72479c22740c1a4ba0ce2057c09f0c3619e409d8a770e4a3e9448584b3158e00c2055d1e703b21644859409f813e069a053c7510e9e10ac8bd409f80a21d041ba4099800254ea04bc58f2169005e52580e5002e318a049c257011310a46464081895212ac7d2407f8d3e0e02039c3a905d230ec0b384af070101c61c182a9176501b650883632395019e2fc8301071a391c04b84e1051e1a0a02ec94322a21ffa02ccee50aa5012e2e180ff1b3500c62988ee5004f029c36140179f7a28da00ac0850979000600b8001004e012c00a803107fa0e7c2fa80f30d161a945ae84b88063009c00b80010096005401885330bea016402e84eb03bd017610382930532001412a827906aa333473188a71156161460a8c811ac239a41f0860f0c2e08e40f081fd02b60c6428e40598bea075c36d8067160e4b34075404b804e00a41b48031004e00a43a0837b025900c61cf8027802e009c02780010062)))) (q (q (ReplayFast.packedGroup 6 0x43ac66440458e4a245c3cd890d182a2e5c0758a89145e3d8c85b908d089d010e0018019022a010400080370e4a245c3cd89150f3a242c5fb8ac7171a03ac37a8a65144e0cec57b8b710616166c02180f702961d8c0da81bd0a4a1a9435f82cf259a0282021c9170f3616dc2d985b9008a0924243907f0fb24a5408088b30141010600080370e4a242c5fb8ac7171a244c640890d172e0064001804b2aa219f407586790dea1d0c5208a23004e010451e80431471012e00180190d9217e434483df022a259496684d704be4a541b78bf308ae005201bc019000600f433e80010dea00dcaa8830d0e8629044a78a430e4a41f44858915122e2eec5c6879d0f3608a43fd8b71008a1d8c8f386bf009a0242022c5b70b7201ca01ec115071a31043898457085655a201bc01900061b242fc83e50d121a2c1ef894322f654a422b845b0866132c26b8285055e0a041de8333001e035479d817b0359000e001839e800f16441b040038006060c3a28003834e000c00c86f5153e0e9c392890b171a2b1c5fb802714ea243460a8007006e2a4c01e8a31010e51ea01ec00300321bd454f800114ce0e9c392890b171a2b1c5fb802714ea0f1c0288067083d00de12f8440804f16cc02587631f4a3484772814b004d000e01b800700321cfc392890d172e011401e8a37216e020c0d3852115321c944858ac70616244c587890d182a25dc03b8087144215fc83e878b1b920e9435d828904ca0c7419187d71b62000c080408788e20f1c0cd865d194e107c0ab80870eaa1c2422b842b0e320c82043c3770e9a0c440a48ed480ef2a642d38077144215fc6e48195096a04fa041ca990e4a242c563830b17ee244c587897714f6042c0d384710106149c7d2841b03a60e540e2839904be055c054836f010e1d3400a40839532169c03b8a21044256cc2bf407783361974262403d8e4a24345cb803d000d019e180838d188210c438440518032001c180838d1882066c2c28457085601ac10587db065a117c17583e10c7a185a01ec03d034e0f8462091510b0a115c215815709fe01ac05f83b4808b1c944868c15172e00640038ff31c7207841f0803d206e28da01ec4fd031e069a01bc00128c1001e003839e8063222426e40078e4a00c454f8745000d00360dd816b007a0f641e9889105820962003c9150f3a00040188a6d15222a7c4bb80190dea01448f38037146e001c54c86990d36086c0fc8829001a019c03b8a091442245c3cd8913161e1bd435e82f11a060a2435d812117123ad452e840b083219a42a4804500360d642364077922a30344868c15172e03342b683a0801b29b44868977122a1e748f386990d36242c5fb8913161e30545cb86f514f6333408584bf0bde06d418b4007806200dc51b800114da24543ce805123ce00640038a6d152224345cb8f6312ee30543c081f90f42086c41489170f36244c64086f500ce28840068a09007e00b452e819d15f235bc2b68445061e1794673400d922a30344868c15037a02d46e683652425001e0188037146e00040288a6d152224345cb8f63122a1e748f38977182a29ec3c081d910e23e946cd861b12162fdc60881e9001a001c0f5897517062d1c27d842100ee108a006ca7b01fa25dc4868c150f0207e40ec89170f36242c5fb8ac7172e29b405b83b7082e11445c1828904220c3c0068338806f01444898b0f121a2e5c000803114da2a4454f897700321bd40d38f63134e00dc54c8099037a282404f8a210d364d4c6e486bb009900de000803114da2a444868b97153e01447b181a7061a24543ce91e712162fdc4898bd712ee023c53d8d9b1f4a229407e81e91a4e027c01b8a21082e330c1b58083066e3a8204cc35114da2a4434c830d122a1e748f389170f36244c58789770bde1a6c04884ef097d014648b879b12262c3c4868b97000200c45368a91153e25dc00c86f500a22a6434c81a7013205d485b869b053e086c03388290d7a0bc468182590d7612c45c44099803200045368a91134e1d1c54c869912262c3c4bb86f50132282404f8a210d364d4c79a907d07221c0c1984099861a24345368a9115321a6448b879b12262c3c5cb8977081e026434d838103f229ec09482cd2319027e180838d06824f9c620832d01be10ac382409986a20c342908a6d15222a640de869b0d32245c3cd8913161e24544bb86bd013202440fc823d20fa0d5c79a4099837a1e746068593019617c407a849081230e0410d931880cf24345cb8f63122a1e744898bd7216e03640f88057041a03345c18bb3112e1e8c0484051800200c45368a91121a2e5c7b181a7122a1e744898bd7182a25dc00c86f500a20f1c0478175216e1e0402b820d112e1e8c03380d903e203345c18bb3012313ec1fb4067922a30344868c15172e25dc0338a5d074202445044067922632044868b9707de2be490985df2af90146018800114da2a444868b971ec6069c48b879b12162fdc5638c1512ee29ec0f485b1006e24e485b878103b207e412c81431db20ce41eb82230bc2038201bc031000229b4548890d172e3d8c48b879b122a1e746068a9f12ee006437a830d06020e344d380511442019c01b85930376360c01e83a304e100de34d80370107242c563890d172e0cec19c869b01fa0864229406782225674175888280a32974327823d00a2) (ReplayFast.packedGroup 6 0x218c563879d09060e640af811101a21f243f380230bd6049c2b240238b52475200fc0010006002c00a8019001217d4002895714d229943908913121624547358c81158e1e7400f802101ca28ec1cd890f2b8608243318ff7029a29341f0843d0c3a047a010c38d0116391a00fc0010006002c00a801914ca0024534872112162fdc563891317ae255c0028a5f129202342d485bb08360af475d94bb075a044c51d8a11071a0c04177829715c900662fa86db06a6109c34582511b4a3fbca12805d226100560d380150026002c0018005071a35549678725017e244c3ed8bd703c208240998745153646e450d40158016004c0d38003000a005405f92ce802b17cc1c683010e3a1f6c10a80bb005d004e0008a6708f2000a005c003000a004c01a80130006002c186800100320054001800500121c944868b9709fa0fa448a879d078213fc5e68f61122e1e6c4858ac712262c3c4318e530cf21d640108521004602b4204802704f6031414482490c3e007c3a487e910ca1a941cc81630eea169c28940278e92290a011c0031ca617e436d80050e92074451c40218e4a24543ce890d172e242c5fb8913161e008c30d802080472e5c27e83e909fe394c056840908b2368c4a4808d01ba03f40d140198026000c00280010b0e00563d280048027000c0058009061a0014000838d0602018416f801312c62a3453185870e4a2434489890b122a245c9678b97161e2b1c5fb879d0f3613f41e08409003214841ee8135002a1dd45448399164e007c1ed82251c660eec278401f964e2e2431183bb038206f420783e7079e0f5a00cc58709fa4b3c0e48a71086a16a46d180dd232e001c24f40138026000c0058005031e394c1c6830100c20b7c00c83dd026a00548f08775001e0e643908e51121a244c4858915003e0fa45cb8b0f158e1e7427f83c1060212941ee8135164e008c0e08623067e022c636402386020f7409a8a55084a022c723815901b6280426681bd20b50066009800300160024002818f1ca60c041c6830d0e4a2434489890b122a2e5c5878bf70f3a13fc05f87db065e0064010c4fd07d213fc5e68f6117ee394c010802314ee102434f80c502d22e22011cbf70b52368c4a48d7d01ba2d9c83482bd01a233fc3e786f7006100867298a9514e6102434f85a9129203a4055401980060e34180806105be002400285f9002e293c05982f6802f0e34001830100c2001400085f915de02540c68485041d004e1c6800300160c040308001031e004c0008003001600245348721122a1e74002818f0812245c3cd8913161e255c1c6830100c20b7c1ee81350eea0e6400a8a6504f62dc40b785af04b21a742b7807b0dfa059a00ac38d0602022c577401380121c8448a879d12162fdc4898b0f14d2255c0028a5f0b520a844a4808d28d6102c07e801314ca011c0834013800a2bbc33780951b4a121411a400b8006002c3bc82a2801b0e2c001400b800600144458003000a000449f8721121a245448b8b970f3a1e6c0d38745071a0c0453383c11ec24b3c2c380bf08121f6c017869f188205e44d7806900164f9c5018465081e399c6ca400b841e248c00983b91d5d000e00581a5002e000c00685f500160064000801514da28dc3928587121a2e5c60a84fd07c23fdc75281e10cb61974188805f06ee4e8a00bc00b034a0064001800d18ca002c33c86f5000200545368a210e4a161c4868913122a2e5c5eb8b0f0f3a13f41e083e11fee38e475281e11532196c1108a5d1782091c21c843b05ca189401e85e6801b002c00c80030002005c3a4800c802f069433c86f50e8225dc5368a91146e02e49678587121a033c14e8e5107060fc4227400d80160694005844d0016000c000838d18820c042c2800d002a29b46d88cc9141202fc3ed93e712460dcc3418179038e1282006c019000631042c28301071a002c33c86f5000200544bb8a6d152216ac2d787251ca233247298915122e0fc405f879d0f361f6c197800d089e2dc479c817f037a248c1a08a08802b1d04005c021064e000400c8003002a008400580231a8619743a18b17002d008e33e80030cf2006437a80011496253c51d8a230e4a24344858915122e2e5c60a8b8d158e2fdc3ce879b211a400c8f2833b004e085c0118a4320fa0c2c1138a0d005219743b195d50d7e10d4003831d097e200a014c725122e1e6c02540238d920bd2005c5f50016039432d8ea707be5094a948e4d006d005600a802906d2008600c80030042000c00c8115252a22cc042802300822fcc14684f527a9010694a8371050e00dc3aa4023822a4a54011828708b900f625a80b0804310ac1ef8021139e0212011c02308c600de22b806a802b000c33c80190dea000400a897714da2a44392890d122e2e5c3cd80370cfa292c5b8803d1ec6113a01ec1bb06fa0f4a01bc725121a30545cb89770cf20d4401e8a37216e1e043f987fb04350056001867900321bd40008037002a19f4aa88725122e1e6c4868b9701d61d0c5208051144500561d380030032010401b86790dea010c00a804480a33d8c5b890b7089d00560018019022a1c9448b879b12162fdc5638b8d0cf21bd40138af706760c2c077804b0ec61a94966825f010a02f405f8cc90b0a0054010929506de1c248b7404b8b6e16e412480790fb220a40e781bd0bc2)) (q (ReplayFast.packedGroup 6 0x4e00180050016013c392890d172e004c00687590b0e13f41f080230e4a24345cb80970e8a0072011c00d0be6002c00186db00ca3fda00ec725121a2e5c2c384fd122a1e741e08bcd12162b1c4898e6b0c362a6c204805907c2124c2468f8514ad004e00080030026006423c8a66803300342f9800b0006000436d8353211e5094279805e8027000c0008a6912ae1c944858bf7001a17cc0028a5f0b5200942928a4d0816192431c86db0db10036006800309ee00340f9801300060014000800b009e0a6410382670b0e0b84024801b003223241e0840901390066133801b00920b845cb8745053a1a7c57684fd06f215bc1db8365102e089c13e81ca8027000c00680010016013c0098003001a13da009c267002620e445388c911fa001413385870032006e0678385205d006614c800504ce161c20483c10032186c0f982e10eb20e7c33c86db00b21a74246856f0526096404483a3191d006614c800504ce161c20483c103e60b8413c83550a4a102c1cf8da5042e15bc1088338802700142c381f3172e025c7eb8aed09fa0a4c0f98365182a1e041db839f0db617e434582750396085c10c863b0cae0b8a006c00b00060004009800c802f0be448a879d122639ac0fc801709ce17b400c86fe8027002433c804f000a1c94075890d1226242c48a8b97161e2b1c3ce80130036025c00e8a8d1512161c1e08409061640940388c05063a05bc81182f3044e16a41128622803b006c392890d172e3d8404b89150f3a244c5878c150f02161c1e08057204a13f401588f307d21a84204848b13ce0e8c1118bba8037298c5328a6900361c9448b879b122a1e740dd858b10ed006e392890b158e0c2c4868c150f0224543ce801b081205bc2d7818680371c9448a879d121a30543c0890b158e0c2c48b879b092a158400d80751a061bf403d401b83f224543ce89131cd60be427386ff0bde00661e583cd068d004e0098725121a2e5c002858709fa1d2402780970db6186c48a879d12162fdc07580090782006c5468a410812008453887590cf21c944858ac70c36016448b879b122639ac2498019079e04dc0a183c9003a2eca010c587081213f42d489491afe465c00381ee80371c9448a879d078224345cb858709fa409496780970bf230540758f6107d20d943c081d900ae006c4798725121a2e5c7b08587122a1e7448586790d421a2c204827504b2088c3df40138bf21b6c39289150f3a242c5fb891317ae03ac0028a630e9228ec0098a5f160e00641cc934722ca1e0c0ef40198db62c1c2fc828b063e077a009c00914d217e436d80050b5225242058da50c72085c0368bbb0cae0e8c52684110325003600c800b0006013c00280010e4a24344898915172e3054587879d001a004c5e68097034e1d142c3801f15162a4c81284fd15360f043c08f6107d21024245400d8e4a242c563890d172e1b645e68745001a2a2c53a830b00a500660058003009e001400c8013034e1d142c3801f12d62a2c54d8e5319921c9452b82fd019e03344898e51005a2f5c1f883491435006630d800b0006013c00280010db200363a2858712d62a2c53a8e531992394481287250b52033c1f883e906ca24547d28bb30f3a0e0c6be820d010247b2005c00b000614cc00c8003001a0e3418080210116312a00cc003000a002c296801900060084004800b053207cc10380050002099c2c3800d05c20e34180806105be0f7409a91e10eea003c1cc802305c6009c149802901160562014c2e3049e0bac95b8145065d009e2c38fd70486491a011c00300420c041c68061001a0b7c1ee813523c2003c252877507320d44004800b053207cc002800104ce161c170830d0046093c0de81c30526109401384e103be14fc06d88951e7613341da87db099e137c0f085f100d6235c469815f07e21e6c03f803a804f0e3445981fb0455007e3bc83b08033002c001800104ce003401080090db617e400c801f012607b200fc5f9007218ec38e8251251500662fc86db047a31540048299000a161c0f9829305a2026a00bc5ab097500360058003000a005c296800b0006001400082670b0e09e41aa8da7049e0e34180800d045a0a6417182ef004217d40308ae500320b7c0f0820700b608845f282470732263a00bc00b00060014000826706aa07cc01382e30042002414c8017040e08842c382e100921a7c0b788cb1b26203c27e86032395005e0058003004200142968003001607cc00f8293000a0004133858704f20d546d3824f18be005c24280d50fb5009e00582790006001400082670b0e0d546d3824f0a5a008e1a0838d06024f9c19681fb01a90086005839e803f002c00180050002099c2c3827906aa2b847d3820709b60a641c5807c802b4f6c532400b8006002c0028001002a00242fa8019003e008c01087211226242c5eb8ac70b0e39441f08ff703c208245c3874903ea290a011c003000a007c000800b002a0064004860100460394390890d121624544318ac717ee1e742c392cf1ca20f8432c8ff708e6082411c94e3086a25240468d7d0b52325c1ed818b0146119c2b2816507ea1d240a087ef10dd008e0018005003e00040058015003217d41868351071a0c0462081d7031a0184572858505be003c392820304123324344805b08f624344858915014202fc2398be500d6) (q (ReplayFast.packedGroup 5 0xe6c8178021202220e442a88c91a76468400883d10812099412c82ed0fae02ac2d490ea801b004c00685f50006002c02780050002001c133858700360a64170835103ae005481780cd018e093c010883910aa229c46488fd0782102400b805505360bb409b83d1035e0e641d1814304ca1fa443287d70282007429080190612040410392e70ee21dd419e800f0d4a0884082826106da0b8c0a38276803b01540028587081219e4170827906aa35fc6be85250526102c00e820726e2106c0f384750622129c2b2401d8bea1b6c3248ce904b9005e0038003000a0004133858708120f0433c800b009e006c170800d0c02005c290801d03f2121c94a801e8043000c000800704ce0034005804f172e305427e80330621005600980070532005446480030016013c1c18377003f001c00180050002099c2c3800d0cf2002c027801b0c02005c0458836802f0b8413c806f1af9005600680030016013c00380131ac20e0c33c80050002099c2c3801b05c218045cb84fd07c2005414983eb0255005600685f50c1e002c00180050002198c07981b30daa126c4cb91890941004e1cf8007800e00340018d551aa606142c283770012004c005804f000a00042508725090e2ec4486890b003e2e5c60a8bf70db242dc81281330e8a0c440318a751436252420d83be800f002c001804f0e4a24345cb8005002a161c27e83e1122a1e741e08f95182a42dca75890b158e244c5878013001a180400b8ff703c20c441c180070042161c2048383259e031c1e0830b05f20c746be85f11d6a0f2416740218e4a24543ce8587081224345cb84fd259e031c7ca890b17ee2b1c010801d092607e2003c0030016013c392890d182a00345cb8005002a161c27e83e1002653ac00b8ff703c20c441c1837719e217d433c92cf018e24543ce83c1216e242c5638913161e1d6454a8a470616075c0038eb509921294007825f00c1001e01e80070bd6179c256804c802f1c944868b970b0e13f448a879d078242dc4858ac7127e10240998745061601c42498d94802b00340008003000a002c02780130e4a24344898e6b161e24543ce8c1529d629943a28a670bea29a464087491476005c5d981e11fee318c01186a50d12016ca12849904be198c94a836f07320052011c621023e542c3318a4c802f00340008003000a002c02780130e4a24344898e6b122a1e7460a94eb12162b1c532830b0e8a299c5348c8106ee0e141c187550b0a10240b785a70b5216bc52f82f9002e099404585f10f4606f41e683c913f212bc83e833904a6124c01f861d087e2932009c00d000617cc0d58012803b1f54144810122b9) (ReplayFast.packedGroup 1 0x60014003800100120b4a000c0070532000c002800104ce0b84005804f0b0e004c00680e706f2))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2115161 : (runProg 6 (evenMask 217) (s2115161,get4 s2115161 0) p2115161).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h27 h28 h32 h44 h48 h52 h54 h58 h59 h61 h64 h91 h97 h122 h123 h125 h126
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2115161 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3496,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z878,Z4026,Z878,Z878⟩,(R Z1741 u97 97),Z2541⟩,⟨⟨(R u71 Z308 71),Z3656,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1034,Z4135,Z1034,Z1034⟩,(R (R Z1900 u69 69) u97 97),Z2738⟩,⟨⟨Z496,Z3829,Z496,Z496⟩,(R u121 Z1249 121),(R (R (R Z2141 u41 41) u44 44) u58 58),Z2890⟩,⟨⟨(R u70 Z676 70),Z3943,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1487,(R Z2327 u125 125),Z3317⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3545,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u27 Z907 27),Z4047,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1769,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨Z368,Z3713,Z368,Z368⟩,⟨(R u6 Z1069 6),Z4162,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u70 Z1949 70),(R (R u54 Z2777 54) u62 62)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3870,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1300,Z2170,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z723 71),Z3965,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1538 32),(R u126 Z2372 126),Z3352⟩⟩,⟨⟨⟨Z163,Z3579,Z163,Z163⟩,⟨Z954,Z4083,Z954,Z954⟩,(R (R Z1823 u44 44) u52 52),(R Z2645 u123 123)⟩,⟨⟨Z424,Z3754,Z424,Z424⟩,(R u7 Z1118 7),(R u71 Z1997 71),Z2824⟩,⟨⟨(R Z601 u5 5),Z3902,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1415,Z2251,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3983,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R Z1584 u96 96),Z2399,Z3390⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3623,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z994,Z4114,Z994,Z994⟩,Z1841,Z2688⟩,⟨⟨Z460,Z3784,Z460,Z460⟩,Z1158,Z2049,Z2846⟩,⟨⟨(R u6 Z635 6),Z3922,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1459,(R u61 Z2279 61),Z3231⟩,⟨⟨Z845,Z4005,Z845,Z845⟩,Z1693,(R u48 Z2439 48),Z3436⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3505,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z886,Z4031,Z886,Z886⟩,Z1745,Z2571⟩,⟨⟨(R u71 Z312 71),Z3663,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1041,Z4147,Z1041,Z1041⟩,(R u6 Z1912 6),(R (R Z2747 u118 118) u125 125)⟩,⟨⟨(R Z521 u91 91),Z3854,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u121 Z1261 121),Z2148,Z2903⟩,⟨⟨(R u7 Z688 7),Z3947,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1512,(R u48 Z2331 48),Z3321⟩⟩,⟨⟨⟨Z88,Z3550,Z88,Z88⟩,⟨(R u27 Z916 27),Z4053,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1780,Z2621⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3719,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R u54 (R u6 Z1076 6) 54),(R u7 Z1965 7),Z2808⟩,⟨⟨Z563,Z3880,Z563,Z563⟩,Z1309,(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u71 Z730 71),Z3969,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1543 32),(R u48 Z2383 48),Z3359⟩⟩,⟨⟨⟨Z189,Z3594,Z189,Z189⟩,⟨(R (R Z975 u28 28) u52 52),Z4087,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1828,Z2676⟩,⟨⟨Z433,Z3759,Z433,Z433⟩,(R u7 Z1130 7),(R u71 Z2003 71),Z2833⟩,⟨⟨Z610,Z3906,Z610,Z610⟩,(R (R Z1422 u91 91) u96 96),Z2258,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨(R u1 Z798 1),Z3991,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1590 32),Z2420,Z3412⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3632,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z998,Z4119,Z998,Z998⟩,Z1847,Z2692⟩,⟨⟨Z469,Z3791,Z469,Z469⟩,(R u32 Z1172 32),(R Z2063 u112 112),Z2853⟩,⟨⟨(R u6 Z648 6),Z3928,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1466,Z2304,Z3247⟩,⟨⟨Z852,Z4009,Z852,Z852⟩,Z1701,(R u48 (R Z2457 u44 44) 48),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3512,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z895,Z4037,Z895,Z895⟩,Z1751,(R (R Z2589 u118 118) u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3689,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1051 u69 69),Z4152,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u6 Z1923 6),(R Z2752 u125 125)⟩,⟨⟨Z527,Z3861,Z527,Z527⟩,(R (R (R Z1291 u25 25) u28 28) u58 58),Z2156,(R Z2909 u118 118)⟩,⟨⟨(R u7 Z697 7),Z3955,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u126 Z1517 126),(R u48 Z2340 48),Z3328⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3568,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z931,Z4058,Z931,Z931⟩,(R Z1796 u97 97),Z2627⟩,⟨⟨(R u65 Z403 65),Z3733,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u70 Z1091 70),(R u7 Z1976 7),Z2812⟩,⟨⟨Z574,Z3884,Z574,Z574⟩,(R Z1319 u122 122),Z2205,Z3098⟩,⟨⟨(R u32 Z745 32),Z3973,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u27 Z1547 27),(R u48 Z2387 48),Z3376⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3613,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z985,Z4104,Z985,Z985⟩,Z1832,Z2680⟩,⟨⟨Z442,Z3763,Z442,Z442⟩,(R u71 Z1144 71),(R u48 Z2016 48),Z2837⟩,⟨⟨Z618,Z3912,Z618,Z618⟩,Z1428,Z2265,(R u126 (R (R (R Z3206 u118 118) u122 122) u125 125) 126)⟩,⟨⟨(R u65 Z826 65),Z3995,(R u65 Z826 65),(R u65 Z826 65)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2425,Z3420⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3642,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1002,Z4125,Z1002,Z1002⟩,Z1851,Z2696⟩,⟨⟨(R u27 Z477 27),Z3816,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1186,(R u121 Z2102 121),Z2857⟩,⟨⟨Z656,Z3932,Z656,Z656⟩,(R Z1478 u125 125),Z2311,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z860,Z4015,Z860,Z860⟩,Z1710,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3456⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3519,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u27 Z900 27),Z4042,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1758,(R (R Z2593 u118 118) u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3707,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1056 u69 69),Z4157,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u70 Z1938 70),(R u54 Z2759 54)⟩,⟨⟨Z538,Z3865,Z538,Z538⟩,(R (R Z1295 u28 28) u58 58),(R Z2166 u122 122),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z714 71),Z3959,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1534,(R u126 Z2361 126),Z3337⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3574,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z949 u91 91),Z4078,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1803,(R Z2641 u123 123)⟩,⟨⟨(R u65 Z411 65),Z3746,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1105 u118 118),(R u71 Z1988 71),Z2817⟩,⟨⟨Z578,Z3897,Z578,Z578⟩,(R (R (R u27 (R Z1344 u25 25) 27) u28 28) u59 59),(R Z2219 u123 123),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u48 Z752 48),Z3979,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1576,(R u48 Z2392 48),Z3384⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3617,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z990,Z4109,Z990,Z990⟩,Z1836,Z2684⟩,⟨⟨Z453,Z3778,Z453,Z453⟩,(R u71 Z1152 71),(R u48 Z2025 48),Z2841⟩,⟨⟨(R Z627 u69 69),Z3918,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1449 u25 25),(R Z2272 u112 112),Z3211⟩,⟨⟨(R u65 Z834 65),Z4001,(R u65 Z834 65),(R u65 Z834 65)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R Z2431 u112 112),Z3427⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3651,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1011,Z4129,Z1011,Z1011⟩,Z1880,Z2700⟩,⟨⟨(R u27 Z484 27),Z3825,(R u27 Z484 27),(R u27 Z484 27)⟩,(R Z1210 u96 96),Z2117,(R u54 Z2863 54)⟩,⟨⟨(R u70 Z668 70),Z3938,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1482 32),Z2320,(R u126 Z3292 126)⟩,⟨⟨Z872,Z4021,Z872,Z872⟩,Z1730,(R u121 Z2525 121),Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3498,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z880,Z4027,Z880,Z880⟩,(R Z1742 u97 97),(R u54 Z2560 54)⟩,⟨⟨(R u71 Z309 71),Z3658,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1035,Z4136,Z1035,Z1035⟩,(R (R Z1901 u69 69) u97 97),Z2739⟩,⟨⟨Z504,Z3830,Z504,Z504⟩,(R u121 Z1251 121),(R (R Z2143 u44 44) u58 58),Z2891⟩,⟨⟨(R u70 Z677 70),Z3944,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1492 32),(R Z2328 u125 125),Z3318⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3546,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u27 Z909 27),Z4049,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1772,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨(R u1 Z370 1),Z3715,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1071 6),Z4164,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1952 u118 118),(R (R u54 Z2778 54) u62 62)⟩,⟨⟨Z556,Z3871,Z556,Z556⟩,Z1301,Z2188,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z726 71),Z3966,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 (R u27 Z1539 27) 32),(R u126 Z2374 126),Z3353⟩⟩,⟨⟨⟨Z164,Z3589,Z164,Z164⟩,⟨Z957,Z4084,Z957,Z957⟩,(R (R Z1824 u44 44) u52 52),(R Z2646 u123 123)⟩,⟨⟨Z425,Z3756,Z425,Z425⟩,(R u7 Z1120 7),(R u71 Z1999 71),Z2829⟩,⟨⟨(R Z602 u5 5),Z3903,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1416,Z2252,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3984,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R (R Z1585 u91 91) u96 96),Z2401,Z3405⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3625,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z995,Z4116,Z995,Z995⟩,Z1844,Z2689⟩,⟨⟨Z463,Z3786,Z463,Z463⟩,Z1163,(R Z2059 u112 112),Z2847⟩,⟨⟨(R u6 Z638 6),Z3925,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1460,(R u61 Z2292 61),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z847,Z4006,Z847,Z847⟩,Z1695,(R u48 Z2444 48),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3508,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z889,Z4032,Z889,Z889⟩,Z1746,Z2577⟩,⟨⟨(R u71 Z313 71),Z3668,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1043,Z4148,Z1043,Z1043⟩,(R u6 Z1918 6),(R (R Z2748 u118 118) u125 125)⟩,⟨⟨(R Z524 u91 91),Z3858,(R Z524 u91 91),(R Z524 u91 91)⟩,(R Z1263 u91 91),Z2150,(R Z2906 u118 118)⟩,⟨⟨(R u7 Z691 7),Z3948,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1513,(R u48 Z2333 48),Z3322⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3563,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z921,Z4054,Z921,Z921⟩,Z1789,Z2623⟩,⟨⟨(R u65 Z396 65),Z3721,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u54 (R u6 Z1077 6) 54),(R u7 Z1967 7),Z2809⟩,⟨⟨Z567,Z3881,Z567,Z567⟩,Z1312,(R (R Z2195 u44 44) u59 59),Z3095⟩,⟨⟨(R u71 Z732 71),Z3970,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1544 32),(R u48 Z2384 48),Z3372⟩⟩,⟨⟨⟨Z190,Z3599,Z190,Z190⟩,⟨(R (R Z976 u28 28) u52 52),Z4089,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1829,Z2677⟩,⟨⟨Z434,Z3760,Z434,Z434⟩,Z1132,(R u71 Z2004 71),Z2834⟩,⟨⟨Z612,Z3907,Z612,Z612⟩,(R (R Z1423 u91 91) u96 96),Z2259,(R (R u61 Z3129 61) u62 62)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3992,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,(R u32 Z1595 32),Z2421,Z3413⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3633,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z999,Z4120,Z999,Z999⟩,Z1848,Z2693⟩,⟨⟨Z472,Z3792,Z472,Z472⟩,(R u32 Z1174 32),(R u121 Z2093 121),Z2854⟩,⟨⟨(R u6 Z650 6),Z3929,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1468,Z2306,Z3257⟩,⟨⟨Z854,Z4010,Z854,Z854⟩,Z1704,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3514,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z896,Z4038,Z896,Z896⟩,Z1752,(R Z2590 u118 118)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3690,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1053 u69 69),Z4153,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u54 (R u6 Z1924 6) 54),(R u54 Z2754 54)⟩,⟨⟨Z528,Z3862,Z528,Z528⟩,(R (R (R Z1292 u25 25) u28 28) u58 58),Z2158,Z2910⟩,⟨⟨(R u7 Z703 7),Z3956,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u126 Z1525 126),(R u48 Z2342 48),Z3331⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3569,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z937,Z4059,Z937,Z937⟩,(R Z1798 u97 97),Z2632⟩,⟨⟨(R u65 Z405 65),Z3735,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1095 70),(R u7 Z1977 7),Z2813⟩,⟨⟨Z575,Z3885,Z575,Z575⟩,(R Z1320 u122 122),Z2211,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u48 Z746 48),Z3974,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u27 Z1552 27),(R u48 Z2388 48),Z3378⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3614,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z986,Z4106,Z986,Z986⟩,Z1833,Z2681⟩,⟨⟨Z443,Z3764,Z443,Z443⟩,(R u71 Z1146 71),(R u48 Z2019 48),Z2838⟩,⟨⟨Z619,Z3915,Z619,Z619⟩,(R u61 Z1432 61),Z2269,(R u126 (R (R Z3207 u122 122) u125 125) 126)⟩,⟨⟨(R u65 Z828 65),Z3996,(R u65 Z828 65),(R u65 Z828 65)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2427,Z3422⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3644,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1003,Z4126,Z1003,Z1003⟩,Z1852,Z2697⟩,⟨⟨Z478,Z3817,Z478,Z478⟩,Z1190,(R u121 Z2106 121),Z2858⟩,⟨⟨(R u70 Z661 70),Z3933,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1479 u125 125),Z2313,(R Z3261 u125 125)⟩,⟨⟨Z863,Z4016,Z863,Z863⟩,Z1715,(R u121 Z2516 121),Z3477⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3521,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z902,Z4043,Z902,Z902⟩,Z1760,Z2594⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3708,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1057,Z4158,Z1057,Z1057⟩,(R u70 Z1940 70),(R u54 Z2760 54)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3866,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1296,(R Z2167 u122 122),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z717 71),Z3960,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 (R u27 Z1535 27) 32),Z2362,Z3339⟩⟩,⟨⟨⟨Z141,Z3575,Z141,Z141⟩,⟨(R Z950 u91 91),Z4079,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1812,(R Z2642 u123 123)⟩,⟨⟨(R u65 Z412 65),Z3749,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1110,(R u71 Z1991 71),Z2818⟩,⟨⟨Z579,Z3898,Z579,Z579⟩,(R (R (R u27 (R Z1345 u25 25) 27) u28 28) u59 59),(R Z2220 u123 123),(R Z3103 u123 123)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3980,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R (R Z1581 u91 91) u96 96),Z2393,Z3385⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3618,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z991,Z4110,Z991,Z991⟩,Z1837,Z2685⟩,⟨⟨Z454,Z3780,Z454,Z454⟩,(R u71 Z1153 71),(R u48 Z2028 48),Z2843⟩,⟨⟨(R Z628 u69 69),Z3919,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1455,(R Z2274 u112 112),(R u61 Z3225 61)⟩,⟨⟨(R u65 Z835 65),Z4002,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u1 Z1644 1),(R Z2432 u112 112),Z3432⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3652,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1027 u5 5),Z4131,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1881,(R u61 (R u54 Z2702 54) 61)⟩,⟨⟨(R u27 Z486 27),Z3826,(R u27 Z486 27),(R u27 Z486 27)⟩,(R Z1213 u96 96),Z2135,Z2869⟩,⟨⟨(R u70 Z670 70),Z3940,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1483 32),(R Z2323 u125 125),Z3295⟩,⟨⟨Z873,Z4022,Z873,Z873⟩,Z1731,(R u121 Z2529 121),Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3500,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,Z4028,Z882,Z882⟩,(R Z1743 u97 97),(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨(R u71 Z310 71),Z3660,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1037,Z4137,Z1037,Z1037⟩,(R (R Z1903 u69 69) u97 97),Z2742⟩,⟨⟨Z507,Z3831,Z507,Z507⟩,(R u121 Z1252 121),Z2144,Z2894⟩,⟨⟨(R u70 Z679 70),Z3945,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1493 32),Z2329,Z3319⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3547,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z911,Z4051,Z911,Z911⟩,Z1777,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u1 Z373 1),Z3716,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4166,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1958,Z2806⟩,⟨⟨Z561,Z3872,Z561,Z561⟩,Z1303,(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z727 71),Z3967,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 (R u27 Z1540 27) 32),(R Z2377 u112 112),Z3355⟩⟩,⟨⟨⟨Z187,Z3591,Z187,Z187⟩,⟨Z963,Z4085,Z963,Z963⟩,(R (R Z1825 u44 44) u52 52),Z2674⟩,⟨⟨Z428,Z3757,Z428,Z428⟩,(R u7 Z1127 7),(R u71 Z2000 71),Z2830⟩,⟨⟨(R Z604 u5 5),Z3904,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1417,Z2253,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨Z792,Z3987,Z792,Z792⟩,(R Z1586 u91 91),Z2408,Z3408⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3627,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z996,Z4117,Z996,Z996⟩,Z1845,Z2690⟩,⟨⟨Z466,Z3787,Z466,Z466⟩,(R u32 Z1168 32),(R Z2061 u112 112),Z2849⟩,⟨⟨(R u6 Z644 6),Z3926,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1462,(R Z2298 u41 41),Z3245⟩,⟨⟨Z849,Z4007,Z849,Z849⟩,Z1696,(R u48 Z2450 48),Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3509,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z892,Z4034,Z892,Z892⟩,Z1748,Z2583⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3670,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1045,Z4149,Z1045,Z1045⟩,(R u6 Z1920 6),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R Z525 u91 91),Z3859,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1269,Z2152,(R Z2907 u118 118)⟩,⟨⟨(R u7 Z694 7),Z3951,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u126 Z1514 126),Z2334,Z3323⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3564,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z925,Z4056,Z925,Z925⟩,(R Z1794 u97 97),Z2624⟩,⟨⟨(R u65 Z399 65),Z3722,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1086 70),(R u7 Z1968 7),Z2810⟩,⟨⟨Z568,Z3882,Z568,Z568⟩,(R Z1317 u122 122),Z2201,Z3096⟩,⟨⟨Z735,Z3971,Z735,Z735⟩,(R u27 Z1545 27),(R u48 Z2385 48),Z3373⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3602,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R (R Z977 u28 28) u52 52),Z4102,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1830,Z2678⟩,⟨⟨Z437,Z3761,Z437,Z437⟩,(R u71 Z1139 71),Z2005,Z2835⟩,⟨⟨Z613,Z3908,Z613,Z613⟩,(R (R Z1424 u91 91) u96 96),Z2263,(R u126 Z3200 126)⟩,⟨⟨(R u65 Z821 65),Z3993,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1601 32),Z2422,Z3415⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3635,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1000,Z4122,Z1000,Z1000⟩,Z1849,Z2694⟩,⟨⟨Z473,Z3810,Z473,Z473⟩,(R u32 Z1178 32),(R u121 Z2096 121),Z2855⟩,⟨⟨(R u6 Z651 6),Z3930,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1476 u125 125),Z2307,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z856,Z4013,Z856,Z856⟩,Z1705,(R (R u48 Z2459 48) u64 64),Z3446⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3515,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z897,Z4039,Z897,Z897⟩,Z1754,(R Z2591 u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3692,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1054 u69 69),Z4154,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u54 (R u6 Z1925 6) 54),(R u54 Z2756 54)⟩,⟨⟨Z529,Z3863,Z529,Z529⟩,(R (R (R Z1293 u25 25) u28 28) u58 58),Z2161,(R Z2911 u118 118)⟩,⟨⟨(R u7 Z704 7),Z3957,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u126 Z1526 126),(R Z2354 u62 62),Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3570,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z945 u91 91),Z4060,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1799,Z2636⟩,⟨⟨(R u65 Z408 65),Z3742,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u70 Z1097 70),(R u7 Z1978 7),Z2814⟩,⟨⟨Z576,Z3886,Z576,Z576⟩,(R Z1321 u122 122),Z2214,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3977,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u27 Z1553 27),(R u48 Z2389 48),Z3380⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3615,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z987,Z4107,Z987,Z987⟩,Z1834,Z2682⟩,⟨⟨Z450,Z3775,Z450,Z450⟩,(R u71 Z1148 71),(R u48 Z2022 48),Z2839⟩,⟨⟨Z622,Z3916,Z622,Z622⟩,(R u61 Z1437 61),(R Z2270 u112 112),(R u126 (R (R (R Z3209 u118 118) u122 122) u125 125) 126)⟩,⟨⟨(R u65 Z830 65),Z3997,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R u32 Z1611 32) u64 64),(R Z2429 u112 112),Z3424⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3645,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1004,Z4127,Z1004,Z1004⟩,(R Z1875 u5 5),Z2698⟩,⟨⟨(R u27 Z480 27),Z3823,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1196,(R u121 Z2109 121),Z2859⟩,⟨⟨(R u70 Z664 70),Z3934,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1480 u125 125),Z2315,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z866,Z4018,Z866,Z866⟩,Z1716,(R u121 Z2519 121),Z3479⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3524,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u27 Z903 27),Z4044,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1763,Z2613⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3710,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1060 6),Z4159,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u70 Z1944 70),(R u54 Z2765 54)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3867,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1297,(R Z2168 u122 122),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z720 71),Z3961,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1536 32),(R u126 Z2363 126),Z3341⟩⟩,⟨⟨⟨Z161,Z3577,Z161,Z161⟩,⟨Z951,Z4080,Z951,Z951⟩,(R (R Z1820 u44 44) u52 52),Z2643⟩,⟨⟨Z417,Z3752,Z417,Z417⟩,(R u7 Z1113 7),(R u71 Z1993 71),Z2819⟩,⟨⟨Z580,Z3900,Z580,Z580⟩,(R (R (R u27 (R Z1346 u25 25) 27) u28 28) u59 59),(R Z2221 u123 123),(R Z3104 u122 122)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3981,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R (R Z1582 u91 91) u96 96),Z2394,Z3386⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3619,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z992,Z4112,Z992,Z992⟩,Z1839,Z2686⟩,⟨⟨Z457,Z3782,Z457,Z457⟩,(R u71 Z1155 71),Z2034,Z2844⟩,⟨⟨(R Z631 u69 69),Z3920,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1456,(R Z2275 u112 112),(R u61 Z3226 61)⟩,⟨⟨(R u65 Z837 65),Z4003,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u1 Z1647 1),(R Z2433 u112 112),Z3433⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3653,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1028 u5 5),Z4133,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1886,(R u61 Z2714 61)⟩,⟨⟨(R u27 Z490 27),Z3827,(R u27 Z490 27),(R u27 Z490 27)⟩,(R Z1214 u96 96),(R (R (R Z2138 u41 41) u44 44) u58 58),(R u54 Z2875 54)⟩,⟨⟨(R u70 Z673 70),Z3941,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1484 32),(R Z2325 u125 125),(R u126 Z3301 126)⟩,⟨⟨Z875,Z4023,Z875,Z875⟩,Z1733,(R u121 Z2532 121),Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3501,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z884,Z4029,Z884,Z884⟩,(R Z1744 u97 97),Z2570⟩,⟨⟨(R u71 Z311 71),Z3661,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1039,Z4139,Z1039,Z1039⟩,Z1905,Z2745⟩,⟨⟨Z513,Z3832,Z513,Z513⟩,(R u121 Z1260 121),Z2147,Z2902⟩,⟨⟨Z686,Z3946,Z686,Z686⟩,(R Z1506 u62 62),(R u48 Z2330 48),Z3320⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3548,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z913 27),Z4052,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1778,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u1 Z379 1),Z3718,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1074 6),(R u7 Z1962 7),Z2807⟩,⟨⟨Z562,Z3875,Z562,Z562⟩,Z1307,(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u71 Z729 71),Z3968,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 (R u27 Z1541 27) 32),Z2382,Z3357⟩⟩,⟨⟨⟨Z188,Z3593,Z188,Z188⟩,⟨(R (R Z973 u28 28) u52 52),Z4086,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1827,Z2675⟩,⟨⟨Z431,Z3758,Z431,Z431⟩,(R u7 Z1129 7),(R u71 Z2002 71),Z2832⟩,⟨⟨Z609,Z3905,Z609,Z609⟩,Z1421,Z2257,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨(R u1 Z795 1),Z3988,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1589 32),Z2419,Z3410⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3629,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z997,Z4118,Z997,Z997⟩,Z1846,Z2691⟩,⟨⟨Z468,Z3789,Z468,Z468⟩,Z1170,(R Z2062 u112 112),Z2850⟩,⟨⟨(R u6 Z647 6),Z3927,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1465,Z2303,Z3246⟩,⟨⟨Z850,Z4008,Z850,Z850⟩,Z1698,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3510,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z894,Z4036,Z894,Z894⟩,Z1749,(R (R Z2588 u118 118) u122 122)⟩,⟨⟨Z315,Z3683,Z315,Z315⟩,⟨Z1048,Z4150,Z1048,Z1048⟩,(R u54 (R u6 Z1921 6) 54),(R (R Z2751 u118 118) u125 125)⟩,⟨⟨(R Z526 u91 91),Z3860,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1286,Z2154,(R Z2908 u118 118)⟩,⟨⟨(R u7 Z695 7),Z3952,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u126 Z1516 126),Z2336,Z3327⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3566,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z4057,Z928,Z928⟩,(R Z1795 u97 97),Z2626⟩,⟨⟨(R u65 Z402 65),Z3724,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u70 Z1089 70),(R u7 Z1971 7),Z2811⟩,⟨⟨Z569,Z3883,Z569,Z569⟩,(R Z1318 u122 122),Z2203,Z3097⟩,⟨⟨Z739,Z3972,Z739,Z739⟩,(R u27 Z1546 27),(R u48 Z2386 48),Z3375⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3603,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z979,Z4103,Z979,Z979⟩,Z1831,Z2679⟩,⟨⟨Z440,Z3762,Z440,Z440⟩,(R u71 Z1142 71),Z2011,Z2836⟩,⟨⟨Z616,Z3911,Z616,Z616⟩,(R (R Z1426 u91 91) u96 96),Z2264,(R u126 (R (R (R Z3205 u118 118) u122 122) u125 125) 126)⟩,⟨⟨(R u65 Z824 65),Z3994,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 (R Z1608 u28 28) 32),Z2424,Z3417⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3641,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1001,Z4123,Z1001,Z1001⟩,Z1850,Z2695⟩,⟨⟨Z474,Z3811,Z474,Z474⟩,(R u32 Z1181 32),(R u121 Z2100 121),Z2856⟩,⟨⟨(R u6 Z653 6),Z3931,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1477 u125 125),Z2309,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z858,Z4014,Z858,Z858⟩,Z1707,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3449⟩⟩⟩,⟨⟨⟨⟨Z35,Z3517,Z35,Z35⟩,⟨Z898,Z4041,Z898,Z898⟩,Z1757,(R (R Z2592 u118 118) u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3696,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1055 u69 69),Z4155,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u70 Z1935 70),(R u54 Z2757 54)⟩,⟨⟨Z532,Z3864,Z532,Z532⟩,(R (R Z1294 u25 25) u58 58),(R Z2164 u122 122),(R u121 Z2942 121)⟩,⟨⟨(R u7 Z706 7),Z3958,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1528 u96 96),Z2360,Z3335⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3572,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z948 u91 91),Z4062,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1800,Z2639⟩,⟨⟨(R u65 Z409 65),Z3745,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u70 Z1100 70),Z1979,Z2815⟩,⟨⟨Z577,Z3896,Z577,Z577⟩,(R u27 Z1339 27),(R Z2217 u123 123),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u32 Z751 32),Z3978,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1575,(R u48 Z2390 48),Z3382⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3616,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z988,Z4108,Z988,Z988⟩,Z1835,Z2683⟩,⟨⟨Z451,Z3776,Z451,Z451⟩,(R u71 Z1150 71),Z2023,Z2840⟩,⟨⟨Z625,Z3917,Z625,Z625⟩,(R u61 Z1444 61),(R Z2271 u112 112),(R u126 (R (R Z3210 u118 118) u122 122) 126)⟩,⟨⟨(R u65 Z832 65),Z3998,(R u65 Z832 65),(R u65 Z832 65)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R Z2430 u112 112),Z3425⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3647,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1005,Z4128,Z1005,Z1005⟩,(R Z1876 u5 5),Z2699⟩,⟨⟨Z481,Z3824,Z481,Z481⟩,Z1202,(R Z2112 u97 97),(R u54 Z2862 54)⟩,⟨⟨(R u70 Z667 70),Z3937,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1481,Z2317,(R u126 Z3291 126)⟩,⟨⟨Z868,Z4020,Z868,Z868⟩,Z1718,(R u121 Z2523 121),Z3486⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3540,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z905,Z4045,Z905,Z905⟩,Z1768,(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3712,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1063 6),Z4161,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u70 Z1946 70),(R u54 Z2766 54)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3868,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1298,(R Z2169 u122 122),Z3052⟩,⟨⟨(R u71 Z721 71),Z3962,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1537 32),(R u126 Z2365 126),Z3351⟩⟩,⟨⟨⟨Z162,Z3578,Z162,Z162⟩,⟨Z952,Z4081,Z952,Z952⟩,(R Z1821 u44 44),(R Z2644 u123 123)⟩,⟨⟨Z421,Z3753,Z421,Z421⟩,(R u7 Z1116 7),(R u71 Z1994 71),Z2823⟩,⟨⟨Z583,Z3901,Z583,Z583⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R Z2222 u123 123),(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3982,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R (R Z1583 u91 91) u96 96),Z2395,Z3388⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3620,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z993,Z4113,Z993,Z993⟩,Z1840,Z2687⟩,⟨⟨Z459,Z3783,Z459,Z459⟩,(R u71 Z1156 71),Z2038,Z2845⟩,⟨⟨Z633,Z3921,Z633,Z633⟩,Z1457,Z2276,(R u61 Z3227 61)⟩,⟨⟨Z840,Z4004,Z840,Z840⟩,(R (R Z1661 u41 41) u49 49),(R u48 Z2437 48),Z3434⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3654,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1032,Z4134,Z1032,Z1032⟩,Z1892,(R u61 Z2715 61)⟩,⟨⟨(R u27 Z493 27),Z3828,(R u27 Z493 27),(R u27 Z493 27)⟩,(R Z1215 u96 96),(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u70 Z674 70),Z3942,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1486,(R Z2326 u125 125),(R (R Z3315 u96 96) u112 112)⟩,⟨⟨Z876,Z4025,Z876,Z876⟩,Z1736,(R Z2537 u97 97),Z3495⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2115161 ok2115161)
