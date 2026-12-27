import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2476393 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8389500973) (lf 155653) (lf 155653)) (node (lf 10805813401) (lf 3375473) (lf 10805813401) (lf 10805813401)) (lf 12416639157) (lf 5704933395)) (node (node (lf 647199) (lf 208915598639164) (lf 647199) (lf 647199)) (node (lf 100616656707747) (lf 17046683653) (lf 100616656707747) (lf 100616656707747)) (lf 139100906021045) (lf 122610379350171)) (node (node (lf 47830433718291) (lf 3162391) (lf 47830433718291) (lf 47830433718291)) (node (lf 3288703019) (lf 100065759117336) (lf 3288703019) (lf 3288703019)) (lf 15235342531) (lf 1144036915530088606)) (node (node (lf 10404369013426501156891) (lf 3277117) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 92484965266054652776169490) (lf 128657222615126) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 113813212455107) (lf 128108608643271))) (node (node (node (lf 873787397950718084) (lf 1957999) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15235063971) (lf 3375485) (lf 15235063971) (lf 15235063971)) (lf 12416524441) (lf 121510599237781)) (node (node (lf 401425) (lf 17114718399) (lf 401425) (lf 401425)) (node (lf 31338833174565) (lf 14227767303) (lf 31338833174565) (lf 31338833174565)) (lf 69823216705567) (lf 68725718605901)) (node (node (lf 118208171548823) (lf 3211553) (lf 118208171548823) (lf 118208171548823)) (node (lf 15906250925) (lf 119858042454056) (lf 15906250925) (lf 15906250925)) (lf 14295867589) (lf 6778806339)) (node (node (lf 1946378261) (lf 3195211) (lf 1946378261) (lf 1946378261)) (node (lf 33538930286629) (lf 16644882534) (lf 33538930286629) (lf 33538930286629)) (lf 7315497035) (lf 136904835915945))) (node (node (node (lf 1237127) (lf 140203773485287) (lf 1237127) (lf 1237127)) (node (lf 88253503491431971867082756) (lf 1089543) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 11584834533905444192282) (lf 1540278906820018198)) (node (node (lf 10403094675) (lf 3285391) (lf 10403094675) (lf 10403094675)) (node (lf 97318121808009) (lf 17046683655) (lf 97318121808009) (lf 97318121808009)) (lf 140200551866551) (lf 139103053717661)) (node (node (lf 31338296188949) (lf 3162411) (lf 31338296188949) (lf 31338296188949)) (node (lf 91277957943850287122169894) (lf 138550545711156) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 118211393151171) (lf 15772442787)) (node (node (lf 14832345237) (lf 3539287) (lf 14832345237) (lf 14832345237)) (lf 846776247694688404) (lf 15906611405) (lf 13355938164705535475754))) (node (node (node (lf 9887797121271134814212) (lf 1657385143260282928) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8412526040113556504708) (lf 14227767301) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1548349) (lf 136903762043033)) (node (node (lf 86321931657363) (lf 3260685) (lf 86321931657363) (lf 86321931657363)) (node (lf 10994520702001000833058) (lf 14630469649) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1548449) (lf 52232909938767)) (node (node (lf 119309428007061) (lf 3506485) (lf 119309428007061) (lf 119309428007061)) (node (lf 11215841098488869093392) (lf 126456320278586) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 15638143185) (lf 128108474179749)) (node (node (lf 10805829783) (lf 3391845) (lf 10805829783) (lf 10805829783)) (lf 105015642841255) (lf 16040730831) (lf 1062978719843958954)))) (node (node (node (node (lf 548883) (lf 139104127639781) (lf 548883) (lf 548883)) (node (lf 2885984291) (lf 3482023) (lf 2885984291) (lf 2885984291)) (lf 12416639145) (lf 6107586627)) (node (node (lf 1433745) (lf 16980484317) (lf 1433745) (lf 1433745)) (node (lf 127005875314855) (lf 1105937) (lf 127005875314855) (lf 127005875314855)) (lf 12685058205) (lf 122060556427418)) (node (node (lf 30238650327059) (lf 3375385) (lf 30238650327059) (lf 30238650327059)) (node (lf 4094042157) (lf 119856968712216) (lf 4094042157) (lf 4094042157)) (lf 46734412128323) (lf 6376103969)) (node (node (lf 120407060603027) (lf 3350935) (lf 120407060603027) (lf 120407060603027)) (node (lf 12148170899) (lf 125358956118106) (lf 12148170899) (lf 12148170899)) (lf 129206375243971) (lf 131407143526567))) (node (node (node (lf 303109) (lf 7449960495) (lf 303109) (lf 303109)) (node (lf 12013887651) (lf 3473789) (lf 12013887651) (lf 12013887651)) (lf 9150418326558640242840) (lf 990910679573102740)) (node (node (lf 1450129) (lf 17114833145) (lf 1450129) (lf 1450129)) (node (lf 26940786647049) (lf 14630469639) (lf 26940786647049) (lf 26940786647049)) (lf 11732696719070832476190) (lf 6241820701)) (node (node (lf 118209782145171) (lf 3178789) (lf 118209782145171) (lf 118209782145171)) (node (lf 8707709976289488486564) (lf 16644374568) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8412670172895966150788) (lf 6913024035)) (node (node (lf 4093878293) (lf 3342667) (lf 4093878293) (lf 4093878293)) (node (lf 11363464596172608782356) (lf 138554169589866) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6241755205) (lf 15638241449))) (node (node (node (lf 9739988966106397196292) (lf 140203773485231) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 99517145063587) (lf 1089553) (lf 99517145063587) (lf 99517145063587)) (lf 103916399648923) (lf 122610110881943)) (node (node (lf 12013756563) (lf 3416479) (lf 12013756563) (lf 12013756563)) (node (lf 6789194545579406164104) (lf 11274616849) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551833759) (lf 1135028616763637916)) (node (node (lf 10330428900450345598984) (lf 3309867) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16040468655) (lf 117659958689846) (lf 16040468655) (lf 16040468655)) (lf 8486466157489704943750) (lf 59930162520101)) (node (node (lf 2214846491) (lf 3490139) (lf 2214846491) (lf 2214846491)) (lf 34638441930775) (lf 5436465223) (lf 131407546245347))) (node (node (node (lf 1286277) (lf 811059) (lf 1286277) (lf 1286277)) (node (lf 30239321546787) (lf 14630469637) (lf 30239321546787) (lf 30239321546787)) (lf 68723570860077) (lf 16711884953)) (node (node (lf 117108525670547) (lf 3211535) (lf 117108525670547) (lf 117108525670547)) (node (lf 102815948431523) (lf 15435874321) (lf 102815948431523) (lf 102815948431523)) (lf 4765294659) (lf 69825364451359)) (node (node (lf 7969822186296669536392) (lf 3424567) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11879686313) (lf 139650460008506) (lf 11879686313) (lf 11879686313)) (lf 972891882010476680) (lf 1044961022799544484)) (node (node (lf 12819095707) (lf 3539301) (lf 12819095707) (lf 12819095707)) (lf 855785096552530086) (lf 14966972615) (lf 8389501035)))) (node (node (node (node (lf 1335429) (lf 139104127639725) (lf 1335429) (lf 1335429)) (node (lf 3422871587) (lf 3391859) (lf 3422871587) (lf 3422871587)) (lf 136901614297257) (lf 51132995624981)) (node (node (lf 1695879) (lf 69826438225983) (lf 1695879) (lf 1695879)) (node (lf 127005875364007) (lf 11274616839) (lf 127005875364007) (lf 127005875364007)) (lf 139100905971885) (lf 1810525)) (node (node (lf 84022336846697872777953286) (lf 3162395) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7315365933) (lf 16644243480) (lf 7315365933) (lf 7315365933)) (lf 11953868503918561476612) (lf 1585318752055590944)) (node (node (lf 120409073901723) (lf 3227973) (lf 120409073901723) (lf 120409073901723)) (node (lf 12550824099) (lf 138553095848026) (lf 12550824099) (lf 12550824099)) (lf 129207314800843) (lf 1071984270166999206))) (node (node (node (lf 1351813) (lf 8523735119) (lf 1351813) (lf 1351813)) (node (lf 29139809902627) (lf 3383707) (lf 29139809902627) (lf 29139809902627)) (lf 33539064422427) (lf 990910679573102740)) (node (node (lf 1812111379) (lf 17047716088) (lf 1812111379) (lf 1812111379)) (node (lf 10920724715757726105608) (lf 15435874311) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 17114325179) (lf 68725718556701)) (node (node (lf 7896026202252887867526) (lf 3227943) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228259887) (lf 102266661453876) (lf 4228259887) (lf 4228259887)) (lf 12027664488512300269574) (lf 15504023779)) (node (node (lf 10805813403) (lf 3473749) (lf 10805813403) (lf 10805813403)) (node (lf 101716973740181) (lf 139654889193596) (lf 101716973740181) (lf 101716973740181)) (lf 13758980293) (lf 61030211084387))) (node (node (node (lf 237585) (lf 1144045712696983726) (lf 237585) (lf 237585)) (node (lf 125906229436579) (lf 11274616837) (lf 125906229436579) (lf 125906229436579)) (lf 105015911211163) (lf 122060287959190)) (node (node (lf 46730922074131) (lf 3547567) (lf 46730922074131) (lf 46730922074131)) (node (lf 8560118009301034123400) (lf 12214255633) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 12819308721) (lf 6376087631)) (node (node (lf 101715094462613) (lf 3211569) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819226791) (lf 128655075131446) (lf 12819226791) (lf 12819226791)) (lf 15638077639) (lf 1603340847750594596)) (node (node (lf 2080595991) (lf 3375457) (lf 2080595991) (lf 2080595991)) (lf 34638307581975) (lf 6375989323) (lf 130307900137643))) (node (node (node (lf 1679517) (lf 1851570) (lf 1679517) (lf 1679517)) (node (lf 56628540153895) (lf 15435874309) (lf 56628540153895) (lf 56628540153895)) (lf 11658617006051033448476) (lf 51133398278171)) (node (node (lf 117110136316053) (lf 3326223) (lf 117110136316053) (lf 117110136316053)) (node (lf 129204361715875) (lf 2031633) (lf 129204361715875) (lf 129204361715875)) (lf 5033746499) (lf 140202699612375)) (node (node (lf 32437673631771) (lf 3178809) (lf 32437673631771) (lf 32437673631771)) (node (lf 3959857203) (lf 126458065109076) (lf 3959857203) (lf 3959857203)) (lf 1044953874766004360) (lf 61029808365639)) (node (node (lf 14966841503) (lf 3457383) (lf 14966841503) (lf 14966841503)) (lf 855784546461073558) (lf 1712209) (lf 59930565189709)))) (node (node (node (node (lf 1597575) (lf 1135037413930598572) (lf 1597575) (lf 1597575)) (node (lf 87650737709102135901454371) (lf 3252619) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 16711622837) (lf 1531270608053633044)) (node (node (lf 927837191354318982) (lf 1720444884026638398) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8486322024707362447494) (lf 12214255623) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 34638576148527) (lf 6241869853)) (node (node (lf 87421443301523) (lf 3440925) (lf 87421443301523) (lf 87421443301523)) (node (lf 12684992683) (lf 100066832859176) (lf 12684992683) (lf 12684992683)) (lf 15369543875) (lf 193520221159456)) (node (node (lf 981886983818403986) (lf 3211591) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 31339638579237) (lf 16644866148) (lf 31339638579237) (lf 31339638579237)) (lf 1053962173398221003) (lf 136904835916005))) (node (node (node (lf 188423) (lf 61030076833839) (lf 188423) (lf 188423)) (node (lf 29140078370853) (lf 3506559) (lf 29140078370853) (lf 29140078370853)) (lf 32439015923739) (lf 52232641372183)) (node (node (lf 3422773267) (lf 3219847) (lf 3422773267) (lf 3422773267)) (node (lf 92919941079177) (lf 2031623) (lf 92919941079177) (lf 92919941079177)) (lf 17114325167) (lf 121510733455517)) (node (node (lf 18143619768341) (lf 3408169) (lf 18143619768341) (lf 18143619768341)) (node (lf 7449468971) (lf 125356405981236) (lf 7449468971) (lf 7449468971)) (lf 15503777987) (lf 15772475619)) (node (node (lf 10805813397) (lf 3408215) (lf 10805813397) (lf 10805813397)) (lf 103915996881045) (lf 14832771277) (lf 59930564976683))) (node (node (node (lf 368645) (lf 7449976913) (lf 368645) (lf 368645)) (node (lf 125906229502117) (lf 12214255621) (lf 125906229502117) (lf 125906229502117)) (lf 855787295844221082) (lf 136903762043093)) (node (node (lf 46731190542357) (lf 3227913) (lf 46731190542357) (lf 46731190542357)) (node (lf 32438613270563) (lf 14227767313) (lf 32438613270563) (lf 32438613270563)) (lf 1564833) (lf 8523604055)) (node (node (lf 101715094462601) (lf 3375413) (lf 101715094462601) (lf 101715094462601)) (node (lf 1450033) (lf 116560715481146) (lf 1450033) (lf 1450033)) (lf 15638077637) (lf 128108474425541)) (node (node (lf 6375596055) (lf 3490145) (lf 6375596055) (lf 6375596055)) (lf 11437260579666835849238) (lf 7449862223) (lf 129207851638955))) (node (node (node (lf 385041) (lf 136904768684216) (lf 385041) (lf 385041)) (node (lf 88858040197222780681601030) (lf 2031621) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12685107357) (lf 12765570287955624935450)) (node (node (lf 7822230220957683957892) (lf 3522835) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1053937981860438178) (lf 17046683665) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13356277955) (lf 140202699579599)) (node (node (lf 50031738740763) (lf 3440955) (lf 50031738740763) (lf 50031738740763)) (node (lf 3691405347) (lf 139652204838996) (lf 3691405347) (lf 3691405347)) (lf 58829979639883) (lf 1612349146651181094)) (node (node (lf 2214830105) (lf 3441003) (lf 2214830105) (lf 2214830105)) (lf 31339772715033) (lf 114912791199888) (lf 8389501029))))) (node (node (node (node (node (lf 286725) (lf 68726792429645) (lf 286725) (lf 286725)) (node (lf 725166411895472272) (lf 3408241) (lf 725166411895472272) (lf 725166411895472272)) (lf 101717107974313) (lf 6107619411)) (node (node (lf 647215) (lf 1711436585126035516) (lf 647215) (lf 647215)) (node (lf 127004935774371) (lf 17046741118) (lf 127004935774371) (lf 127004935774371)) (lf 139100906021037) (lf 121510733373595)) (node (node (lf 30238650343447) (lf 3211543) (lf 30238650343447) (lf 30238650343447)) (node (lf 3020251173) (lf 102264782405656) (lf 3020251173) (lf 3020251173)) (lf 15235375299) (lf 1144036915530023070)) (node (node (lf 102815008792731) (lf 3162431) (lf 102815008792731) (lf 102815008792731)) (node (lf 12282405043) (lf 16644751446) (lf 12282405043) (lf 12282405043)) (lf 120410416455883) (lf 128108608643239))) (node (node (node (lf 1089541) (lf 7449960551) (lf 1089541) (lf 1089541)) (node (lf 11476983971) (lf 3391869) (lf 11476983971) (lf 11476983971)) (lf 16711622825) (lf 119311307415701)) (node (node (lf 663569) (lf 17114587327) (lf 663569) (lf 663569)) (node (lf 31339370061863) (lf 14228185172) (lf 31339370061863) (lf 31339370061863)) (lf 69823216672815) (lf 68725718605853)) (node (node (lf 118209782161559) (lf 3277089) (lf 118209782161559) (lf 118209782161559)) (node (lf 12684992677) (lf 125355600674856) (lf 12684992677) (lf 12684992677)) (lf 15369609413) (lf 6778806307)) (node (node (lf 4093878299) (lf 3244363) (lf 4093878299) (lf 4093878299)) (node (lf 33538930286613) (lf 138553901154406) (lf 33538930286613) (lf 33538930286613)) (lf 5436448837) (lf 15638257833))) (node (node (node (lf 1368199) (lf 131407411994831) (lf 1368199) (lf 1368199)) (node (lf 88255274378863047984037892) (lf 1106053) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 105016045559987) (lf 1540282755446259734)) (node (node (lf 12013707411) (lf 3293443) (lf 12013707411) (lf 12013707411)) (node (lf 128104984289445) (lf 17046757502) (lf 128104984289445) (lf 128104984289445)) (lf 140200551866543) (lf 1135028616763703500)) (node (node (lf 10330320810210796666888) (lf 3195179) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11879702699) (lf 139650057355316) (lf 11879702699) (lf 11879702699)) (lf 127007486173379) (lf 8634112179769926238370)) (node (node (lf 14832607389) (lf 3359067) (lf 14832607389) (lf 14832607389)) (lf 846777897163456660) (lf 8707854109071898132676) (lf 13355938164705535279146))) (node (node (node (lf 1286289) (lf 202317522141232) (lf 1286289) (lf 1286289)) (node (lf 8412526040113757855876) (lf 14228168788) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 33539064504365) (lf 16711885013)) (node (node (lf 99516071190675) (lf 3293453) (lf 99516071190675) (lf 99516071190675)) (node (lf 10994736874783114616866) (lf 14630920282) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1450145) (lf 69825364451415)) (node (node (lf 6789122479188201341064) (lf 3522869) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 97318524526761) (lf 128655343566906) (lf 97318524526761) (lf 97318524526761)) (lf 14564335753) (lf 130307497435301)) (node (node (lf 12819112095) (lf 3424613) (lf 12819112095) (lf 12819112095)) (lf 105015642841239) (lf 13893198023) (lf 1071985919098699946)))) (node (node (node (node (lf 548899) (lf 130307900350669) (lf 548899) (lf 548899)) (node (lf 3422855203) (lf 3506545) (lf 3422855203) (lf 3422855203)) (lf 12416639129) (lf 6107586579)) (node (node (lf 1695889) (lf 16980353213) (lf 1695889) (lf 1695889)) (node (lf 100617059360931) (lf 1187975) (lf 100617059360931) (lf 100617059360931)) (lf 16980091061) (lf 999920078253801626)) (node (node (lf 47830836371475) (lf 3408153) (lf 47830836371475) (lf 47830836371475)) (node (lf 7315267629) (lf 125354526933016) (lf 7315267629) (lf 7315267629)) (lf 55530505150531) (lf 6376005665)) (node (node (lf 120409073885339) (lf 3547567) (lf 120409073885339) (lf 120409073885339)) (node (lf 12550856883) (lf 126458467762266) (lf 12550856883) (lf 12550856883)) (lf 129207314784459) (lf 127008828350631))) (node (node (node (lf 565253) (lf 8523735143) (lf 565253) (lf 565253)) (node (lf 15235113123) (lf 3506557) (lf 15235113123) (lf 15235113123)) (lf 1531963) (lf 120960776315028)) (node (node (lf 1712273) (lf 2089213) (lf 1712273) (lf 1712273)) (node (lf 89462576903014139050622984) (lf 14630838362) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 12819325111) (lf 8389369933)) (node (node (lf 118209782210711) (lf 3227941) (lf 118209782210711) (lf 118209782210711)) (node (lf 1433647) (lf 138549740404776) (lf 1433647) (lf 1433647)) (lf 1630279) (lf 7181459523)) (node (node (lf 6241361941) (lf 3375445) (lf 6241361941) (lf 6241361941)) (node (lf 11363446580124630417428) (lf 139653681234026) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7315497029) (lf 16712016041))) (node (node (node (lf 9740061023700435124228) (lf 140203773452495) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 125905424130211) (lf 1187973) (lf 125905424130211) (lf 125905424130211)) (lf 103916399583387) (lf 122609976533143)) (node (node (lf 801725406134829203) (lf 3449251) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 8560118009301034123428) (lf 11275477032) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9371806279240076607646) (lf 1135028616360984732)) (node (node (lf 10330428900450345582600) (lf 3522861) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11745452199) (lf 119858981978166) (lf 11745452199) (lf 11745452199)) (lf 14564253893) (lf 55531981545509)) (node (node (lf 2214846487) (lf 3539291) (lf 2214846487) (lf 2214846487)) (lf 31339772698647) (lf 6376005711) (lf 131407546245323))) (node (node (node (lf 1417349) (lf 679987) (lf 1417349) (lf 1417349)) (node (lf 56627600613411) (lf 14630821978) (lf 56627600613411) (lf 56627600613411)) (lf 68723570860061) (lf 1117012018962530456)) (node (node (lf 117110136283283) (lf 3244303) (lf 117110136283283) (lf 117110136283283)) (node (lf 129204227498147) (lf 15436226662) (lf 129204227498147) (lf 129204227498147)) (lf 5033730115) (lf 69825364418639)) (node (node (lf 7969822190145161576584) (lf 3473719) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 797232803100295312) (lf 117661971955796) (lf 797232803100295312) (lf 797232803100295312)) (lf 1044949476048404616) (lf 1062975421309026468)) (node (node (lf 14966579355) (lf 3359079) (lf 14966579355) (lf 14966579355)) (lf 855785096552530070) (lf 16040714439) (lf 7315742797)))) (node (node (node (node (lf 1597573) (lf 139104127590605) (lf 1597573) (lf 1597573)) (node (lf 6644097059) (lf 3424627) (lf 6644097059) (lf 6644097059)) (lf 136901614297241) (lf 46734814781461)) (node (node (lf 1433759) (lf 210015244632158) (lf 1433759) (lf 1433759)) (node (lf 6715398561535624495238) (lf 11275395112) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 139100905971869) (lf 6241869909)) (node (node (lf 84023517438318590189256710) (lf 3195163) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 90673421238059478307651620) (lf 138548666662936) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 11953940561512599404548) (lf 193520355475488)) (node (node (lf 120409073868947) (lf 3293509) (lf 120409073868947) (lf 120409073868947)) (node (lf 12550824083) (lf 139652607492186) (lf 12550824083) (lf 12550824083)) (lf 129207314768067) (lf 1044962122311188646))) (node (node (node (lf 1613957) (lf 8523735087) (lf 1613957) (lf 1613957)) (node (lf 55528088969251) (lf 3408255) (lf 55528088969251) (lf 55528088969251)) (lf 34638576115755) (lf 1761367)) (node (node (lf 3422724115) (lf 3162371) (lf 3422724115) (lf 3422724115)) (node (lf 10920724719606218145800) (lf 15436144742) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 12819292335) (lf 105181121517887267174711324)) (node (node (lf 7896026205551489900678) (lf 3260711) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 7449485359) (lf 116560312827956) (lf 7449485359) (lf 7449485359)) (lf 12027736546106338197510) (lf 15772459235)) (node (node (lf 10537361557) (lf 3490133) (lf 10537361557) (lf 10537361557)) (lf 103915996995749) (lf 14832738507) (lf 61030211084331))) (node (node (node (lf 368657) (lf 1076488969238724782) (lf 368657) (lf 368657)) (node (lf 99517413531813) (lf 11275378728) (lf 99517413531813) (lf 99517413531813)) (lf 102816351084699) (lf 118761685827734)) (node (node (lf 46731190509587) (lf 3383707) (lf 46731190509587) (lf 46731190509587)) (node (lf 8560118009301034107016) (lf 12215001142) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1564857) (lf 8523604059)) (node (node (lf 119307280507029) (lf 3244337) (lf 119307280507029) (lf 119307280507029)) (node (lf 16040452263) (lf 16644489270) (lf 16040452263) (lf 16040452263)) (lf 15638143175) (lf 1603336999258325028)) (node (node (lf 4228112411) (lf 3408225) (lf 4228112411) (lf 4228112411)) (lf 11437260579666835947558) (lf 7449731147) (lf 131407411962059))) (node (node (node (lf 1679533) (lf 16712016089) (lf 1679533) (lf 1679533)) (node (lf 56628003266595) (lf 15436128358) (lf 56628003266595) (lf 56628003266595)) (lf 11658900734477227884572) (lf 50033349713947)) (node (node (lf 117110136348821) (lf 3358995) (lf 117110136348821) (lf 117110136348821)) (node (lf 129205167055019) (lf 2031761) (lf 129205167055019) (lf 129205167055019)) (lf 5570617411) (lf 122610245099679)) (node (node (lf 50029859676187) (lf 3211577) (lf 50029859676187) (lf 50029859676187)) (node (lf 3557187619) (lf 128657088397396) (lf 3557187619) (lf 3557187619)) (lf 1663051) (lf 56631493189671)) (node (node (lf 8191210140627843104918) (lf 3539303) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1515577) (lf 663631) (lf 59930565189677)))) (node (node (node (node (lf 1335443) (lf 1067481769849749676) (lf 1335443) (lf 1335443)) (node (lf 11208532131) (lf 3449251) (lf 11208532131) (lf 11208532131)) (lf 101716973658265) (lf 12544200348022960848916)) (node (node (lf 1187857) (lf 1720444884026638398) (lf 1187857) (lf 1187857)) (node (lf 8486322024707295297670) (lf 12214919222) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 34638576148511) (lf 51133398294605)) (node (node (lf 100615582834835) (lf 3490077) (lf 100615582834835) (lf 100615582834835)) (node (lf 15906218155) (lf 102265856147496) (lf 15906218155) (lf 15906218155)) (lf 117111747289283) (lf 1859683)) (node (node (lf 981886983952621714) (lf 3227975) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 33538661834789) (lf 138553766936676) (lf 33538661834789) (lf 33538661834789)) (lf 1679437) (lf 15638257893))) (node (node (node (lf 319495) (lf 69826438324303) (lf 319495) (lf 319495)) (node (lf 55528357437477) (lf 3539327) (lf 55528357437477) (lf 55528357437477)) (lf 11584834534455804051498) (lf 1540282755446358086)) (node (node (lf 5570256915) (lf 3227907) (lf 5570256915) (lf 5570256915)) (node (lf 128104447402149) (lf 2031751) (lf 128104447402149) (lf 128104447402149)) (lf 17114325151) (lf 139103053766861)) (node (node (lf 13745439023113) (lf 3424553) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228243495) (lf 126455917625396) (lf 4228243495) (lf 4228243495)) (lf 14430101703) (lf 15504007363)) (node (node (lf 12684894365) (lf 3424599) (lf 12684894365) (lf 12684894365)) (lf 846777897163571364) (lf 15906513101) (lf 61030076801099))) (node (node (node (lf 368669) (lf 202317522370640) (lf 368669) (lf 368669)) (node (lf 6641602578041397330052) (lf 12214902838) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 855787295844155546) (lf 119311441764505)) (node (node (lf 46732801155093) (lf 3178765) (lf 46732801155093) (lf 46732801155093)) (node (lf 58827831877675) (lf 14228267092) (lf 58827831877675) (lf 58827831877675)) (lf 1548473) (lf 6376054815)) (node (node (lf 119309428007063) (lf 3391797) (lf 119309428007063) (lf 119309428007063)) (node (lf 26941189365801) (lf 117660227125306) (lf 26941189365801) (lf 26941189365801)) (lf 15638143173) (lf 128108474425509)) (node (node (lf 6375858207) (lf 3514795) (lf 6375858207) (lf 6375858207)) (lf 11437260579116744491030) (lf 14027448523) (lf 1071986469458690250))) (node (node (node (lf 647185) (lf 2072701) (lf 647185) (lf 647185)) (node (lf 88859811084653856798556166) (lf 2031749) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 16980091067) (lf 12765561280206010400794)) (node (node (lf 7822230220957885309060) (lf 3195157) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1053944578930204834) (lf 17046839422) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13624713411) (lf 140202699579551)) (node (node (lf 50031738707987) (lf 3506491) (lf 50031738707987) (lf 50031738707987)) (node (lf 3691405331) (lf 119861129461846) (lf 3691405331) (lf 3691405331)) (lf 58829979607107) (lf 1612345298024710182)) (node (node (lf 10625473221738958618640) (lf 3457387) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 31339638497305) (lf 5839167571) (lf 7315693645))))) (node (node (node (node (node (lf 155655) (lf 68726792429613) (lf 155655) (lf 155655)) (node (lf 1335331) (lf 3441009) (lf 1335331) (lf 1335331)) (lf 101717107974297) (lf 5839151171)) (node (node (lf 9961593105864873607174) (lf 1711436585126035516) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 100617059377319) (lf 139271) (lf 100617059377319) (lf 100617059377319)) (lf 139100906021021) (lf 122610245001371)) (node (node (lf 47830836387863) (lf 3227927) (lf 47830836387863) (lf 47830836387863)) (node (lf 7315234859) (lf 116558433779736) (lf 7315234859) (lf 7315234859)) (lf 1017924579749298371) (lf 1144036915261587614)) (node (node (lf 120407194837147) (lf 3277119) (lf 120407194837147) (lf 120407194837147)) (node (lf 12550840499) (lf 138552827412566) (lf 12550840499) (lf 12550840499)) (lf 129206509478091) (lf 131407277777095))) (node (node (node (lf 73733) (lf 8523735147) (lf 73733) (lf 73733)) (node (lf 12013854883) (lf 3416479) (lf 12013854883) (lf 12013854883)) (lf 16711622809) (lf 121510330671253)) (node (node (lf 1187977) (lf 140203773386943) (lf 1187977) (lf 1187977)) (node (lf 26940786663433) (lf 14362001415) (lf 26940786663433) (lf 26940786663433)) (lf 69823216672799) (lf 6241820749)) (node (node (lf 100615985488019) (lf 3359011) (lf 100615985488019) (lf 100615985488019)) (node (lf 15906218149) (lf 126455112319016) (lf 15906218149) (lf 15906218149)) (lf 15369674949) (lf 7181492323)) (node (node (lf 2214830101) (lf 3260747) (lf 2214830101) (lf 2214830101)) (node (lf 93089501971846011145191444) (lf 139653412798566) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 6241787981) (lf 16712016101))) (node (node (node (lf 1630343) (lf 131407411994799) (lf 1630343) (lf 1630343)) (node (lf 88255274414894044026257412) (lf 139269) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 105016045559963) (lf 12617996332616565440534)) (node (node (lf 10403111059) (lf 3326211) (lf 10403111059) (lf 10403111059)) (node (lf 101716168319113) (lf 10200743953) (lf 101716168319113) (lf 101716168319113)) (lf 140200551866527) (lf 995415378645057692)) (node (node (lf 10330428900450345598996) (lf 3244331) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11879702695) (lf 102266795671606) (lf 11879702695) (lf 11879702695)) (lf 127008023044291) (lf 1876069)) (node (node (lf 8117414157133615939732) (lf 3391835) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1499191) (lf 1695823) (lf 13355929156955920744490))) (node (node (node (lf 1417361) (lf 202317387923504) (lf 1417361) (lf 1417361)) (node (lf 1368103) (lf 14362001413) (lf 1368103) (lf 1368103)) (lf 33539064504349) (lf 14564368537)) (node (node (lf 117108257235091) (lf 3326221) (lf 117108257235091) (lf 117108257235091)) (node (lf 102816082665643) (lf 15301640209) (lf 102816082665643) (lf 102816082665643)) (lf 855787295642878112) (lf 52232909938719)) (node (node (lf 7969714099905612644488) (lf 3359031) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11879702701) (lf 16644522042) (lf 11879702701) (lf 11879702701)) (lf 15638143113) (lf 1062977070778040516)) (node (node (lf 14966595743) (lf 3457381) (lf 14966595743) (lf 14966595743)) (lf 100617327796375) (lf 14966972619) (lf 1941613)))) (node (node (node (node (lf 9518817198302440767492) (lf 130307900350637) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6644080675) (lf 3539313) (lf 6644080675) (lf 6644080675)) (lf 16711622839) (lf 1744981)) (node (node (lf 1302663) (lf 139104060407996) (lf 1302663) (lf 1302663)) (node (lf 127005338427555) (lf 10200743943) (lf 127005338427555) (lf 127005338427555)) (lf 16980091053) (lf 120960977551514)) (node (node (lf 47832446984211) (lf 3424537) (lf 47832446984211) (lf 47832446984211)) (node (lf 4094009381) (lf 126454038577176) (lf 4094009381) (lf 4094009381)) (lf 55531042021443) (lf 6241787937)) (node (node (lf 102815008776339) (lf 3178821) (lf 102815008776339) (lf 102815008776339)) (node (lf 12282388643) (lf 128657491050586) (lf 12282388643) (lf 12282388643)) (lf 120410416439491) (lf 131407143297191))) (node (node (node (lf 1122437) (lf 7449927759) (lf 1122437) (lf 1122437)) (node (lf 8338730055520019054755) (lf 3539325) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 34638710399003) (lf 118761551593620)) (node (node (lf 1204243) (lf 2089209) (lf 1204243) (lf 1204243)) (node (lf 10920724719606218145828) (lf 15301640199) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 12819325103) (lf 8389369885)) (node (node (lf 6715326495144419672198) (lf 3309861) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3288719403) (lf 139649252048936) (lf 3288719403) (lf 3288719403)) (lf 56630687883331) (lf 7181459491)) (node (node (lf 6241624093) (lf 3391829) (lf 6241624093) (lf 6241624093)) (node (lf 11363464594523139899412) (lf 16913465468) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7315628109) (lf 1117020816129425576))) (node (node (node (lf 11342651529) (lf 140203773452463) (lf 11342651529) (lf 11342651529)) (node (lf 99517413499043) (lf 10200743941) (lf 99517413499043) (lf 99517413499043)) (lf 105015911276715) (lf 122060287959238)) (node (node (lf 1220629) (lf 3482023) (lf 1220629) (lf 1220629)) (node (lf 8560081976655523119240) (lf 12080021521) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12819341497) (lf 1826911)) (node (node (lf 88520954929301) (lf 3522863) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819226795) (lf 125356540198966) (lf 12819226795) (lf 12819226795)) (lf 15637995717) (lf 59930162274341)) (node (node (lf 4228128799) (lf 3342685) (lf 4228128799) (lf 4228128799)) (lf 34638307680295) (lf 7449747535) (lf 131407546245291))) (node (node (node (lf 1679493) (lf 203416228479026) (lf 1679493) (lf 1679493)) (node (lf 30239724216359) (lf 15301640197) (lf 30239724216359) (lf 30239724216359)) (lf 68723570810925) (lf 1794139)) (node (node (lf 99516339658901) (lf 3260687) (lf 99516339658901) (lf 99516339658901)) (node (lf 129205167038635) (lf 15704342545) (lf 129205167038635) (lf 129205167038635)) (lf 5570601027) (lf 69825364418591)) (node (node (lf 7969822190145161560200) (lf 3506487) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1466419) (lf 119860995244116) (lf 1466419) (lf 1466419)) (lf 1044953874094915720) (lf 1062977070777794724)) (node (node (lf 12819095703) (lf 3408231) (lf 12819095703) (lf 12819095703)) (lf 828762948696850582) (lf 16040845519) (lf 7315742765)))) (node (node (node (node (lf 1204359) (lf 139104127590573) (lf 1204359) (lf 1204359)) (node (lf 3422904355) (lf 3473779) (lf 3422904355) (lf 3422904355)) (lf 12416622761) (lf 1531274456545771588)) (node (node (lf 1695903) (lf 210015244632126) (lf 1695903) (lf 1695903)) (node (lf 8486285992611741450374) (lf 12080021511) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9298010295745849426076) (lf 6241869901)) (node (node (lf 84023517546404981246148614) (lf 3244315) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11879686315) (lf 139648178307096) (lf 11879686315) (lf 11879686315)) (lf 13758931139) (lf 1585318752055590944)) (node (node (lf 837756402579759250) (lf 3342661) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 6863008549520194945170) (lf 126459138850916) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 981897982156300482) (lf 1071984270166769830))) (node (node (node (lf 1105927) (lf 69826438324327) (lf 1105927) (lf 1105927)) (node (lf 29140078338083) (lf 3441023) (lf 29140078338083) (lf 29140078338083)) (lf 34638576115739) (lf 52232641470535)) (node (node (lf 1812127763) (lf 3187075) (lf 1812127763) (lf 1812127763)) (node (lf 10920724719606218129416) (lf 15704342535) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 12819292319) (lf 121510733455565)) (node (node (lf 7896026205551422750854) (lf 3309863) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3154468903) (lf 117659824472116) (lf 3154468903) (lf 3154468903)) (lf 13893165251) (lf 15369789635)) (node (node (lf 12684861595) (lf 3539285) (lf 12684861595) (lf 12684861595)) (lf 103915996995733) (lf 15906480331) (lf 59930565173323))) (node (node (node (lf 630801) (lf 1144045712696787118) (lf 630801) (lf 630801)) (node (lf 125905692598437) (lf 12080021509) (lf 125905692598437) (lf 125905692598437)) (lf 7010609527555859234970) (lf 122060220711062)) (node (node (lf 46732801122323) (lf 3178761) (lf 46732801122323) (lf 46732801122323)) (node (lf 1400875) (lf 12482723857) (lf 1400875) (lf 1400875)) (lf 12819243169) (lf 6376087583)) (node (node (lf 88520954929289) (lf 3309873) (lf 88520954929289) (lf 88520954929289)) (node (lf 16040583343) (lf 138550679928886) (lf 16040583343) (lf 16040583343)) (lf 14564253833) (lf 13134568224772871192612)) (node (node (lf 6375596059) (lf 3440993) (lf 6375596059) (lf 6375596059)) (lf 11437260579666835947542) (lf 6375989319) (lf 131407411962027))) (node (node (node (lf 918828892453732484) (lf 16712016057) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 56628540137507) (lf 15704342533) (lf 56628540137507) (lf 56628540137507)) (lf 12685107381) (lf 12765570287955625001034)) (node (node (lf 6641530511650192507012) (lf 3391763) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 129205167022243) (lf 16912449553) (lf 129205167022243) (lf 129205167022243)) (lf 6644359235) (lf 140202699612367)) (node (node (lf 32437539397651) (lf 3359035) (lf 32437539397651) (lf 32437539397651)) (node (lf 3557187603) (lf 16644735060) (lf 3557187603) (lf 3557187603)) (lf 58829040083011) (lf 61029808136231)) (node (node (lf 1318945) (lf 3359083) (lf 1318945) (lf 1318945)) (lf 31339772813353) (lf 663629) (lf 68726792478797)))) (node (node (node (node (lf 1597587) (lf 1135037413930401964) (lf 1597587) (lf 1597587)) (node (lf 11476967587) (lf 3187075) (lf 11476967587) (lf 11476967587)) (lf 136901614280873) (lf 1531274456545656852)) (node (node (lf 139273) (lf 1720444884026638398) (lf 139273) (lf 139273)) (node (lf 1384489) (lf 12482723847) (lf 1384489) (lf 1384489)) (lf 69823216705591) (lf 68725718605909)) (node (node (lf 118207768879251) (lf 3440927) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879686309) (lf 116559507521576) (lf 11879686309) (lf 11879686309)) (lf 125907840311491) (lf 6913040483)) (node (node (lf 1286173) (lf 3342663) (lf 1286173) (lf 1286173)) (node (lf 33538661834773) (lf 139653278580836) (lf 33538661834773) (lf 33538661834773)) (lf 5436448843) (lf 128108608659625))) (node (node (node (lf 581639) (lf 69826438291535) (lf 581639) (lf 581639)) (node (lf 55528894308389) (lf 57349) (lf 55528894308389) (lf 55528894308389)) (lf 11584834534455804051482) (lf 12617996332616565440534)) (node (node (lf 82814444134824463330082835) (lf 3252619) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101716168335497) (lf 16912449543) (lf 101716168335497) (lf 101716168335497)) (lf 105015911309487) (lf 139103053766813)) (node (node (lf 31338296188951) (lf 3457321) (lf 31338296188951) (lf 31338296188951)) (node (lf 7449468967) (lf 128654940913716) (lf 7449468967) (lf 7449468967)) (lf 15503843527) (lf 15504007331)) (node (node (lf 14832378013) (lf 3473751) (lf 14832378013) (lf 14832378013)) (lf 846777897163571348) (lf 14832738501) (lf 61030076801067))) (node (node (node (lf 630813) (lf 202317522370608) (lf 630813) (lf 630813)) (node (lf 8412490009117514285188) (lf 12482723845) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 846779546229620890) (lf 16711885015)) (node (node (lf 46732801187861) (lf 3195149) (lf 46732801187861) (lf 46732801187861)) (node (lf 58827831894059) (lf 14362001425) (lf 58827831894059) (lf 58827831894059)) (lf 12685025441) (lf 8523604047)) (node (node (lf 119307817394325) (lf 3424565) (lf 119307817394325) (lf 119307817394325)) (node (lf 3288719401) (lf 119859250413626) (lf 3288719401) (lf 3288719401)) (lf 14564237449) (lf 130307766132933)) (node (node (lf 86441664369572614550798358) (lf 3195235) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 105015777091735) (lf 14027448519) (lf 1071986469458690218))) (node (node (node (lf 253959) (lf 208915598770268) (lf 253959) (lf 253959)) (node (lf 88859811120685952352403462) (lf 16912449541) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 103916399665325) (lf 12765570287405265141786)) (node (node (lf 1237015) (lf 3227925) (lf 1237015) (lf 1237015)) (node (lf 1053944579064422562) (lf 92369177608216) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 15235326147) (lf 1144036915530088654)) (node (node (lf 10404224882845128286226) (lf 3522875) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3959840803) (lf 125358687682646) (lf 3959840803) (lf 3959840803)) (lf 12175256455500821782594) (lf 1612349146650951718)) (node (node (lf 10805829789) (lf 3309933) (lf 10805829789) (lf 10805829789)) (lf 1405154423445291032) (lf 6107603027) (lf 7315693613))))) (node (node (node (node (node (lf 286739) (lf 110016824868412175078228012) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 3457393) (lf 2617548835) (lf 2617548835)) (lf 136901614297269) (lf 5839151123)) (node (node (lf 1302673) (lf 1711436585126035516) (lf 1302673) (lf 1302673)) (node (lf 127005338443943) (lf 1187847) (lf 127005338443943) (lf 127005338443943)) (lf 12685058221) (lf 122060556427466)) (node (node (lf 47832447000599) (lf 3277079) (lf 47832447000599) (lf 47832447000599)) (node (lf 3288703013) (lf 117657945423896) (lf 3288703013) (lf 3288703013)) (lf 1613893) (lf 6376104017)) (node (node (lf 102814874558611) (lf 3309887) (lf 102814874558611) (lf 102814874558611)) (node (lf 12148170915) (lf 139652339056726) (lf 12148170915) (lf 12148170915)) (lf 120410282221763) (lf 131407277777063))) (node (node (node (lf 172037) (lf 7449960527) (lf 172037) (lf 172037)) (node (lf 15235080355) (lf 3441021) (lf 15235080355) (lf 15235080355)) (lf 136901614182553) (lf 120960776315076)) (node (node (lf 1319057) (lf 140203706269886) (lf 1319057) (lf 1319057)) (node (lf 31339370061861) (lf 14362402902) (lf 31339370061861) (lf 31339370061861)) (lf 11732412989545260630046) (lf 8389369941)) (node (node (lf 118208171532435) (lf 3457315) (lf 118208171532435) (lf 118208171532435)) (node (lf 15906349229) (lf 128654135607336) (lf 15906349229) (lf 15906349229)) (lf 125908377247941) (lf 6913024067)) (node (node (lf 4093911069) (lf 3293515) (lf 4093911069) (lf 4093911069)) (node (lf 11363464596172608782372) (lf 16644915306) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7315529805) (lf 136904835899561))) (node (node (node (lf 1122313) (lf 140203773485263) (lf 1122313) (lf 1122313)) (node (lf 95119098552483) (lf 1187845) (lf 95119098552483) (lf 95119098552483)) (lf 103916399648939) (lf 122610110881991)) (node (node (lf 12013723795) (lf 3350935) (lf 12013723795) (lf 12013723795)) (node (lf 128105521160357) (lf 10201735192) (lf 128105521160357) (lf 128105521160357)) (lf 140200551833775) (lf 1135028616763703452)) (node (node (lf 10330428896601853558792) (lf 3260715) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12819243183) (lf 116560447045686) (lf 12819243183) (lf 12819243183)) (lf 127008023109831) (lf 59930162520133)) (node (node (lf 1302559) (lf 3440987) (lf 1302559) (lf 1302559)) (lf 31339772796951) (lf 5436465227) (lf 13355938164155175485482))) (node (node (node (lf 1679505) (lf 811091) (lf 1679505) (lf 1679505)) (node (lf 25841275035683) (lf 14362386518) (lf 25841275035683) (lf 25841275035683)) (lf 68723570860085) (lf 136903762026649)) (node (node (lf 99516339626131) (lf 3162383) (lf 99516339626131) (lf 99516339626131)) (node (lf 129204361732267) (lf 15302008932) (lf 129204361732267) (lf 129204361732267)) (lf 1597507) (lf 69825364451407)) (node (node (lf 7969822190145161576596) (lf 3408183) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11879702697) (lf 138550948364346) (lf 11879702697) (lf 11879702697)) (lf 1044953874766020804) (lf 1062977070778040484)) (node (node (lf 10671579287) (lf 3506533) (lf 10671579287) (lf 10671579287)) (lf 105015642742935) (lf 16040714443) (lf 7315742821)))) (node (node (node (node (lf 1204357) (lf 139104127639757) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 3359091) (lf 2886000675) (lf 2886000675)) (lf 101717107875993) (lf 51132995625029)) (node (node (lf 1433735) (lf 2089087) (lf 1433735) (lf 1433735)) (node (lf 127005875298467) (lf 10201653272) (lf 127005875298467) (lf 127005875298467)) (lf 16980091037) (lf 122060489179290)) (node (node (lf 47832447049751) (lf 3490073) (lf 47832447049751) (lf 47832447049751)) (node (lf 7315234853) (lf 128653061865496) (lf 7315234853) (lf 7315234853)) (lf 55531042086981) (lf 193520355475536)) (node (node (lf 120407194820755) (lf 3195205) (lf 120407194820755) (lf 120407194820755)) (node (lf 12282388627) (lf 16644784218) (lf 12282388627) (lf 12282388627)) (lf 129206509461699) (lf 1071984270166999238))) (node (node (node (lf 1220741) (lf 7449927727) (lf 1220741) (lf 1220741)) (node (lf 1351717) (lf 3359103) (lf 1351717) (lf 1351717)) (lf 33539064487979) (lf 120960574849172)) (node (node (lf 1543675923) (lf 2072825) (lf 1543675923) (lf 1543675923)) (node (lf 10920688686960707141640) (lf 15301927012) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 12819325087) (lf 68725718556749)) (node (node (lf 7895918115861830975622) (lf 3211559) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3288719399) (lf 100067638165556) (lf 3288719399) (lf 3288719399)) (lf 56630687948871) (lf 106993846205060452603936802)) (node (node (lf 85837127663781805736280084) (lf 3424597) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11363464596172608667668) (lf 17047683198) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14027432139) (lf 1925227))) (node (node (node (lf 6198790635083801870468) (lf 1144045712696983758) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 125905692565667) (lf 10201636888) (lf 125905692565667) (lf 125905692565667)) (lf 105015911276699) (lf 999917878962077846)) (node (node (lf 29138736029715) (lf 3514795) (lf 29138736029715) (lf 29138736029715)) (node (lf 8560118005452542083208) (lf 12080783412) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1564861) (lf 6376087639)) (node (node (lf 84122774184073) (lf 3178801) (lf 84122774184073) (lf 84122774184073)) (node (lf 16040452267) (lf 126456051843126) (lf 16040452267) (lf 16040452267)) (lf 14564335815) (lf 1603340847750594628)) (node (node (lf 6375612447) (lf 3318163) (lf 6375612447) (lf 6375612447)) (lf 34638307680279) (lf 5302214727) (lf 130307900334251))) (node (node (node (lf 1417373) (lf 1859763) (lf 1417373) (lf 1417373)) (node (lf 56628003282983) (lf 15301910628) (lf 56628003282983) (lf 56628003282983)) (lf 68723570810909) (lf 52233044189259)) (node (node (lf 117108525703317) (lf 3293455) (lf 117108525703317) (lf 117108525703317)) (node (lf 102816082649251) (lf 15704662122) (lf 102816082649251) (lf 102816082649251)) (lf 6644342851) (lf 122610245099727)) (node (node (lf 1269787) (lf 3522871) (lf 1269787) (lf 1269787)) (node (lf 3691421747) (lf 125358553464916) (lf 3691421747) (lf 3691421747)) (lf 1044953874766020744) (lf 1892455)) (node (node (lf 14966579351) (lf 3424615) (lf 14966579351) (lf 14966579351)) (lf 855785096552431766) (lf 8781650092566125297862) (lf 68726792478821)))) (node (node (node (node (lf 1335431) (lf 1135037413930598604) (lf 1335431) (lf 1335431)) (node (lf 6644129827) (lf 3506547) (lf 6644129827) (lf 6644129827)) (lf 12416622745) (lf 1531274456545771540)) (node (node (lf 1695919) (lf 210015244501054) (lf 1695919) (lf 1695919)) (node (lf 8486322021408760414342) (lf 12080701492) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1564735) (lf 8389369947)) (node (node (lf 84023517546408279781031942) (lf 3277083) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11611234469) (lf 98967321215016) (lf 11611234469) (lf 11611234469)) (lf 14295802051) (lf 193520355377184)) (node (node (lf 981871590655615122) (lf 3162439) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1482805) (lf 128658162139236) (lf 1482805) (lf 1482805)) (lf 1053955576194228418) (lf 1071983720075411622))) (node (node (node (lf 73735) (lf 61030076833871) (lf 73735) (lf 73735)) (node (lf 55528894275619) (lf 3473791) (lf 55528894275619) (lf 55528894275619)) (lf 34638576050203) (lf 47834326425623)) (node (node (lf 3422740499) (lf 3195139) (lf 3422740499) (lf 3422740499)) (node (lf 97318121824421) (lf 15704580202) (lf 97318121824421) (lf 97318121824421)) (lf 17114325175) (lf 139103053766869)) (node (node (lf 1253401) (lf 3375401) (lf 1253401) (lf 1253401)) (node (lf 4228243499) (lf 119858847760436) (lf 4228243499) (lf 4228243499)) (lf 14430036163) (lf 15369789603)) (node (node (lf 14832345243) (lf 3359063) (lf 14832345243) (lf 14832345243)) (lf 99517816152213) (lf 14027432133) (lf 59930565173291))) (node (node (node (lf 237573) (lf 1144045712428351662) (lf 237573) (lf 237573)) (node (lf 125906229469349) (lf 12080685108) (lf 125906229469349) (lf 125906229469349)) (lf 855787295844221098) (lf 14564384981)) (node (node (lf 29139004497941) (lf 3211529) (lf 29139004497941) (lf 29139004497941)) (node (lf 32438747504683) (lf 12483436602) (lf 32438747504683) (lf 32438747504683)) (lf 1564849) (lf 6376054863)) (node (node (lf 119307817394327) (lf 3277107) (lf 119307817394327) (lf 119307817394327)) (node (lf 8781505959783715651750) (lf 139650191573046) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15637995657) (lf 1603340847750348836)) (node (node (lf 4228112407) (lf 3473761) (lf 4228112407) (lf 4228112407)) (lf 11437233557518980268054) (lf 7449731143) (lf 131407411765419))) (node (node (node (lf 253969) (lf 16711884985) (lf 253969) (lf 253969)) (node (lf 56628540203047) (lf 15704563818) (lf 56628540203047) (lf 56628540203047)) (lf 12685107373) (lf 12765570287955625000986)) (node (node (lf 7822122132367603810436) (lf 3424531) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 837765199746654370) (lf 16912621692) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644392003) (lf 140202699612319)) (node (node (lf 50031738724379) (lf 3391803) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959873587) (lf 138552693194836) (lf 3959873587) (lf 3959873587)) (lf 58829979623499) (lf 1612349146651181126)) (node (node (lf 2214846489) (lf 3391851) (lf 2214846489) (lf 2214846489)) (lf 31339772813337) (lf 14027448525) (lf 68726792478765)))) (node (node (node (node (lf 1597603) (lf 1135037413527748780) (lf 1597603) (lf 1597603)) (node (lf 12013838499) (lf 3219847) (lf 12013838499) (lf 12013838499)) (lf 136901614280857) (lf 121510599237829)) (node (node (lf 270353) (lf 17114718431) (lf 270353) (lf 270353)) (node (lf 26940786663461) (lf 12483354682) (lf 26940786663461) (lf 26940786663461)) (lf 69823216705583) (lf 51133398294557)) (node (node (lf 100615985504407) (lf 3178785) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685025453) (lf 117659019165736) (lf 12685025453) (lf 12685025453)) (lf 125908377182403) (lf 7181475939)) (node (node (lf 2214830107) (lf 3162443) (lf 2214830107) (lf 2214830107)) (node (lf 29140480991253) (lf 128658296356966) (lf 29140480991253) (lf 29140480991253)) (lf 5167996997) (lf 16712016103))) (node (node (node (lf 1122439) (lf 69826438291503) (lf 1122439) (lf 1122439)) (node (lf 55528894341157) (lf 1105925) (lf 55528894341157) (lf 55528894341157)) (lf 11584825526706189451290) (lf 1540282755446358038)) (node (node (lf 10134659219) (lf 3260675) (lf 10134659219) (lf 10134659219)) (node (lf 128105521160359) (lf 16912539772) (lf 128105521160359) (lf 128105521160359)) (lf 105015911309471) (lf 139103053717709)) (node (node (lf 18143619751945) (lf 3522857) (lf 18143619751945) (lf 18143619751945)) (node (lf 7449600047) (lf 16644472884) (lf 7449600047) (lf 7449600047)) (lf 15503909063) (lf 15772442819)) (node (node (lf 12684861589) (lf 3490135) (lf 12684861589) (lf 12684861589)) (lf 828761849185206420) (lf 15906480325) (lf 13355938164705535475786))) (node (node (node (lf 630829) (lf 1657385143260282928) (lf 630829) (lf 630829)) (node (lf 8412526037914533249156) (lf 12483338298) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 855786745484361882) (lf 14564384921)) (node (node (lf 83418980732527781374738436) (lf 3244301) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 58827831861283) (lf 14362484822) (lf 58827831861283) (lf 58827831861283)) (lf 1548465) (lf 8523603999)) (node (node (lf 101715094446217) (lf 3473717) (lf 101715094446217) (lf 101715094446217)) (node (lf 3288703017) (lf 125356808634426) (lf 3288703017) (lf 3288703017)) (lf 15637979273) (lf 130307766132901)) (node (node (lf 10805829787) (lf 3375461) (lf 10805829787) (lf 10805829787)) (lf 101717107859607) (lf 14966989007) (lf 1071986469458493610))) (node (node (node (lf 385055) (lf 208915598770236) (lf 385055) (lf 385055)) (node (lf 96218610196643) (lf 16912523388) (lf 96218610196643) (lf 96218610196643)) (lf 103916399665309) (lf 122610379350219)) (node (node (lf 30238247673875) (lf 3277077) (lf 30238247673875) (lf 30238247673875)) (node (lf 1417261) (lf 98966247473176) (lf 1417261) (lf 1417261)) (lf 13624729795) (lf 1004422578034032798)) (node (node (lf 10404368998033204142098) (lf 3178813) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3959840787) (lf 126458199326806) (lf 3959840787) (lf 3959840787)) (lf 12175328513094859710530) (lf 13208364209366475784230)) (node (node (lf 10805829785) (lf 3285391) (lf 10805829785) (lf 10805829785)) (lf 1405154423445192728) (lf 5704933443) (lf 8389501005))))))
set_option maxRecDepth 524288 in
private def p2476393 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x256c464893905610aae4568a81148e28fc5228029004a28f46308c6d052212d404c85c50a8e0214329865914c2319c4d589ad11a623245178939113a0ccc1554cbf8052009c3b788ad15021b4c65e8a5506e20eac4ac88d3145e20ac44e4cbd881a28fc1c18c6118da0d4414a821b1973133c1dd4ca38822328c5388cb785121e841f68c730a8a2f5a651ca450052009c51e88ad15021b4c65b8a5506e20eac4ac88d3145e227441e8ca2996f291c51f8a45147a31846368285096a02642e28085107e227451788d31356319c5308c410cb217a43294c678056009c6334cb5996a29546468a51196e29c465c83d310d221ac20c802b0052009c01282b1127223244d689e10c321d4c5308a6d0cb232ee3cc8878997300a4012896511a6318a65bc02b0052009c01282b1126e24e446988c912ca27ac4d683d310d221ac3bd86190a56298432c8652996b00a4013836f07560f4c659cbe112b132c63d58c88995f12c45ec4cad93c21de4655c8c913d932a63d58c86994f1b4c44b4c9b8d9a1942636c38308020faa631c93705610e963798654800703f40e8813d074a326c0838a5914a2099453c841118c20fb41f78a5506da0e2c24b8a5d18da318c0018a70994b164c3474c6398e61e84498c53917ad000e02b8a450052009c0018001147a0ebc4ac88d312ea26dc21d833504f224bc49888b9117a244c475817f18c60212651c83f010932864688962988728d462188cb1425327e2468074993b0e0c20183ec993729941d28a5114f232363d58c8c9933233c4d94c978c3232564f28a091361324e1d58c919366323e4ed8960991b108c6444c8b944a26b2644c65d10f1321e20e8878990b304c4af4c83946228ba63ec6f10ca931e634b888098ef1c743a94c73947e008c62ec38f071a0082218ca1912610e962188265027a074407e8057148a00a40128001147a31740838a5914f20e9415a89371272234c4648a2f12b631cc52e817d071631e448983f10b8a22e424b84c111d22a04042833d112931ce6308c7714a90e961328a5918e60cbc6308a5500ae29140008a3d18fa021447488b9122605f41b88c6d074a320621d8c7f91a625d263cc38b18f20fc263ec5c518f7291c51f840d07de12d4259809898f3291c51f84bf097a0262635c36d10d93176132813d03a203f402b8029004a000451e8c5d14b2045c4818905117222f448988eb02fa29e46308a5518ee256c464893918d60ad263bc37118eb00a401383aa98d709946308a5506e2291451e832f010a31b41d288d318d631ce24b840d07dd31c629f8c6498df14942b84c6d88ce22bc53e4c6b945e22b45408c5f9062225262ec0fd18b9315e297863b0bb21dda4cdc89d128f26ec50d8a34926714fc3c948c191d610e650c899a8863074419a8c57086210e4132813d01fa016402b8a450006000451e894702fe317c52c88c114ca180c49983a511a626dc5078c63010a23a445c894305c61c944364c638c061b84297863a874b00a40138959074a318c52a49338c06296419a8265148a00a40138003147a29c413e8931117a23ac04286e114f2318452a83a512b2234c4db8a0f0f3e18ec29587930e3621b2460ca59066a099407e8059148a00a40138003000228f431981171206241448388b9117a23044a188eb12660b8c042827d0e4a20dc53c8c6114aa0e944ac88d313d619743298c698a561dda633c5fd0c31319632b865298b322b45404947866a099407e8059148a000c51e8913122e22e446088e9120624bc4a3808505c6316452a8c5f14b2318e53c8c618706101c1f64c5f81fa317a62cc13d01fa00a401383a512b2234c4f58c5918bf041c62ec27114ca29c453c8c5b8a7e19743294c598006000451e811704fa14bc39288370eed315e02c8057000600040be82e1122e31564ff894698a70dc423383a698a31c9c302886c989f0dbc1fa827107561dec4ac8c4d946227aa625c71d0ea131260e186c90b6617043f04c478ffe20040304c45890e01d2621c5fd10d9310632c8650987f0cb41704c3d89d6167c2be85131877267c50e898c985717ac6154c39909a17ac04c4c3785ea1f8a61ac71f0fce1f02619c2830f421e4a618c71f0fde1efa617ca2113eb28c44fa4c2d8bce30ae1aa809898531cf40104c278b6a1a32612c4490d11308e172845a9843141c30a4c1f8e6e21c260ec10f021a2f324f8ca0913e1306e06686169833131437d88a6982f11640f88688982b064c3444c13919a2792608c10707a9303e13883d2981b300c4db4c0b8bda1a1a604c8c912b60ea2603c73910e1301645c80d5116e0032601c8d3135530063b587650f4e096a5f2c00d047e2f925ffc6bb00e92ff62428bde97f70e441c9802097f31f743f183270b6a01d25fbc8e917eb01845f9c8b911b92fc6411877897df22cc0064bed8e7e164c3f04beb8e7e1d040104be981ba2f9e0068be580c222cc50e88da97c728744594be1946225925efc811101e01d25eec59117b71bd43434bd9870a11d422c4bd790de2eea5eac49d11292f4e29f864c97a314d45e7c58d0a092f3613a82771797003404288b7143e23a25e4c8b9178f23a40424bc590fa2f0e4658a26978313f427d87da977f103c0b54bbd8246194a5ddc2890f252ee612483be976f03c43164bb584ae1da25d9c02f018206cc0ca808700e9) (q (ReplayFast.packedGroup 6 0x1ccc43845cd8b961732690c385180d347e1b384e4998b00ac0138cc492eb0e1423a83ba91e321ec45848c78cae19421e7c085118e23c2001c3cf020e296407e8003027a25d267dc467087925d61f989751a4229544578cd914fa29742338cfb1a3d34864ba8ccd092e22bc4568a7d15021b6445c8a2f11a6274438986a71a3f198c530497587e621e44ba8a5507f6294445687a10f4e2a045388a6d0db2346e4158ce31a2a224a4bac3f310f228fc6668c6107060d4465484cf0776086c3cf829480070f3c083800301fa25d2674c6030d9e19da4baca591a3621dc45788ad19b229f45408a5d0db225d452a8c6d18c2125c1328ce91171346e52c88af115a103453e8a8119b21b6452e897514aa318c43c497580520dc42338c5312b2257446988cb12ea28bc513843d087e224c43f849705aa208441287e507d629d467fc86f0fb9318e4568a81081a00a40128c6d18c20e0c24b84cf04ca225c1dd8a2f0576234c6318a509273064c34743cf94ca03f41e7865d127132f64d68a2513a524e61f988790f3e1eac52883f907f6296465e8a54919f257421e88cb12f10f3e532865d1a36125c53280fd005600a40138025115e29f467f8a610d4e18744d689af1366232446588cf121624e451389610296220443e81f508c21fe453683cf10f213943d38359056a29421e7c029004e103420c8a5914aa0f3c1d54cff915a2a0462086530bd214ac366853f19fe29c268ec83d1125346e53280fd115e22b453e8a810cba31ea67ac6cd0ca931ee0158029004e31ec53086a70c3a26bc4d988cb119e289c4b0887d0ff229b43d28879081a106452c8a5506de0eaa63dcc4118ca1b342f4853f14e220ac44b8a2f146a234c465893712d227bc63d8cf514b1346620388789a2f2264671493f8326117a468c8d1127d33fe4158893145e28d446988cb126e27bc63d8a5919fe1df263dc40d18f621e41328cd499eb31942958cff19e924ee50d893a9a2b320c4ef4d1398b22202001c00314f1338e015802918ed31ce292876480af12dc636400380ae041c52c816f01fa000c24b8ccd14aa103466c83eb14ba0db46398029004e22bc53e846719c60eb262ccbc312b9000e0018c5899f71a9c67d8cd292272f0c4d740038006244c02b4d119056343e38e87769a1b1c743bd491392260fcc0158029115e29f436c8897145e234c4e889df0e261a9c530866310f21e9453687f90ead342e38e882b0ef1244e0138025029624244698a2f122533662558cd89a130a243c84ca38716130422c4913915a2a0445cc6d9112d22666768938879714fc3c7405780ae07440008a3d07960f1408b89031172244c0bf817d14ca000c07e8a791132125c2168ccd14aa340c1fd8a51194629c445788ad14fa2a04369869710561c4c683c8931a0b320c4e84d038052009c012814b075e22f6680890a913329e402b81d1000228f41e583c5022e240c45c891302fe241445e88eb00062262522c351013122665228a3d115e22b453e8a810da61a5c38989d111a628bc44c88311066021267dc9b31102233c5154c03980628ba1e5ca650006074452c83cb079233ea2e6c5cd112525fe4bf847299ab00a401287ab19a933ee67d8a789a0328944ad4cfb80ae29140138025000228f44568a81094612740be8913117223a404286dd198628bc4698909029533b651289e08797000c0e88027004a33b41e5814b1212234c5178cfb00ae29140008a3d112e225436e86d3067a339267fcc650a7e29c41388a5119e233f6211887899db000c07e8ced19f72a044568a7899f3276c4874ced8056009c67683f907ee294452a8a79115e29f467c8a610d4e18744d589ad135e234c46488cb145e274c51388950e32216443e4cf98cb232a2676c02b004e00940a589091216234c4648965145e26b46764cf7906a1dfa67ac3d310d21dfa679c5210c4d33c662d8cf0922328744884cf194e21eac1388a5099df09c45384ced912e0f4c366886b14f218646208a6099cb02140bf88e90557287c489400381fa04f400182ab020e3392675c38b08f61162672ca5919ca125c25b8a810db229e44578a7d112e33a651788d3126e25644ef840d095629742678029004a314c52a838318c20eec66a80290512095c5388a6d19cf1fe46254ce594b205bc014802714f2103466683eb14aa0db41c58c7314ba22bc53e84670756338e4ae88cb144e21fc44086910d2e1fa45348a7519c3164c3464cdf8c76175c4494cdd91a628bc44b4cdb8902116266cc38b07d5335e1dc876a99ab0ac45284cd38056009c6674cd18a4e01d2667c5fb0c3133361c1840707d524f6466893c99971bbc663c5910d1d319e40a807485570aac24b8a65027a074407e80570052009c0008a3d14f2331c52c8117081a31b448183eb14aa22e41b68c730756244c4b0817f119e26cc6338a610cb2332629b8652998f125c09e81d102de015c5228029004e000451e83cf115a2a0424e84a314ba05f45ec891314aa22e41d588e912b2021446986dd145e330a662c6a70c39330e41888929983244c50f8902997f28945114cb599062562155ca6514f2000c09e81d101fa015c0008a3d196a296408b8903120a22e445e891311d605f4155817e996f196443c4ca3882232da155c029004e00946518a51197e29c44568a810da60aac52a83710756) (ReplayFast.packedGroup 6 0x119c3f287f90fd22b5c5738aef08b21ccc4df87669c472b4c0448a8b1126225c6df8821105612745778aeb15ae1ce43c88c370525387657d8af710f2388c43e8a2111a628bc44b8e1d092e12745ec8ad69c47022c04487e50ff21fa45738aef0f321ccc710c8570fb5387e1c284588eb71d6c5794beb99aa2202441ccd511251d6e7088afb1c2a2bdc6fd86cd0d22022c0438a8b1496196420688790e0619fc70f838310e21d6c23084cf199a04a45f58aef0fd236fc66a88828eb72a2c52583bd077603ac117875b17d62b9c6db8aee9c3f2bdc05480a7159e387451788d314422204230846709ca12ac56b4e1d8152029c03280631126225c6df88211056125c5778aeb09ca1ce43f18495088e21c270dc7131102386665f89d29c2f103443c4e159bf6022c04386b70e05384e41187250eed384603180670de222ac3644e0f82de19da706c38b08ad382e0668e049c1303ac1e04e0782463502702c5070c59380e6eb88709c0308f46254dff8a0e15a26fec7d508bd37ee6d48dda9bf320844494df79056224a465c9ef119637d651a88929be70a7c42e4df18fca1d3a460c8c1010937be05580a51bdb14fc3cf865d0add37ae06d83aa9bd309c43bc4cab84e221b43bc8cab1421379e1e98de5946a378e50d89689bc328d46efca1b13dd377639c87da9bb7019c03186ca9bb3069438949bf80ca292c10f825a92db26fc4ed896c9baf006c00e87429bab26e45128a109ba7140427e856a9ba302ac052808b1516019c52585490a5215aa614ca8b14961cec6144dcf8e6221c2677ccef1b71373611e8c769b9714ac2b44dc9820e18fa6e0c9ab020e234c4db863e9b7b37041d448b595f62bbc45a8dbc9b8f17ec30a4dc5844221c26e1ccb307a9370663d89589b7f20944494dbd8db236de38f87e71b5d366e57788b50e3e1f9c6d68aef0fce366c6db4dbb88220fb26d1cda31b5236dc5794db98bf6185a6dbcaef0e3e22d457b875113c6232c513887d0d4e198c56d4db5915a2bea6d9c28f0f2d36c614787929b5f20944498dad945e234c6d5c9df0ea136a64578af29b4f1c7c3a84da58b2e1a3a6d1c7e715dd36863a188709b3f31845694d9d906a1dda6cdc8a915f636664128d929b2f289c46589e30ea1365657d8d938db2224a6c8c5fb0d4e185c6c7c913110922d657788b511922bcc51988ad15f6209444986d90cba2b7a6c6c107158d2f0e5e189e29b17101c1c183ba9b1320d43bc4d878c0a2fba6c2c6cd0d0d360e3f78d818d4e21f245ac8b515e535fe3f28691111935b63f2888c98d71fbc43f4a4784e21dea4f0c5ff0c022f9a4d6c81b1119236e1c3838900411fc638f87f10a1e1d3a45ac9e115de1c7c6bc8d6d159608f45678233047628444d6822f15de1c7c5438a470136018c525865d15be198c3348adb158e143c28685fb1afe185c354806111b622d4459800d015a03dc63583bf080e2b4c1bd886c9aff2a1c523809b01a203645f34d7d86ee21b26b6c22f015202946b68aeb15e61e8443b82d29af71c7c6bcc7e70e9d22de50f88b697ef2fdc0424d77820e19026b6caef0e3e1f9c4f0822f0e9e2bcc283876f015602a4052808b01122a2c32e87ab059a0b4c2b584111ad935d63e387c10b4215f26b9c41d05a535c606b83a8999f036c6674d6f8c420f026b6c29b003e15226b5c2650ef135a63d1878e9acf1b343444d6591b601826aec6cd0da635726b1c65d0cd22b7c5638d618bf6357e06d861697932f2446e4d5d8d0e2b8a6adc0db192f325c3a74bef916a2fba6acc0db0751355e16d82df0cee19d40bb817b0af615dc5f3499f943a267a6aac4fb0b6214a21efc21b07be0efa6a9c8811442234c5178bd49aa3031c0964d4f88120a241684c9f891e327a6a6c28d0f21352e20483e89a9316f42944d478e621da25ffc6bd17fd351624583bc9a8714f43c74d418cb6194a69fc5190ed134f61248d3b84fe0b3a69cc7e50ec934d636787128c6314943184d29893a22e2656c78b10e1318e132879093cb1ce43c748cd91a628bc44e411598c629e408a83f301fa00a40138d35115e22b453e8a81195a296466c8a5d06e2119c1d6895f119a27946944cad87ea32b45284d3587e634d2695c87d19ab320c51043fd8cc221e208acc6307e629e469a8115115a2a0436c8cd4822b29e463183f31a6a000c0008a3d1a5604541fe8901143a25c2695c8ad15020f243cf8d291a5629c2694c7a50f3e34a269ac003149a346e334887899e31f944304c6394f2318c69a8003149a22b454086690db221e466ac7a50f3e29b468d8a7098c729e46318a550006293407e8a650cc234d443c8029004e1e943cf8cd514da29c41328cf119c629644f283ed119a0db44af83aa9a6f32141d74d35800610945264d33917234c64a3863a9a5f286c4dd4cef981a18ea63dca31136d318e63d8003149a107c07e88ad15021b64334887918c629646548cef14a134b6601889299df1e7c6778cd498f729940018a4d083e198443c80fd115e22b453e8a8118f6125c6668a5907a23352656c7a70f4234b45368a7107a21c744158cad19c5345e62689de99ab1e943cf8d1719a934a66948a709a5b1e9c3d08a6d14e2338c695c82b13ca22544668a369a2f29c468b8a6c8007000c53c4d2999c629b2693c085094e261647689ff1309349624b88b89a47))) (q (q (ReplayFast.packedGroup 6 0x18cc75e8e6902623bec780cd1b16e93bce77d8ed90c663bcc7808aa31d7a3b643198f0311613c1e2308f05944a288c43f4f0388f6139473481e102693c065b780fd1d7a2d1c5518a63115e2ddc3fc8d1b160a04c4099801b018a07845ec84e51666118423b836f07ee21fc1308a270596286c132896907ad3bfe18b84569daf20ac56c8a61115e2ddc3fc8d93146a28cc51b8ed714362894504899113c627bc5118a071432312c685887f10ba254c13b830d06c13bf642088a69df71eac5ba4ef98696117a77ac821104a3bd277bc73916e53bd64f28b729de722b45ba498584ea1ca43bc44a9905a20bc042898509513bc62da881c9ddf08bc1694eed8da63bae41a88929dd30bb422d4ee785ea115a772c4591daa1392771c38508ad3b863d588789dbf095c4ba4e69872639a276ec5370c993b6676c8b749db71bc44534ed999622daa767c52b1d9d3b5e415871d146a28dc50d8a0913c627bc503874f1a22216c2d184e90a213b560ef81b104053b4e3488e3a9d9f17c42b44ebd9d9e2dac1c5840919b22dd41f488ad16f20a245b8826501fa102475e8a3510561b6450d89bb13de18fc768c8670ef13b3e2048cb116e9387642d89eb9c3a27aa766c58f0a093b2e3018b6c9d931c6c4384ec790ba3b1643f8ec3997e280a760c5230ec9235622f8457036a2fe240cc08511ce235240bc81700e620624cbca1d132d3afe3a887570e42144275ec8ad16f2364c45c882b092e2dc475dc28907d13ae650d89ef0ef13ade1bb849d08793ad614783f09d6701c4037881a9d6314f43c941a7944e275435681a711013abe25286ed112d38967128bd49b631cf46d842c78d821afc03a42c5858e0b142b84ead8dae1c5c2e4863a9d57136c26783e88aaf155c3294ea9877e0eec0df80f69d4f12d408f83ea9d4b00cc3b44a11942221b2751c24b0ecd29160218a449d4300bc019862c917b22f41d44e9f86e20dbc5a24e9d8cb218aa74dcabb01313a660f686549bab1c7438f8b9e9afb35f46ea8dc891cf28744734e9789f6165a74ac663171d345e3bb8d170e9d3a4e4368dd50c753a4601780330c5d3a3e25888a69d1708a45794e5d810a044447689ff120d376e1b883a69b9713041f84d8d9cc218ea114c8af045131761b78c10945f34ac6c949b78fde21f2114c22915d626dc348822915d62bdc6ed8a2f18de2b9c38e87f91b1a31742838bc58e9e2f144f14d8d95ee1fe41148aeb0e3a1a446b1ce870eed317605580a51b9528be3318dda936f20ac6da48db87060ef245ac38b07e108a672e8a2f0d6e08a43cf88b50e723a2c3ad869110e2236c2c9868f1cee222471b48db95b6292c033852918ba2b4c46d8acf0bf602ac05285710ad619a46b1852b158e26ac0838a31136e190246dca4b1516236a517c2290f3e22d439c8e5d1d161d6c0318a4b1516019c365887106da28bc5fd8c5d15ae2b4c3318879115a2bec694849d146a378c6c64a2f80ca019c2c9868f1cee207c71b4229916a1e7c39c8e5d1d1602240328a4b15161a447478af70d6e202456d87650bf6141c30a89ab146228bc114882110823652747c06300ce21ec3658c6f8cc631ba4d7ca1b135d3a3630a8da3978a26ba464c85b1192280a45ac79f1169325664a874e916b2bbc45a8da31d161a444568af70fd22bec36c8d2b1b7d368e7458e5d0156029435b8adb0bf622a457d88250db2224c51a8a1b137618ec295856e916b22d43988da315cd365e6cb887c916b21cc45688b49ca7286c4f148b580ce0194729881d1d16018c365861f0eca22d45734e539d16397435b8adb10e617ec5778089011622a457d88550db22094729878e921b286c4864e8b95e622bc57b8adf15e61d6c03180670d221b2c32c864d0cb222b457d8def0a562bac7448c6f15cd3a263fc8d111d0f37ec43e4e858cae2f4a114c7390451069e0d387129d071c9441a8de89d0303ac1de4e7f931625ba726c7330ec908a643887db0fba164c1148e4c9cfb00740628da49cf71f6422f4e7990562094575873915dd39de04380631ceb03240ca4c5d94962a2c62e4e738e623962738c01d0a8a04b432a4e6f871621c2736c42109c939ae4f687f9119139a606284589ccf2fec4384e5d9cba2bca732c23d0755398e31d87771cc327c44de4e5d915e397272fcd111bc2225a72ec06300ce1b22728c87d1ca2289a72dc2830f2139661c188709caf125c1f44e558f321e42729c8930a5634c2728ca1b137618ea637c7a5015602946374e4f9412281a726cbfb05ed392e1c48870991f1cc412b879d0ed126ce4d98c8f075139263f38da69c8f1e743b24e4587aa30741e948eb91d60212721c08511da27fc49181fa9c8334143894e3f912e37941ea4e3d8e3227664ed89d89c771fa443e4e39803a064c6d24e35985e1f02464c8c91c6938de2c98bed08a61a3a71aca2310f9344e68983a69c6728844404e319c4e1c4a3adc75b1c5f22b45794d8d87e610946c683d49c5b227c3ed4e2b88ce2202714c4611101389e63d89d097c700345f1891e8eb71d6c70ac08b010e1c12708c7f910f9291e38e8a469bf7313451048d390d21de23adc75b1c2238546fd86cd0d22022c04387030cfe1a04579865911a5389642d8e23945e38765188a0091a72b4c57d8af71c3a21d4211841909a6136c5678e23145e234c510888110fa) (ReplayFast.packedGroup 6 0x3cba1efc38d07bd33de3928cf69d6b0e3475a495b884e256a753c40b1d4d336e1c28cda9873011461c41138072044a0fdc09f03f5037e01380de86c302841b0424580520912120c0290481090e0148242822f00e408b41118072044213dc03b04f509e601d827884fb00ec13e4531807a14c2299c03d0a65144e0158512987b00ac61e451180561442619c73d186501260128048809700940254f3d8f4a32224b2c31712c93cee20c89749dbf105476f4d49806635226a8c0411aa1152602285488bf302ac2fc40f5805e03d207bc02f01ed03e601780f886d702a41b5404f807e013a61fc301187d080e053820298570114615412d808204b2097c041025d04ce020813282630104098429980860a62149c043052504d6020813481f700bc07d42638062098a14bc043052d0a6e021829a852b010c14a4529806614a2130c03104c10976018825c84bf00c412f425b8062096a76ac0a71da931460178c509d2f16c474b4d558066355278bc24904a60be2459c71d0e4e1ca40068243116628744944ef587163aea733c73310161d9a616c04d02d5302e2c887e0944717dc2b44a078a8e1e5a4f7c3d31377379444a49938b221a1a386c70d16e925a62c8873910861f6a386c9930e1a12c45bc8aa315b612b42578099092e298c4578b7712d21cc44f788951466289451189bb0f422a8c56d878f185a17b44218b731c761a4434b8f1693df1c345518adb095a12bc04c84b116f2264c3d089690e62298c77a89bb8a86399a4b4c70d09622de426988af16ee12ac5a3899315462b6c25684af01322dbc3fc87a1092e32245b586d9117228d45198a1b144a25a44dd8a2310fa1a4434b8b6d10f214f424b8aa315b619a458281071b9221ac1ed82650f2a30b4605499393262dd24f1c5910bdd264e5b8870d09a612ac5a384b116f2125c14e8ad914c222bc5bb882b112a28d45198a371436289450489e312d227bc5118a0713262dbc3d38edf10f22ccc1b78c890cd22dac58283f71821264e4158d0b0e3a1fe46258d1104ee1d3c43f830d13253ce6682871693f728244fd4f378946225279ac04d02d93cce3e687669e4b1f44346495d943625724fbc6e316d923a612a876691bb28944fb483b9e4e20ec04288e9143e237479287f70fea0182798c5190a093cbe40587db0b621d92796c1eb08b13cae0678144988f0bb422b4bc9906220cc6238f2117923c92473c8e70109311e7908f27188d3ca618d82f89e4f1ab423788809e4b21fc43e846f08da1aac0304f23867e0cf41e94f21894a3c7e36f8896988f2f246234f1d8e721e5a78dc0d708de0ea278cc1ab07513c5e3438b6c91c701844e788e29e2b1b8c789c6030c753c46433874e9e1f2dcc786c7e910fd3c2e34b8b6c9e0b281c50489d69e070dbc08383f707ae25b43214efb997e26e277bc38510e13b16762885a9de736fc76cccd51c753b5e3d38878932713a44c948b7916e00324c9c85d10b60d842d189550a22273c4c9470d8e1a108c5ba4cf599ea224a75ecb6d16e636de34b8e3a97e70d840308bf312a133fe67f8456932328644c84cb38a7e27924c7ca1f131d314606081b301f1259610e82608eeb01340b1470d9de63af45a38ed90eea0d9c1b484df12ca2dbc628870d16e92fee112822308ad1c3676f8b330f52138c1ac88ad115e256c43c8b7916ee2c143868bfb058215743b44c5190de1ccc39b82f908ad1c3615b870d0fca1fa43b3873316e52fee3d48ad914c22a84167822f17f62dc439887910f2620842a58d3912c52fee1fb81070db20dbc4158d93146a286c4ae89691376284c1d583d707aa190c62880cf094a14bc5e649658eea3bcc75e8b471db23bec4b28b7492df14ac3c7496589c60d6414e88ad115e2de45bb8ed70ff22dc44ad8b050e1a258c41088251dee1e424b1cd931033388c42e470d820e0d6414e8ad914c22a8413282b712ea2ccc1b783f707ae259c4b58819144a28245118a0710fa1c34432495b809a19a40b5490f8d2e21f23bacebd168e3b6456d8a6317f63b7c599890f08c211ec23c847716ee01d42918b7506de1ea4456887916f219a4582810707ee25bc2aa877504ca0ae41eb876d12ce1f9478247758db20dbc165822f074e258c4ad898b144a270451d89670c86364c1eb8775104225924b7c36f05a60b441178265074e32cc1eb490f9d7a2d1c5fd8edf16663b6427281f516ea0dbc3d4829d15b2298455088ad10f22de43348b05020e0fdc40c83d704ca0b4402385550292243c4ed8a391b26208441589658f2a2dc240cc1070db225944b78a31131627444848a3b0e2e05246c98eaf0be6012c419881897f73b6477d8bfb08c211d423d8b3316ee36dc5ba4f01820e2c126dbcebd168e0dbc5b78d1b160a1fe408383f710fe289c50d895d12d20e9c1eb822f04ca0b2a5fdcb7509ca2dbc77d8ebd168e3b6414e8aa315b6298c4568d1b16f23b5476b86d916e22fec6db4ee5928e37225fdc4e51daa3b9422d886f17f621e429c855d0f261e3c28282870bce1f5c42a4db796de298c16982d1045e086c6db8b7308b62f6417682609de73af477987a91db218cc5518f0309be39a478081309e073af477987a91db22dd455186331e062ddc456887916f219a436c813102660e4c0f08d2309ca2dcc23087e91b7e3c2666a887e9de73bcc26f8aa31db2)) (q (ReplayFast.packedGroup 6 0x118c11c83a6a01b265c4c6500b8c1618240bc8bcaa013246433a86771ff61c9c2ce85c702ee15fc4cf8d649fcb17ec51a8a39135e34bc7f28918a00f276438750058c320eac283822f1a8d400e4a38892a0031a4c30b4fff9eca12741fa82711bca3ec27fec49d07a93fee39288351ff325347fbca3311253fd639887990f1d3fce28f85049fe31cc43b24fef8942127c5fb4fed86ee3f327f5c0fd07d53fa60bd8be6918300f424f88930bae23042994fe78146027c38b4ae395c6006400a801713493f964ec863b1fae1c3a7f1c5131fc300344ca4fd789ea172430b861501aa168c7eb4fdf86e225327eec92513ea355c3e04fdb839602d40cf817c9fb31c743918fc69faf144c4c6899717de1ca42994fd5893e39727e9c90511d53f461c682949f9f3d947e6c94d14653f2e39187210e3a00f46dc80d51f893f260fd88c5124525f60fd857f12fa248a7e3c03d0b9e3f16299800d13393f0e1b88c8b1a0225341d58ddb0e421c8c06e80d508c62fbc6b28fc18d4a3efe28786149f7b22ec4d14fbb966e1b3c59a4fb9923e07ea7dbc5fd0d261c3c38985cd11c2248c0fd819f034a19dc30b89af138d3ed6301863e9f673ecc36986d916f53ece5c386cf17253ec61bb83d29f5f0b9c3ef4fad8d2e2e3a7d5c6f90df600627d4c5df0bd215ba46ac2f511a93e9e53c8ab915e22c44389870f03f207dc7d2c5f50be62fda7d1cb8116fe3e8641187c09f3f03cc24483bc9f3b3d945c34f9b820e190a7cccb510fde2d327cbc69717253e560f282029f270d3c1a9822c9f230a343cb4f8f96a62d947b28bae9f1b145c3174f8b812e17947c4c7e3143e0bda7c3c5e90bca14127c2c0450082194a7c1c7ad18e21cec39e80409f0307bc0994f7f96063d945804f7d8bd215226c4c7251b113dee34b8b8c9ee33dc47bccbab0fde2e727bbcf651b7e2d427bac8230f7d3dce0f581949ee32eac7b38b9c9edf1cf439d8f5a9edb37547b5c7ef0e9d3da64ee89c51ecf1c7c3a74ea580623a927b2c49d112d291e5ce8b2d174a291c5ab4f638bda215c7b0c0930e093d7e018802f077d3d763a08701870e21c237ec701012a1bf27adc091011a1c127acc73f10e13d5e0f7812e9eab14842b44f538a2e15a27a8c1ef02693d3e39d878e9e9b0e1c438822107753d2e1de83c3070e09727a4c62d0c5616f436481bd12d7157c0b6421986ee1c7c134823305be0f5c10c896a9e8f1fa43fc8b969e8b06543464bb38e66147c2c9862f0fb6287c346880b17653c1655d8f050ff21a5c5c44ceb8d2e2dea50dca1b19d621f27a1ca8b0d92189a7a0c0330a3e2aba545c62d0382189a3adc75b0d6a2a2a79fc12907d53c1655d8ceb90fe119c34b8b3695870dac19083150fb92afe27d851b15352a2600d838915112aee715887d0ff22ce255bc7910aa61e5a549c4670ff22a4c559cc5910fd2abe1ca804100860fba555c68d15362a9e0388194954700c401783c2953f011402187968c6f18dc1eb4a9b8fb6287c40f4a978ed6287610e8a1c952708f46294a8f8c5a18ac2de8a8b8cfe1ae450f8074951303ac535c3bf077a0c8c12e4a1b943621f2525c66314871e7c43c4a3f8b261412518c663144b1e9443c4a1f8fb60c6c3f14a1d862e096a50dc69716b9286611d8c4a942f1c5478288648043299c0104a1394c6284a508ca5b1421283e53f8a0e941329ec50449ff950627fa4eeca7713b9276e52b89da939f293c4e749c994e627224e2ca6f1389270e52989c2934f297c4d349a594d6269250ac4ab19d5026652580989343292c4d0498b9492262a01fc02d007d00d652080349313008c4c4496580622592027c02d009d012604e8048809702740254049806e0122025c0370095026652180988033006404c4017802e026200ac01501310086553802094272a8c0104a1195360082507cabf0041282655d802093ff2b0c01049dd956e00824edca970041273e547802093932acc01049c5955e00824e1ca930041269e54f8020934b2aac01049a1951600824c5ca890041023e0478020811b02340104045808a0082021c043004100fe01f8020806b00d40104989947e0082048c09100410106020802080c32624030400d93120032042c9cf0109230e4e788c29307273c4d348e193fe2382462c9ff118922fe4ff88be92fb27fc4d248bb943222ea495ca191255241650c890491fb286447e48d994322362397ca1f0e5d25de50f89a09287287c4a148fb943e23ea4abca1d1305250650e894092032874480491994362462477ca1b11dd25365128a10817b289405e494b944a2712493ca2512ed23e651888f891eb28c447a48e594622392492ca3113850d064c583408627262c18948ed931623b248ec98b12f906be4ed81ae9237276c4e4421994120862436ca1710d92466509886c91f3283c43648f7942a21b2397c9dd0e5d0e064ab8380868325341a0431392960c4a10cc927043123d6492821883bb24740ee41af923606ba479c919035d02f647a80bc91df23dc05e48ed91f202f2472c8f301790216477808491c323b4042406191ca018246fc8df00c123164708060801b231400648c39186003245fc8bf001922ee45d800c986f1d0461b44a9905612a26cbc7f91b2d345e38e8d16983b00e460e4bcd80762f32701c0c91c0539c600c8e70916700a44594f2f8e66) (ReplayFast.packedGroup 6 0x2d345be9075172943ce34b86d31c56335444b4a858afe26a40308a85001943c60e880b502fd43be0e990b6a1db149431750e9802e270a871c66721963f9c52688df118a23f448b90e6a1a30eb405880de9b871bcc37784b31d35320600b8a0898132d4c8688b10917b412c1b884671c5621fc3558c81000a225c51a8a331472257449389d918ea376c21e843b04623f9c01bc8e321d90016715869106e2119c36c8037117a00145688add0cb23a7464d80cd181122f608a8c751b862962002c6df08ce21fc6408e2b0d56412c1b890e3118a001401c8a99122e0f540bf8967124e10f201bce2b0e121b64366869106e2119c8748037013a2b7480f8e9d18822b1406680fd117a052201bce2b0e121b6436f86cd08ce21fc64086ab20960dc487188c5000a00e401b8aa5122e407c0bf8a8d087a05244868978a0970dc4233904aa1db42dc4a4807f21d71fa417150e99a06299480f8a4ca1cf42f406f817f075a074411886430c7e13cc45d504b9e4e289c510895d18fe412a872cad914c219b41b8846721ca225c51a8a3312ba378c65f892707aa38ac21e81d10d5642da872caa115b2298433683710db2438c6728b6b197e2c143308c9a9e373c9c62c8f1a99cb1b7436f837108ce438c5138a2112ba31fc64183a9087a10ec44a80cf19c9438e36e86df06e2119c715887f0d5632045fa8bc71066225451a8a3312ba249c870d0b7087932061b88c80a1bf28ac4ec87129d5b240c4908bc703f63ab26a0c65b1a81437636686d9203e2c7a86dc0cd075943665e1887ea1af02bc303863ea1ab2fd48648bc69d5b1c5c75685c90c0e044432150d384720eb26a0c12307d635041f7838d071e189c27c8042a1a31b3436c901f1705433e54c8aad219b10345184575893e12841b884670dba22444758bc711762fd482385750fea1cac3df50cb8cb2199c58350c98dba418c2e686ab1f921c5a3dbc7b705c53cae01380250006051a483c49f093a12841b886dd0db21c244708bc71a06245c4838bf5060a10fc0bf90891e5520ee5a38b0521562daa3d9ca271c561aac348846710fe3c9c51a8979093e12841b88c751bb6403c1d4883b216e08c46b280cd154210fc4a08e9d05c62a943d98d92a18f14943b650c592c233e40a350b9893e128485c483b946a25e471586ab1e4e127c250837108ce376c80790b704622fd4471843f178e252436e82e31076224a861c5250c4d43066ed900f217f08c45f350bd8c0e02d431f50bb8a3e189a85ccbf510622f1a13ec27d055942de1b8900f07522314058891702fd42d60e68712a16707ec75650b186e2289c510895d123231fc21e843b042e1ef4171805b047205fc857c0d507593206807830519022562856c0dd075942ae330901ca1530eb430b90a784624232852c60101aa185a851c9f111ed337e3758cde9a631bac6988d1ca1432c642068a9114a22b241b8906311ce2f1c4b883ff01b6357c1d68db9211a2c7c11b8f3d1645427e28490638dba418a284c8e70a122f1a84ecfa50e1d426e4158b3aa133209459e45099aca142445b50978a7e195284ac305087d424e3918721116d424636c9052a11f40e46af908d8bfe180445b508b83aa07e4384817f0c021ed2844c0b5022d421e2838768a10b1ccc3b3508391ce2f1c47588bb1aca40e4284508184460bda7eac4a11fa941fe4ac8d01190622e444b8b850d9a19843288c9b02462d5264dc96714660f5444b80fd193541f602482b0a0f717ec5c35079936636e26d5c8f91b5541de1c6838f13fd41d60919070a0e741bc14786550dde4132838c65f0a7e194a837c28f0a8e4132836c825174d0ad604e80a1056941ae16c843ea0d323e4391871d04fa0d7c156433d82de1a22199c333067a0ab2833c61d204e143c6b2506591ce2f1c6b290390a1e1872284c5ff0a1218527e9c37115722bc47e9895917c231fc1ea8f23016a10f27e9c371209e0ea406a8ab915e23c8c83289669e470f547918fd302254196493843d19ca10ea831c5cd0e1d418639c87dca0bf20945cb505d884a1034580505b8bea1c5282cc85d10b60d747d250578bfe1cac48c50558e820bac3ee50538bf618fa828c5fb1231413e1b8846501ba0ea2826c019002a010a825c3a9034210f2824ce8510562e8a823c2ab12860b8c21f80b102fd4116399880d0ed5410e3fd85f510b541060fd8714939b08f43ab46b380c227343594ce58672339281fc5e51d2d40f64128bd49f8708f47e1503b8d2617f41b8835b1abe08c411c89ab1916249447c89d30cee19d4387817702f613dc2ce8be6a0731aa43528bf4a01f0dc48075037875640d643386130ea540ce4158bd4a06313bc289502f846208e44f0502d8a563442642cc85075540ae1d58c9199221872649c6530ca215142a0870301260a52216c6930bfa0dc41fd80db1abe26ac4da8925194219dc21683a88f6b0fec1adc0db1926357a189c4f71466252c51d8d570e5a15dc2bc87b5116e2fbc6b28bc708c608e41ad8312a05313dc38f8723116e003449089a903f61c542ce85c70afd409e2ff860117dd2f8e5f181faa04b182c45d502395d22ac45fb5021847a382e6768d010ea6382c1d5501f8cb640760918650a03709bc1358bcaa03317c438750179d0a31c41e585ed03de1c0a80ac50720271da43b2832504b5404609183eaa01f)))) (q (q (q (ReplayFast.packedGroup 6 0x127c470892322163c8c5fa89d513a61a54697894b0cee18fc0bd8fd4a22f1ce435b9073223e21c41c7838d223a2a7a460c42b1f1e224c4158ba11b7e2e9c39c8af314f62ca44108137222e447c5c788c110e20e3c1c69119153d23061fd8af106e22e0c30191211182241c807512186e2241c4bc48c19706180c09b889715722bc44498831221620ac53c849f09422fd434a8fa713aa34bc4608918a23f1ce435b88710d0e0e3c1c68593153d445e39c8a8f0dfa21c41c7838d222e2a7a547c7390d6e21c41c7838d153e164c3f18a1f0d1a0bdc78c8291156e2a3a88ecf8b0b261c1488dc1eb0d1944662a2865507ca1e5a88bcf8b0a8a1c0c0f78c64a0833e9482050a794822a3454c840b1927196c649509f847a1c7470550959ee60e3434688710e823a5a845c2910f2d422627a863aa0d30a2c1f44f198366030407a4c0984fa1b3436c8b29175a2e0c06b889510563a145d048c7836618ba3dac6d3171e1b645c186cd18122c441fa865b1e3205166808c9a81af1b343698b8f0d6e1a240b786d917062bc455c86dd0dbe1274448910b18120fec06b837108c60d7c807895f12b2393c63f909510b9035e1fd86b715e22ae45798a7b14f241a44af89611c9e33e43da80d703f2051407e88c68f6b2fd482c859b0f6941ae64f888ca0d30fec1b8842b2057195c78c4fb790b6218c18583609e331adc74886270c561a2434380cd036603040ca84fb0b620ea404a808708c2165c5ef888c9adb0dc478c47b5993e35b2216c79b079509f613e872f16521ed45ba8897085a2e3a3dacb750f6a233e3498b8e8f6b225c24f84a111260dc45c78ab915e236fc418910b12ee17f47db89d513a626bc48c894b0c2a19d4277859f0afd1cbe3698b8e84fb1cbc4678b290f6a09f45ba4fd39012223213ec3fb112e127c25088931eca19b41b886a9175a29e455c8af11b7e20c44158ba7178e23ac5d082ab207210c439c846304720d7c807895f12b224f463f8fd3087e05fc003827c9fa72ae453c882105aa0b643ee908d101241a45cc47b58f6a2dd278cc4651e313c8e0fd8fa50e2d1ed64498821112e127c2508f650cda0dc43548bad14f22ae45788b53162236fc418882b174e2f1c5d08739055640e43da846304722e0c2fd8907075a03540bf8fd50c7e26e4493894d087e424c16a902a920f224c41588970942256463d88f9118318ec27a88c0919f2ca47918b7515e20fec36e86df0d9a1a44336837114f22ae4344816f120e22544198bc72072118c467900e920f2ae453c86a50d520fec38386dd1122442c81c8463201e257c4ac896106be393c63f8cf9120e2182791cb750cda444c57886d90dba1b7c53c8ab916a612741fa8bd51fa6118c81c8833178d1ed65798a7b0856125c20590728e5f10ac3da8f8f16523c8c5ba83fb0dba1b7c1b880db12162eb453c8ab916a612743978bd49e472dd457886d90dba1b7c336837114f22ae45a9849d07ea2f547e9846508c620cc4738fa5123e07ec479c71913aa26bc6f190a51e451ed6336911911e62ca45ba83fb112e127c250889306e2036c4858a79157220c488582ab20d6118c11c900f0f6a2564300908d18fe0b6421f805b02fd41ae55c8a7907f6036c48581371f4e27544d7895d211e419611883aa91e723cc5944d7190121daa479c8f316e925e61b884651ae123ce1fd86dd0dbe0dc406d890b11e622545d68a7915721cbe419872f135e2574852900f209e0eac11885088e5f1b341fd80db121629e453d8af3157225e436f86dd178e41ac4108371105620945d08ba70e721cbc0ce846517be445c21d472f97422e9c39c8ab907f6036c4858bc7055627544bc8a790cda0dc47d287190e5e0eac84589610882326416a906520571f744048b988e5f250c1558371047a08c4171908d211e11044d5817f11f20024397490b8146027c04e8719029624344ea48f381b60fec36e8371175a29e455c910b11e626bc4ae8d5f214e0eaa479c6dd0dbe127c55c88eb120a036c1fd86d9078a242c23281f9209e23cc4b0908919f20512485c6cd0dbe1b7424f8a7914f62bcc55c910b0db22e0c4bc906b140a275444880db07f60dc484f890b205541ae1b882ff08c608e45ff87b50d1242340b7906aa0572ae453c80db07f62fd47d2911b01fa051c4319059055216ac815511b957229e432886550a96154c82c90430fca1fac5cc8e4d174d427e1b88c8b1a02429480783ab0462427a88cd11316ea2bc44498821112e127c2508497078a10ac5d68a7b15e62ae4588840b1b7e20c44158ba711ce2e8448f8739223226bc69790a51faa41cc8298b82a0e7048c1f583ef1d6a0e3c1488aaf20e615141d2511986e225e44ea871303f60674232819f17be10fc88bc2d50fb944560fd89210bea2fd2889c6d917061b3458881232223197c328510f83f63e9438c510d88d221fc182843aa217128424f8bc6a2131034597510786ee3ff22d3c897093e1284440887d0e1e418c23485a717ed441633290c2a2072b3c00a8019002e276a880cfb1165d43fe09c871292fb13dc389870f03f6171c48f897d0e5a2fba87eccbf1c55324e09183ef07d60e341c78c93155d25f630a87130e1e168c4be4f0b8d4e3c2a87dc73118e543e67f390630e263ee647381a51f7143de36990630e1e2f1c5fa88b70b3a182433a50f59616) (ReplayFast.packedGroup 6 0x17f4349903b129a19d433b871b0ae605ec0bc831320522e9c5cc88090fc22874610876a8a1309f406b837116522eb45ba8a3512ba403c82788070dbe1b743da8af1157229e4284911316a52f8e091840b15e629ec5f190730caa3a9c1f684b320dd142636e86df12ba413c8078de3135e0dc424e83d304d209b45e39039214a14225f1c123071e0e3432a854514111ed65788ab914f228dc7278a351bbe25744d780db0f6a0eac5d0822f047a08c4318882b1732423c2839059178e1f94137876b0e361de2403cb2916ea19b451a895d209e377c1b8880717423ffc4158b5317c62c444fe8ce1170527f62058ba1024627f438d87250e3a2e9c5cc880910e20e3c1c68a0917da287428c876a93fb2bcc3bb87790a56099432a83ed07de1bcc377838f071a12cc4fe4ce186e228d44ae904f17c6403c5788ab914f228e44ec8a33124e34bc2fd863b20a63f0c7fd852f1b9a2e645d386910d4a40e47e98d652216118448890f108792f8e5788ab914f228e44ec8a3512ba26bc06d83a90756118411e863117322a3c6af8ffb0d223f4c5d34a8fa05e183c2fa870e900f2ca45ba8a3512ba413c1b887b516ea201c59449fd80322822403cb110ede28d44ae904f201e2bc455c8a791bc628cc1b88ed1170617ec7e18a351a5e28cc2fd863b1fca253481c84f51bb11ed65788ab914f228d44ae89af01b60eac117823d17321cc431885070f361da2318c61d0c321a948174267871e21c206bc27d146a25741b8842b04ce1b3436986d916522eb45c78b8301ae1ed41fd902a84cf09f451b8e4f146a25741b88a8f16522eb453d8af3171e099c5888ce117423ffc5a9880710560bfc231823906be0b1c1d6885d019a1ff45cc86650c61201e5888af1157229e45d68a371c9e28cc4a58927146a377c4158e071ff625344608be3174e1c7439487270d221a545cc8d6511c63f4c5f789fd100e11840bd9059094210f2703c8670c061ddc5c1852b1c0d2f8e51c89d91466252c51a894d118219dc80487290e4e05ec0bc8be30e2933861338b11165228d46f1837119c22e0c7688b2907ea41d45a94ed1a0e241d47b74ce199c22e3a460c699118139965d3871f1731338651983710c06253438d876f16222bc45798a7b14f228d4697863f0c7613d467083f516a639943328fd49ccb28e44ec8a3312961a444608691058e0bfc6e64ce1946a34bc301863b0c7e28e44ec895d201e33846e6869517ea376649089990a6628e44ec8a351a5e02048594dcd8e261c3c0e5911484cf2e3c594826717420dc451a895d07f625e4807882b1bb204dc5788a7914722764519894b1bbe394c32b8dcd0d223e9c387826f1da240226eccaf1157229e451b8e4f146a34bc5198b830c0618fc4a68101020a1ca43938dd917de0d746b285f510c5099e5948a3507f62bcc09b804f171e378c1b8876f04ce31c47328f6f81fa3ff45a94e6594f631c429f8e850cae07bc09487030bbe17b47d48f530f3628247c18db284cf28d44ae83fb201e25e455c8a791a5e24ec51983711706180c31f894d0c76040408284f51bb2020c1ae8fc50462099c1564dd987f604dc5788ab914f228e44ec8a3512ba3e9c7d286950e2e359409c906517dd2a3e5d6827d146a25741b886b716522a3c5888dd916a60fd47324dd984fa2ca45478b110d6e28d4729842b1bb22e843328dcd8c4e430c2838dcd17313996332862b218603347328b989bb341ac57986b71d2219946ec862b0c4e3f543438f8f01ca145c39e80911d2d376674886650c563f540728f6e8d6716b43594ce19472276451a895d06e211946b68dd907512a3e13e8b291472276451b8e4f146a378c4ae8e5314660dc41fd8a8f19c22d4c24e8fff07aa2e8484ac0fd18e1338659486b71d2219b44939095174220ac6705095965204dc35b8e910cda249c215909519c30fec8078979026e2bc455c8af314f218341b890e119c1425657986b71d22209488b8f8f174d2a3e13e860d0cda2ca41fd8a3512ba403c4bc81370d6e3a4451c89d9146e393c51989271bc6394c1b88b8321c242545d08a8f16a612746085095a01e2bc455c8af314f20dc44158ce1a12a41643f2888d08c2327c21e859b216d2a3e3368b29146a25748078af115722bcc53c86b71d2228e44ec8a371c9e394c84a8a8f1f1e2e9c4128ce0951f2bc455c8a7916521adc336842b222e2a3c6708ba6a1c304dc5788a7900fe07dc7d387170bea1aca670ca3512ba403c51b8e4f1466249c1b890590fca1fac446846121c12a3e57986b71d221ce4547887110860e3c1c68705141207ac670511795e61adc7488821104a2a3c5d3509595e22ae45798a790c1a128424f8fa70d66166c2d485ad193e41644e6888d104a2e644048ba6a0d71adc32d862b01ca03bc3138e91203e1bbc091865309f242540224f8f8d6e1a1c88f858b0f9641aa604c38d13971d044384907871a307a460c1770ced09f613e860d0856302444b8893092e20845948bad14f229ec5798ab915e23e3c6df882b174e2e8439c88c11622102c88b8b8f19262e0c30189cb120d3f564388627071e0e3428b8a08920f225c44988310c06442c4bb88fb1b7e3d941b88fd5120e017c2318239075a037c004817b21ae15fc4dc894b0cf9272e1b8819d0d3211940bb8bdf0cee1f744e582d5123a10fa7eac6030942)) (q (ReplayFast.packedGroup 6 0x3346b68bf49cbf1e9487a4d41a19621e475084671c563c9c43f86910d5620043fc8a5920461e645858b4d1a822df252cca5914ca35045264cf99eca417444b8dbf112625ee418882b0cda23ca4b0ca6d0f3229c2479c49f0942183423383710cc6292c5388ae92216239c512898f172a08f43fc88f3144e2884729895d18fe3afc3a883ad00be0174391904691e7119c7158f2710fe1aac4028d648c6319b406b831308ce0dc41fd8f1b0c6228d45198a3912ba32fc49389d918a631d48078e2b117a21fc11886ab0942127c7f390b71aca10fc4a090ea8c63035c189866d11263d9444b860d0c6229645688a991b7e20c43d9895d0d6518c644983fb081a18c23d9c3fb18a608c4807846706e20ea424f84a11e36442c7d28ed1208e1aac803897a8d67127c250837107f63c6c23389d5144e3f9c715887f11ce1ecc355880112c2359467c8f2a8c63198c5258a25152620ac5ca431381ae0c4c4578b2a8627035c35988af16ee23cc51a8ddf0c621b3436c8b850cba1934295853f174620ac688877d173609c41898f3c8c6328cc51a8631162610941b886691f1e3e9c5d18fff16aa28945cd8e5f0e3a14ac4a685fb177a2e127d3c42514853e3e3348ddf092e12745aa8a4317463e9c7c78b849f4f3cf40918b9b07de09946854f8f8bf6246438e8a251735376607e9052980b14ac547c5fb0c7518c651c89d9146a25744d78a7d15ea2af41b883fb01b625e41d5822f047a18c45cd8507151e246453fc71b0f4a1da2479ca7d15ea2af41b88a7f0dbe1b7436c8dd9162630145aa849d07ea2f5483f8833201e413c5e38fa52072390c4794dd98db22e146ec8895104220944158ba917461ce47b7c79f0795376606d83fb0db22e143668371093a0c4c79e865d1736193411e852b0a7e0eac5d1895f13e2344253fc8971eca224c6df849716aa0c4c410882b17522e8c39c8af714fe1e7c3c787910a7214f41478291141e3386826838f024a0faa649c9990a61290e3348a4297a713d42994bb38cba2f4a359cce1146e393c51a8ddf1ca628cc06b86b317662e447b78b13084a199c36983711926292c5d18a31173608f438e882b1f4e382a649cb9114fe10ac24b849d16aa324c5258a31170a2e8c6ec8b9a99c3035c3598bb317223dbc58984250da633844494f83924a27427b7c6d31f0628d45198de307f60dc47b7849d07aa3ffc07e81071f1d3dbe33183131edd3e0e3698f6511260c4c6704ed187f625e48078bf49bb3180c38e891898431c6c63449218bba17e2359c0d706e21acc5d98dd9146a28cc51b8e531bc6377c7278f83162610944908b5507ea0f4c1388c2092430dc46028ed119c224847d3ca7d157a18345258a3117462e6c38e8e5f2086342c4a6875309d20a8c135851110c626342f9899717de181c2984ed18cce0dc47684f8386e20fec7c18b5507aa0f4c07e810704e23e3e5c28c7117453e0e20686631edf0fec768ca4b14622e8c84f8b9a9c0f10345254dd991722e1444b86cd209222525d9c8af01ad25f67b9868c8d67035c250849d093e25f451a8a371472394c4ae8e4f13b22ecc1f983fb115e2d545898ce10d66301636686d918091ace49083fb1626199c1f983710d6611941d680cd0c5a141c5258a311746370e63b8b9a92430fcc76846b387e6370c1fd8b130cce29f457a8abd0d6624826e1c35f10ba1ff4703492187f629f457a8abd07e641044908bf52086381a359c66d0c1a1a44359862b019a35b61b8846321a52ece06b897d1472276451b8e4f1466249c51a895d093a22bc5aa83131ada1b3436c8b851766407c5894d6d95ea2af424f84a1092e19b43068dc319c235b46ec84651bb63b4611e8e0794622e6a6ecd00f06e231d47d2904120b2218c38a892106b207d45fa84e50fd611841d48ddb0462411a6b6d00f06e231d46b686b38d6641626e1caf5157a403c1b88c75093e128430689791f4a338482c86b30e1d33864158c2194962e8a5f1c663218525f624e842b17c625f436686d9115e2d545898c05a1562e125f1c49d085625f436686d9176704dc457831316aa2e14555c6591882193443c812913fa1ae407a854d0c5927f674e8f190d1125f6449882112fa1ad411486b90d6e29fc5aa80751b7e20ac5d48ba30e7221c450f838f071a164c507497d912620844578b551b7e20ac5d48ba30e7221c41c7838d141e201e5d985931556142688d86868627103413ec8af16a9035e478827d01ae2ca45d6850907e60fd41fd8b5322262dd41898b11157229e451c89d91466252c51a89af06e2201c5c785fd0d26253446086750cee42940bc897c900f2e844158ab915e629ec53c8a351bbe28cc4fe8b830bf625347fd871b0e3a2e9c5cc8fe510121a447e98c9f0a46162c397c76b143a1f82189cb7515e22ae453c8b2914722764519894b06e21cbc5c785fd0d26253446086750cee1c6c2b9817b02f20c4c8148ba7173220243f0879b0f6b28743b3472f8ede2c44215866d0f6a2e0c5ba8a35135e1cbc35480dd1b711ed65798a7b17c6370c839472f96ea2bc455c8a79165228e44ec8a33124e28d4697895d06e22e0c2fd863b20a6253427a8dd9055643c43978463047210fc1d682d918091cbe81c8dcc8a13035c13e8b7515e22ae453c8bad165228e44ec8a33129628d44ae89af06e2413c284872f171e) (ReplayFast.packedGroup 6 0x32fc4938a5918a6403c715887f087a10ec11886ab006d0b661fd8d5880bb127402e86cd0db218c4384883b11f60b645468a9921562a9247dcac515a242ac56e42d98da60dc42338e2b144e257452c8a2118fe26bc36e849f0942442c47582ab11f6035406e817f087e242c16c908d11762464277861492170dc471584670942037436e849f11c2248c513895d14b228ac4ec910e91f7296485447098d4e20ea318c46706e20fec350863115421a9c06d8e2b0d6731641d446a195b21a9c06d890a8c630dc41fd8f1b0da6119c3188e2b144e28a4510895d13f631fc52c8c530752403c359463186e20fec78d88910dba1aac353870714c233e202ec49d0c6241743508a211906224c7ea86a1145627643d98a211906224c5138d2f12ba127c250805d00b635b487c849d092e10ac3538f0b15b6298c5a38b05106220ac8858b7111f641cc06f90d716d501763508a2b13b21ecc5108c8311260dc42338a2712ba296463f8e530e12257c4b0805d01ba0eb4118823d13fa418c88549fd935e263c84689192062186a4b0c37108ce257452c849f09424324721871292bf224c1b88a59093e12845828dbf1062442c4708943131e248c820805d1f8a1c543348859144a2dbc11e8ebe8e131ab438447b395b21a9c67547098d5642e2350c49f0942119c7158f2710fe1aac3538a6115b22a844008fef118a20c44918893147227647914631893e1284233837107f63c6c3188a27144228ac4ae8c7f124a320c4ec8a5918a60ea480788930462036c0678ad9154236fc418910b1fde411c35090f68c630dc41fd8f1b093e119c715887f0d561a9c34b8a6115b22a843f488011fde238c4188949112628d4519895d124e314c8778fc28aeb149431641458c0a18ea002c0d70626119c43d83710c621b3436980051f6619642ba87b3161221e480f8f491696033424e83f5028a0ea22bac6d315c22aa453486dd0dbe0dc41fd8f1b19ca224450d910b144e28a44ae8e4f1da2403c3ff9058800b1b6436f86d308ce0dc42ba895f0e120fd4002904b144e28844ae8de318fe0ea41ea843d0162044c66090f08e131b6436e86df0da61b34233837120ba1c244fe89611c56289c510895d18fe320c21e843b112a20cc412808511c2252448b8a9702fe016c0d082e304620eb254bc007016235b417149618db2432c36689fd0e121b7436f846706e21a4435586ad0e0e18ac0668961112a28d451b895d1c9e0ea41d682a710c525862338371106620ac5e3887912c221fc5138a211456257464189d914b235b486a496190021fe44b08bf492bf1b6486586cd0856125c24e905d13fa257c7158a271ca635043f287e90ff22a5c6818a311699340e62081231a052a5e5a48b8116fa1ccc438838f071a00847a08a9717d9350636c90cb0d9a340c6a0901f14963cf45a78e01169935065258a2516fe38045be4d03a1962c1c3268a4b1e7a14ac5868e89161531561af880110b929660138029075927f65468a99203e2a924afc49d092e1b64750869114b21c1c35686ab0d9a1c2444886dd22163fbc4af8f8e8e132b14568901f15b915d636f86d308ce0dc41fd8f1b0aea00145138a2112ba31fc1d48c53201e10f421d80cf046205fc48b8c5519062254419882505c515d61fd8a9306e23c6c233849d0e1238ac5138a291442257472789fb18fe31d41d48c53201e033c11890cf1122127c36f86d31f4a15d4479c0a110c51c26448837107f63c6c09b86d90dba1b3423386910d561c243838d0311e633e44fe8aa499f3442c7f78ed112bf0d7c400895f1c9e2182479c9fd15b91ace06782310ae918c618980d70c621acc3d988f3146632fc5188f0491e7035c18986310d6610ac44b8f65092e23cc01e80391552429c34b8aa51c56180c5138d2f0c8923ce449882b1062225c24f84a11b7e035c18986310d661ecc2338a1b144e2884515895d18fe27644798ceb2216250c3898fc51c8533ae051809f0e2923ce34b88f2943710ac7158f2714361aac34b880114d22b847f747b3a0ba109424e90f316111ace233837107f63c6c3598a35146625746978cbf075231d471580cd019e1a4435586971d3a2aa45708ceb2182181484489188d670fec549860d112e3d944498dbf1062433c24f84a106e20fec78d86b3121a2574795900f1f4a1ecc34b897b9c5622f670c870e8f672b843d946b3944e1acc34b8e2a8c63035c18984670cda18c467c8a35146628dc51c895d1a5e377c65f89271c9e2764715887f0d221fe47fe88bd151a2ab433390c2917b119c43f87f910021fa43f28e2b0d561a44793866d0c1a0dc44bd88bd087a10ec1fa90e30c5603341d6802905420a9c1188d4110561df43bc88630e4e028c2f988df087222ec85e85309a831a4431580cd075a08c4014866d0c1a21e46a088630146237c46288fd122e439c72f4d4185aa208441982e31292238c576906115d125ee233887f10021fa471586911d221aac7938371092e128424e849f12f6432c52c862b1f4a03341d483ad054e218c418882b1a8125ee24f849d0942119c1b88ead0c5603341d483ad00520a9c7d2897b10c53e960518fa49d5b199c7f38ead149a2fd27fec3f320ba127445e4cf99eca224c82e8cf91fab2a344158a4315613f1602d8371034a067c1d68fc3887e08c41714f8f9d421a44355862b14b2))) (q (q (ReplayFast.packedGroup 6 0x31125f8c72517e13ffe3af87610b853e264378f889ffb14844034fd5802e00640204fc58dc62df27e1c5fd0ced3e3e05f80f49e93082418182e29e830c0c121420d841a090a08ac027004a045463a90c514993c8e39389189e371fe442d4f05946a34bc8294a2d9442249433a491d923a28b2768cc9910d9392611e8e489d5b224c6df882b173d397e6bd8e199a2a36fa6f9c0cd0c3135b660988f691e7028c4794d59893e3506419889498cf204c6334ceb856a08f45724ce59406216a670c03d0072190258bc725129929661b884652159295628787fb139910b6398842c8093296406b8b43162e012436686d914aa2cd262dc4f5159e359435587ff10f92b3e3568a7f88d6220252ac65d0c9a1944295853f0a7614dc59d882b14aa225451a8ddf1a221df459c827122123cf252ac497093a2cbc206812b0252440c4ed88d7871a41a2024ca7f01ae29645a18049162d13d62348245900221fa024cacd152a29545678897146a28cc51b8e53135e24ec6f18d2f1bbe32fc7278ce518aa3504597837718b62cec4fe827119f21df43bc8ce11f620f6c59c84f507f23cf459a810f021a14bc46188b7125a235c5e3824500920d741574c5b86ee33ac1f9842507aa2bfc07e810718b62cd26a0cacf112e28d46f18d2f19ca28e44ec8a371c9e28cc65f8ddf135e394c2068ceb167633e459c8a3100ba2ccc57f86a70e26340c79e8b349a0734bc4d79053027236e267ccd0b0ff237cc6254ceb8f3e292c59986a710fa2aec3f287311e7a1d9459a85071b8d3396410882510562cf459d87390f3e3dbc3c8878f166a09942958ce114962a3c5994ce187e610348804acf959a2a5452a84970942127424f8b2f081a2b3c4498a33146e28e465f8e4f13b2315467086ad0d4e416459987f914622ce2670c88108d64272567cacf14ae2084412882b167a2cec39c879f0f221e3c14782910a7214f467080429983224c631ca3514722f264d78d2f13b236e487f90529557386443e4a7f81ae2d044578a5981ae2cfa4fec72904d61de23dac73910121e6c3da87dc91fb1a2478c862e91f71e6c87d40d786e200145408ac115f22cb44fe8467175e23ec1fd8b1511fa2e7411e87f910fe289c5148e53127625747278e01139a1d441d68ba50a0e1c6c3908723019a29645bc850f01ae037406a88d711761e7c02488df18aa0d7c4108c63055d2966333862c91fb2cb45d788fb07f62c541f9805c91f72cb447d8a93173923ee5d788fb194228b471586910d4e2f8c5bc48fb975e29645bc86a71c5628ac4ec8a2706e2119c59682d9209e314c1178af915822a0447d88fd135e0dc430a89190a0e29fa47dcb2d0d4e38ac51389af209e403c2338371145627646978de305b22be454088fb1b9a414c5c34a97a1be38aa548c9d90e2929665d7846706e20ea40668a518cc615d24fec005176222bc4fe4a1b91b2237a4fec005175d258638781cf0e31257e2fa85ab10b523f6118902f204e17d448f88fc92171e6c3b248fd8e32073c0fd48fb962a2be45608a811b9a1c4c38781f50bea197c462892303f607341ea8b570816048c0b380cd075640bc30b472b8e5622ea41dc525100f195c31347b78d6e18aa189c6570c55085e10b87b681af08f4857909280bb19a451240378ffe216a002c0d706e20c4c43d8467000a2b245488037163a1a9c7158a27144228ac4d7895d1a5e31fc64189d900ba43cc21e843b112e317c44a81d506721b345e382ab164205bc58e86890d1e16cc365819d214a05fa02ec3710942127424f8b1900ba1b3436c8b1f21562bf406d90a1075101764498dbf104220ac5938b250e723dbc3cf8b1f180a1e3a01bc0050626035c01b805c8f6716c4346405da1e62a445288ac906e2017444b88b918be225436686df163e20cc412882b0cb2193462088eb164e2c942a280fd08621ce443880c7138608141c6827b16320f6c5e48709997e259a02ecb2114a22b242338371146a28cc4ae8cbf124e38ac793887f087a10ec88686910d561f943f487f902de0b5446f88c511c62c9c591892b122e252439987dd0d121a342f3805d02fe001c0588243075901760e3807f0e0a0b8c74e820921b500de06b80050626119c24e8b19081a017457e90dd006d017600280d7093a2c642068313026e017436686d30db22c845558b1e80bb127458c840d08ce00de01b8e2b1442320c449882b14962c9201bc49d1632127c250849715222944564887b08561a4435586ad0d2e2c8401b8a33146e32fc727887f10023fbc7d288e3106225541b08862806f294c4498dbf104220ac5938b250e7221c41c7838d100e2aba002c31301ae001402e90f308ce0dc401b87090d9a1b7c36e86d90f661a9c7158a27144232fc6f18c83112a23f441d8ac515ba23ec33083f5193523f601c803b151a2a941ed90ab153120ee1b88a2118fe10ec19c843d144e257452c808511c22f1c4a4891721621804846817f046242b23d9c0370e121b6436690f316da20ec1fa904b21c91c262338371112e28d45198a3912ba32fc49389d914b238ac793887f087a44343d986ab0d4e1f9446f88fd0fd21fe45b98b6f0e6618c411790d08c631e943b34037a1e6119c1b88037112e18c435382d90d433164715463187f61a841b88f1b21e629845508ce4806f0fec35083711e36119c51a8a3312ba) (ReplayFast.packedGroup 6 0x22543698021134a048c66583ed14ee0a2441a89c8a22f1a1c865c5ed0fb53c1e42386f5114d073e0e681cf112d01b6205812319b100ce53d88af006501ae1a8829480670044007801314f6445c0118a5700d600cc0368031141e4404541913721961e9c3cc89c9105601244d3840d09560fa4132829506963c1c3b58d2310393c1e38d877908ae3c1c4f6513780d600cc03680310eda1da4399881c9ae31ccc6b8513586f618044a650cb8026004400790caa267041c829513189020f02865c7e90ff2432c4ee873314dd44be34e8880a25b17f434e8616a2570bcc22f50e18c9615a2864c5d50eed42fe17984c308bd419e11c90bea03f209444a4dc18f4221e252dc8b7203d0ce63678dc88047004c008800f14f6008c86a402f8bfa35843718dc080470044007801314f6008c8648a1280470044007801300620ce453d8f3b13b600bc4e78a5b004629bc8808a830d4e419c01087a50cba434a833c6d9217100be0118a6f14f619a453d8425001e00bc016816902da07fc79e8134804729ec8808a830046293c524c66921a629061e690e08047296c008800f002600c419c8a7b1e76276c06d83f706de292452080230ff22acc237846d22560eac11b86a710fa289c4d790670c2d44ae4ae9129944e3602893c825186944961498796a24702c40be424588da0912890c6d3112e19dc24b90dd82de1162748c473118a260219cc339002600440078a088673003c00880130672435262fc6af10f90ce68808a8314be296c24e8377149229040098011001e44844ed90f308ce035c7488e2b1aa6289c510895d1bc6320c63f8f211172317c21e843b00420ce45e382ab14f6108c89183f7149e198443c8ed721b9448e1d483d5034243c2890c0130022003c88b8a08899b0efc26683c0a23f174c88ec4eb0af9446e73f83d6a16b1b6c85a5119821e18fa238c8c5130211c288bca57005e00c4884511589be0b22889c4b1221f11ec22b510988320efa880c8ad14f543fe23a8456a1f7208c3928caaa1f31b344534f1f89423c7a87bc5fd0c2d16962d185a51b8d43d60d681a91b7143be143836706ad42c68588688a1d70a1425983eea19700cc01890caa18b1f4422d50ad85e61f72748c0130022003c34886a71d22284a3a3ccbf10fa322c4a687470c29313e1d5874d0c39295e0098011001e295c5044aa383e207ac22d4a57a1a2313c52b838514be003c008801321d62a8c2458a0f08c243148568a630d4e22045108c7f190601b403486cb0706296c7b28eb70d9a1b4c0b78689134943ae627841914ad3a96390872317dd313e00780110026313c86a49b393661872627c0130022003c62787a50f3e29bc4e483cd21a1313e8628c4f07e63222627c86f1d4a29bc86290ad14c600cc01680130022003c32e856d10f214ac29f89c9189e036c2128a4e989f1c7486290ad14c60db40098011001e108c4e1823d0756313c4ae8a11144e0e2c52f90e78d4e38aa872c42510f12ace55983a8a1c7289c43f50e18f3e29ca86ec7a114de436e1e689c89b7b17ec06d8dbd1b91431600780130022431486ac8af141d434e019802d00da24862b689210ae132f665e8712a1a322b454150c5a18a01a4036887b0d9643263318ea0a18b299c43780330026004400780311d22298c4578a0f21920e0c1c58a5f218a29bc3b487a7115a0122862c011001e004c1c189db0716297c23386a70bf643441b690c4a1a30e2c52f8383005a00c44568a8300920f348038a72a19f143c2868be6a193296c7488a63001e004400988af141e1a9c533886f148200cc01888ad1506432443e90cb8fca1fe43b58a6ea1931b6435385fb144e288451589af1a5e320c4ec8db91b923abc6c9883321f143160098011001e1e943cf8a6f13921c7444090c191f2288285cc5fb1b9230346af50b78e4a398a859c8431f1142c62f2868ca15f00bc01681ff023e058a856c6591d41369e11f8da6a153266429950a7901a202c03a50a181e20ef284fc6411cc21dea84ec52d0a5e2f2a844c491092601d283fc18b0d1941ce27c8548a0df1b5c7cd506b86361172834c4590632117a832c36f0e3a380413889df189a2f843bc83d707a6075c2544f299c3e11741a68f28a0bb095c3b34d6d8e3e35b4724504b9ca625743a88869074d41262608456a083167c28850319ada1d3a817c257101a202c1dd83bf037e01d2744c72306e624625f2c23717c9395e685889504ca395a67cc46d100b201443f4ce38e460dcc4a643cd8ff21c744158cf911260f343bb8e891bbe2814383885a879b20ac67c8895205e125c449871d0ff200f42ea9041140a280c7298ddf197e312c3a78ce31a1621f443f84e904ca16a40d6830d206241244cc85310c6a0f32824c5a904ca081c24b898f116e144430083cd92322bc41b683cd07362b445669047880e0fa2818c03d206141064158cf91126175401e8895205e076c38e87f911e6216c1e7899d20821d3c6098a290e0e21f2820c5d509d21b642984cf990561c743fc8a35146628dc7298ddf197e393c625874f19c6342c67c887d10fe23cc42e830d0b520cbc0d68bf2a0771964326503197ea407a817c82b0ff20cec1988d0b13d727ac42e502b882e25d2814c1e70259407e2ea900f83b62f1a804c3d506760f5a803c28908220b3a668c62b0c5a070c6684c459f3e)) (q (ReplayFast.packedGroup 6 0x28d451989af197e34e430a4e77922644b22ecc0670d1221c41c28e768b97172c2ec885aa34b08bc62551a38b261a1a5ddc79d177546860338870a33f0efc05f8ea8a33b07dc389519b8a021522746c4cf111939e61f882bf07d538560c9845c9ba31fbc3a84803900621f26dac22f19cd2f160948654935b21bc20483ea80cf019c579478b8ff22f12033c0ab014a022c114878b135a2b9c39887330e6a2bbc5f1865d0f4a2b6c56f85490bf615ac28380671c2a22a457b8d9b8d4e34da033c9ad15ce1cc43998aef0f4a02ac052873501161e2c32e85490ad6141c56f822917c62b6c2fd80670b2e0224043868715c61a4c8c98d378fd23a32614c69d10f930866ef8776935b1d143c586630cba2b7c6cd87390e7e21cc6e8478b845202ac05480a50112021c032808b18422b6c31580cd1cf22b9c6da87390e7a30a43cf8a4b15de03ac2b783f3220609843c589ad059a2b2c724823d1a6d36d65758db51cf22b9c8cbc3cd232539e61148c2117c62b6a6aec6a71c753086033860d1842466457382291b6a35748cb89f1146e39e28ccc4fd0a51465e05580a50ae215a43c0852b1a222baa73cce791125357604480870116019c36686d915be193432886d31aba140457185970d121d0406289a0a32b064c3464c218e662bbc4578af70f4a1cc45758823015602943538e3b144e15bc6ef8c20a32722bc57b4e8b99da26e2653c94d12ce30424d6c0650e7a1cc439c808905f23a2c5738aef185211840338ca7135a2bda653c86f08c20224043808b0fde119c56b845708ba064c24b84b115c62bec65391919466463e65f890ea31b180c7e680d6a3172fec14948bf818e21c21aec4a31066226a1a0c4a310660d741368340870322fc1c05189884205aa8c3c5070ec946161328792a30705b40b580bf026934e62838d3910f94606078862aa2ff15bc8398570a2fb202c28e87db0bd614128bdc4ab22f606cc5ec517b88020ef28bcc79d103d45de2478bdea2eb120477151738fce1efa31bc86b0c6d45c65a28b691d062d8a8b7c3ed00d60faa8b6c01d01ed45ae17a87e0a2c70efc1dd81bf22c545a61c283bb22cf11f423f8074a2cb0e1c39b83bf07761d9c3b481bf0b7e458e1938074a2c30e441c98a10a2bf21244534d41866235028aec7a1190d456e43e88810ffe11ac6b2515988f2062c0e25157923628e28aacb4d079a2d3a8a9c6590c4d45462e081c300e940963049024a29f06c40cb514d929619d47e188970ba6074c05881a1067e23844758bc7122e22ec849817d06fa25328a5c2870f21255e233846d094e255c6b251498a721e4a8a3cad3002e005400c8a10a1ab0e1c1c490d4a28b00ac0148756a28714e402249cf958e005c00c8015139d45062fa86a514f531160df80f4828b13a40a2400f801e3112844c00f21113f560078fd498cf003c63350a7801e429a817c00f205d33460078cd0a09b003c82648d5801e2352047c00f011d3d6e0078f5a8eb7003c3ad408d801e0232020c00f00812abe0078aae8123003c0484043801e010a7c2c00f1f0901160078044953f003c54f42c7801e0b1a754c00f1d51327e0078c9e97ff003c5ff4c01801e300203ac00f00e92fe60078bf897bf003c5ef4bfd801e2ff289fc98d0a2544f60b084e4a277070c0db845aa0cb0fd4832513991561c0a89bc6e31125440633280f4a1ab003c86a50db8b62165286ac6591f09434e0da8194a1a3070436286250c4215a2857c31705ed42b60de8202a01f172c8074ea1877a0f0420e825c9507134c66d4a7b8db21c3a539c50f0a1a2f9252dc33b14b5299e32085d50c7d28666258a1914cd0cce13783330ef129be11d8a6784662f9a30cc5fb0c3208f4520850d07560ebc434837521ea1d4445d831111bd298e20484ab1de9290611b83730755276e25b86a188120fba016c6a118a5008e39c88452159004e0f3812e80231b8c6df400f80260044007802d00461034504406982560fc2019c88f009100c63758d1c805b00b48808a82805b3a840098011001e00c4504803314de004c008800f005a436a018cea1006629bc03480230026004400789c30ff20f345398a7b0062290452589db14c62a4c4d38cd901fa434c353865d10fa299c803ca271ebf34bc8484ea1802600440078a0f1caf22bc5044a578c06295a53bc8351129297e455804894af1b8c31f4a538f3e15aa527c0fd092e0faa06bc6e3112d026630186cf0c7d01a60098011001e01a45098a0907e6004c008800f0062276c04c89cf07f6294c01689c9006629bc0098011001e22bc4568a0f079a2a0a04cc6671d4101a604c8a27144234bc6418a7b01ae01a452790d080d30fcc0188023096e01a206bc011001e004c1f98099144e29ec01889db004628846418ddf006629bc52b89cf07f6294c01688ad13922a0c4158e5680d3008c2558a5f0022003c00989db00d2035a527c3f30046295c1f580fd02464244533409994f602648684a498d4e371a04cc0990022003c00983f314f600c44ed80230956297c45790e7141d0266008800f00260fcc53d803113b602644e183fb149e43540198a4914dd02660118a7b07e6295c0198a6f002600440078ebb13920f3486a403194ae3d7a016c023005a00c43d0900680d3008c8578a5700d2004c008800f092e12dc25584b31506065404c88971172) (ReplayFast.packedGroup 6 0xfc26e6cf0b10f936f64338fd69b531fe48324d95872e36526d3c29d006500161cb800499231cfc6484c6f86de31ba6cfc7af1ed931761fb8c5c8fe71fcc6d34851871e3cfa427c063036601d2363c84f012e2142361c6c300e21b1a6cecfe71b99255e23789569b2b0a740244a6f805229ba539c02914e535ce01e909c800b223c0024d438076406a648c58122f931be1fb8dbc95f7027c7214abf89fa2afa57bca7120452bce38f917295df13c47e344f789ee3f62575c5ed1f152b9e3928d9c95bf028c8074adb8e7a3e4256bc74122d52b4e4208f1c958f10248754a4589d64102182c38b2091085e1828216936b1cd47f945d98696420224ac21d215d08a60629028815715b42ee85708153018c00b801500322722052cd430135004e06280128137018c00a8019002e2a7a045cb2905122e82044c0631489021e00b904c80cf2ddc5d8909117090196209805c80c72bcc8c98af30116022404380ab2206018c0328ac707ee2b4c4568afb01362b9c1f98f3d15be31bc56d87a50d4e487c4d589af18f6289c715849515ad019603183f301362b9c02e8af280c7022c04480870156440c04d8ae715e631bc56d87a500ce0194206842515a62b1c1b780db1b522bdc03186a70fca1d9c3b2822f0a0e32446f54065814a2bcc05491930116022404380ab22062b4c1b7809b15ce3cf456f8c6f15b61e94033806500c6487c3f289b50ece3284117825b1bd6006c8d98ac681532bcc04d8ae7015622b4457804915ee2b5c90c838b1a462bba052c09b15ce2bcc6378adb0f4a019c2118f3d15be17ec7178afb014a465c4578aeb15ee20ac35389be814b026c5738af318de2b6c2118f3d15be17ec05487a5014a0b4c117808b0112021c055910315a60dbc457805d15ee2b1c353835a8157026c573806715e631bc45787a508322b6c57b8f3d15be487c2fd89ab190631ec114863b015614ac3c78821115a3652055c09b15ce2bcc20c8f3d15be22bc57b87a5243e26ac63d8c6f15b608a482980fd00ce018c3f2876704a21d942fd8d7301560294044808b20e60a542b78669158e37246cf422981362b9c57984191e7a2b7c11485d8a44b0ddc1eb52238706100425b83e8a44312747d8521f80c61f9404d8ae700ce1d9490f852515b5487e04d8ae700ce018c35387e5230e371a90ec6a70bf6469a90dc39110e148663f48062a42f2b3c7f752159d2e1a1a571c3b710e11766044808701161b3436785d915c5484e1c28d22a4230e2c26083e8a41f1b6432191f7928e22e28fac383024610141f651a1803603d25e4c3831d52467c00d916e9597197c2b849bfa34e364a4d0ca27179228aa24accd901fa42421f1c6a71b45018e8d0806315e5029e2338ab280c70db48fb8adb0d4e0224043808b00c6030c1c980c707120e3c56b910315a6119c4428a2712ba029c56382d981b60fdc1d440a7814e0294334816480c7026c57387a523ee2b6c3538063070a2b5c43e8a2119060e0c56991f501120e1c1498067115a2bec5ea882110561e445754063a3ea47dc56d86a701362b9c0338089010e022c88189bf00c62b1c06d83e30ed2141c648806723ea26fc04d8ae71596018c56391f715b6022c044808722060f8c3b4836d05b2119c56b83910a3226821f1c09b0f4a2b9a031d1f710f6018c07c80a9014e0294032842502c646cc1f1838b092a13928d9c06301f2029c0528087236547d68fb8adb0d4e018c04d8ae70152029c0528089010e022c3d38d73220603e421182d305a208bc43e8a2712ba4844563920f23e948461b680db1bd60eb41fb846715a60e2c56b520f87ca058a8fac0631ae603e405380a5010e109c8d9d1b323ea058a6b9c09b15ce1e9c05480a51ae5483636e8d1c9ae7095c6b9520b88ce21fa904c4150775481e2138878a40b0e4c4385203861a0c2415651f7a3ee2bca900c38b1a4547fe3cd8790a3fb089414951fb8c6e37228fcc77d06de446e88d89f2a3ef026c6378ae68137026c7178afaa3eb198409a51f381fa02628f8c21d04b947be240888ca3db31a42b451eb8cca18aa8f4c2f50fb93c466458ced1e21479e14083e8a3cb006c07c51e3883619940788f34a1f343e438951e18036086c75451df8706301a8eec36f07ad476e4a58674a3b31a9c3c551d786da301a8eac723040e1d428e9c4b71a9547464a689b8a39f11ec4465197815202943d18d4e900b11a44024fb98a0e1d3a04dc09b15e537be00e80f48137026c8cb8aea950f378444d409b81362b6c33180ab014a0224043808b1bde292c3cf8adf0832103421184250ae215bc45786d922062b4c5658ac70a0e14ac57b87f91f363a2c4e6409b950e026c8cb8aeb115e2bdc3fc86a710fa289c5108a2b135e320c4ec8def15be1b6445c8d931b721c4c83190b5067e340c7dc4f119e2218528e6cbeb1129394636c85fb0d4e39428e5c71d0ef147263698892a38f0e0c82351c58fde1c7c635875108c208bc1dd51c3843609728e0c7fd1ac93ae61388eb8a37f114c43851bd85a60b4410d8260a3771b64608896d1f352afe28f8abea373215c3ee51b7912e075c31f51b58d6222028d9c0a7014a018c0b6816b017e03e27e8c3eb1fa20fba8d8c67510fa15cc3f287daa35f03f46664f3790663cda8d6c1050dda18fa8d5c4091d75337e63d8c8319bd46a612883c0a34f))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf0a982c0f125113fa6398879d0f2105de0bb8fe8a5ab35542b5529f8df64a7a960ce8518e21bec37c9080a53f1be40434fd58e624a7a7d5c38f071a395a717c7310f3649623c0c7810df61be4451889f1f5638bc437809a9f571bec37c8fab05223f54437838d25de1e5a7eac29107e201a43258ada9f570e3c00a829124a51e063c0801b178a3eac26384c925ad3eae5e2838f114e1e3492947818f02229c9608eb525de19523c0c4c70992228496a92d70f02024439d8fab07ce1e5a3c0cfd50f012476233920b123a10f2981c38d01194bf697e845e994705bc65153018d26357a97fc12308160fba97ec34b07e14bee2338f0ca48b195c92252f9850a0fc297bc62d151603d297ac28507dd24c63d18930a5e70d9c1644fab803215047d5528f90964a3a978c4c9023e0fba977c54500894b0609592c080d301a41f8925325824b14976804080d3132403452e19c861e4a5ddc7311775151e2a384b509664b82976c5450f2d4bae20492b6a5d312ac22c52e79eda46aa972c015003227fa971c4b501120e0c20084b321020fb2970c01725ad4b7e4228843210124ae49588dea5bb1bec095878d0ca94b6e2c9925ca5b30e0c2018ebaa5af15142a3801500894b56147873d002e212c50352d38032005400b8020a5a30e0c20192b68f034a3404d87810ca94b3e273857ea59b1cd493c52cb838203da964c847114d4b1e1c184031fad4b1639e873b00813aa675480f700de0972961c31d06d54b06425884d21013ffe1df83bd14d63ffc95a4fab9f56195295fc53b0c9d4af626088a69a0f341c38a4e9187120e1c4ff4c6fa17237ac63786a70d521a9411f8e90a16f2e5c5c48b6f172a2df45ce85fd105642da95dc7df0fb608ac17b52b981da0ef295bc28907d919ee34e867aa56b12242438074a5673a748a981bf0b7e01d2958c6890d0e062c2c580749c8b378c48c87271c89311e2418c46a55f1eac331841110f1276e14484b713b6352c08f886f17ae30e468452ad84961da2465c83511963622955c24907754aa64578b84885f28d451988dd123210bc3e052a7809e15a2178c2f1002d4a9622e81e9032d4a8e23c92a188ee01d294fc79b01494a76242929b890601d294cc57717ed4a5e25583e8a52b0ba422b517781ca47aa031c06322ed45460319150a2c7018c8b1516980c645a28b2c06322c9003e031800ea113018c8444fd580c63f52633c06318cd429e03190a6a05f018c8174cd180c6334246ac06311a9005e0318016802b018c00a401980c600627d5c0631f550b1e03182c6993f018c64f4bff80c62ffa61cc0631871013e031804e9857018c615407580c601d25fcc06317f12f7e0318bde97fb018c5fe5293862211c2948c5ff0c022f32947c53d0f294a360318087002a006400b80450f294a2e03186b90d6a01d2944c65b0c594a1e1df8249008149de202927682e3237c0b888ea9ba31c7c6e8528586460982941c73d0e762822940c7350e6e282293fc32507813206031801919013a6e03186f50dee3a6a93ec063058e207293dc5bf0b8218ba93cc06304ae41743b485bf22c5459e0319166a4ef018c00790a0a4eb0c9c19283c2a4e703b420b8f4aa4e3018c3cf856b0ace19a4027526f80c62f7c3ee526d8c9a195432f812ca4d7018c03a8bff0b0e1a1a874c063003243a27b6c06307da1e4c7b687909d871fa471d8ec310b53cb62f3897f8d1e31f43438333836e4272156c1f11e59075e1fa82710e3a08f43a989df13d231345f088d11942472c3bd83d307ae0ccc15683a70756175c0eb83090352239c4bf526990de1e4c7a7926786a60a4a932c01d003614a40398260a4c737848e5526190562a1e5438d0aa4bf1ad4346525d8fc21f6c1a782f6a4b71f6c3ef87410b4b0d3417b4031946a275436c8d930d4e3c84018883f0e1e069c440887d178e16941888bf4a4b3018c29290c30eca1da454585c1064a01d292bc82b1b2549562f184ff0b2923b600f858f05f105d65fa88b701a605d447649338f4624ca929c12907e13e4e1258f92a4a30074097524f909a229a84ec1e7213949363f48b3ca49707c4924c1e90d11491e0c5845ca48b14ec326524396720f345a04d338bf634ca7dec2df1f79448e33d867503aa448a920c127011948fe0f680caa47b109c79a523b8fae1a3a91cc49d06ee0f6a91bc119011948d6441887ca46701245985231850a352a917cd030e252a160d08a84a45b0b543e0522b85060b3a914c49d12872534519889c8e17220c4db41af8d4e26dc51489fb186a30c451089251c9e289c7298a2b0fde1c7c3c587f10ea2216c42e850d04120c0c2f9832d1f4a2f1c4a18977211a22dc61f857d02f6034c460846b0e1606ba913c40d07d13dae38f8f6aa43f13e46a4521996620ddc59751b38b66165a8cbc6cf0e1d464e35387f922fb17ec8b9d0c110f945ae5af823d163543ae3478687036e0652857c06f0d95428e3fc8b5ea13b03140ca508180c600547ea50658e3a1d3a826c11d01f205b2824d0290d1e1a1c0db90418b721b2a814c5db0b5e17e2811cd550d1e1a1c80dc1b7201f16f43654ff3824219427ecd0a31c253f5e14283e89f8f018c00b8019002a283a7c8c5491f1715b42b785b70a513db60f68c2a9e7f01341694e4386a6021e03180869c5f018c37d8fab002e00548a380430082) (ReplayFast.packedGroup 6 0x4db299cc64d210204a42a08044a1d3106c1de4aa7954e4c740f48f69a72a4e1a553caa71aaa4e9c9b78aa70062125c7b490e9267212ac9dc53c58f4244929dcc6cd0a0e4ee29ddca33112d4ede2278870a1d33da424b93bf26713da66aa93730a0e13045ed9147003200547e389dd138a1fbc7b489df189a32043cf87ab21d202a49cec27117e14dbe5538d5500621a340c9844f011e3ffe27e8870954f35549b980310a0e4edc7ff8aa709964dbc9ca86870d9a134c99288af1af3125c6bc87a327754c961c18d449af3125c6bc804910ce21a45b1932516bd2a9e6aa937317b62a9c9ce4fff9aaa4dcc2ac84970a0e4f14265936f272a2a9c34386ef277e10343cf87ab26aa4e641c18ffea78b35545ed93c38d1a2a9e00c8015154e14a29e0c04916b14d565cd8ba90e3e4d529dfc6cd175e225c5198cbf16ea2e645d38d8317594ef6869888ca77737546bccbaf112e28d47298b991af22e9a9dbcd550d1a4edc34353b98f3e1eac9d5539581824e529dbc0930abe156c04b854d114612cc26984d90e0a194c9dac0c504524e540b653af973635e45d453ad9e8e21fa4becf71176100c64be803124964eb24bec0312496005c9d7809312fa006c2ad862b272a4c729d4cf4727522e6a9d7c741274125f6018897d275e1cdc3b093b1276a005c0c881f10d163a5c17a87dd0f36215a9dac39106a24ece177822ca763130c2628016a75f25f40188d550d0e07c49d6c4ad002d4eae6ea8f45274a225c51a8e530e9e3d1c9d4c7e717514e9e44684450d194e965918b95172e2d349cfca771bc23a0a7a2cb2d17622e945d58b571ee209c44ef8c4d17e125f600f801b1e8a1d642948d5500e225f43434f4580623d143b087a90f4a4e7c74b93a1002e07c49d09249002d4e8e44b889510564d629d0c355069a1f729cfc68703e2005c044834d045a0e1c25c93909e8b007c2948d5500e23d129b4d369175d4e76451868a9e8b3d149b9c1f103d21a2a7a2c01b1e8900c601893730ab6025400d90b1272a18aa9cdd393273301245b48b5f079a2d829cbc38d270603cc1268074a72b06cc0ca539380922d9a9c8c04916c94e1e2ad862a99f70dc467d537d8f2e089443853738062025c04a850726e61cdc3b0937d0b06178c2c885e50c62156c3d4939109960e349c1864d270d4e4632688ab1b354e3e0b4816b037203e29c6c7250ef1366e5d68d9b16ea4e2e2fd8b82a7132dcc3928b70a6fb4dcc3b087370c6200c49b98095012e2f6c265838d0ec21cdc283937d0dde17b43ed87a90a464e0c9c3d351270b327c4465351a6a201249bf5383a56a4e0620083baa6ff2d6c2fd8b58a6fb025400d868b032a06d49bdc88d11614de62ad854d0c994dde3a7887d26eb1a9c5b75373806202546aa801b003e14a49b8c0711e894dbe6aa868ca6db2e9c5cc8f6b17594dae20b90a0a6d32e9c5cc8ba1175a29dc68a8d9e9b8b22545cb88351729356e3a98b9889ab0f0481580f680630e440188d5b216211140c5845100363714377855b0abe148431584d500e94d9e13888caa6cb10749555363883a0eea6e2c3910062356c85884450316114400d86870b06178c03a903b0ab6157c31584d59b8a13520ebcb9b157a2bd45d18b2b16aa2d041b781d6a6c309c4543535da6ba4d7e5d886d917094d769a69359079a4d6e36c8b7ca6b31b645bf534d95f22b045968b9d174a2d0c6d48b5689ab025419484d109aa12ac79d918301e9356e9a58d5a85330a641164d5b806212c400f85070a52355403885b70ab6157c2a6879f0f56356c9a65357972e232c5ca535597622e145d48b9b0fce1d3c99ecd151b3137566ea8b970e4a2e526adc6ef15ae0e4434684451b8a1b341c8801b24361c6c446935501ee0f0499e8b41170a2ea45cd8b7716261f9c2fd8d5aa6ab12ac7a88f3b084a03e40b4533d9e8e125c99e84ab269e225c51a8e531bbe1d3c5cb8b9516463a0c5a6535397622ea44658ba2a69f4d3c5c34031a69600c29a8cd9b17594d3e5248b789b372e9c6cd8b74a69b2b5c36385eea6971cdc90d4031a162114422280310b06062c03a8391266e1eb4123933aa6931b645c1533b86d20ca2018c03121621114446818b08a212c42838ad70d0e1b34290807526823d1c3668497269208bc99d875717314d26194835926763dc444b8a371c9e41b442e5347912e34543a7533b93be320c5d3901f175d00c625885071aaa2b5c343868d0dde11149a1888d0d9a4d04366933f092e12ac99e803114924cea018cc131ca628a45a98a7915722bc45d08baf00622e0a9a2c3bb0782106c07b53438e7a486a9a0cbb11752397c5cd533f96de2de472f8b72a67b26ac4d88c831826225c7b8533b96fa35ec5c053399aaa1a1a99bc73d10e14cd61b790faa667259c5a98b1118ba2e0a998cfc7265f0f344e2532d8b821f6a995d167248d4ca60f681e708bd4c9e0f380c502694c963f3871f20614c8e5d1869d17154c8624c849b178d4c7e12b8415078507660fb871303b2052241cc26f10721de2972c01725c93f663928fd8a2630e1489851fb9372259c8fd531da1623a5c346531b9b8e18542fe8b7aa63314542b585af0a094c5e03a92b525714c56124922aa62716f495a531186fe23e2987c871070e0e24022530d90de0efa985c7310f1e1e5c3ce8292a613049c32a530784a6)) (q (ReplayFast.packedGroup 6 0xc42a685070ab6157c2ac93ef0d72189435b928b0a2e356c86a93e90f561e7c9dc8095012607b40f493f120aa0234065838927354ee694584cb06aa41549dc842509b2460a9f4c6b725161a449f48095012607b40f493ed011a032c1c493fd0f464e429fecb9917421c747b453eda0aa208442b87a31eba01245b38b5b16d2428c51753e98d6e1a4426593a10e363da286ad0d511621eac3cf93e906aa4fc4605859127f21034035868f213a0fb29f4c9e309663f1c9719398a1ab302486a4c0b85d6005c3a08c0aa7734ee426553a787064e9a86ac1ed03d202341c780ca9ab700c41a393ef0a2e4a2c35b85590a9a1a4428384bb09724fa43cf90d5108e005c6ad53e9a7da211c00b93e8a7db278c82a93e8a7734e84746808f026621bc34180caa6db392c892cf5d011943564f190551ab73f1c00a80a9138a236e38e878a913b0d1c01885bd0a9a4de40f8867f0dde3a3400c908118ca14a21a3c0310d22125c2838d5b0c4a1adc892834703e2236c86a8705012e132c20684cf0a2e1eac3cf93f9077a227286ac8db006244946ad86b70c4a16f434884970a0e145c3d5879f113a435420c9369a56a0ef246dc3470d9a44940188d5b0d6e4db21a3d1250062356c94586b70c4a16f434884970a0e0d1c28b87ab0f3e227420c92b515120f0c1de824d07064f9244ec04916c62d7c5b387ef1b890d1e1a380310b7a15346ad861f224a193435b8625092e141c5d79369278e1e8c02492b5113a4ee446d489da7ea132a1a3c031012e3a5c9f680311ab6153430f91250c9a4a2c35b86910a0e157c9fe87ab0f3e12cc1a3834d0126125c26784d909a60ca48c1889d049a2a24047489da7322e145d886d911394ff61a8835527fa3da2a00c09709954ffe327909d0d1d44964519124a7fb1c6c3cb8dd4a7f7007427d9248a24b356c01886b70a0e153425c93f7115a44929fcc38d071e0242892c691096e3da438d8dd510961e8c8924aa7a7522a9a892d37d22494fde9fa8e97002a49229fac09503d23a5c3474f69973235e63c58bac9ab700c42de85071aaa15346a49199003a1ecc7b4868f115e228c0f886cd1ab6132c72c8d789ab72ffc366835506a21e5c6ea8347069a125c64f8329045e2ebc44b8a351ca6356a9f9c9e719324efe5ba8dc717053da601885bd233235242a68d550d22125c2838f6927e607c49fb8019277e1bbc3cf93f526a94fde366934106a20d5434884970f2e4fd67a38dc4a7e700c49f7cd551a924fb600e92498f661a3a6e2cdd510fa289c5108e53190625f43a78dc49ed300743d988a30d1d2a9e6768cbf10fa4eba3d9c1b703d20652018caa70f661d649d08f69006249240f893df0f4a14645045249954e49243d95373a2ce0f023d9cf6926e622342418485088a1ecc03a5373a7ea4dcc9258f6927da4fbc9ef80310a2e271404889ff141e4fdc3cf93f2a7ef024464053f591464fb29f7c4ad1ed14fb69258f69154e00c48d18c1525621a2404789c501220bb4222888d1f8e4fb44ff93ef0fba1ce49f9c3cd01514fbe047809127e232029f6c4b11ed14dce7b48aa7006235549b991950d0e4fb49f788a50bda00640488a0927e31e7c42b53ef8fbe114434653ed86aa2f0404753e9802a28227b4caa71ed21d649d0803127d22bac3d281f1002a006450453e9954e3da4924c759274200c48d187a5249228244c9c99300294f0e8d187610eb218c45044f69a7d200c455393c324964fac9f680151ed242c29f6d3e900622a9c9e1924b27da156c28b936f1eb54fb60188aa72786492c45193eb9ed21a229f4c031154e4f0c925809706aa2f04047855b0a9a18ac9ca80bf0d1231944518704a7cf2e645d78bad079a2e829e1cd5526e63a349e1868715d617b48cc807324b54f0e6aa93c29d1b0d547d7925a954f2a9c7468759276e4c729f2ca1113fe27744e1939f13914f8e6f08a76a7bf00542f291949fff30549e586869d1b3a3455385251ffd4bee5b28ba7175a4bec59f53dda56a38261c48e08801f0e0c200800f07753ffe55387a51ffd3cae2fd8f2aa79f2ea45aa8ba31d062caa787c8810d4e3c3a9a3c37112393ffe7ff8aa7268e1ea49c853479ffe4f3c9a384cb012e3a5c5538761099e134c1e193950d1945c65b0917116354d1e55387a5268d4d46206838319714d1e7ff93cf154e1d84283934727ba4f7c3d49350a7c3215404d53df8706100465c53dd89661bbc9edc0151901426684c8b42a7b32d945d38b3f06e21fa448e53d7a70610042d893c9272a1a2a7ffcaa700623ffc293931d279e4e5425b8aa70ec21d64018887101920e5495a84d307853ffe25c8759279e141c7ff88710dea2294378836d003200547e3809b25a627744e48a130d4e17ec3928ed11b8d3cae3f48b80949b3cac52653d58fd22d8a9e9c7e917554f469bf8b5b1b922c0a9e7c0951d2e4dca9e6c04916d14d1e553875900623ffe43886890d0e03249e54aa78062125c283924b154e4c740c98445089e22349e58687095a12c49a38fff1eb54d1e36686ef25ca00647e389dd268e27129b6c4970a0e4db29e5ce9709f602429e4c383077d45ae8b58b30a78f2d8c5af8b5b0db2397a9dcc401272122765d48b5516822e145d18b13106a31746f2889ca68f1c7c3f79346a74f1004535536f8dde006400a8f84a6db2ebc44b8a351ca6) (ReplayFast.packedGroup 6 0x2e145bb8b41199e2c4aa31cbad16ea1a9c9fe5461848e08b2a1fc6870b2218ac9f5943f28bf024c42b5189a8b21e8c28391890d224ff2a2ec84905ce1f72981c38f2605516e3fc920aa3131e0c344868728b2156c81185210abe18ac9f5943f0fa6079c0ef936d23123c62a2cc78300621eb42a6945928af515c77e54598f5a1ce49c894531c962822a2bc73912d21bdc44f8ad30fba0d2c04d54558e7225a43268c710de6420496f87dd0f2e0b9c2ec544f8e7225a46a485291aaa01cc3f0850905e24972a0dcbc324153da645394510d0d1e0e283878328363da4a26c55b276d4cfe12983ba9ed70f345a64d159a2a3daa7b4d44d0a0e35543d186870d9a4cfc9a08dd50d4e3da2a26c507289a506e34887a328355136a25855b28991e0e01885070ab6513c3c193b70d225154024939316be2d8c38f878aa8ab1eb4a298f6914121c6c7255453870e4cda9dbd3b7263a50dc31554518bce3a5aa1ac31907811e0e3d685071a9214a46aa80710d0e1a3428486cd213a39d43c19435175d4f1e02493c6a89f156c283944b289a1a44a15544da76e4c7431586f72729512e2ad854d28321332a24c467087d511e32980bf1f0951163a082f10fb950f60c2818f287a01d2a21c65310e204a43a08040a8831a1ca1b868ca87f1a249f5884f018250f682a808c93672dd435389b2a4334e541e04e9f9d3e4862a1dc3eb07d201041459080a87312745a347b7a63a1edca1bc1eb27291e0e438878307e150d65b28b99174e2eb45a987ef1eca34547b34df9990637e2a19c49d16a53e665b3849d16a93dae7cc849d1ed550c65ce8bab176225f45e189b6a85f2d9c5d18ba916aa20d45ea4f6b9ed62d7a7cccf9916993dae7b58b629f332d447cc8f66a85b4e5c0758040a8531a1c9db8d54a8470bec1ab54058b7a1a1a9fac23d16814fce35b8d48a7cb00540ca53b78d0e4fac998c0951d2d3716701819492731e0c438403192721464018489d905620945cf44438d9a1a3a17ec419077900c617e8939113a4fd427e84fb088600c428387ab0f3e4cc434884971cde22bc7a293a91baa371455389ed279d4cc6a1493b69273110c49c87590ec218c249cd3e5006216f422182fd08561a4424b85070a9a14a435b928b0f561e7c17684b1282e21bc3a089390b2219fc341903b08ba11848b393f3097e12f497280a9002a4cc29f9c1d7269a2fac9d149398fbe0d549f885ed127202429f2c44305fa4fcc3ac84b1092e1e643d38e6f10e20e4c1c893e4a7e700c42de84430ab60bf434885070a9a14a431286b725161eac3cf940509624fcaa10cdd5144e28a472989fb0e9e2e5c7ba8b94a80b0e149b9824d1b414fce6ea93a90856125c5538a3327e612f4a1093a31b8a2ec29f9cdc503ad22861c294228887110c28c88a0a7431a3c0db86ca91430bf4221889d0a2e228244ec4fd09f61f849d08bc108a21a3c0f8889c914300c42ad8559088613f427c84fb05fa1a4428393f527e622843638d7b095a006437785ee9143130c00c86f511414fcea028d7ba7e62e646bd8ba6a80b5014326542b97322e9c38f8f68a853130c37a8018a76f4edc34748a585da1f82221c03108861adc45288b0a7eb07c49fa542790e20e4c1c88f84a84b1d6443854238722097aa10c4bf0c9a1bbc9b7c01726dd507e5c28b4116aa3174589541d8dea211c4f1541b9baa3da2a0cc6f10c994dce1c29372888700c417e8d490eb21d844528442a82f4e8417687dd0fc2164442b54158fc21144347444391622ffc26b844310e14de65d78ba716522e849cf8b52914b12c417e4443889a110c19443478de24de217ec031068e1d6417e93a1282a1e944525415803e492457581f10031504633f87db0bda215a452c8a505fa0d1c3ac93a1282200c2a09c6b7116150463b087590b7a1ea4a0584cb26da4e42a05d3832721229617e83470eb200c445288ad2815229633f88a50fb5503e5b28e2b167d50361dd83c3071203da663c3951cea331c00a540ba81614941a3540b85fa0d1c3ac8031274216f425d88ab0d9606dc347859127b550261c48a08a49300742c9924885fb0d1c28c82fca80b07c4377808900320d543cb53d5a7f24f5443e42fd85fa0d1c3b087590c621e6c3d488a32809501e26b834d065150169c8849710e20e0c1c3838927c9500e5bb85fb170950061c383891f094fee04793da85fb00c49fd82fca7f338ac9fbce3b167926ce5b28b3f08ce26ca9dfc9af277d4fbe1e083bb080a03da4d9cb7516ca2ca45888b3f01b60fec1b889b2a7db07040e183c085fb0d1c29282fca7d30254a0053b988064f22746cb5b020e2c0a605d2b5263d0bf61a387610eb200c42de855b0c6215343d48e8d18162ffc64f84d709a60ca49c883bb069a0e1c17e4c0b981616f428386cb036e366c32781ed0d1e132c04b8e96a7070e0c9c150d5845a023a605c4b318153a3645586310c9a13326adc4052791228645085ee98174fdc9fc8870899b141c6cd43dd871213321a3c031068e356c0f8867f1d1a0f745e0889d8bda00621eec3470062356c33f8e8d03e243549458c0b0d6e1894340889d0b7a141c2af93b90e0a132c7ad89690bda4fe43ef80cb092a0c541ee83e727ba0b249cd53b98d6e07c434888a50dea1d6c00a8fc70e361e2c4e250d58b7a35248cc801f15d600626adc89d068e))) (q (q (ReplayFast.packedGroup 6 0x4ac2950cb9d175652b45d851138bf63fea3c1c0c7006252dca6394c322261e0c81f868d031614248e786cd0722141c9a092a1275a118422b82e905de01d400b85210dde366a950ca271442394c6418ead1ee1444e063945d0322530c1c880310ab61534a0c87830dea005c1779113072251740c887830dea005c17784570316133429092a08f070e443c194c4a84350849d654c7818e1d6490d94c2a98b1a1c34485b1031601d2a61c0c71ffe40fca5ed195141152de0638031296e25a401194bd07220bd400b94c18322117aa5fc0c72562120c44654bda96e031c39c92051411515e018854d28ad52ee1c98a08a96f031c018931d0322064ca5b91cf116152e66df8825103152de7b486f50a9a282439e8017109a1edaa5ac39127671cf49d9828d002d52ce43894b187223bfaa57c89d110538d63f48e351e1952ae15d8356a7eb4fd459554a986de35b277fc08f012202349f0472b8e5623aa3c1c47725291d0e17a845e89ab031c018838509aa1d0c2de86252516459c77f93728e871e0c43987830f3e135431580c7006203cca5483850a42459c03a845710e20ba417687428f07156c3c14f73870a11d49b5478389aa18ac0798031018e03ac1c2852122ce01d43c18456992b3e147ad44d5818e0e1401884d50b7a35248b387610f4a115c70f83c10326213c3c1c2e9141113562ad84d482c30f040b083ba89ab031c0188f73232a47bc28394ab0a52153403884d50f3e1e0ca43941919291e0e23a838508ae08743c1548f8d4e2dca64aca131392271450780210e3a1fe464a8a4889ab031c8f788b109aa031c8f7854d0062523ca2b84cca95b367c5e18c6a89ab52ac2948071018e00c47b991950f5a2824124919509a94ece9d98016a957031ca54c385284913561c2847509a9529e56b8091294b1f6ca3488569ee70e142d88d5522ce1d8422b8e1f26e6064c42782ed05d24f2a063c0c7115e031c3cf8f729ec3025c7b051bb86ee46eaa4ec14d09c94f5ea20862a9ee7528ca4e80c70f564e6c7b98521018e1eaca51949d08324ad454493d70c4a4a2c1e1824d290f023c048808d265d4f5e7b9855b0c564f5ca50543f879a2d7a9ebcf730a42156c31580f300ea03ac2a6949d287e4f5c7ae9446a7af3d6c7b19054a3130a441f44f73818e528c3cf855b0a5201c42a68d551a925274343868d2312380c7b953a5969a12749d251d9973a2ec45d28b790e3a47624bec4191aaa141c6668383208e51d48e193d7290e0eec3668f6308c21f6c9aa93ad144e28847298c831d5a25f2a51c7a5018d5286a20931d1d2e527e04a9394a3770fe48dd4e21a8d2445c710549d915a031aa4dcbc30e9d52661c18407279221c41108a6aa92f0d1c4385495a9222dc2a49d455170952463538ba28f070f041dd841f01ed0d1e34685091ce9031e3c187590ec2031c2ad83470a9a1e6c3d4949127222ebc5d0882b0d6e2dd45948b6517fe16f4348850709224e0c5a9943304e212741bb8bd528de28d4a0889af1bc60f6c07e8dc70c9e2e0aa48c8ab068d523ea0c87851db50d1e45880c70f0614942de86910ec2141c3658347175a2dd45c18dc7135e289ca0793ed291b0e1ca04548b823e4202063c783018e522c4464fab9f5621c2a45c523193d50be9e78de1285d522608391069d073a0c6f08bd4a90f0e0c8088bc8a90b0fa40a883f0a9072ea45c08a4916e55206043908107dd51fe3f4885ca4134ad49044f779eee36fc5b1543396ca50cc9bc547d818a0102a3dd359283951e65b386a716b151d60f79474a8ef4d245d7547583ce1a2a83dd07b16f151cea2c8892a8e303bc31551178b22445aa37c2e706cb0d9419450d585e24352a36c04100861a82865c591219551ae1c184030775031e06388b0a1ab1f7472190d510ad5176344868d0dea3a5a063c8ab018d513e21d81d302fd512e5bf8dc9161948565c08dc9161d0c2e431830b10b526ce21f843d066e0b8a0b2cb5b28aa38aa063c0c70dee1a240c781850f0648540f381df0eb24db4292850701f2156c2af87a902ca26cc5d652158dee025490a53fb802a0624a2e8074818f1e0c29280c6a7870ddc74940c9a89e2d62063c7830eb2512c5ee85230f52157c2ad850710e2032444f944527f6030c00a8389018e517403a8bad136608040b240c98eb221c45ee80310d12229c0648849278551563538b6aa787005c9e153fb8dea4feaa27c467166509064958240a7e70ddc5a947b781362b6c54f47838f064fcc3db80950a123a5c9e8c58b27094f1e0868d729b8b4f445a247b78f6e1e0c9f98dc50ab615349e38521270950a605f8040a78f4fcc6aa8687115646226e2c7b70f064fcc0188969289e4fac2ad854d28aa515c38247b78f064fcca1493c70ab61edc2948d5500e23714346544da13a194a9e3c78327e65134a35878327e6141c2948d550a9a01c42ad87a30d1a4274329888d175e122c9e3546b91561e0aa34c7db069e1f82a31cb5f17aa2d323c1c78311615166415941d96c23d945a7532f802a3f1c0548017265e4b928c4cd490a52355403880730d1a142484e8f730036194c7b187050fbe025c17b47838f0651643d1855b0a9a46242ac941d0a0e518c37b8b6517323a6c5d68ba127fa212438e87f90d2251143a7862b1412304c0758a2924162cfaa33c8491f5d518e2839462a8cb) (ReplayFast.packedGroup 6 0x408a1b2c36510e71464a514761a1124fba3accb1f16fe2e045a4827127190d963d2836511560d9418f897d053216f401885070ab61534a0c8d9b0d96062c89d923b114d0d963d287610eb225f414c85bd006247645ff86bd06ca15342ac8519088e1b1c61185191c7221ca8ecc97d053216f401891d900ea062c0e1913b08b20e441c9868f2796164c2c882f3011a3202611c5ef0d06308a439cc81032221cc04651d9863e0a642de90ae9e8b2c741388b46863f4764456831e954f094c1df431f863e145c063431fa3b225f414c85bd26aa153481d86b72516189434880310a0e10ac86a8f450d8e37546119431154e156428b87ab03261a0c0c88a33290e17bc756839105d24cbc9ae845705160c7c1ab4f45a5163d141768beca6ab1e948ec50d5a6e60e1418b90d4a3b30a64945897d0b7a00c428b80c723b2308c0c98a0907220ba49518456a3b34a2c8ec886f0e8241a40c98a08a3b34a2c17688a50d064362869c27f28c13d1635b928b088e21bc3a090690326521a223c8a505da1a0c2c8887320d2111c22d4d15808a01043274c238d1e21cc8348393279525f64be82990d0219fc36685bd0062141c7a286f10dde1bcc869855b0a9a1e943d5879f0ca6466484094a5184622bc36591d900de07040e18d152736101c7a54c23a6aa308c5ff53558d96070c0de913b06864dda869cf450de20a6434080310c3e4a2c28b80c720d221cc1c98c949e8b3d14456897c9e8b3d14457897c9e8b25f414c86cd0b7a00c49aa8f6121a614a48cc86cb003e1eac3cf806f1ec6504417c913b1e89434e14c928b0a2e434a9bbc87509c9434e14c86810062434a9aac7a512f9434e063887320d20e4c7ad497da1a64d54378897d0d9a141c28c89c9175d4d5614c935521a61a442838d7b0a3225f2611c48318454d9e1c193eea6ab145c4be522785ca4366951845aa1a725f427e82990cfe141c5e090cb28d22084950801921a6436266ecb7517062d945a985fb0c2a127466e89aaa1b31bdc3668691175e224c9df8a34a1a725f414c867f09fa51a486580190dee504a4bec2990062031c2de897d0a5250941c9945c92fb1a049458873297641a2439c39105d2117a14cc299003a13ec27e897d10e61a1a4bec88d0d1a1424438844921a521ce86c88ad244e1b3414c84fb09fa112c86c84f9003e0074018850726aa025c04988730e0a14642ad87ab0f3e194c8ec8d1502464e6c1c1840d12fa01bc07b8a6a9a2b4eaca178d151d594d56366929b10e64a843d58f458a0e14649aa801f1e8a1e7c14a91c727314a8637786f300314a6e2f6885490e721cc9db5227a1b222b414c84fb0d1a062c28484fd0896436494d92a10f56489c27e8871114214541b253418d4e2d1a950c6cd003217b43d584fd1cde3d1627e84f9003e141c9e292a10f4a3d12950c5071d5a28d45198e531bbe32fc9e78519275237549bb529b8a2e0a62913c7610a3a0d96951836500e948661c59226a1b30a6427d90d90d0d445e8699218a1b30a6427d801d21b2445c346850927790afe1b384e5057e0d5a86cc29909f61a3488b84fd21b2223294acb33047a2c724e4cba717321f9c4e451bf911a146c94d5117853213ec27e844b11621bc4266c517099943662248870a1ab459c22b49c9974e2e6470c8f66938711dc1b2c2e506c9227e4ea87128f071a9c91a44d585ca52ac194444b8a12445ca34801885331e0c063842b09aa00c4283889f139211844e18c150d0e1a247ff94c5184a15cc74b844b266e120c191809721aa35549d4855b0f5618ac14c8c45044e5214a1081d6a1ab1d643d3829893871e0c4578783115a031c3c189c9113e40fc346844908c2270c99b86cd0a0e50946ea92a1113a224c51a8a331ca632fc9d693ae853339bc14c49c3915a270a4e4c89f0f06031c018888d13923ffca6283912529272645689c9138740fc8ca86cd13ba270c3cf9486938746544ff87590f321e9c4e149c98722115c115c22b10e1270e4e489c31cde4d9c508489f8f06031c018889f21b230543438689256252fc612819108960c8c86a88a70fa621c286ac591018e46fc3a093b321a946fe2c8808f27e21f743ac94b6a1b3227c3c180c70062532c86c8485090601d445488730b62465464a50d98062031ca65889f08c21e0c28391bf28ae530c4e48a0f0f4a271438e87f921b21d3a8dfc031018e532c8df9341232a5324a5bc739290d4d0601880c729961e0c2f28e7b0f3e111c43851bf8062031ca6587830eb21e6488b84471a45227e3c180c700623b9c446889f182a4ac4047809105da33fc45693f0913f1e0c456889e9c5b114c3f0489f8062031c7738783113e38b48ca868d290e1ce48df87e09c5b1a1422c879f0726521a44fc7a50f071e0ca5b80c700624d04a658e2d297a39ec8ca868d011e024422587df113e215aa5ed4c90b62532ca6394c3141138b601880c70f064d04a658e2d1cf652f2716d4b70f064d0488b94cd1c5a5292a66c7830062031c9a094cb0d0a52ec22c54cb95ae1a143a14e7b90de1a1473d4ee787223b9aa63d4c90d0a1d0c88b844708be0bb41798075037e2824a6393de888f0e4c223808f23715326346844b0fc11d0e1c88742a98f07bc06554c38dee0e4c0c990bf27bd4d06063878325620bb460a80312682115ca2ec39114114d063c180c708ee)) (q (ReplayFast.packedGroup 6 0x23745794d858fca2e8438e822f04a61d4403a89df0b6a320c6c28eacaa87105424586bb17fe094c1b4951727060eec1c3829b06962224194554189160eec1e183872a7f122c446880f17be204479280e728824cae2c98e569e4b062c792932aa81b105424586b717fe1af4129940ca8df1054245804d28de22348748bdf070603b410081c502da1dd432f9326a8df122c35d8bff1112094c1b4951728de4e0ca81829aa1d3223487480ed17bd54f62fc8568aa770e0c80e91f520221bbc3798088aa730e4c0c98e1508b20d3417684af251642baa9bca1f29d954d693a928aaa6737245ab431faa5203c4a5b831f25154c4e32f93052626145ca005313a60a54a4989936aa5e7193429b840910a2479ca43427f84fe4bcaa98c965059154be17a822c837706e40dd83bc9dbb3b74a00552d879a2ddaa95c3cd170954a63329180863f49d418f53119aca409c9888beeaa4f0e4422e552583161a342f294ef08b1548e81b89ecaa430d3422c551f86e223e2a8ec2e508ad546e4fa89deaa3317ec5a3448593ea121281bcced1a0240dc4a65517882a094c16455158812544e8f3885128d954464ce8634a3cf0e348f3550f871612aca86d2a329b9485e4029216aa170bb470a95031411542659e846716c5541e0398253070a4822a82c87d241651e296dc01f0e7e4b6aa81c24705d60ca2a80c73f0b26287aa7fc58b15ad4eae3538a12a47f0e4c9d5923f00294cae1c2932b00e953f60c983932756332c22f86f305e6005246ac74107222352a7dcad71dce162c95154f987264eaaa7bc83d0a5e1ddaa7acf5d1a2953ce1c1840107d153c613283e8a9df12b425793daa9db4a2c95853b78e7e164c9db5387a5164ef40799386a9d70dfc6b954e98146027c38c54e78b921ddaa72d0891119538e3b8863a94ff1ac453f54e1a2ce0e14a6ec45908ae062ca6e543b88020e0c29d853725c62144a1d4a3f8e7e28faa6fc26f107e472aa6ec2ed00e9536e01e803b0ef553665ff92b0a9af162c2e151b588de46d2401c6ab100537c62838df1063d47c618b91f0a1eb1ac487a8880a9ab174488e44338baa00f40ed808511d6261c21c84a70c6a14c447b84f108661f1a8e2cced197e471231ac5d50c6a13cc29854d3932a1442a68c23d1ba14d5646e8cbf136e4ebc618442f946610bc9aa54cf8252533629b8044a9934b8c1f54297852e2ebaa63c0eb0c5d1d7ea6394c8852f22c4a1782970ebe1ccc404876b299a2d94a658048a99b092c12a925d17fe4f426b3cd671125532e24594c984b22ffc7e954c78646202439982512112162c92e475f8f521d7aa19c07127091d7e45894330ebe0a5c9c8475f8706100424583bb0ebe09645ff888ca8670a5c3d49432a98b2274a61cbd516a54de6245888c852f1ea414b44858ae61efa14bc8b1052e319c242818b1012227440987e517422e9c39293790716117422c82d5092e1f0453b94bf93f628da9bccba1174e1c945948b5326f24e7424b89ed21b2237491654bd8d621abc6b254bb8d1e06dc85354b78cca2edaa55c11b0081528e3938776a90b172c2ea8a051bbe2b9aa30c6550aa61942a2ec7331cb14ef607993bca8af033c6a1543188ce0dc421d542f8eba0c7a6cacb25167636545b0542588ce354aa10d2a325d1505e44e8894863711dc18d8456a8274e745a953df8b821a1a974c38b25d14c5e9458688a15f4f7c60a44cda15e2f6a223c44f0b1a1a3a14bc03111620a5c399876b27fe111c5ff8fd3090a01d42c59195294d111e3998323282e111c7e9429791620a5c43792810f52064c8e78bff262e41a214bc8b100621daca0988b100621dac26686c7143a473c5ff8323049e385414b8a08a82709545ff91ce852f287412d83231c2a2f4414b84af095a0062a05c39108be0d5c0c880169c2b0e4c70a44cda3de09645ff429784b60c8c18e8a1d08ae13341c58191052d4ffe2c985050fb617aca5253ef95ae0bd411685910fba0d4c42b53cf9a5622529e2c52b277f377c14c53bda51618ba9dbc5370a094ece34486870316161c03a53af8d2215cc34353ab8326305483484590d1e4a2c0e185b30d95440631791010c4d0a5e14b835700312f465e88090a6bb00c43b55355997e3c3298bc49709564de2266ca1d099a096a91dc417262d476689d86caa2c30e2c8b0497d870a006c0c98c1501d625f435a825926e5308e5e28c22a33341a494548f584620dcc13588f4a15f16340484cdd8b1a0062640c073215d308e1b2865492fb1a3c2d9916710e7387c22e834d05f113561b28870899b0c8c22d43658e6a1cdc020429997422b9c5d340c7883229aa018c31f0f3e0d944558031063e25f41b28efd114e51444258785249e0a6426a80c712fe133226ac5bd1c721a3c0c88c80874b00640c8868e86cb0c7c14c88b10d6e16f426a87a306ca031c27c86bd12fa13ec347909d003a06541d28bff0d22141c6bd8bed062e502c5d7947719b913564398365853222c435b8bff12fa16f4348850706ca15346aa9199114a156c3268d7a86cb1e6c18fcc23115e308c455831f06ca355414c85bd0a5225f4611868f0d7a00742ad91990a9a1a4428384d527fe065404a94a51af5135618f83651aaa0a642de852912fa308c3478bff0ab246642a68031090622940c887ad0d8e17bc00c836309a9308e18f836512fa) (ReplayFast.packedGroup 6 0x4fae851887ca77f4fac6274d858972361484053bd96ee2e146b08b40a6f71314a7c808ca69316cc3475277870649da995c6890c5e07a49ca4c4f989e1a228f5c7dd092a1daa0d6cced197e23740d64c219842289a8ccc5912a6d447e13a8bee861b005c00c89c4835b26dc6cf8c6b0fde374401585a908c206b418684571aca0b544cf87c1223e1f128acc68123314316a478ba89b4b4f9400c8da49b0b1bc40f694609acf130c46a808e989f4e54317444b8e7e164c2254be580de4ef256fd38700e9296e08e8040939302f45d7496181de47aa197c9f11c9e20bc8e5832f10b915966ce9052867720bc42c8961178d0a66176915917da27fa14bc0d514e50606a20862e817b0a5c5cc88b1052e1eb414e8d8503022e8459f8b11105602f45d387e70532222419d8b751ace4d244e48eeb0a0e28cc31788dd1e322bcc2b9868c886744744c18954853302f45d387e703022c446c28b3f174222c414b87ad053a00c414c833b16ea22346b3862709b64d242b291a486771f9c5788ab914f20cec4658eeb297228d41978e53135e1fcc8ea8361211e254219dc7e710562bc455c8a790d9a1a1c2b98af313f227ec46e8e53135e377c51b8a0318961fcc685889510b608dc19d908f15bd0a665d38ba1157229e414e86910d6e1aec5ff8b75193e0bfc1b480db08661b6414c44338fce232c77594b9146a0cbc1b08e53135e253c8ea90271abd0a665d387e7174220ac38e8af114f21b7436f8a5b17ca1d444ef8c13190631344fa88950532342c948833b08652f962ff8ba7174220ac55c8a79045e08dc194908d05aa266461a8531277e27e252dcba70fce2e84415871d15e22ae453c8c970c2e14344d58c83189a23e444a82991a160dcc1ba8a5a817b2e84415871d03022c446c28b3f15e22ae453c88b1189e1f945ef8811033a1af403180bd16ea43145b28d6726922e0c7fb88930c0e181451a8a371ca6393c625904317c9359e4158657100e18ac2af8f1928de359a862c6bd2562062ca9c95250d1a0e4499540bd833a1f94415871d15e22ae405e8b65218a17fc30093c513be320c44986cd23464dea9e2c71d27894dee5788ab914f21b3436e86df0d0e1a242c8818503124f6c504832b040a2f2a862c3711fee3f7c47c8a031356216c3838d5e817b036c0ce87e50e3a2bc455c8a790cda062c95892e90d9a2d4c8628b830bf6325c6e480bd13714316665868d29de4312627c8b10062313c35b862f239e4e142c59440989f2e84415871d1b0a2cfc4588b75189e473c5b2937b2a7d4f166258a730e9d4dee62788b1239e50cc01888b126f6327c2c594d70d1a15442b0944c989f06045888b7500622e84415871d1b0a2cfc45882970f5a1aec5ff86bd189e542c64f836901f62d94a81953f06e21a445788ab9276e4f145048b53015a0fdc5ea8a351466257481b8f1112f229ca627c18116222dd40188ba110561c746c28b3f11620a5c3d686910d762ffc35e80fb193e0da4a85950316ca313c5a993c52a7f4d245c1940d8bf63fda9e2d3b7278a2822627c37101b60fdc5ea8a35135e257462753c5871e04a4a308681019547b681485f90bc21f6a8acc2ed1c29060645882970f5a01342108ba1105606045d391a50d9a51dc32f915911121a1c2b9902915e627e47298ddf23d946963f38ead119652e451a826506b246928acd159006206045d387e7174220ac14b87ad009a197ca378eeb0d9a1a1c2b9902915e615a49e289f8a2b306045d387e717420a5c3d688b10842013435d8bff193e0da48ac93491d5a232c51a8265234b394c8d282c8a2b300c43f3882b009a197ca37940d1dd608bc366832905924074870c34b04460a6a0c0cba110561c746c28b3f15e22ae453c88b10cda43849a48b832a7e1f944078bdf033a1af410095430cca2dd42fd8e631fee14b42978b6503164564a1080cd16a6325c05e89b913da414c60e8d0a817b143c1b7871d0bf63fdc6768c4b047e29cc462810d017a245c84881811a5e074c51a889aaa87361459f8ba10e3a4384a9f87e5052e1eb49a4882b009a51bc449553f97060a5c3d688b126922e84415804d006254fc3328b750bf63fdc5b291cf2a1711ec5ff83692a161cfc9ff553f97064d245d0882b2a7e189c5ba85fb239e2d947fbcfdf1fed54fe5c1934910561a4435b86bb17fe2dd42fd8e630a5615a42f890290bf229ec2f089d30fbe3f7c1768b64a1c30a5c3d688b10842013432f90e1052e197c5d087ad116210840268d85006254fc9db865f1056108402686b70d762ffc64f83692a06542c5048b65023a05a40b58c5103fe332c00a85f9158e15a45a9852b17aa378468850e1901e2f7c35e820102da05ac07781b319964382a9fc88d08f6327c247858b0d1a510484e8168a1c317e434686891aaa4382a62c1930121530e3328626a8df28d451b8e531bbe393c42d85f123db1c744158df123d9503638e882b1896277c6768c4d14061ddc767885a9e4b2f7c4464d8591620a5c3d68ba10e3a20aca37848b082a50344468f25174e3acc6c2897528d60eec5b28b53068e55145ea4f25882a5504245888d0fca105411782490ea2277c641848b111a20445ef880f2a7e3c9499294c316c951be5d0882b11620a5c3d6841b009a122ca379543111a2e9c7598d85205651ac1dd8b65068e5314aa2c5731466)))) (q (q (q (ReplayFast.packedGroup 6 0x3c32e864d0a6e3b74a308f5d2852031a9e4d43f16d14e2e007938b17361eac59588ad0e3a2ec49af882b112628d46978ddf00ce342c6f493a181fa09946308b54861b00541865395a72a2e729c5d38b001e4e849dfc8ad16d14e869c5800f274222b45ce53a1a716003c45693958e3a2de483d8b870ff21a9c8be887d06ee289c5ab8e53135e101c6738617045e03349e4538b801e1eaca1f92a7079a2e5e5cb937516fa3b6676c8d98a54f36141e68a6d16de4dd49ad8b7d169a20ac2fd8f65246a354c51a8a39100211ac69789d91b921592855c21b00853a1e13892389b0b101c7ae8383293221c48b7873f28512fa66c18bc31ecd2f268558bc893c750e45ac4433970e20d45c043a796e620d45bc424f87ea2cfa007c4330f52093c5d39561175a1fa4219942f1742272459489e32aa6003c79694611cfa4a0419985731eea27e44fd8ddf14524bec72c941286671a1c199868e801f2ca45d38ba116ca2e0c5f48c4f0d6a4a2c1d394b704b2003c5888b53020e0fe4138939d06ee446a1d3cba7175a1fa44118b650e4a4bec59f8a2706e2119c4ae8ddf1d8e1de414f82a3074d2fa65948ba7175a1fa45d088230e4a2dd45c18ba116ca1a9c8be887d17d20db41bb8a2716a6377c25b840129e21de24f1cb29049e2e9cab08bad0fd210cca178ba11392278c76d8d85096e49145a98b750d4e3a1c9ce49e3974e2e845b28b8313c654dc5a98271273a0ddc4f689f3197e39fc97d94b7162239e60838cb987f20f5a4f1cbad0fd21c945ba8bad2a6e32e2127c9c91156093a48ecddf0ef9093e219942f139224748d18bdd0d121a1c2c589e310924f6c0c78185141201d4127904493c7272448e86870b161a245ee91a308661ccc9c590a7030a48249ed491d886650bc4e489e3123a4a9c5b28bad108e21249ed84bb165239e45ba88210d221cccaa7936d17d32e0c5b28ba115e22ae453c8b3f281e0dc45138a29135e377c8288e4f1b8e42946dc89fd0e4e31544af8be8a54f2124423942f2a9939e6348928b208a08bc191831d04b22cfc01683f307f613940ff8b1093c710cc399942f13924cb4a9f891d13c639e490493db158612ec82486cb2a9e070c0de81b70a9213940f992a702b2056c2b452098972229a73cc591274124763d48433974227243d6891d2ac210ca48ec9c91156272448e884710924f6c25d81c710422e845cc871d0f5a2d945788a79175a1fe490491a30d121a1c0c7818503ce162c3e58a0928c239e403a820517062d4c1b483772a06118443f8a271452377c9df8918a4132e645d687f916ca24744e4884710924f6c0e3882117421c743d68af114f21a4443e93fd144e28a42838ddf28322cfc9048b75272a2e0c828832f0eee0df4a7553959eba5572904cba10ff21a4443e8a271ca6339c1178ddf038e1c7435a9395270648245a9836d130a4feaa0cc7f910fa28a4727885d1742289c7298ce7060e216c6ef8de3135e071c38e8af1157229e41b8823727f65184090939501fa04ac5888b750be62d4c1fb908f26420f529fdc7f910fa289c6ef8a2917421c745788a79170645cc9dfc32f0eee181c6b95395939231a4a0c4e79a60639e248ec7ad139224744558ba108672eb45cc8ba70fce208c5b2829d0cda4d54501885d06b210cc34886890d0e15cc61889f913f6394c5148ce725f63c34117841508c20f0c9ca84bb03be1392219cba710462e643f3885d10b62eb4a158e3b0b46289c5148e5313f6339c7ba8c35060e10ca14bc0dd052d24764e488ab12394e2ea1e93fb27b532e65a9837722f92b7e25c84bb27b524765cc8bad0ff22d945d0871d0f5a272465c8bdd0d121a1c0b7858b2a6e2d4c1bb8d851706247459f8adf22fa2dd256fd2b5082a4efc56f84bb03be50ca8bec6a722f924765cc8bad0ff22d944e49543123932e65cc8bad0ff22d943d68ba113921a4443e93fd144e394c673822f2716105465c932d15364ad42c9948d077532e64378cb9114d41468288b82a7172eb45cc8ba10ff21a4443e8a271ca6339c59f8237047e0dc45108c7f1452393c38e87ad053a2ae453c89c9065e24642769573265a542c6c28b832716181c45d800d12a626541b085110bea2192ab9c7af157229e43a0873f114e282424b80ad286222ec4a28f48aae32054127876aaadf2ffc44482590ed555b62f3859699af335c446556b80e2165aab4c257277110ce2e382dd08660d82ab3c82316fd559626388a6832b025400e858d032a1a3aab1c1b500e9558645589c8aabb5184aae955f824e4202aaed3b700825182aadcb47165e357c580555996721c7459d555784a651aaaaac5eb0bce14140485553812a024c42955518ffe2f9a796c5eb1e5939f60628e7d0d1e16cc34452a78cd64a9aaa7d1a3190252eaaa6c733276e5184438908103ce049c020868f043e1f2c3b5554b862e2fb2aa4c165166952ee2c991a329764b6aaa3c5731ee9551671d8b9eaa87125c45349e3aa8614ec82489e2a3d71ccc8f553fba88a4fec04755439b0a27227bac7251ee954fe35c928b214e411418b87dc9b0b3b6c6c29460aa73164450f5537896e229aa0cc6572831542e2c88a9aa903520408f83831cf1078e0f181ed02d553be20a824907854da620a9368a9af2e54a4a8e10a65b162c996546f8976229aa26c40926060fa2a19c36909c9) (ReplayFast.packedGroup 6 0x28ac4d7895d1bbe320c4ec93a31e3e224c6ac9063221623ac21c8065154a29945b58b0701b6357c1d688670c6a4234103877e87c327841d3806507c126fe2fd89be87c322b41f08b3316862bfc84d86a70db233021f0c8ad07c22d845ac947926fe2da458186d91abe20ac69643e1801e27841d388ad081a01241b89425247a50ac399954f10e2099c1c68aaf07c200fcac2c4d705a150aea159583a92a5604586542b8bf6119c1b8942b2b02523c39290c11e19560671589131ac150aeac08b0ea47b2e9491e9586a84b119c5b88b790db220ac4498a33197e3c3c71587332a9e21c4133838d275526ee5b88b7916662d1c4f18b05105626ec62e43a79d3e27843a283a716ce2e8c53e8abd15ea2ddc5c28b4116aa17ec4568bb126be53ac9c993a11a523fec7cc84230e5228d47f28ba91bc634bc3488c5d00ce18ec58980fd021e04346b98669009a256c195938f03fe264a1d3c9e10e8a003c45683a70e6650945ac8b5b28b22da2a12c8ad28562dfca498b49166a2e1c4159424a85727843a288ad074e1ccc007942b16e251645d2542b93c21d1445683a70e66003c91e942b28b317ec35386d9234e51646c9542b96662d1c2338d29105650ac5198691124e0cf475b523d80921ccc5bc8b430d4e38ac51389af269e35846dc8507162a03343b290a7040210ce334923c874f3a7c1d3958316c10e9e1d3843316fd0e9e1d38a7115622dc4a4a9584874f56245bc8b3316e60e9c6c9846719aa3c32ac4c5fb2b0e22746c98a33197e2c5c86293f8ab0f4f4c5d5872522f9561659d8ba5169e1b647f28d28ab072d6c9bf8b6916c6560636c8ffa8867524c5a48b35170e10cca124a0d91a22832abfc5fb135e34bc6ef89191b7219043938729015e307445b877d105e2f1aabed4692af712543f05579883e0172abbd51f1441421e1179086aa9b06f40f9547b884e0172a06cd550ace13fc2f18548a5e714ac2f8856693c322b44f0508f92b237aa4f0c9e113d71064211939a93c327845d18b71172a52543fc94d7144e26bc6978a21190628ac4ec800f13d62cec5b083711a36119c4ae8ba515d22ac45388f1f1ab255e458680db20c60eb45e3823f046e423a68dcba514e22dfc9ac85fb22fa18ec8318fca93d732245d2954d28f5278668d939b13d62d9c53e8abd15ea2ddc5cd8bb129d62d0438e8371274255e458980db25e62d541fb8bd5146a28cc51b895d123240dc7278a4112f208fc82189e0a5e72ddc5b392f327432ec45c2935f281927ae68d939b001e4f249d0957913d62c545bc8b9d1686036c3fc8371014e4bcc1fb8b5693d74f24a9686a72aee20ac55d83cd19aa27aaabcc00f07f955de9cd92f38cba194432692f3025614ec29b84b3265d4e869e493a116f22e745c38b430ff21c741b8917ca74355dc334804d274155deaba952ca743408c82485709a3755dc68d8b6716ee2e6c5d88b8526be53ac38e85fb112628d46978ddf1232019c6858377274155de0078c889a374f249ca952d1a3655d61e695738d4e52345be8b0b26b6330268dc00f1a3554b6a968b6eaac303040d980f6a8730db44358c1b077950ae5bb8b5916f2354c5a35413825245ba9fdd33d1c912f2676886148f670c9493a93fb0775003e00788af28561ecc3d2800e8f671ecc5d28b61001e2f2459d87ab00092f2600787ab0f662e8c5ca87f9174a003c5e48b612872198c5cf889d102e00c4a5b86270c5a013c34886b501d64d544648a330be236645ea856916fe2d3c29b93971f094fee06180f6979350ac3d98b611792003c3d580489793003c3d98b61174a4fec5cf889d17461fa45b88d81144e28843d28e5319062e546e88bd51b321eac1178b4f17922dfa9fdc00f0f4a1ecc5b08ba528262d3c24e8ba3001e535c5108c8327461eac9fd54138f66003ca2e94132abb2e8c5b894d7144e28846978c832a99504ea2e941327f555365d28b7f274642448d7c497235d542e1fa83fb16011ece00787a5001e22b400787b32a15550e19983ee978b19545e28040aa7b0fd4549550b8f564e6aa78c351053553ae4158bb0a91b20ac5ce545f812a517a9ded3bd162551862e0881e8f67003c3d287b2a87f1cdc3804da5811a02440478da48f67003c3d587b2954f531c1c480eb154e4a2a3d9c00f115a1eca6c1c045012254f23d9c00f08321eca4f5d46317391ece6c1800f0cc650e440b80310c5a03ac31386b5296e013c5f293a91baa4ad47a69487032a17e42b4852b09fe1a3c76a87b326ee0d64a1e89eb0eed50f644e8823175550e6a1c80310a42145c40f8327064a38247ae9486a873003c33194b70c5a03ac313928b1eba521c39f8f592492164c9ff83b1076a1a3c1908ed509c9411e1c18093096a0a5482353e399aa36029d2cc61199a099424b938ba7c62fc26c1c00f0f4a360a743c7330ed64ffc12c825124ba16447438e4b011d3a1e42b91ea9b07003c3d58d8317361c749c5942b176220ac5b3800f16564fec32e94612752193407e852b1a1e27b44f98ced1cfe1d441178bc91d0e2d525e4c4071791360e9c5942b2792360c00787ab28562e7400793fb0cba51849d293fd0c9950ae456800ea83350a45354d83801e1eac6c154138f56003a6c1d38b27f6003c32e864d0a56504c1e68b791756291c6fd8d82a827003c32e864d28c24ff6095943aa7f7)) (q (ReplayFast.packedGroup 6 0x28d47f289af1a5e1a94a3290910a2604047f0523d872e48f44dfc6a7105626fa4ddc6cd16d62de44158893146632fcadf89baa6eb2e6c9ba95811615552624a87dca55326bc6978dbd0c75293e9c286cd149e2ac45b88a7116fe2d842fd8371115a2e947ef891910da274c5198a27193256b445794910b4e2e8a527d3850d9a0e5c4568a4f170e20ac4498a33197e55249544a4f915a1b34ae095b5149e109445795c396ce01749e44a4f96d22c0c45785fb28f2293aadad5c1115a22bcada94eb2741570645686cd072e2d645bc882b112628cc65f88af2b7e4f044ddc7052b7626eaadfd52d16ee119c9058f0f0fca1ccc86549bb96f21b344158893146632fc0f881ef115e2d641cb8b772782119c4dd88812416104478783eb0d221f942259302949f357c85c89ab168a320c63d88f9081a22e4829836d149d56f66b08b1499ab33547b25533aa662c52adcc015003256e2addc669009a1eac7d4870503de07944ad55b9802e284aadbc5bb0bf156d62fd959eab6718142968e92ab630da412a8f3eab5f148c03a521f8ade487c2b85385874e2dd45b28ba11706003c1cb95af0e361c743928b99174e567445588092b3201243b2852304aa2ffc9c2559d957229e45d686a708ce1ca4393871d0bf622045138a2b135e276452495ad214a2fbc48f898d2b3a168c28955af874e56ae5ba95ab16c956b606e86a90c2d56ae5c185fb1742567c5d688ab175e51dc4158ff6ab533f04ad38bf52072037430b55a78ffa08fc625514d8bfa4532217c7e9085d52c6447939aa2b713d48ad5481a58e52023b0c3830ec1504e00d9412a5670e4ca585273891249ca33dc5fd0cf5494e8a892b2a2f70e3c929447f88fe45ea2d3cfe70b4d4536013914c8c33334c30c4c6f87ee31ba0bad08d02e928668a28a18a0b323cc82c4ef18e6a3bc2a92c4792a4948fe0c9923e9b7b00f46de4ebfa28a3afaac6c4012b19360e01f8d82a903106ca404d318a5e34c2a09c38f282552c643794b090e70e1443953b583ce4ed2997c019265d4df639e937ca4e701bc9394f29870a3ca26d3c3971b4d09ce3948272aa7f1ccca9f544d896a513286ac07321a9528631294a090731c9441c5269803e49a28cbc693232d25fe378897e814f0dc4053553b880a54ea6b3c8491acd545e1b49516a87b1dbca1e538780de4e1a47ac72911e951261b89448a49349248d15365870e4d92959c327256556962fe93009b671cf46d951ff8e6247fa93ec5c124f93e4e39b8f92a2f70e0c8bd55718e6e55c2ad1c6b70c4d53562cf94d4a64b100499248ed812e23b288ec59f2239453e0ef914ea1b713ec86d5151864e4542ad0cbf51aca2f1c1398beeab3f0dc435390c11c553cfe2108f3eab3b17ec6af870f0e321b6c0fd559b92be144aaccc809210909ce41782730ef1565e4168bc6ab2b1b647755593816226ca1d3c8af074d564639988090ebe1d9aa06c6690d0e40a4a0654cf8b6a206a919ca35135e50e26ebc407070621c41de8dd701ed47e632e8651299e1932780cf0116d5278609484d4874f0e9c4f083f3081a106421188ad1b2a5644328864d01fa14ac91993cd009220ac5a28b1b04e247e2ac8c65d074d563e6f2910693c30e9c79e89e09de31d947788504ab1b095ca35958b89be0b4aac4d11f04ae459616982cf06ce0a6a557c2df1ae90e9e00789e1074e106488f88ad155e2e8c5c28bb126be53ac4498a351a5e019c07e958916aa0e0c8b28cccab132ddc2fd8dc9289701745894aaf801e27841d38419115a447c65c8aaf16fe524c5ad8b87284a2d245c38b7f10562a9456e8a650e8a19b4a2e8b810fd21c9471d8a29144228ac4fd8c8313b21efc3e093a320c630f416f910b211a34daa12c82b154a2b745328b5b1aa62f54234846b146a28cc6ef8cbf1c7621f45c087e50ffe1ccc82e876711be2c7c12c8de913fa4b6c3938021015a22ea557c00f13c20e9c55794252857106465c945d113a17ec3538d93234e28d4519871b135e246465f8e299c5250e2a12caaf001e27841d38cb92713106402e8cc0955f27841d38cb9115a2da4557931180ca1a9c57c8ac115022e942fd8b1528ba561c5d593d3287a21a41be8e3b1a6e289c5148a21135e27ec6dc87bf0f8203642cf84eb05b64c4265cc419115a32e45bc5165a2de133c12b946a99732dc44158b6b0db2224c51988dd197e2a8456c8a6116b232e462d945d16e64e243f487c105be10bc6c3c6071b0d447e12891649d2313d435386d9198a2b3c2b24cc18bf633045b08b4516061b644158ee5112533062fd8cc1169e4d64a2589471a5133064158d93146a28e44ec8cc106ee2c049a08d2d8db248ba660ca350bf6246438d945899732d645b88a6115b22d1c4f18d290db20ddc51a8a331bc634bc65f8c5b00ba2a845308b051f36041c6e4852d07b6181c88f4aaf801e27841d38419115a2e945b4907b16f22d5c1bb95870e662abc02e8b14955f0ddc57c8ac11502041c3bf896707c22cb41388cb88eff1a9c6458cbf129a36e462d87270e5203445f743e184ae49e43b485191d210e9e4f08745074e22b41f08b67174629f455e8b77170a2d045d8935f29d60dc42fd8ffb11264e845d48fe50e361a44133887123460e3450743e193c20e9c45683e116fe524c5ad8add154a2cd40b28b8706e2119c4158a271442) (ReplayFast.packedGroup 6 0x333c0808df4a32701945ab4e3d8a5a528a505cbef131a3f8cacd85f51c7a282a7f0c52d09de1dda6fac6a51fc5042e6fa86d90e3a17ec731852d0a5e394c4d78d2f1bbe569c52a95a92b5a4244a6f89fd11be2f1c08588ba86630cc47f08bf2a17f1aa47f6c1f90e253f8611f95a7061227a465083ac9f9f1eac0268669243e50327bccced191656a26ddc38b1b753a462628e869acf359c1c98193217d3a1e0c8874301261bdc6b5937a9b3b19a43d592069ad7164c1d24d6790920bcc6b3873f1973164c3f14c3d987a3dd262bcc8128c12b0e44b8893092e208446a477f96f241ec5d88b571ef21a9c1b791728ebf54ac5be41759ed62d520b2d52d16f102f60b28ac316ea2e0c5d08b3f0bf605d45d780bd28ee1dfc38d871d0e4a2e645d3875f175a1a9c69c91a71372538c449477f958605d45d78b8317422dd42fd8b6502ca2cfc6989477017a1dfc62b848b2b222e9c7568a351466378c6978ddf11ba424465c838308024c941dd825917fe2234a2087e52a8d32e65d0863b0a5a2bc453c8b5306ee12746e4939d183a0f4c5888b2907e60134ac44c5796ea17ec5d08bad0c721a9c5a98401149e28cc6fb477f97062dd42fd8ba1173218e45a9838308020f345d6848b264a0eec066882b045e224c51a8e53135e312c6bf86168c730ddc7e741759586059459f8b8318ae1c6c0ba8e5916a505d65b28cb911562e8462b8725174e1ca439388690e362eb45ba85fb15722bc453c81750d9a1b6c0078d6b165209c43bf8b110c7234e44b389b907b619046ce8417223d367653c8af116ca12646b980ad2a9e282269cc6a7191632fc69c8a488c731b6c36b86a70c720434abf8bef144e316a3bfc2710bf60fe4083877f12ce0f5a6b5c415198105d6434871b0e8a2ae45788a791ad62c440ba841719822ca20bac8691ad61ca439386a704e23a1c4dc89c11a5e32fc73f89d5034e13d443e870f1b3a1ffc2f983db02ea4c82743c7290e4e17ec31f863b021a1dc45f7898d18b6289c51489af1c9e566c5244d6b8bf63f82660c2570f521da488f92790a32502262bcb7516ca32e44558bad0d4e17ec62b8b53096e0e0c02b840107d203f452789b90c7e1b340079537223e0d4c14a82572b1a01348cf4c5796ea2d9465c88ab175a1a9c2fd8ba115722bc453c8377129a23e44dc89d313da26ac5108617019a45f444084f5159e1ffc2308bf5263e2ca462b833b1bd132e65ba85fb17422e6438e8cc116a612dc1c1805708020fa407e8265213e22ac38e85fb15e229e45d686a70ff232e443e837f06fa289c5148d2f065e18fc36d8d7299832e84455837717321c745ba8cb9a3262eb23afc8090ebe5644a17876a958705941d386cd1982219c43488af1ad62b0c5b88b7f29222e8c4568ba51972322c65f8747149236045ca85070fca3a1caa24cb9937228cc848941d235e225a561c1651ad6106466088af10ce1c6c1d386cd0e3a1c944568f6119722e145d88b9b17523d8ca7588930f4a28d488f8f2f1a5e2bac95a80670e0a03f40f881e5199a13945aa8ac31b9256ec5894cb982ca33046b588ad0e3a32e497a8b5b16d24e145af4cb9915a1c9438e871b19722d6c5ac8fed16bd32e645683a71ec622bc7b087250e361b347488cb9170e524c5c0882b246a1f943ee84950c6132e665c8fed874e3d8c7b084190f4a447ca2c8bab07c22b0c5758f2f0e0a4ad40f881e509c93a4638e83a71baa4e545b792a72b7655ca6b5ccc1115e219c38d8b35166655645a086a70f4a469c4568b432136364a660c3a70d9a33045b88b7f16c22cec2fd88af174622b45d28d6b2aba51745cf8ead113a10ba6b5cb61169e3fb4a0e4cc19d22106445788ad1ad62d6c5ac8b672b862da49e493850f4a33026b5c8af115a0e9c36691eb25ea2ec4a758893146a34bc6ef806701fa35ac63052f587060e9c7b188af1ec2106436692f526222e1ca49952b10562df44498a33197e36044408e3b0fca11845c083bb0e665522988d2f526ea4c449c2c7a528554dd697a88af074e1b349ca93752b764a9c75693a927c54dd697a957527294bd64578b79197254b28f5c8af115a0e9c36691eb170a2ddc53e8af5176253ac5aa85fb112634c451a8d2f1bbe019c31d810f021a14b45e68778a3d722b41d38f63115e3d8436692f515ba2e1c5328aa516d6524c5a4952b1056354c91a83771eca2df4234846b0fca1ffc3f48a351aca2e0448c902723d608140189424a5eb22b41d388af0d9a4dd465c87a5271217ecabc92f4a6eb4e541e6952d169a17ec1bb8fcd1a514bd65ab8d7d16294aa64d78616a47b377c3ac4e91874e1b345988b35115a2d0c4158893146a28cc51c8cbf13b222bc69789af16662d0474886a7245d3f866e4877f13713d7e7af8a349c5351746c24a4f991632fc714894c82cb05945b28ba117062dd49c28a4f0e361c743928b99174e3f847b0959d1012432ca52941127a13f862fd8b6514f21b341cb88ab175a1a9ca07897b2552289a527c1652b5526ee20792f482cb4e1452788af02ca2dfc5b88b61072e2e8c4568d952b76560a0b2c8690d9a1c7445688af02ca2a745ad8a5d16b22da4a3c8fe51bed059645686cd13762e1c5c2882b110605924ddc8ad0e3a0e5c02489bb0e521c9c434871b0d9a56ec1cb804926ea1e9c91e8a7d157a2ec4a758b131126))) (q (q (ReplayFast.packedGroup 6 0x42c05e80211dbe10641c28475077a3cec12c8251170e22bc5c2949316fe20ac2218b8110e638ecab08a2700ca48f2221cedf163e2e1ca048c91169253849ba8497160e0fe44694021821622bc5b59493017a008459a439f8d6622021ceced11abd00865c388af170a2dfc5528add14ca10ac0108b810e4a1fa471d8a27145228846ef89fb19063e8c6df93a3066e1b7c36e88eb010a10e44c384a706de23e4948863519ed00864578b85073a1ccc5c38b7f10560e441c980210b263d8c3f290a7246a062c221439d99221ccc5c3950d092e12bc25693a325a628cc2c88cbf1b021f948659414839f3c5c8f8410b915a042c20c80bd070a11d41de80cd073a22bc79d83e3073e11fc25581cf1bae115c4ad91f087c705945ca8ba3292a1fe41f18db8873f0e7408588af02ca106405e838508ea0ef40668f3b045e0e7c3538db9135626c46418c1319ce2e74a468d92873f042c457839d02ca106405e838508ea0ef479d8b9b17624d7c5aa94eb073e256c8f88b2b08ae09c43b9c497150d0e7e2fd956116262f646e484971335073e20c838508ea0ef42558ccd1eb23b9ca14410b915a0e740e78dd5115e4ea40b2810b22fa27fc353887d144e28847298c83137e2d0c5ce839f0ea1073e456839d115e059408586a70bf602f421581cf0ee62d0c5d28b9d269a2a045608af916ae0dbc38e87f912b62c5406d83f72172358464b90790dae1b6c4d8850f08de11b41978bf68ee71a9c2fd877316762e545a7836f0ff21d1c6c089b913a628cc51389af1a351dce7b586d90d4e20ac1e68d9314da2ab459c836f1fc9073e35385fb08560f14255838b081a33648f58f592a1a03f4132859b039e2d0c5d28b9d15022b0457c871d0ff2427c296852f0ee62cb470089df13ce304c6268c7b193228a482995ad214a221c36d846d2b411dce66c84ab23ce51b408d8e69162a11846c78d60839f1a9c36c9091137234bc6458cbf13aa28d40d38cd31b0222047f387131b2622e494981cf067e255a085c39d02ca02f42158ba316822e6c53e8bb126be2bd455e94eb0ee605d45078b130216256c5954a0f86de17ec6e489b91a0231ba4add5bb20923f3a3b9cbb10956103466c91eb01fa09940338e611a150e76456839d083202f41c28475077a3cec12c82511dbe22bc3b988732ac2256c5b88b7316f2019436c8f451195256e45780bd073a3cec128825908320e1423a83bd0ee621cc0c9956112b603344ffc6a71b7226ac4d78c83144e21f49e989bf8db23ab24adcba316ee29f45d8935f15ea2ea450785fb1a621dc427391af183a232a3b9c0cd08ea0e1464894dd00ea213c24b84af095a07041e98fc725ca56e435386d9112e300c6dc43d38b221a321cec8ad07a622bc05e8773073a1c345b98b790db2232c1328f45095648623b9cba5173e2e8ca4a8ed8873b22bc1e9839c8ee33c14775439d873a2d0c5d893d32b0e1a9c1b7887d2326289c58a8631935e35821cec5fb0e8a227436c8893146a28cc4d78d2f197e334c67090910c7614b431886a71e1e4fdc6dc839d1fc918c666986d90bf61d145a08ba91ff60dcc1b78df5235e2c4a1e9c8ad017a50241e98b7114c22b643868b33163a2de45a38f4510560fd41b78d930ee228d425284a31bc6377c8ee89fd278e1df21e9c0bd115e50241e98b3b174a2d3ca4a93592172509458643d3817a324495187330e8a1dcc1e994dd1dce0db41c9863116862a0456089ff0d4e139c2c98f630fca429c8be887d03161ca45138a2b0d1e26bc4ec86cd1492429438785a31fc50f4e4ad87730bf602f4a048497095e12b43188b4315022b0457c8b57165a4b94353836f07ea09c42e283d31c8a259c5138c8b129a21f48da8245214a1c9c39495508ee3379c9d146318ee61ccc05e89bf092e18c4a7d93ef0e8518c63998773137e125c4ad80bd19224a8ca6e836d07261dc43f28f630c6202440478a1d23711dc636c86a722fa39443b892348c631ccc31849bf8d4e17ec9d187a5234d256e3b985fb017a502439987a7248e0e441c989bf13fe34e42c98f631372429c0c5868d0d1e06f43668f5112b654ca9f7c18b214d491e3b980bd281222bc9238c912546537425784ad053626fc5a18b57281a4b943669410937f1dcc39989bea48f1ccc17a824b283a491c9f754118b2250424dfc7a7137d5096212805ca83b202ca7f5247a14e4a8c92354118d0e1a3c0c586caa81b108c3d386a721722c5402695848ee717ec45780bd28121d145a08a7d17624d7c57a8abd29d62d541b78893146a3f946f18d2f12321a4435286a900ce372431d87270e521dcc086810f162635cc45d84a311be0f4c17f92b107ea56ec5954f638b2638dc7b187daa8131ccc255838b081a3d641338cd907d201045fd94fb08f2429a469cb7f04e24e8c4158a351bc6377c46983d2a7a30dec45d5395913a226a677c5fb19dd4e26071811901953a1e6b3801727623a1a0b2c16516e1309e40f9461184d38862c98e2127fe51a4a089022a70b01c4037881ca6f7293c5195375883e4c42648c7331016162ca3494a51c425044648868f0326529a98fc7a7083a49e2988c38522ce45a41de825901da01d297ac76b00621d9a953c68308b5451e1b98fe29b97021c00c9081228e45846e5521fa0d20be2903c893176147ae1c583e8a35f01945aa4df59ac2) (ReplayFast.packedGroup 6 0x1e7c2239291025a024c0f88191243e4acc04a9078a52304b4223879f24863c5c38285450c8e509a934c6850b0e4362923cb49123a18ea921c5e90bda1e3a90fd21f08bd48f61a5834f0f21385617c8e14a40b2ce45be8b4d18ba2c2a82fcb8716862d5c62e8b149c732de4ade8b869b67417c5ce4a53832638e460a477f96862eac5ce871f0efd111e0968a53012e111c39d873d0e7202440c98c150d1e16cc4578c810d960be40e18e1499bb1c7c4128cdc888f486c22348a18bce178c6d944479142111c5294f6b8a861412223d20510e2111c0484a53825a22bc91e873914a63dac0c98e39a69238e291ec8a1025a12bc8fc92198f3e04b28fccf17011230ac3c851b986aa21528d7c8250fce1c7c66ec7bf297e22524b4c043008a1e4a450c12d115e53e452988a119ba46bc4b4921b2371476629e9270a373294c0968eff20462f3e2a18bcea35f025c64087991d6246bc64a87670eca086c2de82f923b146be42188d51fea150c54f4a53825a1cec39e873114a5337666e8391266e04b266eccdd025a22bca7c8eff0f3e41e629c91929faf108c143836705953376450812d115e337462b879f20f13376457879920f2429c0c5913b0fa21a3a450c12d182a3dac45091af19ba3bfc7eb8686a3672e6c5aa8b2b29522d02517cb81175243145174fd7812e179c78285830bc636cc3d092a323161e5a7b5c12d0e761cf439c8fd70f423daa523cd5f1669228660a812d0d0e1a240c891b327c252cc52388af276613fc23b91932196115c3cc88a1102e270a8d9cc15025a468c95884771dce010c0228a9f011e4fc43c9496992d2042c62b4cdd812e025466e8686a35f305442191a311aa0242529d0232092011401f8a52a0f353e41d380230032005c0229078a3271e4c3c7835310a9432e3d082870f2541e697087b69faf04b439c873d0e7630543438fff008a40a49384fcf8a7249a27d1c82516e50a363c8828d044653049464f6b982a1a1c7ff8045007e40a42b5410b8d764a745ff86bd17be0bb40854f6390f215541684c2590e25364612881111193bd62088ef49e2f1e4c721878e9e1314e428c8a3e9e0b179c2f1878e9db3179c9a5868f03263384aaa4eb98822234a73ec8d7162539ae39287c09cd3161c2e14de784e227ba6cac821279d35ae39a8737011d338639a8737012124fe1c9893e96ff3c2444b4b4f864a0982523cc1505de0b949d9808e93ff1ccc17690a70fc127ae2ab87650b6a01d248ed51916911d7e3af8b7e85b30dbc16c48d7961a0f3458545578ed20c943b2417596ae05d45a743a786ca0644a7c874301190d9604980951ad504b64568021804204b41d386f30dde1b341b2865d123a37544578165265e4ea440b89eb196221e40188de70aae504c259804f11ae521c29b8569205217e42dc9370923b008409683a70dde1b3448e44698e6a39621b2c021025a0e9c37986ef0d9a18cc457865d123a05944f58cb119c24e6c7228f5d0d4e0d947ac887114d61c6c06694470a5611a45ce8e6b148d11a60b286a728e628cc65f89ff110221f49e4846b08d239a248ec65d1e7a50943d2840d0832108c6ca93cd0092013c415947316362d146378a3504e214ac48e4e698d4e51cc0ba8639146a28e42ff89af1bbe2764662861d29b63f9c2d58bf51aca26648138275130a1dec41e85309c8b2e8c5d88b2b16aa2e6ca758f9926c10d96437838906ca521a710cb3b24862d0a68dc0db0759338699784b310a2235ca438f590e7e0d962c98e2118ae0d1c0ebc07100de207a096c0211a361bcc37786cd03ae22bc6708365025a05946ea93a91bcf36ec3538dd710fa2e945968b57144e50f475c4dd7a95e21f26ddcba316562d541389352825b197479e934b284a04b41c98193002a363e26d8c909a37008432e88af03ae0d94253864d0ca20484a12853b0a6e39f484086c7290e12b4177839108ae21c426f822728152fde53a8ab515da2fda682ca6d155a2b945fb4c958b8220723c1c045008219520ebc021115e338468d8d050de61b3432e83650856261c64a812d25423d6439f8593276e50941799469070a1f8c28381650fca20840eb87832699346e32e864d0ca214ec29b89871a2a50a4a7e84ad247d341637986ef29fa12b400a4ce1991a00824abc3f71bd522f614d82d0888702540498191011a0e9417c85b321b10d962558957115e0e2c20680212022013c8f5826510a233647378365044e110c14a8f5909fa14041a5845708c2059432e91f90ad21b342f893531e1e1a9c45e49578042103466c812b095621448f5895711a6479c043946d0b1a15043478687031622bc36585b90b7a17bc51f86c699330a141684c978a32404a648d52108b9272e328864d023a14dc1b2921b1f0926c60959080825b3e140968cc8930f0e444e549578822234c4ab841111a6261a253c64d0ca2129c29d89b098df15bc2b685b70bf12e7e1f9887887fb109c1fe49ffa9ae2e8a2abc65d0246104c1fe85572a76048c2099413271d279e32e89bf88223b824d8c22913371a3c8d98688930f1bbc3798649010e36ea4adc56d09fa3e2a4abc6ef0de64dba469c38b097a3f5a443c7171a0a3baa359c6bd17fe319c47444a78c9a194427f82290d1d098e19182628887010402183ec82174a9c4524021915a042c0108b7d170e2dfc457952a8043)) (q (ReplayFast.packedGroup 6 0x52dc10188ad0de22e9c5cc87e71d360cac5788a790dea531c313862f15be2e8441181ad16ca51042b990291efa3dd4a7f89fb11ba0a745148a03208621744558bad159e13d45f941ad915a2e9c5d08823298e2f945cc87e70e3e3a6c578866d09860e144558bad102e06b4501885b0be235e422f84570d0a170c8b34d7985ca0bbc03a8e6914112b7e4269283156e21c4044834507620ed42724331915a2e9c5cc871f0662141c56f8c6b8d221adc6bc4adf866240fc29085170a0e22b45cc8b3f174e1f9c38f86f117062ae453c866d263a18a45b2837115be2e843a790311046345c4ef8ced0c0e181429789f514063dd473590431f7a15f256fc8ad174e0cc428385170a4240fc98e862916ca05bc59f8b991d3621344558bad25f650445138a21092e394c63f8e4928922ca416a90ee8c532e6437b86f5232a062c5048075292a118494e8323175a52d4a564331915a2e6459f8ba71d361bd437886cd0c1a0cc4348928b0d6e2eb44db8a27145228847298d2f1bbe393c7248b290c522d946358adf06c721343d182870f2221bc3ca852b06c62e0c1ab831723563cfc5a98f9b162118a6456952d1d350cc64568b99167e2e9c74d86f10c1a0cc45b288ab175a4bec5138a291442394c6978ddf1c9e39245948c6b109a18a2635c46717321f9c38f8b83157229e45d094ad0ea2208c4af8fe10a224b844c64629915a1bc45c18e9b0d9a54843d182870c521e543c88b110a5621bc7cd862f16a602fc26383f0866322b45d38b990fce3a6c26188ab175a31ac198834f254d0cc64568b990fce3a6c2618bad18d649a44568ba10de22e643f38e9b098631ac198952522010cc641187e718d610ac59f8af1157229e41b6838b0c4e18bc88092a716a61994066819d05aa36a473588dd14064ccc42e9043066149a64568e9b09861bdc37a92692a7531ae38f893f232a0e4c0c982d50ae611643e2846113f628a4635553b94125484a4a82632969380e5228c3b22390886701808f070e21c4110911722ce5252953c6270c5e199478c92a6aa6b131c96393a69a9b53ec6a6552d8986489a970c71f25c2547aa95d4e5211249fa7bec4ff1ef954863d182870c8e1cf43c8551997521c7c5cd45a98b52168c387550d8a721412a7fc7ad009e15aaa7ec0710a424402a7dc73b0e7a023a314c0e50cca18a2a71c4db09c2460a934c5170a721cec3cb8505069649a2a6ec8ab102d50d63fc9346a0ab3a449ed4195a0aa025c2c8819501221f7c7c480eb092a50d2a6bc2592089531625d8edaa9831ccc2ab5199908e164461b9198a413212490454b38e4e56caa57c40507d552a67048da4a83b313caa9941ca94f0e2c7558304a94703c41e154958722005c17793b108ad524620d9278a90f063c4cd546590823bf439c928b2a7250bc04dc4bb013551763988f051d2e1d949c289eaa8b31cec39e808c8ebb1d74018542f8972493aa15cba915e62e6aa0ed32b114d50565cc8bad16522d945a9953d167d504e2da888ca8234f645d6540d8dea1bdc04d540b81d64f825e7c73b179e0062913d28b0d6a1a0491354098e62147c9a5940910e14ece398934b0eca155c438927d276650261c98968899b3c1439e84cc9cdb07fc73647ef974e2e643f78baca7ef0a1c7f453f18666165c4cd807121390e560618394a7df0a1c3ca53e1870a4dcc23e831708b94f1e27f8f4ea71f0fdc0535337871a4cda839d07318dd4dd6313862d0d6a1d6c072873f1b054dc637a86f700314dbe6b9810720de2f348ee53619ca6339a8ccc6f5108e16448cc868f0e7e53129a4c015003200fa762c8231d894b8611b8d86a5af1ccc92c5181901a1d9a5dbc0e50c592866333918101e2107ca9a8667083e2edc018887892cf1c746be860706ee56cc083827107f24acc1eb887d159e259c3558ced14314ace5138cbf1a5e47ec7cd52b18cc632a2281c6810eb61884437873f0196023a07ac62f288203d4281956aa54f311422d514b908a452a950c28908224b9a948cf0509fe3c5a754cea914d546e62c990eaa3171f943b293a8a15f21143f15079808a010c04789690f2a1ce442a41958d1e1a1c0db81949eb722b407d4e15883e290a6c7cb81218a33ba146c73d0722005c9d8884d0519191e426808f0a723d3a223c4c3249d03ee096844701f61cec39e87390c8e06440f882ac82b31cc429f865d12b6194c43c8159009d191e096879f025a03ec39c873d0e7621bc2238e150dde41e4022864725ae064c6c788789c2b04b407d87390e7a1cec43784471ec23d6c0c990af243e22bc2678c811c2941e683c808923721e5283cd079251a1e54047834b127d41e694d834f127e023a156c093011a0e4c90f40fb825a1e7c223929103e2064483c87430de604b407d8d2307263c247ad40fb888e4a4437981f1032241e43a1812d115e2f640f786cd231602341c980cb055a543483480cd037e11842c58c2701f614243ed95bb0d2235242dc882124e214ac9508beb16f233bc5c352a196ee33bc5c24beb97d6224a8c5d0790b26111c948812d03e222bc2848c8128c21f6c410869103222f6437980930d9a14e43c985050a0e16f4951942123163e9c38692a1170e2d0c5ab90b916294a864498a35146626bc65f8dc7277a38445be5079888e4a440f8812d20f2024c04a885507221e7c1465079825a) (ReplayFast.packedGroup 6 0x2eb45a98b1107ee1fe405343dd898e4be21d8c6270cca18bc78c91010762023a184c0f50e722104a0682a106110ed659f8b65175a2d4c9c78b10876301bc6139444861303d442087390c4e18bc60394410186164c0478225156d0a8607a88ad035b359c74d40f5915a03d40d682a1174e0ec428385250a420c245cc8dd5154e2e843f38bad10461e2c6cf869113be121434343b1915a06b45d382a101ea183433683b11742208c544941d17321a4435b87e7175a18a42f988c887630a8445680f517ca06b45d388ab175a25f49d4942f17321c7c1d886910d6a38ec47e8a291042212c4fd93db0f7e15cc4bd43b1915a52dc4558bad0d12531c995862f1daa4a0c453887110420ed41d8935509ca280c6d44309861254dc1c1945110e21a1c35c8788861314942908aa7285e205c01894a10a2e133435c861f0e0240a434194511d2e0c2422388a7251e4f2c2b783dd05720a4a380c68f185a063ca2c8701011930b634790eb27ca39d400d928f26d20a4a266c6871ed23a5c26692b509a62f461c483bc954f528435b86890d0e4cc46bc4789aa6e50bc425873b0f12266c9f883f103d24f924bec97d1513003c5f2943f283a4a2c35a82590aae1db439a9151295125f6110879b0e6250fca868e4b12d125ee347818f28b2543443883871b4923f6a178be5114e12ec26984cf179e3d346d28aa715110a860d688ad0542141c2928ba717321c7c3f388ab29364bea150c1ad01ea22b415081f90d221ae494586b50d6e10dc00785570e361cdc39a8da5015a2e8453c8af1174e2cfc5d68b6525f6208c3f48467144e28a45158e351bbe27ec4ec82dd05be1efc2b9868f02de03049ec862d0cae2e0c85a8d731c2511f612a82ca886f1e6c3988556854306b4456860d0cda0a8434886b727522e9c5cc8b3f175a2d9497d8467145227ec21b8ba110463dd476285c70c5110de4568b99167e2e9c15086b7035a4bec5138e531c922ca451489fb0e3e4ea407a876f285e10dca9b808b1042212c3df93db0ae6132419986a0886f22b407a8e8517062e6459f8ba705421adc0d692fb144e394c7248b290f46288463f8a2913f6393c6f1871f16ca2eb49d4928b05fe2d4ca8f86070c0a11f40b7868f088e15cc81485670f8a199421b8c5d162111f65b28b3f174e2bc455c8a7927b2512424b849909360b7c45388bb1042254c47583610be62182223c5e309fe266a184c01f0b2e55b42f1937c854303d40fc4219884230b20fcd4c311f906b607a88ad088e06b4292897d185e2f941508ce104321a1c2b98ba725022e845d68b530fd207e44f542198a4a0e1494586b504b211f410c897b17a24dcca4a80190c42360a150c6b718ce47ba0d6c8ad174e2e643f38af114f2111c1c28ec9072e10ac07a860d0cda22ac5d682a11742208c9aa8a0310ba216c82185f30c521a4435686870ae606b4184847092f7130ca8e444781ea22b44bd8525088e1a4494586b7185e33845d38bad17422d4c3f48e3b0e4a208c5138a291bbe27ec9ce87bf165215cc3d4868f0aae064c9404ce1985e1494a9b838b098221c476c885329f235aa635c0191b052f462928ce124362f42617c5250f364eca4bdc0f5115a18343368ba717321c7c3f388ab175a0a845d0882326aa280c42d85f30c521a443438689182a15cc0c58c3113f2394c7dc91008c531c7c71d878b145227ec7018c30888f1a2460a818b22010a864568bad088e3a3c410884b27b60644344868f0d2215cc71d8c2f18610866262819120d106b63df8c2f275903d645686f1035a14945d3821916ca03d4a5b8b1105424a2c35a82590c524f749404629970639642ab8b530f521e6c1bb810716522e849ce827107f2446a150c52517ca22b45d3862f298e22aca209281175a08842b98e5913d61fa45d08b5303f31ea47ba8b2913f2377c9ce40f5915a2e9c10c8b651d360cac55c8a79035a1b3459f837101ea1a4494586b705fe2eb497d8467144e25746ef82a1162225ec0fc8a96854314943328e2f0c5a2e8406680e510460e7c1d692810aae1ea49c682a1165103d64568ba70a4a1bd431794410ae603d400e85970b6a22ac47d8bad25f62e84198c7e9145227ec7ba40f58dea22ac07a4219915a3a6c0d68525043231ac1c294c70c5108664568e9b0986489c4568e9b09862e9c0d68525218618bc10c86651e320b5419883931b9e32445d084610e4a208c4558e3517590cc686186650a4a18bc78c868d115a3a6c261821905de282427f88ab066131ae34086b525160e149f0940b08fa32443108c458dee1bd49b880171b0518a66b5887081eb149431790c30cca3c64346910129fa03d403793850b2e31cc3b5801f0f52096a198c52504320d0c17782e50c5e430c3328f19220253f4622808f037250842728ef10f5210a2110c79b28b9086649f92a6835b22b45d38b990e3e06b42838c6b035a40fc29085170a0e0cc44568ba71d361bdc37a86f10d9a54a498e8b110c522d94a5093d70a96156c6bc8219044136a61ac947e84332eb45cc871f17062bc455c8a79109a4df43ca953504ca0a1c5a98b29020e0fe46be82192566361c62d4d79a9ca3acc40d8e752a5506b619888ad1d360cac5cc8ba7157229e436694b7162206b4348928b0d6e0bfc5d689b714562764387871303f307e456fc1f71f4906b637b833117ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e0c6ae8cbf03f10a363788b8301ea22ac37886f70dea1b3414682e715722bc45d38d9b175a1fa4353887d144e28ac72989af1a5e27646dc85a90e1e1c4c2f981a50542111c00d80ad06c62ca42668b990e62301478b44cd8a1a29bc6e84363909a12e41b3828706c6508a223c84d1a9a191a150caf1157229e43b787a30f362ca45cc8dd10a1a08ec5378d65015e265c299828a851b03d4455884d0de212e437b86f50d9a0b9c5d38d9b175a1fa4353887d144e28ac72989af1a5e27646dc85a90e2603340d282a1051a191c1c981931bb2032a150c50715e22ae43d1879b16522e647248dd10a1a2cfc1178a6f054252d4056914285432b6c1c28bd903260a82173c0f516e90a86a7d808f0f2e14141a5868508bd0a2e2fd863c845b1cc43cd8f170a724c3a0fcc8230bf61c94731852d0a5e2bc453c89b913da414c5f880fd04ca307445a8b52835b1e8c9f74195888e1a3a0c7c4c5114d057e1a58456824f131c145838d07e103d607a815f0a4a14840d681f905ce08b41c480eb1156140c00782a10c52065404a818f0d124e24065861f024e41cc266804e832b00544c98847032a4a2a314c0f503f24822150c629103d08b60af81ad03f208b407a8517054222b489293da845b03d428b852111560a8429280931ace21240479445070e207c1938325222e0f04312868883f306b40af85210a4a03d437886f50dee07e400d838901d600544249535045a45dc7c080cb0d0a062403a8faf0c530c9c1928e08845b4a2c33f83091f5d07e64568e9b01ea057c28b81ad1eba023a0d6c8ad02be07e417385070a4a22ac07a81ad045a140e6b3850285cf03d4a328efd0e7221045ee924b011247e42a6879683f303d437a81ad0dee00546b3815f0a4a141c45688ab045a1bd437b801510921ce4603875b018618ac2a5855b0f1d06b607a81ad03f20a868cc83ee83f322b40af8525035a07e428380f511560a84748822d97322eb43fc822c854322b40af81ad0a2e03d45049209002d07e628b80f528ca3bf439c884117ba492c8fc854d0f6d06b645680f502be141c292851703f222ac0d686f70dea3a6c424808f288a1f94116cb3f16ca2e645d68ba1283641920fcc6f70dea1ce442087b7281a2a7c2a68d4c82bf03d445682a103f24a2c35a86b728ca057ca5b822d003a0e24075862d0cae0b9c00794c1061213343148847032918a62fc854929fd133607583b187124da2184d15124fd0b9e6b39199247d08b60af82a101ea08b432b93b729e908b60af94b701ea0a840fc94650d6e1ad49458691115a0b9c00783ef298217e418493db0762208426685670c4208b2266c52b17322eb45d082bd8ff21c746b1422da98228fc2b594ff011a094c3a0838705d60efc15e822c890b2e6c6878ba287634a2c35c9501011a15243a08387049a0bac2b38bf91add0c2604991b90a921214a7f42e78d6e03d44568d6705cd0afe6fd8d0c82bf0a840fc830901ea519435b928b02be140c00794c1057e491432b955f0ca10afe07a82a103f251940af801d07621adc1848503001e0afc2668700857f188478c868f0b2240a415f44cd915a03d415081f928ca057c1d886b70612140c05686911042211c3148015038e063c34787d304ce29e45788b3f175a2e845c18b11281e2d4c296852f144e0fdc0838bcd09991c0645680f5054207e4a32815f07621adc1848503015a1ae434895371d3e1c040e38a7915e22cfc5b28b99175a2e845c18b11281e2d4c233871d0ff2289c5148a2107ee23e41978de31a5e412c302823726dd1c0607a8503003622b40998cc7019605bc4538497167e2d945cc94351759140e8cc8e9100290ec63328bb682bf03d415081f928ca4a2c1d8800f298207e435a80f50542057c1d883ef0bf222b4a3283090d6e4a2c17f869127b6140c41086290a5628fca7f808d053a302453c8af1167e2d945cc8bad17422c44a078b5308ce1c743fc8a2714520fdc3c588c91d8e0cbc4ae89790b462fca314cb99175a2e84a07871d1841140e45682a106120ec407a83ef28de4f6a266cde323b90ec645680f5054207e418486b705cf466482a415f854207e418480f528ca1adc35a88ad0cca18b41d8800f25ae0fbc2fc815f1fe60b9a1f7c0950b2243aa0afc00f0bf245fc2b3814f009a057c2a4801f24920a541f79414876303d48cc8e871d2231aa184d20901e90b9e00786650c5a159c2b880e5029e46e4328854883f30a8407a91a30d0e162c0fc94c705ce449462742e781ea12c4a7041f9854207e215fc5490acd0a8607a82a1061219fc15f928b0d721ccca9f90a7208a2124abd42bf86120ec445686f506121ad42fc867f25161bdc37880f5215a3a6c42482e728ce1d6c8a8886f0e72466ca7f83dd1f0213342b384b9057d133642485030e821d6a1d8c6b501ea199431680e5188a21243ad874126e90c2615086f101ea0c241d8952917ca531c31794410b26162c8148f7d00ea535c37b86f501ea22b4a7f8485010e005c9a49516890b023c1738741070e434a1eec28523a50ec645683b11d350ed63d492ac876303d442482a10c5e51042c980cd0c4e199445688ab0dee1bd41d8873310e2030c0479445120e1f941da43b181ea21243788309054218bca208f7d2052164c06686270cca22b445586f70dea53fc1d880c3017e0f7459f8b651732) (q (ReplayFast.packedGroup 6 0x21ac1bd83790c820b9c6b94503844a21bc7588791108a1f2c28480168673180c19c44cd96ca029c59f43d5aa964b6a0a7c14f0c9d073683d82e7170d072e0e681cb07a9110e398879d1e2d0fbe38f8daf175d0cc612c8766851b2124ab242218f3a4172085c2d51cd503d63f487f1099a3d9a062ca0310c902be3ff8c5e81370ddc38f9172810722b414680af01ea020c5ba809b16ca22ac5d686a7018a0cc49ed810b18fa25fc984812b0242164c5048b5316220ddc1f7943f04410fbe04180af01ea22ac062828d01360cc49ed810b18fa07b482481e70d1225fc2c586cb0382070c0958efd17422d945a9837702422c442c9930914122dd45d686a71732408ca7f871d0ff253bc3c59173167e184c23383a787ee0e7a198c0f51e0e211c2c88ccb17ba0fbc0c48c810d964f7c92d410b81ea2dd44558bad0d4e026c5b28083051a02bc9ed810b0256132402b8b3f08ce0dc43c08b1101b614dc1cf930307e60faa085c28d27b62d4c19884430a5603d45ba88ab175a1a9c04194c51042042a198c09b16ca0ddc14693db018a03d45ba88ab175a1a9c04180af0f021ccc5888537261e088659f846707ee036c1cf410b97420af45cc40c581ea2dd44558bad0136020c5d3822112fe15cc0628ba106623572062c10b0106026c11080af1e5a3b6c14684b7018a4df498540c581ea2dd44558bad174e02bc041810b013608844bf8583012a357451589d9145227ec51389af1ca61fa47968edb096e15cc3268c7d092e17143538b6515e22ae453c8b990e3e2bcc936865f0f8a20a405680c516220b7c16d86890d96067484181f70e321c4c2fa81d51ba22fa49a384cd04810886041853b0217020c057828d27b6042c76d882101ea2dd4455809b074e25fc4298573174e2eb46ae8a2913f630c41108b98874f020c057828d27b6042c76d844310a5026e07a8b75051a02bc28192bd104222ac5d683a7174e026c4258ba11aba1fa43928a271452377c4fd87c105aa529c132938c813702bc146850311560e9c04d4503851a02bc45587b70a0641523dbc8ab010602bc747809b012a179c2f5868f032649b204dc0af1d1e0a3404d478d8322266a3c4c5070c391e1e640946125b51e0609091108def0f143c044438a7e020a085c1ed03d2065463e409b90a6020c057828d14a6042c76d80f5013606444cd8689003e3204221410b898a4ec400c87828137420461c8c7c810703d4041810b017a210439c809b0b2254e43f185d90a7a1e5a04dc083021602bc07a80bd0e720a3404d46f1819a1dd2323c4f5297a456a04dcefd1082026a1b2c82f0c8d07e61118292831f09c4159410b81060a3405780f5021641544238591186e2f6c3478c810316064c03a86f11411042e0fc93db06ca1314085818e8de31cfc99643a7878a130478383a71b95140e4238e8e83f3211c0fc410b83221d0c085808d0faa24fa085c10b184907e62c88bdb29b2222417687de810703d414680af11562dd45c18ba7175a1a9c04180bd16ca1dbc6cd8d5d0a0e289c72981f92a6e212c9ed8503167e56045888ea7081621bc1c692f10f0e022c1448e4920262e620fccbad17062e9c3f48b5306ee45f438d871f17321e6c3b2945d0aae32543434083915603d433684b10de22e845d68ba717062dd46cd81f90fd235740418a2913f60cbc37b46f1915602bc2588bad174e2e0c07a8b750bf61a9c55c8a79051a229c6cd882110961fa46ae93db0de2289c0e3819116a626bc5ec8b3f06de357cad690a522fa415c396871f17de247c0fd8a0a8eb73cfc10d829a8a0754dc42584b701ea140a378c3c50de2372a281c40107064b6428183e90cd6013c3c3878d18dd1bc625b838b03221bc490f828f1d55118e5f788bb1aca245416d84630e0305fc21f46f78fd230f237ac73d14d51bc60c884c508b11a1618b82f88837095c20d83ba8cff062c633464784ee472a281c3830a0518a61448fe88a07047ca5744c38fda0d7c42e43638e7a0a0c758428d81ea0d8c146812c86c7024c04b80af01ea0d8c5c18b7511562eb425c924f114e2e844248e43069e2e9c6ae87e9145227ec7ba85730986529c8bd90ea898712e44538849174e1fa49278ba101ea2dd46ae8a2913f63dd42b98821144e377c39284c318d225fa261c0931042025c52984c2888f007422344c38eee14ac93644478a6e49b21b1c32b01ea19b431988ab051a2e8405e8d67098607e65d68ba716ea2bc455c863303f2366c6ae87e90dae1b6c51483cf13f626a488e8f7485cf1b6c88c428d815e50ba145d02925a902be07a86cd0de21bd437b80af2b724dc49698087002a005c01f85fb008a0a340968ad313ba22ac7e393ab1c7634dc515850713b21e7c145428d815e3a6a145d0190ad502be45680ae845b00e472e41398e721e848a540af851a359c37880f5017a03d414688ab0de221246b3832b0d9a1ce455c8af117062dd45d686a7045a0f14845852b05ce289c51589af1a5e27646dc828b0e1e1c4c05781cb027217cc72e42e7a3be503a116c0f516ea1a9c3788b830bf62ae419586cd16a608b44dc89d320a637243878713021e17cc57d81a7034a4aa2116cd6716ca2d4c1bb86f101ea2dd45c185fb0dee1bd465f8747281e08b45cc42a190124d74acc428d915a12e437886cd01ea0a345d080bd115607e65d38bad16ea) (ReplayFast.packedGroup 6 0x4742a481530842013409a83b1003e14dc2b485f10aa201c403985f70b5e065c840850506ce1cfc5ec93a905f6053479a84e508c20ee41648265175a266c51389799bbe247e5d08bf1174d0536437871b029a4c341de822f057611841ab882119ca33b465f875113362e6a2a8c1530842154479a82010865154621080ed029a0cca1d8d4010082092413f90810a7615a42fb92b5077504d608c8121024604742db81530842013409a814d04020ec484084330a2a0104124827e8763025c1d8801f0a2a0a6ca8b807487635004943413582320f9c2a687ab0246048408e81530842013479a80ed06661454a14824904fe420445886f924d904661f381530842013408c811b070604d41d880ed029a1544245878326ce50a412982c300ea139428a92e30a6a288a2a8c3b1029a03b408c8383026a046c2db83e70f5615243d4815301fa108402693e712f212dc2f891e728da520419985150a6a15a21d8c119070604d42db83e70f5615240a980fd0842154479a413582a603c431693690b7a54a208cc1530232478c07881ff0c5a54a409a85bd076104662db83e70f5615240a980fd0842013408c91830aa307d45ba8b8f1706233c3678e310131152604189c882330f9c3d587a9264e16dc0a98421009a0254049811903da07fc0f78f35019a03b41998073123e14ac2a685512336152427f801f12fe170400f8b7514160e9466d86c294171a4400786c31216185c4d588ab19063ecc92e89dd9eee2eba4bfc1ed066601cc049932728ea170c3f2897f102e2f6417b87e3104227744be8b7493bb26ac4d78c4d144e3734242497f8fca122c4558bdf09ca3ecc6ea835905864d145d3836d16ea242c4a68e931406559c42e491f83da0ccc3d580fd123e50a428a897e923f07b419987ab0f5203f448f897f8ad217c481485b928ea25e24bec90b12fa185a4bccb75171e2e0c04c8e27232d247e3c1801f01fa35546a49475123e11844ee491f84920e1c9a2490b8bfa17ec5bd478384920e1c245934487cf16dc0a98421009a1e0c04a8121023e07fcac491e307ce007c7c843e782a610843c181ff1e6a03b406691e3024216dc08f804d2b1202548bf81e703da03f4a1483e722ca15b411783b704a60ee4295919b09fe01d42dc85bb28ea1164abe888d1baa282c4568fb302ea059449f85fb19de4f0ca3c47838b6e054c210804d12fe3cd44bc8783210214ec29a891f0036046c14d84e305a11e0e0a989790b6e108402683671e7e0b4412482851216047429b864b0f0525fe2db81530842013407880e301da05344bf942907ce15b429a8537210204d41b38c9892ff007c124911f1a76005c48f853b1f150f9ea148515256a01d41b483e68b6f054c210804d0f464c5454f85b7210214f44bc856f0ada03c407194290bc214644ad8d09079604d22dbc7a30842013498a8153023207b40ff808d1e6a14e4076856f0ada16dc199d2b502af50cc03a41538842013419987a3262a054c04a815715124ad20a9c04d08420ccc3d18a9f12fe054c32f8669210214f452892b5147e0f0c15b879310de4da251fc7a31a9e28fc09a4a5186661e8c0268a5114dd2a7e143836705a12a2608c808d258a14e498c415782a60ccc3d18421009a4c540ab83c312f6420408c81ed011a4b142728539056e1e4a537c53d14a717dc2b54a5182a60ccc4bf87a30842013498a86690a2a010451fc3891a8a22c24c9ca3f181525fe19987a302a610844c9897f078528fe2918c8e932719a432f866513261184245808301fa27765d6899b144e34bc5c780991705264e19987a313b6054c210804d262a055c32f897b13260adc27284bb13b9264e947908102320234962914886670ccc210866902a6197c0268529132622ac1e1822f010603f4505cbad171e2e845cc8b8319ce3a2c04c49dd97a204d24c9c3330106013421081530a52199433484610916264c1178ba116ea2e3c5d68b9919ce2f0c8974993809a10840a9865f2772264c1c483be93373c2c4404993826a264c1c383be9327024c14d911492ff137c79f4333809a10840a985290cd20ccc1e1848b27cd14a6ab487a92b110cce210866902a6197c4c9825712fe4f9c95a8d45264a0e2409a81ed1cda0b0c1998528932721bc9868d4504ae4f9a4bfc2570cd24f9c124897f0082197c0a9804d09164c9409a81ed1cda0b0c199931892ff095c0a9866908420e246a293e692fb3c2c3498b908a53197c993825304ae19a40a981570cca108402692b500ea25ec0e28691051625f42b585070a52007409a809503da215c4588d7b19b6222495d497d8cbe17e404a897d076204d24bec38326d10f9e4bd82d109ca0f9c14d497b812e024c1b382d1011213924bcc421009a3cd42b7856d040216dc219d2b5260e01d2199c421009a0ccc08e853b0a6e04840208d3d21010cce210804d06660b4479f821b0866242c753811b050a420429a891e92170a6c04b8093121510ce1c483830536024c09a433381fa0d9c26f84e329de10cc8f1897907120e0c1c28f51008a13fc29a833310ae3ecc7c48ba7175e2dd45d08771170525e62108d4529224f9a49fc75f170d247e020813504920a04167490b8a92007409a48fd823207fc3ba48b58e62242a429c0b303522f9a3e9c0f314a11ede2fe8b928c27108c6e0812c87c31eac20e83e08b8b))) (q (q (ReplayFast.packedGroup 6 0x57429c8a0882c31454504415d8086108402687a3262a02243348a090112013402187a30cca323c14581538e76543209ac0430f461532021c27f0112197c3328669023210840268043091604d43d4855b0ac2154c0a9843300ea038c0ae82532a2e1e0c199946b29e1054e245842102a63514a7783891cae0f9c2d9941282a71524245842101c605743c18e5702a60d9c2728355069a12e47d983290e7e49ba0a9c0e30f06395c0ae8549091610840a9829b02c222ac37e82c312ea0b240cc84d703e50b0e2a488ab1f66025442b807305861394257832917be162495d4329974e2e845cc91a5175d058607187831cae0574039848b084200640cb858107ce0584161832909c90f9e43785048653125c0718e570032033424583b711561bf47d984cb0bde1c344398821121643a434886171356320c44d8bae82a74d9c15d8c9c826b010c13f80890cca1084026815306d20d9c03a832901c61e0c72b81351ba621c41c183b722c90ca62458119084201346a2877529de0e240ff85011cad054e021848b04fe022432f86650cd20464210804d05a23cfc117825704a6092403a8153264a35143ba814d10de0e240ff8455011e0d4c1a58f61263214ac93783e71f660ca485b87e507de2e9a194cfb3111a16cc3f18ba7216e1f9c1f7415384fe3cfc12980750492108402682d10086122c04480e302ba42ac4bd81530a0104d624581348087108402180cd06520e2422183bc865304642108043019a1dd40fa804d0a52022433286690cbe0ca42a484dc8ab32ddc5c28b910d2634d226ecb75171e2eb45cc8b830ff2233c36790df121d0ca608c8421008603343ba81ff04fe10cc02680890cd20ca412484dd05a20d9c50485018a2a006429a8a5289bb022433481190842010c066877503fe0ca415b88b108ab022432f811900ae053404b835306a20ec445344438086033408c842109c21dd2194c11908421dd41e184dd1e7d010e08c8421009a0ca40fa816301c6110c12b87a92b12447c1678383259a010a221c0890cd24f9c044865f0cca19a40418bad16ea2e3c5cc87f912fa244c48743298112197c332866906520ee604188b082a70adc0a9829a84ff046421080ed04021dd20a9c4b51cd90536210804d0eb60b42044c119084201340b48219019a03c407181f503fe05340a9850104fe16bc04484430772020c010854918dd110e0448501023208640ff804d084205a407887a308862a7c00c8f8a87730ee4637408982320134210816901c6054c10c81ff0a0209fc2d7814d03ea03c40668559008a14e427f85b701120ee63d583288113046410c804d084205a4071855901e205340a9850103fe09fc2d780450a7213fc2db914f00322b1c1b3852b03ea03348bf916505a256242f8825307720edc0448e43069601d422a85bb0fbe0ca46ea88ad1f6624fc0ba81650bf60f8c6c7888727862da22dbc08300421524343904122fd16be32785371a2914060a98119257e16bc0a9804d084204640b480f10ab2140404180210a9216dc1b480750bee160ca0285708b6f16bc08c804d084205a4078808300421524071855905a23cfc10d804304ae094c29a895b263201d22d7c559009a1e8c29e856f0bee01d42a6c25306d23cfa280c097023208640ff8421009a14043d589bf29c6138c9b288bc8a03053408c821903ea0134210816901e20334194cb75171e2e0c467897d0d9e32f20a9c14d02320134210816901e2054c7d485e90bbe1ea43d187ab0a9215a42838ba116ea2eb45cc88cf11b5054e08c821903fe0134210816901c60ec413f94cd023208640ff815284ff092413f801682a7194c1d8414d823208640ff804d084205a407180f10ab2122c3c18e57065213f40a9807504a60da479f87610f461eac0a68549227113f629b853507631bfc041870486530134210811902d2038c07885590f06395c10c81ff065214e429a8019158e0ec41f3c083004249ac4e4825322c90ec608c804d084205a407180f10ab21e0c72b850115c60134210811902d2038c07885590f06395c29b821903fe14d400c8367091622bc29c850109fe14ac9a282c906da0d4c1a587e3174e2dd44858fd917410ca60268421023205a407180f10ab21e0c72b848b0c9e054c03a82532a2e4d14815886f06d24e0c79f87a305360d2c0078329009a0a6c1a9834b012e49bcadb8dff1e7e1ea43d58b75119e35ea0a9c5150ad204d62fb95b70b72223208cc15302324c4c08e81230242156409a8783008214dc93681530b6e0f9c3d5854902324c4c2ac8135023a1e0c020853711560484091804d0e06053604b85df053615a4a8b851500e904d609a83b10232048408e85b707ce1eac2a481530ab2065c0918421009a13f42a6836706a20b24a8b824900ea010428a85890a6e0534282454da102132c29d8475070a117417682f500ea010428a8a2289fb12e4840853b0b5d0ec609a815307ce1eac2db81190f52048408e8421009a205c27e8041076209242a6827f21024f9c2d7c6f90c9913f60a985590232048c2db83e70f561524026801f0a6e053427e85690a2a4ad403a82532a2e501c14d4559884203b42a8c2011e6913f62ac85050b5e176c2cc414d823214dc09081230b6e0f9c3d5854902a6013427e84470ad2177c84084b90e0504d61f387ab0b6e04643d493130242) (ReplayFast.packedGroup 6 0x122495a915108ea16d4a4b87a1099e4b6423a8461082a21e4456865d12d127765ce86d3171125a61a685b71f6625a45898bb1170a2d547cc91f71b9125a62db887f144e28846978c831b8a2774295878f104225a45f5953293bb18ec7ce924692d32e1c5f58b848f674514536479785e62f3a2b3c4af08ad0fbe421884506b50aee3c782bb0f2d0ade257835a811f010c04741fd8f223ac442a408f8f4622ac2458415011e07f47a682b710de0e0c1c4859925de464c04a92431ce10ade24584151e9a222445588af012235141dd88711b9e0334ab083250e763ca4a67942928824bac84b86cd13ba28d44d783ef171e43dc5ba41fd8e7221c45ef888903fa06e407380cd0e72452c457848b012210543f28387070a0edc72b92ef2a8219ac3c788210f96141428382b709ca0d642b38a0510b9159e4d783ef0c3a2dd215bc1f11d3107f639c914b17be122c20a83c3077a53bc1c283891cae4bbc335879303fa0adc613408f911222ac457848b082a023c39c8bdf2296159c1de94ef264a0e141c48e570cd607f40e281851871159e457808f1156222420a8567070a0e0c1db9541187119ae39c835b252242ca2b3cc07011f023c455848b012210542b3866b0e6249e2335cc8f0a3216622b3ceb30f66206a047c8ab0b7e16d4407808f0ace21bc7b585988acf023c40783630b7616fc0388091115e19ac455848b082a35141dd956101ee3ca405f92eb187a0b042b8408f812222bc40785bb0b6a16fc33588ab1112122c20a808f0ace14e42cc8d45077655841248f290d1a30e22ccc86f070e0e2477f4091882a024414385bf0b6a1704a63859909160eec12481530119166604882870b7e323c60388168aa710543d0958a811f4b8c96c408d811a023a143c4151f3e4ad42a940918f4630ac1c4838710de25a420a8517191e0a1c40d832501210a1e4378c2e8123206c1b482cb050e14e4a86878f1e0a21540418598811f0244047835a987b02549f4820309c930e65d78b11171e2d4c5b28b830dc6180c7728f64985730ac1c380eb0e7225a428b85392a1a30de3e5878e985f16d4a864c2b985649ec616c41524ea302c40f4c2b882a49d403182c71a8a53bc1c48f8d1cad309e0e281e909c930960c2868c981b193c5c38e39181a54ca610cb750d3a2e3a60ec6e3172130165d68beb175d2fc637c86fb0a7e06b41ad4be9862a0daa5f3c40520212f9600e92f697bb086c1494bdb8bfa45ca5e8c0d7128e295a5e6c5d90fc52eee4928a208b4b020c5dd87dd0fb6169403992549777020c405880d24aa16943f14181a516060219fc893067e225a5dbc7a100092b8e3d48c72899313241ad4adb8b7e189a55bc4070779284e313862b0b7e213a508c73510e1273e1c28481254a45d24e2c6590a7e1e7c74289a79f5231ba4d2cc83124a44824c5c7f9121d262626989748e5f16a430a435b802a4f6a186c4ab22c20fc2054c8090e661cba043c79d0e621e4a022d063007f2bec38940358d2617f41ad40199b1a1df200bca570dc6400a00ac8ad002e005400c92e5007e02a44158015002e006401f8035015100fe3cf9078806b2adc96992e50db21dbc4498a351ca600fc6ef8034807f2adc969801700320054022803f10ce17ec3018a13134a198c63787a5138a4cbc6f895a2806b2adc9698e3d0db2005c00a8019131626248408087112634c451a8a33135e34bc31f80350ef230745088c6122063f7c4a689a706da12ac1f84035956e4b4c00b8019002a011401f8989006a4204043871d0e520c343d28c6f0cd2198c4e78a131b9237d45088c6122052ade32e8019002a005c7c24aa78c5a16f474e4a8996f21a9c5d84a6f870649e2529c64b03de3c5a528c3830832471c636828f0ec128fe8a68892944714fc6f68f6f0bc2464a505c7311fea2826933879293932eec2a282890f3a1cc4758862922f625a41c68eb51f2626c24dfc5bd07824fb431286c492ff185c5bc495b88223b5a41bc579106e1efa489c51f0c5e45443b5490b95c2020c57c48fd801202c433d8fc30ba215fa46dc6d90d9e2d5c0418b4a919f3a7431685270d9122f682590e2913701bc364488788c22faa439cbb10da62e423fdc73d28b253ec048928c8f073e5c5d8476194d602fc754475ba56e1a2434686490bca09fa382d34116a91bfe36c8d328c9f41ec04185b78b6e242c5b543d99f623a341ec45b792163b2a2d7cbb129d6224a2d0c87d110216840d192928b2f1b4c5a545818d22454a2b0c6d31715154e99f807488532c541fb836f078a0e5c4ae8e53165a10a411e8deb07562de406688af17621fe470289cc8a9b1fec8e0452984b201d228ac2891265140611783ae89bb08f43fc904a899722bc5d844558d323fb2221c4e90a610906625885d23aa0c1c14f824087df233c5ba434d9e162e443498b7686671cb44a643298e721e8495042c39e0a165a13fc1ef076106661e7899d0bf6414c31d8e5d001214ca0b0d5b12b5d04663988d09177612d46154089809a108454f804309ae13641688f3f010e078c0f684bb0cd219940b188b1023209843988135011242ac0aec5390a3215aa09ac07518ce3b0208cc06f04aa03e493280c3195a15aa044c42101c223f2021c1190842010c071877509c2108402180e317a1010e13f813500ea010c210804d0f464c54044866902c2)) (q (ReplayFast.packedGroup 6 0x22bc26b80c910de3aec1a440c981ee02fc096808301f622bc06483499962026a064c7a1071e4a8204dc77f01360324a8c8b671626158c5aa40c981925422161c01d012a521a07bc083025a03dc161801f17721e849778e9921961e4c1448e70858722bc04180f7025a2ee405f87a101f614e416140c99d3e032404d42c3a7521e4c7a7828910423a7c3bf809b145e0324a8c8b7716ce4e845a040c9a7522e5c38f80c90586119c8be8b3485872c0c598947926fe0e7207bc12d17721e84041808d06c60a0c619879110aa0d242118f62817f04b43d0808322ba107405f8bb901ee490c8c985550a724c5404640f7817e03dc2ae868e81ef04b43d08083058610bc03880f70aa5157605f812d0f42020cab08553085e020c09680bf2ac2154c5dc88af204654322a9c5990ff60232217c0830b0e0b0a05fc38900363ad409688af2752107404180fb0aba3a8405f92d1085e2de45d58b69173a2d5c5d8871f06ee32c48be8b86885f04b475a801b0712157475080bf25a2154c117808301f622bc2c1842f16c62d7c5b394790e3e365a2c1c41d115e2d543828b51169a20946588b4911b61c2a217c12d1d6a006c1c4855d1d4202fc96880cd0aa608bc05688af275210743b7808301f619b465885831ca626bc69785ef085e54645898563a6be158a217ca3311ba32fc24e93a9172e21f4a49948f0e3e20948938cdd085e1d5416f85fb00562bbc582906f1c0517be24e8bd5203e3e8c8628db91701160e5138a351eee2f549af8d811f4515764578083025a107407d8461099e4b64658809ba75215745d58b69173a193c5ab8bb11512026a2aec55d1eee28d45198d2f197e37149d6951916262d542b1d4031afa2e122aed35f0db22d245c08b5b292620946a945539d6a04b48ae87a1115e205c9d4841d010603ec9b1919f077e118496880cd2ac206fc03a85531fae133c27085550ac632c42ae8d911d821b349af81f306b6160c2e185ef0d2220849e786d9169212745ad4ec1902e3b047bb8573146a28cc51c85c3197e276434893ad0e262ddc5898d03170936465bc8b871b222ec2760cf77146632fc46e93ad285620945d44eb5883a01cc1298eb507124ad49b14eb580de01cc07b84329d5321bc73ac3871ce93a6e7d3812c9c4f10446e04bb98e761cf404647fb883a2ee2161ce27278e1fec1614e998a8a3d3a713c5e710aa55b404994fb25211c5e38b8e271b913a4e22e8c9105f12eee5dd86769cfb39f458a4e91800a2c0a423c84710920d6a747c36f00692c3e5878b7297af2f5c5bc4e8bab4a17f47684b3d883a32c2587cb0f171a569459e4b3b961a2e2c9808b3a9cef0a0c4994e719cee215404a8e709d0f2d745ac8b032b4a2cc273bd29f253539d61c1838925de2822734c5792531052648681489cbb0fac1f48f5700360a5272bc35b023e12d47e84e358da62db2718cb8b0bfa2dc2712cb890bfa2dba704cb210bfa2c72702cb870c062e4a6ffc9e316f12ece4dc83388197032c046412596d20dc45a14041824a0102529cc031abd1ede3db8b7893073f145c446e98cba1e7c29f8bb30bda294a240c385090244c422e80c10366273a2e8c5d105c225244c180850dd253526faccbf1296220433b846102de116a6f8c51f0ed537b629b8deb8cbe2ef24dfc38b06d60d0c22b42a190121ccc6b882a1137d37664128e24941328243c74d4d870e35326e9c3f91bcd2b7e3898adf0e1d372e0278c6e9b5f2cd47dd86d901062d0a6d4c10707f237244b691069b4b3d7c6cc4d9f9bc237a26c7c507231531be4d3864c8bc319743d28ded0a7e10b42f08c6e9b1b455c33b44d58a3a01d208dc11b09a9360e39b825a9af70e1c6bcc389011935be0768405077926fe4df888c81cf039c0464d6baac20ef26b3c3fb0292051c0fb94569ac717b41d84d4f8a520eea6a6c3850712497427d808c87fb1e841fe4393872602326a4c5e903de0d6a69ec66325ad34eea0490129a6b09941388b570826048c1f690770a6e2ef2606cc0d168534ce41694e710b5345638e872304f5142e45b850b17e934261c2845c99cb1f742f387e0940f210c5034ce18fba1f8c2da859499ab102466c4ccb8b7a18b2663c4bd225532f633390e4995b2afca80928b22a52f5e3498b928ffb2f5c95b42118e3a1434287802b1bbe17f4685882b1a222464a6d8893042228cc51b894b11ba393c7e1867511e602e42e788bb128a268c2bf87e7297230d46ab8c3e8483569c3fe8240993b26ac30b4c99905644da63ec6fb06b531ae369923498d303a40464c5f8c4e18ac2908f19254611624abc36f12ad30568d18c15011916be2d78ba298bb39dc61442038e62351c3b385bf22c506ee0dd8202989f0bd4a934c458d2e28b6516890e987b12ec25c835a876b14941da4a538ca6294c3264c39962a20945874c378e621e6c6134c2f864a0972613d2431e2d25a639c8841179a2b4a244c0430f4212249b28969184e30b639c85b524aa30da613c04309124d9439c8091184e16fc61683892a1a0232616c80b00e601c49b287391d42392c07b4c2b8da63352613c04309124d940478091082a30b461383bb205e0c9440f4c278712023407b806f103e14646474bcf90fa2ec24b4c7a1115a04e439c808f012203ec7258871011a19ac2c985090b824b2c616448980861ce404780910fca) (ReplayFast.packedGroup 6 0xd342db81370b5e21f45108c83148e2de46fb8b708b5f4ef460185ae948f3ecc51390df135e340c52349bf90e616ba4bfc0e912c3108c79e470981d21e9c69e41b1966e00145ae40e98ac203a440488ad07122034853880b0e124e4c20684ab28424a8c0d889bf09c91c26330802107121f943848b3721362ccc6148a210fa7320c8e447098cc203a4456838900421f9403287090fa638c45c58c29144e26bc59d47d38042202439980050fa617f47378b5c8fa720ac20687d2917f036c62e47d38f4a3cf47d9834d234e224a384c0e900ca22b41c4880b27821034a108cd91e7a004a330c0e9115a0e245a18021172620243f287a51a7a2ec45bc869d030301942068f3d1b4638e2074c809004222b41c487e5030219842b087090fca00841c48809115a060433080e90cba3cf4a1284d3117d1c265d28b4317262cb45ab8b790d3a0dbc1fa887d0e12303a330cbb116822e8c5aa8b2b29d619820c0d4250712125c3d287d30ac222b401088090fca1ccc4b0865d03011f4e405873325461f4a4b0c561092e22b41c488be830306049e648bf8f4a20243f28733144a136c4b087d39dce099e6918c97072506060c082668cc30dbc1fa8de68ac31e9469e4131917e04c21c4c8ad0711140e7258f5901190e263998ef7214e1f4c4bf838707120234273838306da202401087450a0629f45d88abd16ce2e8c5bb8b9116aa20ac2fe8bd5069a28d45198a3910e626bc48c894b13b219dc33a870f0c2e185439480b10b3a3f8a281c80b12fe0e0c1b6880900421f9439987a5256a106443c834d10fa289c5108c8317720604a398b3d0cc2165c28180cd078608bc6058c6b18661582635c6d3164130ce138813a98171b4c5844bb9935e4ad420c87b7174a2d5c5bc8617019a302c1e18b2d045e09c409d8669162904ee6f1893b07f20ac409d83d692ff2024010880d10161f94399931f08324ad491d83bd069a033472c826710fa289c4d785030f6e25fa281c34d10fa28846418a271bbe26bca398e350b2e185c4338e091c6220ac6f4426797622d9c5d18b2b16263e645aa837729d6374a0c2cbb116ce2d545c28b2b1b522c4a0c0c34d1f6616dc0749473234e37fa074d3a3069a34aa010c80d01062ee405e8c33030203a40104181986602f439987991c96106488f8f09011903a6399818110e250fc6bc40bd817a0614406928b17c502f60418bb9272220340c2928b017a202c404917901d2140c6e740e9901a2ee40c281812516429c04680e921d908961338c090119061605e88091772203440587e5044a06145d68b65167e2dd4588846706e21a9c06d958115662e0c1fd83f716522d4c8bc8119139106160418809177206149c987330fca20240418bb9044a02f43cc818512c23374a3c8b5916622c0c43e80db144e26bc635861c99bb020c0c2804898d74cdc80a4c0d8d4e357a4b0d393179a25840248b44979b2da45bc8b15165a2d0c1fd80db014d258602493c11b2251e45988d8101b6289c3e5c9af12ba18748438956830b202404180bd01f61ccc4068bb90f3225843f28225027200547848bcd0cba06143e583d984ca0f623e5cbb126be3e6444b8de5283d0f661ec8b6915122de458a8b432b022e1a1ecc3d90d4e524c36c8c6a87b321f45138de30f9636bc36c826116b62c1c24e83f707b11f2e43e8a2b13b228846418a2718d633749178f7e830b020c40480bd0e6620345dc879912c21f941128139002a3c245e690a7030a47fc41087cb0a121a3c34886cd181a224c51a8a33135e32fc43e93bc979b0a24a264225817a2ee41128fa701064e424b0c59110862f347584225817a202411289611b3a2eb24b0c08312c236745d749618fca20245dc95051442320c405880d22f20a743b787331b3a2d9478489611eca2d4c045914b289a25a24b0c0830d9a51dc3c08851a29625a2112cd9d167d02f60418809177220348538d9712c204b405e8b75175a2ebc5b28ba127222cfc41586a708ce2fac8e68d5308421b3424b8b5310a24044a5d92ff044a02324b0d28b12c1365e6cb808310122ee440687e5025a02f45ba8bad175e2d945d09391167e2c4441586a701b6119c5f591cd1aa61334366849716a60fcca5d95129b2f2034945808310122f8c4584189831202326c8ce9115fd06062c9851f030131ae5ac8b3316f237fc6354cdd966a2e1c5a48b5b093a31ae2338b7e977330cc5dc8f5a9867020c40488b09773429c0c5880d25161a342c989cf9a460e4e1c883928a0322343b684610a0125a61ad88430149236e0e082c70d6e03ac18b89ce90ab1ce450f89688ff70c447e4477f8e621e74047905c8eb703f48ee470581de1ae431546e98cce21e22f7c69718d516661b7871d07ea408218fc31f025900fe36c89ab191626bc6418cdf13a6069c757833f007d160e1b7823d1b55047608e92c48ac707c48fc455d82b202fa2a9c98d132a25044738bef00c230fc36a860b1181135e518812c885f4a2c313862b263a148442744278f56108c04d866310f10d8e32c8cfc8693026c165c66301f50b0e4378e811771098646d8b4881f7108c6e040f785861a3c9e592f68193199c2138dc0817f1ba41e5409b825a3e9c64680c9084603dc00d80bf025a1e8404180fb115e026c144838f25d60b2c6e0801304c232043ad40c9884602fc096808301f6)))) (q (q (q (ReplayFast.packedGroup 6 0x20944578ba914ea2ad4419889d1d2220846c78b27009e0fec3ab8817275236cc11e8a93117a04ec237846d0cc627145b18b810db22b7c3488f7b18bf292c26986632686097c21789c305261e444378c5e8eaf1d5c44e4d8f85962272527c88f18723a4420c8879104a22bc5d4865d0cc62e047d190c50bf63a844ea89d3135e32fc52794831b021c6c6c74ea18db229ec38988591a0644a2653c60307ee0dbc6534e9f819a0e140634e8d913a3a34456943c9d231e7c44e8e911d3322b45d54e918f3e22744118e8d915a2e9269ecd3d293124c649886b52a1d24c61c58f59126139eea758ba2926339bc6048c15032624c434690b106b6492c73d4e758276220423082fd27f133463cc8ff0987730ec2bf4c178e7221c490c8e749227244c64886890d1a17941ad49138322305a372c82515e50efe1df825919a218b41de851f1af50efe1df89130785001e06f80072b251b8637086e511d53a1e64c8de11a1535be29287a50cc615c42b685dd1add335e1c98dce956f0e0c55b491390de244c6bd462599ae124616384910c49335e66b8c6701e6124c31787630a3e16aa66bce8d1d0e335c6a9c7371aa53a363178e878a4e5392312c6c1058e319c12c8625078221bc6f88d7a8c4b0b1c12c86c118ce18943b595711aa530de838865f024230dc3264e81809239c67ad813a9c971cd40944e378e72509a70ec21f10e1385e0df845a9c1320bcacb4dffaa162bfc1fc8b2e9bcf2bbc3224033806604ea6eec7391cdd37162068cd91cde36ae39d81289b471a5c3018c450f7645ca2c0cced197e1d3c43e85070b01365e63e92450f020d6a6c8c0e502d131f637c8c7c9a5b118486e4d1d83222f625afc6f30dde0d6a5adcde51a512d66024813a86670de4199411d8ca61934090811d184d1bb637691b6968b12cc25a835a96070e0ca644a9da5c622fa23fc475070a11fc20084ab19b20fa44cf845b0696088c3428974933f267c0f3801a933f51f40f38196907b347441e90c883531e742a4413b915a2da409d88af16ce267c54e90a310fa28ac4ec8a2703522d7c5a28a4316062d645b1865d1a5a2d6a521c41314852a7645793bf16ce2d7c5a28065160606a4398879f02762d644cf8ad5153a2d8c32e8b5b26fe34e436c91a71372274c45c833f235a418c6934b638f3e385a5afcb5f0f3e06a25afcd9716be3a345ad813b16b2267c0d488af115a2d9c5b48da521222d8c4dc8739197e34e49f54b5f9b2e06a4598c65d0a7e31bc07d804e96371f942f74a5d9e7a1784211804e844b1ce4112413b915e06a416581a90276365c6c8804f0eaf1e6433185250ada15c429e8d6e827706a41658b5f1b222c6c8b58da3168a3a7c6cb8b031b222cc41fd8b670ff2267c0d48a5d15aa2a7443e8d13144e11b42378e5312ba1d5c3a883ab0e36033c09d8ea504ca35942d188c910421e7c3c84da39c0e06a26cbcfa70351364620c8a4b0351360e29392b49987101c1c1828f198534f61c1933710e21cec0464cc387d23184642c1ed025d300e7ae808c96c3199c6f7499f933e300c58d8b6116b21a440d4866314962f8c315862707e6103420c8b5f214603342838b311d3e45ac64289cc98072d845ac82cb03512d8630688af28f12d763cf80be8dd703e419445619af621c2254c6eb198506a62b08b59025a2d7434981a91606300c3d28561025a2d8456a8a9d1b060fcc206841908462d1474f8e871636013c4d58271189a2f841eb8d3d181e040c32e8c6f095214ac3be4d838ac22d640d48b03180604b45ae8b61115a3cf45b48b5b1f66318c64c4561980643342b04d798f4a31ca6b7c5252b6e17e4639876d00e6360a2b0cb611ade300c4568b69105606a402786630a4a1e942b088af0ae22d8c8b88b670be21fa470e41a98352300a6b7c4231462300a6a9c735011934f61388e8d07ad34ce2e283d69a571b4c34985fd193228d44d782110c29300e4568c0316c1338e367869d1342262a0d4cb6119ba2d6409693bf16ba20ac3698893146a28cc4d78cbf129622bc0d48b6699bb10945184c03a792267e4578b6691fb08dc6018ce28b5735ec1e043118cba32a4027879f0a7e31ba0d4ca5d0bfa1a4c30b88810352185443e85ab15aa0c446b2899f122219d42758e3b010317f433b867511fa05f4040857e998f0a3c0204c978dbe4672635c119235530a61ba80d50755300e433886b206d1f1649a827a8a17424c3a8874f046e142a3e1c73b0e7a50a2395c65724b119be3e187c51052209c39542419eea19bc43e405f80be09024bec60d12f92f9e6698fca977f1c74699466b803e19aa429c02710a50a6604182989773020c9ff4b3d81d6510a586cd7b283121564208854906f1c9441b430d878a0c32156c18d0559291e1c18d6e92ff38dc1c949318716331a45fc38317cd0e3e4208ddc81f324c4075c38d01f10236075808c830f061c046418d831a0232094c12901190386070808c81cb039404640e381c602320c9c1930119030e061808c8183030404640f9871e0232056c0ad0119007600e80f8832f00740cb419b803a066a00dc01b032d04be00d812e8e13195c2928a8a851b025c04983b1051916be0268bbe87132cd45bd88bf160d01763f2880900420e24074870912fe108c456834d0b5e512c43e805d14422c345848b07162a320c64c45af9f66) (ReplayFast.packedGroup 6 0x1e2c513877b2396143472985d719ce14c4117823313323cec45b837f02750a665d28b2d05320d9613883c685332e745d2871d053222bc5d88967189a1dec8e5882f06ca0f1e25a8b5686cb1c745d887f9198e31ec5c38af915020d941e385c4998f2e1c8be88f916f228647024365970e2be45408be10c6e31ec38e836505ce04346b9837911f1259e3fc8ba513be2884832890f0a0e2e4ca5b812c86cb31345f08c7b06ca34ca14ccb9d165a2e9438e8b15096a2d5c1fc8271198e198c5c3841915f22b04457887902b22ec43fc8cdd1eba259c366800f29da11d479d8c2f0531259e7ae827107f24acc4b3887f10fa04ec23086911dee0e1417e89130e7e030266ecb8717263ecc959898a998f2e1c0838419174a2de4327812d17ae427c7d991fb191625346be943908ea04ea62fd1e10ec112d66c28158825f106425a8c5f24a204ba62fc38308320fb48b78c3184364d42097c12f1619305e315862701de2f7c8df4bcf9cde4f321dfc0f1077d2f3652e813a9757202c85392b5156b039c17e4a5d88ce0e7a4dbc12d182e07624c9c0cd156d248e7158b4291c316644f647bd81ca18aa0f4c1e900351eee1c2850305ea2fe462745e78fba1f842f38594883b52345ca43d988ae12fc25e835a85532db45b987e90bdd06065a0924d0bdd056645781d9168605645108bab03022cb43d582a906c64abc1538b57173a109c1b7871f1c0a23e2154c181165a07645a18159144e26bc5bc8a890552109c5c995a51b3a2c52154d47b191a38e20c0c1d916862eac0ac8a271bbe26bc7298e49173a0a9c5448bb10fd20604a128b571c724e7452e8ba4854f509431e41d982b228ac4ec8a21124a28a44fd8e4f144e24347298af915022b045d580f507b22cb420e8b9d0fce30d457988af176237447b88419045e08cc11d84eb0b3e3cec09d82dd28fe216c15482a70be607643068e030aa629120eccbb10e3e1f9c57c8a8115822de454481af03b221e43cf812d17261edc36a8fdc83b319a40ec8b14883b55e431e9579162a1e941ec8b2d02b228ac4ec8a271bbe2eac5bc841d174a04b49ce8b571a3219745c388af15123ecc917441d87b255e402787a502b228ac4ec8a271a5e26bc398841d0f6e288c5c388af17621e0c7d9866fa69e54cc28381c8883b55e458a873116ba2e1c3278e71115e0f6402787a502b2289c69789af269e141c6688557103a16ec214856b16ae14ac6bb43d9883a0f643378a310db70f84398812c8cdf22bc5d58bb10fd22e4c20e83d902b2288457c8a81158203d43c18edf027632c47028fb31fba1c6c1f043d9883a32c42138b93173a2e1c95888af1b3a2de45d88ce3162907ee20e8ed682b305645bc81fb07b218f651884190846013c6b743d9975605644578bb10fd22de457c8a8101ea2e744c589b717261a4435686ab084e2cb433186270a0e3d9c4ef8ced13ea280c6188c3518aa51fc42d857311c601842f98949135215f40058c3f08564f5a0fdc15916f233740ac8b790cce2eac4578bb1173a205c4c589b717261a440e6c62700624392080c10502022f2a0accbab115e35745d840f581ea056405388ad170d03d645680a710423a4474683cb10f603d40e68b5727a62a045d581590ede108c525864f15122f3c5bc8a271b4626bc5c98db91eb6109c06691ff132650941ec41cd851203e48d587950a7a2d1207ac3cb01ea029c45693d281eb3a440538e8d02b20f2c55a81cd1d3221ec4108829104e381c32788ad15822be45448bcf16f2289c5108a2b1a6e394c4d78d2f124a27642838db9019a03d47ad81c90db6238449184290be21c640d281fb026e2f341c18cc31a32031c2a78ff48853103493891d90a722d14075918907d20fac663835a8393103438785f124e247642958539168a18f40758fea81eb34dc57c8ac1104e20a475d8fb3188a16a433b87130af602c40d081c901e907361e5887b02b23a340538e9110423ad40418bab16ae073452586631c5e32f420c88171b6642649e6842918be289c76941cd81062a04560866d1216193c5448f5b179e2de409d93cd144e28a41bb8e15135e34bc4fd8919162a36e40e6872d0f761ef4068866e9d6b0f2c74680a71d763b0475a8e989d8322b45ab4ebb915a2e4a75ac8ad0c061dbc5408da29ce3020c26543cb915e0f2a717c6631c5d0f2e05383ca9b471b3c4878da3188a289c1bd83791a5e2bbc31d40f591ce03d489f4dc588261ba26c7c73120b930e63b4821b20252c9e04683bc956b22b459646f590de1cf439d808d0de90f2e4568bb082b33a347488159084a2cc20acce8d1d22208465b83cb1962056253ac39310e1293e5f88e8491f71c948b948bd8bfa2c5a3abc9ab18f6295a161c2c310e1029e748875710f2109405347578cd2029e4478825115e2ea44188833113a293c84c80a713aa274c4e889af197e320c79382450eae22f443e920b10fe1aac09d846117ee4d0c7908b51081a371466c801325d122f641288af175222743f288fb1e8d1d5e5d490c5161e3d6c9ea40a7904a22bc5d4888f149e426461c883110661d5c7d190c501b63a8464b8b81117a279c5a8836f07ee0e7c053846f08da1ffc5fb48bd913a20944578ba9111e30e43ab8fa3149e42648628ea11702036c59383fb014e29747a340a798ba029c7388b8c8eaf223c52790991872)) (q (ReplayFast.packedGroup 6 0x19dc3fc887d1442320c51389af1126225c19f883103a62f1c4bb83e30b3e14342bf43e38f16186c0589092816729f45958b9b17222e8c73d89bf0bfa1c7451a8a33146e394c4d78ddf123208444a58e4f1b8612144fe861b0cee19d4821823b09e2173c0598a848553020407381810f3e04b44578203069a05949d48dd717362ea45c88ba3137e397c1088a34840727743698873079a2e2a097c65d010221bc1c18387070a35ec76e8175027614dc3668f650ca6391451981ef197e1c0c6c08aeb275103a60c0879f025a16dc20c80e7010205940748203026e04ba101c0e703021e7c040812d1cfa080c06682a90706356c9d38ab704363aaa154c165025a0d3404080e91f6616dc20c82a905fa3d2c1e1886f06da0e1419291f128e639143f08a330e8e15cc4a5867517110aa6230847528e639145198cbf1335080e49f8fb307c6076c6fb418181ce22bc20c8c89030221e43348203025a059473e85b7025f0aa41c1812f238e317c66642a99f6624fc04081751b9226e46978c8b146a25f4a398ac31d3d080e20c8c89039206020edc34d0b6e28cc65f8a35135e185c5bb8b6d13162dba0e4c31f180d060604080a701ce22bc20c81811f4e0c7c02781c91eb604ec0ed86cd26be080c5198bd504c2330c52893a70ec22d14267956118c214f41dd91c30516320434541db81024ea405381db146a28cc51b8a391a5e393c4ec820314fa2af45958b7717522e14a018b13235a42fc2619058840732fc9d48419172e21f48e290c483b7224c04041c98102039c0c08fa72752029c7d9834d246a0d342db8b9b16ee2ea45c88b85162600446d28e5f146a28e408385071a5e27640e48b54830304b4074cfb32752059449f834d1bae2e6c5c88d2b1745039e04087a5115e03a4a12818108323cf488f81db0b6e039c1a68fb31d5a28d45198d2f197e080c1c1904708fe45bc92880fd285218fc73a8b8484073ecc1a685b704063ab451a8a331a5e32fc71d921516a1080e5958b7717522c4c5c88b8517462d5437191331cc24e72073c18108323cf40ed85b70f4a447c45780e90102029c3988cbb01ce0d347d98a0b112614ac2a58a351466462c6978cbf0c7621f45c241db8f4a060420c911f1e7a22bc07494250102029c0968f5b0e6232ec09d80e7141614ac2a5918b145e076c5aa8b7716262e140838da483b7076c7288b1d160a278c8dd8b4683b72d24a2a849d279d039e3d2831f0832080c12c80e7116a10a42dd881c83033a0445780e9284a013c04081810b8a19841a681da84cf3bcc5b941db814e3ecc2a78892830322bc0749425010206045bb866117222e8c79e85fd081a099a0c0c8af069a03a4a128081014e19bc79e83f3081a0aa40ed8181166d076e053854f11262254605859703b6128c1b780db073e11bc23686d3022a2aa45c68fa51d8519be7d98ead0a9f28d451989af197e38ec587426796562d045d4933516a903a613387330f4a106488f854f01d21d9c3b282590a4614646a692b5156a01d22a7c7a50832447c18f8cbb0a9e282c29c854b175622d22a7c7a5063e106410182591976039c45a84290a9e56dc4218ff481cf1e9420c911f0a46146495a807501ce2ada133c7330f4a012409d934b04cd19865c88b851752004451a89af0bc30d349de44cb8e66132a2e2c7a50e62288a2b0c9f716d5132e3b38765143a148c28c85e6896b371c283870f25e62a3a1e3ca3913b228d469789af1b8e334c8a08145214a451c7f240d98e665664404957d0eca436c2918519012e12542f34081915e02043d281590e6603643b3822f0eca146429182a7165a2ec454483c71686287425a8b1507f600b409d8f5b0bcd12d60ac82a70f4a1ccc3b285190a463a6c2f343c78102056439987a501b21d9428c856081b302040ac82a70fca198440480211f4e2ec454487b7009e37342f08a2714562e1c7d989af1a5e27643374081899603645a183c702b202045d28b2d173a08f43fc8ce70622304c5c98a29241604ec498934c878f2cb45ce80d916860204265812d17262e9411e8311896a262a040c79f010214fc32e8fa71b9502063cf8b2d173a03645a1823d15022b045c38311115e32f40ac8bb116f2193c54487af0ff221f45138a211ca626bc4928a550ea256b48528db900924f3474487211eb622ec5c98fb3122a268c0404311970e2c544578159165a03645a183fb173a2ec4549813b0622198c52584d309b63b9c0ac87390f3e2d8c1b2ca0910e214e41c9431196f23d6c14ccce3172503665ce8b2d15f22a0456082990f3e385458a831f06222e1c45784191762292c0ac87f916f22a2439c887d144e28a44d78e4f1b724d3c06680d901a2031c10291e1219e1e444108c5486233854188431f87063f3c6bd429986ca0f1c5968b9d05321974457831f009e2ec43fc815908322e9438e85c5136e1dec2c089ec8ef73d7438e877b239614ac4108653195a2c322e2cbb10ff21c745c9878313161e2c8b98a270a0e1edc6ef862715161dec364852b0b723d521e3cb9d053219744578bb10ff2056420c8ba50e3a0d941e389ed197e160443e812d17ad0d965d28365165912d69b08a26878f0db45ce871d0ef614ac4388f590ca61d04586431f8cba22bc5d887f9083221e43198ba50e3a2a045608d3526260c7c4b38b790f6e2f5c6e68c4d11f2) (ReplayFast.packedGroup 6 0x56405d8cfd010105663d580808177198c4578a89176219a458a865d0c9e2de405d8b9d02b22d0c60689af144e38420acc081084622bc5448bb1162a193c5c387ab16f205643fc887d144e394c4d78d2f0c2a185c28380cd035206ac3758489027254cc4b48fb30cde4db20d5cb8716f204b414c41a98e724c346da8ba4817702044578bb101762d0c0ec873307c105fe4898593072502ee43d86630cba19a45bc8a890c9e2e1c58a95811c722da44d589af1eb631ec4928a2717263ecc33b85a12a6605bc23092e8800f1acc65f84671102001c3368fac80ff1ccc97a400788560e5c43d8cbf0d661d7490587e50ff2119c440869100fe18342d682451e1a184c4938d0106e229e45c792fb17324e44225873303521d9c1178ddb075a06ac46288e311fe252400383f708522d4a03fccbf0c261acc53c875d16ea191c4a08911236a2ebc4b384671102482c4938d0106e2369c05d83ad0c22035403f894d042e10f205dc029197e482c3fc8467110216b41228f0d0c26249c1b888c511c623c448b892d12922534121895b01760824a27407f997e46d423388812416249c1b8861101aa25340bf81d300fd085e24f84a1042e1c0203fd43119f601fc10b4967997e119c35988810cda30824adc46706e210f4a2483371e9124ae55c8a7917951d760418cbf08ce22047d686b38d661d72478c30f125608323a4c61f0d671d2406f80830d662e723a4c75d0106037c3a490fd10f6198c544475d88ce037c456875c8ac7490c2b1475d997e21ec2d0474981be1b5c45680808daf108c76b46ad872e37fc58c83f715f90b8e1fb958f1ec9037e65f945b01bd01fe03f817e81bf1b5c06f82a7197e119c44788810d5a31e406f8613124e2e54536948d1e1a091462d800512222504957846708562d34a318eb7093a28d487894311bc648e413a827705c51b5e65f846711021a4490587e501be0e5c63c86d717124eb42258225169a12745db8005197a0d8c9028b5b16f91b5e15380df997e439c30f888f197e516c65f846711021a4490587e51e4e1aac530812d0c2634041b8839708562dbc3cc87310ece08bc6ed83ad1e1e091422593c1118a092c47f86eb015a037c1fb8b468c3f32fc233899a8c271d240668cbf0dae2b443098ad915e2340465f84672416220478687e50ff21a445768ae50e661d74629822f25ea187a3aec3f7158a199c31547498c262b64578807b00f201dc02a805100a6340465f846706e20ea41f986d715a20fd41fb8ac9158a199c06488ad15ee2be41e68ed715c91b5e2338c79241622047868ae10fca1fe43488aed15ca1ccc22584288d6732fca2d463d928a26ca30fcc7915c1184e65f90e6841b1d24106453381062aa2277c4ef0cea2a3c2cf84f70b9e144c806853280d70e0c8fa806b2021049604181250102152621181fb8cc63b82092c08303f62d5c0408125173a1a445408ac116f204b47ad876f16d2184c1bb8549162a22bc5d887f910fa289c32e89af1a5e2e1c327934f1b7254cc083917d0a1a034436b8641212642a22a4c083010219a43094485a5164564834822918810ff628b8def0c590c8e7ac808c83f704940418081084e07ec04180810dd604b20fdc083255e0202092c691010607ec1918bb107fa1214040895b02b21ccc010905d0eca187c092448581060c8c45843fd81060c8c242879911610c8e0fd8083064612143988e730f3a2f3a191c75d17fe55c435e808307fa259c12c8255062e0c8c4378735279a064c22e41fb810607ec31e8bb10d6e260a242c0830a921214040463d810618f4399815901062eba31ec08303f618f4359812d02b24a2c010825525e91ace04188f08c7b020c43d89b683f71cc404181fb0c7a0ee41f080808c7b1d74ab741fb81061acc0fd86b70c7a22c20fdc08316862d5c1b786b3162a07ec3488b7901b627744578bae93bb020c5d888b11eb62f32359c0830d66020445886bd0eba319c45a492387261172359c0830f3a1cc43598fa711611b6e3ce80f918d512163d3854887fb1d74633876c83f7020c0fd80210db507ee04181fb12461a444ee92f504aa2ffc9458bb1175e04960418b7925ea0954125822f168604b46008f5b0a0e04ec0928467090a289c4d7895d269e346c1fe8b1493bb020c39986db82b22eba0fdc3f3010607ec36d825904ae2ffc4dbc08111611b6e98683c322a24bd20fdc083175e02040fd86210db51d7604186b70eba1cc44c1c12d175d1d763ae896781061acc491c081175d1ede7ff903f0d191e0e2f986d10e1d1dee3d1828901f24b9a385c465136519be39f85932a1a2ee2330c3832701186e56b825a8bcf1e6c2a445d5a01a14422e2c5310b9e175433a45bb918a237c48b88bb09d6448a2d0c78311022ec22cbc1c3037e30942c980ca8a9f4624a4583ea8a970394316448592462da223fc01f0e82179a214c0eb10e10626125825500ea062498b42a98cd212d20c0c0a727522e5c3858a2e825f260c5858b4d22662df2074c3cd0ff24c8c43e40b381ce02040c0879f025a22bc0b2834d01d204bc10182a90f5e02cc096839708522b945c48b9516462ab45368e2510562fac4498461146a28cc51b82fd135e377c65f894b1c9e03344fe80af0cee19d462a861b0b4213ac0bb4429825a0f343fc8e31171629c45748ab110fa28b4510892507c7))) (q (q (ReplayFast.packedGroup 6 0x37e1bc93d08193014431d8cef13721a6c6768c8b1a021862051c38305124b6420192d11eda1f0c1de40a185ea0bb40c681830b1201d204fd0a5021a1d5a04ec1ff246e086203dc98b025d01e660e8b8480ef26a42bf405589be0b4416982832509014e4b28b4f0fb9012e3578fbe804b01440128a1b0095014604e809f1216032456e807700f2014c03d805100aa2bdc1318fe713a2320c92b409f81be122457a80c915ba2bc40508ac9013e028c336860304c61c5c34b871515a227544e989af197e4abc56c88812b4a25f423089931599037e5628af10142367456440c995e210a42448af501422b24578842315e201dc03c805300f6014402a809d03562bda04ec4cb111e02845648af10f4203ec56e809d159a321c12f826309aa274424b8c8325b236fc5688aed093a1ce477b8ad4813b2bc40508ac9013a2b4471380fb15ba132c2448af5111e097c26a89d3092e037c77a8ad4813b03ec56e84cb111e02845648af1013a027c21185a101923704562825f020e0fdc0a489d48b4303ec56e848915ea132c5788ad90b422b847ad8ad50d6628cc69445a181f62b742fd836f09122bd426580a115922bc43d0809f01461a7437191971a0e27544108d2f12323c5438d896e81f72bc432e8af1014203ec56444d5813e028c1318f391171132e57c88ad15e1112e29f8c36856b124431785270a3e42242d542b38f52095c1dd886f1a7e35ea157c18700e9098e36786d91215063e12b80be82971ea453740a181422bc2062c38b252d02fe1c1848b2701028622580bf018a2b7403b807900a601ec028805515ee0284570890b025a0f341538ae48143028404f80a30d2e1b3c50b87150fca1fa43fc89d315da2b9439987a51af234e456c40c5829624ec062807700f2014c03d805100aa02fc57b818f15f206ae1e68f3d15c903160628acd00ee01e4029807b00a2015405f8af7014202741f98407056609c4568418f911e242c0c789d313ae32fc727898b15ca052c49d8f3d0f4a0fcc131822f0569063e447890b0d2e53a20a5c07700f2014c03d805100aa02fc57b80a101462814431882b0851031643d80bf018a1974331866902962b7456c812d158a0d3431889d4818b031457287a5035608bc1318a051276063c568840d1449098e05080a310ca218c3f2908501e906ae0628ae50f4a0e5c03b807900a601ec0288055017e2bdc14e80a1014606ac49d8a0510ca218c3f280f510562be404184ca83572e7c15a40c580ee01e4029807b00a2015405f8af70142028c11e87f9018a339a0c7c07700f2014c03d805100aa02fc57b80a1013a0fd40c7414b90f6027c051825f0cc61c64041834c817f2bc426a8acd055e052c437805300f6015403c805100ee06ac5fb80f504c61e642d080bf15b9168605088ad115e2be457a87e912c513560a5838315a20e1456a805300f6015403c805100ee06ac5fb84d515ea22ac57c8825093a407c71188f289ab052c1c18ad1070a2b54029807b00aa01e4028807703562fdc05080a315e203d43f488611402320c5ea8429915a2be218cc5170c4d0abe578805300f6015403c805100ee06ac5fb88af15ea1fa418c414b80a601ec02a807900a201dc0d58bf70142028c0a5822f055e341438f87e70ea2031667680c4855f10a40a5822f0f361cc4050809d0f261e3c1328821055e2834479442983560a7429f842915e22b6456e80a1013e028c07380f5111e020c48586930d9e1c444ea89d7135e393c98d850719e222d2214ce2f15e1052e0a58af084c701ec03c807700aa01440298d0519d62264724414b8356052c566805300f6015403c805100ee2fdc1318a051ca639246e78ae486330fcc18c8a4b15b10c663538aab29d1052e578910915e206ac0a5826381ea23ca0a5c263158a033404e809f140a24340a5814307e60fe407e83bb15a2133c63642639c2a2bc20e4c731026906ae14e8429039206aa12fcaf91fce1b6432e8adc8357122457a80a100f601e403b805500a2028c02981ab1a0a1fe4432848915ea2b34029805500ee01e403d80510356341411e84290e72028404e8a05140624ec3098ceb055e2b541f983f504ca2b447588b4523d506ae0d584290e72097c26a876704c60c64853879108f2176212fc25f09ab06ac2448af508521ce405080a309aa1d9c41087e500422b84430918f140513560d584290e721d9c0108c2d0fc5097e214873904c6097c3c84263835610a439c8f3284bf1ce4214923d03560a74111829304be0bb4974826310861f34721876d031a060c26a42638e721e3c13190a7030e060c2a1835a84c71db43ed84f90b62064c92a425f8446460417b41ab959a0a7403d807900ee01540288053143a06ac682825f04c6087c10d848915ea10a439c80a101461fe457887911d622084422885f002a280c359856715a906ae566829d143a06ac2448af508521ce405080a315e2404c6688c39043e1f943c88eb11042211400a8861140632fc359887f15aa11842b341ab8ec6122457a8739053a16b404181ab17da29d42d045ad8e721f743f0884321b516860028ad481b35664a6580d8891322bc578444b915e2bd2214c79f15e10f8628b862c866335041b0429997223c545c242178e660cc20eccd7b050d06ae43d8081116106a620a897482b31ccc01085e718e502ee3d58cfc8103) (ReplayFast.packedGroup 6 0x95c23092b517d6399c07a422d827622bc153834d16da2e444568081166e38ac30f8a27144226e451989af12c22dec7d985b71ac24244694833f19be1bb4852822c92c3258445681b101012a8628f8a7495331504a5243e787ce0e4a54ac38521fd0ec604b80930761124e0e0849307792a4e1fc8c0e951b252c4dc4a8987f252246f2903c950f23047c18454950b327c99d49b785ba0b6c4db4a8188721c622d8c06113290e361c685b094f7117c1a5921e94e703ac094916e94ab023482392508bbb14942b685710bba466c92c441f915a02021dfc3bf01ca1cd460043bf8cce107c1df483b95461c0a294c7a90a5105263d4883b0e12319c0a44a518df2491244dc073113501fe010807e947f1ce451ec8430fc528be444947117bd1ede0bb86768f1b360c317452991120522162c5250b8216e416290c6899314a49c144c7898e13223bbc2570f52431a3a1c7332afa1daa330c1ef1aa11426392882b290a224c51a8a331bbe23743bb85cf1ee912fe0c987b687d3208483083b981ea41b218ac7350e6e038a156c09708122d1468f41e5871607941ad41a9849206a20e7c385095611d420086611dc60fa41a581ce832b2d7c0ca903a83cb12fc90f40f7855a007c0c88083095e34743a181e50d121adc18a81ff01ee198c4584315895e34740c881e50d121ad486c9317062a1d0c04186b7012a1a3c74b8477055a007c0f984e502b61e3407b415b82b6054431641e58e8612bc68e82ad003e06440f283b90a121edc2c3862f0c4e28bc95190d900de0c5489e8dee8773020c15681e5095e064468e86b725161ae435a847721b20c5427283b90f1b21dc45843b983ca13941dc842507f91d0e25782ad0322164c284925f25160bb486c45979e8e21f2156c191055a4c5c1c984af20d10ab6156839303e207bc8ac85970a110ab61c980950f1a07c40c8845f04560ab22cbc19108b241a42c587430b2e01d2517c01f01264a2c17c85091546161c9514a23a696273c156477387da0fac13287729437064c3464a178fee1fd43574a0f970651dc3678083171d1a6633e867911c61a64380443188621c62127cb29049e2d4a1d7ccb5075d2836128902a9417276425a49f79a5e28d44df49e3813e180c698836f2966011401f8cc50e521c74337875d1d5e0cfc38c40458c0646344a68919094a26e44e98a330672011203bc94b197e0d3471d887d110219dc33a88010ffe068c27885cf00c201da495c2a701cd097e12f8b9481bf1d5c35740398072037a064c03901910146028892a93bb01447e445bb807201442dd46e18072014437043c780720f1a080c03900a204024ebc03900a238222a9c03900a2154a4dbc051007239a2285c0510072142a4cdc03900a2349a01fc039007d174601c80510ba1017e028805e932701446b3454d80a215324c1c03915bd25be028803920cd214e01c805110a5259e01c8051147d066601c80510331259601c8051219d118e028803908c5258e0288f788c8f0144323495b80a2283a116c0510459250601c8d86922f00e47f1491380a22fca485c0510072485a14bc05100720a5a19dc03900a20cea47fc05100724f12238c05108e123ce0288039264105de01c805102ed23c601c8ea482e3014401c8170835f014401c81ae91d7014494948e7807201447ee48e38072409246fc03900a229ca462c0392119230e01c90269177014481c48b78072424a459c03920b1226601c80512215217e02880391fdd216601c8afa90a300e47d245a78072169a3fec0391185003601c800c8ff700e445b47c380720144805475d807222ea3abc03917dd1c7e01c8051178d1c6601c805111d51c5e028803911cd0f3e01c8051079d021601c805101091c5602888c48e230144471406180a20182380c05111bd1ace0288bf48d5f01446b2466f80723f92327c0511a8518c601c88b28c3300e40288d568c270fe4308cb25079a2c8a2f3c4750acd0e0601c83808b630fb464283e88b5b4fcc5b245ab975e2d945d08b9916a61c7431c45a197422e645948baf16a620ac138849d150d152e3d1873910a114ce8b694288a2b105415943e39af60f8a26ac1ff0242059a265c99f0ca5122695c80748853197c32643e381c60ef21a1c34317d10f862458f251fa649ca022c039067e069c02242bf8cca060a131c43b0882068c878418383064daa12fc05100721a742fe87f9145a21f45108c83124a36fc1f1411d9af6199408e41839af6047607883e0807300e455c407d8a7e1e8c20485150ffa36c46d5403d8a7e1cc4216879b10961e4c96e8f1680771e8c29f865f023900e601d8c7b04be00e4552403b915a060c5588ac100762a5420c8a4b04c62a8201dc03b115e014455089ab04be2a942fd95ad15821b644e88a2100fa28f401e8abd0d4e29247288c0d14f6220438985a30ff5098e12f8aa50db200f45478d2f146a27444578abd0d4e39446c9885914f500ee12f8aa515821b640c18ab10f3e00ec01e8663197a2d8c5468f03153100e601c803d0c86026436c85331581097e0c18ab103571e7c7d38b3083072ae412f8ac103062ab41e681aa84bf060c556803b007a020c4548aa9157a0afc4c5418383061dbc01d803d10561df44f88a3711261b4c55482a7025906ae4578abc830722b45604149a18e0954163412f8ed603ee39b87350a95)) (q (ReplayFast.packedGroup 6 0x3d4c7aa8ab7272e04a2063d4f71c7a040400b40bb8cc602ec45680670cc62e6c5d18e7b1656031c5a09393032a2d541c589311cde10bc206815f818a12ac23b822702be0a520cac71d11c237a2063cb2b115a2ec40338b9b17461c7473d8413162606547148f5d16aa0fe41388de913e639fc9108b67070a3d6404680c6832b22b45d880670cc62e8c2098ba9032a36ec36684a726bd065640b8663080e34649d28031270e073c313862d001e427494586b5272e3e54243938314aa065418e84b309c9104e6ce85591b8a1e7c2094599871624e406244138ab2104c0338b9b115a2ec45d18e7b0b324e6c50c838301e242844398a6b1d560f7c3b945999746104c0338b9b115a2ec4062806d04ca2e149af8e8726a624c45c845599656199c0338b9b115a2ec45aa8559174609c468589ed13e228dc4df8a190b322d022acc79f1979019e45680670cba0e921f4c52501f64962033c8ad07d215645aa8b851762039ca3d8b13020e019c4dc8d2f191628d445c8f991dbe3d6c2f043e99c5e0fa22acc8ad07d2107e20686db1496039a1f4c8ad17622e141f48065162610345188e7b26be04b45bb8893070e28d451c8d0313b215621f4d42516aa2e144568b13020e0e94331812d13ee019a1d2c6d712550e1e3488be306990d1eab4916e867b27b45018d0f130a2efc175c7fb192507e61a581f884c3086c14a4189870e46a203fc87b0042062403f88ad1f6609846d780e7025a1e64a2e87311eb6363c98f8c8f270a35ec28e86cb068d09860c488ad1f663d6c09d807f025a1e64010887b28ba02042d086cd000e28cc81e8261081a0bac14481192a850bae456808103123ecc7ad8005027501fe03f841e831322b404082a700ff008403f40bda6861cc43cc8d3a80ff1f149ad40218d9a22b47d98081017a0e94010807f0e660bac1ea957d10e204ec2c58d7b0312012205ec8ad1f663d6c09d812d0e72020441d8daf000e28cc19e80bd0f321d9c07386db0272098424a83e917a90cf636688ad01023ecc7ad813b107636bc0038a33025a1ce443d935b0f0e00cca2d87a1144231fc112826117aa0cf441087050f210cf64568fb3025a02047ad813b08ce127419e483b8d9a22b47d9887b107635ec603812c907704b439c8f5b0f0e32948d180210f32406c3b243a5a6b60e9409d888f1f6621ec366883b0e7221c43fc88691af60e0c2c991a304c21a4435a849d1b2a2a6a434d35b074a20ec1658032874b223c7d986cd1eb653b417683a510770f349ac43a58e7229d42c98a3d215e0e923e2c3cd26b21fe44478fb30d9a16841a487c5107604ec7ad86f51b5e39244ef8c1313ea28a437293af10f91bd620c86f51ded20ee1e69359111e3ecc1a48049148602ca3c3c787234509063f489f9144e0902407c1b5133d1f162408b1e887b1ff43e2433d911e3ecc366833d08791c1662b8c810bb20fa221ed1d7087916865c084818db21b3c040808304590bae4bf8d2282ff105ca5141698b422d920b3c48b070a059c0b491cf058e0bb4623848109a6236c6a24169870a20245ef880f1f3e03cc14384d3226247c48ba41678d6e3c940c5817f20fd053e32d8a2f115605a48e7847b058e1afc35b82eb05da053c1c980e514b6115c26c84d302cd053e32d85170a6e1cfc2fb928923da20ec0a7856882d3196c0b488af16c917de2a08ecc82d310ac2fb8a5f084201340778bdf10d20bac382873f01ca296c0b448699e4a3ff464f47058d7e0bac8f68705251205a428b8a5a8e0b039429b90d081df03bc0f345f78d6e1c149eb8f250b16327a2d7ce850a7e1bcc61345518916023c446447f90d20dcc1ba8753001a534a175c6bf058e1adc175847e83cf10842a8416b83be079c0b5440f950214c2142c00d13290a064118f751cd6410c42e8553148902ae026840f01560d6c142896100ea14842b885b90c4d047e08f85ae8157013420785f700ea02ac28b8961050252ac6c84961859e0c7416845f78a4217dc2b8422d915a06c60408961154606c45518b37010208b45c488af17220f345c589610b4e2db4590866314961e7c5b181ab09a6136c5bd8365171a2ab699e94d086cb1ce47738364954702041168b89115e2e441e68b8b0b4e2db4521c4191495175e418871e8b4f22bc04085a7169608b45c4860d12c22c845c8834d14862dec2db8fb315461fe459b8e510b0648d485c85d7007e2f9a551c60d12c202ca521c081172208b45c483cd03562e2a2d3c5a7115e10345c88081045a2e2432e83cd10f21e7c5c54a0b935e34bc50545a7810208b45c485a715462e2a2d3c40d148618342d380fd12c22aae0408cd914d302cc01945a7961202045bd8fb30c1a16dc1168b8914d242444dc8d2f191632fc4ea8a351f8242fc4578b91069a360460685a711d62202554c0fd1b4925864578aa9069a2582551c3cd154525864b08b6d1553108c74a8ee092c325846ce8b0892c32a8c4568961166e32a432e8b7b045a2e247d989a18ff2268443e4aa5a4c622524b0c961154722bc5c8496192c235846468b7a92c326bc513822d1c222e22116c745115a22bc0408b91054e2db41a6822d12c2108c76f8b37284a32c45848b7b1f6635841e3889319162a664e98ea092c30a9c45680e68c3f13fc54c422d845a106479e88af054e0d345c888ad01023ecc05987a50a2a) (ReplayFast.packedGroup 6 0xbc43d860d0d4e029c51a8a33135e32fc43e88810fca118455b8d8b019a185c4be8f2b1eb60f5411240a780f602c4017838300fe02044498c07014d02c630680b30c1a01ec09685b7010200bc203839700fe02c43d382b314dd02c603d807f0d4e21ec49f8d9d1cfa318c43d893f0c1a04b42db822d00fe00bc04086a72746364c24b8ccd01fa4244194841c80f700bc306807b080e32c4059407b835602c45108c83144e26bc03d802f01021834096822d0bfa1b4c0be8df7167502c603d802f022a02c40bec06d16b1045601786a7030a165c39c8e6f157604ea058c0810d4e21ec306888108c200bc096822d0bfa1b4c0738e211cfa52c4ad289ab25d22494707407b93ce00ba01fc0b1034205f201ac0f51106165a017c02f007e0204306812d045a1b4c43d86a701ce02cc0ba8e2106de00d409b861107ea01ec1e6882b04e248d45368beb112627bc40087ff08de28e425184a513ba2144548407b94e2097a01ac87b02ea0dbc36985fd0d4e39f435680db1abe045401a8c5d073e26ac645830f08de320c4e981b0807f06ac0c0879f005e020430686a700fe00fc059873900663d6c0e7853d0a7201ec4498ac310421e4467082f3052501ee3068081030200bc05980331eb608b403f879f0d4e28cc03d8cbf0cd2262c1b18b7c839f1ce4504878f0f260e4411188211086390c4438566830300bc30680e6805f00bc64680810c1a0a647ad822d0da6076c1cb81cf0f56108c01f87390a96367443c84af00f6224c56188210f1e14e42aa8393031a015422c403f8d4e183443d8180805f3234040860d05323d6c11686d30bfa076c0e787ab10f61a9c0ba875f06de00bc4f1803f11ae2e5433483290e8e274c25a429983b6073c040860d02761d24519829905521b4c2d3812d06921ce45ae42a9810206aca39429983b602048738a27135e18343a48a3313a626e41cb87ab0d4e01fc7b2891d2ab60aa45a441db839e18340408d9d03b604b47ad83490e7204ec5ae807f0d4e0f2c2fd829916023dfc58583770e8e28ca1e5cb4916fa3d943fc93e285331a9c14c89a116990a667b289472265076e6ce81cf0f560204306822d0da6108c644807b112e125c14c81db15fe2cd46718b3885330204369813b1efe3d945a68ce31691076e5ec8475070a558417e407b946a28cc6978cbf00f5073ea3d87ab0102183435383a50846197403f8299025a16dc0e782b3234e076c76f947285671a9c38d87331bae3ab49bd924c839f1d1404086a7039e1ccc6eb8ead0fd20f1c5c042998e6208440e781da84230acc64785232569076e57f8b35165e34e44dc9132839f1d1435381cf16022d241e38d391532364a0e7c7450d4e073c06d80dd160e0f1c69c8d931e420cfc4e9883110b21c4a0e7c6a7039e2c1c2fd803f1b71073e1b786a721720fdc3e58a65073e275451a81a708da06c619f8982830b103432e8cba81bf1b4c7208f64819f15ec2bb82db01bd02ee4d58959200901e66d4895a80cf02ec5bb8067173622b45d8807903562e8c09689bf0406033c0d8834d146a02cc9fa8e53042231da067c0790cba32a45a080cf16aa0dbc45680bb16ee019c5cd8ba3025a26fc38e8c430361033e4f3807881931c746554079817601e47ad812d115a2ec45c2940300ce4d7c04d8b551f4e2c4c0c28107019d026e7ad809b14d101e64568bb1170a02eca018b7700ce2e6c0d8807901921eac211834d1a562e8c0ed8b5506520a64899852b1626073c334836311250ca64dc8d2f191628d46e386170a1a259a0edc0bb16ee22b45d886eb01f24adc5548ba8819322b45d8807901762ddc03380b316820ca458980db019239ec0ed40c9817622b40598b4116ee0ca458980db1656019c5cd81b1170a500c5d8807907f60324295879f039e02ec4568bb100f2019c0edc1db11250d8e51a8a0b14710ca619488ad00ce2ec40d88b8517363e9c7438ba28653109405d88ad016606c45d88b8528062ddc0338b9b04ca4e4c0628d2b16aa46cc5d18ba90f3e1ce43c987910a56208437f83d1002d09b60c68458839f20844f283ca827345b46d0409b9eb604b404d822505121e84194873902721e1c33581ef0ac61a82063c83304da27ba05dc0bb018e073c3d08362839f031c05d8413009e2712063c0c70a922caa067cb550f42019c4568bb102763e646948bd1241e28d45c8852b1bc6109c91c87392309031e14e88ad26be2e1405d84131626019c5d880c710420ee439c80cf039e2d541fc8107063a2d9c07b8a750b262afc3cb87e2863b2d6c88341cf9cde34f401940cf817622b45d88b8526be031c1dc88311066033c7038b54819f2e1445681b10c061ce414e841316264d7c5d88067173629f41e283f9020e0ce40c28bd113721294680871f10e23bdc1b68b4127ea25341d580cf116d031e2098b13018e2d5408383f900ce2e6c14e88ad176202ec3068a7d039e28d451b8e531bc634bc72794890c8618fc8218b670c6e219c303860504d21d5c37a898d27ea14443a941cf915a481a063ce070177104c5898067173622b45d88a7d174639ec38e80bb0362152459581cf170a32647438a3504de09ac6ef80c6839f22b45d880670cc6104c2a4804f165602ec5cd8ba30e3a39ec4df8a351bbe343c6f48d0b0a562d541328c650c9a1034062812b27361c0c1c185df1d56))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44dc51c891b0cea19dc4ec8a35121a005c52687130e1e067c7ed859d12221aba0acc74102b101060209201081a336406284ab0716088c438873528fa29ea111c22317f6117c9948479003501062068cd909a221ec116808104061a5c02085611e8e375a2b0c38b1eb2261c0944041881a3364255887b01020e2c1e2842b0ebe00d43018f590082288444084611dce51f497444d189a208b46ee855d81021a5c3698034883b3864a6840138aba30242068cd900261074a554013915e019c017840d19b23d6c32388ad010215842db822d078a10ac00992e908c20d340208e328c8f157431b838b081a39bc60386468abb22b4457866b081a019c017855d1e7a0592335cf5b115e019c01780810ac20d3413346698e7e1f3c0c3845c8c8f261c39f8a728c6f22bc033802f0e1915763cf89e70ab917863138b610c5d174e45585a70da608b4366847b111a19fc34445c782762d9215acd530569169e0408bae8b4b0b1c15445a1a0861aba1f6c38307da47848b742b58c5e0ad4293876329c916663a091e884f309e4107800b1ae9161620283832112291c6a743478cae15d218ac7370e620c54a558405068d15fe29d835a8afb1cd46f84577830215f22b1c5f50d5d155644485548ab322342aaccff05da0b1a1bac3750eb908b61168b8e8a8f12c477e450186861392268c38b1b9d12d639c8289140e2d148d586a101d604ac96f92ec890f1de43be87270a61111e2238a5a886f1994154433b905a0cea01bc5f5006d10761c58f58882711d41c283c1077a105412e41bb8706100445f8c6d09ca04ac0dd4407836a006a1ecc5ed28be1c0a18cc0cd21a90aa618c82a887ab0e2c1ec83d1901e117a1e5c8dd0f8d0abe205838b0a9d07c61aa81f10bda0d6a050c2f305da02841ad858511da0aba15bc4ad056d0ed60c384588723105410841e188020e0c5a284e503760784581411f9ab21c5c323406b80d6048c54e88bf0a8e3e1c32a40ab8cca03bc05581ff023d0d8e3a883a110fd0b3642e895f12250aee3d492d68507203c22b424b8a1a1d2c01c88f882c71084070816282bb0a0c125836309a20b320acc3912a5d021e3cd873118e614943f28d470e5649643318665076a323c1b2815d1012429c1ea808718d243b40ac84970796210466b85a5057505663cd873118e6057440492590cc622c43cd873118e6057492c866302b20ed41b28c07108230b49fb8fd507a2288c7c443d58db60ed21cac0f910e105761ca8cd7010f1e6c29283b51a8e14e40ae82b9010d0f461da879b0a4a351c29c815d05721e521cac3b50a4a323c1b2879b0e6231cc21b927d21da373c07c839487971a4435c8fb3175a21f45138a211bc6320c44b905e876b1e6c39892590cca013c29284371a8e31cc0ae83b518ce0b1c3178e1d18d10ed63cd83b5063e301c1e5415d8a4a1e6c3988c7302ba54342ed95b687971e6c2928d4704a210dc3988c7324fa4e1431789eb2a1a02321dac79b0e6214946a39013043e373a1c4c79b0e6214fc09581290a324a4428243658e6e0ed21b1c24b0f3a48aa154c6270c561484634807484fb35ec28141759d8209f4154817522a90aa615382a88693198c1d24175855205d41a4804f16321e7c5988a4b1692106426d84d3115e22b45978d6f16aa2d5c5ac8b4d06ca2ab45a843498a920aa20bacfa702e90ace2b98c4482eb0aa445682b310ea22bc5188174856732f4154cb47005e09f214ccf75106e15ec14040a7997e252c8d84009917a2dd2000c0090002029a12fc5191af508964248c7c83b7096c86341d386de40220d8c08512a9066631780cd0a0106162bb869b0ce906063ae89a2803b007452d40e98e3a03a20bec5c70ba6232208ac9251f8503a62fe86a713161fe41888a27145232fc8b9878b0416377c727832f06f61434287800d0ff62efc19e89a90e3e208c36a857f188902c654790a509ee01ea053c5b10a25029651381a7048a159204dd1870c2901ee5478cd31b7a465a017c8ad005d01967258e6e8083320c492889711260cfc33a867703a6174c4cd402f805e1834353807b00fe029c020812d045a16dc05280b100ca28cc04d8cbf12960e2c4408d2d0ced0196017807b00fe029c02080a50162183409685b701023ab4449909b00ca439c900813a80cb18340968a27135e20ac0328b3a8163183409685b7045a02041e2887b0d4e388449f80350162224c19f80e9144e28844d78d2f19be56943768c99033103a641086a710fa220487387e508c204ec67f838b1dce103466c80c505e6116414a8d9d002502c6306812d010221ec3538a33197e03a41e340a5810201ec020860d025a029c03f887b0d4e125c9d18a33197e03a40528e21078e24fa052c08100f6010424b93a3005e12ac04dca33197e183403d8041025a16dc05386a702764f5402487330f4e469a020c0410d4e0204017807b00fe029c05884ab00650106020802f00f61a9c040807f014e02c4019840d0b310106353808100f601fc02087390e6200d2020c02f10f61834040807b014e1a9c03f80b1081a0454147829101ce3e9c04d8aab045a03f405280410a721e3c410801707121fe45be40a5814a25a44108f47002e0e2208ac08123d600ca058c081051202c407c8d4a8163298c09d87a10512125c5a281191d622aec39c8a2101ea2332053c0b100f6) (ReplayFast.packedGroup 6 0x1da020c8af00ce00bc00a870d1eb60d34116801316e222b40408e3500821e640e78045104217bc3f28cd109f2273a022c7990e72395479781f924aa1f8a020c0151eb622bc033802f115a020471a822d16de0494020859915861f948c84041915a00544578067005e2dc45b780130e1a0114049829302622dac7ad8b1d02ea010459983f506de4a5439c822d069a10ac0408d1308da1e7c7d387911042088a098c739002a22bc0338f5b045a22b40408a7525da049641087f90bdd03963f285731459011639c80151eb61e7c4b4873905e6008c61690ae808322bc033802f002a1c347ad838508ea3cec17e91f11a12115c2f395610366065c0f480e2804321bc3344015808a00544108041130e0394010839314ea061c0c9818d0faa211c22b81250d2211840408fb302621afc5f5806682634a743644125930e03940af802181ca01047ac873f08a600843f084fb024a44ec463412581ca3d64229873f00421f8427d85890ae6261c0dc838502de17841168045002a208434886c9115202047d9867922ae224a010c04101ca3d64229813122762f7c2e087e5008a005441080670d2200843649235024904c67ac838501ca04c4317862703662d82098c0e51eb211241c28987008a0054020851b0a3e04c403a832102a218ac6f78cbd26ee077c0ad819682a33d6407284490082199c76a815082b7358c60a415190ee1392098c06f115e207a072c0150082056c7ac838501ca1f3422d832722a22ff4098851b0a3e207a098c62f0c4e06fc5b040e5808200540ad8f5901ca0544227851b026201d20a8c987008200540ad81b901ca3d641c28def0cce05440de82ed05e61f5c03a851b07ce22b42f58cbd0f0a215a0dec73f08b61f8462484fb0c4d06e62228bec82a3305c099c88b1dd20b1a072c66300820054072815a808b00540208987008a04cc0c3815a82671964072c517151501160228987002a0104072807507a604cc0a8815b872637f453a4151930e0114072807507a604cc00a8f590e7e146c2c4838507ce17dca34925f1bde15141ad8121188208941ec413381823d6439f85891c59039602289870cb2010417680e50c4e3a74208813190de0e4c27d88a481cb010432c804501ca120c1768073026241a41c98bed0d9104c60208659008a039424182ed00e6261c22482030d910396176845708b621bc1c988a517da13fc26540458cb2005402087c900ba1f349298ef714ea116c022807517be0c8407281310c5a3c6444d86811882056ca4e41318cb213e432686811135039632c86271d3a13e478c865302a25272022c06f2276284a00ac04111aa07c4222804510de0e4c00a8659026501762e08ada802b07c4022845307260e14437804111aa11141798013115e22b437e81330cce04c400a86231bde01c40dc81f306b6163c3ed83e70a86017454d401580260114437804111aa07c41768445072604cc3338131115a1bf422982f301ca18bc0de87db0b12163c03a954d002906f602088d501ca18bc009804510de07c41768445072604cc3338131115a1bf4457845305e61f442e083e700ea06f40f9835b0a860174a3040e5808a03941c94133915e2afc3138f430b8216cc3ed40e5915e2afa022c04111aa07c417680e5055222bc02088d503e211144388739089a1c6c69188ad0cb2019c116869700890396020844d08b2235443887390e36348c7ac81f1088a0bb434881c3058e01d409980e501960f4c13f88a7008b02040338021002608b4020817517b201121d3c60323a218fa022c93f1c420dbc02240e583e2010446a82ed058e019c22684590d22118443887391a463d6400980e502e904ce02088d503e20bb41638067089a11640e180750d22118443887391a463d640098175012a04cc072c0cd180603944568e211cfa0dbc1d341338266032a226c1f1008223547ac82ed030e030403a844d0b7a113e331862c889b010446a8f5902bf03040af444585e60bb407b94ed25160d6c2f290b11436114c7ac41f1808223540f8820310de32e41c942039eb2064c22f41f1808223540f8820308233d64060845e8407080c0f8804110de0e141c987e309f6189c3338def1e32385a101c0412276080c2088bdf0d9110469518cfe83e3057c0f882038b8216cc3ef41f18082057c89d81f114ea49bc55f86c90c5d07c6020807510de311c364815f8cc618aa020c041089e261c43887390e363d640c9822d1a46061c0608445092e004c0ba88af09620bf40f880811c42057c49f41f19d3a0f4c364415f86de4632020c9870082133c0af4041896202044578067056e01041168f590e7e163c22687e30fc2208458d415f802605d42588081008222bc25782b702be125c1c989cf14ea117438d873905da1f3c3ec81f1019603f409980750822388473e820306de0fdc71f4411884a199c374820112d63d0a099c3d30266199c665847887a7196455341f1845a125c634942901ca01d40f885df0bd2104431083d28823170c31183d3a88e1bf20f8cc411c4239f4653893e82bf0e147ac847518060bf2020c2b707a6164435a928b0d1e4a8c17681f108ba21bca9c401380260104498840d082201041c5801310e2198c525815f085d10462558eb9082201041c5887123ce487c0c98735084d0106456804109a322bc03344798cce1ef2111c6d30c06)) (q (ReplayFast.packedGroup 6 0xf4422b4065806613041c5808300ce0d3c95e80650761019e90f82f900de267a02ed32908ae101c22f40338716307a018c39304d900be3ee80a10fb5004e33285dc801f22b40078081006200cc0ba80e7002604ec24e9425084622bc79e8067005e01fc5b58b051e022f44171822d1666084409640338f4a0204009813b081a107c4578f3d025a0e1c0738067045a3ecc0178b6b16e2099c64c8733146629bc0038b328063003c02e80310f3e00cc059838301460a247554033915e019c017803316d60204009813b16660124003828901f228cc6928d4a80bb003c0198175006222bc033802f16de003c0178a6116d60204009813b093a0ddc03f8d29146a28cc7298de31a5e32fc4938acf221a200c38086af1f4e26445828f010c86372491c87f909e6219c4a08511040e1d52019c1ab006322bc033802f02c9003e01888ad010200cc0d5805d054e0494007815107061524989804f0cc62d1426792450a76177c17e8c651eaa3d4ca164151915e019c1e68549238e3334132812b287640ec3668e2926ad003e02e81250706152415381ab010229c45ca8b25001e3b24009813b094222bc03387f90b0205445018c131452200c27a8acf121620c4459400f835601744578067054e2e543fc81250706106465b85490102004c7648581146605446098a29131608b40078e290d9a4e520a8c5492626013c33187510e9e08bc28393831b16201c2dc84cf0ad24ff4666412580ba06ac33188af054e4c4c73e80670a920204009813b02ea03d41bb849d024a2e5459287f907f2326c7648580824b0204009813b02ea12741bb81ab00ba22bc15393131cfa019c2a486111056374a02ec54900262d62019c8ad0102004c02e8a4b08461064019405d915a198c45783a5127d00c6319805d081a07ec3318a25149622bc4568067010200c411681250c2100c6331840d144a004c09d81fb149622b4024838310f22864007803107623974618838c824b019c24080130276180c34b8125105620c45388b950ff2262c8c78a211466249445c8677113205ec21a88b722e504966c985ef146a28cc3fc88010ffe377c4a58a6d172a38f44fe8481002604ec30186970f6d01762408013027605d402e88ad0102127444b8a33197e32f445780670cce22b40098fa70f5650949cc81831432118463c822c80bb1524457804f02ea18cc092805d115a019c009813b010239f4083861306390496009813b149622b420c8048820b05dc02240358c060e9c48c810513f200d2081c083045903d66bd8edd0a6e198463240bd876e0c8a022c6990d2a19e2020c64d0cc2194a01ac7c1136e1efa018c38314d629548b7401586ee07dc081849b02f20f5c6f181dc80270114457806700fe02f40208013002a03d445680811d5a28d46ef8759115e019c4568015008a0104040807f1d5a28cc65f80311e4e057c01a86910d561a5c11682a7115e019c00a8045008222b4040807f1d5a28cc65f8031048a057c51a8de312ba02f4009817506de375440b8611123205441fa86070c0a39f463a81070e020f5c134875c806b22bc0338015008a0104456808100fe3ab45198cbf02be0a9c01a40bd8a9218da018c8af115a00540928f3b0062095c05e8427045900c60338015008a010403f88ad01023ab45198cbf02be10640ad803110f1057e01780151eb63af2018c01300820114033807f002a22b407a80811d5a28d46ef875902b6106451b8e4f1a5e05d47b9804f14623d1c05e88171cfa216c11680311d9e3e6a0adc067005e22b4020815b0cc605920adc8ad0cc6039a098c21d0d090496033802f008238841538b3281ef463c4f6405d8cc61e942ee40458cba22bc022804100ce00bc02e88ad02c901760208045115a004c04080152752205c03380f500ba05d405e822d01ee32f47b981510c2200c4710869125160fd4944836f279e21f417f80cd094a289c5148ab31ca6393c23787b3116503de07b801500260494253842f0dde2d7c23b82e5056e115a092c0130726354466440cb930a0a6205ec015026101764578067008a00547a380f5084e056a022c05d0c6e011402e8f5b045a010400a801302ea2dcc5b88b1d273a27b465f8db709a101de6db8dfb2739017632c8077003e147c85d8a8b017a017445780ca80bb18b4039805d077d032e02086c9084a135a05ec65900ee147c3168a8b0e6a3bdc6f74077a69601dc1c98659002a02f4a14862b019601bc0e18e92819702f4a1480cb0cb222bc46740cb817a296ca1486590c560e4c020801309ae134c24240bd80ee0e4c32c80cb011a31a451887a5115e02f40418348817b430c44d86c9058a01740ed4077a69603041a3404180ee1f9405e873100822a8466840bd80ee00547a384d080ef057c020812500ee02f20afc8af0356049403b8041002a019c03f86630f3e057c041842f01023e9c9a1807300de00d4027892107fa1a4425f415f80ce005407a815b845a22b42f7808082a3199c0e641318aba019a092c041070a11d420c82c280ef0b2c020c041008b00bc26840418356004c0ba870d00822ccc1b78b6b1eb616dc58e801516e608b46b68b6f284a039c58288a90672019c77d8db6808322b40594015808222b4040882b115e019c01780150e1a004c0208f4502ea2c745308f5b045a38d44498a351466377c3be8de910ce) (ReplayFast.packedGroup 6 0x57a008c06506da10fc09287e500220f5c08a8f73027606dc1b78174822b171c0fd927706e204ea008c065087e049400885c703f60dc409d82cb1cb100460328f7302760dbc0ba8011142a11a2008c0651ee604ec1b7817500da080c0ad869110d6060c0b78677129628cc23488ab0022169a032c43f024a04540ba836f027601940c4849108d1062608a81fb02ea0dbc09d87e50311019608a817506de04ec0fd87e500ca06268f7846880cb054408a8175087e04940fd836f02763b7c0d5847506da06240af88ab0b4e373c348836f027621ac0c1812704e24e7403288cb13da28d43698c8b282e0e9c1e98617092e0c6403a41898d22054421f836f02760dec1bc8377025a0db40928183031a21ec3fb87f5080e040c2d38dcf024e227413884c90dbe1b742668a77092e128c70f80512ac2139c0c48192899b21ac51a8a33135e377c65f86170c2a33dc44084e910a513263fa8eeb17d628e447589d9217d045608a8469886a057a1eace7308d229ca019cf190c5e147c0198192836f12ac1eb83d52546508403a8457062e0ba42be8192822b10fc09287e5022a171c1b8813b1156169c200848b06da22341dc86910922124c0a884c928720e9c0abc7d313550456096836d08f612ac50a888d08ae05bc0db8ed50d2222ac2d383b9099604541d381570a01045623d88ab0b4e223450a81b702de0db42558457080204ec08a82e90981132e43586d31b1a224a260ca1103250456348886b058e01d40a883a71abe1b4c08a89aa897f0e9c03a44af832e006c07144a79a123244098449b812604c42b34485832e0e9a240c6d30bfa3fea23cc4410f8e05bc2b9824e88ef0b7416f805088c70e941a6835a87f70fcc1fd90110259117e23286ae88a70fec0964445831a231446189730d5e42fc1ff904e887f1d1422240459296237402286730ce20412022c94b124e10fc3dc82df0089113e13494370459113681f8e97293e0fd2224c66519e5094e4358673088104163e3867505be18240824249929609242bd86748493252c4a68fc306fa05da09cc40307062234a3583bd0926092412982c7027111160c187e7024910d63f48182886714c4139c999133a1fec13983ce814f1a742fe80a6885f1d943b587a9143901e67098d1713da377c676894b11ba28143a887bf186a20dc821885d0af6291410480788853229c3c08846884f435c277442598fa04ac99c44238bfa4304897441f8306049c44e872512850d468fa8351117d0c8e6888de1193101ee367807a80f30cb4191405f8dc601e202dc5fb00bd016602d805880d7007c035430f8a8a0c3a07ac65701e90b163d482c4805f166401742cb8e6a0b2a20cc06f13fd104633686c8881b19b4362401b8cda006a0cbc66d032d066e336819a880f19b436144058cda1652116c68d04590fd6344822c8327064c11643d98b1a08b21ebc6b504590f5635c822c87a71af411643d18d0608b20c5c18b045906460c8822c877f1adc11643b18b0e08b21d3c6bb04590e96379822c870f1644116434d8dde08b21a5c59304590d262c5822c86531cec00f8545141101ee349807a804f009c2dd43238602154a190c37108c501e6301832880bf1b6403c405980b2017a035c40500d50c5632f89ca818f128c063430f8e7e187a02ac4db00a904768a2850a81131e8c04440f5823a03d2162c2c521850c162d7901685fb102c72b41858bfa0612080c0731509000e0018100805300a44b741618f520582015c02b12c90bd6015891685df12cc91840b38df202ca165cd7b06290abe5a282ae85871cfc2fb40ef8cca03ba0a5c40302950a9e2008b0285271ea4ad84291882a10ca08cc79d02310a0e39c90ae81430bd4050427f8d7e3ff2106c30f0419085e406821684db1cf473b42218e620882134c6870459099e345822c849f1a3c116422b913a049c0c181251dd652fc61a42278e6a1cdc09442238b4e049c415818d02a207dc2ff88c512a2266429885c91f6d087609189ba801f3d940038a328013003c0044211801e093a101c00f141d05a6007816883f7003c2d64051801e01420fbc00f0b5507c60078e6483d3003c60241df801e247a0eec00f0999076e00794fe839f003c66041cd801e41420e1c00f1b3506f600793e68373003c97d41b5801e503a0d9c00f2721022e007808a8357003c594418d801e29e20c1c00f174d05d60078b5282cb003c458415f801e2eb20adc00f170505460078b748277003c59f412d801e2c42093c00f174104960078b9881cf003c3d640b38a7610a2051c60322e5020e2b9886d123619d2034cc190b320bcc1ad8c7d00d101fe0078083045a2e0c3018a0f175a3eb433a40698b1e178c52d865480cf1e8c91e4065801e25e202ec06509820e2c041805d0126019c1f8812706960a4422b845f1b4206d40cb4067801e019402e8083012e13041ea82ef06960e2c03380691baa0b541168bad174e1fbc5d0890f145227ec7d0406780ba020c04b84c107aa0d3c03f405d8716020c26080a300ce08ac02e4067a43e019c14140a399aa0e2c26083f100ca020c1168871044e487c14a873b01824e9c040c00f175a2e9c5cc8b29167e36dc5e194d080cb13041c5806507e202045fd83050696028c6e782948147019466a408180ca0e2c26084db07d501fe1d892bc80cb13041c5808300ca))) (q (q (ReplayFast.packedGroup 6 0x87410141e583ca08763cd8ea883cb1f940f28507116907960ad85fb1b8e07944d542078fca1a44353937902bd081621f81251b9e01aa0b8c09300d6007c0a88183111e10fc09287e502e2171c21a815f00ca1cc473781fd9b9e0e4c3cd832883cb320c47c87b1112505c6002809383061f9421f801f00d610d40af8171203e28d44ae89af024a1cc43ce8767045e1d942838253020a088409d81510022079404b809303fa333c4ab815b02ea47e44e441fd8f3a04b4210804d153d07960a8822f0306407c51a895d111e0494398879d034605d44ab812d1bc607f413282b907b603f428c813502c708040b141a3851207f20b8c12504a61cc43ce8765020a044e24b879d0e620e5428c813502ea123c24e85c707260ed2035c7e5087e0494008801f022607940358183024e1c9444e815106ee05c423d888d07a60e9c03a82551386040423182d505d2067c24b845114ee093c51985730795067e0cf886f098211620cfc7a90ecd05c621f81250022007c08981e503060544093837700d63b7c09d889d02be05c40ba838b095610241f588d323ce089c095812908c6487c1ad83d903161504134900f0a0905c6392818d02e228cc53b920d1e42128c1e787170e3e26a450b91b508de03745138a2912ba415c48c89fb075a23141048d7482e31fd43fb818d197e2c5c8da8a170d66230c0b88a77241a3c84251871e82e328d46ef898480d710fc0928011003e044c0f2889d024e05440c185c7040a05d4234872517aa28cc89a8927146a246482b8de3093a06343f687eb03463adc21d82dd05be230c3ae806b02e21aa40cf8206834712743f28461111a0f4c1d3807504aa040416a8441034601ac48888c304c609d491c42078dba17cc68342058b8e10fc0928011003e044c0f28183113a11a40a881270fca0ddc31983c5053a1c940c687ed0fd6081430085ff040e3bac51a8a33147225746ef892711ba27640c7813b088a0b7c3e3821d0942127c13c85cf15cd087623c843b069a0e942318461168a0ab410e90ad111909e61e7805113522aba103c7250d9a1b7c36e820714ee28cc49388dd08ee11e2103c6dd0dbe1c940c68497093e226442f83cf00a225dc4ce82df1aea27e44ae8ddf0a6233dc132820729e6296409d42058e4a24644a68ffb13f228d44f686df0dba29dc6ac8899079e02144bb88bb133a24d413c8cf70a6213a45e441e58306049c2408150839b0e2c737934b098232440f284630a76308a089c1cd0b8e06ac0c18127113a007c0a88011087e049408983c509560e2c1bb8379040a232c092826513c20fc2102c1510bfe18041e285c7031a1b7c36e864f040a266c9c5420582a218040c686dd0bfe1b7c327837700da04b41c584ab0656081416a8337221e115c0af84610d4e4732102c6cd0bfa17fc3008725031a0ebc67b89ed11ba1f1c6ba85731352093c0068191040a0d6c0c9853b07f71cd479843af8d9a17fc300838b031a14ac31a8c2313323bdc3fd813b11ea0fec118908e86f31c947fd8919129a1b7c36e8a3513da29dc41c899a86ef056c1019112822707342e381ab0306049c392889d003e0544008817504e20c6424b84a5094632ac4658d890bfa18042ff85fb0dba27b44f9871f0e32014468088dd1cfe25dc4828d7505aa082454a813b042247744ab8112863306ac0938175273e060a0e6c1ab0306049c44e83190306004400f8151087e049444780490802049c1c18725039a28d47758377040507361c181cd06ef307c1ea401f803e11a218cce8302e9096e1388e78820b1cdc75140c385aa2a5200fc43f024a060c00887e5003e11ec44683bf0da6021c0938ead146a377c7fd860302b614a4022c127030606ac0ef939d04ca05d42558e6f0716089c1f8401f830610fc09287e5020a011409383b901861b4c0928731111a1184245848d193e04ec29387650ed61e74117825b003e18bc7d580cd112608441d740c38e62171c44684610916327c09d85270c5e1d943b580cd089e1e7411783b11f5605d410883af2079011608285c7087e049444780110fca1dbc022888d0d8e122c2468c9f091e133c26f80490a4e18bc22783b10186112409640c38276060c41a85c7026e3c647c791a107ea0bec06186cd10e23bac4d68a3502ea378c18c40458da6060c41a87250ede04142e38011031a1f944468ead08c21fb43f58ffb008a28ca18cc49d07ee27bc608826502b60d5c23141058b8e10fc092818300220b1c248813b0fca0414093800504a71cc43ce88e8820b0efc36982c705fe124409d8691031a1c9441a87eb1b7e28cc493894b11ba04144a687b90af20114129846510bd0b2e043812683130f4c25f411baac2129a08ad01d0ca21e04223411186de171c02e817480d71fb43f586ae80cb080c0ad85a7239e36fc34883c6802310fc09280650022045423481fb0b8e0dc409d82cb08160df41bb837f02a204dc1b6818d09164c9405f85850836033412883e309ce14743fd806b1206056c101811107620e9c227411190d61a4c6dc89ab18f62494829867703a2044208ac06506da10fc09287e5022a05d41b7813b205611d420b8a0d26220f8c0388469111a126c24284a6822b019421f81250956102c1b6811b07d50046008843f024a01941b681150b8e07ec1b8840b02764284078878c822b00443f28435239e) (ReplayFast.packedGroup 6 0x740ad91830c0612ec0f788f91dfa1c74093401d809a1f9401d801d024e29446cb90652b6e30f428385690c96457a029c5a70276063404a81250fca05d410883f300a6018c0c183b91d6607c407081810bfa180c369815b1cbe36fca5c803b146a28cc51b81270456377c4a588dd1c9e0cbc18080ca830301343f2816d02a219941df84490c4e01d42838369064a3d9c16982c913be1e8c1328c4d1a16049a0b6c18d0bf618042ff815b0076049c284833d19da237483287510dca08dc0c0911c81c30dbc4a688f911ee40c45018a3313be27ec42e8dbf17aa1d443f987c10dca350411b85d080c708440ba8095024a169c029813b0fca0fcc5ef8063102203bc0a8816d07a603820b6c36f031a1f942fe86d30d260ad4093803b02b605b404f8f1100be252c277894c856b1c744158ff881c303bc100804d01c20b9c32f8309056a4ed432583f485cf171c0c6815b040617ec69481f70c7228d451b87a31a5e393c8de909105ce0d64086886510ba22dc2f988330e3d07ce10083d301c105b64dc8a331b7e22e40c183c917be4244077815080a7205c0de87a300761ce40ad820302be0f3409d818d0fca014c0b68ced197e33e443f8d8110063c9c03083a1132a3afa0b6c867137228cc2548f2111720d7438c83c908722f4c3224053902e057c026813b06de1f941f9917d02a219940b68a031466224c69488b91042171c24b88d500a60b4c1ac836910ca207c2f885bf0ae105b66768cbf06c503860c58c4f038a03841a5822c82bb197c0268309064e05b41ad801d037e25ea04ac1f302ca20240f980950652169c0ba813b07ee04b46338201091e56dc24b817502760fdc096836f04220fcc02687a9006a25ec0a8835b064e056c10185fb083e0574044432983e6169c404818302ea04ec1fb812d18ce08041dc848f0fca0fcc272888906b22064185432782420c22185d03d1126174c2e343098cbe08620f9c8ab012a05d409d83f7025a1f9410895b7061207cc63e83670f523cfc3b1830a83e71f941f98211012a05d409d83f7025a30f418495b7064e0da41b384e306b604840f98329109e1dd2193c7e5042202540ba813b07ee04b461e830906620c9c1ad915f05262072193c1ff1cda0484193956303e50cc63f28211012a05d409d83f7025a0c24adb83298b7e0c2e02687a915950c260af8103121e28ac4ec8a271a5e26bc34b817502760fdc096836f0e8a08440ad860322e6004c03d8150812b1f9418488ab02be05d409d83f7025a0dbc0818097012a1d1410887a905720544185884b1fa90c2e34985fd009a243c51589d91452393c5138d2f135e025c0a6917306b201ec432815b0be214ec32f856e86131d143f2817504220fcc2d3813b06de0fdc09687a9057205440b2880918ce060c1dc82011112099c0ad82031b3217ec6d283c7146a28cc19980fd021a1a944d790570eea0bd46f94267809a025c01d853b0cbe049c0a68f350ade3ea41ac8c510be2176c43082670012280a175c497093a139495185c683631b7c36e889110c60c2c6a081b106610b161a4826883c7123c09a416b824207fc0f1816b074a07ca15cc66507d100768f2801c856b197c0b68c51045a35548148568854b0e1c3ed427985d63432135c6170c3a17f428381030ad240b42d3425388663442124c18b0459058e7e68dbe82c3013428c816302c1087632b8807260a14fc742804f0ad216e42ef85f88373021c01a818d03060044093812d02b606ac2d3882304061424aca88cb297228d4135826f054a24346ef8e3d0006264a0ccc8230b4e056c09682030a12565446594b9146a09ac13782a5121a377c0a38e3d000500d6043852506ca1ea40a481b90a5243b4066819915c62ed43b487e518ce08bc63480350306049c09d815b04061c9441188ab0b4e3ab451a8a3312ba34bc46e87bf0ae626d41d5852b10d618ea01ac0870292004c0dc852921da1ea42928199176a3c6457187e50306049c09d812d02b61c9441183f702ea22ac50a85a70b8e565451988dd0f7e15cc01a822c833306e429490ed010e052400983650e6a0ad4634942918ce22340cc813b025a0fdc0ba84cf135906660dc852906ca43b439a8c6918ce0ad404381490f5214940c1813b040606644ac8c831b7e01aa0dcc21d03720592120c18302be080c779421d8f5214943bb8bb510de354c3178309192906e604381490276004c0af81030306049c096815b0e4a180c0dc805d02ea0dbc0838b17123226e41208fb48373021c0a4815b0c06049c0c187250b8e55dc0dc403586e2049c0c68183002204b40ad82031046180c54387250069004e3d48087009a004a0a4c1490f52149440386910e5621bc1a38d5306ca1cd40608657288e14ac29d94290ca21b3410e815f0cae0d941a387a90e561cd4a148651288e14ec29280fb1aa621bc403869102921c2409d812d0b4e040c61e8c7d08224be47ca83670b820b140ba876d09ca0dbc1fb822f08c2344a10ec89d112628d45198ddf197e08745d48e13174508765f593d508c20adc22c420783260fd2102c5fd031a252c1248fc30b8e07960b7845c83431cec2a2850482e30a24350409387ee04b2035c8ab0b4d007e2fe86751f8615ec28981a10b61004600885a7086a22ac0af4011840a10fc0088183003e054403581710276081c092809303ca)) (q (ReplayFast.packedGroup 6 0xe9c39282690d9a08b409d848b111a204c09287511a1652e414f8043035508b61d381270f5e004408185a7009228cc46e8f750ae608b40b782690d9a22747358a3913b228d46ef895d1ca608440a887250b36091c2e391cf1026049470087511a1652e40d5822f04ca0d6402684210591091e493818d05b60b7c7ef8da7088a230c22f8eb68093040c2d383a70f5e049caca8dbf282e056c366849704d216d41d891cf111a171c24584db207a0124a89817484373bb42d342198f5e169c1dc8d991fee28d42e38e53123239241b781ab14c605d2108c6bf089107b628b8152826b11d41c283c1077a10548f88d08812704b40ba80931d1e04ea098c5a70e621e6c29f8793043610b41a98821002204c4108815f03da28d410c817517ba2f54449889504aa171c3698497026a11ec0c5845a843314fc2168821071233d20f6c7310f3614fc3c9821b089604b4216835312ba07b41c4929b0ca90846398879b0a7e1e4c10d844b025a10b41a98d81144e26bc4ae81ed071219549218463054e569409d41ed845e05d45ee895704ae04ea0f5c0110306169c093889d1dd61c949c68ae7107a1efc73586df066a13c4207408d9af64aac04641c990de1d0439f8b26829b02440d583f928a604b4617817e822b1a745ed402390420ee44158023024d02261a5873f0fb501a6251883f04ee2a92031c73d1cb500760ba813b06de063400e809304220fcc026808902be04542d38103029a05442fe869d00c618cc01d812701d204943d481630392567c8b985c700221ccc42387dd00d21f6a0e4c1270e361c940c188470fba1f6c03490e1059e0b441b3849482c707fc193406381120fcc1088093022a169c0a6810302be054434e813b031a04dc0ad8203014a44b41d188811c3632fc0fa89b900c502964d58c8b135e31ec4e980a4829b024c1088665029a057615d8034829b04542d381030112057c34b8093042201340ba813b06de063400e83f3024a1fe44c58a27145228847298ddf1c9e24940a686330076365c093836706221c748328bbf045e08dc8b984ed0592182c1328278829b040c0af8697014601fc0f8871d0ae60e3c093413384ce057208ac089111e059204bc5fd0569022600e814d193e22340e48093042201341f98089058e0da404b831706ca1e8c79f40978422024c00e80891156169c16380ef039204940a6817507e60404117809703fe045438d871d03e249bc1f78126822b084404980891156169c1df86d30d220724092817502760dbc08a815b0c06463448c81630c72125c4e385c71c1e04ca08ac03b029e00446d68eac812f0efc36982c706d2199464f804d28660bac10c81ed112e460c51a814f1ca600440f88750811322ac2d38151039204940a6821101260074026817502760dbc1f981eb07a601d41b480890076197c184836503ea040412380970d9a045204bc211029a0f4c03a801d07e6024c02683690392022401d8365020208bc09281271056197c0b58691012e224c6838a350be2394c4d78ddf206a09aa04bc21107a601d400e8101048e223c64f816303ee025c1528ce506b50226108814d07a601d41b4888f0392327c049801d009a0fcc0ad82030bf6058ca81808903ee0d9415cc2a519ca0d8a152c86f0e7e064c22e409787a601d404b84ad06c621bc6234089809a1e8c54f8739050647b41ad80891cd907ae34886d30bfa103415a82010382049c3ba803b01fa056c02f80988393053464f82110126007409d813702ea0fcc3a282930f520ae4455807502a2169c0ce8201111a1a441e981c10da63cd43ba865f01fa056c04c83c71a5e0a9444f414d80e601c4108814d0f46072404981eb0422053401d815b0756080c3d188ab0b4e01c402680551e4a058e0ba813b06de060c0f88162829b07ac0388211012600741f9814d06f2080a0a6c1eb0126084400e83f3029a1ea445583a102b60eac8e781f6875717ec2248150874301c41bcc27f061213844464365a1c254c2184c65f009a4134184414d824e07ac45585a700e601c41088093003a05d409d836f07e60d9415c8135111a054439984df09c2060c0a68377012e05721b2c1eb00e60844049801d009a0fcc8de84df111907ae45585a7042200740ba813b06de1a4435f83a70b7216f40a885fd0da60d9409381eb056a04943d48e4c86cb1b4c0a880930422013400e87a3007622d42b5815b024a14ac02f8a8e83d7049c35f8151074e05d409d836f030622ac24085a6812b0a0c1a4925d045a09a40f5809486c70bb445282b707a243620d8c1b111290d7635486a508e61c544c0434d8d4a257c30e43378e62391a198c2f310921f72194c15f0276171c2338c7902050bc64718f230eb9008e01187390b321f6c1c3834b06920adc1ad92a300610b9e41985d685a73cdc79085d711250a9679b8f21112620c442c42838e72210c15241ef8fb60d2403a40cb874e473a00ec01d0125028e051815a812705d4049813a812b0d6c178828280a7043c0868050803b014c00e809529b9018e301869320a6185c07e86f0803b014c45583f304220254029810302ea04ec1b7818d024a1f940af81d713161a5c5138a211456394c4d78d2f124a2764031801d0cca197c0a8815b00fe080c058917c80c7057c0818697131628ac4ec81f503fe136442390f8803b040c0268f350432) (ReplayFast.packedGroup 6 0x141c3078461192e223408b818902860da40fa84e5055a2d14231853b05862f12129cc83189a483478f825283631c7441582b512320e743838a05146a06c2168c71d10561b4c2fe8693012e3fdc26585c702de2852152c10102a2169c09d801d02ea0a94093882b05a2202439983050692171c8198a35135e257418782e905260622187c15107ea04b2182c6d3112628d43d489af0eca0414ad28519025a296c0b042d18b4e049c415836f031a049438e8097056e171c24e903313de28d451b82751ca6257448c8e4f2b4e413c46185a0812f1b4c04b42a5820204ec01d81510b4e04b412a86d32b4a26ac6fc81ee82031ebc2d3813b031a0b440a78125083600740ba836f060a049c415871d0cae087c1df8889058e1b4c17f8893056a28d45198a370c12377c4938e0b1c9e2614117904302020d4c17685c6843f09fc64f8657024a201c315888d0a0e06fc3f290650b8e277c641903283c310041c182a503c105fe0bf936b043e30ba184c48b057d062e23d8c67111208040c581c485d31084446848f09c20c2212ac739061e1e8c29f83a5184d032e20b93111026032a0cfc47b095628541c5818b0866319c8e7818904aa0ba40cf4349901209240c483a706c502a61df82d11fa6327c293834901510f4639988090f361ed445a95991086148c28c8a1d080a1f82172c2d10069064e24588090e663f4c92e84930b6610320c8ca15071610cc0c5819118ce473c0c483d105ca0ba41ad81930a6a0fea0f1c7330f52566412a81e287eb036c16c895708c20fd21c3c48b02360e1426984592ac2062c86a8c670312473a12fc18929ae096412f82a086c71ccc1b1838708310fd67e9822f0d221e246b8435184920f4c14141e38312078c7e942d18e662024571429b85a20a6c12a8188853711ec3d482d111120624082836913860a6c0cf84d308f90b4623d83f505a22232055c7a301550d161a292c284bb0b1c79240e3a3e2038c12e873f00e61f84206834a84c30d4413091f4854b0a945a2854e81e7122c07983bf1e490fb61f68f5d0ec102f605f932504fe4e5c05e41e188020e0c1528b4503c2462496142a58e7247c467282a5185d0e8e23183a2886712ac88742c5824637ac0b18ac70afd09de13b8c9f1e49028623d84ab142a0e2c7738c47221e0bcc05081910316064c1ad8bdf00ea1cfc3ed85ed0589061e50a8f19030d107e24b80f92355106e155865718122d142d2853b00de0ff459e42c9877e145c1a5844f0c5d0aae20486572a26479c16483fc84f7102413d418787162854255847b1dce311c1638f250c5e145c0c3428397be1ce48e78283074e0d8c03a41f388f607ca0d0c73910e235ec754834b0a8a06842ad8040807f1a4c79082d3055600fa207c5fd0d2626921fbd01f104a125c0618c3487d311ec77383e887e311ec1c2824907a60e9c03a82ed188e34242698d6a87d30e145ec8c472ac2104a1edc3bf04910e4e11e89cd0b523afa148c55104da425c1e983a70a660a42047c08f061e2114231435d86ba260a187c26d212e152c11492410696093a0f7c7a31965046e245838512ea046c6a2408f882a122c39c808f0aa202241e98d7b267e07ba15cc34b061e141215bc24908f60f4c1d38bdf00ea0bb41b495030571092623d888d1e4a09241a583870fa20e4c15b910e879f1ce471b88710a8a01020e4c48b082a072479280f31eba3e3413e433f84fe03d414343058f461ce4182402188f6156446a85551e4a008419f910f08b202840f68186867f0e4c29c8d688427369c109922081af0f1437186ed01ae0cfc24b899b235600121e5c10d14ad09a66df901f0d9a125c134831b299d0f2604c815a803f1a4c2fe8617031a080c10a801e876b1b540e58712875f09943ad42678da2099a1d5c57323b50e8e16283f507a601d210ac6a50e5d00fe2fe8c8b007d0736483838b1cde1cd41138193039a081c23184bd25f9073644581cc816f06340ad820306ee1dc4aca8d31016e28d451989af1a5e23747e08a8f1cd61efc29682150aed00fe4a58617007e3f0a162c3a705890e86286802b0eba05dc34f86e11f850e3637385cf0ce90e2629f8f1c84f71ce43bd4213842609ea1b3c15102b617ec1b343799af6373a1bac18b00e90d563d78bdf17fa11640b78187259e19f20f7cbdf03dd068e398879d0c5227241aa81a286cf46b4096436586e60dd2045c20302b61dbc081808b15a60d662958f1286a70dc44718177128a1c2c38043278b1e07b218bc34b03d90bae44b8893092e20842ac41e58d220b1c445867705da0792167cf191bde248a0dfc6270a2e14840df8f19059d0b460c58c66859f4a741c9822d20d622320dfcf19059e06fc24191a10b490b3e7928c4f059301bc2d242778d7e09e413b862a84f309e431542bb880a1f8a152c8a1147d09e6227844d0c4d09de1a4844e829b0f1400e848b029a2232135c28f0719099e36a871e845b206c11642579baa063409281830022049c4118078848f3a14960884d17e108b603a82c70c5606fc446415d8cae0572067c7af002206343df80cf0f8101260ba85c703f648a2004c0090da60122004c1270f5e22741088151002206344498a331296237473582d5009200242fe869306da186433b85c702de11ec22e4049824e1ebc00881030b4e012451988dd1eea15cc51a8ddf1ca6)))) (q (q (q (ReplayFast.packedGroup 6 0x4940108011030607c403787a302ea00240ad83b91b3228d45198e531bc634bc46e86e50f82023c210804d04221994077892100ea141c1b48eef0ea9023e00482030ede056c0c6812d020e372419c8f9b0c0e0efc5778551029a083c8ee813a80df05d4004820302b601ac0a885fb111e369410c81070276010c09640218f4605d445585a700de0084021804d04221994077805512422f7c03a851706d2540c04e854a804300240ad812d020e00841df83db029a0c742e340218012056c00b8bd11042125c24e80210b8d01be45585a70f4605d400482030ede04940ad818d02a217ec0069091226618ec086812d0a56010c026828b027600741b78047056e171c694849d0c7228d451987230e4222dc6f189270eba24bc910891504260cd413140478a560634349803f1792246431c8507138e28d42e383e708f6448201fc4f7116e19d48ab82d2801b00240a8820302b626e46978a351a52171c01f82b68013002424585150012122c006833f0cae09fc9929557272e1692020c8dd0dc900360208009091622ac2d38125082a18cc14e8151008604b408d808f024e01bc02386cd001a4c94aab81392ac2533c127408f8012105402081f1115604942d383b902a2010c08d85c7025a060c0c6807d02ea07ec81e8a35146628e448c88dd13b217f461a829105ba0b6c2a886cd0d2242fc4c140418012010405e833e80830494004848b1156169c20a8633053a054402081270086011c15b800d07064c94aab82ef2ac20e8a006c5a70b8e0494093871d105605440c6817503f62f540348a35146628dc6ef8919226a393c68889850bfe0034a888222808f20ac36980970d2648cc449404182a2002445585a7096a1ce42a881750d22010c04781ef126604b436985fd104209944498ef7146a171c4d78de301be185c0a09220801322ac0208025027600240238151058a060c0d181270e4a1b1c2048745053a169c1dc8011031a04b407085c706e23a2c0808a35146628dc4ae891911ba393c73582df05ba0b6c4618929129e090c1b08a590ac62182080c7a9120e3bac44a86cd092e544c39a85370a3221c432a87690a0a155c09583e520520f6417d856b06b60b041ab40098082169c01283b90306004409d801d02ea0dbc02381010f52044c21080090cbe0a4c03a820103ce07040994113824e1c940a8817506de1d1414e85a7031a04b408985c7093a40f44f78a35146609d44ae891911ba230c4ab8e6b12523d02089c5a7024e1c940a8817506de04b4745818d10f610ac14d86cd08c636fc1958a35146628e44ae88dd13b2255c16c8e6b217e0c0c1ae410182a205d41b785a707721e74398826d1266099409889ef0ed21d9c40a8112808f0b94020c1250b4e00940208151053a0044319813b031a011c03e82c5024e04b407085c706e206c430085ff04a6277c4d589d112b2045c47f40e1881211ec2558a150716234c8f3910f1daa50cc17c406f824a060c008818d045636fc72f94b9065a0c0451c850f13b242fc4894047824a169c01283b9030601040a881f1002218cc09d818d003a05d41b78047024e025c034850901c205b430085ff025a0cf403788fd0dbe0142023c17506de0544092829d0b4e06343b7803b0f4609b429f812d01b63a2c02386cd08c60e946138dbf065606b41a7886f0e7628d408080ad12ba378c82b85c7148210f49104101895a443a023c53f212e03f4114824f0ae60a2c372804713f224340a3406f9b7e397c5198a39206e276485f88de8083183409285a7004a060c008813b031a010403e82c5024e0aac24b84ab09662d14a0b85c7248a28d45198a370d9a118c729894b11ba393c197822b1cbe569c16f829880831834092802503e2169c0c183b9002218cc09d81750082049c070865704fe327c08083bf045a087c446806f08420602080c0110306049c284818d04ae1b4c30586090a62232c4cc82750ff5010601d8125004a169c1dc8183027601041df86570c5606fc13c4041825a05d42d386d31b7e28cc46e8c3505aa195c13f8c710a7e010464f80fd04520b8c22e85c6804b00940808733024239bc0d94121820200940d586330b4e04ec0c6801d02ea0dbc090815103660d2436985fd0d260f44093882b04e2224c65589ef146a28cc39384a51bc6377c4a591dd0efa3f0c2e2838d016a09ca090c025036604040a7880908f6473c16386c105da0b3c1a34101804a040409081510b4e04ec0d9847b071601b4050840f025a26acad24121820200940a781870365040609d80250356049411e85a7003a05d40d9836f02020544090812704e21c74a918d0a8243169c01281b30202054400e813b0356049411e83510da617f434980930cbe14fc0a183ef0242194a0a1c53f0e720e2413281f90fc615cc8148d550cea15a44e3804712760ac2080c175024a06ac09d814f0cae0f3c093882b032900962d3813b02020a9425a81271056009416281510b4e04b40f181572b49009615282c502760a942d3810102a212d4093812505a202842e3837110560a74319818d025a036c0d886010bfe094c4ef89ab13a228044ac8909069a009408bc0db0d52296485f861d192e08dc36e874d00a235641978a36804b302425a81272b4e180406d80a10b8e0dc438e8409078a0a74319818d11fe153401287e51202230c11b87531a36) (ReplayFast.packedGroup 6 0x80c0ad818d004500be1ed847b111a0bac34882c714660eac45240238e421c8c01182d3131e22dc1e589b91a5e33b44ea8392804728d451c8e531a5e27641e582850725008623d836f0b0624643f28a3505d5006609d80090356049411e85a7001a00440c181f11c9236b44ef8d991b7e31344fa815b0d9a3a140f5400d915600643a281510276000c0ba836f031a00242d38021004a056c101800d0d2619bc64c83d1024d008600481b30306169c00c81510276000c0ba836f003a00841bb81270f360192010c00302ea04ec00c85a703060dbc00481ab003a008c093802121f5008e0018019001207f2010c1510bfe18040ba836f001206ac0c180c70022049c022831904e214244f689f3094a014438c8d0111a208c446c895720f90066455812502a204ec00481ab000605d40c685a7004200940ad8203036617ec02d812d005e07cc5ef82830046049c13892611a16006425184a513da14bc4b1871e805f17ec1b7869300be027c7898047007e020a010c1510276000c0ba8009003a169c0c181f1002206ac092823d06de06341dc80c71ada39246d690371e42224c30085ff13d2280c36e80511942130c52080dd1165005e3918750800700240018017017e100412883d5002e22ac2d38021030600bc3698dbf146a26bc0019325019a1894020c15b0c0640040a8402f8042060c00880171156169c00180bf04b2094499280cd08020e0c24580090356062473983d5111a049c101881311961224a5c82a30331008600b88ab0b4e000c05f825904a24c9406684010706122c7e986250d2206240a881930bfa103c64e40179156000c00485a7002e0ee400881830042056c01786d31b7e28cc46e81b30716373c219810b024d00be00481cd036500862d38017030600441dc800300123664519894b11ba06cc50a838b032205bc2198ce905aa1a4c73582cb02a1005e09d80030012009400681b30b4e080c0ad80030e6620243a2818d08f612ac50a838b188e2234017816f0d220b1c41084cb02a219bc8e4400d80120d240d940039156049400485a7001a122c05f822f00060ee4008818303e236b46cc889502b6125c0dd834529e5000e2d3800d0706002405f822f08024c94245812503c2049c415800302b602f413083ec80071c74066848b001206ac36c8893146a394c4d78d2f1bbe537c4fe8e3d29ee005c9b580f3025a000c52b401782a2312c6bf8db8801b169c0928009035604ec0d9838b08660b54006815b004a0ee40c18e492a3630d2006c13b0b4e049400481ab001a4fec0c1400d824a00240d980a10c06169c50a816f071611ec09d800d024e005c0a88693081e017c67489d112961e0c51980d6802f11ec2558ee70716311c0c386650b490036050860308f612ac773838b188e1b6450a816f10560ad469584cb02a21a4421b8186801301ac00b800902b600840a885fb001a060c1dc804102ea0164093877f0f3a04ec00e806586de056c0a885fb111e1d140c682031b32369451a8a33190619bc087810d020e415c493833301761a4c35286a9025a033419085c70316019202cc0090e4a05d410180491ff63b7c1b7813a808300340c1802102a2005c004815b0082049c08c8aa902e1010600b818f027600340c1802102a21d14004815b0e4a0104371888f04361a4c1e34041802e063c09d800d077200240ad802102a217ec101819f1fee171a006c02102a2005c004815b1012080c02081270f3a1b6c19b810502ea0034848913301fa05840964041802e00241018733101200840a8815b008205d40069091226603f409687a9020a05843b24041802e0024010820302a21d140ad818f0276078c34983c719310086172801780d6005c0c1801100d218340928021024e00240ad80410dc6060c00881271056223c092871d031a086c465822b00f2397c28494b9146628dc1078335060214b44a588dd1c9e0a02020c60d02b6080c6cc8e5f0a1228cc7018040802f01a401081271056005c092818d00120a74101806f112628d451b8e531bbe393c8e58265012e1f945ef832f033a1c7402c82cd0e9d025e1ed82c901d60efc755888c80df002403481250042049c41580170e3a056c3018c991d0e0c8c51a8a33146e0994297852d1ca6252c7279043129a00240ad8603040610241b6806f0276122caab8f9f04b901be1b6860d031a0dc423f83650b8e08bc4d1847b095605640f28355111901a601081271056049438e800902b605442fd8069002201bc0c140698012056c0a885fb0042049c41581250e3a06341018d2b1cc60adc29685c71fee224c15a813b146a28dc51c837f06fa010c72989af1bbe393c4ec875d025a3f048e58059217e1c0200bc06b0042049c00b8183104600440ba81250012056c0c6829d040636644658069297208ac51a82750602377c1b08e3d129e254c4a080391ff501be69580b6802f01ac0048125004205d4093815b105601bc101801700861994077813b06de023c1df83db04ed023e30182b4802f0024101817502b604b40838017077e0f6c0e485c705c604ea037c88f0042049c092800902b605442fd82031a560adc0fb4021824a00240ad818d0ede0084455828914c6169c2e3806f0022060c0f883b91b320e5407c8a330e7a1cec6a592eb11ba02b424b80fd0dca1f0490782df15dd01be13d802180d6)) (q (ReplayFast.packedGroup 6 0x19c0ba853900c612ec17b8339006204b402680548047049c4208025024a040c4c58a271bc61bdc0118174803300943fc81031316289c0178a21124a28a44fd8e4f1ca60634306832f19ce419411b80190532060a00cc0250206262c5138e5319ce08dc3fc90650e3a28844928697031a183400c815b00be180c6748a4509d6246405c82848033040c01286970ff2262c5138e531452393c510871d065e339c8328e011bbe2efc0d58507046e00bc51589d918fe378c0c68a51187a0064237846707360b342e39173104201bc305860911c6229c0ba80510e021b340e5905a80331ebc0818025031a01e42e3802514a2195c037817506de006203cc37122e6238c3e1863c801f0094233800f16fe107c0ba406f8716335417789b08007000c120406b80060ca2034c00308210196001840680bf000c03f405d8006017202dc0030101016600181d68093000c0f440458006070a01fc003037900ae0018a9a804b000c0af40198c4e18b434880cd0031008e63883af0711005e0018125002e06f4001815f02a2040c34e81270e3a1fe409d878b10fa289c72989af19ce0a5c001815f020644b40a84017800604940af87f902a204ec0c6876f0d4e21f45138a211ca626bc6978925002e007401181030bfa5694096802b035608f44e690750ea2080c0ad90a509dd008e011801780060544092815f0ff21a9c43e8a27135e04ec01281032b4a00fc001815f02ea0dbc004812d0ff21a9c43e8a2b13b2289c697818d005e005c0d5803b040615940ad403f80060544092815f0ff21a9c43e8a27135e04ec01281032b4a04b4022802b035600bc00b402b8f46276a012c0030b4e04940af87f902a21a9c43e8a21190628a47278a27135e394c09d818d005e00ac0ba836f1e420092015c00302be049409d87f902a21a9c43e8a27005e169c022801703560e5403e87390481005e4ae8e53047a005c01540238b4e007409281510276008c5138a211ca6012401f85fb00fa056a024c003003a04ec0af81ab036653441c58c070305011e0f8800d11f100fe53183950b8e1c6ca8f40259e6e002401f8024808b000c0af87f9027611bc06e84dd03ba298c0d5402b847a2734614802a807f1acc08e8601009500be236823f2095009638f82e70b9a3c6a011c00302be1fe4a2d887f0b8e1184255838b0046377422b89df03060b544fa91268047000c0af8a631bba06aca6881828043000c0b2401987523164442400d80060dc4088400988de1ac406e839e8007003400c88ab0042169c184812d0006080c36980f3077e0c4a001c00d003222ac01085a702ce171c00181751eca28d46f18625001205a424e81ab03f60fe46089107212a056a010c00d0032189400680191156122c001800900460efc44681750022060c09281f10b4e05fc0968021030600240d583bf0b8e09e4544865702b500864128385004209a41178a3312ea237426980c30f81008e0c181f1024a004400481ab000605d400c800d0916169c3698dbf29720afc51a8dad025a34bc6ef829f0672077c0ad8e5f0a0e087200cc00d091600640118fd304be0034245801900463f4c34888ab0b4e054400481ab000605d40c685fd0da600940fd80d90b8e1e6c24e86391eca049c3948727146a28cc51c8a3b04e220ac6f18d2f1bbe252c4ec8a9324721df44608677016a07441c6805104e6121c1a082d70ac900960a8800302ea003400c88ab0b4e008c36985fd09163f4c3488809070a269415089ab13a224dc11780090356185430b87130a0e033445a8d45024e0fcc20b8271025a04fc1584023801a006445585a7001206ac00181750306008c2e3903d146a377c9ce81270f360c7c6e74023830600640a8800d1156169c011816f004a032c1c340258d261b4c7e191571b7d008e1c2848b19b6129c4c4401982a200240d5800302ea06340068125003222ac2d3802303f6171c012803f008e049c01782030089011e41580c8808b000c0068151003222ac01185c7031a05d400481ab024a169c012803f02d23d9451a8a39135e34bc4ec8045026e0f8434881890c2e1c4c17f81a50aca00bc0ad4045835605d409681a11b52056a01fc8ab0b4e00240d5817510ce17ec0ad802f024e20ac6cf9032805f002439c81a107c2105c43888891af63aa415c80890ab6157c0b583ee804b1a4c2fe86d30c723d945198a371296393c460867702f605e445b88f105ce153442e835f1165008e00c800d00120e14011824907e222240c483d3082e40ac12680e31a89008e00683850032122c45585a702a21a4c2fe840f1356306c45585a70da605443498385026a35140b784171f860fa44a584972775006645581f1030600440928151001206ac0018175031a00342d383b90032008c0fd85c7093a376481e91af0be617d451a8a331b5a415c89a82330aed008e2458385004208bc81583bb0782558454140219b5a1d44a8d83f68033054400481ab001a122c00186930bfa1b4c0248dbf2972397c1c28a3306be143c46e922d04090036455800d0012169c00c802110121ccc05480250da6056c301802f0365008600c85a7001a00240d5800302ea060c1dc80211b7e0c2c36983be804328d46ef939d059500662d3800d0c1a04ec001817506de00240d58125003200940d9815b04060f6c0478603024e1ce4010802f0fca) (ReplayFast.packedGroup 6 0x54400389ab1916029463d89d3013204f4389400782a2056c30180250016001cacf89b913a601ea009c0050006049c01281030d2e00640ad8603005a1ccc1018009003a04ec009812d00fe06ac57180bd0fca171c8c78a97137204f404c4013851a1ccc25b801305fa022c964890715d50066004801d000612dc1f9801902a2009c01281030d2e002400e813b025a01fcad281ab135e01bc51381b4804f404432f901d177a03ac37d84fc8033009400181030d2e002400e8005013a06d4513895d0276171c2338371068e149432b815d019a201c54581ab075a01a403f822f0b8204ba002c0250006040c34b8127001204ec092871d13160c443c58a210732141c002815b0c0623e2002c13b024a040c0128127062208f40d58017001200741628009003a12dc1f995130cae2f92001c127004a169c01f882b079a000c0a8800502b6080c0548d92800b000c0a885a71056002400e813b0032009435380050da617f40968a5311250066012800302a21a9c2d3882b001200741f9813b031a00642e381b3036a0dc40038467058a019c5138a2913a628cc02491cd025a26bc4fd8c971ab2483436684971132429438c8c232a2625dc02d80790696060a00cc009003a01b403f80970355000e2d3882b0012007409d80250032056c1018d931466149400385c70956009c34b85ef0c06000c3f28df50e6610ba013c0250276169c0ad8d931466001c2e38cbf00120074013807f037206ac399804710162b8a013c5250012007433280ad01f602d200cc5a700120074019815d0365003625b91aa8013002401081030276009400c86970e8a00a421a8183001a243c5138a21145626bc49289d9004e05442fe8d5f1a6e4294096844b0406017c00f81850af611b417a82351a2500a60108009108200643988103004a009c0a880290a8e1b3405389b90f3610b43c7835902b500a60108103004e05442fe8009108200643a280250276171c03580072b3e289c4dc89d3135e01ec216815a804f00240438018801300643a281270042040c09d818d004a1a5c02a81510bfa0024215802d0052056c101800b1356029449290b9016e33a40ba84611945002e101815b02a217f40128697031a292402095ad214a002c8c78a2d1372274c2cf80b109d645f41b982f480171ffc4008061132a144c0058145151a009a016c13b017e0092014c0210c660024258810300aa05442fe80250d2e0064093813b031a1ccc01481ab005a04b46af89ab191626bc62689d3144e1e0c487809f0fca266419d833118fa229c42381c70e3e09bc243402d8042040c2fe87330206009434b89cf062a016c04786cd01c900a60048021020601540a885fd004a1a5c00c8745024e04ec14e806f02ea0dbc014812d01263a2c05b8d5f0e5211b44d58c8b0c62090c5f089d301fe24a41da878303a61c5a014c00900420064258865f0f5201340b18847114e269c29b89ce80130084081805502a217f4012869700321d14093813b031a171c0da8371000e119c01680a12b3e289c51080091372274c50180b701aa1c9c3928729135e31fc03d812d05e21fec0ad8945010206ac11c8029136600dc0bc89d68103063409387290e4e1ff449687fb004a04ec0038a03053a0b14106863102ea0c1c1818865286217cc47940558042040c01286970032049c09d80810176056c3018055017f10d40c1800d11f5015600c80210206049c04080bb02b604ec39980bd035602fc0968055013a05d202ac33912da015205fc0210176040c39980bd0cca1ccc2929105151601a485380730b66186c3b540bd82b6040c012801315c604b404e87e502ea463c5d940bb824e00840818025013a05d405d818300ee05240d540bb8042273c28f80bb068e195c40381c107f902ee4e7851f0cb62a2c853808e810300640108103004a1a5c093813b031a171c0da8371000e00b45138a21140608bc492808102b6080c02f860319d223042b9891902f205ec38d87270e4a1ca429282f10ff6060c3a1876913ae1f943d4885d006e06ac1af87008103009401081030d2e04ec2e380a1019a0d1c00c4047a546020417680468153056c01285a7015204ea05bc0db0d4e22041cf8a2710d626bc60640b5804a012443e84610fca10bc02340ad8d224412019c82b004a0e2c2559201086a17bc0198907063649f432b82a881531a9c1e340a186e2297204fc245015e46d4359406f8812234c02e84b700de31f4964409da402017204bc4ab00de54541ec873500b5023e3998331096231f4214408b896e102c02e806d071648441468ea7052a211c46a4089896e102c8088ded01d5020e34e8bbb10f902061ba942080ff114c09d4005826e00941e2806d0b8e00148798007053a127c2508a3307fe483438b897080f320d439290571aea0b7c3ae40678a6e14ec5a2951480b714dc798405586de096a019c06d09560e2c7378907036e1cd4113820700660c3477c8462808f12ac70640318d2e172c0be8c44805f075433a40238b3e13ac61d8a4480330094092813b0042040c4c58a21002e00640938023008e016c301824702b5008e00b81250276008400c8127004a1fe4081898b144e00bc51089251a5e394c0c6860d0e722104011805f0ae6287c3f1802b0b3600c411e84dd1d7e11bc2d8403182b6210439c81030356022c6b487a30a96))) (q (q (ReplayFast.packedGroup 6 0x8400280070012040c012817503061c9401a8077035500260128021017a09940028435020603dc0ef4007824e00140c187250042001c004800b82ea056c092810300f60122004c0250042040c003815b0c06049c002818310461c9421a805d017a171c13281df13da32fc46e8b1700120dfc1be80ce800f00943198125024e00140c188230e4a10d401081030016001c0108057011204ac04d8025024a049c002818310461c9421a802102061a5c464878b0be2141c0ed4007804a18cc0928127000a060c4118725086a00840818007001705d40c680250d2e03a446482bd0f1617cc2fa844309d21752003c025031a060c21a810300ba011c2e381510bfa1a7448781af14421b5447340058042049c0028007009e002c012818d020605d40d58271002e05440ad8203006204b41fc810706724acc4de89c11a5e44bc057893d1cfe069c9019225013d00c639987450356040c09b8055006201b403580b10962030c06280bb00e601bc060836b00e213940ff8196806300940a8869d0c0605d42e381fb296600c44878115231e020c51387291372274c85e89af042a0bd46e34031831a0094a5981510d3a20043ff80970e5205dc67489c71296246c4d78d2f13a628ac87a8564802f00940c6815b0c06005c101812d0d2e37241fc81071372270469792b3231e39fc4ea88010ffe489422a809f1101002e0278127000e06ac002802100c20134081806500c604b4012817507f2040c0a885fd04e2171c0fd800b00b6243c08a8a2714521ca439389af1bc6393c8968a930062034424c805080b7063401281030e661f9440087ff012e1ca439381771a4602b428c805b0ed615cc117867b138e26bc619912c80c7040c02a865f00c6019c40590a7101a0264100807f012a071426a819b0159019e031865f0e66040c43880ad014202cc048851900b614dc2c486fb0bf2019c03e80690ca6066c2b4807502aa071204bc025031a1ffc40087e50bfa1a5c655842312322084417846b138e1f6c359857304ce19d2030c04f0e66001401fc03f10e1013e0108127000a001c092871d01ce013c024c02502b604943fc817502061a5c02180a3025a01240fd404f804a063438e8175035609c408186330d2e262c074878b144e05442838ddf012e3434027852b0cae31ba003c0070e660182048cd23015a1ccc3b58bc109f208943264007824e04940028021000e056c0ba810300f7003c0968043804a262c77d8338800f0634012871d02ea040c319869701d21e2c0a885070cae00fc3168f59019900160038025031a00840818697096e015c1e28127024a0c443fc898b0e3a28843c589250a0e010c0d580e7047608cc03d815b00be180c674859f09d645cc0bb80b9000901ee091812b009e211c453864b0c9215b2021c025024a00840818697024e1c743c585071316289c697805701fa12dc040807b07ba479c1e481290586010a01ac025086a024401a81fb022a0542031c06b0e66015406280bb016e162402d406180c60292023c0610cae011a049c025031a049453f88050d5d005634e801510f901ce03980670125006e081806d0e72035c42080d500b2235405a84c500350236036806b00c6031c05480a7011a0ec40f640c3895a0bcc06140a7814e032a06bc06d0e7221042cc80d480070874001408d811a000a06ac5030005033660180028197104c00140c99a42000a063c1a900050316506800281872a5400140bf8296000a05ed223000502ee9888002816f0f8c0014005800a0e0205ac7bb000502c66578002815b35ec00140ab8442000a054c2870005029ea838002814b073c00140a19dba000a04fc00508e102765868002813750ec0014099a56a000a04bd3050005025691d8002812745a400140919dbe000a047cc8f0005015e02b8002811731b400140818802000a03fc0ed000501f61db800280f70e0c00140798776000a037c3bd000501b61c2800280d711d400140698766000a033c2590005018e20a800280c3100c0014055882e000a026d21300050126001841708ea040c65784b1152a47c41a183c309ca03b40ff84ae808f000c1c18a51098e479c963842507d5004e00980028033000c048831700320762021c00313620a9a01fc0f5000500ee1c88002806f0de400140158fca0052004c6a3001100ce0818020805b000c081879b0e62210410b8f2f23fe1e3c2ec853d0a720aea014c0030f36001c6e78ea9004f00ec12a4023a3be000a00ec0030f461ce44208d6900c614e413e40198e7201cc1eb8094802f000c07886650ae900562fe809a8027488c02b800301e20f7c9d3400f8086000a005c6d5002900262358884800f1ccc72c8002800b0e5c001c009003a000c00586db000a04ec00587450042040c001800f026e021c0a8820302b6009434b818d014a001a005c0030012007401281250016040c34b898b144e28847298925001e017c009800d81f20032009c025024a1fe400b860d027606ac72489cd02fa008a007c0090dee0072005c025024a1fe4004801d000604ec2d3800b0406004c03f81ab14c6003c2e340138016080c2d38125002e002400e800307e604ec01280ab035606cc20e80c519b20abc0c1828f064e52aa005c0030012007403e9075000b01fc0d54003801204ec0c680250006040c34b80050e8a00640ad82030026) (ReplayFast.packedGroup 5 0xc0ad801b022900260078021000607c40058021000a004401280330006056c301800d096e022c040801304d6027410185170566054a001c011004a00540078021031a00cc00381f1024a000c0a885fd0d3a165c464878b144e28a42d1850d1ca6393c4fd8dd128fe30d4579832d060e002410485790856017417081751292251401c80850e221ff4084817301a623ba004c00f004a00cc0088015031a049400181510d3a165c00381f1144217f42e388e7002a00940c680330daa06ba001c021000a4b044268002800f00540088025001e0084019818d0012049400b815103e21a743c5850d0b2e289c7298dd10fe228844928d2f0bfa20a44138115041600640ad801b00ba05d4125837b00a61c643708de7000d006e0108005031a00cc10585c703f60dfc00683a1047606aa00cc033004a00540078011002e054434e8597144e394c0928dd103e20454105878b0a1a28ac4ec8829104e208400c80210066004401285fd016212c40b788a70d9a020a00cc025000a00cc0a8869d0b8e07ec1bf907500a204b436a919c8007003c012803303e2049400185070d2e1e2a00bc0150022005c5138e53104204947b385070006003c0108d2f03e2002c010803302b612dc8f9808a800700840028a4f0005005e01280331316049200ac00f03050046008800f800a0324002800f005a005c0ba85a70b8e00643698f65146a28cc4d78cbf000a009400787390f36021c00a81508033005c0ba85a70b8e0014012800f0e721e6c043802902a2056c90e8d28801f0014010801b004a06340048021020604944c58697144e28844d78d2f124a00640a885fd003a003c0ad8203001601042138a48801f00940028021024a1fe4081800f13162884492801d003205442fe88410e7214fc1c4885503f215cc3ee8c4500b216d4366807517f23bf419284b909a647f403c401d800a210437b9537051a017c45185730116352442a4019804a00140108103024a262c510892510821ce400b8175007e056c02f80430ae604b41c7802b0b821122007c005003a001401d800f01920012007c5c7001e04942d3801902ea0094615898a803309ec002401780460012007c5a7000a009413d802702b605d400b800f025a041c00c808d02a2401c6c04019800a0024012827b02ea009c0ad800f025a041c092829d0b8e00640fd81510bf600bc5ea8a35146626bc6978919197e299c3208bd3132e012c049402f82b605442fd812d020e04944198831005e378c697891924720d9c2188d14805f00940c68a27146a3abc08f4017804a00143f287f901560492004c76f0009001e012869d0bfa00bc33d4005824e)) (q (ReplayFast.packedGroup 3 0x2392006c005001e021c022400b804a003c0028033002a001c0048003010e054434e8e3b1456276451089251452393c51389af0e621d1405f81ab18aa007c02240098066008400a8025000a000c04381510d3a17f43cd8731007a10b429f884d0f2634dc283808f17ba351a003c00500061e6c39888210f1e14e401b40038066009400a800f00420634001815b0c06001c0f881250012054434e85970f16289c5148a211ca6393c4fd8dd128fe30d4104800b0856017461f817504962512005c00f002a00440128033000e049400481510d3a165c51489fb144e394c6e88e4f28fe30d41968a21124a07c43c588c90b46) (ReplayFast.packedGroup 2 0x1004200140198011004a0024001808702a217f4058816f0406020a000c011002a00140128033031a000c04385c7001607ec0a88009022a1cb434e8e3b144e415c0ba80071192056c5148e4f144217f43a2803b0356315400685a305ea05dc000810d01a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476393 : (runProg 6 (evenMask 217) (s2476393,get4 s2476393 0) p2476393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h32 h44 h48 h52 h56 h58 h59 h61 h96 h100 h105 h112 h122 h123 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s2476393 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u56 Z2768 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 Z777 96),Z3826,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1402 96),(R u57 Z2074 57)⟩,⟨⟨(R u7 Z296 7),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z926,Z3937,Z926,Z926⟩,Z1514,Z2306⟩,⟨⟨Z478,Z3422,Z478,Z478⟩,⟨(R u6 Z1060 6),Z4017,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1682 65),(R Z2431 u112 112)⟩,⟨⟨(R Z604 u5 5),Z3602,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1237,Z4127,Z1237,Z1237⟩,Z1879,Z2623⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2806,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z828 65),Z3873,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u96 Z1418 96),Z2156⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u128 Z3246 128),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z953,Z3957,Z953,Z953⟩,Z1550,Z2337⟩,⟨⟨Z507,Z3470,Z507,Z507⟩,⟨(R u70 Z1099 70),Z4039,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1730 100),(R u57 Z2496 57)⟩,⟨⟨(R u6 Z638 6),Z3663,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1280,(R Z4155 u60 60),Z1280,Z1280⟩,(R u6 Z1915 6),Z2682⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2843,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z866,Z3897,Z866,Z866⟩,(R Z1454 u61 61),(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R u65 Z399 65),Z3324,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z989,Z3977,Z989,Z989⟩,Z1573,Z2374⟩,⟨⟨Z539,Z3517,Z539,Z539⟩,⟨Z1132,Z4061,Z1132,Z1132⟩,Z1783,(R u121 Z2532 121)⟩,⟨⟨(R u70 Z677 70),Z3724,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1320 u122 122),(R u70 Z1951 70),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R u56 Z2883 56) u64 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z896,Z3917,Z896,Z896⟩,Z1481,Z2259⟩,⟨⟨Z448,Z3376,Z448,Z448⟩,⟨(R Z1025 u5 5),Z3997,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u128 (R u96 Z1629 96) 128),Z2393⟩,⟨⟨Z569,Z3569,Z569,Z569⟩,⟨(R Z1184 u32 32),Z4084,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u100 Z1842 100),Z2583⟩,⟨⟨(R u71 Z717 71),Z3776,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1359,(R u71 Z1994 71),(R Z2751 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2784,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z798 1),Z3830,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1406 96),(R u57 Z2081 57)⟩,⟨⟨(R u71 Z302 71),(R u128 Z3198 128),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z933,Z3941,Z933,Z933⟩,(R u96 Z1519 96),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z486,Z3432,Z486,Z486⟩,⟨(R u6 Z1071 6),Z4023,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1698,(R u48 Z2439 48)⟩,⟨⟨Z613,Z3613,Z613,Z613⟩,⟨(R u121 Z1252 121),Z4133,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1884,Z2633⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u56 Z2810 56),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u65 Z835 65),Z3877,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1425,(R Z2165 u105 105)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u128 Z3291 128),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z963,Z3961,Z963,Z963⟩,(R Z1558 u32 32),(R u48 Z2342 48)⟩,⟨⟨Z516,Z3488,Z516,Z516⟩,⟨Z1105,(R Z4045 u60 60),Z1105,Z1105⟩,Z1744,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z650 6),Z3670,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1292 u58 58),Z4160,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1923 6),(R u100 Z2689 100)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z2847,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z873,Z3901,Z873,Z873⟩,Z1460,Z2203⟩,⟨⟨(R u65 Z411 65),Z3331,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z998,Z3981,Z998,Z998⟩,Z1579,(R Z2379 u112 112)⟩,⟨⟨(R Z552 u44 44),Z3524,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u71 Z1146 71),Z4067,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1798,Z2548⟩,⟨⟨(R u7 Z688 7),Z3739,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1328,(R u7 Z1965 7),Z2727⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u57 Z2927 57),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z900,Z3921,Z900,Z900⟩,Z1490,(R u100 Z2269 100)⟩,⟨⟨Z454,Z3384,Z454,Z454⟩,⟨Z1035,Z4003,Z1035,Z1035⟩,(R u1 Z1644 1),Z2398⟩,⟨⟨Z577,Z3575,Z577,Z577⟩,⟨(R u96 Z1200 96),Z4089,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u100 Z1847 100),(R Z2591 u122 122)⟩,⟨⟨(R u71 Z726 71),Z3783,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1370 u123 123),(R u71 Z2002 71),(R u56 Z2755 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2788,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z806 1),Z3835,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1410,Z2124⟩,⟨⟨(R u71 Z310 71),Z3231,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z942,Z3945,Z942,Z942⟩,Z1525,Z2329⟩,⟨⟨Z495,Z3441,Z495,Z495⟩,⟨(R u6 Z1077 6),(R Z4029 u60 60),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1715 u36 36),(R u48 (R Z2457 u44 44) 48)⟩,⟨⟨Z622,Z3635,Z622,Z622⟩,⟨(R u121 Z1260 121),Z4138,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1892,(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u56 Z2814 56),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z847,Z3881,Z847,Z847⟩,Z1436,(R Z2169 u122 122)⟩,⟨⟨(R u1 Z373 1),(R u128 (R (R Z3311 u112 112) u120 120) 128),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z975 u52 52),Z3967,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u96 Z1564 96),Z2348⟩,⟨⟨Z524,Z3501,Z524,Z524⟩,⟨(R u7 Z1118 7),Z4049,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1768 u36 36),(R u121 Z2516 121)⟩,⟨⟨(R u70 Z661 70),Z3712,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1298,Z4167,Z1298,Z1298⟩,(R u70 Z1938 70),Z2701⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z2854 u120 120),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z880,Z3905,Z880,Z880⟩,Z1468,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z425,Z3339,Z425,Z425⟩,⟨Z1002,Z3985,Z1002,Z1002⟩,(R u96 Z1618 96),(R u48 Z2384 48)⟩,⟨⟨Z556,Z3546,Z556,Z556⟩,⟨(R u71 Z1153 71),Z4072,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1831 100),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u7 Z697 7),Z3758,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1339,(R u7 Z1973 7),Z2736⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z907,Z3927,Z907,Z907⟩,(R Z1502 u32 32),Z2283⟩,⟨⟨Z463,Z3390,Z463,Z463⟩,⟨Z1043,(R Z4009 u60 60),Z1043,Z1043⟩,(R u1 Z1653 1),Z2420⟩,⟨⟨Z583,Z3581,Z583,Z583⟩,⟨(R u57 Z1223 57),Z4117,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u100 Z1851 100),Z2606⟩,⟨⟨(R u71 Z732 71),Z3789,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1374 u123 123),Z2011,Z2759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2801 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z814,Z3854,Z814,Z814⟩,(R u96 Z1414 96),(R (R Z2141 u44 44) u58 58)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z3235 u61 61) u64 64),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z949,Z3949,Z949,Z949⟩,Z1545,(R u48 Z2333 48)⟩,⟨⟨Z501,Z3454,Z501,Z501⟩,⟨(R u70 Z1091 70),Z4033,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1722 100),(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨(R Z631 u69 69),Z3644,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1271,(R Z4150 u60 60),Z1271,Z1271⟩,(R Z1902 u69 69),Z2675⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2819,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z856,Z3885,Z856,Z856⟩,Z1445,Z2188⟩,⟨⟨(R u1 Z385 1),Z3320,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z980,(R Z3973 u60 60),Z980,Z980⟩,(R u96 Z1569 96),Z2362⟩,⟨⟨Z528,Z3509,Z528,Z528⟩,⟨(R u7 Z1126 7),Z4056,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1775 100),(R u121 Z2525 121)⟩,⟨⟨(R u70 Z670 70),Z3718,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1312,(R u70 Z1946 70),Z2710⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u56 Z2862 56),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z889,Z3909,Z889,Z889⟩,(R Z1477 u125 125),Z2252⟩,⟨⟨Z434,Z3353,Z434,Z434⟩,⟨Z1009,Z3993,Z1009,Z1009⟩,(R u128 (R u96 Z1623 96) 128),(R u48 Z2388 48)⟩,⟨⟨Z561,Z3563,Z561,Z561⟩,⟨Z1163,Z4079,Z1163,Z1163⟩,(R u100 Z1837 100),Z2570⟩,⟨⟨(R u7 Z704 7),Z3762,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1347 u59 59),(R u7 Z1978 7),Z2745⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3102 u122 122) u123 123),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z919,(R Z3933 u60 60),Z919,Z919⟩,(R u96 Z1510 96),(R Z2300 u61 61)⟩,⟨⟨Z472,Z3410,Z472,Z472⟩,⟨(R Z1053 u69 69),Z4013,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1670 65),Z2425⟩,⟨⟨Z596,Z3593,Z596,Z596⟩,⟨(R u57 Z1231 57),Z4122,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1866,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u48 Z752 48),Z3805,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1383,(R (R Z2061 u112 112) u120 120),(R u56 Z2764 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2770,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z787 u112 112),Z3827,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1403,(R u57 Z2076 57)⟩,⟨⟨(R u7 Z297 7),(R (R Z3182 u61 61) u64 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z928,Z3938,Z928,Z928⟩,Z1516,Z2311⟩,⟨⟨Z480,Z3424,Z480,Z480⟩,⟨(R u6 Z1063 6),Z4018,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1685 65),(R Z2432 u112 112)⟩,⟨⟨Z609,Z3606,Z609,Z609⟩,⟨(R u121 Z1246 121),(R Z4129 u60 60),(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1880,Z2624⟩⟩,⟨⟨⟨Z35,(R u56 Z2807 56),Z35,Z35⟩,⟨(R u65 Z830 65),Z3874,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1419 96),Z2158⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u128 Z3247 128),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z956,Z3958,Z956,Z956⟩,Z1552,Z2339⟩,⟨⟨Z510,Z3472,Z510,Z510⟩,⟨(R u70 Z1100 70),Z4041,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1731 100),(R u57 Z2497 57)⟩,⟨⟨(R u6 Z641 6),Z3665,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1281,Z4156,Z1281,Z1281⟩,(R u6 Z1918 6),(R u100 Z2683 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2844,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z868,Z3898,Z868,Z868⟩,Z1455,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨(R u65 Z402 65),Z3325,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z990,Z3978,Z990,Z990⟩,Z1575,(R Z2376 u112 112)⟩,⟨⟨(R Z549 u44 44),Z3519,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u71 Z1139 71),Z4062,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1784,Z2537⟩,⟨⟨(R u70 Z679 70),Z3733,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1321 u122 122),Z1952,(R Z2724 u61 61)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R u56 (R Z2884 u52 52) 56) u64 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z897,Z3918,Z897,Z897⟩,Z1486,(R u100 Z2263 100)⟩,⟨⟨Z450,Z3378,Z450,Z450⟩,⟨(R Z1027 u5 5),Z3998,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u128 (R u96 Z1633 96) 128),Z2394⟩,⟨⟨Z574,Z3570,Z574,Z574⟩,⟨Z1190,Z4085,Z1190,Z1190⟩,(R u100 Z1843 100),Z2586⟩,⟨⟨(R u71 Z720 71),Z3778,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1360,(R u71 Z1997 71),(R Z2752 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2785,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z800 1),Z3831,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u96 Z1407 96),(R u57 Z2083 57)⟩,⟨⟨(R u71 Z303 71),(R u128 Z3200 128),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z935,Z3942,Z935,Z935⟩,(R u96 Z1520 96),(R Z2326 u125 125)⟩,⟨⟨Z487,Z3433,Z487,Z487⟩,⟨(R u6 Z1073 6),Z4025,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1699,(R u48 Z2444 48)⟩,⟨⟨Z616,Z3620,Z616,Z616⟩,⟨(R u121 Z1255 121),Z4134,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1886,Z2636⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u56 Z2811 56),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u65 Z837 65),Z3878,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1428,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u128 (R u96 Z3294 96) 128),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z972,Z3962,Z972,Z972⟩,(R u96 Z1561 96),(R u48 Z2343 48)⟩,⟨⟨Z519,Z3491,Z519,Z519⟩,⟨Z1110,Z4046,Z1110,Z1110⟩,Z1746,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z651 6),Z3707,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1293 u58 58),Z4161,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1924 6),(R u100 Z2693 100)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z2849,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z875,Z3902,Z875,Z875⟩,Z1462,Z2214⟩,⟨⟨(R Z417 u105 105),Z3333,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z999,Z3982,Z999,Z999⟩,Z1586,(R Z2381 u112 112)⟩,⟨⟨(R Z553 u44 44),Z3534,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u71 Z1148 71),Z4068,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1827 100),Z2551⟩,⟨⟨(R u7 Z691 7),Z3741,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1330,(R u7 Z1967 7),Z2729⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u57 Z2928 57),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z902,Z3922,Z902,Z902⟩,Z1491,(R Z2272 u112 112)⟩,⟨⟨Z457,Z3385,Z457,Z457⟩,⟨Z1037,Z4004,Z1037,Z1037⟩,(R u1 Z1647 1),Z2399⟩,⟨⟨Z578,Z3577,Z578,Z578⟩,⟨(R Z1212 u120 120),Z4113,(R Z1212 u120 120),(R Z1212 u120 120)⟩,(R u100 Z1848 100),(R Z2592 u122 122)⟩,⟨⟨(R u71 Z727 71),Z3784,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1371 u123 123),(R u71 Z2003 71),(R u56 Z2756 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2796,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z808 1),Z3837,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1411,Z2126⟩,⟨⟨(R u71 Z311 71),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z945,Z3946,Z945,Z945⟩,Z1526,(R u48 Z2330 48)⟩,⟨⟨Z496,Z3443,Z496,Z496⟩,⟨Z1079,Z4030,Z1079,Z1079⟩,(R Z1716 u36 36),(R (R u48 (R Z2458 u44 44) 48) u64 64)⟩,⟨⟨Z625,Z3639,Z625,Z625⟩,⟨(R u121 Z1261 121),Z4139,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1895,(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u56 Z2815 56),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z849,Z3882,Z849,Z849⟩,Z1439,Z2170⟩,⟨⟨(R u1 Z376 1),Z3317,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z976 u52 52),Z3968,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u96 Z1565 96),Z2354⟩,⟨⟨Z525,Z3503,Z525,Z525⟩,⟨(R u7 Z1120 7),Z4052,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1769 u36 36),(R u121 Z2519 121)⟩,⟨⟨(R u70 Z664 70),Z3713,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1300,(R u70 Z1940 70),Z2704⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z2855 u120 120),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z882,Z3906,Z882,Z882⟩,Z1471,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z428,Z3341,Z428,Z428⟩,⟨Z1003,Z3986,Z1003,Z1003⟩,(R u128 (R u96 Z1620 96) 128),(R u48 Z2385 48)⟩,⟨⟨Z557,Z3547,Z557,Z557⟩,⟨(R u71 Z1155 71),(R Z4074 u60 60),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1833 100),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u7 Z700 7),Z3759,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1344 u59 59),(R u7 Z1974 7),Z2738⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u128 Z3095 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z911,Z3928,Z911,Z911⟩,(R Z1505 u32 32),Z2294⟩,⟨⟨Z466,Z3401,Z466,Z466⟩,⟨Z1045,(R Z4010 u60 60),Z1045,Z1045⟩,(R u1 Z1655 1),Z2421⟩,⟨⟨Z584,Z3582,Z584,Z584⟩,⟨(R u57 Z1225 57),Z4118,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1852,Z2610⟩,⟨⟨Z735,Z3792,Z735,Z735⟩,Z1375,(R u56 (R u48 Z2019 48) 56),Z2760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2802 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z821 65),Z3861,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1415,(R Z2142 u58 58)⟩,⟨⟨Z315,(R (R Z3236 u59 59) u64 64),Z315,Z315⟩,⟨Z950,Z3950,Z950,Z950⟩,Z1546,Z2334⟩,⟨⟨Z503,Z3456,Z503,Z503⟩,⟨(R u70 Z1093 70),Z4034,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1724,Z2488⟩,⟨⟨(R Z632 u69 69),Z3645,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1274,Z4151,Z1274,Z1274⟩,Z1905,(R u100 Z2676 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2820,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z858,Z3886,Z858,Z858⟩,(R Z1450 u61 61),(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R u1 Z386 1),Z3321,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z981,(R Z3974 u60 60),Z981,Z981⟩,(R u96 Z1570 96),Z2363⟩,⟨⟨Z529,Z3510,Z529,Z529⟩,⟨(R u7 Z1127 7),Z4057,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1777 100),(R u121 Z2528 121)⟩,⟨⟨(R u70 Z673 70),Z3719,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1317 u122 122),(R u70 Z1947 70),Z2712⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z892,Z3910,Z892,Z892⟩,(R Z1478 u125 125),Z2253⟩,⟨⟨Z437,Z3372,Z437,Z437⟩,⟨Z1013,Z3994,Z1013,Z1013⟩,(R u128 (R u96 Z1626 96) 128),(R u48 Z2389 48)⟩,⟨⟨Z563,Z3564,Z563,Z563⟩,⟨Z1164,Z4080,Z1164,Z1164⟩,(R u100 Z1839 100),Z2571⟩,⟨⟨(R u7 Z706 7),Z3763,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1348 u59 59),(R u71 Z1988 71),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3158,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z921,(R Z3934 u60 60),Z921,Z921⟩,(R u96 Z1511 96),(R Z2301 u61 61)⟩,⟨⟨Z473,Z3413,Z473,Z473⟩,⟨(R Z1055 u69 69),Z4014,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1673 65),Z2427⟩,⟨⟨Z599,Z3595,Z599,Z599⟩,⟨(R u57 Z1232 57),Z4123,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1869,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R Z760 u32 32),Z3806,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1389,(R u57 Z2067 57),(R u56 Z2765 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2771,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z792,Z3828,Z792,Z792⟩,Z1404,(R u57 Z2078 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3183 u58 58) u61 61),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z929,Z3939,Z929,Z929⟩,Z1517,Z2317⟩,⟨⟨Z481,Z3425,Z481,Z481⟩,⟨(R u6 Z1067 6),Z4021,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1687 u105 105),(R Z2433 u112 112)⟩,⟨⟨Z610,Z3610,Z610,Z610⟩,⟨(R u121 Z1249 121),Z4130,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1881,Z2626⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u56 Z2808 56),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u65 Z832 65),Z3875,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1420 96),Z2161⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3257,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z957,Z3959,Z957,Z957⟩,Z1553,(R u48 Z2340 48)⟩,⟨⟨Z512,Z3477,Z512,Z512⟩,⟨(R u70 Z1102 70),Z4042,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1733 100),(R u57 Z2499 57)⟩,⟨⟨(R u6 Z644 6),Z3666,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1290,Z4157,Z1290,Z1290⟩,(R u6 Z1920 6),(R u100 Z2687 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2845,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z870,Z3899,Z870,Z870⟩,Z1457,(R Z2196 u59 59)⟩,⟨⟨(R u65 Z405 65),Z3327,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z991,Z3979,Z991,Z991⟩,Z1576,(R Z2377 u112 112)⟩,⟨⟨(R Z550 u44 44),Z3521,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u71 Z1142 71),Z4063,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1786,Z2541⟩,⟨⟨Z682,Z3735,Z682,Z682⟩,Z1322,Z1958,(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R u56 (R Z2885 u52 52) 56) u64 64),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z898,Z3919,Z898,Z898⟩,Z1487,(R u100 Z2264 100)⟩,⟨⟨Z451,Z3380,Z451,Z451⟩,⟨Z1032,Z4001,Z1032,Z1032⟩,(R u96 Z1634 96),Z2395⟩,⟨⟨Z575,Z3572,Z575,Z575⟩,⟨(R u96 Z1191 96),(R Z4087 u60 60),(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u100 Z1845 100),(R Z2588 u122 122)⟩,⟨⟨(R u71 Z721 71),Z3780,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1362,(R u71 Z1999 71),Z2753⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2786,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z802 1),Z3832,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1408 96),Z2117⟩,⟨⟨(R u71 Z308 71),(R (R Z3209 u122 122) u125 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z937,Z3943,Z937,Z937⟩,(R u96 Z1522 96),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z490,Z3434,Z490,Z490⟩,⟨(R u6 Z1074 6),Z4026,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1701,(R u48 Z2450 48)⟩,⟨⟨Z618,Z3632,Z618,Z618⟩,⟨(R u121 Z1257 121),Z4135,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1889,Z2639⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u56 Z2812 56),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z840,Z3879,Z840,Z840⟩,Z1431,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨Z368,(R u128 (R u96 Z3297 96) 128),Z368,Z368⟩,⟨(R Z973 u52 52),Z3965,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u96 Z1562 96),(R u48 Z2345 48)⟩,⟨⟨Z521,Z3495,Z521,Z521⟩,⟨(R u7 Z1113 7),Z4047,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1760,(R u57 Z2506 57)⟩,⟨⟨(R u6 Z653 6),Z3708,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1294 u58 58),(R Z4165 u60 60),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1925 6),(R Z2695 u120 120)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z2850,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z876,Z3903,Z876,Z876⟩,Z1465,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z421,Z3335,Z421,Z421⟩,⟨Z1000,Z3983,Z1000,Z1000⟩,(R u96 Z1614 96),Z2382⟩,⟨⟨Z554,Z3543,Z554,Z554⟩,⟨(R u71 Z1150 71),Z4070,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1828 100),Z2560⟩,⟨⟨(R u7 Z694 7),Z3749,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1333,(R u7 Z1968 7),Z2730⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z903,Z3925,Z903,Z903⟩,Z1499,Z2276⟩,⟨⟨Z459,Z3386,Z459,Z459⟩,⟨Z1039,Z4005,Z1039,Z1039⟩,(R u1 Z1649 1),Z2401⟩,⟨⟨Z579,Z3578,Z579,Z579⟩,⟨Z1216,Z4114,Z1216,Z1216⟩,(R u100 Z1849 100),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z729 71),Z3786,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1372 u123 123),(R u71 Z2004 71),(R u56 Z2757 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2797,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z809 1),Z3839,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u96 Z1412 96),(R (R Z2138 u44 44) u58 58)⟩,⟨⟨(R u71 Z312 71),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z947,Z3947,Z947,Z947⟩,Z1532,(R u48 Z2331 48)⟩,⟨⟨Z498,Z3445,Z498,Z498⟩,⟨(R u70 Z1086 70),Z4031,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1720 100),(R (R u48 Z2459 48) u64 64)⟩,⟨⟨(R Z627 u69 69),Z3641,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1263,Z4147,Z1263,Z1263⟩,(R Z1900 u69 69),(R Z2645 u123 123)⟩⟩,⟨⟨⟨Z88,Z2817,Z88,Z88⟩,⟨Z850,Z3883,Z850,Z850⟩,Z1440,Z2181⟩,⟨⟨(R u1 Z379 1),Z3318,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z977 u52 52),Z3969,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u96 Z1566 96),Z2360⟩,⟨⟨Z526,Z3505,Z526,Z526⟩,⟨(R u7 Z1122 7),Z4053,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1773 100),(R u121 Z2522 121)⟩,⟨⟨(R u70 Z667 70),Z3715,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1301,(R u70 Z1941 70),Z2706⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z2856 u120 120),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z884,Z3907,Z884,Z884⟩,Z1475,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z431,Z3351,Z431,Z431⟩,⟨Z1004,Z3987,Z1004,Z1004⟩,(R u96 Z1621 96),(R u48 Z2386 48)⟩,⟨⟨Z558,Z3550,Z558,Z558⟩,⟨(R u71 Z1156 71),Z4075,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1834 100),(R Z2566 u58 58)⟩,⟨⟨(R u7 Z701 7),Z3760,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1345 u59 59),(R u7 Z1976 7),Z2739⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u128 Z3096 128),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z913,Z3929,Z913,Z913⟩,(R u96 Z1508 96),(R Z2297 u61 61)⟩,⟨⟨Z468,Z3403,Z468,Z468⟩,⟨Z1048,Z4011,Z1048,Z1048⟩,(R u1 Z1656 1),Z2422⟩,⟨⟨Z586,Z3589,Z586,Z586⟩,⟨(R u57 Z1226 57),(R Z4120 u60 60),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1858,Z2613⟩,⟨⟨Z739,Z3801,Z739,Z739⟩,Z1377,(R u56 (R u48 Z2025 48) 56),Z2761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2803 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z824 65),Z3866,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1416,(R (R Z2143 u44 44) u58 58)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3237 u59 59) u61 61),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z951,Z3951,Z951,Z951⟩,Z1547,Z2335⟩,⟨⟨Z504,Z3463,Z504,Z504⟩,⟨(R u70 Z1095 70),Z4037,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1725,(R u57 Z2490 57)⟩,⟨⟨Z633,Z3651,Z633,Z633⟩,⟨Z1275,Z4152,Z1275,Z1275⟩,(R u6 Z1909 6),Z2677⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2823,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z860,Z3895,Z860,Z860⟩,(R Z1451 u61 61),(R Z2192 u44 44)⟩,⟨⟨Z391,Z3322,Z391,Z391⟩,⟨Z985,Z3975,Z985,Z985⟩,Z1571,Z2365⟩,⟨⟨Z533,Z3512,Z533,Z533⟩,⟨(R u7 Z1129 7),Z4058,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1778 100),(R u121 Z2529 121)⟩,⟨⟨(R u70 Z674 70),Z3721,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1318 u122 122),(R u70 Z1949 70),Z2713⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z894,Z3911,Z894,Z894⟩,(R Z1479 u125 125),(R u100 Z2257 100)⟩,⟨⟨Z440,Z3373,Z440,Z440⟩,⟨Z1019,Z3995,Z1019,Z1019⟩,(R u96 Z1627 96),(R u48 Z2390 48)⟩,⟨⟨Z566,Z3566,Z566,Z566⟩,⟨(R u56 Z1170 56),Z4081,(R u56 Z1170 56),(R u56 Z1170 56)⟩,(R u100 Z1840 100),Z2579⟩,⟨⟨Z709,Z3767,Z709,Z709⟩,Z1354,(R u71 Z1991 71),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z924,Z3935,Z924,Z924⟩,Z1512,(R Z2302 u61 61)⟩,⟨⟨Z474,Z3415,Z474,Z474⟩,⟨(R Z1056 u69 69),Z4015,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1676 65),(R Z2429 u112 112)⟩,⟨⟨(R Z601 u5 5),Z3596,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1234 57),Z4125,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1874 u5 5),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u96 Z768 96),Z3816,(R u96 Z768 96),(R u96 Z768 96)⟩,(R (R Z1398 u32 32) u60 60),(R u57 Z2070 57),(R u56 Z2766 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2778,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z795 1),Z3829,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1405,(R u57 Z2080 57)⟩,⟨⟨(R u71 Z301 71),(R (R Z3184 u58 58) u64 64),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z931,Z3940,Z931,Z931⟩,(R u96 Z1518 96),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z484,Z3427,Z484,Z484⟩,⟨(R u6 Z1069 6),Z4022,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1693,(R u48 Z2437 48)⟩,⟨⟨Z612,Z3611,Z612,Z612⟩,⟨(R u121 Z1251 121),Z4131,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1883,Z2627⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u56 Z2809 56),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u65 Z834 65),Z3876,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1421,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3263 u123 123) u125 125),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z962,Z3960,Z962,Z962⟩,(R Z1555 u32 32),(R u48 Z2341 48)⟩,⟨⟨Z513,Z3483,Z513,Z513⟩,⟨(R u70 Z1103 70),Z4043,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1736,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z647 6),Z3668,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1291 u58 58),(R Z4159 u60 60),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1921 6),Z2688⟩⟩,⟨⟨⟨Z141,Z2846,Z141,Z141⟩,⟨Z872,Z3900,Z872,Z872⟩,Z1459,Z2201⟩,⟨⟨(R u65 Z408 65),Z3328,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z992,Z3980,Z992,Z992⟩,Z1578,(R Z2378 u112 112)⟩,⟨⟨(R Z551 u44 44),Z3522,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u71 Z1144 71),Z4066,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1789,Z2547⟩,⟨⟨Z686,Z3737,Z686,Z686⟩,Z1325,(R u7 Z1962 7),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u57 Z2926 57),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z899,Z3920,Z899,Z899⟩,Z1488,Z2265⟩,⟨⟨Z453,Z3382,Z453,Z453⟩,⟨Z1034,Z4002,Z1034,Z1034⟩,Z1640,Z2396⟩,⟨⟨Z576,Z3574,Z576,Z576⟩,⟨(R u96 Z1194 96),Z4088,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u100 Z1846 100),(R Z2589 u122 122)⟩,⟨⟨(R u71 Z723 71),Z3782,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1365,(R u71 Z2000 71),(R u56 Z2754 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2787,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z804 1),Z3833,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1409,Z2122⟩,⟨⟨(R u71 Z309 71),Z3211,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z939,Z3944,Z939,Z939⟩,(R u96 Z1523 96),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z493,Z3437,Z493,Z493⟩,⟨(R u6 Z1076 6),Z4027,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1710,(R (R u48 (R Z2456 u44 44) 48) u64 64)⟩,⟨⟨Z619,Z3633,Z619,Z619⟩,⟨(R u121 Z1258 121),(R Z4137 u60 60),(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1890,(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u56 Z2813 56),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z845,Z3880,Z845,Z845⟩,Z1433,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u1 Z370 1),(R u128 (R u96 Z3303 96) 128),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z974 u52 52),Z3966,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u96 Z1563 96),Z2346⟩,⟨⟨Z522,Z3500,Z522,Z522⟩,⟨(R u7 Z1116 7),Z4048,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1763,Z2511⟩,⟨⟨Z656,Z3710,Z656,Z656⟩,⟨(R Z1295 u58 58),(R Z4166 u60 60),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1935 70),Z2700⟩⟩,⟨⟨⟨Z188,(R Z2853 u120 120),Z188,Z188⟩,⟨Z878,Z3904,Z878,Z878⟩,Z1466,(R Z2218 u105 105)⟩,⟨⟨Z424,Z3337,Z424,Z424⟩,⟨Z1001,Z3984,Z1001,Z1001⟩,(R u128 (R u96 Z1617 96) 128),(R u48 Z2383 48)⟩,⟨⟨Z555,Z3545,Z555,Z555⟩,⟨(R u71 Z1152 71),Z4071,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1830 100),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u7 Z695 7),Z3756,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1334,(R u7 Z1971 7),Z2733⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u121 Z2943 121),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z905,Z3926,Z905,Z905⟩,Z1500,Z2278⟩,⟨⟨Z460,Z3388,Z460,Z460⟩,⟨Z1041,Z4006,Z1041,Z1041⟩,(R u1 Z1650 1),Z2419⟩,⟨⟨Z580,Z3579,Z580,Z580⟩,⟨(R u57 Z1220 57),Z4116,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u100 Z1850 100),Z2594⟩,⟨⟨(R u71 Z730 71),Z3787,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1373 u123 123),Z2005,Z2758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2800 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z811 1),Z3840,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1413 96),(R (R Z2140 u44 44) u58 58)⟩,⟨⟨(R u71 Z313 71),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z948,Z3948,Z948,Z948⟩,Z1534,(R u48 Z2332 48)⟩,⟨⟨Z500,Z3446,Z500,Z500⟩,⟨(R u70 Z1089 70),Z4032,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1721 100),(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨(R Z628 u69 69),Z3642,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1269,Z4148,Z1269,Z1269⟩,(R Z1901 u69 69),(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2818,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z854,Z3884,Z854,Z854⟩,Z1442,Z2185⟩,⟨⟨(R u1 Z382 1),Z3319,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z978,Z3970,Z978,Z978⟩,(R u96 Z1567 96),Z2361⟩,⟨⟨Z527,Z3508,Z527,Z527⟩,⟨(R u7 Z1124 7),Z4054,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1774 100),(R u121 Z2523 121)⟩,⟨⟨(R u70 Z668 70),Z3716,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1303,(R u70 Z1944 70),Z2707⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z2857 u120 120),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z886,Z3908,Z886,Z886⟩,(R Z1476 u125 125),(R u100 Z2251 100)⟩,⟨⟨Z433,Z3352,Z433,Z433⟩,⟨Z1006,Z3988,Z1006,Z1006⟩,(R u128 (R u96 Z1622 96) 128),(R u48 Z2387 48)⟩,⟨⟨Z560,Z3559,Z560,Z560⟩,⟨Z1158,Z4076,Z1158,Z1158⟩,(R u100 Z1835 100),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u7 Z703 7),Z3761,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1346 u59 59),(R u7 Z1977 7),Z2742⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u128 Z3097 128),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z916,Z3930,Z916,Z916⟩,(R u96 Z1509 96),(R Z2299 u61 61)⟩,⟨⟨Z469,Z3405,Z469,Z469⟩,⟨(R Z1051 u69 69),Z4012,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1659 1),Z2424⟩,⟨⟨Z590,Z3591,Z590,Z590⟩,⟨(R u57 Z1229 57),Z4121,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1860,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u48 Z746 48),Z3803,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1378,(R u100 Z2038 100),Z2762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z2805 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z826 65),Z3868,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1417,Z2154⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u128 Z3245 128),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z952,Z3952,Z952,Z952⟩,Z1549,Z2336⟩,⟨⟨Z506,Z3469,Z506,Z506⟩,⟨(R u70 Z1097 70),Z4038,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1727,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z635 6),Z3661,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1277,Z4153,Z1277,Z1277⟩,(R u6 Z1912 6),(R u100 Z2681 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2824,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z863,Z3896,Z863,Z863⟩,(R Z1453 u61 61),(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R u65 Z396 65),Z3323,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z986,Z3976,Z986,Z986⟩,Z1572,Z2372⟩,⟨⟨Z538,Z3515,Z538,Z538⟩,⟨(R u7 Z1130 7),(R Z4060 u60 60),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1780 100),(R u121 Z2531 121)⟩,⟨⟨(R u70 Z676 70),Z3722,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1319 u122 122),(R u70 Z1950 70),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u56 (R Z2882 u52 52) 56),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z895,Z3912,Z895,Z895⟩,(R Z1480 u125 125),(R u100 Z2258 100)⟩,⟨⟨Z443,Z3375,Z443,Z443⟩,⟨Z1022,Z3996,Z1022,Z1022⟩,(R u128 (R u96 Z1628 96) 128),(R u48 Z2392 48)⟩,⟨⟨Z567,Z3568,Z567,Z567⟩,⟨(R u56 Z1176 56),Z4083,(R u56 Z1176 56),(R u56 Z1176 56)⟩,(R u100 Z1841 100),Z2580⟩,⟨⟨(R u71 Z714 71),Z3775,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1356,(R u71 Z1993 71),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z925,Z3936,Z925,Z925⟩,Z1513,Z2304⟩,⟨⟨Z477,Z3417,Z477,Z477⟩,⟨Z1057,Z4016,Z1057,Z1057⟩,(R u65 Z1679 65),(R Z2430 u112 112)⟩,⟨⟨(R Z602 u5 5),Z3598,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1235 57),Z4126,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1875 u5 5),(R Z2620 u59 59)⟩,⟨⟨(R u96 Z771 96),Z3823,(R u96 Z771 96),(R u96 Z771 96)⟩,(R (R Z1400 u32 32) u60 60),(R u57 Z2072 57),(R u56 Z2767 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476393 ok2476393)
