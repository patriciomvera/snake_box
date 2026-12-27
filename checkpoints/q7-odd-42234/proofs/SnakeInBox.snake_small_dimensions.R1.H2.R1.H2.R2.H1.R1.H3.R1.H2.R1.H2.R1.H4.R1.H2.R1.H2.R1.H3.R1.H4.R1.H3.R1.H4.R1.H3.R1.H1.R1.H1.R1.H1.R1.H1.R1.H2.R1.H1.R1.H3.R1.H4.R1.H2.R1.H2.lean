import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2447678 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342673) (lf 155653) (lf 155653)) (lf 15637880969) (lf 125908377182403) (lf 59930162274341)) (node (node (lf 1433735) (lf 3359103) (lf 1433735) (lf 1433735)) (lf 12282405043) (lf 6241755205) (lf 13429720636300764741676)) (node (node (lf 819742003734659206) (lf 17046757502) (lf 819742003734659206) (lf 819742003734659206)) (lf 136901614297269) (lf 1531274456545656852) (lf 136904835801273)) (node (node (lf 6375858207) (lf 119860189937736) (lf 6375858207) (lf 6375858207)) (lf 34638576148527) (lf 139103053766869) (lf 3227925))) (node (node (node (lf 1089541) (lf 3277149) (lf 1089541) (lf 1089541)) (lf 102815948431523) (lf 581699) (lf 1062975421309026468)) (node (node (lf 5570207763) (lf 12080021509) (lf 5570207763) (lf 5570207763)) (lf 29140480991253) (lf 6376005711) (lf 139104127590605)) (node (node (lf 7969822190145161576596) (lf 15302008932) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1531963) (lf 188022797156374) (lf 2089087)) (node (node (lf 10805829785) (lf 139652607492186) (lf 10805829785) (lf 10805829785)) (lf 17114325167) (lf 69825364451407) (lf 3195173))) (node (node (node (lf 1368199) (lf 3359083) (lf 1368199) (lf 1368199)) (lf 7315234853) (lf 128106595131529) (lf 2040041)) (node (node (lf 29139004497941) (lf 16643981317) (lf 29139004497941) (lf 29139004497941)) (lf 828761849185206420) (lf 8781650092566125297862) (lf 1144045712696787118)) (node (node (lf 102815008776339) (lf 128653061865496) (lf 102815008776339) (lf 102815008776339)) (lf 105015911211163) (lf 51133398278219) (lf 3187075)) (node (lf 15235063971) (lf 104466222612640) (lf 14967054497) (lf 3408183))) (node (node (node (lf 1417373) (lf 3252619) (lf 1417373) (lf 1417373)) (lf 12819226795) (lf 120410282221763) (lf 130307900137643)) (node (node (lf 7822230220957885309060) (lf 12483354682) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 135801968320663) (lf 680003) (lf 2023603)) (node (node (lf 10537361557) (lf 116560447045686) (lf 10537361557) (lf 10537361557)) (lf 12685107381) (lf 990912328639266970) (lf 3178765)) (node (lf 15369347237) (lf 8338874188302428700867) (lf 6778806307) (lf 3350935)))) (node (node (node (node (lf 548899) (lf 3473749) (lf 548899) (lf 548899)) (lf 1044936279761125512) (lf 125908377247941) (lf 13134568224772871192612)) (node (node (lf 1695919) (lf 3473791) (lf 1695919) (lf 1695919)) (lf 12550856883) (lf 13758980293) (lf 15906726093)) (node (node (lf 31338296188951) (lf 12080783412) (lf 31338296188951) (lf 31338296188951)) (lf 16711622839) (lf 121510330671253) (lf 136904768684216)) (node (node (lf 14966595743) (lf 138551887888456) (lf 14966595743) (lf 14966595743)) (lf 69823216705567) (lf 14832804045) (lf 3490073))) (node (node (node (lf 565253) (lf 3375461) (lf 565253) (lf 565253)) (lf 129204361715875) (lf 113263053914246) (lf 196819964149798)) (node (node (lf 82814444134824463330082835) (lf 12482723845) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11363464596172608782372) (lf 7449731147) (lf 8523735147)) (node (node (lf 1269787) (lf 16644186232) (lf 1269787) (lf 1269787)) (lf 34638576115739) (lf 14564368537) (lf 210015244501054)) (node (node (lf 1319069) (lf 139653278580836) (lf 1319069) (lf 1319069)) (lf 140200551866551) (lf 14967070927) (lf 3309863))) (node (node (node (lf 9740205138888510980100) (lf 3178861) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 15906218155) (lf 8560226109437932765320) (lf 61030211084331)) (node (node (lf 83417800140907063963435012) (lf 17046683653) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 34638441930791) (lf 14027448521) (lf 130857723298000)) (node (node (lf 837756402579759250) (lf 100067638165556) (lf 837756402579759250) (lf 837756402579759250)) (lf 855787295844155546) (lf 12765570287955625001034) (lf 3260675)) (node (lf 8338730055520019054755) (lf 1597507) (lf 14832771233) (lf 3522871))) (node (node (node (lf 253969) (lf 3449251) (lf 253969) (lf 253969)) (lf 16040583343) (lf 129206509461699) (lf 1071986469458690218)) (node (node (lf 30238650343447) (lf 14228185172) (lf 30238650343447) (lf 30238650343447)) (lf 9076626847213796245654) (lf 14698586323) (lf 135255098540210)) (node (node (lf 12684894365) (lf 136351656640566) (lf 12684894365) (lf 12684894365)) (lf 103916399665325) (lf 68725718605909) (lf 3293453)) (node (lf 1368103) (lf 55531042021443) (lf 7181459523) (lf 3457347)))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (lf 58827831877675) (lf 8412670172895966150788) (lf 128108474425509)) (node (node (lf 270353) (lf 1089543) (lf 270353) (lf 270353)) (lf 12550824083) (lf 14832771277) (lf 130307900350637)) (node (node (lf 10330428896601853558792) (lf 12483436602) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 16711622837) (lf 990909030104334484) (lf 208915598639164)) (node (node (lf 12819095703) (lf 128657088397396) (lf 12819095703) (lf 12819095703)) (lf 11732696719070832476190) (lf 16980353181) (lf 3277083))) (node (node (node (lf 1613957) (lf 3506533) (lf 1613957) (lf 1613957)) (lf 1053937981860438178) (lf 12101424440460528091144) (lf 1612349146315407398)) (node (node (lf 14161191059) (lf 14227767301) (lf 14161191059) (lf 14161191059)) (lf 11363464596172608667668) (lf 14027448523) (lf 8523735087)) (node (node (lf 50031738707987) (lf 17046839422) (lf 50031738707987) (lf 50031738707987)) (lf 11584825526706189451290) (lf 16711885001) (lf 140204310257855)) (node (node (lf 6644080675) (lf 138555109113976) (lf 6644080675) (lf 6644080675)) (lf 140200551833759) (lf 17114587295) (lf 3309867))) (node (node (node (lf 368657) (lf 3285391) (lf 368657) (lf 368657)) (lf 1062952877763674276) (lf 1663051) (lf 61030076801067)) (node (node (lf 117110136283283) (lf 1105937) (lf 117110136283283) (lf 117110136283283)) (lf 11437260579666835947558) (lf 1712333) (lf 15973810384)) (node (node (lf 4093878299) (lf 119858847760436) (lf 4093878299) (lf 4093878299)) (lf 33539064504365) (lf 122610379350219) (lf 3416479)) (node (lf 10773132750418740527108) (lf 5570617411) (lf 122060556402848) (lf 3359035))) (node (node (node (lf 647175) (lf 3219847) (lf 647175) (lf 647175)) (lf 3959857203) (lf 1053955576194228418) (lf 1941613)) (node (node (lf 3691241495) (lf 15301927012) (lf 3691241495) (lf 3691241495)) (lf 31339772813337) (lf 14698569875) (lf 139654621749430)) (node (node (lf 14832607389) (lf 116560715481146) (lf 14832607389) (lf 14832607389)) (lf 12685058221) (lf 68725718556749) (lf 3244303)) (node (lf 10846928735012479320070) (lf 55531042086981) (lf 15369789603) (lf 3457353)))) (node (node (node (node (lf 1335443) (lf 3359067) (lf 1335443) (lf 1335443)) (lf 10994736874783114616866) (lf 4899528771) (lf 130307497435301)) (node (node (lf 1712273) (lf 1089553) (lf 1712273) (lf 1712273)) (lf 31339638579237) (lf 15906611405) (lf 15906676941)) (node (node (lf 88520954912905) (lf 14228267092) (lf 88520954912905) (lf 88520954912905)) (lf 1515673) (lf 6375923735) (lf 16980476092)) (node (node (lf 1318945) (lf 125358956118106) (lf 1318945) (lf 1318945)) (lf 17114325179) (lf 1826911) (lf 3277089))) (node (node (node (lf 319495) (lf 3424615) (lf 319495) (lf 319495)) (lf 3020251173) (lf 128106595147973) (lf 136904835899593)) (node (node (lf 1220629) (lf 15301640197) (lf 1220629) (lf 1220629)) (lf 103916265447573) (lf 16040714443) (lf 17114718415)) (node (node (lf 120407194837147) (lf 109961363914776) (lf 120407194837147) (lf 120407194837147)) (lf 103916399648923) (lf 1117012018828214424) (lf 140204243140798)) (node (lf 6644129827) (lf 12819308705) (lf 14967087321) (lf 3473717))) (node (node (node (lf 1286289) (lf 3424627) (lf 1286289) (lf 1286289)) (lf 4228243495) (lf 12175256455500821782594) (lf 13355938164155175485482)) (node (node (lf 117110136348821) (lf 12080021511) (lf 117110136348821) (lf 117110136348821)) (lf 11437260579116744491030) (lf 6107603027) (lf 679987)) (node (node (lf 6241361941) (lf 138550545711156) (lf 6241361941) (lf 6241361941)) (lf 68723570860061) (lf 120410684874907) (lf 3547567)) (node (lf 15369281699) (lf 14161584323) (lf 1859683) (lf 3178813))) (node (node (node (lf 1302673) (lf 3441021) (lf 1302673) (lf 1302673)) (lf 3691405347) (lf 7315497035) (lf 68726792478797)) (node (node (lf 100615985488019) (lf 16644104312) (lf 100615985488019) (lf 100615985488019)) (lf 1405189058262908952) (lf 46734814781461) (lf 25233924152)) (node (node (lf 4228112411) (lf 136351925076026) (lf 4228112411) (lf 4228112411)) (lf 16980091037) (lf 14832853197) (lf 3391763)) (node (lf 819750800901554310) (lf 117111478853827) (lf 1876069) (lf 3244363))))) (node (node (node (node (node (lf 286727) (lf 3375445) (lf 286727) (lf 286727)) (lf 101166211170440) (lf 117111747322053) (lf 1603340847750594628)) (node (node (lf 1695879) (lf 3383707) (lf 1695879) (lf 1695879)) (lf 12550840499) (lf 7315497029) (lf 13429788191944845393964)) (node (node (lf 1253401) (lf 10200743953) (lf 1253401) (lf 1253401)) (lf 1515703) (lf 121510599237829) (lf 136905708339416)) (node (node (lf 10805829787) (lf 125357748158536) (lf 10805829787) (lf 10805829787)) (lf 34638576148511) (lf 121510733455517) (lf 3277077))) (node (node (node (lf 73733) (lf 3342685) (lf 73733) (lf 73733)) (lf 129204227498147) (lf 647239) (lf 1062977070777794724)) (node (node (lf 1812127763) (lf 12080685108) (lf 1812127763) (lf 1812127763)) (lf 33538930286629) (lf 7449747535) (lf 139104127590573)) (node (node (lf 7969822186296669536392) (lf 15704342545) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34638710399019) (lf 1540282755110715414) (lf 69826438225983)) (node (node (lf 1319071) (lf 128658162139236) (lf 1319071) (lf 1319071)) (lf 17114325151) (lf 69825364451359) (lf 3227941))) (node (node (node (lf 1630343) (lf 3391851) (lf 1630343) (lf 1630343)) (lf 7315365933) (lf 128107668971721) (lf 1908937)) (node (node (lf 46731190542357) (lf 16644087928) (lf 46731190542357) (lf 46731190542357)) (lf 846776247694688404) (lf 1712209) (lf 16040960209)) (node (node (lf 120407194820755) (lf 136349643374616) (lf 120407194820755) (lf 120407194820755)) (lf 102816351084699) (lf 51133398278171) (lf 3195139)) (node (lf 11476983971) (lf 12752224416) (lf 14966988961) (lf 3424567))) (node (node (node (lf 1679517) (lf 3375481) (lf 1679517) (lf 1679517)) (lf 16040452267) (lf 129206375243971) (lf 131407411962027)) (node (node (lf 1237015) (lf 13422362631) (lf 1237015) (lf 1237015)) (lf 7010591510958326464662) (lf 679955) (lf 1859795)) (node (node (lf 12684861595) (lf 119858981978166) (lf 12684861595) (lf 12684861595)) (lf 12685107373) (lf 999919527894007962) (lf 3195149)) (node (lf 15369412773) (lf 1613893) (lf 876643) (lf 3547567)))) (node (node (node (node (lf 9518817198302440767492) (lf 3490133) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127555698213000) (lf 7822338331541218279556) (lf 1603340847750348836)) (node (node (lf 927837191354318982) (lf 3539327) (lf 927837191354318982) (lf 927837191354318982)) (lf 12282388643) (lf 14832738507) (lf 15906726061)) (node (node (lf 31337759301641) (lf 12214255633) (lf 31337759301641) (lf 31337759301641)) (lf 136901614297241) (lf 990910679573217476) (lf 2072701)) (node (node (lf 10671579287) (lf 139651399532616) (lf 10671579287) (lf 10671579287)) (lf 69823216672815) (lf 16980353237) (lf 3162395))) (node (node (node (lf 1122437) (lf 3391845) (lf 1122437) (lf 1122437)) (lf 129205167055019) (lf 1646665) (lf 1612349146315407398)) (node (node (lf 10134659219) (lf 12483338298) (lf 10134659219) (lf 10134659219)) (lf 11363464596172608782356) (lf 6375989319) (lf 7449960527)) (node (node (lf 32437673631771) (lf 16912449553) (lf 32437673631771) (lf 32437673631771)) (lf 11584834534455804051498) (lf 136903762026697) (lf 1720444884026638398)) (node (node (lf 1319065) (lf 136355146301546) (lf 1319065) (lf 1319065)) (lf 140200551866543) (lf 17114587355) (lf 3162411))) (node (node (node (lf 13490135177) (lf 3244397) (lf 13490135177) (lf 13490135177)) (lf 12684992677) (lf 8560262138234951729288) (lf 59930565173323)) (node (node (lf 83418980732527781374738436) (lf 17046741118) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 31339772698647) (lf 1712335) (lf 15973843176)) (node (node (lf 981871590655615122) (lf 102266661453876) (lf 981871590655615122) (lf 981871590655615122)) (lf 846779546229620890) (lf 12765570287955625000986) (lf 3293443)) (node (lf 1351717) (lf 4765294659) (lf 14564335777) (lf 3211577))) (node (node (node (lf 385041) (lf 3473785) (lf 385041) (lf 385041)) (lf 1071961176664260774) (lf 129207314800843) (lf 1071986469458493610)) (node (node (lf 2080579607) (lf 14630469639) (lf 2080579607) (lf 2080579607)) (lf 9076653869361651826838) (lf 14295916739) (lf 17114800375)) (node (node (lf 14832378013) (lf 138550679928886) (lf 14832378013) (lf 14832378013)) (lf 103916399665309) (lf 51133398294557) (lf 3326221)) (node (lf 3154436131) (lf 46734412161093) (lf 7181459491) (lf 3342661)))) (node (node (node (node (lf 1204359) (lf 3473751) (lf 1204359) (lf 1204359)) (lf 58827831894059) (lf 8412670172896167501956) (lf 130307497681093)) (node (node (lf 663569) (lf 1106053) (lf 663569) (lf 663569)) (lf 6863008549520194945170) (lf 15906513101) (lf 139104127639757)) (node (node (lf 10330428900450345598984) (lf 13422362641) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12416622745) (lf 990910679573102740) (lf 1711436585126035516)) (node (node (lf 14966579351) (lf 136353669906516) (lf 14966579351) (lf 14966579351)) (lf 12819325111) (lf 139103053717709) (lf 3490077))) (node (node (node (lf 1105927) (lf 3539301) (lf 1105927) (lf 1105927)) (lf 1053944579064430763) (lf 1477220814650114056) (lf 16712016101)) (node (node (lf 10403111059) (lf 14228168788) (lf 10403111059) (lf 10403111059)) (lf 103916265447603) (lf 14966989007) (lf 17114718443)) (node (node (lf 10404224882845128286226) (lf 98966247473176) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11584834533905444192282) (lf 14564270233) (lf 140203773386943)) (node (node (lf 2886000675) (lf 139654620758136) (lf 2886000675) (lf 2886000675)) (lf 9371806279240076607646) (lf 140202699612367) (lf 3375413))) (node (node (node (lf 630801) (lf 3482023) (lf 630801) (lf 630801)) (lf 3154468903) (lf 58829979623499) (lf 13355938164705535475786)) (node (node (lf 99516339658901) (lf 1187975) (lf 99516339658901) (lf 99516339658901)) (lf 11437260579666835947542) (lf 1712329) (lf 15839592656)) (node (node (lf 6241361947) (lf 125356405981236) (lf 6241361947) (lf 6241361947)) (lf 33539064504349) (lf 121510733373595) (lf 3449251)) (node (lf 10773348923200854310916) (lf 97322144410151951708749891) (lf 122060556337312) (lf 3391803))) (node (node (node (lf 385055) (lf 3375485) (lf 385055) (lf 385055)) (lf 3557187619) (lf 1053962173398212802) (lf 68726792478821)) (node (node (lf 84022336846697872777953286) (lf 15704342535) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 66524279136309) (lf 1744981) (lf 2039929)) (node (node (lf 1302559) (lf 119859250413626) (lf 1302559) (lf 1302559)) (lf 12685058205) (lf 68725718556701) (lf 3260687)) (node (lf 11745419427) (lf 97926090784102505085681668) (lf 15772442819) (lf 3490121)))) (node (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (lf 10994736881380318609451) (lf 5302198343) (lf 1062977070778040516)) (node (node (lf 1204243) (lf 1187973) (lf 1204243) (lf 1204243)) (lf 31339638579221) (lf 8707854109071898132676) (lf 15906676909)) (node (node (lf 119309428007061) (lf 14630469649) (lf 119309428007061) (lf 119309428007061)) (lf 2039993) (lf 188022797254726) (lf 16980345020)) (node (node (lf 1297054836638056464) (lf 128657491050586) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 12819292335) (lf 6376087631) (lf 3359011))) (node (node (node (lf 581639) (lf 3457383) (lf 581639) (lf 581639)) (lf 4094009387) (lf 119311039013061) (lf 16712016101)) (node (node (lf 29138736029715) (lf 15301910628) (lf 29138736029715) (lf 29138736029715)) (lf 103915996881045) (lf 14966972615) (lf 17114718383)) (node (node (lf 102814874558611) (lf 116558433779736) (lf 102814874558611) (lf 102814874558611)) (lf 103916399583387) (lf 1794139) (lf 140203706269886)) (node (lf 87650737709102135901454371) (lf 12685090977) (lf 14967087313) (lf 3506485))) (node (node (node (lf 1417361) (lf 3473779) (lf 1417361) (lf 1417361)) (lf 7449468967) (lf 12175328513094859710530) (lf 131407546245347)) (node (node (lf 6641530511650192507012) (lf 12080701492) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 105015777091763) (lf 5704933443) (lf 203416228479026)) (node (node (lf 6241624093) (lf 139650057355316) (lf 6241624093) (lf 6241624093)) (lf 68723570810925) (lf 999920078253867210) (lf 3383707)) (node (lf 125905692565667) (lf 15235326147) (lf 827491) (lf 3277117))) (node (node (node (lf 1433745) (lf 3473789) (lf 1433745) (lf 1433745)) (lf 3691405331) (lf 5436448837) (lf 68726792478765)) (node (node (lf 711652314142883974) (lf 16912449543) (lf 711652314142883974) (lf 711652314142883974)) (lf 12416639157) (lf 1531274456545771588) (lf 25233924152)) (node (node (lf 6375596059) (lf 138550948364346) (lf 6375596059) (lf 6375596059)) (lf 139100905971885) (lf 16980353243) (lf 3490067)) (node (lf 15637733541) (lf 125907571876035) (lf 59930162520133) (lf 3342667))))) (node (node (node (node (node (lf 286739) (lf 3391829) (lf 286739) (lf 286739)) (lf 127555698213028) (lf 125907840344261) (lf 1603340847750594596)) (node (node (lf 1433759) (lf 3408255) (lf 1433759) (lf 1433759)) (lf 12148170915) (lf 7315628109) (lf 15906726117)) (node (node (lf 13745439023113) (lf 10201735192) (lf 13745439023113) (lf 13745439023113)) (lf 12416639129) (lf 121510599237781) (lf 136905708339384)) (node (node (lf 10805829783) (lf 128656283091016) (lf 10805829783) (lf 10805829783)) (lf 69823216705591) (lf 139103053766861) (lf 3277079))) (node (node (node (lf 172037) (lf 3318163) (lf 172037) (lf 172037)) (lf 129205167038635) (lf 113812943986883) (lf 7449665575)) (node (node (lf 5570224147) (lf 12214255621) (lf 5570224147) (lf 5570224147)) (lf 31339638464533) (lf 5302214727) (lf 9298226494919463764140)) (node (node (lf 7969822190145161576584) (lf 15704662122) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33539064487963) (lf 14564368585) (lf 210015244632158)) (node (node (lf 10805813401) (lf 136354743648356) (lf 10805813401) (lf 10805813401)) (lf 105015911309487) (lf 8523604047) (lf 3309861))) (node (node (node (lf 1122313) (lf 3441003) (lf 1122313) (lf 1122313)) (lf 11611234469) (lf 8560262142083443769540) (lf 16712016073)) (node (node (lf 46732801155093) (lf 16912449541) (lf 46732801155093) (lf 46732801155093)) (lf 846777897163456660) (lf 1513254010252525584) (lf 16040927441)) (node (node (lf 120409073901723) (lf 138548666662936) (lf 120409073901723) (lf 120409073901723)) (lf 855787295844221098) (lf 52232909905995) (lf 3219847)) (node (lf 12013854883) (lf 12752191648) (lf 14832836817) (lf 3473719))) (node (node (node (lf 1679533) (lf 3408249) (lf 1679533) (lf 1679533)) (lf 12819226791) (lf 129207314784459) (lf 129207851638955)) (node (node (lf 30238247673875) (lf 13422878792) (lf 30238247673875) (lf 30238247673875)) (lf 9076653869361651925158) (lf 6107586627) (lf 1859763)) (node (node (lf 14832345243) (lf 125356540198966) (lf 14832345243) (lf 14832345243)) (lf 12685107357) (lf 1810525) (lf 3244301)) (node (lf 125906229502117) (lf 46734143692867) (lf 811075) (lf 3359043)))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 1204357) (lf 1204357)) (lf 127555698196616) (lf 8412634141899923931268) (lf 130307766132963)) (node (node (lf 1187857) (lf 57349) (lf 1187857) (lf 1187857)) (lf 12282388627) (lf 15906480331) (lf 139104127639781)) (node (node (lf 10330320810210796666888) (lf 12215001142) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1515701) (lf 990910679573217428) (lf 208915598770268)) (node (node (lf 12819095707) (lf 119860995244116) (lf 12819095707) (lf 12819095707)) (lf 69823216672799) (lf 14832803997) (lf 3195163))) (node (node (node (lf 1220741) (lf 3424613) (lf 1220741) (lf 1220741)) (lf 129205167022243) (lf 40136939708425) (lf 196819158614054)) (node (node (lf 10403094675) (lf 13422362629) (lf 10403094675) (lf 10403094675)) (lf 11363446580124630417428) (lf 7449731143) (lf 7449960495)) (node (node (lf 50031738724379) (lf 16912621692) (lf 50031738724379) (lf 50031738724379)) (lf 11584834534455804051482) (lf 119311307448473) (lf 140204310388959)) (node (node (lf 2617548835) (lf 138554169589866) (lf 2617548835) (lf 2617548835)) (lf 140200551866527) (lf 14967070879) (lf 3195179))) (node (node (node (lf 7379382255801213173892) (lf 3309933) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15906218149) (lf 8560262142083443769480) (lf 59930565173291)) (node (node (lf 99516071190675) (lf 139271) (lf 99516071190675) (lf 99516071190675)) (lf 30239992635415) (lf 14027432137) (lf 130857723298000)) (node (node (lf 1286173) (lf 109963242962996) (lf 1286173) (lf 1286173)) (lf 855786745484361882) (lf 12765561280206010400794) (lf 3326211)) (node (lf 55528894275619) (lf 5033730115) (lf 122060556402896) (lf 3227961))) (node (node (node (lf 647185) (lf 3506553) (lf 647185) (lf 647185)) (lf 1466419) (lf 129207314768067) (lf 1062978719843958954)) (node (node (lf 3691192343) (lf 14630838362) (lf 3691192343) (lf 3691192343)) (lf 9076653868811560468630) (lf 14295916691) (lf 16712130743)) (node (node (lf 12684861589) (lf 139650191573046) (lf 12684861589) (lf 12684861589)) (lf 139100906021037) (lf 68725718605901) (lf 3162383)) (node (lf 3691307043) (lf 55530505183301) (lf 15772459235) (lf 3375433)))) (node (node (node (node (lf 1335431) (lf 3490135) (lf 1335431) (lf 1335431)) (lf 58827831861283) (lf 1630279) (lf 125909316706469)) (node (node (lf 1187977) (lf 139269) (lf 1187977) (lf 1187977)) (lf 1482805) (lf 14832738501) (lf 139104127639725)) (node (node (lf 10330428900450345582600) (lf 13422960712) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 16711622837) (lf 6376022039) (lf 1711436585126035516)) (node (node (lf 14966841503) (lf 138552693194836) (lf 14966841503) (lf 14966841503)) (lf 12819325103) (lf 139103053717661) (lf 3178785))) (node (node (node (lf 73735) (lf 3359079) (lf 73735) (lf 73735)) (lf 1053944579064422562) (lf 1477224663142154248) (lf 15638241481)) (node (node (lf 12013756563) (lf 14630469637) (lf 12013756563) (lf 12013756563)) (lf 103915996995733) (lf 16040730831) (lf 16040943823)) (node (node (lf 10404368998033204142098) (lf 100065759117336) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105016045559987) (lf 16711884953) (lf 140204243271902)) (node (node (lf 3422871587) (lf 139654889193596) (lf 3422871587) (lf 3422871587)) (lf 12819341497) (lf 140202699612319) (lf 3391797))) (node (node (node (lf 237573) (lf 3359091) (lf 237573) (lf 237573)) (lf 4228243499) (lf 58829979639883) (lf 13355938164705535475754)) (node (node (lf 117108525703317) (lf 10200743943) (lf 117108525703317) (lf 117108525703317)) (lf 11437233557518980268054) (lf 1728595) (lf 811091)) (node (node (lf 6241394717) (lf 128654940913716) (lf 6241394717) (lf 6241394717)) (lf 68723570860085) (lf 122610245066907) (lf 3482023)) (node (lf 11611185315) (lf 13356277955) (lf 122060287901856) (lf 3440955))) (node (node (node (lf 647199) (lf 3391869) (lf 647199) (lf 647199)) (lf 3557187603) (lf 1679437) (lf 59930565189709)) (node (node (lf 100615582834835) (lf 15704580202) (lf 100615582834835) (lf 100615582834835)) (lf 66524279136281) (lf 51132995625029) (lf 3080313)) (node (node (lf 4228128799) (lf 125356808634426) (lf 4228128799) (lf 4228128799)) (lf 16980091061) (lf 12839352759550854397980) (lf 3293455)) (node (lf 12282290339) (lf 97926681079912863791333380) (lf 15772442787) (lf 3162443)))) (node (node (node (node (lf 1597603) (lf 3440987) (lf 1597603) (lf 1597603)) (lf 102816082665643) (lf 5302198343) (lf 1062977070778040484)) (node (node (lf 1812111379) (lf 10200743941) (lf 1812111379) (lf 1812111379)) (lf 33538661834789) (lf 1695823) (lf 16980484301)) (node (node (lf 6789122479188201341064) (lf 14630920282) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16711622809) (lf 188022797254678) (lf 139104060407996)) (node (node (lf 10805829789) (lf 136354072559706) (lf 10805829789) (lf 10805829789)) (lf 12819292319) (lf 8523604059) (lf 3391779))) (node (node (node (lf 1122439) (lf 3506535) (lf 1122439) (lf 1122439)) (lf 7315234859) (lf 128107132035269) (lf 15638241481)) (node (node (lf 46730922074131) (lf 15704342533) (lf 46730922074131) (lf 46730922074131)) (lf 846777897163571364) (lf 16040714439) (lf 140203773485263)) (node (node (lf 120407060603027) (lf 119856968712216) (lf 120407060603027) (lf 120407060603027)) (lf 105015911276715) (lf 52233044189267) (lf 1148553160883421374)) (node (lf 11208532131) (lf 104466222612640) (lf 14967087265) (lf 3522869))) (node (node (node (lf 1679505) (lf 3506547) (lf 1679505) (lf 1679505)) (lf 7449600047) (lf 12175328519692063703115) (lf 130307900334283)) (node (node (lf 7822122132367603810436) (lf 12214919222) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 105015642742935) (lf 5704933395) (lf 2023651)) (node (node (lf 85837127663781805736280084) (lf 102266795671606) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570810909) (lf 999920078253867162) (lf 3178761)) (node (lf 125906229436579) (lf 15235342531) (lf 7181475939) (lf 3162431))) (node (node (node (lf 1695889) (lf 3506557) (lf 1695889) (lf 1695889)) (lf 3959840803) (lf 6241787981) (lf 68726792429645)) (node (node (lf 819738705199775878) (lf 16912539772) (lf 819738705199775878) (lf 819738705199775878)) (lf 12416639157) (lf 1531274456545771540) (lf 25233924152)) (node (node (lf 4228112407) (lf 139650460008506) (lf 4228112407) (lf 4228112407)) (lf 9298010295745849426076) (lf 14832853149) (lf 3178773)) (node (lf 15637880999) (lf 117111747289283) (lf 59930162520101) (lf 3178833))))) (node (node (node (node (node (lf 548883) (lf 3424597) (lf 548883) (lf 548883)) (lf 127554490237064) (lf 125908377215173) (lf 1603336999258325028)) (node (node (lf 1695903) (lf 3441023) (lf 1695903) (lf 1695903)) (lf 12148170899) (lf 14027432139) (lf 16980484331)) (node (node (lf 31337759301653) (lf 12080021521) (lf 31337759301653) (lf 31337759301653)) (lf 16711622839) (lf 119311307415701) (lf 136905708208312)) (node (node (lf 12819112095) (lf 136352864600136) (lf 12819112095) (lf 12819112095)) (lf 69823216705583) (lf 139103053766813) (lf 3375385))) (node (node (node (lf 303109) (lf 3514795) (lf 303109) (lf 303109)) (lf 102816082649251) (lf 113263121064070) (lf 196819964149830)) (node (node (lf 5570256915) (lf 12214902838) (lf 5570256915) (lf 5570256915)) (lf 33538661720085) (lf 6375989323) (lf 1957999)) (node (node (lf 7969822190145161560200) (lf 16643981329) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638576115755) (lf 16711885013) (lf 210015244632126)) (node (node (lf 10805813401) (lf 138553766936676) (lf 10805813401) (lf 10805813401)) (lf 105015911309471) (lf 8523603999) (lf 3227943))) (node (node (node (lf 9739988966106397196292) (lf 3457387) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12684992683) (lf 7969930299079227113608) (lf 1925227)) (node (node (lf 46732801187861) (lf 16912523388) (lf 46732801187861) (lf 46732801187861)) (lf 1499191) (lf 14027448525) (lf 15906709713)) (node (node (lf 120409073868947) (lf 139648178307096) (lf 120409073868947) (lf 120409073868947)) (lf 855787295844221082) (lf 52232909905947) (lf 3227907)) (node (lf 15235113123) (lf 12617973920) (lf 14832836769) (lf 3506487))) (node (node (node (lf 918828892453732484) (lf 3424633) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040452263) (lf 120410416439491) (lf 1071986469458690250)) (node (node (lf 1677910035) (lf 14227767303) (lf 1677910035) (lf 1677910035)) (lf 9076653869361651925142) (lf 6107586579) (lf 1728691)) (node (node (lf 10805813397) (lf 128655075131446) (lf 10805813397) (lf 10805813397)) (lf 16980091067) (lf 51133398294605) (lf 3260685)) (node (lf 8412526040113556504708) (lf 55530236715075) (lf 811043) (lf 3391811)))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 1335429) (lf 1335429)) (lf 1400875) (lf 8412670170696942895236) (lf 128108474425541)) (node (node (lf 139273) (lf 1105925) (lf 139273) (lf 139273)) (lf 12550824099) (lf 14027432133) (lf 130307900350669)) (node (node (lf 10330428900450345598996) (lf 12482723857) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12416622745) (lf 972894631594852500) (lf 208915598770236)) (node (node (lf 14966579355) (lf 125358553464916) (lf 14966579355) (lf 14966579355)) (lf 11732412989545260630046) (lf 16980353229) (lf 3244315))) (node (node (node (lf 1351813) (lf 3457381) (lf 1351813) (lf 1351813)) (lf 837765199746654370) (lf 1477224663142154308) (lf 196819963920422)) (node (node (lf 12013707411) (lf 13422862408) (lf 12013707411) (lf 12013707411)) (lf 11363464594523139899412) (lf 7449862223) (lf 8523735119)) (node (node (lf 50031738740763) (lf 17046683665) (lf 50031738740763) (lf 50031738740763)) (lf 11584834534455803985946) (lf 136903762026649) (lf 140204310388927)) (node (node (lf 2885984291) (lf 139653681234026) (lf 2885984291) (lf 2885984291)) (lf 140200551833775) (lf 17114587343) (lf 3244331))) (node (node (node (lf 237585) (lf 3342701) (lf 237585) (lf 237585)) (lf 15906349229) (lf 8560262142083443753096) (lf 61030076801099)) (node (node (lf 117108257235091) (lf 1187847) (lf 117108257235091) (lf 117108257235091)) (lf 34638307581975) (lf 14027432137) (lf 15973843152)) (node (node (lf 1946378261) (lf 116560312827956) (lf 1946378261) (lf 1946378261)) (lf 1548349) (lf 12765570287405265141786) (lf 3350935)) (node (lf 55528894341157) (lf 5033746499) (lf 999920078052524192) (lf 3277113))) (node (node (node (lf 253959) (lf 3187075) (lf 253959) (lf 253959)) (lf 3691421747) (lf 981897982156300482) (lf 1071985919098699946)) (node (node (lf 3691175955) (lf 15301640199) (lf 3691175955) (lf 3691175955)) (lf 1515577) (lf 14698569923) (lf 17114783927)) (node (node (lf 14832345237) (lf 109963645616186) (lf 14832345237) (lf 14832345237)) (lf 139100906021021) (lf 68725718605853) (lf 3211535)) (node (lf 3691372583) (lf 55531042054213) (lf 15369789635) (lf 3408201)))) (node (node (node (node (lf 1597575) (lf 3539287) (lf 1597575) (lf 1597575)) (lf 10994520702001000833058) (lf 4899528771) (lf 128108474179749)) (node (node (lf 1319057) (lf 1187845) (lf 1319057) (lf 1319057)) (lf 33538930286643) (lf 15906480325) (lf 16980484325)) (node (node (lf 88520954929301) (lf 14227767313) (lf 88520954929301) (lf 88520954929301)) (lf 136901614280857) (lf 5570617367) (lf 16980476124)) (node (node (lf 8191210140627843104918) (lf 139652204838996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12819325087) (lf 9298154428528259072156) (lf 3244321))) (node (node (node (lf 188423) (lf 3408231) (lf 188423) (lf 188423)) (lf 1417261) (lf 1477224663142137864) (lf 1908965)) (node (node (lf 7748434236364146507923) (lf 14630821978) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 99517816152213) (lf 14966972619) (lf 16040943791)) (node (node (lf 10404369013426501156891) (lf 102264782405656) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 105016045559963) (lf 136903761928345) (lf 140204243271870)) (node (lf 3422904355) (lf 12819341473) (lf 1144036915530023070) (lf 3424565))) (node (node (node (lf 9887797121271134814212) (lf 3391859) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7449468971) (lf 58829979607107) (lf 13355929156955920744490)) (node (node (lf 117110136316053) (lf 10201653272) (lf 117110136316053) (lf 117110136316053)) (lf 11437260579666835849238) (lf 696403) (lf 811059)) (node (node (lf 4093878293) (lf 136351522422836) (lf 4093878293) (lf 4093878293)) (lf 68723570860077) (lf 122610245001371) (lf 3514795)) (node (lf 12148056227) (lf 13624713411) (lf 120960776274080) (lf 3522875))) (node (node (node (lf 9961593105864873607174) (lf 3416479) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3959873587) (lf 5167996997) (lf 59930565189677)) (node (node (lf 100615985504407) (lf 16643981319) (lf 100615985504407) (lf 100615985504407)) (lf 66524279119897) (lf 51132995624981) (lf 25233924152)) (node (node (lf 2080595991) (lf 128655343566906) (lf 2080595991) (lf 2080595991)) (lf 16980091053) (lf 14832853205) (lf 3326223)) (node (lf 12282355879) (lf 112713432342723) (lf 1053967672365564066) (lf 3195211)))) (node (node (node (node (lf 873787397950718084) (lf 3178845) (lf 873787397950718084) (lf 873787397950718084)) (lf 129204361732267) (lf 598087) (lf 1044961022799544484)) (node (node (lf 3422724115) (lf 10201636888) (lf 3422724115) (lf 3422724115)) (lf 33538661834773) (lf 5436465223) (lf 16980484269)) (node (node (lf 7969714099905612644488) (lf 15301640209) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16711622809) (lf 188021991850006) (lf 139104060407996)) (node (node (lf 10805829789) (lf 138553095848026) (lf 10805829789) (lf 10805829789)) (lf 17114325175) (lf 6376087583) (lf 3178789))) (node (node (node (lf 1237127) (lf 3539303) (lf 1237127) (lf 1237127)) (lf 4094009381) (lf 128107668906181) (lf 16712016073)) (node (node (lf 46732801122323) (lf 15704563818) (lf 46732801122323) (lf 46732801122323)) (lf 846777897163571348) (lf 16040845519) (lf 140203773485231)) (node (node (lf 120409073885339) (lf 125354526933016) (lf 120409073885339) (lf 120409073885339)) (lf 105015911276699) (lf 52233044189211) (lf 3162371)) (node (lf 11476967587) (lf 12752224440) (lf 14967054545) (lf 3359031))) (node (node (node (lf 1417349) (lf 3539315) (lf 1417349) (lf 1417349)) (lf 11745452199) (lf 120410416455883) (lf 130307900334251)) (node (node (lf 7822230220957683957892) (lf 12482723847) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 135802505322663) (lf 745555) (lf 2023635)) (node (node (lf 10805813403) (lf 109963377180726) (lf 10805813403) (lf 10805813403)) (lf 11658617006051033448476) (lf 999920078253801626) (lf 3211529)) (node (lf 12148121765) (lf 14161633475) (lf 6778806339) (lf 3277119))) (node (node (node (lf 1302663) (lf 3539325) (lf 1302663) (lf 1302663)) (lf 3959840787) (lf 7315529805) (lf 68726792429613)) (node (node (lf 819742003801809030) (lf 17046683655) (lf 819742003801809030) (lf 819742003801809030)) (lf 101717107974297) (lf 1531270608053633044) (lf 136905775456473)) (node (node (lf 6375596055) (lf 116561655005256) (lf 6375596055) (lf 6375596055)) (lf 1564735) (lf 121510733455565) (lf 3195157)) (node (lf 15637880997) (lf 125907840311491) (lf 55531981545509) (lf 3211601))))))
set_option maxRecDepth 524288 in
private def p2447678 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d161cf83c496871c345a0cb1510e92cfe1f78603101213ea59ec211042a152c2a4812d0262115c22989d894c329843024b3b90de1fd259cc3d70912104259bc4e90ab92a3e59a8a710d3a2a3a59ac71b0e32165456b4b3385de0d3c1e34ad989a22b62538c37914e12cc6249848f0c352cbe18182e4952b2a54596c58f0d421c5a54aca9516571c5c38c859114e12ca624c80670b221a92592c49508152c8624a84108d472c8435086a316492c9e590869f0d3a2c964f2806716470de438d4b218e2e1c641bb89e58b0e2792420c4b909621b422a2c71310e61d6c42088550ca6151436d4b1f873e1ce258ec3190356049255bc5330ba905ae0b58499156d2c6e1fd861e9633281437a4b1789fe201458ac7511623219437a47f190a61fc2581c7f10eaa21ac37a4af7917a19cc45c4ae194c62192541c24b00cd290e531850094771c34506ca5510e522363598a0c8fbb28dc28d47bd90d220423cac9e90a351d5e441880c871f288c414405581c62bdc46080ed114a015417b88a10eae2a0c1c78a3a8eaf0a0417786dd15c21bd41a78865057a1d440f1882b15dd0e3e541837f1605015657b88c11622228407680eb111a229437788c900aa2254013802500461be4431886510da1d6c3a88757106a22043da8789055a290c08a86d703361e543a0876d0fba1ef41c7825904ba18c428c8724962701dc1c787df8ee621443ef4b1195ee03b4075888d114a1bbc46488c1004a008c37c886d0eae1e2408a819905f6015444a819b0f2a1d043b687bd161f0dfc1e24b078dba078c31b861c911b03b44528af7118203ac071888d11921be41cf8a831142009c01288650ea21ed4156826d06060b9a446c02500461be4432886d0ea21d5c3da8789022a223458388a0911b015444a819b0f2a1d043b6888c961b178c585c41f0c4d2c262f686e8960f290c4548b0586062a82581c6f510c621943ad8751110220ac3938a4d0d5222e445e81e30c6e17b4342861c89471284251488d85021ef41bf888c96030c341e24aff861a0f1a57ec28306c20af23bbc30d07791d3e03b874f0eed2bee1aa832c95f320d444187ec95ef03b44528af5860e1bb45674af38dca19a2578c1470ac52bbe52688b895db16643944aeb8d32019a574c3750e352b9e52a882895cb1abc3924ae3905e2882570c2ef0dea21943a88805105621d444b8021153e22c452688b903c60af41b8837300ce0dd420488c50c422b7e338870e949b00a40138a4c95bb101c30d4adb8d3a1b4a56cc6990da52b5e34e8ab695ab1bbc1cf8a8295a726ec3db4ad19376201a567c6410e092b362ed86269597107c564c5db0c592a861c98aa0958f0a241d48346947f1bb451f4ac5939a2202561c26501152b061808706957f1d5c43686f88947128c3924abd90ee1ed255dca6f0e492ae643b882a956f1a7c0334ab5904e1e22559c6a90c612ac62c48aaf8806142a556c75310cd1e2e437878a95570a0c1a34aa980ee04d43b78aa790e21e32552c28906ce0d1a551c51b095a1c92550c28905cd2a7e014802515352a7635c84cb0d9d2a6e26b84fe95331b6c3d9888310a92a5e1fe850a952b1a8c0334a9386361c12548c75b11021c92547c5930e2d2a3637d871115172194544c87710e92a1e3a888750e21271e1cc89c6950b1d4441b4a838502223617d82e68f7b225444686f910c61d6c44087290e4e12bc3de4a81948e1efa53dc4e914f529fe51682a894fb16440334a7b8aee15723dec6b100ed1d663ac87bc94f30c6c1054a7789fe29d6402875114e7219437c4a7186ee019a537ca570df129b637d886510ee1ed41564a6b8eae202a534c607105f13fc404c82f10a62022533c80b14cb209c3dd4a6390ee2012530c9f30f71297e357872694bb0c340f1820494b71bf452cc72714af218c52ac8831101294e3138a519446218a527c41d0c4d29362ed86068f4f21843d34a4b860e1c123e8c75b0fa1292613686da948f1d6c522c8630df5290e1388a41804e00941564a3f860e1c1a3f9c7570fe528f6346871894770e7c4644a398846146c2578626946f20444348886946b0c443824a338bc61b6a518c4df0b36108c28d4a2f85f628aa516c6fb1407280c3da4a2b86ea0f1a514c3750e31289e1388355055128962f284e10db5288e441883494430fbc3034a1f8bb6181250ec6eb0a6a1c1a50dc37100cd286626c86da9413122c5044a178c3e187424b869b00cd2856116866e942717743398652942321cc507c8831081283637587349417089c1a64a09891a1c5a503c6b90e6928164158a0390ee2192500c0f101de270a4ffc853107527f605c84fc93f7072c31049f9828e15724fbc3e90c0527d630189f38eaa20ba4f8c0ed05a527be06289ed8a3a13f44f4c9e9101927ae3a887b5055527a63ad880293af002c0e789d693cf13c4277801e93cb161403349e386de1a4a4f0c6690cde093c246806693bf1afc35e808a8ec71dbc3a2c0570e8a1d8a4eec73f0015276e2f9846d0cd9276600589d780ae1cfc437876093ab1bec16889d390c6274644187be939f20344e6c75b1397218c37a46938d2a1a4c03349c988d616cc2ad49c785060d841a349c5870a1c9a4e1c1ed03de270600580770e8621c43b749bf8ede01da4dec70d13771d4c43c49b98db61bdc42a888310c526de1ed83d70ccd) (ReplayFast.packedGroup 6 0x2f861bf8736977b10545de4bdf81a20b0a5eecac50e492f6e353872497b320e43a988870e492f5e338860297ab03141564a85950a215a5e9c2d117a3221c3e1c8690f852f3e4438bcd90d220e25a3cb470df52f2e04b82ef145528be04b8a2e9793205441387c6978f1d6c42a86da96cf203c43b885693db135c20f83ef0a3627a427d42ff8b720bfa185c41f12290bfe48c830b12520bfc2cc856513da241437a8b4b89ae025c43188650eb61d44406880510ea2ee45da890d018a242417d83c7069e0dd4388892c95832b5448449ef812e0bbc17a8b4a93db025c04a8125023e0bbc05c8bc28617246404a82ff012e0c2c09289050e0e135c2cc856500fa01e437086ed0dd624342db8bb90af62034496875b100621cc5da8bbb0f2b0d3c388430b923216642b2830b063a2412223c41f062f1e545da430b8622242426b80c5176a200c3ad880d17720c2448642ff81c6246426b85990aca025c04a82ff12120c2c494851d13da203405c80c50eb624144318446861724642b2859905fe242407184d7061627bc482430b812e025402c889b062e03d418580df024d0c5e04b809500f2234c08080ab063e049a17fc097012a01e44698bc705fe24a456080ff062e049a17fc0e309ae1474406875b1006218c17f84fa888f2d9c09342ff87c60bfc143801b16ce111c48a83ef1242078c16044478132025403e88d30852111a17fc097012a01e446980fb02020bfc0934bc781c602e44f64ac18dda2b024f6c4d713d92f163ab8862978729d45da4bbb8172031415f8908977303b428e4b898a3a2afe55f881496eb200c076875b101a1472524cbbb05550f6649285dd0a5e2dd45c4860510521d6c42a883517721bac2fc8099012a017444d86d10d4e189c20a841f122a14ac224891908220f6426b83db14921ba25bacb75177324c429789250bba14c4293891512322ee45104bb78aca15a448e8bb18b56174a5bac52f124a17745d8863f122a28845ba4bb190521d6c31f89151762135426b84df12322edc48e4bc189ae13ea5dfc1c10dd12ef6353862697771d5c3d94bb990521d6c41a8baa976f1bac07085f900f2017402d805911362edc35285810a221c6c20683d707b6006c2b086e9067205225dbc0990c821b4a5d8c41f0dd624942ee880d106a146c31385990d4e1cd2070c9250a5e03844828529123202e42ee8533122a135c1f78ae2974b2c6451040e1817214bc0708bb1174a24a25dac4d709f92ece3538b0a976324942ee8baf963218125d3c4d713712e162bd871a94c31be4431875b110220be35487248bef177430242b188e2158a070c0e10ce2249433987191259038649285f70ce624b41ba80e112520d3c05c852f12120bdc51682b08bef0384494834f017214bc49285dd0bee242417b8a61056117de1a789250bba1814416875310f22e12282cb5b07de20ba070c34f020617e404c805911362e9c5d786710da61c5c37f850501c2037415a8019003602c42fb86e8975f02e45d2c52f124a17745d24bad905218125d5c41f17531aa43134ba78a5e24942ee892d0ce62e0c43c8753105a18125d2c5310a4e245448c84d707de20bc3044ad195a21c4a58ac9bb170514be29789290636072c2978b1512512e8e0768904962b0254320820c937726ec416452f962a14ba5d0c36712212e7e3548628973b0bec1e34b9b89be2d3a5ccc3ed0c052e5e2708740972b149448a4b938ce61c4a5c8c37512112e161ba8b8512492e3e1ba82c2971b136c26e89d897171bec4e982d28ceb177433a83f10c052e2604c86710da52e1e20f851e970b24b45c1c6730e1d2e06298891496ff233c44b808d017a030c4ec4b7d84ee1b6a5bdc717125910b628f842d02211d0e43887428ec71d8c03b4b7981da147a5bbc0ed05a92dd6293891896e309bc1694b6f8cb2195423c84588a5f072c49285dd0132025429786710d9e1b4c35386410c8624a45b7820303d22dc25b9c09705e62d2a5b7c929122a177417786fb16db218c3ad883516152a6e06082aa8c57031454d452f9056072c49285dd0bf2025430183e316da24541f789190a5e24a431582ef040607a45b78b718c5227364e6883496df0bbc4928099012e017402d86a70d521b3c49886a50f8a24341798a2b12111f16377839f0e6d18ae49285dd03960f8c5b6891507de24642978929012a1bec431875b106a18ac10181e90ea918ae49285dd03960f8c5b6891507de246429789290df6218c3ad8835101a1efc1f38b0b0c561d5620f862c8c571aac181890d0eaa0dfc186831912122414137862b05a51d5631286a912621aac35388cf112e023439d859914021482315c8cf112e023407280e9138514be04c80950a5e190448286d1040e083420f86a703d20bbc18483150c562434484883b04de03b43aa87c505a92db604c809500fa01ec46986430da2081c224820d0d4e07a420a82ef0c5620d43ad88630df624a418481f9003a10a25b5c2070d4e07a43144b698ec2015a5b3c2ef0df52d961a78b6396821c425b0ca8b0df126f64de886696bf1bd44944b5d89ae031427e4b5b87de180a5acc3ef16af2c643014b5585ee1be24eec82f0c051d063a089dc96a70dfc1a783c296a31bd4431875b101a2d3e20f851a969b19cc3864b4b968a24325a4c6f5018a2d1e5a3886c90fb21f45a3ca6b09f9)) (q (ReplayFast.packedGroup 6 0x15e429c85cc986f190c10582050096079c00c80fa985f30bc31349df8606277c567899298670d3c38749e786c20d9406f44698bb2176c2f1898f13220fec23483e093bf279c4cb830305120b940fb81e91542038c37a886b10c6214c441883b101a277c0c9873893bf23a448c808b18661cf435389df0c5230d62f18990986716642d9851d1863137c4c649e786060a2417281e91542038c37a886b10c6214c441883b101a279c4bf841f0c5a30be36a851e93cf279c616c6a71857190c614c4d30da1279e181828905ca07d414482e503d223a445986f517ba21ac2ce8853131a20ec31485d913cd309e202861a984b07a407182e298470d341a2816313c12bae34d8aea98430bcc1c98960983f09dc1c2832c983b13a42c0871b166e0bae2ad824f02c6282403342e385d61b841714c1b883e1bd45e2852098330e342d3872894fb163c53e4c178dee29443164c1585820af40b680dc967f176c59f4c138c8228d2608c87709b2303e42b86da96fb076430e4855910621545be4ac380822b0a606c6bb07561cda605c6bb0da1301601680310a1d30061f7880897f30ec439c4a1984e209bc4ae49f587de27d450c4bf786ce1c6a5f7c8f901150f7e2ae855f07be11c25f5c1630ac12d9e5be8b6717712a1620f86db150a189a5f1c86f0ed927d64fa885a97970f5c238438f8c4e0e3c3014bc9805a05b456b4b738db62d9c28d4b53805a00c42884b4b80ee03cc3b988510f092c3e43b8be295c309c4154480989f620243034add87520bb20dbca65036d2b1e338870c906b15dc02c41b780b215dc49682ff0132025c2b289190baa14d42988905036e2452402c63b0e0906de26b841f106a248404c86330da61b4433886850d4e24942f181b710ee20dc31341b7900a21d4421885709f613f438986550db60fac1f281b704762dfa41ac0990bb60fbc27d8803110620d431386a70c821b42403c869100d29962bd8058905b21a441649e793ce1ba2444cc0511110c2e04c809710ca219c43b886910ea221c38687110ce20d3c36786a706151f263f187c894a72d4c3934a4783c6080a05ac0b5029128be3538668945727fc4094a25948e20d24f7ca570e4926f6354892491031a9c393478d86fe0b9202cc2ff013201643c6480b81321e3604b85d48ee31bd457084fa8ec318d456e47518d2e026431986d2888f202c53282aa86173004393427b883e2b3212ecbc905a5016612e892900ba016429385970a62245429a89051232247426f856504f624c42ce844706162422223c0c5088d09ee12e89290a6a241402e80590a4e165c48c82ff0aca1bac39c837f0ea22434185890905e209ea185c097062228aa13dc0ed018a09bc5da82d313a2200a12ec91d05fe016402e856504ba1674498830b1232165c13d8bf88a3318d4369427b923a1674498859f0b36137c3b086f910ca21ac431887710a6220c402883b0f7e20345da84fb0ec209ec1bf873b0d4e1dc428c82cf0c5d1dc6467808d112e147c20f8421122a14cc48280bd13862faa13dc8cf011a225c3b8851f05ae0b4c210827b13851dc6467808d112e146407689050a6624541f28a010c5a1b5c168476f8df6219443188771106215c3df8a2505a62804168464f8ee201da185c91d04ba167449885650a4a162c496891501320c2c4de432981da2e1a185c6a717ee107c52986f484bb247426f88cf011a1594185893113de1be4432886710c621dc4348883100a206c42b8887101a15242a587250e52146c28e825d095a05f41e780a300ee1dbc438878d0fee0ca448c858b110224b2194cbb509f6053c23b813308b60ca432786da93df0c2c49882ef012e2fbc4348887161e1ca23fac2f505ee243451789088617016402e830b0ec2165c29489ef12091d861778b7317962422192c0e302390c2e48e84df0aca1be44318883101a146c192858b0ec214cc185476192322d2c4824325923a137c4318883101a147428d886510ee215c40d8875119e023402c889700ba159449685970a521c3438885490a96241423c834f02a2090c25283cf0252028c5dc8057121a1d84563886f12221cfc3fa83250016116c2f586da9813107c603c51b10263016429883b0c4d2ffe4f786fc97f32c7c4864bf18d4e1b3a5f7c8670de92c7e3778b1e9747006c0a382b09423284432a475b8aca2a322dcc4df17710bfe5f785b912521d4448686eb17e224b417f856517f20dfc1cc891104ee1d6c5fd871112120d3c1888bfe8eb721cc3ad87bf1746300e293870697470bbc18e8ba305a52fe62dc8929012e0c6c1e247538aca1c423a8c097073e0c1c1e245b997e224b45f785650ea21bd4433875310f216e45fc890c8b732fc449685b9120a1bd4431875b101a1efc433875310f216642b2809717720bd407686d90e222d4c1694c0186fe0f0a5fcc097073e0bec5fc4bff812e0f1a2dcc75105fe025c04a80d7061e16e4093475192122fbc2b28bf1125a1bd4432875110ea2fec4888399012e2ff63ca83c297f70d543884bf98f2a0ef24dec6cf0dea19c44de4bf78d662fd62f1892497e718d42ed892097e3162c17f4bef85fe01f403c85770b6d220604c86f710c621943ad8751110221d4392870d0d4e19c43674bed944621ca5f5c2d50dae18a25f4ca0d0e212f9e506872497cb26f437b4be39056287a50ac5f51429) (ReplayFast.packedGroup 6 0x176c60b4ab38bc62aca29bc31f0a6d2c9631d8a92833702440cd40cb804a032a0e8c02703a1074e01381d281e700dc07941f1807207c21fac02907e90fce01483f2808f008c02344c581261312024c0230091032601280c893bf0c344ef4b2180622c9252dc031164110a60218428884f010c213440f8062103a06dc02d01b5037601680dc81bf00b406f404d807a013207dc03f01f503fe01f80fe81fb00fc07e4101807e0402205c031081507e602081f8882300c4208440d80621032209c0310825079e01781e690cf12245e547bf80622ce239fc5db0bca179c00581d30e7e21bc3cf417582ea0e644cb88671326296c186894f0726258418c893b05de23a448c8395072e022c24e837f09961efa52dc8671842264a092c04b024928ce235855a90cf05d44748919072a0e4c459831b0c821c2429a8531009a082c10681bd03f1215e2e985cd035614e2415c87710ae28ca3dfca5b04de245c45888e70d4e30b436886cf0dee25fc31b867110ca219c431898f10ee21a444185db1056221c3df86030e520b4416983e702fe03944e14c21984223a448c8175072a0e5c04584cb0732265c1bf8c4f18b2296a610c1750726258461082f5129e24ec630c36118b706ac57f4c59923222cc35386a90d9e315c4c84c4f86ca31060d483c690eb12fc25986d0908f1b2c25a86d29087012c226483b85e227c23dbc853108d0eee1dd86f88f6b012c093478983c20832312c8690f6d14f62ce898c88d321dc42143d18dd61cda1ddcc4110c905d648c88b318c2316c23489930f6a0c6449d830d129e2d544338869110e219443b88750c4a246445987250b3205d41a7836507760d8c38880670aca061626885d282eb06144b0817512fe11a44c986250f6a0bbc18c893b061a253c62d8b5510ce21a44438727071a1c9443688270f1221ac429883b10ca21dc42b884310ea09bc474891911660f0c0cc81a903460f4463186710e1a24644598c590a7a26421e8c26f11d2245c45888e7123231944c885e3146618a431383d1059e10744e180bb021d14f62b285990bc628cc32984d50a7a11446274c658d6e1ad40454c638d9e1b2c26884cb03fe019c045821d04a1316e48c88b318b631864ca8367078605ae38c816b0e35316e353846913261ed418c893b061a253c5aa886510ee21d448c88b318b60d3c1b283630e1e019c62fc67118bb13443674c5b8d4e189448c88b3078606a4354899118b3315c3678af309a208940334c578d121a2c0334c558d261c6261ec22506892f8e5f18076901b0924118462588d2264c0ba897f132e1ed418c893b061a253c0c2896116aa218c441880d10d6214c41d82ef04de18940768c2f883e30ba3dac18512c211a44c9817518aa253c17986f710ca218c43b88830f6a1efc13788e9123222cc1df83c5069e06ac154893b009a072c0768c3d040531561b083be98a70d7438840c181820d741554c5182b20aaa627c55b13191da602b88250ed131362ce84df0a35204636a86028edb19c4310446982ea06144b0891911660c6c3b689950c8227344cb83bf078a0d3c1b0836506c6253c03388390d4e09bc18d897f15261b7c3848c4f189a221c20f88690c5e20443db81e9059611a2627c8390d4e1c942cc859d131a171c2e5855b091a1b4a626c83710ee21d438786711897172c36948398d96124c3684811902220e461749cd8c820c6c37587048f3306241e2476d86ce0efa0bac18512c2245c45888e708562734177831b06320c344c9893b129e09bc0ba899701da1bec431886d1106209c3df878905a60e2c1c6876d185a27ba3b6c5a500ee1dcc3b6885110de1e643ae80490222044c060819a989306a41e143918bb6263a0bac26f0642245c45888e70e42189407686fb10d6218c43688531106209c41d87bf101a1e2416a82d304b21f7c6178423084231240ba83909893044c087804901761d7c3a1c74300151896353873b0b3203b437d886311061efc40682d50c4a1482579caf30689310e1a780b9055527360c28961139a24ec0768c4713260bd437d886510ee1ed443188830f7e21b44138789030a25841df83c5069e0d840cc894f188609bc15482e105a9311e32285310e11279e1b387188a6f191429b870885c3072c17049cd939a012c45985330356049c4f383c0988b072c0f4820498870114025893b01da0bd40894a0d941a1c3a620c87710ea1c3a4f3c0ab13cd30fe1228344987b07a416a47df83da179c314439180ee1f7c1c84c3b845a0d124efc1e315f911a615481cb04090b860f48202830b0c0c0c282e303d2277c376899305c2263c234897f083e1bd44358853107618b431785e30d4e264461cc685186f18dc365446985c2263c181818505c607d40fb89df0dda264c37789970dbe18f42348af18d4e30a2234c6f510d6214c41d82e303d223a448c862917ba18bc2cc859d082a2634234808b034605140cb44698bc6264447488b308d211ac578801e939b012c0d5853302490b86181818505c607a44ef86ed1326176c170897f083e273431642e193be176c181818505c607a437689930dea21ac429883b185a18a20c2c303123222cc0c28637078a0efc0b4836315b2019a0c2c9df05c2038c18186ed13261bbc4cb88e9123222cc1e283bf030a05a41b0836300ce30dc4bf8c1b0b3216744c684d10356))) (q (q (ReplayFast.packedGroup 6 0x34a62b28bfa9a4f21cc3f1854890ff1f5c43f4d2589fe348e535879a9a4306ac2e8419b89d215dc286415582aa066a68fcc6b0e4d34762c8871a9a37299c27f4c6d947a1a340db871698ab31b42c88c549a3327cc3bd4d17947a266c45f86a29a270fac2174a3d947a17b4346802f00621882405cd131015345601680311166162c2894d13812e026417f85d698ab31b462a837714f9344601d80370a3d28f651e83791529343e2b384fa9a1b14942bb84e9199d342e20f8d098c4e1b5428d4d0786b21c42682c2410e1d340e33d870e9a030f5c67fc489081933f626b8b4e99f717a43a341b9882e33ea088c1b902212b4e5698bfa91131abc20e888915c933ee270851a99f3137c3f34cf789ae146a67ac8e90ac133ae675855a99e71a1430d4cf1935617744d24cef841e0caa676c6a9135933ae0c7856099d3058405680da98a309c462846a184e20aac196832b017e05ec3504c5186a6314254dc27106a62a6a673c3570e1e08f41954ce587120e1c4df4c8584ee3212671c9090026005c00a88508a7f2a245fd417790ca218c3e98a55065a14fc39440a382ee028c09a4b6196c22fea670c41f086920862ba874d1041337e0ac8a2d945a0aaa66ec01510b903ce290851b014a03ca66dc9bb0e1d33663198a4a99af1aa44d541118c9a0862011c025004601540884cd583660cc2669c4070c45334621b8912999f101c2854ccd8802142a665c7910269332605f8134998f137405f84fc998b27fc3bd4aa38b4a2a8a256c4ad0a351f762d287dd15c9330e5a08bfa998317744aa4cbf89ae2f1a65ec4db09ba1d0a65dc5ed0c392eb65e38bac99732b143944cb789ae31ca65ac6f910ca298c5a38501193a0fc45b44cb3955a1f52658c0bf09fd32be1f78500995b161c5914cab89b617a43c94ca98bea088c3344ca789ae1472652c4d70f25328e1388353018e0aaa60ec18907852aa600b801300811a8612b8aa885d71c6c38b82eb0ab91a4e63685850b0e1a4a295c5810e361c5c12784e916a63074295868d0d42019c0b1816d0ac214445f5c4b710cd14ae2c0871b0e2e093c2748b53183a14ac0b680671412158405688e88a57093c274858116a61434288852b092e103403383d717d532862f18bc691171c9c3eb888a993f0f8c27f44f9855a1b5427c8606993b136c26e874099371aa43934c9989ce1d1a64bc68300ae213a52bc6f714ae235a64ac5e9192713943f34c9196762da2647c7d5103a2cf41954c8d946e1c92645c5e318113226319861c990f0c743844a4b8dda292a642c38505a5320e442872499031f9c5884c7f8bc6268a63ec6a9134531ee1c483870ec531e607182e698ef04c44ec4b2b8f021d922cac48516d1164e63685950b261a4e3498b2a923b247400b8013002a206263ac3f500161faa639c5db178d31c613887e698df1f8c5078b3d0ca9318e631813298db1c5c38d83790d2531ae3f3888498d3203c5a74c6787e213ea632c6f510ca176c3f34c63954e26fa62cc27705a1313e10f866a897712cc25d844c984308b46114c1781b20dcc15f4c0f81da14825cfc9670ce62592552c26304ce0722480c22d18ae19a247ecc570ccd23e604484b711eb19bc437822e91e3178c5cf48e591ca23b64d78673135123a60c7814891cb26bc46d89a891c3176c339860291bb216441288db8bba180a46bc3850e51234e017802d058123462fa82850dd1231e27585f30dd122de0c980fa9127064c08041c1850a1ba40e082bc911f00340078292910724f4076896290ef018c0a44871805e00b416245178a2e0b52437c667049219ba00fc8b3003d2186453886090bf231c42f485d9186217242dc8cb10b5216645f885890a722bc429485191462142413c89f104d209645d8824903722ac40d4819916e2062434c3931549022e44d808a902b226c40a47f791321fda01ec02b007900ce44880328fc300843f0404d80560132023c08f008d01260478048808f00d40234049806a0122045c8930115005e00b808a802b005404540138026022a00fc8e9003d218646e801e90bf23f400f485d91f2007a42dc901003d216647a801e90a7239400f485191b6007a413c8d7003d2096478801e9037238400f481991da007a40ac8d3003d1fde468801e8103020400f407f80fe007a021c043003d0106020801e807b00f400f40338066007a3f0c88f003d020e041801e807f00fc00f40578fc2015a005c7e1001501de41280768e9720943a5476790a21d9a3a6c8510e991d2642887488e8f21843a347cd90c21f323d1c8610f451e0643087808fd321c43fb47ad90e21eb23d0c8710f411dfe438877e8f5721bc3d5479390d21e4a3f3c877181d1de643b8778837721dc0dd40a990ee02a23f2c87710351f4e43b87d28eeb220c3ba477391061dca3f1c88310311f5e3f187d682bb209c0ae476b904e1daa3cec82710290f4e42983d28db7217c36d479b90ba1b6a3c9c8590db51dee42d86da87a71fa41e947798fce0f4a3bac7e507a506ee3ce81ba8ee71e6c0dd415d8f260572054c77901511dae3bd80a880ef1dd403b47678ee601da02bc76b00ad1d963b280568e9b1d9c02b400b8e9a002a3a5c74b00151d263a4800a8e8f1d1c0054bcb8bba27d21c7c5db071d280601b8a00938700e44e1416b812e05aa5d1c4f117451cfe013873e9673) (ReplayFast.packedGroup 6 0x36ce016802b063a04726d8c0c51a9d36ae12e802d005e36aa6d3c8a70d4e36540b98db11b4e0e8c39c4db18daa2264008800f00420034375885d1b5a138c27086f910d627fc31386290846270a6d3c011001e00342da8da69b5f2f1c4314b8f84ba00b40178b8e9b5b097417782f311a6228a6d5c311058136a61b083449b4f137c40c4a0385ee280a6d2c853005a00ac0d58533023d368e23d847d178136860ad81571769366626c8b489b1b0e344df410f81da043a695c6e1073232fe2d58738996b0d541dd4b8b83ee0e6c171488f96821c3a438c1ab023d1e663a2817f137d0ace44c80210d4e1c9c392838b1aa62b32149c22b0cd1097612e82ef0022003c0068d8d10ba1b84136829311960acc35d86b90d66022c45f85e307461ce42da881905b7137c4dc42b38dc20044007800d0e6e0dfc16d888f114e0c3c5c58826852709741778011001e00346c6885d04da1b9c3728899112200c4010802f05662d4c459829310be1be4432886314c62a2455e87990c4222ec186831910a2209c6ac80c501820ab42ff81cd0ae232d22fdca890bf61c323ccc6e5006200bc3cc88bb0c6e187a3ccc011001e00346c6885d10be0bbc33883bb0df22194544870d02b615c44318abd14c609b42ffc2ef11322244008800f00420034186831910a2209c6ac80c516d20ab40e68c9d178e17fc27f42938566097438d830305250ace2b28011001e003412e82ef04da21c4432886315121e644598d9911760acc42f870d09ae17ee53187e70bf613ea159c011001e00346c6885d04ba0bbc43888630f3222cc1368cbf0e320d3c159829310a20c146954cbf8aca1a1c177887110c609b44328a891b3222ec45f85dd197d366637280310022003c006802f0c4219c434b870d10bd21c6008800f001a363437c885c8f330044007800d0f32162c42f479994aa1594008800f001a363442e825d05de1b94018802f0df22194544870d0ce2188445d867310b221c46cc87990e4936663f186e50d4e1c8c33384510aca0044007800d0aee206426f854890e30044007800d0e521e662bb85c78b3a206212ec011001e00346c6885d0dce1b94018802d005e09744288799003e301428885651b32232c438885f0dea21944318a8914aa1c343888bfb0ce20d3c40d8621117619cc42c85c706fe0cf451787268b8f171c1e04871801e0044006879910e2007a6ccc25d111e00b40068011001e363442e825d10a21b84136802b0e6e1ce435d86b90d66022c45f85e3031216d40c98819023a137c4138bc705ee29123ccc25d0dc23664465888f0e6e1ce435d86b90f32022a447c399073e223a6cfc1ab07893666007800d0022366443589ff10ca2ae4372805f005600bc6cd86370c8622ec10188af03d20fbc2ed88f10c52180c42c86a70ce219a412f822f051207e26cec1ab078d366e015802f04193666008800f001a36346cbc6f510b9364e2d78a069a57280c41348718dce00c4016858b0a2109766c9825d119634ac008800f001a363442e8281114e21c41a7828311560dd442f8b110022003c00686e715121f4c3888c1f0aca04a45a9855d116615a440c4d2b850622ac008800f001a0a044538871069e09b43738899004216641ba885f11ae221c44287bd15121f4c67387110e1e307c2b28153090a2d4c5b488b30f1634aa12ec6e104ba1ce439a86bb0d720e8c045425d9b260a0445388710dc200b4015800d112609745c5889f023a0edc39b8d958d761ae40454b8b8022003c0068d8d10ba09b407682f5171509762cc8011001e00346c6885d04da00b401585b50312206408e84df104e2ee407682f504b9364e14088a7050622ac008800f001a1b84016802b06fe0e1446587370e721aec35c86b30b32022c45f85b50312064c2f18819023a137c5b388269b2332743cf81d09b1f177c2f087409a370fbc51082ad0daa346a6c6c6e1152719045494d8b8a6a049a524c4d7018a29245dc4d899a462d726c3c3990e7136161f88d8387d2276244dcbc710e51a4625b85608527003c006837506ce0a4a295c89b0022003c00680ed05a61f1c3ce8bb9194e137c00f852b103117de0e785f68d1f1a4434780669b03018c03086a49aff147c515ca2b0c592be657c84349afb108421189c095071c6438b861d02e22a0a6bdc51f1af31f9c4074d77827e15826bac8790e1d35ce26b80c5088e13fa6b8c3d5085135be26985d69adb21e46b5c82d0c0535a626f87929acf0b4c4f5c9eb0f8135961a382470699085e12981b3042d2036555834b04c220326b1c82d0c4a35863028d5f8dae0aa26aecd190c05356e0f186910d1e0af4160816d00cd275e0e689d69ab30d6c6abc67f0e1d35562f082730fcd354e01d87451a99354607489c29a9f0d542b48a678556299c27e4d4d895606044df4d4b85a6096416a441789c2105c28f4d49817609d41554a1b982e286a47ac6e511e9351e00a8017007d049e0d581268b4316845724d4389be350a6a2c02d0062144a6a1c59d169d35062938a3e9a7f176c45d4cd18126023c6684d3d8b4a2b9269dc4d10bad34e64158a729a6f13642a54d35817228b2699c1ab0781280e0628b5514060aaa698c1af04720862664c2af19920cc2697c1b103a52e2626b8b889a5b130c2e646498faa221c3244d2b8ad234aa324c32b0c921c9a695c0a3194d)) (q (ReplayFast.packedGroup 6 0xb4015853909ae107c0d583250a3d2fb602f83030c6e366a5bbc1b5035a0aa25bac5db0c05127e24f84c496a70f944ec4b2b87de2d6c36a84fe914f03b465348938ad21c42448cb2b01911c1e26c856909f91a8626b85ff8b322d3a2e3c4ab0c4d106e2d2841b0a351656431875710d61fc420f8b4f085e166469644a38e863532216c0c509ae35cc15587b30f761d5c55a842c888f03142238b5c854f13645ae859d16e900c6018802d0a4e143c36f831b0e0d03f631f870880bf017c461831b0c82366a02fc0fd04ba00b4017805f11460d8416140a5871a0b4c0bf872881171204386405f814a159404588cb0b2a229c17980fd0022003c00686a10df2218c3ab805f0a52209c5a984d509d2171c5dc405f914e022c4658595014a03f435084a311760bcc37c8865054e159413786f30022003c00688b30ad2206429c80fd04ba017c018802d0056003c006802f063206ac08e81011126064426b8085028a1f9c1a6855f0bb208c4330862089470bcc37c886313a2295443587f110ca2af45448a6315720a9c457826f11322244016802b004235645f688b30ae215cc1f785ff0e8a2ddc3af889f008e06ac21b811d0946038c60c8d4b137d2fb615388af05e61be443189d110d627fc1378011001e0034294882701da0b4c2ed841f18361c8c31346a1854e22bc2b282f304de0044007800d0ee6209c37c88651572298c5448abd01821a8445d8d591a8a2dde44c8891004215c40628d1b07de2da40e68c9d09fd1a8617986f910c62744137825d00be00ac007802f0c6e1a8434282070ce207a41dd82d1069e0dfc1a2825f046122fe1c680e905a511f61f6847d085d1dce18c812685672f1428f42a785e609bc0158011001e003401786431b36081c18c81e9104e1be443189d116ed02962ca80fd0642022c46588a700560044007800d005e02944298643040e30a413381f8814b00ac01780a5117618dc35082070ce21a140f4870d117e2fb447840a585e609bc44c80210dee2194435886315722a2455e87f113fe29544e887110e1a35641ae86710cfa19cc5b4874505661b3c26185db0fce0a9c15681cd0c0210bc44c88910042107420c8741014a0b4c6a58d8c854f176c3d589d104de224401080a1054e181c1f3874103da1dcc168825504351a86018802f13d5165607e8011001e003442f8595104e0034007801110be0d9c3504b8f806200b42c08a6d89d21442350c00d001e004442f8011001e00345c2871b103215942c58d991165165618c80fd06ce00b4015800d03560f0408e8397020103f6453808b11561a8407e8595113e232c008800f001a217442f8b8f10a20bcc54081ab001e00340088b8f10a20bcc1c28277005a00ac6d582d28b2b0044007800d10ba217c465838504ee0bd42ca801f0b162d4c26a84e901da2064169859d0f8e1e745dc459591960034007801110be217417a8b8f10a20e1413b8031005e031454082d10b2a22ec34b89eb8c6e188a2caca6d03d22264448802b004200bc0d681cf040e190c37d88af10ca0fbc2ed8ab914c62af427f85010c06328c64e859481fb003400780110d42217c04588cb01fa229a295c5db16e503f6007800d00222e3c42888ab070a09dc07e8c051a2a31b429a852b104e206407680c5170a0b4c1a789ea98db003c0068011171e214407e8d8b104e31b43f387c113e131b6007800d0022178c42c8c6d1a7d14ae455838504ee0044007800d0a6a209c2ce852a9b170c740934d1589ae3016008800f001a007c2938d148d4322ac453808b0d4230126b3c67d0ae21c32350c8cb0022003c00680fd1ace1a8442e4d459a8a007a350c355070a09dc44c889100420eec37c886510c62a2455e87d314aa2fec673872711ae297c0bb8c51090a1a844104d6781fa0d54465838504ee0044007800d0ede149c29a88b3104e03b40628d668edf0c6c3208708824f00b4015812681fb00b401582ef05e20bcc44f8d8b1185022e3b7808b01f9365616083b5058512a625483cd879a11621e8c795068d03f6006800f0022229c07e876f07a221746d688930df6218c3ab85990022003c00685ab1032137c5dc8b4f1b4a227a045c3a1074616bc045476f81fa229c007800d00223654428876f05e60bc44618db5113d1dbe39d800f001a00446ca885107420e8c045849d06fe09bc44c889100421cd4375876f10b936c626c8db09b6f0ee42e84db5863a28726d9c6df0e691c5633887149b4f13a45a94d9584ba00b401782c105860ed439d40fd81fa3016451825d005a00bc3edc30d0581065e3a687db06bd06262da855a823f189c31785e5140103f64538d951b4e0044007800d0312217417983a30d4e16c439c86df0df6218c3ab80fd003e30142948525104e0ca445740fd914e0bcc37d886b13fe1f7c431875713a221b40d1826f02e622644488011001e0084006811f1b66209c07e80ed018a065c6a5851f02521dac6be4db3805a00ac29988af083e147c6d5c0e30632047208fc2f30df6218c3ab89d110ca298c1378899112200b401580210ba215945a48cc7113e047c0718d4b1afa147a40bc5b10e7106261d18011001e003437587390b32064c0c48db3104e2ee4409881713fe1f2407686eb0d4e00ac008800f001a00bc6d5885104de0bc416a81e9164a0c6c10488bb0c8a176c313841f115d) (q (ReplayFast.packedGroup 6 0xc945da84ff0ae615c46c14b6b80fa01ec03c8d9919c6016c4de85f503ce1b341ec89290dea2194431875710d627fc2f988150cbe1b8c2ec8511015a02ac59b891d09be1f9c13889110dca1b742ec84df0fce09bc4868b6b0c5a146c0f4859d05da0ea44984b6b883e2e52366c92107b224a437a886b13fe219455c85d90132025402e83e31b6a180c21f867116d61b326ccc9bd061a2e02685c3d912521bd443589ff10ca2ae42ec8099012a2ebc51086711b312e0649083d912521bd443589ff10ca298c55c85f30bea205437286e30bb2026404a8b811a160b040e58baf0c0e19c41f18511123228846ccc9150c8611245de86cc9a17197c371807b00f201f405c80ad01a2157448c870712392e061ec89290dea21ac4ff85f500b6079c2ec8095041a080c32181e90eaa24524dec92107b224a42ec89250a5e19cc5d7465f87b224a45c08931137a24842cc80990dea21944318ab915122954392872915ca1a9c35489250d9e0dfc37285d9119e023444b86710cbe1c3438786030c0a0d3c0ad823f09020d1463d8910937b0f6449489310b322f742f689bc8c27026402e8db50c1e184c3664b819016342c5c0891507b224a433886f510ca2a243868dc50a4a24625c0c59907b224a403d807900fa2e02685cd990b320f6449486f510c61d5c43589ff01322fc46854d999b3236fa6e2c07b00f201f42b485ab12392e0637a88630eae16ac5cd891c87b3202c5c083d9124217b440581b70132025c03d807900fa1d44319892d1b7e19c429385d312321b442cc84d70d822d3c5c7880f123a370e5448dc18ad21c326dfc0990da50f6632083d88cb7135c60443d9901602641ec8dbf0cb61b4a6dfc0990da136f61ed84109b77051c2b04db9883e0e3a6dac3db081936b629385311232245426b841f07de146c3018ab9101d36ae5028b5a9b4f203c5dc4da589be31ac0184d9b81ae14326b8c44d1ae2113a3d4c0770f5207c26ccc6431229145e36c851699ff26dc67f4d978e2221e44038aad0f2613f414d86f89b1b08b43364d8b85060af41b5c36906d6019a6b9c2850be2356e16082bd0c3a187c0b68497049e019a6a5c28f052221826a3c6dd0cd135163708347069a05c412380669a13288c3ab8d0883630904150805716d21f9c42785fd03621a042f487409a7f13c42778860993312640b8806698c7139464c436f86de164453e8ad706db0db438c454f8a9e15240bc815318c50dbe38d871706de2b5a696c4d9137134a641686251abe181a68dc4d30a4a17325ccc67d1731345648680150026005c430460b8052009c3054c5780ae213c340469189d21a4459b4c55920a005400b8013104d14ae137852a94371b9c36f8d2c81630b040588bb0801b003450d4c43801a351a347c00d0d1d164e0068592984700346ad4a83801a2a0a175c00d05d51a4e0068692955300345544901801a2402610c00d18410206006808091fb003447e407f801a01fa01fc00d007d020e0068082808300340204043801a010a575c00d15d529f60068a7c982b00346114bed801a315a5d8c00d18292cd60068b34965300345944ad7801a2b5a547c00d151d1a8e00686a2952b003454a4a71801a29c2593c00d164d279600689e4942f003450b4067801a019a4f0c00d13c1278e00689e2971f026404b8bb095a705c40b28348954316743924a7f90ca2ae45ba4a47891211ba4f7c1630291275e2c587169197221c5568d969187091411748bb8b3a27ba459c69f0e31059e0b383c282d70c34006837502d60f1a457c2f304de29fa455c30d148d228e0068c54913f0fc41f489d690d31604274871d18861442251c6d7013e1c9439386270c520f2c0da82590945206628f84ab0a390f460068041007e09b4137827110c2206c3778adc864b073413982ac80bf0e7c017c30305c500b65698a268057062c07d40218d86174a008c56f0e21003e2d18728801b0034181805e801b0044006800f00be0084376885d005a2fb445d802b005e0c944578d1b0405008601083258c86366a12ec39d024f068c1e2402180420044007800d1186217401686fd10c61d5c192802111662fb445d88af07de0044007800d1186217401686fd10ca298c5e0856509ae14e42ca4021804214a409340218022003c00688c310ba00b437e88630eae2194544805f04ba209c69f802101c603ec45b82dd0316227c434885f0e72232c44c88191b4e15941e8489f801e003400888a310a2017c455889f163e232a44fc011001e003444c8819171e369c694885e9133137c68a40218022003c00688c310ba228c42884f3005a1bf44318a5510ca2af45448bed1176017c12e889900422a8417388ab06fe0e7c54d88cb006220645c7885f1ab20d54388889f1969230e32088c29a7f017c12e800d1a5b0b94174839d01f5230e6968705118534b6457802d17da22ec015802f0412346e0f4841f167134562ce851c959f1d7402348d387521cda44fc67d10411dce2ed862880631674394402d801a0044007802d003e00c442e82ef1146214417b889f0a521dca016c05f005a230c37682ef159d228e12e88d2805b1bd443187570de613cc177825d005a0044007800d005e0c9441382f71145328e26b851e91470b044514325824e14cc1924c6d8bca179c3a34c058ab612fc333476d8bb21db2192c8b3115e) (ReplayFast.packedGroup 6 0xc3415e489189ae2cfa296c52d0a19220605c82c490d30d3c447481194c62ae4408483b87321cda0e2c019038a06f45d84811902213ea41ac26f05a920562f081ad0c09202e1cf8b2e8feb0d9c38e47998d621c9c12c87728ea30d5c6ab470183962eba366c6f5161e219232fca7f0de917fe137883a87b32fa4393409987e21dc204bc6730bba2e0c302807d869e072c15e407b841a082c0de81e680f319c44fd405d84b626fa02cc05d00b224641ec892d0132025c40585d30a4e166449480790b5624c437a886510c62a2452a87250e521a9c1bf86cf078619c4619407980b22464405807900f601f448e84df0132025c02e85d30a4e24a42928915094716645a8405d80b220d448c405989ae01642b2805c86171ca40be851c80bb01744058535125214cc48a86f510c61d5c27980990bfe215a02cc05912620174405853512520f64496830b0de906de2b98710812b15c41f584fa811b135c3b8405980ba0f644968097012a202c29a853309ae24a448a808d0ee21bd41f183ef10ca218c4908a6315121d5c27e80b9083e147c071811d00b22b1c30d81ff0c4102361ec892d0132025c5db405d80ba24c4482808d036e2ffc49441b780ba24c440584d7120a0f644968099012e01ec03c807d036e14c42e98b8f122a16646e2891d18d2135c02c8a63151213f427d88930e1a0f8c1f783eb07ca0d3c338824312422dfc30d87011776107c2f3826d16e5023604c8097094616642e981b707b224b402e893110ca2a2425185990132025c2e98565163e243426b8a63120a13ec431875716ba242432f851f079613f4061880b09e6023444b853908561c4438684830486015c5bf87eb04f217ee2fd83f48cbf038c0768ad51219128e431875710ca298c02e893109ae241404c80971772147448680e30cbe174c2b284a28cbf298c02e8931120a0f644968dc509472d74560405d901613cc04c80970946174c2cc805d0e4a1a9c36886410c8614e202ec099012e128c2e985991016135c44387bd155a2d7c298805c89470f6449680970aca06dc49484a3110e22145568a890df22ccc38844a389e6202c0db853909ae0f6449684a316bd19761bf8880894715944678099011a225c432886b14c62a244ff84fd09f61c3433886d30d9e2fcc35384a30fcd184e07585a70a3912b625784ac8c231d5c52a8aa28c1b13c44fc452f8d621c9a214cdc310c90f76236855a87b3299404c80971016174c2cc83d907ba24a429782ef0fea24142998529122a246437a8671012e025443288631572298c3ab8ca701c6047405c8b2b085114be297869707b114be532871b17220f74494892114ca1c6c1a783d90ce2202c37d886515722af46b086870a5d11f62ed8b5a88531a5c49043dd87b219c404c809714ca174c2cc880b07ba1d446d6892087bb176c490868d17e90f66532871680bb2d3c48a405b8bc6195202cc05b12420f64494805912321764467808d112e135c37a886510d6218c55c8a630fe227fc3ab8a3900ba24545108b5b07de107c5a78241178213fc313862d0a3e11f40ac825b0f31017603e83dd00b6016402e8dbd01320254321844887bb0f74214451b8d0e1c5a173c30d0405038617681fd05cd016607083e307b224a402d892100b224b453285d90e2e19c45ab43258dea281430340e180f201ec03e8325123a016c49083d912521b8c02c892d14ca142c28880e10dea218c3ab886b13fe17d42f98815019e241405586e50dba17642928915083e137c316851b16f207a42ce890d05da0e7c498432580b224b402d8a650dc61444490850b01c217d42f98815019e24141ec892900fa01ec03c80d119c60bdc37a8865157a02b42b0865d10d21c741388ba080b70164496805b01321a5c36942ff883e2fc4313405b80b224b4532860d16f601661ec892916820c942f885ef102a016c17f80590dc6017403e85ed08e2158c0568ba31222159437280990e221c345fd834f0ce2242416186110da50c961ec892900b60c9448c856509ae248402e87711b7a1bd44328a890e1a18046854325906a016a0d8c1470695016e32f80970132016c2e7409b8ce6181202dc65f07b224a4371807b00f201f402e81b10bda17bc2f88471102a156c48e805b120a026c48c80cf0a221b3451286128137241426f85ef0be2205404d85ed124a0f64494808d112e15a419286cd0df22d1c4328a63151220ac5e088930e1a120c6d0829f0cf62242366c097012a01ec177811d01ea24340fc82f311562422192c56907b224a42ec807b00f201f405c80cd0e0e2d1c67188031b2e0a5c5e3405b836217bc2f8881507b224a437280950206016c17782f71212078c10682c10c7a034429c405b80f201ec03e86e30cbe01740d885ed0bde11c42ad891d09be0f6449485f1102a016c11889250dca1be4192886510d6246441589ff0c26144405680d119c609bc138890d12220e4c1a646138bb2101c48a841f0c4e1a9c309432589b215a41ec89290dca1be45a3886501720314544890911260d3c0f182c283630f64494807b00f2016c03e8921137a17d42f988150dea026c4328a8917020bbc6cc8ce303ce1b345b589191ace0f6449486f510ca298c55e8a891ab20c9406384d7119e023444b81b1113e342a0d8c0c715721764467808d112e180c0d88606864b135c467808d112e))))) (q (q (q (ReplayFast.packedGroup 6 0x12c26e1c26904c219a2258c1fd1c7200741f184110f7e2efc03184b1002a09a43338dc30c8a1c5c0e5837f1c7b31fc57383251c792b9e57389b29c7b386c4d44e3b905227cc52a886b0e521bdc4d94e39803a103c20585f10c2e018c24484b189622efe0ca818d0abd12c600c80151232052413085610dce07220fecbbf096207f421f808709d2006434882df8a1a08ce0b0814883fb2efc0fe84b11c72185c2d484e9146613a40438089076617c414580190d221ba40a486ed00c208cc16f4e39810e2efc258801d0032103403181490d211d563aa898a83fb12c42748bbf0112021c00c85b31392156c348845f09720524030816102c6057c11981fd1c6f10fc2864e2b84e22bea0fec01d081a17c430b8e2b039207f41e34e2b8dc21cd2258c01d1c56117c25884b7081610fc2e64e3584e234e2719c5e30c5138ae5df85a91c5538c66eb8e2f85f60af2716c4d712e138ae043801d0032157c0a4806302be102c21f843d0b9d389e2cc8e26977f18dc3208bbe9c53268c4c18e1f883e24c25dfce1f0d220cdc38e837f07c60e645df8599096e24a4713ce2319722b9a712c9ab134a23844d84bbf9c3e1a4419b8399027e0d04274855b08be019c14783930de22efc1284ae7935626944d88c9b15ce2382711c9b3136a1bd450288e49c4331f43934e1b98fe386c63e832519ad387e31b801d1c3b190c2074e1b8e4e221c4168aad0c0e1bd44d244398b661ae421c42df8dd2072416f86f098ff176c63f4e19887e385e21e85cc9c2b1ca457386029c2707d40e44e118b52156a707c6e907261bc2706c55f066e1c72705c26f05a110e62ad84e90822103c24784390981382621d848f0815381e17782f305d23452702c5771a35380e4e182d09c03019c23288fc97e30dac5f84dff8322062c1a64dfd883e135c21787f30f3537ee031806506f92896512877287bb13bc1ee4d1d83c60c341624a959a3a2a526f3c0151bcd22ce1cd83c486f70dec4594df989d21a4443385609a6b34d42884ab789a62ada6fbc27f178d37d637282c09be7077c1624c77825a31da6f8c355115621fc1964def8d761cda6f4c5af0e6937966f28de89bdb0e4c1a34deb94e21c7a6f4c195097e09a46f3c013002e216a6f2c4bf032a09a400a4de38f461d926f0c46d1885127e219849f086d377e03384090a1537762948d0b0a192fd62d68bf49bb70c640d581209b47135c5b941c78cd6199c0e3822e9a27368c6894dd987461cda645c6a919150ace26b82b30de915362b4854c9baf0dcc1b880669ba7374c2ae4dd589d22cdc6e9c55b027e11940334a1b943607d4020432f86660cbc13e827f06b20d5c4ec461f83b2187a6e8c58d17d9373e0eb82bc9b9b07743104dcb90ca2a241aa827102ee2fea6e4c56f0ec5371636f8dc50d761ae400a88178746205a6e3c2290029371636f8db30e6e06542d78dc3874200526dfc395002936c61b2836300cd36be137882a9b5b114c3b14d9987c6144a508c5dd170619cc5084d9784420d1264cc6b50d6e004a02cc0591931351602c8d449b1701646c5436f80b20dba6b9c0591ae5228e02c88a2801b01640064d1780b2345a347c0590d1d164e02c8592947b016451e4c2380b2308a541c05915050bae02c82ea920301644804c2180b2308247ec05911f9005602c801480270164009401780b2005a575c05915d529f602c8a7c982b016460a4bed80b22fb25e4c05917912cd602c8b34965301645944ad780b22b5a547c059151d1a8e02c86a2952b016454a4a7180b229c2593c059164d279602c89e4942f016450b404d80b20132033c05900cd278602c89e093c701644f14d8d8486065a6c1c1cf143e090c1544d7d80b2160c2bf806682571d94095864e8137177404d4d678496079a66ec059002e33725f7c0590b6616d45f74d5b80b2078c6ad4d6194de00c21b5c05906d5355e127824d0589353e230855a9a9b143428885250819342e02c85890b1a019a653cbcf0ee531a62bf8560988719b43338263045d30ce02c80150026005c40d4c038cce300c3354c1180b21acc47e866b0e6e300e2fa8bff84c208ba349c0590d252fd602c846500ce15f409c855c97e7006c07d4b2b83162caa5f8c13f06952a8e3218aa297d30bd44a44be784ee30425ddc1ed03a12ee60d585d4976f190c3694bb587460e846714bb189ae09dc6d74ba98ce2130c36442d9870a09dc16c4ba38346338a5d0c0590b8606a45f686ce972b07dc5974b91870a2e3e3f388850e552e2e5f38b4c97032dec4ad4b7f8b4e1ca40be8522871f107c354838e96f71aa44aa40fd8a620c6c07e4b6b87de36e25afc94b04ee25225abc48b08e1226e44d870c96a3158c2ad816502912cae0598148961f01640098c4295ab1af439a4ac38d7e1cda560c059002a005c009885e9553012c1064aa38096082a53fc267122b016448a49fb89b227ea4dec26f137917de33b85f694cb01640b08066913f009c44f4a49807635f24fdc2711a9d27e61388db0937b0bc452448f9897e23e2498c5e3175124b601d8d4c925317d46c649258dd6300a490c3031715044611e8110918706fc461444587c61112015c0b30055246602c8ac2922b0054554491183960f8c31142d584ee0b52486c38518b124265318bc0920b031417882aa919f035c189c313058122ae1aa870e912f) (ReplayFast.packedGroup 6 0xe4c72286f10ac60cfc3744de592ca0bcc4a944c1844a19b21d5cb270e5e29ac1eb83d51b7e0eac1ed84ef0982158c19f8e0e89831cbc53583d707aa36fc1d583db07c606542608dc3136e1ad400b44c186fe389a1d5c3ab075a005c2d986b9098136d631b864308191a460ca869098070a0c6014d4192f22fec4ab41fd89de006c23681fc8e5f29ac397800d032a16a42dd8e57002d33fe2be8066989f135c4ca472f801a29ac00d84ef0e5d2dee4a48b7b138929ae006857714d520c6043883091bb0bf446e4bff81da24da53acdd71a3929ae19e800d0c7a2c82502c2811c6123e653a8bc0919712fc00b4877892a21dc209433d801a15dc19e487789d23404206801b03f920c604483b28e672b045f78017002a004c502472f87ae07f60fe85628d23021c0c688670ac518e64c7808d13490ee641889f314d621ac37a8bc113250cf600684950c86104a19bc995011a26c20fec165031a0522006c37f03fa0ee400688770c1e185c6e18639080238fc19e83371c9e020c5ff43379baa2cdc112833704a10cf627486910e661cc4334833d0dd11a462748dd5166e089419f86690e5e2c2231cc3b910ee183c6e1800d03fa0dfc47c8691032a393c627863907f6232a627c691032a00341dc88770c1e370c47c81fd06fe392c44584bf002e2ffe3198bfe8d230ee443b800d0d2218d47254c0386d60b0a43bc8f910ee38fc0068c03189e393c1dc81fd06fe33fc1fc863f10b6020c2cc8e5a99ff38fc727859909d20dfc680888b0ac21a9c25f8de50682005c33688530bb21cac4438bcd1615313e1ca800c980721dc274855b0c86340247cc399001921de00683b903fa0dfc3df8bbf1b761a4443b888b0e6612fc00b8599081e18fc728488b8cce19ac37183410ac121de13489b701011a462ad855f0dc60d04336400d8d2221dc20081fd1c7e0ee43078dc30c2e102400688f906fe222c1d98d4117ff004c465488b90ee38fc1dc86910c1e07f430b8401081216ac006c4e91b860dfc59b855b146604a40a4846b103601840b18bff0e3a19a442f86a70d660ecc42d800d19c6222c715487787721a443078dc303fa300c0ca88f9002e21dc31c81950026005c2cc837f0b563942601c3b90d22183c0fe83dd1c3221da519c4f11466004a43bce4b1ca6102a348cc4f03fa0ee443b8e3f09d2396467f801b00261a4425f8e431c6e300a67fc599189e07f41dc88771c7e33fc1d984e906fe36d41fc808310b6350472dccb919b936d668085610292018c0308db5188533fe0fe83b910ee38fc2d58e58980733fc601840c9cb313a42ad855d1a02390c71b4c4f877209a46278cff087a395e13486ce9cab259417a893e90ef1efc5df8c4f10ee39242ad88f9097e36f4601c065180521de3df8877002e158420886e31ca701946214c4f84d2313c60148cb90b616644654e5190ba32e442d48cb91961ca2706c60d1c1a156a727c013096e36ee2788dba97bf375c1438bde801b0a0417d800d057939361388df0877318dc1dc4e4b89120f5c2054e259bae0b0a691cd23178138564bc895704e20cb2635cbcf1261008e011889c8963178c6358c9a877307f41bf83e3077213a471f84b11bf2051c19b871d1c1a156c2cc83950732385270dc6a90e5538562d48de7002e3852706c86707ae020a258c7170961237614082c0896319041dc8e3f11ba386c1d982691c1a1b3c2e1859909610e3e4d289ab1362261c339838e97a326b44b58959128a1aa42ff8bd10e5512c61bf83e315ce389417783c7096232e4723c96d05e6256a70dc8dd077238fc0fe837f07c60e6c70d85990b52379c00b80131c2b2b0441288590bba19cc70a4e1b877235041cd88dd1c7e0dfc1f18d1b1a02157c721819b0a5201341818ae70dea21944318ab914aa23943938e1b0d4e072c367820309962452706c3b909d20224433855a99eb02cc07d48dd877213a46fc818d1c8623742d983a1002e004c706814891bb0ee46fc818d1c8613a42ad848907ae33d21dcc3b90fea237271ec5a9002d38ee322840e91bb07f41dc8e3b0c8223741bf83e31c4e1efc1f1860d0ab613bc42f885d140b216441286f5140a238246ec7bf177e0f8c725801700262b042078859104a19cc46e89f310d61bd43228cdc9c770e541dc4e259c7623943948887155a1bdc71243b983fa38f43df8bbf1c8e0ecc1dc88771c9238421dccdbf0f7e158436f86e709de13c4207803f008210fc1dc82e89c8f1efc72588771c8d392e2d9855b1c9313bc27880829c8f16ac2af4877802e004c43b84109c8b0f8c7134e43815a08ca71ec2691b7e1b3a1dcc3b90bad239647289b49b7f10f42478412896309a46eb82df891e1b3a0fec2df03fa12c471f8dbe85bf07f42588e3f002a098413484e91c7a17c433482df10ce156c00a82691c8316fc3674e3f832a063459b42df89d2006416f8df89c7b38f42fa8dc29c7b021425884e9003a00646fc8149046638360318cf59c6e1032258c1fd003a12c467a85f10c2e383400a8145032a157c43384651c7318d42054e0d851e09940e4c227039133d625881fd003a0f8c3df840f19ea06546df4cf592520a3c1bf8e0d0abe156c0a283410dc6005448c83ab0392072c3228e3c93bb26d44d4899711da2772258c01d003212c4371860f08221efc0318cf50ab512c60fe8e390c7a)) (q (ReplayFast.packedGroup 6 0xd0c71181c904a2019c2478555071d07260ff83be832704fc30b83ff00ce16a400b821d06c609420c4c4ef19d630147278016823f259c4de894081bf190400681890392095421c859901be064c2068db5091236ec2b0885d10a20cec08f866b0d4e1acc15c44399252155c176440d84aa16640e480df0312064c00683351b6a018c0328489091e36ec675885d10a20204041811f0dee218c52a840d0dca0d1433186ce881b19147008bdb1bcd0cd61478c3a85db0a3c19a425581be156c2448db48393110406f8189081a2fac67582ed051e003421c8db5091e072412a840d0b320f8c1a784a10a12155636786a717b914264d489af162a26d2206c18905da0a3c06f800d081910e61a282270b52005212ac2ed0392037c0c4800d04aa05143218d010872005435d822703e707cc13544a1935626c458a89a4881b155428441c98312037c176800d081a183c14786e90c2e12842848beb19d61f6c2d481c88fb707d437845098ab61574244813f00cd12861478554881b062406f860f05da0a3c30b800d04aa0514206855b0b663872206c255027e0a3c24487da85db037c0c48193001a38342cc8beb1b762174428885914c2047e01f804105de0bcc171886081bf13a406f8e3b0c76037e535818909d2037c21f8e4b1cfa13c437386df09aa1b8c0c9800d07c6103442e88510082214c01f80810fc21fdc0418e07083e0bb437d8d3f10ca21ac431826f0fe227fc3ab882b085e2d3c5c388590942199c353811e881b062430b80df087e13a47048e4b1cfa1b9c371887081bf185c27884e90dce1b7c0c9818907c610342058e4b00c6037c73e882710ba00f400f8851008200fc04080831c0e1bec4328a630c561422438caa510ad209e2748e4b031239f4205848f1d0e1b9c3718e1c88831fd40c4440d89d213c426a83e3081a110442e8e25003d1f6e033855586c6365a220c44109e213540c983e3081a217400f8851007e2c5c062850990e2209a206c6e70312003470b85a90b5a15545058014866b08b41a64193831200341418335032612542848d7d06d630fc60141938c82064a15ccabb10b5064e006833509d2062415c843f0a0e362c1418e831a0236ec0c9840d0d22366c0eb87da9b37166442e8853104e21840768c1a9b17185c2048c0285730cd40c4800d09d214346c580d11b36190c680804d0d2233ac2cc85a9057221744298081104e306c076886105fa39fa15cc28303ae005411381f3068a0ae41014d8b81a2036427482830c2e10246c5836b00ce0bbc1a282250442217442c8e0d0b3229862d58a6110b53a164d889b5135a262437a85e31d092a962d48aa49c3b00540f981c8866b0cd470e4b15962a2382552c015154a1b3a746c7990ec539f60a28e7c9c4b02e458b41c983920052634c5ab0b9919163598e00866b277c0c44193832603ea0c4c1891d1a149c0cd8e25066a13a43228d0118d1191632281889d1b06247128e3a9d170e145e989c49c4b18ec0c44cbf8dd632fa5efcbdf1c4a0a1442e41898c6e0622744c0ed19093a1e2d485cc9d0b1aa45b64e838a52366a740c55f029213c42ad4e7f922a2c3c17148979bae225a734c0b90585008e0118e68816702cc01f4e7d8b5a157a0c9c1930316157a73dc4d7132d39e62e183c29cef16b459b8b5f030639d636285d29ce7235c4a44e718b5a157c0c185d29cdf03546ee4c0588d63012736c21f04a139ae1408e2e9cd331444104e1188d6384212ac55d0ac216cc433421986620cb412a82189c4f004c09e8e2700cd397e2d58e5f1ccf1acc39d4e65969e257a731c41f0bc609dc5b9416782da059a730c0c5162d397e433840f0b661cea72ecde303a1396e58b81590ee1394e13b8968815702ac01f4e4f8cce098c3364e4585e60bdc49a4e3f910a235a71ec99512b218ac4a24e278d7e087c3344dc783be0af252dc5ab0ab5103e25c88668313062471386e309d2296c208840f0f7e0194333866d18861ad46e385ad1c31389e19a8e2719d6340421f8e31834635ba713c1891b6a190c0318489081e1a442b08c6911d2143464c8e409c1f0d541984def8bea371c3344cb38bea088c3364b5f8272050c5af806698d3156c21e856096bf32a403f4ae7969e262250cca1916bd06260c48a6b89d2387246dc38512c106265938188887b063c721440d85fa23740fd82e28313190c0c48a6b066a16641f1840d00c610f42d488670b5a158459589210e5d1cce52a8bda887b388c21e86f510ca218c55c8a5511b61ccc39448cb92f60e144b547338e660e144654a6b8d220cd470c49b7935226bc4da88e513762d3246dc97b135a25ac35489c49197232c4ba47338e662592465c8e112ed1cce4b38b9f11b51a46680840d092a156a21ec97912d20e145734189801a0f8c0c486df09d21ce452d87171bde1cca0c4c189087e10f434847338b6616d4399472f80260522348c5ab066a17321d5ccb30de90626680840d081e018c247849518d210e40c4814900260cf635d86ce801b003431d833c867f19142094335892a15dc208400d94d60eac30b872f09de232c34883db07ae003424a857d00ce0e641c986f10dd20cfc19a85631c7a098412848cb87b60f5c277866d1b8626dc1a08563032a232a1d5ca6b07b60f5c397800d075635f42608a6b075600342c083db07ae13bc397837f0732) (ReplayFast.packedGroup 6 0x110436286b70ba6068c00a455990a201fc40d82710292176c5e384d50ab9088e1ee80610e220d3c0ea855909e215747088b2b0286004c64c8921043e39b43348a19039617645e38e2d17f625345d2894e83ab0754111825090971664408c1df00c201941868dd70a12276c73682c514660372161c23701b6191c3218565058610dc5a08e00886f231447d8989132a25642ed83ef174a1bd43b881cd10ca21ac26e84db0e8e327453188110fe2212c3ae85010d06031421b4e018aca1664388834f0dea219470085f308da07f42208e4f0786068c00b4e018aca38040d185c9140e1b3c2ac86b50d6e0052700c5650e220d3c1e383031432176c3f38e2d17f62fc626b894e940f068c2e48c990d9d276e18c8d9c8ab3206c5fd885085872d04161447f8be611b443742c38c8602340ef8795058609442f9821f0882142400b408d931226541f7808c8587077c2cc879504a2088c10f847f09e20b0c2b1846b002614260d18afe85870a1c161447f807a010417340db8b3218dc32180db0ce21a2c5f68dd5027e1bd44328ab9151211fc23e89a688ff19c4386870f0aca0d3c503447d931211f44ca41ff82d2174a06dc63701b6166400681ff0de90956232892883ff218c52a88651512269c06f8d3f03fe1284033860d1ba604fc284882483ff037c112855903fe1594306855d1c2220940a28e0883ff1c441a782550362075441240db8c6e11fc274859901be15dc53d860d1ba604fc2bb84e906d208940068d3f06c609540ff83c70356036c6a645598dce1b8c334866d0d4e1564393837f0699037e2f9846d08820a4c06f485f85062fc403345098dc6142223fc00d1a7e166432185db1c0211fc250806707ba18346e9813f0dc6135437a886510d6218c55c8a63151227fc52a8a4d1a06142442887f710be007c6ac808b0f32184461f4509845a0bb4284866888ff176c69f822513b611fa704c5f50526005223fcdb11c1205d221bc04708fe10da704c2510362072c0ea8ba510a538060068d3f06d20dac6f6c06703522bfa69fc4d11a7d0da61b4822503be0942430c28306d621825e7c9ab0d52249c46084a50e4a2f3c19d4c218bea0a3c610460f8522183a1d3c6af0846189a1d2c3a7074a155a6eacd7d1ba936fe6be84e90fb6036471b4dbd8fb6019a119cb3707ba30145368b5f046536d65728c7b0e510b0e05682c29b4331ec683c5731a0d366e5f686ce9b2f0dac1418d4b868e0d1409f8d4a992333746484d8b890a180a6a5c22500cd34fe34484650af2126a045ca89157219f40458b749a0700ec01c862c99bb176c4328ab91426218c52a886b13fe1e645268a8914c61c8c3b986270072337267fc4830e1906de1ae81b697af0f8c5eb800c99bb12ac61f4c9194be30fe2d389bf0e8a2e2e2b98da10e21284e1f8867d0c051296392888508d22a24443882d1716026c4708b831426120411f815b094a32441e64c3b812e1b9c31c4c2590ca21ac4318ab9151227fc52a809b11c22d345c189310f32326c11f848102b6354a04bcab91512025a55bc1ab156d18e62348a89169a18e45094c238d5225da602c0d114d9300e1ba871c87bf021c2d683de97d7078c2f68c230c4103d607a803e80f32af454488ab00f2289a5eec86515122ab41aa88ab0ce228ba5edc94d05e6257a58ac94f05e625823edc4e901b21f6a52cc13d0ab910ce3a78801086528be3ea888706561c9c1078a2e8f53107c43589ff14b22c2c31783870712179c3d4447b86aa09c41954433886610d423d84c49557169c3954aa589d215dc7414a6b86fe3092530c7e919c928ee4ff896f1c3e25da505cdb113dd21861a586611b76158437384ef06960d1c1168860940f374c2af86e70cc20d2a124c36304920d124f7c2891bd926f66be8b36936f294458645b38b66281a474c41f131121c635c86ce898f131c36741b1852206c2430c37f1ca1209e51d87268fb735f428847bf8c72194a331c56516c518e62b284510ab5183e0a3860d1aca1282221c4a10ba6110c2e84557802633722aac4a11ba5154626b8b868a130dfc3538a5889670a246a542938d6e0a4a250c57919fd110623586b50ccd10fe1ca83c288730d6c681441187260b8a206c6a9180d0ee6233801686872aac1a5826104610cee49889aa81bf13bc00b81450ac5003606f857b0686037c24a833b01be12541a18637082213bc006857d0f7e158c00d8413087e36fc1dc8149030617521dcc0df092a0d0c31b8dbd0f7e15f403384c10aca0f8c19b83b90c72238419f43ff8b920f0a19fc9ab011a264219dc633067d003606f800d0c66125431f85770825003606f857b01be16f42dd83430676159400683e30d9e1a9c31b85ab0b320cdc4db8725110a2a245fe43db92ae26c44bc835509410e3e6d88348868715dc06f433b86860f6c06f85511c9e0cea1a1c0df092a15dc71c8410867716a42d68016867306ac4a341939246208206fc64101be0f5c27781930ab50b7e18183bc8573135c4c9419381be064c006801b07ae13bc2b088e902be33ac4f783c28327064c1b3871d032716ac0c941c9896612fc367419381be0f5c277856119d6064c2cc85a9002e190c0e442559b6209420e4c0df07ae0f6c0c484ef0ac204fc00683e3039209541a2834f094214242aa848f1b61095610e826305be019a0e4c3e30672))) (q (q (ReplayFast.packedGroup 6 0x67c31b821f8d16087a0cfc2e71ba9023601189b10c6e26942ed8643130e264c1f78487011a255c0cf8d590cfe35b20cfc8c111ee249c4bc82710bb6067c43c882d100e1e4c5cc8a2109ba136c0e687470eca15cc0638cae833f25e4138835507de176c3888571033e181c4148833178e1d6427b82ae833f249c0db88c116d21eac3c5827106aa0fbc32385db11ee14ec0cf81cd100632743c987d5043205ec6588134811b190c2cc849f0046121c2cc82c310a20034250808c8587008c24389b1046e0a544bc8643130e18dc4d2899307de176c49388f71182166429d82c310f221cc4168807179a1f445cc8a21065e13ec3c9857304fa3972197cd9109b606b40d787730e4612bc197817b0665121e01186430b32121c24fc6c70d1600cc5f644878592037c0068d3f0942019c6e9860d027e1b8c42e82ed045a15640c38e750cd10b2606f836305910da628084fb018e2e32173c68b06d10b2611281b103aa2172046cd3f00ce02343f0885c833f0fbc2ed81b7039a2da464e8b3b178e09d43a084190eea129c22e40238c6e190c29d802318fe067c48f88ef18fa260c4d189a70dea2194435886308d227fc52a88f11262326c12c84ab125a10640c0864f0f5a1fa43d38b6f036607c41c282c9042e19ec11d83ba833f008c31b8c7f0c8614ec0cf88fb125626b44c48ced0dea21944358863157211a44ff8a5511e224c464d8259095624b420c81810c9e1eb43f487a716de06cc0f88385042e19dc11c8604833f067c011863705ce1bd2191c4e90a150b9e2748c7f0b32190c4328a8905ce19c4386856506461a94246855a8647219454486710e1e121c3d4849f05ff25541aa897685cf219455c8bd70c8614ec17f88d905ce225c4328ab90ce6182c5448b8310c6295423486a9184a326c32a8323121d225e4328a8912ee1d4444b42e79afa21943ed80670f52301427485990c860b9c0eb8d4f10b12366321886515720bfc4318a5508d22a2429d8237090e225c339809b1706072c1a78251041e19543918c9a912f25dc4aa886515122fec1388355011622f449187d3157a13cc4108c5102a60bbc17b832d1282212e1bf8d9e890f21940ef87a905cf261443589ff154a013420f8ac903d20b9a17fc86509d216643d48985109635f44de855b027e019c243886b13fe0bfa425c8650f5211f424f47a989d216643548638893f218c4e88a5510d627fc4328abd130a022c3cc8955117a23cc491823706c6276c4a082f70b4a169c13d841f0c9e2f8c3918ac90f4e2da42ff835d16ee07c223ec06503be0a0c44b419f804618dc321819f18fa260c4d189b70de90c4e4ff8b0c834f2c6423e419f804618dc63f86430dea21944358863034e2ae44ff8a55118a23ec49589ad1312265423e88f11262326c5d283ef0cea19dc0cf41a7834e219455c83130ce6182c5ad891318490c4e4328ab91426218c52a886b13fe2a24531892311e622f44c28799174a2d6c1208c90834f264448b88b11849067e12c81ad1aa624b465e8e5a81b71d7c3ff8047093d008e0118bed0d161b1c2cc86370c86036c2748d7d137a156c0b08d0114d9036e2cc80338942069a011c0db0b3218dc01188510066067c2748d7d062626f20cfc0db0c6e00cc4ba89a70c86260c477891f131e1bd4431819f12a609c42d284d7178e17645ee8723070a1ea20cfc03301b6008c42885990c6e067a189c55b08ca019c09c813d0ab220920cfc00d1a7e1284033808d0fc22092046c643033d00ce011800d0b32190c18980330dea219455c808d08f90cce36c84dd1b2206b40d787730e461ac4199832b0ece0544665408d932a26242ed8ba5048224ac46286471a7e02340338485029a325a189c4e91afa26f42ad846514ca29b2019c6f501b6008c32183130065206e6ac8b688067214400685991a7e128403387e1029a218c52a886b13fe21942cc881b0066156409c855d09aa212c1388c7290972a245318ab9129a253c48388a111b2212a40dc86314aa21ac4ff8865151225c44a588a911be243c40d8d5901161e642ac8b6919ba05cc52f8be28627008c18945598bea11042ac80149467396c3b4488183962202428c01d0be63782189c00d0b3234fc250806706261f862788a588627166425083dd001a34fc03386430066067e0cf86c5034f17342e981a70a71067e2fa8441050a075c3218def033e174429c80d3062500ce4318a5510d627fc4328a8914c62ae400f803310a61fdc3f0884b87de176c04587990b4a0c945ba8241187d156635b8dee8047036c2cc86370046269c4ba891f117208dc323821f131e1bd44328a890ab2254c5fd88ab036e15c462b4559843e0b0e03081df102215943ca830d15fe276c1628a0701b9008e06d85990c6e087c01142238be611b41f08bbd11f9087e27480650aee29ec1ee8e771c863532011c0db0b320b0c10f8b410045087e11b86470c86231447d8989132a25ec2ed8ba50dea21944318ab908fa204421b8959090a09c40e68683178e050e64e884880470b0c06d86f51096018411b85990c8614ec432886310da2ae455e87d3156a088c2ac84f10aba38440948b2b02861cbc64c821f0cd217644908a19178e38b4011834f183e0cb44b0890b19b9008e11b8e6d13b6072c3038605090613d448b894f162a008a2acc59907ba01842ac85f51952) (ReplayFast.packedGroup 6 0x26a44d988ed0a35037e2b28023136a26cc5b2802301bd06c601189b50c6e26a44d9828306c206c4111833511da26a42ed89b3061a1c0415e42238bb615942c18d7d0dea21944358ab9151227fc5eb8b4d135e088c5f682250ab20d2a0d8c361052a0c8401189b50c6e26a42ed89b3119224bc4cb81b1066a23b44d78b1115722a245098605169a2e0c11f8573032d06c6011836101bf18dc4d98565136a037c0d845598aa6051c659885a8a37190c5ac898a866b18341ee885b045a0a3c19a834b031a04fc5f68558836323b45a140df8afa12845f6851b044a037c35a86b70362379c42d81450c170a3c1a5451b844a037c65481b110b507fe36381ff15ad14060ca8c1c89f309841a344af84e22f1a255c3631b6212840c244a590062d72243c6b7174107f603b82c903ab2bfc28489190352050c0334041894215f45f681d505922bfc0a181fd140e01021d2c581166a146c38b8ad71792058c6fc8a6c868314a4690433389ae2582197c4c31bf90c8e6d8843e859f2ae455e84f90fcd07ce00c80dc834f2d540628a4310c9050e18681df04050416417898481c30a8458b4023964e18dc29d802301c204144d28bcf1361041629d86370c86008c0708e85020a31f45ec8e28820b31fc0828889083e306c37a80e310ca21ac4318ab90fe227fc52a8757149a10dc4988ac90e5206e450081e906fe00bc4b34105915a244c4c286a90e4a129463540f3847e1c3a070c64301e6261c01189b10c6e26942ed8889124e23040a184f30a7601dc20f80e112f204144438885105a18943de8bcd15121f4c5eb8b9915922c2c0f486a70ea208cc5a781b90a42255c6a086d901c62804410896918a2054c1778afb06fe0b8a082c7250e52235c353837f066625a2070c64301e6261c31b8143083e15dc2748e1100ee008c4d285db1112249c46081f30682221c3de8bcd15922c2c11186a7037214840718a0112d20a241d28c210646038442e86dd0c1e36ec60a86611c8103ce01186370c86069c4c188ef123e22e420f8c1b0dea038c432886b10c62af43f889ff14aa1d5c684872915ca2d3c0dc86b106fe05f421986d50db2138c3b3864f0c5a1d1c3c281e9140206b40798965020a042c17182ad05fa254a0d3cac5065e008c394837f0e4a1a9c0d381430dea0b3c19988ca859f21ac4ff87f110ca2ae403b872906fe1c9435386470bb62934681843715ca2f5c1198333090e12bc4ae841f18360b3c56444879ce6252a119c57709d2142c53680d917da3904119422389d211b4111813f0b061582197c143004618dc562864309d215dc0f98077065d10de049808f19c10f6e20f8c0e83e700346808d7717d9069e01186431312069c0f98ac5129a25bc48988e3115a191c5728500834f050c01181a70c86176c03b83db0dee21944318ab914aa2f5c1a043db97b60a241c98db11a950d062bb832f8e4a1ca4353837f064636c41e185cb058706a46cd41a785ce01dc6be8d9710be019c1a087db10c200320a1c647004618dc321853b0286230447b8927134a261c4d889930bb622240d389570586203c19743338606190c03b83c5077e06a40d181ab00ce366c026824b0996080c0fb8914865f264c67e898685870fbc2ed8ab9151228845098d59036e07345b487651676327422e87e704ea1d1c20c8778834f264c3218987065e221c3de8cfc8287008c31b864305860ccc24386470bb60f6c46288fb131226540d3897b12b22e9412082710dea073421b8865090a1f9c0a1868287b7176c32384ab11120f6c4738917116225c44a785018dea12be138835510ca218c5448abd0fa6022c52a8bfb0ea21ca46728c7b0f5a05640a982af039a08621edc5db11120fbc5d286f5004e219443588631572298c544808b0fe227fc52a8b5b19a2340c394867f07b636844a544ab915a238c489896f12fe253437a886510c62a240458a550ea206dc6da449f97321b5404a43338c860ccc243c983131e116637a88630eae33f2199c6470c86176c19988c511f624ac4c48995034e25641f78ba5039e073421b84850d0621244268c9d14650cce2ed864300ee1bd4432886b10c61fc44ff8a550f322b9439287290666340c353817506fe2ae4526808b1512298c2ed83ef174a2d6c66882410ce20f6c6d886cf15e60f0c265822b17450f6e0db81cd16d232745e3833b854213fa199c97f129a0dfc48988e3115a2a240458d59036e2da45f18db1071a352c144895e865f1ca41bf82c980ee04f2161c02303e701dc5628729033f0dfc09ec30d011b375c1df40778d12003469f40238c6e190c29d802311ee249c4d289871362176c04689ab0ce61aa409e8993033e255c03b897907b622ac1f683e710f221ec4398bcd0f6e295419d86530e4e12ac530845880ef26ac10f86a90bb6261c49388f711820c843d48837110a0cec4788727095609640c0807717c61ec40f9421f8bee26ec6ac41f38ce6085c508865506ba21145b4882d1731067e35489b1130e16641868c3b106e2c3209ec9ab0d5226944d8867316d5023601189b10b320234274819f12ae0b0c4bc8271043e35f44de83dd0ab604a4232846b00ce04e409e855710ba1adc11481f30ab20dfc3388df0843f18dc2cc821e858716646ea868b0591067e04684e90b32190c31b819f1afa0f742ad869108ca36f20cfc599011a)) (q (ReplayFast.packedGroup 6 0x23723bac57b05d51d662408d8a8eab176c4a944bd897a12e41f080828917158c245855c8e7b37bc71380808e5f0c345f5470188d621ba352c6ef073e1cf2254c4a910c519863df870c8b6730cc00b80150026345400f882504ee32da2acc30d03ae0b12254c97b132a25ac26b885488831aec1d0873a875717b422041838aba174c0afc18302be1cba006c63700190ac615888570ab6134426583aa856312842be85790d362a7415843b188be019a19bc577166e29b40c68e42846717b46e1866911861882006c23306da008c2d5800d136208cc4d2802307320cda1d7cab9151211a42544233964e00344d285db004626c41d7899309ae08cc2d583378e721b7c19b423392f226c41cf83a3074225a42ab8bef04ee1ae42d98793178e36cc36e86e110f220a42658233076226ac3398b4d013622ac2b281cb12ae15747218d94875f003401189b1134a13a42ac85ab066f176c39d83370d660ebc41b4559804600341d183a117de190c2ac85770065156643b8e5887632fb422043af8eaa26aa19bc73b0d4e2c2c321898683731bbc1d883af0b66155a006c023001a31fc0dc83370dea21ac43189ff0b562c7c3218558866f06e4011800d18fe16ac593866107320cdc39d86a70dea21ac4ff8b0b0c862612330c0230b562c7c0dc800d18fe198419bc6430b561bd44328a89066e159442b86c509a2132c6d982010e76156c1d083aa8cc3264437a89771762259a0dcc023001a31fc27486610d4a16ac2bb8e050ab6260c68081b907320e8c01941b98dea218c3ab886b13fe247c45c8b0d083e1a9c355862d0e761f142cc81b912c91a963308023074a13a42d5857714f638142ad8d010d4a0e640a2873b0d761ae42218ac10eaa20da352c023074a1bd4432886b0e0227fc4c486a516191d5631c86a70e7506e660d81b914011c065448b4d0aca13a431c86a58d4e08040194661804613a400689a30b5615dc702855b130a340437a886b13fe09ec35382010e760e640194657886e244a322c015002e20921b6cbf713ca1a7c1b644a9969a23845c18673013600a4240834f02b608fc1a28b69041e2cec32a84a90cad183628d89828ab31d5c4c1898f12ca107c26b85510a5b18b41668bc6866f2d344ca898907de0cda28dccfd131d14264b78e2d169d110e35386bb002a004c00b885304f62092158c72f002e0ac21d5c3b908e10b9e1d78736801b008c00686c717da08ce2d5857d03fb06a42e9418986320f12019c4e90aba390c288400d801a008c019869307561acc10085ab153a2c7c39a873b14321b741bf83a1176a19a46198ac106aa33ba03bc5f308da0622019c0230d660e642d5873a801b008c01984e9001a2fb43458583088636fc6808a5a801b008c01986b3001a110c1198d7d03fa01da119c06505ce08ca221c0610fb501de322807700cd08061d185b50e7507f6359864500ce1b74232888b0e6d01de36e8465182100ce01186b30b5601dc39d8db30e6a1b7437080330882370c33483991bae230c15e820103f900ce3638bed0d1615f4019844302be1572255c5db143e227c301445992960bdc49b425f84be070c0fc441198e2320a19cc14701050cd6274852c865f092c10142e181aa066a164c6710e01088e27784f11435037e1798b7080472c9c011404186061042017c0a10195008e0118643131626d402085990c6e26a44d985a90b5a379c22c8997005e25f406f86fb05de088c4ad8e47065e0ce445942238aee13a42d485ad1bce3a0c4a382f512da0e6c49082c9116e33d46fc8c0481bf15dc27485a90b5a379c321898b083e16642ed886510c62ae455e87571a122f5c5a785210d4e1b6407180df1242256c7238355065e0aac4a380b90a52376a017c023008216a42d68de70c8626cc2cc86371352176c1ca802f0df60bbc1e283bf03560d844a382f712b500be1ca898b083e2324497886b10c627fc3ab8d090eaa06e429086a703d2038c135802f045625b44d786ab1401037e741850b128e013472080ed0ce225b417e82e080832c9c020802301be25f44da8637135226cc2bb8e051316088c4ad832f0682251a197c27106aa176c47f88c9125e0bdc37d886515722af43f38b991b06352454d8a2716d207345cb42239c0a15dc274832f1bae0dcc26885d30346088c00d869118090b862ed886510d62ae44ff860505c21d52197caa5128e0c342bb850915fe0efc0d4832f13e621ac37d82f512da0a041cd8dc7057e379c0338e4308be157a197c5771352176c5eb8c050447052453d40418082008c4cb80df12fa18dc4d485db0c86262c1f7822312b609c419788568447008c31b89a90082190c4d985db044627cc43586fb066a375c2688856866b0c343218023136614244ed83bf128e0bd44b6839b1bce132c42b425580ce077c5024223932e26a4321898b07de2d6c472867100ee20446eb8dec8083008c06f897d136a26cc2b280411986256a0d8cc9d1bee1d02020c023132e037c31b89a90bb615e42508dd70c860c340ef89db13160b1402683ef0172010473d89dc81bf008c4da86371352176c4d981b112b6037c12a88ed135e088c3218335069e12ac1dd81ab05ee251a19ac98b1352087c2ed89b3119224bc29d89db128e2d5417b886507762ae4544835d173220845a642558c1a0cd41ee8db110b61a2412a4223936a) (q (ReplayFast.packedGroup 6 0x132c3684aa998922baa440c64111021c140264a0d941a1ca2553c6e10dba08ac60a4aa5849a079a54dc6df1a8a1572347c5ed044a1a3c33648b39166186c2468066920b09bc4824a95818a0aba530c8bd11e6248c3b14a5b917223bc48f876294b325644b5826f12b225ac4a28a4d85e22f52525c1f7041513e627c834a948f19cc4aa4877818a045218ac63b062a21da521c56316ae1572209c497082522b65e987269113107c18bc4d7062d204634c8c268f7f01840f28a1686870dac033813f06851e6e31d83151ab512ce48a8017161e34542598adc8f2b359411846938b6a18361d68738887717b4679411f901e04165318a890f2a1f9a02ec05d020a264c4bc85ad0b5216ac2ab8023023e176c2f189a513560c1e34286b70d95047e2d5802304e232944228879164e16ac4d985ad0b52155c2cc89b106aa135c638880f19fa261c442883711ee249c46084d318521b4c35386b70ce21cac4d587130caa15c42b98211074e31ea082c05d020a047c2ed85e312ea25dc319843a823f16ac2cc8693052a178c3df80fd13fa0c1c66c8633113e047a183c04d052a290a082c05d0b5216b42cc810512e230cc716829501fa25bc20f8da304da2864376830707362042082cb2704e201742d58599052a1efc08284d70f361e7467e80fd131104162d58599052a1efc13889fd1112135c3cd879d19fa0414319863f1305041607e84d70f361f9c5b9879d110a107c306898b08760412444c8ad0c7e09c426b8b731112107c49c48ad84e2135c06e8bc70fce21cc4428bfb036e22ac6ac85710ce2291c4c58913115a238c6da4a4789a61b4a3dfc995148e263c66c863308761c143df4a4781fa27f42fc804d14871904440c31b11021dba08fc9ad06aa047a51fc8c30cd11a4e351869318fd28be1d08ac292232d744a342b18026005c15848538026005c00a88528563005400f41b989c210845b9405d84ca20cc02e85d90bb626942f189ab046626cc34289790a76345c4d8835504e2264c47b892711820a540dc87b30c4a295443c8a2f1a7a35040db837f070a33942b889690e8a0c0c11b83bf15b20f140b48066837317642ed89a50bc626ac11989b30d0a25e429d8d1713620d5413889930372124c4a18ab7113d06e640188070fa221e4158405d84ca01744d28a1104ca06e44d8475383c226ea0dcc265132625e413884d70db61f5c5e387b310e61e4c02e89a5106606e42f6868504660ac44d94493818a18ac48882ae8563221c4bc835504e223dc49388c1052a14ec3878d41036e34f4517857118f633941c48241047a2a9c66441b984ca264c4bc827109ae1e4c4438bc710e623dc49388c1135606e44d983550e1e06dc64d8d3d0cf619e463d41b984ca264c4bc827109ae2f1c3d9887306aa01744d281b912d224144a18753035628fc2e982b1096a1ea40c4405d84ca25e4419849300b904363db877a80bb09c44d883551326135c3f3880f0ef627fc5e387870f66200c06e8987156e134c4a180c50c562d7415582af07e215942b982ef039601742e980e7041a0664022810c908714cc269884284671a14359873b0d92199c11984d31c9506e637781b90e7128fe269853318d128ce2678ada9437031c27e4a01961e28022a6c4d90a99284654a8b2d14e1281e16980f101de380a500c9151c0d1f7621187dc93fb190438241ff80b207fa4f9c395077d0d0e1418342901b0a0c40642e18a520b824f2c69f0d9d27761388e0e90171bbc40549018bea24021e6c477079926f61eb8a4680b3093c02c405d9472249c47b88c1039607340e7874516d21d044dd8421128618b4313851f01d601724ddc319155123ee3468cba91cb1ab40f78e3287571a141d548df813a086246ecc7f0fcd236e15584af0f6521de0f1820c8f2b1e5443b48d989c62e5a3f0c1dd1ae5111620a84448f7f1efc4cb443b8bda1a1444f843b0c351efe50c88b1122e239c4a789610fc226443df893b06aa17fc17887c10f862af43e9882b110e3524513847b09c21cac0d782130b4a169c4e0443b8ede10ec36948b78f8217fa459c69b0c35227e2f686850c36187472581e103b2310a44bce4f118619b206ec4d70bb60372382c535190d0c0637683010e09099618d826491171b4c368868b0d8121ee0f48ab910f60822132c83314960992444c0c506aa09c426b8bc7100621cc3d9862b115618041574881841608340de8d6703ce0f1c1268c4a84cb20cc38485350a620134105820d037a07e413382650da2172c1e240dd998a037243dc1cb1441037626b85db0ef627cc1f7827b1bfa180c3538ba8815b02b40b080dc90ef09b436c89fd057d21be2ed886e8923126424886d290df0fbc69144938af61c5c5c2857b195a29c450484931ce23a02057c24d1aae02bc15e437b86f6279457440af815e0372430c5e31509204663c881090b72f5c42d485f8a6228fa42ec26503f1216e27485770a4e142a428caf90c4d21361f7898a8c8b004c322484987de21241368bc71052200c510888109fd21261f782bf057a02e40e58ae29067190400648119afe147c0f4880f05ca09b43f347e191b625c23edc9850d52262a3eacc7d13511efe4c886a9132d160612583c285d713a42c082ea856311046d9820105610cde19b873a8f5713442bc88568f530e841d185568f0b0794310477983c6) (ReplayFast.packedGroup 6 0x54009803d122a082c10382ef061a0c0c18c81cb19c6345462a826f17a90eb64f183ac8b6709c426f813101ce02ec6a4876b0f7516ae44c859d1919165e5bc826f1af1155648a8017002a004c01e84958c8229e20b8c1710b2d123e24784950ba515362948ccc89cf0a046ad44bd818613f225ac6e10dba0c346ad44a784de27445e380df05a2139c2728d5089171acc3e2447f923600cc49742dd9512298c26c88930e1a13ec121815709062da43a680570f061fac427848b094e032414f847f05ba1f9a253c007013e17ea245ca6309b213ec24187e507de0f94340847f0192027c04e87e70c96153223fca6309f6120c66381a10e8111e6003809d0a9a34dc253845a88e329c438c444b9ac635d2216ce7b00660fda212cb9f12d5107647689b4881f26644cf86731335102e4c483ef134d0fde26b8c3082a31c34388847902a236321d8cdc700cd0ebe4cb84d904ca26821d6c71b0d2a29f20f2c1e500cd0dee20c841d13810ce6179826f1a590b766c785e90d0106866aa82730d0217ac3f340d38a66034a08bc6f514a22b22069c0d300962c72069c6430a660c6408b81a10f6a034c02580871ae208340ef84cd00cd045e2998319022e06ac3da41178a660c6402580cd022e0ce405582dd089610945878a4b02010b7605583f71bae0db410583bd05ba07e21b6c089010a082c48c83bc867f375c6f9806686730404166c1d703ea0822158c01b020108ce55c809b039a17dc54485dd169a2e0c3ac829d06ba1f9c3b28c63104108be0e588970bb2181a100c4b5097e17520eec4d91341060e4b988ab12a1057e4ae88ab129105264cb884d1351017653d8992806709942d5814902be01740a485ab0066057e04486bd02be08bc39a40338292060c2d5803302361acc0068e670e6a08041cc86dd046616ca0c1c5ab0dde1acc39a415f88d61af42d58a151c9215542b1847f067105260af814900bb1c042ab837b006601744ab87a903462c020a4c14902bf20cc1d8414986da057c380814907be0e8c0d183af07be205c36f81a3074625dc238896704ee00cc4c885ab160216d417f89551282111c0768565085a060c26989848293057c380836d00660eb4419833f0dbe052436e82b10746068c10086a7059a178c1d785ab0df22e9c4328a1904ee2a2423486390916259433887bf0c3612840ee42cd90660b341d7c2ef07890b362f1895d0b561be45d38865059a286431c84d312ea060c3df84a0829316ac00b801502910ac6419803312e20ac410086a70dea00cc61a85ab10ca18e44c78a5d081d0cfe19f88171866245400a8d1504ee2b8c2f18ba705de082a1d6c5ab163d0cfe40b82b083bb397c2ad415f86f61c042d5803302be0f7c1cc8d2b0e721cec30786dd0dbe12e40ee855b06c615941a2833f04420f8c25e41dd8b560eb20afc661162216ac380837b07321cec35387390dbe1b741b68033002e004c00a800d1a561fdc15884d70bc6057c29d8a8908d220ac1d7848b04de19143388ce303ba186c3d5840a8cc300341d844a98cf219ec3b2448b8b5619821efc0170026005442c436d86da00cc2d583df163e12a21efc70106da00341bd8ac10763132c35c86d0875b12842ad83b10ab90dee2d583ad028a1a4c54d86df09150db61ef86bf0e0216ac019836d1b261a8c1bd82b1002e00544058ce30292218c3738a010df50f7e2d586bf0e7215ec0c68bbf14120f7a380c5ab08810b3626b85e310ca21ac431882b13fe1d5c13b896f083e0b342a846bf8dbe16ac3ba45b583420622238c6ef0b6a2fe2173c6bb05cd05260098a4316a2004c0a48470845f11ac36e86df0e0219bc35f8019045d16ce2d989ca963309dc6324a5d861a29743f081f8881f00cc4b08277129e2c541aa86f9196a21943388a89157a1f9c3658711144e13542b281cb0ab6103c3114afb85e62bea58bc13506610ec609f83b0848b09141184afb84de2e9a565c03b006e328a561c03b006e0aca405c013002e0054619864519c6135c405885894f7261c1f789a4895326b42f184a90de928fe50b89c983c2019a166c2cd0c59249601b8b4a82d30efc1e28db11bae093c0b4837c85cf1bbc17348b396ce250a405c5dd095d00ce01985ab1c091cf656689a68d7f021c2358b508d2307dc405461f8c7a187a1eece4517d224ca092c31902490526031846100fe05221dcc6dd0e710cde4d685dd134d046e1d086bf0e7500ce2d5811b124a13a42bb8a7b13920f742ad84650d6600341dc87350dba1a4401986850e7a0cda348cadd1ba912ce4c48acb134d110e4b7827b12e90ee61ee855b0aba119409c8bed16bd00ce27483dd0d2200ca19bca3f0c3906e62f281b885d707a4564415f89661bbc68a411b89d216ac2bb855b05d629ec492800d08820ee419b86b9081e057c0c1803309a204e41d1806707860dc408d433789d215dc2ad83371586219a1dcc4410732051c0a2813f1cbe1cec39c83b90885046e274855d0e761ae40af8a6d0a1633a408d83c48887110c36e88b283b717c40ed861c88871a9c35c8443002a191456088370c72216257cc0d705892ba64d589a50ce626c2571c013002e00f2492c5770a4e16ac65f8db712491e563ca834c922324444cb4add844a1a2c3344adb92a609bc4b24ac5883e14aa1a1c6a707b1077630e861b03ba079420283429587)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa441858aa4813f2a2c38586f510ca2a245318c7f15ee103c449856909b21c1c640877102ae027c14f83ef0192268c48f878109512b166858340953309bc54c8904943b068c2688554917725dc339897490b319f433c89a28d8322ec37e431d8d96211c36042798e1631fc18e8a7910be2a6c132840f10b209e452380c515ea2b6c330cbc710061c1a13cc85f04ca2164385840f15360c7453c8c7f134619ec48f88b911de0c446238a8b083e09e457a842484f315a40768b791af6203c13c8a630cc10c76379870b15d20c7450e42dd8ad20b7250ec70b15d22b1450e841c958b1c2c574885f04ca103c63f8a9b18fa14dc08e8a8a95832b044d1867f14c12b0633d867314b5131e2638dd6955714cc6b74aa58ce619fc4918a428617169c1854a9b932219cc4c74a8b930a19cc4c14a8387360e740094a7b8b860cf2523ca4712a529e64a08673127d062e39c873a816702cc0c58018816702cc0c5801a9023068c408465b97720cf439c45c795ca1abc2e345a190c629542d0865a94bb1bd454581b6814b0bcc13780a494b31abc527477983560622384c19101f511e607e896f0e1225c4132897309b211e42e2863319b225ec4ae85690e0a2ffc49b804d083e147c4078a6316ba0c544a54709863611e431d870889cf139c3bc87e1111b17bc03f447988f2217e293876e88f311e44ae888d04ca25cc42f897d12e229644ba447984ca25cc446897d14ba25d44b8893714f60b1c26c85db08f229e253dc311188e296253cc94b1432362252ec265111a29744b8488d81fa25d4132897312e217144bd856912de0fbc26c8b3f09f619cc40189770eae22342cc850894bb25cc4ba897d0a6e29664b7859d13da11e62b485c512f50b3e0e682cf1aa9116e0d58305078902663ac809880eb13642a5854908f204cc03a845a94a30c0c1df4a4d89a6190c61586d30d0e1a5c34f8ad7165214060fe81a9097e14041e182690025291663f89b891f31be44328a890ae233fc47c4a4381163a3216eca6305ba1c1a167c6d50db20b3a517c17b0302385243fc8ab10fe11ea476c1a30ba513b62fd81db019d13ae2ed88ec894f0bcc253428d89d633320a5c4eb05190346145814a80ff034403f413b827601fa0a0c14100fd033e067807e819b033403f4147828e01fa146c4ed00fd052e146807e8037006c0a540198032052a07dc01901f5040600c8100945724ec49e88931289285652c89949403399428e8b4f01da24e235fc4a10d7d0a4626b8610851f0a3c14845cf835614cc2e749e38daa1c3427a86029397107c02fc4df0bc6017a1ecc6a70aca0f623b1c12f0ec5247606a85128e13149c384491588aa36b2476c41f14562d3a44dc7171117163c5384859933213644c7485389be258a426c4df158917162388ad70b8a2c8a419c087010a1b0205bc0b700fd2096660895290230e8c1e140f992fa09c44ad403f81f200fa0eec1dd132d1716238869f0b8a1a1c594480b868e13e42784703870a386a238c7170b1e11c22e2c6970c661b4c40586970c661b4c36e87030b8a1c5a405cb3115051fde13386ca8f8b18d440842e785ce0a1a3dfc3a10789059624c805902c91eb653e8377078d0a965e388291006288415284fe850f1bbc58f8817050d1eae2f387e7036a18b201ec03d12751e6e2c5871e8e3b187431185ef16421c72143c5af00250a16142828700fd1ce62d787388eeb1b74370879a8ed717b43428c888e7316c40094291852201fa380c6b50d6e004a35fcbf519d51af6693870c8d470a0c1a5469580b20082349c1950025092640184fc82cb0d1c124816500cd1a061378a4c8cc3136438384fb012a030c05e8b528cb7219443588631512022c4ff8a550e1e1c443cc867f1b91182e116860a8c971ac41c387268c8b179464946398746187e1d080128c3313b4275807f0dc6101c30f45fb9a16377a058c6e7016116ae383856915a1155e37082bc89e30e5c00944ef936616ac4ce43b1928e0bd44b6408189e213bc03fc07f0101020e1868c171bae0ec2040c0830102004a2aacdb1072e0f0a092c1ab0a66049228ac5d30ba2134c29c444d99ca2aac4df444994aa274446b851519090056299804b0029103626c889a87a31eb43a1813104310eb626f8a8483cf205c51780130b5e2b5208ec59d0cb5017e2ce840c8087125c285403d87de24e200fc4af1489005e1d689e6802b134c321844c8027007c6f38033123a137c587891500be34542aa8557002e0054009803d0086190c429841f03ce338c1868203023a315417a8abf16f1047618681ab13b60aec08e41e78086005c00a80130c6e20942ed85550aae007c6f38033123a137c587891500be34541e882f31371010e00f8de70066247426f8b0f122a017c68a85550aae005400b8013008600f41058207061a0c646718c5501da079c011885283cf134c22486d30c322a92011cb87178a2d5200fc0230e42005400b8013122a007c01e84d30c86082c103888b061a079a00fc0230c7a15542ab86f510c6295400f891d0b3a2bc4392401f8c7a15542ab86f510ca2af400b8015002634342fd801e8047214c2aa855700462474307c9cf1a85008e429841f0aaa155c3908017002a004c01e891500461bd4435886313fe27443ab820b061a0c0c18c8ce31a2a315460780ed0bfe1c8c61745fb802e) (ReplayFast.packedGroup 6 0x26ac4cd898509be165437d454d8d6630da29fc079118223dc03b87d308f638ac109812d0ec513b631b830304190cd63e98c950c9a0cd2251c54318c606bc4ee44378cd6199c10786dd17c20caa19acc7706610b861208de30e65070e21687e68337083c0e1878d065501e642f8078819f01cc09a407984ca2af403c80cf131a26640cd893d08e233644b1419b8c661c12067c079157a09c4067898f0c6633644b0870512760fdc178882b144e26440e5876a819f2a241aa889280f309c42ed83f70fcd01de3ad891700ee217c4934077957a0d54138819b01720aac17b890305e6242c029804f00d601b4028806900f2296c15781cd03960bbc379875b122e233444a87d3151222ac3888b830ce2027c2fe85650fce01dc48d854318c61ebc10c407780ee003406781f50409066e0cd891b00a6013c035806d00a201a403c8a5b04e2176c67c419b8eb6245c544835509d21c442b2850d14da0f8c0cd86f910d61fc42928cd083370bdc48183350127244c581843680f32a241aa84a30e22159445586710eb6245c48d84e90de601e417b8903001a14a42a682e109da066a03cc75b122e128c48d8d0d122611fc047806d00d601a4029804f0126014403c85d90bda298420f86a910a1128e26f8a89115609c43f385d90eb6245c338853f0aca128c03cc75b122e01e41f184070dee21ac3f88cd089470bdc48187611226128c1a0488d85e60bdc485890310b30e7c22d475b95122fec2b4891b0eb6210e13289268eb7135c13883550ad22a2445586710de6246c55e8a630fce1d6c05f82af039617f448f800d193e188a3adc2710fce2a24455806b00d2013c3e9875b0f1e1ebc09a811113b91d6e13887e7119a225463647338bfa34ba38ac4070a4a143c28986e30aca1c54310448189061204389468d8ade2a32339c8c700fd19261f080b68c7f0c8c009461f809a1e22306c353043116862f084cd84fa2f1a237c24b02da019a227c4cd080a113a1fdc5ed11f61a3444b861b137a10141fd8089118611ba29bc1a30aa911be334866d097211ba28dc837161503ae07580e71381131e67b8909101d129e03f82be894b200c3ab889888e30d54482442586b634146af441d8196001446f440f8be222321ecc7390c1a004a1eac67108e10c066f48dd90c3d0bfe0d18012859b24f4062898c8523027c2b4889084f312bc252425b89be167c075851c8247012c16684d30a66210c22783d5019a03d4091411f8c5a096c313409f8e16027c574885f05fe2a2c1488a9b0e16027c57482790622099420784d90ad2064c63f811f0a350bfe385809f15d209e41888a9b04ca103c26c8569032631fc31f8537060229e421281051b4d0a46385809f15d22a6c132840f0ad2064c4f642798e16027c574820b81fa22020c9c70b013e2ba40c9841d04ca1674207419383261c2c04f885f15d1064e385809f15d216643758d870066103c63f8a9b0ad2136413c80fd0ce62a2c1f784fb100e21e4449834f05fe0c44424417d8dea218c52a872902fa306a04fc6710286027c2cc8a8b0e161bd443187570416295420e872906fe1c9435386710d9e13442e1813d07860f1452382ef0606064c212420b8b321c2c0198b9b081d027e63f8671013e029454586f510d627fc54e863917661cea052c6710285027e3388291034606a40528143013e2a2a0a1c4d3176d027e1bf870b083a027c3798c7f15ee19c4215804d0dea21ac43189ff14aa340c393872919361a9c63e89230d961b3c00684d10996103c03380131232168c1ca814305fe1682052c70b083a027c53c86f318fe216433880a505de0bdc1df8a47069e375c1b084d111761b3c36986a7001a190c2078a8b0dea21944358863151227fc52a871114b2192c393856f07122b02052c29103461c2c20e809f18fe2bdc1ec84d109a6132c09e8a8b009a004c52386fd10ca21ac43189ff14aa274468185c71756268c105834f06ba0efc5528303014a1092105c70b0de6082c00684a7081d082e33887f7040e082c0e58303115e1092253c8630eae1c2c6a1841c894315bc62943d98e16107437986710d9e1b4c353800d0d82103a148c70b05220f0c1e28b01069e0bbc1818a47084a064c3ad85d28327027c53c834f04de280c385841d15ee21642688db111761bf41c28dcb151a22bc5168aad0c9209040ac819285231c2c20e82910dee0dfc385841d013e29e43798c7f15ee19c44318a550e521c9c52f86a718fa1b2c3678673001a132c4798923081e2a0c2d184250b42129c1a78aff148d0a461bf809f14f219c438582ef05ea0bdc1e38425148e0d3c54184cb098e0f642e9409f8e1606ac04f8a9b0a5212845628341177201942b284cb0312276c541834f1bae10941488a8c894306ac250873907420622250c70b083a19c40d58599031207244ed837f1506065439484250026221c72b8aad09a21bdc6eb829185e6291a04fc2910b3206ac08186710e161284207809f09a614cc32d841d0e6621cc431889316661bda399ca55185a1c92250c5990de619c43858033001a107437a86cb0e66218a148c1ab02061bcc338870b156e1bd44318a55013e00cc20e800d0522019418e86cb06461a9c13488bb08b6271421242918206027c019870b083a1bd4431875714aa21ac4ff886515ee12842e984d100ce2b0c714814d09ae)) (q (ReplayFast.packedGroup 6 0xc55e89430182352415580c513261f4c4b48c1f070a11ec0d7823902221c4c2b280b9052a0c8423a856d133a05643c787af026a01cc51788bf1a621f0c443870282b313a447b80270f461d1c0e983c90bf23532088c8f7039619c43658143009a081c53f8173022219f433c89a5197626aa088c0270e9a1d9417087910e8e1f9c2728134800701c407a8abd15120d5438583210e220444628800282230a5417780bb1c89000e1388077007e009c54483550e2222ac24282e10fce09043b487b10fa62af415584f7104205642a1800311ce123c10c4071822201e403888d502b2003449e4159807e2a24455824106aa1c44242802700ee05da038c03f151222ac12083550e2212140138077157a09c417b8a0301820564410876500e20682088c03f004e01e403b87d315122ae41aa827111ee00344ce86370c8626944c381cf039a19142ed87e71732318c63b87af0eca08642b78b9281eb132c07a811100f223dc24e8087007e009c03b8a8906aa22ac3888671090a0904006899d0ade31ec29f89ab03371c043674111893a00fc013807900ee2a241aa88ab0e221214120800d022213cc0ac88d5127a05de2b781a10ec9056601f8a89115609041aa8711090a009c03b8abd04e20bdc06086f7104221ac0bb89ff18f60b846814111807e2a24455824106aa1c44242802700ee2af4385827114560bdc50180c10dee239c4c68c7b02ed03d654488ab0ce2211a068c1ab0142367205dca83078a0f7c0d181430026013452540a18996211c36888750d2900fe13880a100ee2a241aa87111156121455e82af004a02ec2fc8159086e2af41388355055e2a24388815911562b8409380790fa608f4673833102f2027401f8569152a04d43c787cd01a226cc1c282f881a32af4138835515121f4c4558ce7007e2a54279837f0cf608dc05d8ae105de1c2c31b80b701a2250451583ab04460c1c35f801281a30dfc22d403f957a09c41aa82af0fa62a24455823d066204a4673837f0cf6028405d867101722b84177811105ee1f9c2ec803f016f1de4722403f807e116c49d403f8c6e066c30e861b03b2100406880b701ea00fc4a083358e021b2a088cabd04e20d5415787d3151222ac11e8331013a339c388815915c2049c03c89b313260e1408880cb0efe1f2c17c4111951222ac33880bb00f219ec4d585ed0ec209c43e98ce7024e26cc1c28969070e2af41aa82af047a0cc404e812902f2028405c8ae105de01dc081804d09da18dc0cd81d90c36292c20087e70bce17940688301016e127401f8012814302ec55e827106aa0abc544871102b222ac2428ae1024e01e403b87d309ee0284088823d19ce0cc40bc8543026a1e2c40f85748223028427b84d50bf205642b284850ce202e401282ef0e9a315c3c186470196040c17b82f1132625a431b8511080e033e0268a4b063902ee55e827106aa0abc544871102b222ac242802515c2049c03c80770fa602ec27b80a1019e032c17b810711ee26cc4d28d5902220cb463d86af104214ec27741118a862082067ca8906aa1c444558485024e01dc3e982710efa1e0c3c5874d1ab208f467389a906620e242a1813481772af41388355055e2a243888159115612140128ae100f201dc3f380cf05ee02ec47b89a51b1e206a067c2710fce2a24455809f0c8e2af41aa82af0e2205642428025024e01dc3e980cf11de26a462b823d19ce0cc404e85e70bca1d243a587910f061ec408888930195033e54483550e2205644558485004a01dc3e982711ab235543a687690f221e0c3d8841d043215a4067419b8dc61b7c373814b03b2066c70940cf951206dc1aa871111561f4c13884f7017e1f9c09a8179019d04461c3838902222c5a067c47b1c56033c08841a195120d54388856f1156121403b87d304e206820e1cd3108f5068625182e10fcd049e0198077157a2a241aa827111561c4433884850386191c33d809f024e290451382ab18a212a402b884f0a9a068419a88eb1126239a19ac271066a263427b80bf19f61f9a0d0c67b090a000c0d0833509ee26322a6ca89115619c40e18647013e123c093c2ef0c6e2a7436586bb00260e8c093448f951222ac279867b06aa2e0c388848500ee2af41388a41144e314441084a90f460cd400181d2866b121403b87d306aa09c419a84a30fcd10de4158c56866b17ac33d833487bf0efc6fd81688043110435c82ff00410ee66e2814a82e31aec39c83b90d72004c30e81710c410c0647b88c11381083e1808736838700cc03c80770fa62af4544835504e2070c107809f133623cc45e89a307be1c4c513856d0ade073c3b284a311b9083e01987210fca1f4c55e835504e21acc21b8451041e1cdc733818b091e1b7c2cc85af067a0bbc4de85bb0b7e0aac2858319085a0b343f385490bb615a44c7420f86fe0e8423d8739041e351c39a448f8d66399c0c584870f7d070e03c8abd06aa070c0e58ae10a9a0f7e4d583df05ee06ac4a043df93560bcc17b896712820e7c0c441c383860e8c1d08a9d0025070e38581c30882399c39d86b907be16540b883b90c3905c60d1848f00661b1440885d30baa140c0b84595877218820e1c721157a0d5413885af0e721aec19e84d30b7616fc2e183c505de0aac05c85950c42144c2ec81c28b2b00cc03c87d306aa09c41f189bd086e) (ReplayFast.packedGroup 6 0x1b9458d82848313243c26f803300de242c13b81230dee219441587e71246176c48f863d096a0fec4838127125505be0a18a4d0d3a29c20b2c319154500863968165004103de07b8ab502dd03de07b816f90da070a089c06f1216048c0478091022503de037890b0fe6048c036806b00d2014c027805101ee24ac37c886515122af40b7834f06c21c3c483867104de0aa40e5818914b618040a18cd083131b7430e86210c7a06220b7c125063234ca092c06f1216048c04780910226240a07bc6e106ce279c0b2871a80df01bc0d089070246023c04880f71206024c37d886d156a045405c80c5122e186420385250a1d03de037809303560c0c299863d024a012c3da875301ee113c033816d02de0db400984c90976173a037c1a1120e048c036806b00d2014c027805114b601bc144890f0df6219443180271256228c53085dd095e137c26b891b074a245a037c1230df60824497886510d61fc403781a1120e0e4c487802712560c0c11c869d15ae29c462042398286195a037c86d156a219418181a1120e08e4037892a847306844838123011e024422d8903022a0314547891680df048c037890f077e0f141a78db103460eec26882238ce2066c04f42098d220a1a0efc02714e5068617e81a08387048c37c40d7835e035a091c12312160bcc17a89070386240a0ecc4d10f7e0e8c39c80130ba6126443841c381a6024a091c2ef0246240c17b89070343070c17381a1125e24ac0ec86f5032721944318a8914aa1c9c392837f160202341df81a3069e1c04387819303bb18dc56c41d985ce24bc0d0892b03861bd4432886315122954393837f011a0efc268834f15be1b3a0e1c6a71856024a0d0c1a106ea077c5ce8a7d03522b5c601412385de048c48386f300da01ac0348053009e01443bc8d9d111a0dfc1c98a83069e24bc48780d104e218dc00686f514b6246c43288630bb61f4c52a8c71065a151c39441af919e075c0a541238126190c09140d781ae233c0ef8ddc83430a041ba8e2e83230fe4285418987c63342089c0ed022505e64da8ced0e7905de28883e3045d05663878a1f13c60d641ab85a11cb904d614280828263068c2e4819a81d311ac074829300250446112834a81eb0c3457e40e98be617d40a386e50cca11946d8834a8177149436f8ab080ef019c6858aae80e72d244a3407181fa01c42e289b510be18ec1d7899713161c1466c894712da0c6c402877504ca256c20f89a1018a2de44f4870680e3217c13281dd134226a42ed898b00e605244cb841f0b8a27f43208c13136a251c026895b0ad201c431588091006072c51182eb041101ce32089a910be10b4376896d0636265c38285db1316107c4a3804d01da2de46bf887b101d01c618f8309128e165c4b6403f95d61a6c7374027824e000c0388079136600fc03b87d304e20a5401382ef05ee391c4a3845b15060dfc068847b1c5600340d78239134204c407a402381da137c0114027824e000c03989a9157a0d5413882ab004e251c01f81cb15722a2403c89b3026a0134276896d0c6e02ea013c127000601cc4d4863706aa2ae4544803f03962af413882ab026a262c05c8071004e01dc3e98a6303560c643bc80d1040a0dfc48c847b032206bc11c812103a614a43d28997085a02543b44073824e000c1aa803f039601e44d98abd04e20aac039809d00e201dc0e781cd01ea03a44a383190ef20344102837f150607a44ea896c81d309c403b8079024e00fc0018071039a2af41aa82ab00e602740e780f515722a240e589b3026a262c0138103009a1bec106820710c60c0c0f489d112da20d416880e90702044209ac0b90286190c33889bb0e26251c2b280c5132e1c542928135135101ce55e835504e20aac05c8071024e000c03c89b3007e072c03b87d315122ae419689dd06fe06bc11c8779128e3524062899701ea01cc0a187150a4a19c44d487130aca04d66cc8b7480e70dfc3bc81cb009a0834181807312d904460f488ff0df621ac4ff837b159103d647f80271572003431b8643134226a44c5873f0c8a2e644ec40c18a4a35ba039c94701da072c026820703d201ca05dc20703d203b4039ca81106901c6093800300f226cc3e98abd15120d5413882950e22054c628832d05ee391c1bf845b128d00be29482b8800701bc001803f0fa62a241aa871100e600bc23d81af151222ac1aa8711090a00fc120802700ee1d9403c88f704e20b840d080710fcd00be01f8027151222ac1aa8711090a090403b800300de01cc3a687cf0f06040c55e8271070a0b8417c82ab0fce13dc01740738fa62af41aa827102a6314419682ef109501be00187d3157a2a241aa82710e2201bc0a98c51065a0dfc22d80b680e300fc54488ab04820d54388848500ee009c3b487b10eca1e8c3a687910fa609c40e98b830432029c09a807302f2070a037c03f004e2a2445583550e22121412080770e9a1e445b480030fa609c40d582e10fce06241bf847b1c5606bc0538543104204d40378c9c800701e4001894300e203d43858295064202ec4b482f1018102ee18180ba8183000c03c8943157a0d5413882ab018a352406088f700e203d401f802700ee1f4c5448969183e0e1423d81af0472044438981590eca20843d187470a86074c2ef87e682b32a241aa827100ee01e401f80f500e2))) (q (q (ReplayFast.packedGroup 6 0x22842ce856919fa1ef40a8400b80721bac038800b131215a415389fd1271002e37580710b3a00e413781bd04ca217c1fb86ed0dba107c67e852b1b4606e440785e30bce2af400589a7135a1a1431d861d0e0a072c50a400b94c62a7c3f2859d0ad2009c383809500a6031c00582b90ff61e4403a4151903a21e4443854b0a92235c0a841bd8ede03f437686ff0a6a01341888495041a06f442e81f9027a099c41c43ab838e044a120c3ef1442180c12083aa87bf062408943019a8625320accdb1077d005e00b815885bb005c180400d801a005c16e40eb801a005c07543d9802e003448a43d7801a005c58943d1802e003452143c9802e003422643af801a005c6c24151802e0542119c017001a08ca1d5c0171cb90e9600b8a06870f005c4924381801a23621bdc00d18e906c600681b086db005c00684aa832f005c0cb4369802e0034219434b802e00341b44337801a005c63b412b802e0034095432d801a005c2a7431f801a005c6374317801a318a18ac01712590c2600b8a48860f003465e42f9801a3272175c00d002e3392174c017001a31ea172c0171041002e006800a857300343a442b5801a1d0a158c017001a323a136c00d0e8d071e00687408343003400b89be833f003400b864e8313005c0068be282c3003400b874e824b003400b87668247005c3b44057802e015a08cc0170ec9045e00b87448227005c5b440f7801a005c59e40ef802e270a074cbcd0f7a0f6c13d893e80731bb401c85c512d500e642f86ed007203f44af40398dda1bac038826512c616744b0856907ee229420f89ed19fa2224263880f0f7a0fac54487e5110e152c0a780170b3a1c44386882f0071033604d89a7132a0cdc205860681270ba438482e4811f394c4bc406d83560a14187806d02420ad41e3406f8b3a235a036c6e1102e0ac2035c565007706ac55540398486315a01bc1e3061a18dc3f0820d040a00d468e8e6b0342217402681190eed00d6186863703c608343f08dd706e61a6450b86230bde37d420280cd0099003603688eb09be003401c8035006e00ec03588f700de148c40987f113fe2b24316862f11de17642f186a711e61a1430d83e30d92130c269843111c501ae035806d84ca23dc01b803b011e238c03682b311cd023e01c803700761bd4435886313fe1d5c31686d5170d01b613288f7007200ec686811711dd003601c803b001a23dc03688ef0bb62b2441b883d15721e7456588e7011e216c475408f801a23dc01d803900da23bc564883d0f3a00dc26f852300df16744e6807080db003431d88f6801b1bcc006806b91d6137c4e78d1080a31a1c036805100d61c62036c5c5147a2692028c5c50d0e261c38c805100d313445384051802e17141b3897914e22c9c0288593132613643438a2912ae09c423a834f07de176c32388c111ee01a436789b30d4e31c45e386db106e20a43eb8a590c4e18a43038419035a073c63b83d119ca0cb2035ca710d0e133c5db406986ee29c41b386870d660cf450481c680a7331c07784a480a317144ce404f8ae2319a00bc04f1236005c421404f80a2040c027892b002e249c4e6892f0b3a014c2938531122e244c0268569083e27b418b891f018a0c544834053802e1dbc4934051802e249c4fe8902809f005c2e28926802f04940f4812300a2014c034806b00da013c37b886b13fe005c53088f102461bdc432886313a2005c037892f00a2014c034806b00da013c0478a5b024a07a40918399144a1a9c07b873680df0144029806900d601b4027808f14b629842ee812503d201bc4858123121e09dc48687e709be11fa00bc12300a2014c034806b00da013c0478a5b0dee218c4e8812503d201bc4858a250d4e005c487890d18b224bc23f837f0e6e0624049401780a2014c034806b00da013c0478a5b024604940f48a250d4e01bc12f86f710c62744485801706fe2174168890104de0d9448386a302c2156200bc01712560144029806900d601b4027808f14b6048c09281e9144a1a9c0378c2103f20214044825f0dee2194544890b02260d3c6d8836506c227845468689120e1b8c2b2866b01d209bc4de891b1a6a224c48b411380a2014c034806b00da013c0478a5b024604940f48a250d4e01bc2ed825f0dee21945448ab906920d1457986e50dce09b414786710d122fb4345866f0fce0f5c5328ad313c6144448b408f811e245c31b812500de2b6404882b9125e044c54e86cb0fee29fc1d181f9037a05c2089c2b9125e023c48b83b90c6e2b6409281e900de242c091803f1206044c076878713a220d416b819f120d0ae604789170c6e2b64048892b024a07a4037890b02460ae43388aeb03521be41dd8863069e274457f83c3120e0dfc70542e190ca218c5448a5514a61c3a15cc12503d201bc48581230d96211c36986a714fe287448782771d15024634b8a710f35023e09186f90c6e04940f4806f1216048c047809110c621b44e88ab515b20ae4486890f13be36c448389db10ee240a15cc63715b221945448a6308fe28444958707112602e41a78a7513b6241c06289028553132c43a85cc8527132c00942398b1234ea092c1250125082632184d318161ce461581430d72004c0d1881100b2174a0e1c83b181a1ae41ec41658c32333a092c1230dee21b455a81650249068631e81e3057a) (ReplayFast.packedGroup 6 0x2e0c153809a8153002c4ce82fd002e01b44d086f710ca2a2401b89990bb60c3435985230d9e0b5c16482bc80db0bf400b800b133a01b44b184ef0dee21944318a8914aa02a436782d7026e2bfc1bf81a919362fb44cd415b9716079a036c2fd002e002c4ce8a6f00da1a9c393837f138a25cc1b08137861a0efa054c30d032501b60bf82fd002e002c4ce86f710ca2a2416b8c5b00da134c02681d480db002c4ce82fd002e1bdc431886515120b5c62d806d05060c8449e86cf0ce22f94387853702b62ae414a88b5143e072c11f819706be1d643ec86d50dae17842ef878b038e04dc0728e6901510b5e1a78dd718be1c3a135c67d022d05fe005899d05fa0e34394817f0e4e1a9c0b980170dee218c4e88c8505ae25cc0f4852b0a26004c1ca822b04d514ae64d899a854f2d6c153451385fa0e34394808902fe005c642897306c21c9c3538aff01fa06a45f642fd82d6267a036c9d1001614ac4ce40178866005c4c682ef0016267403689a101ae24f417a8963050213bc17e808313321bd44328193012e1b3c344899a893f0a04041858909de035c69d85cd0346127c1db851303ea03ec171451382962a5c0ae449f8502020c1df82bd1506075c0e4814b0085035e0d585290472375c57f406d80162674173896305ea24f4294806d01ad00d60ec8dd6802f10cc177800b133a127c4b182f5127a06ac3bc8aff006a375c4cc84d103b2005a24fc433093e00dc4cc449f886613bc17380179342144c4b98433052a0bbc005899d116a1bd443288631572298c544819318561b3c4c08671093e005a0c9c6a7032514de4ef89988a2710cc177800b133a144c49e82f512c60d8429ac393077d144e630843289d7176c2e383d088672544005899d05ee24f417989630866009c4b983930ef10a8e30282a30e1d12b64b9802708672194219415782ae065a1fdc00b0dee26721fcc00b111e2672189ca11133d0ac64cc80331351032627f8e5b0191079e37c88630c22062447c811282bb052c1fc41078a4a00cc4b1811b12ce257c294893510a6041c0ae875704b6178c3568757095a288c20f862d178e06d4202415d8066214c026893512be258c21889691052218c3f6841f0bc62d5435686ab129205ac4b586fb05de00dc4b2809b0396080c0f484eb1afe167c084c10b06d1041e4af811b12ce041c1898812820f14a44af811b12ce0fec29a82b103ce00cc429893512be258c218896910c628045c38b55161a16644a4883d02d625ac2b786fb0882144c084810712ba04b41ac815c8a6b00cc49a895f12c610c44b4845303ce218c2f18b55161a252441b816b08d225ac33c865287f7257c0f3803310a624d44af843112d2218c50085e316aa2c342cc8949106e05ac234896b0cf61104289865504222572158c03312c614a449a843112d2214c4af88a500ae200415888630fda107c5c38a31098a10d408586fa8563257c08d896703cf288c586411b8a5214942188969139e10c44b4895f0066214c49a89631402096c51885990dea046c2c9896b03ce1b8420f886510d627fc3d582b107f62594298c5db1592047c20242b190ca2524013851312b904ce1f38602800f1e4c1584001800e000409941d58996134409e8dd703a90b3649e82f7059a263426989810996134453885311bd615942e483c31506258c5aa826f10ca26044c68a63157a32bc5ea8999039618dc38e45318ce21a1c34b899b133217746d586fa8a5b25a44a18979132626744ab82f113f114ae49e897305ea3a22293c3a10746004c02c88708a471b84107451f82861de429c45138732062c35c8013034628742e985890aa9143e0f081658a4a342c0b244f788a6159c2a444ef85f613442658a83011913b656b837913b5139e4f28a7c89931a9c26484cf8d3a3172264ca7113b512f631b8aa90d9512ee27180ee896b28dc62644ab83d235fa254c955018a2502145c26d0ff1053e3f18d3682670a2c1fa409d813a053c099400d818a0032252ca37114d11561ac82e8864f194c32a845508ae114c109821504220c9c5e38803094a045c2b584bc894b0bac0d085a3171d0c9e13f8327056a1cac2d181a0894709b43d7414182820d1a24ac8850fca221c403856b09fa053c2a5448f9a16144a23fc163016511ee05f80c70755113e6bd883705962b22226c3a30b6910de43288630c8a27441d2430f861e2be212fc1f904be1adc334443380161bd44ce440f954e062a07ec6cf0996134429b80128017002c07e89808017103c0058641146a10ac440443180162a4a20ecca70e4d103e0058b24880f0a0c6d44405833e1e9c0f840758db2288c3ab807487f71cbc204808287b3084c10883d88517015c3f540938516024a1fcc07f0a1906be37381ae85fb18dc17e84e683cb079450240d981b2103c3c2806687ef1b8c6e6814a87d718d4669431b8812126a188c1d701e90ae61b584f8854f08fc132c15b05c9082e4d5895505e6259a0dec09f0e1906e60478bc682a319ec33c811280f3218c3ab886b13fe01d6296851e80a709b40cf403985721e42005c5c5037a099442f80390dd601c4005853d132a253c0ba847900f238fa005c1bd04ca217c1fb80390016254418d80fd1302107c105863b0e0a013449e820d16f2072c4078abd0d01002e07e81bd0dd6099442f83f7007201c40058959129a)) (q (ReplayFast.packedGroup 6 0x119c00545238afe002a28fc583001514562c3800a8a27154c00541398272002a09fc13f001505160a2800a88c31184005450b8b0a002a280c5ad001513de2d4800a89eb15f400544f18af6002a274c5790015133e2bb800a88d711ac005445f88be002a236c46d00151196232800a8103020400544b589d2002a066c5f90199059e0b3834a82e328440b8449589b2125222ac35708a9127e186849e852317e414840af849e02ba03bc52500ed12b631b8a3e88f7136427b40eb804a11ea02ac05501d50ebe01483ae86f700a41bd44998dea0d2a245c39b1729122602c83be867f0c3419f445988b20a9a243cbdb067911fe6f2818a88f32c5411844539c8e01c2227c55b001510ce2af800a8863158c005400391ae000c44244138862335a207c4310a3d082e218820a837310c40dc408f8862023a16ec43105b900be218802e87f710c467843f98862145202ec43100b90f662188ae8876b10c43d443a98862215a1d1c43117bd0e5e2188e14871b10c46a04377886223021afc43113550d362188968869710c44d8433d8862261a189c4310a7108c62188992845310c44ab42278862250a107c4310de1062e21889a482cf25ac58c89a682c7190c02585331ae1046e2ed84df05b6107c08d4079883e01e208dc7e7089d03fe2188969116625e2059c431130e08c44c94033886200cc31c84cb0d66083c3988209153a2fb434581a903fa17542938d0b13b614e2019c0b311461acc10786df0dba148c24580330016399c189818b0b32121c2d785b10f7e0f0c17782270cde199c47e82290ce201641b9816702c603fc1f182090826143408d82870df6219455c8b75134e25d40138952850f10c44c38957109a2692118c891134903fe18c820901fe109c32442278d66062c73384870f7e0bbc1e185af0b320c4c451820f0dbe122c0198721137a08c45f6805906e6059c288842d06320824113423185de16c42cc80330e420cf472084d3015216ec2858319085a089e11386fb10c61d5c5004227886214b44d840b38d6630e200cc6ef00322c12034c6ef038500661d48289006600640348344803300640198289075202cc131834a81671e541188061016500661d48289006600641138286803337fc1a28019069907fe13a81fe82830a3c0a0434b8dde234a189c40f03850bf635d8012818713ec27e80c3075d0b5e019800a856f0adc33942458caa0f6432941bf837e0912021c49900850b3626f8d790a390b266d88af2857b122428842af896a00c2065c0cb055d0a9e23c897880e301c44d941ff88ae114c1d54017861209d400b400983e206cc0048b6e819304641d787810191072613a826c834f09641eb4191871614ba0aec36105060c3415f41278cf60d5c1dd401982c6006206fc189159e0da2036c14b03220572034c47f0699005e27187e6801701a4005899d00da254445a80df0ce21b0c0d3899f002e049c2b281c903fa2fb457586f71336266463f83bb175e2194045821f0cbe099414e84f51901072603485990392268435d8738839301a406f81a7133e005c353800b157626720d3c6c30d3a2b5c53885910a01049e00b80df0ce2002c5f2899c81bf037c0a1898081bf037c4cc85db0016267403486a700da25440938779127a2db45aa412781be07fc4cf8999024e1c7c1b38deb00d209a415e81c9030a0ed40ec81950765049e0368951001626742b2858b024e263449e83ef034d072603480df03fe267c0e4899900da25440d183b70e021c7c153899a857b037c0ff899f03922664034806d12a22a0c35a84bf13360a9c38f83b70309072603689510016267417982f712c624f422d81ab024e2a0c0e48184854f002c4ce88b50aca162c53e898d046e0fbc37d88651572298c1678675069506160c28dea83ff002c4ce899900d21a9c00b86f710d627fc13d40df8626037c4cd80170016267437b80690d4e26da06fc0690d4e002c4ce806d12a228f43598701133e26840d180170dee2aec43285991512009c4b98397143a174c2b28bfc80d301a415384bd01bd05fe26986350d91037e0ff899f133230ac4c080df133617740bf40df80da25440ff899f00d2037c432802712e60a9c15e8af3045603f215ec069054e31245f642a783fe267c0368951054e13446d884ac854f0d3c367867103fe0fe44cf41ff80d2060c0ff8e7903fe01a427382a70e3d060e0c181ff899e29c20c1c18303fe0a9e6248ad683ff13441ff8dea8307139c38f81fd15ad037e00b83fa80d3002c4ce806d12a201a421982f305ee267c4b1893d01be2a0a093ca7d06ee276a06fc4cb09da1b3a034c06d12a2002c4ce8069133e037c265819303be25ca06fc00b133a049c4d08069133e0dfc03689510d9e19c45f286f70aca21944318a8914aa27440c18729072616644b185d301be06ac4414069824e26841bf800b133a01a436784e70d0e2b5c4cd81fd0b321bec4318a551c3501a60348a8f00da2544005899d13b60b320c9c39509e1049e1cc83a307421ce44b98013024e132c54e86d109ce07fc38d412780da25444cf812710ca0fea03cc0790df502a626584d10026375c22083a11cf101b603689a10412260417e80170016267401b86f7133221942ed8a8902fe1acc05482d7099618e409b417f8016267400b86f710ca2ae44cc8b99151222d44cd809f037a) (q (ReplayFast.packedGroup 6 0x272c721852a87ab08c41d182a700ca0b9c038822907aa162c1a243d5845208c41d182a70ce20194173807107aa37ac1a243d593ae37ea1d1cdb10b1203921a2c41307b20d2c1f580270a360cf216fc06505ce13cc10e80650ce201c416f822906ea13bc6eb83d908260d141c1c51907510d16038835f09d2167406c8ad885bf0b7c1538db106ce07741ec42df869e0194541821d0ce209c425788030f660b7c1ec834508b6089a1a2c63709250b7e2798a7109a2163c20785cc843b0194338821d07b2226c38f85bd0b76139c25f82d395060f0a10eca1104390a36419852c843b18dc338821d04431a9c365421d80ca19c41af834b0bc61b4c26984ef0b760cf411480e5054e009c28d415182a22a0c31b884682a30a9c1af871f0696054400984cb03fa07941148027108e20dc31a8b0d067905460d182de81cb0194338828907261fd41ec80e5051a05444f78345027e0774033821d044203f40098081097e12e4227428d83ba36c210bc45f0025039633887f500ca006403883d906be03946d882170dba1f142a6421780320a2431b848b0639036631a80d881cb01941c98a5081b3178c604833c80cb03641c189df01b20a341c1867100ca13a46d8863700df211c369819307fd01961a6822904de0a3416b807101b2104c1af8065046201bc1bf80e5042e089c2f184d715310b4628081a307f1085e0d581ad042e004c28081510ba613446d8421780760cf40d583231a7600bc43041ad899613dc2e940e5851a03641c18671069e03920a8c1450a020d1c373852a81cb0b5c0f5406f8ce203641c1828d14220d2c155834d045209bc16b807108260d7c33d806504620ddc10b806f069e0d7439388ad02a2221c3e18cab05a6276c113868101ca06b40e342ab84520d341788637044e211c0c9877880df09bc508834b0cf219ec16b8071042e0aac03784d704de347a037c5e900dd085e16b807106420ddc3dc87b30f6e29544e8872b05a2166465084d50daa137426d844f08a2196410b81b309450e0e14680d90ce20f6427887f4851b0364146834b0ce2279a1a4c4d30a310ca631b81a315b21552146c09f0c6e0a3406c867102862b6418e8db1087e081c0d489c885ab0dfc3bc42ad8d4e30da146c0d900ca027c1a6835f0ce20a341378229160e070a146c5e3046215a426c8bc7100608c41cc8779006e089c131cb5d045103660328231069a0d7c33882a7011e0f541ec834b01b20b5c26c85e3178e1ecc01b8a9d04520ed42388779044d036606c82a7069a01c41c2835f011e12c206cc06509ae08c2048c2f1044d01be2f580ea80cb098c338806f01220364031806509a216242fd85cd09360a3425a84b708e50366048867104c601bc1a480d913d6092c237848e81b30d3406c89db044d036619e835f01b2099a048c67104c601bc1a4833d069a0d7c29482270122099c0ee80d884cf107c5bc880f006e36bc11441718bc6107c6bd40d989aa1b6426f82d7099e144405c817101b208a20b8c2f102e21ecc3dd89d1156a27c4087837f03320f0a0b8c2ad0396081a048c529044e024426f82d70a9601c41a581dd1b62375c1538229070a009c45b409183ba14a411380911b62375c1a582a70452009c407832880df098c1a4833d069a0ddc338840901220d2c0378529044e03b40b8834f1b62375c153808f0452009c17887c1101e3a244f882d5082e01c41c182d709be16cc40c80ee82e30d34294822701da141c2048401067a0d7c0b883a30452178c20f826f1af6137c16b820682e314a41138503069a185c07688470d961b4c43385bf0b960f0c1e383b5032609a41778071054e004c744818d0f8e10cc3ce889880df098c1a4867100de099c0388a9d102205c400986170d761b2a0b8ca9d10220ed40098171078629ec39d42678e421564103c9db0c6e30dc026831d04ce081a2acc7210812185c30a8c37095a0c741348c4880df098c1a4834d00de1024048834b1bae08a46d882a7004e22141af82d7096a133c038850d0e0616642e68341099633a4433843280df0d34338806f00e2156439c86bb186d156620480910696375c1148db1054e009c407833d0ab2089c26f83288ab3196c56284cb04960ed40b8873a80df1024048834b1bae08a46d882a7004e2214037834c84c719c413143498ce20fac131c9d707b107ae31b86d3063a1b2c134826306920d1409f86e5166212b2004c5e311e21f7c1d381eb0011154e2f88b7c8a2b17bc200861a8a171454285454f84de0a9c00c834c8a9b272c19e414f829e200a285c50b00cd152e38c87170a1629c22a3c08f172110f6227843d0015143e209807084a310841f484c6846b178c3558a4e83b718dc0ed86cb046a0784128423584c608d21f5c50f02ca1a6c1f5442988521bd22a1c2e70452151c29e85428a8f08a42a383dd0a85151e1d08739176a06ac26585d30a4e276a2a1c209129a252411482d709be1bec43187570a861de419489328a870b5c019822907322ed450c86b909960b6c3688637104914fe1d0853d85de367c1ee453b8d721a9229cc29505ee1164013894482db0c641e3816d024114de13888da800b18b408f8405000a0e1a066c647019901d636b8074815f0184057452f80c21a3a296c53b0b6d006e29d801a88e714ec239400b8ac2002a295c55d0015051e0a3800a88cf) (ReplayFast.packedGroup 6 0x21e438980650cda392c2ed89eb031506361f189eb00b900be03082ef012236740d5800305ae1de40c2834b0452074c6d882a7004e20dc40787ef0096050c19e8453020602dc0178c3708fe107c56485db023e0b2c52c80df0b4e1482017c06105de02446ce81ab00060b5c3bc8185069608a40e98db1054e009c442883106fe012c0a184530d4e09a439580130b3206342e883410ba610cc01786c51c9607642ec85db0c36062a0ecc6a700c20bbc0488d9d0356000c16b8779030a0d2c11481d31b620a9c01388370096050c19e80b704de107c6bd82cb0c61074e2748dfb035a064a001c06101220bbc001834b035636743bc8a7103b20612001c06100060a9c02582ab00c202dc048804b03a6114c0a1859d050d000e0308091009602dc11481d308a6167400141d3953a0ed43bc41b188da17cc33341a587161ac40f7841c82f706143bc416d844a13040c98513071d0406235819281ab11ac297892904c5029e2cc844e80c301841a782ef1b3a024203dc66715ba1194033406180f6018405b82f30a86256c0488643090e06ac294853d06fe107c65c82af0b32133c2e8407b8096088437a886314aa02dc179854312b61c9c1bf853c80c302441778d9d08f202dc17988a10a86256c048853d03560dfc0c2895916821c3c44987110aca12142b981ad032628644a586f51972219443187d314aa307c1958ce70e4e297c0bd825707bd012e04880b705de19c4276804b05e625644348d9c809701ec04884ed069602dc114826f05de029c0d587791b3a035402c806108f20404017804b17da0df41fd81931a4603762b481ac8097024417780a708fe02dc114826f009613b43bc8d9d01aa018423c805903560d2c19e8365054e009c40786a10ba61b1c06e41019b3a016406a8779035634ec2e885d700ce065426586c702da246410281011acd01860d5852904722b14033819500c101ee1778091014e012c1f1805d0356367429480d50472016448e80668097012c321807b049a0832048c0b707ba0244114412185160f32065cab915120a8a053c685019602dc05382f30a862e02065c0cb014e02dc179854312b60bbc1ee837f070a252c57581a506ca0f02065c0b7014e0bcc1ee82ef0a86256c338869712b21c9c4428a890e1e0d3c6ce40a783ca17e405b82ef045209bc17882270242114c34b8aeb0d321a141a581a50362082c0a6822706ee19c41278193054e009c1aa88ab1c9a21fc4428a0d10f205ec108821504261c9c52f862503120684328877d0f3e1e4c0e98307014e032a127c1a50ce20ef41a7870f10e629542098726827304e429541218d2e07941da82ef0d3205a206ac24f13b50186294806101aa377409081010295079605b82ef0c6e079411482f101a2089a0f2c2ef01a20f720d8c37f070a0ef46d882a6816f0bbc1a683dd03ca18dc05b896d089a057c34b869902d20e84068801282bf1b2c42382fc816f0d3413c896b03ca18dc4a483dd05de02dc0d58d9d03ba0dfc6d881b11432257401388850e521c9c2cc86a7068230dc33886850666057c43f820b10f219443c942798e420d344a483dd05de02dc0d581851b39098e1fb8081049311ac10ec4f7089d07961a683dd05de36741a6847f12920f741a785db016e06ac10e8453030a25ac331834d035607942cc85d30682132c1998193143232020f2c1e506990616538837906ce2b5c44584d11062395c3498184843b0f740d5853f0e7218e426585270ba507961bf8cb883630d3c2b287ad00b225ac1a186ca83072a2429c870d12b1059626f8d3882a325ac00c897a829f15ac096814f09f503962ce8cfc81b313340d8406580ca0364173850e81b305440c1823101ca342c032858b07b21634267835f0ce2137c17380710b3a0364131824b02ca176450b4151830608c407280650b160f641f5833d099e08741af853b070503960c18231043a019433880e503ca09241cd8a83076e132c3cd86cf07b21a9c25c831b02a109260c182310ce2275c124835f0bc6060c11880e5054e01941738071077e0d1417d822884930d7c33885e3030608c410e8d1b067a019412486cf02ca14ec25c8071139612d4227424986be178c265816483cb0874032835f0ba6132c16f85d309960b4a0c1c21d00ca13cc0c181e50492174c2658a8307820c141fc4249830619c40f2871f07b213cc10e8065035629441cf839b15060c742658635062617320f2c18300ca0d7c2b281e509e2092452885e30356089c1c982a704f205ac114427989b209e2124c1e509e21364032856503060d7c1e18b9d078e0e4c1148305054e089c06285e3095e0922131c6d3108e0e8a0f2c34b07b2060c0328671014a0cf41af85e30aca0f5436786a7161620dc5318263073e0e4c03882a71396009c27484f503ca08a2131c45b077e089c17d826287ef13a427a806687ab132c1d1c5c905a50e0e4e5807086e301343c48066819f050c067418389e60874338837109960e8c1c183a90ba60f641db8a711466060c70c84b909350e8e338821d06e20e8c032853b00e2104c42383d511160f621eac4d70c6a0cf4585811d106e13a46d88dd7054e31c411443a38bc60d7a1b8c35f05bf178c0b2c16509ae0b7a0b2c21d00ca0d7c338823105ce01c41d183d506ea13bc6eb837107b205942c48409067a174c1fb81a30a22))))) (q (q (q (ReplayFast.packedGroup 6 0x22c01387e50b3a1284018811307a20cb40e383cf16fd012e00f8995085622c437a88651512022c6ac80e70db2038427084e30095039e458804881cb055410d40e186ba337c546404b80ae044c3f581c707e6093a024c6f510d627fc4318a550f32171c432875719023554185826f000b09d418485308003007c00082d7006631fc00289a7013e012c00ac54315b609c400c8974800b000400a82d70a8600cc002856909b22d2402481ab01c20bbc5a2800281c30b5c0198543000a13642b48b490092027c59f81ab148a09bc18c8b4512bd01261488938800b007c63f82d709b2262420589ad06723984145880f106e2b9c11a88e90b3e00145c3401584120006079801513520004024402f827e2fb401740499306007c45c89a709ae1f7437a886510d627fc20f87ab009224fc431875701ca009c4ba81ab0ef2276c0e98db080931bd44328a6309ae025443187570aa2107c43589ff157a2a2452e82f71cc2039c1f281c700aa044c212811e800300544d480f3003e10ac4d388b909ae1bd452e886514c62a2455e80490bca179c000893f02aa23e4212805701d61fac1fa84fe80031bd44328abd1512297426b82f71cc223e421280008093007c26b89a70dea218c3ab8a55061621ac4ff8865004e1f7445c804901c21ac40d3862881c3135c640827504e62bec37a8865002e0e1c1594049803e135c4d38c8104ea09cc57d86f510c61d5c52a830b10d627fc3ee82f71cc223e41bd83cb023e1014316401581e6005402485db0dea219455c8aef01c2135c6aa4049803e313c4c4840b0bb60a2c4328498802b03cc0248155022a012400a815585de367401d80590285005600f85db189e26d402480f30df621944358863059e1f9c4ff8a550eae0e9c185826f049a0052024c42b009203ca08ac6f710ca2ae457781148093007c02489b51192251c17b81148093012452e86f510ca21ac4318ab9151227fc52a875715de356426b87dd06160f4208ac6f510ca0b3c2ed80e18dea21945448d5915722974509811305f2320413a83af01c20c92024c01f118a251462782f7018a176c37d89b917862194431886d04e609d45318757156a38f430983e903920ad43cb875f0092055408a40f392a603cc4ad416f860609740c7870103ee0a4c367416b828630ac3388bed0d4e1c040ce82e081e7007c4ac88a117e21bd43ee886510d6218c5318a8913fe29543ab8b8b06160f4433f80f30d9903762b280dc823b135c6d184451a4503e637c88630eae295418581e681ef007c4ca809f196a05d44b840e386ca0c1206dc0ed113101460c9801303460f0201ec35f0826178c07b401f942205ac06d816f007a000c00f84df00a20dbc5478a19148a062c032835f067a2f2c118405182de0144547803302f6080a00fc0db000600f416b82b111460dbc4ad8a8f085a007a06dc16f007a0b9c4518c7f13160c1c0b584df083e01c44d78263058e03e44ad882b05b60eb406d8171106e0bdc355859f0009007e4d785dd00e2007c4be40db84c6137c03880f912b61f9c1668b7310ca038c20f86fb1242262c17b8643128e13b418e403d86de05ac183859d09be228c0b78721007a05ec50c8c7f1af2280201eca8f03ca228c0b783070556137c63f83030e4200f43ea84c90d521f6c06d8375109100f654781e5114605bc18382ab18fe098c181859d023a25bc0b582ab09be31fc1238271007a0b545c7426386060d9c29a417b835605ec4ed41e580a20792102c9cb00ee0cf206dc955040a261201ec4d918fe1f9c5e387ef106e219441488030df62bbc179803d127e2d544a9403d807a253451088f1039607a40c7403d84c617dc16282f7022e24e401e80da85e70bcc4aa41e583ca0d7a101c95b132e05241018946860f152c34f8ad70a162c8a182c193078508161f7820485fb0b6c16b400180020dea0b6c5ed02da11ac29742f385ee250210dc93b05ee253a086c25b07ad027608686548073298c04e8cc7007106ee0f6821b0375027626c8a6301390bc60e487e685bf1084184826d04261ab43fc8b6e813b1f9427e809d1a6d0b4e13a83af0676181a165c7d515410b1626c856b14350abe5c08aa0855726444e5897e85472e04585894c82ff1a9c0bf87da828b0514280852a834f135c393830b15f6069a0f8c465093506d60da81f080a70fa4029428b9572298c3f3833b144109e6280801284c713641f88d0e81e3169c0788b8883e707cc056880c839309cc0e4425784e20c5c19b87af0c1a0462127c1cd0649093620a853084971194005802f805e0514380424792aa272c4a6424584fe0ad211ccc7d15210886233821c835f197c4d440938dbe052c0d781f501250836209827a841706ac2948238840b250425482f714ed080e26c8e6081ef08c426c864700ca0ddc3bd8793171e1edc40e83890caa09142b580f683df0d342a382a683cb05bc508833d03161aa43238065151e2dac11841d988d6113a098c4e907ee375c3458131078d063e10182050c8601320c6c2851b9e01fa0c2c6e50bea17cc25340b7912e10f416240b58dce373c0a5409188ca19b2030c00b089e063c05a404b8ad21032017c13f036224040a3400380060b5c03080b7045209bc025809105de06ac0a18d9d0ef20d3c0c2834b005e15941fb84cf0496091c23c84d7031a2f0469188070bb2) (ReplayFast.packedGroup 6 0x240c581a7045200042678047054e009c41b88850f32176c1d387ef0cfa19fc33884f302860cf413d841f0d4e18b436784c3030600b4300842e8307069c11482a706aa09c41bb82e518a2054c3d987d1178e27741cb84e109c606cc1c482dc80d3044c0d2826f0bb6093403487c1106e060a03cc229034e0ddc153838d04e200b443c8873039a1e4c3e88078849b1b6c3bd87e70f9227fc0c1c885117e171c0c4401f803e060a125c01f0a71059e00f8166848f007c47440cd803e0332112c01f0815086e00f8c4e82d3007c0b4420b803e0f62101c01f19d9079600f88ca83a7007c5e841cf803e36020e4c01f1189071e00f89ac8377007c4b541a7803e0d2a0cec01f12b105f600f894482d7007c4ca4155803e26d20a8c01f1311048e00f837c8203007c4d340f7803e25ea00ac67f04d5002600480f7006631fc00a82fc81ef007c00489a71352254c45c80f702461f5463f89a305960404442413f8286374409f4123803e00244d380f713521bdc43187571a8605ac4c14101813e2a2423484a1037a10e4329856d0232115c2a082f081ef00244a98001003e133c4d389a90dee2194435802713fe25d402387d51c52039e09c8aba808f12d401780470202002a023c047005e36c41c78347044a0a3c033846d0a3e002a034c26f0bb6046409183170f6207340dd40478a461a2412540458a2e2ce200bc01f04e209bc4bd806912d500260048543002e29cc1048033013e176c16b8ab91512009c5778a1f16ea33e40e681cf0066027c16b826f04ea0a7438984810ade044c0e3813312de01a44af40178012150c2ed86fb00660b5c26f80f6801300240008017008a256c02384b5099e04fc4c586fb10ca21ac01389ff12fa09ec0a2802f0d4e0542023c04512b6005c0048001008e29ca03cc4e504ad011e013897d0282251c37d88630eae21ac4ff85db09be2f1c6aa8a3904b609bc4b685310606107c12e898b0e0230aa022c0170012000437b886502d62ae457780e7096a133c022802702aa011a022c5db0dee219455c8a8902f6218c52a886b13fe171c3cc87f1011605ac4a6841f04f62ce407586a703d2062427583690ffa053402284c517da10bc36783e709a2132c033817d129212ec03c417d86062a0c19783be81cf176c37b886510c6295443589ff0b8e1d5c073817c83031b3c07e84d104560b220bec6f710c61d5c0b5830082f719fc387823f0c0905e637b886314aa21ac4ff8865001e0d64346400f95121d442ed85c701160f44174800e82ab0514017870102a314ac0058ba109ee119431f414193b6082c6d840178012027c63f800109e62f9437b886510d6218c55c8a8913fe29543ab8aef143e1d64387823f04ca005c4ad8233135d005e2e380e7055d002600f89590002007c2ed86f710c629544da886b13fe1e64004801f0c8e176c37b886314aa21ac4ff85c70f321d5c3f88865157a2ae400b84cf027e12cc47489890e7a03ac0b0819f01be213c3d38141080a06d40e688150c0e120c6c1868282831d5c4e88c0f0e4617fa09fc525185638c43804017803e167455084df0d4e30ac5734009803e26d437b886314aa21ac4ff8865118a33b44d6817915761c9c0c083150fd2171c0cf87a708d22a840048016808f176c023896e81cf176c26f87e704ea039a086c10d006104e62cc8d1a823f137c27084e3099e0ad468d82eb15d9045636c827f06160c240b081a1189a1fec15a845d07a503de00f886510c61f9c257826f02a1031e236866e817f0504009405d8a0204e2024c00d10c90066226815e800b0e4c0a18c2b06062cbc244825d055229fa000c0010316176c1188229000a0cf402e8019017e012426b82a4817f007c1a582d7006613642b48065167d012600f8377069601c426b85db051621bc0258bc71aba34943f788370ae220a433f80bf14b228840e680488033176c11880c7003201c401980e0818f1b6414c829b14d100662ed82310db20a2c41b8a590fde09bc1a68271054e00642828a690ce201940e583930ef205ba00cc01f04ea09cc36c85db04620d2c1bb80c705420a7c6008d290ae221e46ac8048800b007c000818b0bb608c4114834b000a0b5c019856900ca038407b800300320a9c1aa8713194a21e207bc01f00660384032834b05ae13642ed804b01ee007c01980e105ae1364330834a81ef0b5c26c85db017e34641b640e184e2153a002c001046208a40c5800501c2135c2ed8bc710521f9c41b82ef0bb6190c0a18c2b0ce21a9c3028c450ee5038600f829705360a6413a82730db2176c118834b14d203841d7867f19b60db2070c01f0db20a6c070834a800b00041188229000a062a079c35b039e112a070c1b70ae621f2025c35d0ae6031c5334005803e135c03885db06960ddc3ee804b101e20dc442830b0f3206240028ca5178e21e44148d59036e284c089400586ee09bc139800480af24c44788c9b04b20c22025cab914c62a2416787e71ab206dc16940018002253c4c783910096015c4cb803301ee000c42c821a80af007c458894f132a011c4bf404980ae044c40081c7098a0f9c20c842e808f1bd443589ff10c629543cc85c710ca2a246ac87f1083e012436c80eb07a206241b480e10eba0bdc02340eb8b4e05f2025c001131e0e444a780e50096265c01980f681cf35543cc8a891ab2)) (q (ReplayFast.packedGroup 6 0x15a40378072801b00ec0238009001a067408b80491299003601d804b008e01ac08f803b001a01ac01d8009004b07740168db1012a16340d48323004902560ee8aeb00ce078410340258c6e077400980a3099621d40fe400d82ea15a426c86f9168e2194012800c80d700ec023800900d6049c004859d03ba050c0378db115d606a41e383c306060dfc0e9406b801200ec02380498092012e1948008809318d407983eb085605d437b886510c62a2452a8dc10ce205fc550403b80760a9c0d38229004e203c0388095008e01246a1833c80930a9c0d3822906aa09c4043800907d608c42b4844700d6089a01dc03b0096055201dc047007622840ce894b0092253c03dc4d90ad223e437c8d610fba219422a8a86809300241f5811c8077025402380090092077c08f812503be134c31a80e30346134c01d8d6f0ba601ec0ca8685081d038e2b2812701c504961f581df023d028e5758637095a17b418e404981ee012400483eb01a9025604a82a70012011c11480a3067a069c013880f1a8601c2051c1a706aa09c4038863507d608c42b480f306be0194209803d0bc6151204ac0470146025408f8154812b028c023809512b6047608b894c812b0254023856516c2159400480490b1216346858a8d15d60d3c0ed85ed0959038e07b827102aa16740b5807b038e14cc2f1811c8147002402380a3033a03dc1f5816b09b209c431a80f31a72071a051c0950aca1bdc4328a89158e050a04ac047012a028c4ad860f1299028e05180e3023f054408bcabf1a85038e0ef80d58c1e25ba024c8a9009225c2051c13b02a9025600483eb0c6a011c079803b00f6256c5c086c080f701ec0aa897d128e27e44cb407b89be01ec13881df039205f40b58203038e167406285e31b4614dc3c98b8f08460d4c1a8881d08f60ba203dcc230d8101be0ee8db113b501ae2698162808f0024023806b0bda1a1401780d5032601ec176870101020514274816d07ed01ae0ee863701c636c427a8aeb00dd011e023815500e2012e09d895a808f011c00480a3034e0ddc1148231054e09c4013880f106e2214035833d09ae107c20d804b023e0d7c03284130bc62acc04e8bc704a6084440183c9012a045a05fc637017d047e00486850452069c0138885023e0ab4393411f870a0d3431b8303017f0974079406b834e0d54138812706be019426b85e3194a14dc43c80c50e2601ac11340a3808e02fc00480a30df621ac43189ff14aa047c02e40a380121be4432886b10c6298c54487d30fe227fc52a8757025622844a7894b17e225345c5864b11f2107c3ee830b170e04940d0816101f21eac3c8880106ae028c26283bb085e08f41f28245066104ae37c812b0c6e227a05fc047001202fc0ce821b01ee049c71a81c6824f1a141a440bf801218d42698a7314c62a2405f88a1129e252c5f886f91716218c52a87570616192c0f38237024e0fdc4aa80f3034614042e940bf804e38b445489710df202fc431895d14aa04e4611872703ba050c181837f02d104e631a84d30bda1a14079861d034614041ce858107ee174a08fc6850c6e1b2c07986a703461c9c1bf81e506060f1202ec15104062c340e340478012011c09c82a7034e08a403880270f822214267811f00ba0d341af87031d1216641a08226827300241f5813902aa091c37d886b13fe24c402e81c68277077c4be4047899e011c0714139899e00241f5811f00ba1be443280e3027225f4013895a8273218c52a812b16f6252a071c1dd1b6207ac57581a9035a038a095c86510d6009c51d405d8c6e077426784b50bda03cc02e84ac823f18dc0ee84cf07d60c0c07e81ab03520dc207ec1ad15060f12079c685066901262b484d90df201245a340bf8df2218c3ab8a550616219454481b7157a064457d842503cd01ee01782ed0cd2199c03d81b1045611ac1b280be81c300bc218846d08d60a3c405402d805a083c31b868501c2145414740e18c6e1a145848553029500b631b85ed0d0a10ec2a98515081212b409d8a0a80130024016803304160d7c16b818b04520ddc0d3800109e6082419e821f0466203c41b823505ce0d3447280e110f21284387870d069e15b44ed8113044e096c0c440e1801200b4019822907f603846b482d6811329fc03c4005851214940a183030726001405d816880d3022435a80fc808300040a084cf096a05141c98303077e03cc0208069031d03ce144814503ee07d400987950442051a03cc3031506116c0c782e3077e0974034c0fb1acd00b60048071005a0004279800904520ddc0c581a706be08cc442806908262a82034c00109e6002411483770316069c1af8233110a20dc267835f041a20bc09c833c805b00240388647001208a40c581a70002176c0168079054e047c2ce84df00d215b438686bd10f211dc6b54069801200040c582290c8e00b403c82a7023e16740d380f306ee05040c1822717da05340d4836500d20f1c181834c823f133c0234079834e03cc2ed837704e2009c1aa88ab106e2214225887910e60e9c3cc81cd105a1e4c3e8811f0c061384271833d07da09b43d7812b043100b6004818b0c8e069c338867f0cfa00b42ce80790307002426f818b0bb6050c19e8c09050e1a9c1a68393030101e626f859d0bb608a40d38377054e01e413884110ade369435782e8805b) (ReplayFast.packedGroup 6 0x10da020c01712ea05ec0cb403f800211b405b40239c8610ca00fc00105f6018c0d484f5011a06b454140038006001e01b80008007000c07b81550202176c00381bb04ee1bdc432886308921f9a003c0030202176c0aa80f70392001c0b5821b0df62194435886315721f9c52a87570b42176c4ff83a704fe0c2c04c864b00ae014c08a40078002000c0aa80070082047a003c0030202055426786f710d627fc4328ab90092080c073805c800700040038003135225d445c8965007e24fc06b80d313b6263c6eb807b14ae13a426885990751000e00b8007000623244be896d0bb609dc37b8ba710ca218c4cb8ab915121f4c3f389d102f6135427184df09c201140f6838104da1e7c3d78bbb143e026c338809f0cfa0064089834f0e22054c10c40038046001c2ed86f710ca21ac4318ab914c62a243e989ff14aa2bbc0bd87990b8e012c00183d106b2341c388801f12c1012e4ae8e2d12e203c40ad40238002001c01186f710ca218c55c875715de05e44ae80d70b3a16e449b403f8dfa274c7444023800212d42678007041e176c37b886510d6218c4368ab915121f4c04589ff14aa2ad4577817b0f32171c01f8023013e2344013800307a2067c1ac87a70e22054c60f895f083e18b429881b519a900fe0008e8312ba24dc5ff803f0a4a030428681990172043a01fc75713a225bc22183db083e105c39180750749009e000852500d9001e00389a912ea22e4013898f0df2135c432886315122954683864b01f20d5c012870e804f001c01389a9022e260c010c5250041009e0038975135212d426786fd10ca218c5448a550c9634f40018161104600fc01340418a4a127a01fc37f007e3882013c00109e60bec012808d17ca1c3c23a83590ae9001e00b80070bb61bdc432886b10c62ae45318a8913fe1d5c577817b0082012c21689970b422f1c5098d0704fe044c1d78a3901922cec06c88e1004e117421083d28097000402086f710ca0bec1408097135e000417d8281182e13bc5f6825d0335012600084b5099e092454182fb0502305c5f6808d008f000425a852308ca10f40bb82c080831bdc4328ab915de001c37b886502f2022c0128022807f0dfc54187290b320762003c00105f60a04454897d0bb61bdc432886b10c62ae45318a89012e27fc52a875702f625dc3cc83a7007e38b40038970807f000427782fb05020b1c60b8bed01ae24dc08684b5099e0924541808d08ca126c21e83e3045e0b0201dc0af07ed00e6000809f061a075409888ed044500b600b889302ae1c1a013c4d90ad21c1c2d080bd0185009600084ef05f6097411140238dee219455c85db151205ec4318be50e1e2dd41ac826507d2044c4f180d88043127c000401f82a6307a00cc001061a061400c86e10aae020c23288968033000418681850dd22344142825f08da225c187818e802f0a54000401186c630f2004c37f104d001e5c580f8800b051412480128007169c1c487288003000400482e700050006004800305de004400080bf03ba18dc0678aeb02d206a454180a1078d000600b82290012004403881a70006062c2ed8005067a00041af820d139620dc020802708b100060c5800905de000c12e8229034e1c040008027054e0e4c00c86890301000620f80010012000c40788371a862b2425a84cf03d2092403c4005800208a40048377034e000c177813f1856050c2928643000a0d7c22c827106aa007c1548565099e122426f859d06fe001a00fc00905de000c12e8088802f002400182ef002e256c0088021017e077431b82f31702006400f8c9b06fe0f141df81690352048c0a1861e803f0024177800303ba006405f82f3033a221c4428bcd161a25341f5814301ca19c45758169003e06a406e8a828043002417780110006097400b893312b60674450800112a61d5437a886510d6218c55c8a890fe227fc52a817b0f320e9c01085990b3a169c25a84cf07a2346c0a682a317da092419a816f03f601e2010c009105e255409f894d083e03ac0848c1a802f002417b8011128e002417b801100060bbc00b80bf03ba0bcc3548019049620dc4428b0d193624e41bf8169028500661c98158802f002417b80110006000449f84f30bb62c4417b889d02fa0bbc12e824b0466032c1c989410ce21c040c040118012000c3bc89db03562a0c05084cb0c6e000429482010bae0164367400d801e0d640084009801a00240128017069a0b5c26f803306be0064113826704120cf200cc6370045005e006854300320b5c00b803302ca071a00cc019004a00342a1803305ae002431b8021004600e401640238ef20c640688638803300241f58025001a150c01982d70032008c01c802183ba18dc1cc81c3065236c4370815f004212f201cca1902c9008e4b389850046250200cc637077200fc00c402d92ee264425489fa804b0b9c006c00d00e208a41bb81a700760c8402380090b3a137c01282310ad200b419e841f19fa131c407881307ca1f944ff854908a2272c3d5835f007217b434281730e02199a016c23100e208a40378227018a049c01640258076002419483eb004900b60d387071006283c26c837706be019420985e30b562f1c329835b06ba09cc0ff400d8076011c004800d12b60ca40aa802d0df621945318025132e15a40378910805b137c0aa83eb132e))) (q (q (ReplayFast.packedGroup 6 0x18e468800080c3277c000405f95fe000202ec2fb00010166140800080ab005c0e84053857e0002026c2830001010e1b08000806f0c34000403587ee0004141802f005a0204005800508ca0ae2016c001005e08b430585f506d61a24048402794c62a24016400980023184001c00100120b5c00182ef008600dc01a800f00da13642b4802703c61bd43b8886507c62a24082876d0e19009e0048003006a010c72a82d7001e00dc036856909b200cc104809f167e009c49c4035806a002201bc001006e010c004800305de00cc63f803b001e395404f8001111e2ebc024834f03961b9c3708137031e070442e40498002223c03e8bae80870b9c004403b81ae0002015c001049211ac27a84e900a610c2013c2f512bd003e0dd82f502f90026000801700060bbc00481c901ee0554007817d05ea06ec01b81010bb6009c0a8802b02d6089410d82470076350c2ce880f13da368c0a78ab90ace09f4120403b8002086c0b5825d09de05f40a880370202176c0e4801f0062071c101805d0046322c54288370cee166413f827d14c60ea42b280c280631c046cd402b8002097427782810106004c4e581c70e021a24367401380020a040418589093e024c12e80fd0b8200ac490801308be113a015c0fb00562fcc05582bd0865009e00080090006003c0be80370202176c17a81bb02aa03dc0e482ef04ba050c61586710d4e1c040e381cf004205ac10d802300be167421080af00ce11d4018880f106e22140138898806311a4415805b064e09fc13e8211092a0eaa011c5db006216942d38023106e2b343b981e9031e072c5d68a1f04fe09f44148a0f05bd008e55c89f7004500c62ed8c0708461084011880f106e221428e80278ee629ac3954023957211a43f386030ca609fc13e8120801f000400480f7001e00dc06b821b02cd003e000800900060bbc07b804102a2055406b807302d6086c1238d430b3a203c4098ab914c61fc44ff8d130f56000400b8151039200dc08082250bb6053c120400d89ee09e2004c001000600dc0048023004e0ec472a800d028600c4338800e801b035437a886510d6218c55c8a8913fe2954577800c8063134c61586430a4a04fc01c849105520a342e640278002008c004803701a61de41bf802712fa25b44d480491315009e2ce8cb880470004004803700060bbc01183b10062009c269864300de1bd201cc0011bae04f457f883104d20bfa00ec4cf096a0072013c001006e008c018800300120ec4177804d0dea0754432886b15722a244ff870f069e2bfc09b81a310620ecc48c8269031e0b0c0e58c7f0c0a38a200ec0010a4a050c0138043003a04d2018c0010ce2050c02681d50072140411140238002002401b800305de034c06b87791b3a0dfc1a783731bae13a426883a90b3214041d982231cae2fb4506897d12da262c2168e63135d00260008037000600940048023006225f401d8429132d00ee0008947006e26a426f85db119213bc14082ef093e305c041852508ea262c20f803b04f636e46048a85107a0f9c2cd827f04fa1fcc3ce82b5170e1ffc08584c5086900ee000841f128e00dc4d484df05de1a9c3678bed135e1aac356803b0fde203c12d8109170d00ee20f85db15721f9c302813304fa072c02a84ab031d00c60008037004a1bd4432886315122954387834f026e0dfc01840238002002401b802501a6035c26f800f1352262c03589968013000401b8025001226a4011803b029206ba01dc00100060bbc0398037004a00244d48023028600ec0008009006e009400f84ef0502018c00182ef00b1008e00085db00060bbc039825d09de0a042678093093e018404180fd0b82262c20f80751052288c31386a70d9e125c24680230a2101d6000800305de024c5ba8a1f07c6072c288818f1c8607dc10b843280b300044d481af0dea0f8c4328059012e26ba004c00100060bbc01b802509de01d400486f510ca2a24386870f0aca0d3c1d48079026d002661581430d4e01ec2b28009091101ee0008c2b0d4e050c039804b00c6123403d8137043a2a0a03dc07300960d3c387887314aa029c392406f90ca218c5448a550e1e0d3c0374063803e018a03cc4f7150501d60008037004a0a0427980830dea11d44328ab915122bbc386870f04ca0d5c11f86cd12e901ce00081ab1b3a03f42748dd680df1b4432e83be80db258417a893a80d715a459f406384aa0002007c6f510ca21ac4318ab9151227fc52a8aef0e1a37042b78971001e263a030c0010502020c29180930806144403182bb031e07d4030807e80c7000404982810106148c2018511031a0186230843c80b32fb40f8405780020a1423686e511ea031c33382610d1205a2022c56f008900fe000828508da00fc1b9806080a702b419f404b800202040eb80b0809309dc08d404181a60002001c041000603dc17381bb04ee00cc0e385e305f901060008037000600cc04f804100061bec000803504120c34173803318fe0b5c432886315721d5c0258a1f0396063c02484410b32137c28488551cc9012e4ba896517ce263a024c001038a07e201ac001061a06ac3bc80351b3901161ac871280830004186800305ce00cc63f809f05ae1bdc5f288650aca15b42b78ab915122bbc387834f15fe0efc0c3837f074218e424e804101521ce42e6810704ee) (ReplayFast.packedGroup 5 0x1fa402a83cd0c1100460018037001e023c1a6800b0462062c2ed80710126329426b888703721f9c3f6880f106e004411382d101da1c046bd8c2b083e0cf2008c00309ae040c020833d083e106c3cc8c1901bd003e001800b00e2003c1af806508260024001805d00e60a9c118818b09ae008a007c05d00e6020c00f809305a200c2005c01b000600ec2678071054e003c1a6808f00160d7c20980110e06221c074801d06790046001800906be089c076818b00e216642d285a71a360cf41068171107e138427187c901de0b62005c00300e2003c10784cf096a018c01b800b0dca015c01f86890071003e01d805d0025002e0018037096a0d34153818b00de148c2328689001600640238129069e20a43e88c1e8013000c1bb4005834e000e0028061000500160158011012e001401381c702aa080c01581010012003c37d886510d62ae44ff877303d200dc0c781cb019a029450f4027800600140218155001205f401780970376003c01340298052010c01b8048805f01340178111006900ae0018043005600b61cc808a805700ac00281550006010c004804d006e01b40458067012a01dc1c98151001e045a00dc043096a133c00d807f0116051c11081928057000c0218005010e0b5c0aa8203096a0024026803700fe01bc029852300ea118422780970b32003c55d40278dee218c3ab80da8037013427c800d0a55005e0168081008600a400680e0800b006c0028011800600240268043006e01e40568052800b006c0018175000a31fc04f800306421bd4447886515722a242348aef037a15cc2b88016800b000c0148009003605d401b804d004e012c002800d07ee00ac0c98010804f1bd44328a890ad2009c3864017802e05ec11d89a9134631f402d404980be01440d48bed00d100a61ca822b00f9009e26c856900060c8437a8b630ee2219412180290906009a00dc003009a010c01b807b00ce0224048808700920b5c03c8399003601f404281be8093002401b800300860254026808d00de0224048808701321bd4431875718fe025c024893f1352036c4b2409998fe000c026852308c2113c2cc86f50092218c11c89a8810f000c026806f008600dc044809107fa025403385f3118e118c1f08097041e0b5c03c801b010e02ec2134097800600dc0218534811b027c019809f000601fc03d8089011a0094107400183e6000204ac0b50001024e098800081230634000408d856e0002045c137000102260ae8000810713bc000407f8622000203ec407000101ee07a800080f3271c000407580fe0002037c083000101b623e800080d70cfc0004017802e065a033cc170001)) (q (ReplayFast.packedGroup 3 0x27b4006833d004a097461586a70e0209441af803d063e09fc13e880310e609b40278713008a0d5c08c400d8006001400484d90316176c0478793103a15a415381ef1a6e1a9c35786b1025a04bc61581a1067a00544fa400b80060004038859d09be00ec0c585db01fe000c01b8059010609740108067067a00c44e5835e8003000c038800b001e000c00b841300ca010c118818b006e017c4ed808b13e606a40258193001a2dac19e864302862104000844f09d201aa007c00300e20a9c007834d070a023c00582310316176c008835f00ca104c65284d7108a221c0dc809d171e194c4148211042a084c2d283c90f42) (q (ReplayFast.packedGroup 2 0x2ca004c03b00060004173834d044e03b416b84df00660d7c104833d02e2023c021802c8003001c00080090006010c038802900be276c045835f082606a4113837f07260d3400582310b3a1294395400b800600dc021806d012a0812004c00300120014000800b046213642b482a70316176c03880370b3a) (ReplayFast.packedGroup 0 0x3800500060004019806505ae002411885690412)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2447678 : (runProg 6 (evenMask 217) (s2447678,get4 s2447678 0) p2447678).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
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
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h43 h44 h51 h52 h58 h59 h61 h64 h84 h96 h107 h112 h115 h120 h122 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u88 := (R u120 (R u96 (R u84 Z1207 84) 96) 120)
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2447678 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3696,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u84 Z997 84),Z1727,Z2560⟩,⟨⟨(R u71 Z309 71),Z3880,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u121 Z1246 121),(R u6 Z1923 6),(R Z2776 u56 56)⟩,⟨⟨(R Z526 u107 107),Z3978,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1405,(R (R Z2143 u44 44) u58 58),Z3098⟩,⟨⟨(R u7 Z706 7),Z4104,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1545,Z2361,Z3415⟩⟩,⟨⟨⟨Z35,Z3746,Z35,Z35⟩,Z1035,(R u51 (R u43 Z1760 43) 51),(R Z2592 u122 122)⟩,⟨⟨(R u1 Z377 1),Z3907,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1277,(R u7 Z1967 7),Z2796⟩,⟨⟨Z576,Z4002,Z576,Z576⟩,Z1428,(R (R (R u43 Z2195 43) u44 44) u59 59),Z3211⟩,⟨⟨(R u96 Z771 96),Z4139,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1569 96),Z2396,Z3489⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3801,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1076 6),Z1841,(R u120 (R u84 Z2691 84) 120)⟩,⟨⟨Z433,Z3933,Z433,Z433⟩,(R Z1319 u122 122),Z2005,(R Z2858 u115 115)⟩,⟨⟨Z618,Z4027,Z618,Z618⟩,Z1468,Z2281,Z3318⟩,⟨(R u65 Z828 65),(R (R u96 Z1636 96) u128 128),(R u112 Z2468 112),Z3574⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3854,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1150 71),Z1883,Z2736⟩,⟨⟨Z473,Z3952,Z473,Z473⟩,Z1368,(R u57 (R u43 Z2078 43) 57),(R u121 Z2938 121)⟩,⟨⟨(R u70 Z664 70),Z4066,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1508 96),(R Z2327 u125 125),Z3372⟩,⟨(R u84 Z884 84),Z1687,(R u57 Z2497 57),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3712,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u84 Z1001 84),Z1736,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z313 71),Z3884,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1255 121),(R u70 Z1938 70),(R u120 Z2782 120)⟩,⟨⟨Z533,Z3984,Z533,Z533⟩,(R u84 Z1410 84),Z2161,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R u71 Z721 71),Z4111,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1550,(R u112 Z2366 112),Z3437⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3775,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1043,(R (R Z1798 u107 107) u115 115),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z391,Z3911,Z391,Z391⟩,(R Z1291 u58 58),(R u7 Z1974 7),(R u51 Z2817 51)⟩,⟨⟨Z580,Z4010,Z580,Z580⟩,Z1440,(R u112 Z2262 112),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u112 (R u96 Z781 96) 112),Z4152,(R u112 (R u96 Z781 96) 112),(R u112 (R u96 Z781 96) 112)⟩,Z1573,(R u112 Z2410 112),Z3505⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3810,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u70 Z1093 70),Z1848,Z2704⟩,⟨⟨Z442,Z3937,Z442,Z442⟩,Z1327,(R u112 Z2042 112),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R Z627 u69 69),Z4048,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1478 u125 125),(R Z2297 u61 61),Z3323⟩,⟨Z840,Z1640,(R u112 Z2476 112),Z3579⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3861,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1156 71),Z1890,(R Z2748 u125 125)⟩,⟨⟨Z480,Z3958,Z480,Z480⟩,Z1372,(R u121 Z2096 121),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u70 Z673 70),Z4074,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1512,Z2335,Z3378⟩,⟨Z898,Z1701,(R u57 Z2505 57),Z3627⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1013,Z1744,Z2571⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3897,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u121 Z1261 121),(R u70 Z1946 70),Z2786⟩,⟨⟨(R Z551 u44 44),Z3988,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u96 Z1414 96),(R Z2168 u122 122),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z729 71),Z4118,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1558 u32 32),(R u112 Z2371 112),Z3446⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3782,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1053 u69 69),(R Z1822 u52 52),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u65 Z403 65),Z3917,(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1295 u58 58),(R u71 Z1988 71),(R u51 Z2824 51)⟩,⟨⟨Z599,Z4014,Z599,Z599⟩,(R Z1453 u61 61),(R u112 Z2266 112),Z3256⟩,⟨⟨(R u1 Z802 1),Z4165,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1579,(R u112 Z2418 112),Z3524⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3823,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1105 u88 88),Z1852,Z2713⟩,⟨⟨Z457,Z3941,Z457,Z457⟩,(R Z1344 u59 59),(R u120 (R u112 Z2051 112) 120),(R (R u120 (R Z2910 u88 88) 120) u128 128)⟩,⟨⟨(R u6 Z641 6),Z4054,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1486,Z2304,Z3331⟩,⟨(R Z866 u20 20),(R u1 Z1655 1),(R (R u112 Z2484 112) u128 128),Z3589⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3868,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u57 Z1223 57),(R Z1901 u69 69),Z2753⟩,⟨⟨(R u43 Z493 43),Z3966,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1378,(R u121 Z2109 121),(R (R Z3050 u107 107) u115 115)⟩,⟨⟨(R u70 Z679 70),Z4079,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1518 96),Z2346,Z3385⟩,⟨(R Z919 u20 20),Z1710,(R u121 Z2523 121),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3733,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1027 u5 5),(R u51 Z1749 51),Z2586⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3901,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1271,(R u70 Z1951 70),(R u120 Z2791 120)⟩,⟨⟨Z564,Z3994,Z564,Z564⟩,(R u96 (R u84 Z1418 84) 96),(R u43 Z2188 43),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z739,Z4133,Z739,Z739⟩,(R u96 Z1564 96),Z2382,Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3787,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1063 6),Z1828,Z2687⟩,⟨⟨Z421,Z3925,Z421,Z421⟩,Z1307,(R u71 Z2000 71),(R u120 Z2840 120)⟩,⟨⟨Z610,Z4020,Z610,Z610⟩,Z1460,(R Z2273 u107 107),(R (R Z3260 u125 125) u128 128)⟩,⟨(R u1 Z811 1),(R u96 Z1619 96),(R u112 Z2462 112),Z3568⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3837,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1127 7),(R Z1874 u5 5),(R Z2726 u61 61)⟩,⟨⟨Z466,Z3947,Z466,Z466⟩,(R Z1348 u59 59),(R u57 Z2070 57),(R u57 Z2928 57)⟩,⟨⟨(R u6 Z651 6),Z4061,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1491,Z2320,Z3339⟩,⟨(R u84 Z875 84),(R u65 Z1675 65),Z2488,Z3598⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3876,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u57 Z1231 57),(R u6 Z1915 6),Z2761⟩,⟨⟨Z512,Z3974,Z512,Z512⟩,(R (R Z1400 u20 20) u32 32),Z2126,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z700 7),Z4087,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1523 96),(R u112 Z2357 112),Z3403⟩,⟨(R Z950 u115 115),Z1721,Z2541,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3707,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R u84 Z998 84) u88 88),Z1730,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u71 Z310 71),Z3881,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u121 Z1249 121),(R u6 Z1924 6),(R Z2777 u56 56)⟩,⟨⟨Z527,Z3979,Z527,Z527⟩,(R u96 (R u84 Z1406 84) 96),Z2154,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R u71 Z714 71),Z4106,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1546,Z2362,Z3417⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3749,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1037,(R u51 (R u43 Z1763 43) 51),(R Z2593 u122 122)⟩,⟨⟨(R u1 Z379 1),Z3908,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1280,(R u7 Z1968 7),Z2797⟩,⟨⟨Z577,Z4005,Z577,Z577⟩,Z1430,(R (R u43 Z2196 43) u59 59),Z3231⟩,⟨⟨(R u112 (R u96 Z775 96) 112),Z4148,(R u112 (R u96 Z775 96) 112),(R u112 (R u96 Z775 96) 112)⟩,(R u96 Z1570 96),Z2398,Z3491⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3803,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1077 6),Z1842,(R u120 (R u84 Z2692 84) 120)⟩,⟨⟨Z434,Z3934,Z434,Z434⟩,(R Z1320 u122 122),Z2011,(R u120 Z2888 120)⟩,⟨⟨Z619,Z4029,Z619,Z619⟩,Z1471,Z2283,Z3319⟩,⟨(R u65 Z830 65),(R (R u96 (R Z1637 u88 88) 96) u128 128),(R u112 Z2470 112),Z3575⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3858,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1152 71),Z1884,Z2739⟩,⟨⟨Z474,Z3955,Z474,Z474⟩,Z1369,(R u57 (R u43 Z2080 43) 57),(R u121 Z2942 121)⟩,⟨⟨(R u70 Z667 70),Z4068,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 Z1509 96),(R Z2328 u125 125),Z3373⟩,⟨(R u84 Z886 84),Z1693,(R u57 (R u51 Z2499 51) 57),Z3620⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3713,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R u84 Z1002 84) u88 88),Z1741,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3886,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u121 Z1257 121),(R u70 Z1940 70),(R u120 Z2783 120)⟩,⟨⟨Z535,Z3985,Z535,Z535⟩,Z1411,(R Z2164 u122 122),Z3158⟩,⟨⟨(R u71 Z723 71),Z4112,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1552,(R u112 Z2367 112),Z3441⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3776,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1045,Z1799,(R (R u51 Z2617 51) u52 52)⟩,⟨⟨(R u65 Z396 65),Z3912,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1292 u58 58),(R u7 Z1976 7),(R u51 Z2818 51)⟩,⟨⟨Z583,Z4011,Z583,Z583⟩,(R Z1450 u61 61),Z2263,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u112 (R u96 Z784 96) 112),Z4159,(R u112 (R u96 Z784 96) 112),(R u112 (R u96 Z784 96) 112)⟩,Z1575,(R u112 Z2411 112),Z3517⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3813,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u70 Z1100 70),Z1849,Z2706⟩,⟨⟨Z443,Z3938,Z443,Z443⟩,Z1330,(R u120 (R u112 Z2045 112) 120),(R (R u120 (R Z2907 u88 88) 120) u128 128)⟩,⟨⟨(R Z628 u69 69),Z4049,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1479 u125 125),(R Z2299 u61 61),Z3325⟩,⟨Z845,(R u1 Z1644 1),(R u112 Z2479 112),Z3582⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3862,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1158 u88 88),Z1892,(R Z2750 u125 125)⟩,⟨⟨(R u43 Z481 43),Z3961,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1373,(R u121 Z2098 121),(R u121 Z3026 121)⟩,⟨⟨(R u70 Z674 70),Z4075,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1513,Z2336,Z3380⟩,⟨(R u51 Z911 51),Z1704,(R u57 Z2506 57),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3721,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1019,Z1745,Z2573⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3898,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1263,(R u70 Z1947 70),Z2787⟩,⟨⟨(R Z552 u44 44),Z3991,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u84 Z1415 84),(R Z2169 u122 122),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u71 Z730 71),Z4120,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1561 96),Z2372,Z3456⟩⟩,⟨⟨⟨Z88,Z3783,Z88,Z88⟩,(R Z1054 u69 69),(R (R Z1823 u44 44) u52 52),(R u120 Z2684 120)⟩,⟨⟨(R u65 Z405 65),Z3918,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1296,(R u71 Z1993 71),(R u120 Z2834 120)⟩,⟨⟨(R Z601 u5 5),Z4016,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1454 u61 61),(R u112 Z2267 112),Z3257⟩,⟨⟨(R u1 Z804 1),Z4166,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1586,Z2422,Z3563⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3830,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1122 7),Z1860,(R Z2721 u61 61)⟩,⟨⟨Z459,Z3942,Z459,Z459⟩,(R Z1345 u59 59),(R u120 (R u112 Z2054 112) 120),(R (R u120 (R Z2911 u88 88) 120) u128 128)⟩,⟨⟨(R u6 Z642 6),Z4056,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1487,Z2311,Z3333⟩,⟨(R Z868 u20 20),Z1661,(R (R u112 Z2485 112) u128 128),Z3591⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3873,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 Z1225 57),(R Z1904 u69 69),Z2758⟩,⟨⟨Z495,Z3969,Z495,Z495⟩,Z1379,Z2117,Z3052⟩,⟨⟨Z686,Z4081,Z686,Z686⟩,(R u96 Z1519 96),Z2348,Z3386⟩,⟨(R u84 Z925 84),Z1715,(R u121 Z2531 121),Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1028 u5 5),(R u43 Z1751 43),(R Z2588 u122 122)⟩,⟨⟨Z368,Z3902,Z368,Z368⟩,Z1272,Z1952,(R u120 Z2792 120)⟩,⟨⟨Z569,Z3997,Z569,Z569⟩,(R u96 (R u84 Z1419 84) 96),(R (R (R u43 Z2191 43) u44 44) u59 59),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R (R Z763 u32 32) u48 48),Z4135,(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,(R u96 Z1565 96),(R u43 Z2393 43),Z3477⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3789,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1065 6),Z1836,(R u84 Z2688 84)⟩,⟨⟨Z424,Z3926,Z424,Z424⟩,Z1312,(R u71 Z2002 71),(R u120 Z2841 120)⟩,⟨⟨Z612,Z4021,Z612,Z612⟩,Z1462,Z2276,(R (R Z3261 u125 125) u128 128)⟩,⟨Z814,(R u96 Z1625 96),(R u112 Z2463 112),Z3569⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3839,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1129 7),(R Z1875 u5 5),Z2727⟩,⟨⟨Z468,Z3948,Z468,Z468⟩,Z1349,(R u57 Z2072 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u6 Z653 6),Z4062,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1499,(R Z2323 u125 125),Z3341⟩,⟨Z878,(R u65 Z1676 65),(R u57 (R u51 Z2490 51) 57),Z3602⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3877,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u57 Z1232 57),(R u6 Z1918 6),Z2762⟩,⟨⟨(R Z522 u107 107),Z3975,(R Z522 u107 107),(R Z522 u107 107)⟩,(R u96 Z1402 96),(R (R Z2138 u44 44) u58 58),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u7 Z701 7),Z4088,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1525,(R u112 Z2358 112),Z3408⟩,⟨(R u84 Z981 84),Z1722,Z2547,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3708,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R u84 Z999 84) u88 88),Z1731,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u71 Z311 71),Z3882,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 Z1251 121),(R u6 Z1925 6),(R u120 Z2780 120)⟩,⟨⟨Z529,Z3980,Z529,Z529⟩,(R u96 Z1407 96),Z2156,(R (R Z3100 u122 122) u128 128)⟩,⟨⟨(R u71 Z717 71),Z4108,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1547,Z2363,Z3427⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3756,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1039,Z1773,(R u51 Z2613 51)⟩,⟨⟨(R u1 Z383 1),Z3909,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1283,(R u7 Z1971 7),Z2804⟩,⟨⟨Z578,Z4006,Z578,Z578⟩,Z1434,(R u112 Z2260 112),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u96 Z777 96),Z4150,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1571,(R u43 Z2399 43),Z3495⟩⟩,⟨⟨⟨Z141,Z3805,Z141,Z141⟩,(R u70 Z1089 70),Z1846,(R u84 Z2693 84)⟩,⟨⟨Z437,Z3935,Z437,Z437⟩,(R Z1321 u122 122),(R (R Z2035 u48 48) u56 56),(R u120 Z2891 120)⟩,⟨⟨Z622,Z4030,Z622,Z622⟩,(R Z1476 u125 125),Z2287,Z3320⟩,⟨(R u65 Z832 65),(R (R u96 (R Z1638 u88 88) 96) u128 128),(R u112 Z2472 112),Z3577⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3859,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1153 71),Z1886,Z2745⟩,⟨⟨Z477,Z3956,Z477,Z477⟩,Z1370,(R u57 Z2081 57),(R u121 Z2943 121)⟩,⟨⟨(R u70 Z668 70),Z4070,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1510 96),Z2329,Z3375⟩,⟨Z889,Z1695,(R u57 (R u51 Z2502 51) 57),Z3621⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R u84 Z1003 84) u88 88),Z1742,Z2568⟩,⟨⟨Z315,Z3895,Z315,Z315⟩,(R u121 Z1258 121),(R u70 Z1941 70),Z2784⟩,⟨⟨(R Z549 u44 44),Z3986,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u96 (R u84 Z1412 84) 96),(R Z2166 u122 122),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z726 71),Z4114,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1553,(R u112 Z2368 112),Z3443⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3778,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1048,Z1803,(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R u65 Z399 65),Z3915,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1293 u58 58),(R u7 Z1977 7),(R u51 Z2819 51)⟩,⟨⟨Z590,Z4012,Z590,Z590⟩,(R Z1451 u61 61),Z2264,Z3254⟩,⟨⟨(R u1 Z795 1),Z4160,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1576,(R u112 Z2412 112),Z3519⟩⟩,⟨⟨⟨Z189,Z3816,Z189,Z189⟩,(R u70 Z1102 70),Z1850,Z2707⟩,⟨⟨Z450,Z3939,Z450,Z450⟩,Z1336,(R u112 Z2048 112),(R u120 (R Z2908 u88 88) 120)⟩,⟨⟨Z633,Z4051,Z633,Z633⟩,(R Z1480 u125 125),(R Z2301 u61 61),Z3327⟩,⟨Z854,(R u1 Z1647 1),(R (R u112 Z2482 112) u128 128),Z3583⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3863,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1216,Z1895,(R Z2751 u125 125)⟩,⟨⟨(R u43 Z484 43),Z3962,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1374,(R u121 Z2100 121),(R u121 Z3029 121)⟩,⟨⟨(R u70 Z676 70),Z4076,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1516,Z2337,Z3382⟩,⟨(R u51 Z913 51),Z1705,(R u121 Z2519 121),Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3722,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1022,Z1746,Z2577⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3899,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1269,(R u70 Z1949 70),Z2788⟩,⟨⟨(R Z553 u44 44),Z3992,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u84 Z1416 84),(R u43 Z2183 43),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u71 Z732 71),Z4121,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1562 96),Z2374,Z3469⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3784,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1056 u69 69),(R (R Z1824 u44 44) u52 52),(R u120 Z2685 120)⟩,⟨⟨(R u65 Z411 65),Z3921,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1301,(R u71 Z1994 71),(R u120 Z2835 120)⟩,⟨⟨(R Z602 u5 5),Z4017,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1455,(R u112 Z2268 112),(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u1 Z806 1),Z4167,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1614 96),Z2424,Z3564⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3833,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u7 Z1124 7),Z1866,(R Z2722 u61 61)⟩,⟨⟨Z460,Z3943,Z460,Z460⟩,(R Z1346 u59 59),Z2064,(R u57 Z2926 57)⟩,⟨⟨(R u6 Z648 6),Z4058,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1488,Z2315,Z3335⟩,⟨(R u84 Z872 84),(R u65 Z1670 65),(R (R u112 Z2486 112) u128 128),Z3593⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3874,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u57 Z1226 57),Z1905,Z2759⟩,⟨⟨Z503,Z3970,Z503,Z503⟩,Z1385,Z2122,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z694 7),Z4083,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1520 96),(R Z2351 u48 48),Z3388⟩,⟨(R u84 Z926 84),Z1716,(R u121 Z2532 121),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3737,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1032,(R u51 Z1752 51),(R Z2589 u122 122)⟩,⟨⟨(R u1 Z373 1),Z3903,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1274,Z1958,(R u120 Z2793 120)⟩,⟨⟨Z574,Z3998,Z574,Z574⟩,(R u96 Z1420 96),(R (R (R u43 Z2193 43) u44 44) u59 59),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u96 Z768 96),Z4137,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 Z1566 96),(R u43 Z2394 43),Z3479⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3791,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1067 6),Z1837,(R u84 Z2689 84)⟩,⟨⟨Z425,Z3929,Z425,Z425⟩,(R Z1317 u122 122),(R u71 Z2003 71),Z2846⟩,⟨⟨Z613,Z4023,Z613,Z613⟩,Z1465,Z2277,(R Z3263 u125 125)⟩,⟨(R u65 Z821 65),(R u96 (R Z1634 u88 88) 96),(R u112 Z2465 112),Z3570⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3840,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1130 7),(R Z1876 u5 5),Z2732⟩,⟨⟨Z469,Z3950,Z469,Z469⟩,Z1365,(R u57 Z2074 57),(R u121 Z2936 121)⟩,⟨⟨Z656,Z4063,Z656,Z656⟩,Z1500,(R Z2325 u125 125),Z3351⟩,⟨Z880,(R u65 Z1682 65),(R u57 Z2493 57),Z3606⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3878,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1234 57),(R u6 Z1920 6),Z2770⟩,⟨⟨(R Z524 u107 107),Z3976,(R Z524 u107 107),(R Z524 u107 107)⟩,(R u84 Z1403 84),(R (R Z2140 u44 44) u58 58),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z703 7),Z4089,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1532,(R u112 Z2359 112),Z3412⟩,⟨(R u84 Z986 84),Z1724,Z2548,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3710,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R u84 Z1000 84) u88 88),Z1733,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u71 Z312 71),Z3883,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1252 121),(R u70 Z1935 70),(R u120 Z2781 120)⟩,⟨⟨Z530,Z3983,Z530,Z530⟩,(R u96 Z1408 96),Z2158,(R (R Z3101 u122 122) u128 128)⟩,⟨⟨(R u71 Z720 71),Z4110,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1549,Z2365,Z3432⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3763,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1041,(R (R Z1797 u107 107) u115 115),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R u1 Z386 1),Z3910,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1286,(R u7 Z1973 7),Z2806⟩,⟨⟨Z579,Z4009,Z579,Z579⟩,Z1439,(R u112 Z2261 112),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u112 Z778 112),Z4151,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1572,(R u43 Z2401 43),Z3501⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3806,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u70 Z1091 70),Z1847,Z2700⟩,⟨⟨Z440,Z3936,Z440,Z440⟩,Z1322,(R u120 Z2040 120),(R u120 Z2897 120)⟩,⟨⟨Z625,Z4031,Z625,Z625⟩,(R Z1477 u125 125),Z2289,Z3321⟩,⟨(R u65 Z837 65),(R (R u96 (R Z1639 u88 88) 96) u128 128),(R u112 Z2474 112),Z3578⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3860,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1155 71),Z1889,(R Z2747 u125 125)⟩,⟨⟨(R u43 Z478 43),Z3957,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1371,(R u57 Z2083 57),(R u121 Z2944 121)⟩,⟨⟨(R u70 Z670 70),Z4072,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1511 96),Z2334,Z3376⟩,⟨Z896,Z1696,(R u57 (R u51 Z2503 51) 57),Z3623⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1004,Z1743,Z2570⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3896,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u121 Z1260 121),(R u70 Z1944 70),Z2785⟩,⟨⟨(R Z550 u44 44),Z3987,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u96 Z1413 96),(R Z2167 u122 122),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z727 71),Z4116,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1555 u32 32),(R u112 Z2369 112),Z3445⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3780,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1051 u69 69),(R (R Z1820 u44 44) u52 52),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R u65 Z402 65),Z3916,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1294 u58 58),(R u7 Z1978 7),(R u51 Z2823 51)⟩,⟨⟨Z596,Z4013,Z596,Z596⟩,(R Z1452 u61 61),Z2265,Z3255⟩,⟨⟨(R u1 Z798 1),Z4161,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1578,(R u112 Z2416 112),Z3521⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3817,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1103 70),Z1851,Z2712⟩,⟨⟨Z451,Z3940,Z451,Z451⟩,Z1339,(R u120 Z2049 120),(R (R u120 (R Z2909 u88 88) 120) u128 128)⟩,⟨⟨(R u6 Z638 6),Z4052,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1481,(R Z2302 u61 61),Z3328⟩,⟨Z863,(R u1 Z1653 1),(R u112 Z2483 112),Z3585⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3866,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u57 Z1220 57),(R Z1900 u69 69),(R Z2752 u125 125)⟩,⟨⟨(R u43 Z490 43),Z3965,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1375,(R u121 Z2107 121),(R u121 Z3038 121)⟩,⟨⟨(R u70 Z677 70),Z4078,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1517,Z2339,Z3384⟩,⟨(R u51 Z916 51),Z1707,(R u121 Z2522 121),Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3724,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1025 u5 5),(R u43 Z1748 43),Z2583⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3900,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1270,(R u70 Z1950 70),(R u120 Z2790 120)⟩,⟨⟨Z554,Z3993,Z554,Z554⟩,Z1417,(R u43 Z2185 43),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z735,Z4122,Z735,Z735⟩,(R u96 Z1563 96),Z2380,Z3471⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3786,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1057,(R (R Z1825 u44 44) u52 52),(R u120 (R u84 Z2686 84) 120)⟩,⟨⟨Z417,Z3922,Z417,Z417⟩,Z1303,(R u71 Z1999 71),(R u120 Z2836 120)⟩,⟨⟨(R Z604 u5 5),Z4018,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1457,Z2269,(R (R Z3259 u125 125) u128 128)⟩,⟨(R u1 Z809 1),(R u96 Z1616 96),(R Z2434 u107 107),Z3566⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3835,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1126 7),Z1869,(R Z2725 u61 61)⟩,⟨⟨Z463,Z3944,Z463,Z463⟩,(R Z1347 u59 59),(R u57 (R u43 Z2067 43) 57),(R u57 Z2927 57)⟩,⟨⟨(R u6 Z650 6),Z4060,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1490,Z2317,Z3337⟩,⟨(R u84 Z873 84),(R u65 Z1673 65),(R (R u112 Z2487 112) u128 128),Z3596⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3875,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u57 Z1229 57),(R u6 Z1912 6),Z2760⟩,⟨⟨Z506,Z3973,Z506,Z506⟩,Z1391,Z2124,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z697 7),Z4085,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1522 96),(R u112 Z2356 112),Z3390⟩,⟨(R u84 Z929 84),Z1720,(R Z2537 u115 115),Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3742,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1034,(R u51 (R u43 Z1754 43) 51),(R Z2591 u122 122)⟩,⟨⟨(R u1 Z376 1),Z3904,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1275,(R u7 Z1965 7),(R u120 Z2794 120)⟩,⟨⟨Z575,Z4001,Z575,Z575⟩,(R u84 Z1421 84),(R (R (R u43 Z2194 43) u44 44) u59 59),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u112 Z769 112),Z4138,(R u112 Z769 112),(R u112 Z769 112)⟩,(R u96 Z1567 96),(R u43 Z2395 43),Z3488⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3792,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1074 6),Z1839,(R u120 Z2690 120)⟩,⟨⟨Z431,Z3930,Z431,Z431⟩,(R Z1318 u122 122),(R u71 Z2004 71),Z2847⟩,⟨⟨Z616,Z4025,Z616,Z616⟩,Z1466,Z2280,Z3317⟩,⟨(R u65 Z824 65),(R (R u96 (R Z1635 u88 88) 96) u128 128),(R u112 Z2466 112),Z3572⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3841,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1148 71),Z1880,Z2733⟩,⟨⟨Z472,Z3951,Z472,Z472⟩,Z1366,(R u57 (R u43 Z2076 43) 57),(R u121 Z2937 121)⟩,⟨⟨(R u70 Z661 70),Z4065,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1502 u32 32),(R Z2326 u125 125),Z3352⟩,⟨(R u84 Z882 84),(R u65 Z1684 65),(R u57 Z2496 57),Z3610⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3879,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 Z1235 57),(R u6 Z1921 6),Z2771⟩,⟨⟨(R Z525 u107 107),Z3977,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1404,(R (R Z2141 u44 44) u58 58),Z3086⟩,⟨⟨(R u7 Z704 7),Z4102,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1534,Z2360,Z3413⟩,⟨(R u84 Z992 84),Z1725,Z2551,Z3690⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2447678 ok2447678)
