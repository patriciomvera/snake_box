import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2475905 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 2031623) (lf 548883) (lf 548883)) (lf 102815948431523) (lf 6107553867) (lf 679987)) (node (node (lf 401425) (lf 15436562490) (lf 401425) (lf 401425)) (lf 12550840499) (lf 6107586579) (lf 1157564759124410592)) (node (lf 119307817394325) (lf 68723570860085) (lf 999919527894007962) (lf 3391803)) (node (lf 87045020344130017658339344) (lf 1441187618913386528) (lf 1144036915530023070) (lf 3187075))) (node (node (node (lf 303109) (lf 14227767313) (lf 303109) (lf 303109)) (lf 11879686309) (lf 13758980293) (lf 140754200477912)) (node (node (lf 12013723795) (lf 139652204838996) (lf 12013723795) (lf 12013723795)) (lf 99517816152213) (lf 121510599237781) (lf 3547567)) (node (lf 120409073885339) (lf 103916399665309) (lf 68725718556749) (lf 3342663)) (node (lf 3422871587) (lf 9445602264933327044768) (lf 141302345474257) (lf 1089543))) (node (node (node (lf 6198790635083801870468) (lf 102264782405656) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879702699) (lf 6375989319) (lf 140754468831452)) (node (lf 117110136283283) (lf 136902151184565) (lf 136904298930389) (lf 3326223)) (node (lf 10805813397) (lf 1564735) (lf 139103322218653) (lf 3539287)) (node (lf 99517413499043) (lf 1613893) (lf 131407143297191) (lf 14630469637))) (node (node (node (lf 385041) (lf 2031784) (lf 385041) (lf 385041)) (lf 106114751783085) (lf 6510223439) (lf 140203773386943)) (node (lf 86871620378758) (lf 11584834534455804051482) (lf 12765570287955625000986) (lf 3195179)) (node (lf 10805829783) (lf 106115691405471) (lf 69825498701903) (lf 3391851)) (node (lf 97318121824393) (lf 1035941177349128326) (lf 1040495) (lf 1376263)))) (node (node (node (node (lf 1335429) (lf 17046683655) (lf 1335429) (lf 1335429)) (lf 102266125508770) (lf 120410282221763) (lf 2023603)) (node (node (lf 1450129) (lf 116561118134336) (lf 1450129) (lf 1450129)) (lf 12550824083) (lf 14698569923) (lf 3162371)) (node (lf 6789122479188201341064) (lf 35738221977629) (lf 68725987057755) (lf 3350935)) (node (lf 123705863954585) (lf 106115691389089) (lf 12986944728738600452128) (lf 3416479))) (node (node (node (lf 1351813) (lf 15033171985) (lf 1351813) (lf 1351813)) (lf 15906218149) (lf 14832771277) (lf 140754200232120)) (node (node (lf 7748434236364146507923) (lf 138553095848026) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 846777897163571364) (lf 990910679573217428) (lf 3227913)) (node (lf 120409073868947) (lf 106115557138605) (lf 123709890977997) (lf 3440975)) (node (lf 12013838499) (lf 5033746499) (lf 8302034753247350751392) (lf 1187973))) (node (node (node (lf 9887797121271134814212) (lf 123155503644696) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11745452199) (lf 14027448523) (lf 1153060608667254972)) (node (lf 117110136348821) (lf 106115288604825) (lf 136903762026649) (lf 3408153)) (node (lf 14832345237) (lf 69823350956091) (lf 8265136760400524181660) (lf 3490139)) (node (lf 810742502000967812) (lf 13758931139) (lf 1071983720075411622) (lf 1884165))) (node (node (node (lf 1433745) (lf 105565196386356) (lf 1433745) (lf 1433745)) (lf 864788446912544912) (lf 15101206735) (lf 1153061708313116862)) (node (lf 1261025489527685140) (lf 105015911276699) (lf 122610379350227) (lf 3375413)) (node (lf 12819095707) (lf 140200551866543) (lf 6376087583) (lf 3408241)) (node (lf 828759099802173604) (lf 14564253833) (lf 8523735087) (lf 12482723847)))) (node (node (node (node (lf 1597575) (lf 1376273) (lf 1597575) (lf 1597575)) (lf 3020251173) (lf 119860593516738) (lf 135255098540210)) (node (node (lf 5570207763) (lf 16644571200) (lf 5570207763) (lf 5570207763)) (lf 29140480991253) (lf 51132995625029) (lf 3227907)) (node (lf 7969822190145161576584) (lf 68723570810925) (lf 51133398294557) (lf 3522881)) (node (lf 8264866511433774596240) (lf 106115557105825) (lf 1585320401323032608) (lf 3539325))) (node (node (node (lf 319495) (lf 2031633) (lf 319495) (lf 319495)) (lf 3288719403) (lf 15906611405) (lf 208915598639164)) (node (node (lf 29139004497941) (lf 138553498501216) (lf 29139004497941) (lf 29139004497941)) (lf 846777897163456660) (lf 5570617367) (lf 3260685)) (node (lf 2214830101) (lf 139101174472861) (lf 139103053766869) (lf 3391829)) (node (lf 12013887651) (lf 14161584323) (lf 9445746396616225063072) (lf 1376389))) (node (node (node (lf 1286277) (lf 139648178307096) (lf 1286277) (lf 1286277)) (lf 16040452263) (lf 13893198023) (lf 210015244501054)) (node (lf 7822230220957885309060) (lf 864792845361676440) (lf 16711884953) (lf 3195163)) (node (lf 4228128799) (lf 69823350956079) (lf 9298167940976408625308) (lf 3408225)) (node (lf 96218610196643) (lf 954875284410613892) (lf 24294309962) (lf 16912449541))) (node (node (node (lf 1695879) (lf 15436513332) (lf 1695879) (lf 1695879)) (lf 3959857203) (lf 696403) (lf 141304359002305)) (node (lf 84122774184073) (lf 846779546229620890) (lf 122610245066955) (lf 3506485)) (node (lf 14966841503) (lf 1144019871287689374) (lf 140202833862875) (lf 3359091)) (node (lf 828759099802157192) (lf 972891882010476680) (lf 140203773452463) (lf 14227767303)))) (node (node (node (node (lf 873787397950718084) (lf 12482723857) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879686315) (lf 5436448837) (lf 139654621749478)) (node (node (lf 10403094675) (lf 123159530176596) (lf 10403094675) (lf 10403094675)) (lf 1387141674136010772) (lf 1531270608053633044) (lf 3350935)) (node (lf 50031738740763) (lf 106115557187757) (lf 68725987057749) (lf 3342661)) (node (lf 1335331) (lf 7121298999747529801888) (lf 141302345490641) (lf 3441023))) (node (node (node (lf 1368199) (lf 17046683665) (lf 1368199) (lf 1368199)) (lf 7449468971) (lf 7449747535) (lf 141304224653533)) (node (node (lf 83418980732527781374738436) (lf 17047535742) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 170428463366166) (lf 188021991850006) (lf 3211535)) (node (lf 10805813403) (lf 9298023808194401697964) (lf 123709890928845) (lf 3359063)) (node (lf 3557138469) (lf 15235342531) (lf 565285) (lf 12885426181))) (node (node (node (lf 1679517) (lf 14228455508) (lf 1679517) (lf 1679517)) (lf 4362477615) (lf 16040714439) (lf 141304358953151)) (node (lf 188435) (lf 34638710399019) (lf 51133398278219) (lf 3227941)) (node (lf 6375596059) (lf 8523341883) (lf 53332690034719) (lf 3539297)) (node (lf 783718705347707014) (lf 13893165251) (lf 16913375436) (lf 1187847))) (node (node (node (lf 927837191354318982) (lf 105565599039546) (lf 927837191354318982) (lf 927837191354318982)) (lf 417827) (lf 745555) (lf 141304224751841)) (node (lf 101715094462601) (lf 35738222026797) (lf 999920078253867210) (lf 3424567)) (node (lf 53330676293663) (lf 35738356260897) (lf 140202699612367) (lf 3506547)) (node (lf 3959808043) (lf 118761216049288) (lf 139654017433774) (lf 15033171975))))) (node (node (node (node (node (lf 548899) (lf 2031751) (lf 548899) (lf 548899)) (lf 102816082649251) (lf 6107521091) (lf 24830951474)) (node (node (lf 663569) (lf 16644522042) (lf 663569) (lf 663569)) (lf 12148170915) (lf 14698586323) (lf 1157564759124213952)) (node (lf 101715094446217) (lf 68723570860077) (lf 1810525) (lf 3440955)) (node (lf 87046201075363972919820304) (lf 106115691421881) (lf 1843297) (lf 3219847))) (node (node (node (lf 565253) (lf 14228267092) (lf 565253) (lf 565253)) (lf 12685025453) (lf 14832738507) (lf 140754200477880)) (node (node (lf 14161207443) (lf 123159932829786) (lf 14161207443) (lf 14161207443)) (lf 103916265447589) (lf 121510330671253) (lf 3383707)) (node (lf 102815008776339) (lf 139100906021045) (lf 68725718556701) (lf 3162443)) (node (lf 3422904355) (lf 9445602263833815416992) (lf 141302345474209) (lf 1106053))) (node (node (node (lf 237585) (lf 105563317338136) (lf 237585) (lf 237585)) (lf 11879702695) (lf 7449731143) (lf 140754468831420)) (node (lf 99516339658901) (lf 101716973658265) (lf 123709622493337) (lf 3178773)) (node (lf 12684894365) (lf 4362592315) (lf 139103053717709) (lf 3359067)) (node (lf 99517413531813) (lf 5704818755) (lf 135805189808295) (lf 14630821978))) (node (node (node (lf 647185) (lf 16912810108) (lf 647185) (lf 647185)) (lf 106114751783081) (lf 6510223437) (lf 1153061708850118878)) (node (lf 86871553228934) (lf 11584825526706189451290) (lf 12765570287955624935450) (lf 3244331)) (node (lf 12819112095) (lf 140200686117051) (lf 69825498701855) (lf 3441003)) (node (lf 101716168335497) (lf 14564253893) (lf 909391) (lf 1376391)))) (node (node (node (node (lf 1597573) (lf 17046757502) (lf 1597573) (lf 1597573)) (lf 102266259726498) (lf 120410416439491) (lf 1859795)) (node (node (lf 1712273) (lf 119859653066816) (lf 1712273) (lf 1712273)) (lf 837768498751226002) (lf 14698569875) (lf 3187075)) (node (lf 7969714099905612644488) (lf 68723839311925) (lf 53332555816989) (lf 3375425)) (node (lf 106113677893785) (lf 141300197744825) (lf 1585320401457348640) (lf 3441021))) (node (node (node (lf 1613957) (lf 15033573472) (lf 1613957) (lf 1613957)) (lf 15906349229) (lf 15906513101) (lf 2072701)) (node (node (lf 1220629) (lf 139652607492186) (lf 1220629) (lf 1220629)) (lf 846777897163571348) (lf 972894631594852500) (lf 3178765)) (node (lf 837756402579759250) (lf 106115557138589) (lf 139103322218715) (lf 3178833)) (node (lf 15235063971) (lf 5570617411) (lf 9445746397716005191840) (lf 10200743941))) (node (node (node (lf 1286289) (lf 15436283928) (lf 1286289) (lf 1286289)) (lf 12819226795) (lf 14027448519) (lf 2089087)) (node (lf 6641530511650192507012) (lf 136902151184553) (lf 16711950553) (lf 3424537)) (node (lf 14832607389) (lf 4362592303) (lf 9298167940976811344028) (lf 3342685)) (node (lf 810742502202318980) (lf 14295802051) (lf 1108012517094375590) (lf 1884293))) (node (node (node (lf 1695889) (lf 116560312827956) (lf 1695889) (lf 1695889)) (lf 864788446778294416) (lf 15101206733) (lf 1148553160883421374)) (node (lf 1261021641035644936) (lf 855787295844221098) (lf 122610379350171) (lf 3391797)) (node (lf 14966579355) (lf 140200551866527) (lf 8523604047) (lf 3441009)) (node (lf 792726454291169416) (lf 14564237449) (lf 8523735119) (lf 12483354682)))) (node (node (node (node (lf 1335443) (lf 1376401) (lf 1335443) (lf 1335443)) (lf 4094009387) (lf 1679437) (lf 17114800375)) (node (node (lf 1812127763) (lf 138551351017536) (lf 1812127763) (lf 1812127763)) (lf 1387141674136125476) (lf 51132995624981) (lf 3260675)) (node (lf 7969822190145161560200) (lf 68723570810909) (lf 68725718605901) (lf 3547567)) (node (lf 8265006124671624773776) (lf 141300197728433) (lf 123710025212121) (lf 3359103))) (node (node (node (lf 581639) (lf 2031761) (lf 581639) (lf 581639)) (lf 3288719399) (lf 8707854109071898132676) (lf 208915598639164)) (node (node (lf 46732801155093) (lf 139653010145376) (lf 46732801155093) (lf 46732801155093)) (lf 170428463464486) (lf 188022797254726) (lf 3293453)) (node (lf 6241394717) (lf 139100905971885) (lf 121510733455517) (lf 3424597)) (node (lf 8338730055520019054755) (lf 15235326147) (lf 15504007363) (lf 12080685108))) (node (node (node (lf 1417349) (lf 12080971828) (lf 1417349) (lf 1417349)) (lf 16040583343) (lf 14966972619) (lf 1720444884026638398)) (node (lf 1237015) (lf 1116998273120764072) (lf 1117015867454554264) (lf 3244315)) (node (lf 6375612447) (lf 69823350956063) (lf 1826911) (lf 3440993)) (node (lf 127004935774371) (lf 1630279) (lf 24294309930) (lf 16912523388))) (node (node (node (lf 1433759) (lf 16644472884) (lf 1433759) (lf 1433759)) (lf 3557187619) (lf 6107603027) (lf 141304358969569)) (node (lf 101715094462613) (lf 855786745484361882) (lf 122610245066907) (lf 3522869)) (node (lf 8191210140627843104918) (lf 1144019871287591070) (lf 123710025195679) (lf 3391859)) (node (lf 1400875) (lf 114362498449544) (lf 139654017630414) (lf 14228185172)))) (node (node (node (node (lf 1089541) (lf 12483436602) (lf 1089541) (lf 1089541)) (lf 11611234469) (lf 6241755205) (lf 141303956299993)) (node (node (lf 12013707411) (lf 15436775508) (lf 12013707411) (lf 12013707411)) (lf 103916265447603) (lf 1531274456545656852) (lf 3416479)) (node (lf 50031738707987) (lf 106115557187741) (lf 53332555767837) (lf 3162439)) (node (lf 2617548835) (lf 9445602264933595545776) (lf 123710025113761) (lf 3473791))) (node (node (node (lf 1630343) (lf 17046839422) (lf 1630343) (lf 1630343)) (lf 4228243495) (lf 5302214727) (lf 141304224653501)) (node (node (lf 99516071190675) (lf 16913465468) (lf 99516071190675) (lf 99516071190675)) (lf 1396149972701069334) (lf 188022797156374) (lf 3244303)) (node (lf 10537361557) (lf 9298023808194401697948) (lf 139103322218709) (lf 3408215)) (node (lf 10773132750418740527108) (lf 14161633475) (lf 23891312676) (lf 12885991488))) (node (node (node (lf 1679533) (lf 14631108698) (lf 1679533) (lf 1679533)) (lf 4362477613) (lf 16040845519) (lf 141304358887647)) (node (lf 253975) (lf 33539064487979) (lf 52232909905995) (lf 3211559)) (node (lf 4228112407) (lf 8523341871) (lf 6510338127) (lf 3375461)) (node (lf 1035923583015338118) (lf 15503777987) (lf 16913375404) (lf 1187975))) (node (node (node (lf 1187857) (lf 116560715481146) (lf 1187857) (lf 1187857)) (lf 417811) (lf 680003) (lf 141304224751809)) (node (lf 119309428007063) (lf 68723839311931) (lf 999920078253867162) (lf 3506487)) (node (lf 53328528777241) (lf 1441187619047702576) (lf 140202699612319) (lf 3539315)) (node (lf 3959775267) (lf 1663051) (lf 7449747505) (lf 15033491552))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16912449543) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 95669055742114) (lf 12175256455500821782594) (lf 2023651)) (node (node (lf 1187977) (lf 138550948364346) (lf 1187977) (lf 1187977)) (lf 12148170899) (lf 14295916739) (lf 1157564758855778496)) (node (lf 119309428007061) (lf 68723570860061) (lf 53332555817045) (lf 3522875)) (node (lf 123705863954589) (lf 106115691421857) (lf 53332690051105) (lf 3375485))) (node (node (node (lf 1122437) (lf 14630469649) (lf 1122437) (lf 1122437)) (lf 15906250925) (lf 15906480331) (lf 1153058410315055288)) (node (node (lf 12013756563) (lf 15436824666) (lf 12013756563) (lf 12013756563)) (lf 103916265447573) (lf 990910679573217476) (lf 3178761)) (node (lf 120407194820755) (lf 139100906021037) (lf 105181121531399715726917660) (lf 3342667)) (node (lf 11208532131) (lf 4765294659) (lf 141302345375905) (lf 1187845))) (node (node (node (lf 368657) (lf 116558433779736) (lf 368657) (lf 368657)) (lf 12819243183) (lf 7449862223) (lf 140754468700348)) (node (lf 117108525703317) (lf 136901614280873) (lf 16711885013) (lf 3277077)) (node (lf 14832378013) (lf 35738356244527) (lf 139103053717661) (lf 3391835)) (node (lf 774711505958748292) (lf 5704884293) (lf 1108016365720846534) (lf 15033171973))) (node (node (node (lf 9961593105864873607174) (lf 17047027838) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751766697) (lf 12396644407632502292496) (lf 1153061708850118846)) (node (lf 1253401) (lf 105016045559987) (lf 12765561280206010400794) (lf 3309867)) (node (lf 14966595743) (lf 140200686117039) (lf 6376087631) (lf 3457387)) (node (lf 101716168319113) (lf 13356277897) (lf 909359) (lf 12080021511)))) (node (node (node (node (lf 1204359) (lf 10200743953) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 113263389532354) (lf 1859763)) (node (node (lf 1204243) (lf 123158187999296) (lf 1204243) (lf 1204243)) (lf 1482805) (lf 981901281160872082) (lf 3195139)) (node (lf 7969822190145161576596) (lf 68723839311917) (lf 51133398294605) (lf 3408193)) (node (lf 123708011454617) (lf 106115557171361) (lf 12986944728738600452128) (lf 3473789))) (node (node (node (lf 73735) (lf 1884177) (lf 73735) (lf 73735)) (lf 8707709976289488486564) (lf 14832738501) (lf 25502392412)) (node (node (lf 29138736029715) (lf 15436873824) (lf 29138736029715) (lf 29138736029715)) (lf 828761849185206420) (lf 990909030104334484) (lf 3195149)) (node (lf 981871590655615122) (lf 139101174472885) (lf 123709890977949) (lf 3244369)) (node (lf 11476983971) (lf 13356277955) (lf 9445746397716005126304) (lf 10201636888))) (node (node (node (lf 1417361) (lf 16644243480) (lf 1417361) (lf 1417361)) (lf 16040452267) (lf 14966989007) (lf 210015244632158)) (node (lf 7822122132367603810436) (lf 136902151184537) (lf 15101272217) (lf 3490073)) (node (lf 1302559) (lf 4362592287) (lf 9298167940976811278492) (lf 3318163)) (node (lf 1368103) (lf 117111747289283) (lf 1108016365720617126) (lf 2031621))) (node (node (node (lf 1302663) (lf 119858847760436) (lf 1302663) (lf 1302663)) (lf 1466419) (lf 1008921229322190992) (lf 141304359002361)) (node (lf 1261025489527685128) (lf 855787295844221082) (lf 121510733439131) (lf 3424565)) (node (lf 12819095703) (lf 864796144299262110) (lf 8523603999) (lf 3457393)) (node (lf 828755251310133384) (lf 14564335753) (lf 8523735087) (lf 12885426183)))) (node (node (node (node (lf 1597587) (lf 12080021521) (lf 1597587) (lf 1597587)) (lf 3288703013) (lf 5167996997) (lf 16712130791)) (node (node (lf 3422740499) (lf 139650862661696) (lf 3422740499) (lf 3422740499)) (lf 1387141674136125460) (lf 1531274456545771588) (lf 3293443)) (node (lf 1269787) (lf 95509714830349899919622172) (lf 68725718605853) (lf 3178821)) (node (lf 8265006124671624741008) (lf 141300197728417) (lf 141302345490653) (lf 3383707))) (node (node (node (lf 1122439) (lf 16912449553) (lf 1122439) (lf 1122439)) (lf 3154468903) (lf 5436465223) (lf 208915598639164)) (node (node (lf 46732801187861) (lf 2031846) (lf 46732801187861) (lf 46732801187861)) (lf 170428463464470) (lf 1540282755110715414) (lf 3326221)) (node (lf 4093878293) (lf 139100905971869) (lf 139103053766861) (lf 3490133)) (node (lf 1351717) (lf 13624729795) (lf 15504007331) (lf 12482723845))) (node (node (node (lf 1679493) (lf 12483625018) (lf 1679493) (lf 1679493)) (lf 8781505959783715651750) (lf 16040714443) (lf 1720444884026638398)) (node (lf 2080579607) (lf 1116998273120665752) (lf 1794139) (lf 3277083)) (node (lf 2080595991) (lf 4228341807) (lf 6510338139) (lf 3490145)) (node (lf 127005338443943) (lf 5302181955) (lf 199018987208746) (lf 17046683653))) (node (node (node (lf 1695903) (lf 138550545711156) (lf 1695903) (lf 1695903)) (lf 3557187603) (lf 5704933443) (lf 141304358969537)) (node (lf 119307280507029) (lf 1548349) (lf 122610245001371) (lf 3359031)) (node (lf 1318945) (lf 1144019321196232862) (lf 140202833862863) (lf 3424627)) (node (lf 3020251171) (lf 118760544960648) (lf 139654017630382) (lf 14630469639)))) (node (node (node (node (lf 73733) (lf 12885426193) (lf 73733) (lf 73733)) (lf 12684992683) (lf 12249052440094493458500) (lf 141303956299961)) (node (node (lf 14161191059) (lf 16644735060) (lf 14161191059) (lf 14161191059)) (lf 101716973740181) (lf 121510330785941) (lf 3449251)) (node (lf 10404224882845128286226) (lf 139101174472891) (lf 68725987057741) (lf 3211591)) (node (lf 2885984291) (lf 9445602264933595545760) (lf 141302345490593) (lf 3506559))) (node (node (node (lf 1188959098322862084) (lf 11275534360) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 7449468967) (lf 6375989323) (lf 141304224522429)) (node (node (lf 117108257235091) (lf 17047683198) (lf 117108257235091) (lf 117108257235091)) (lf 106115288703145) (lf 1540282755110715414) (lf 3260687)) (node (lf 12684861595) (lf 9298023808194401632412) (lf 123709890928797) (lf 3424599)) (node (lf 95119098552483) (lf 15235375299) (lf 131407143526599) (lf 14227767301))) (node (node (node (lf 918828892453732484) (lf 15033761888) (lf 918828892453732484) (lf 918828892453732484)) (lf 11215908654132681342992) (lf 8781650092566125297862) (lf 141304358887615)) (node (lf 87421443301523) (lf 34638576050203) (lf 52232909840411) (lf 3227943)) (node (lf 6375858207) (lf 8523341855) (lf 8523620447) (lf 3424613)) (node (lf 97318121824421) (lf 15503843527) (lf 15906472108) (lf 10200743943))) (node (node (node (lf 139273) (lf 119859250413626) (lf 139273) (lf 139273)) (lf 3959840803) (lf 679955) (lf 141304224555201)) (node (lf 88520954912905) (lf 33539064504365) (lf 999920078253801626) (lf 3522871)) (node (lf 53330676293661) (lf 1441187619047702560) (lf 1008928926708908190) (lf 3252619)) (node (lf 10994520702001000833058) (lf 43435877294147) (lf 663601) (lf 1884167))))) (node (node (node (node (node (lf 1204357) (lf 16912539772) (lf 1204357) (lf 1204357)) (lf 102266259734699) (lf 120410416455883) (lf 2023635)) (node (node (lf 1319057) (lf 139650460008506) (lf 1319057) (lf 1319057)) (lf 12550824099) (lf 14295916691) (lf 1157563659344150720)) (node (lf 101715631349897) (lf 35738221977645) (lf 53332555817037) (lf 3277117)) (node (lf 106113677910169) (lf 141300197744829) (lf 1585320401457348688) (lf 3391869))) (node (node (node (lf 1220741) (lf 14630920282) (lf 1220741) (lf 1220741)) (lf 12684992677) (lf 14027432133) (lf 136905708208312)) (node (node (lf 14161240211) (lf 16644784218) (lf 14161240211) (lf 14161240211)) (lf 103915996881045) (lf 8117540287063797563540) (lf 3211529)) (node (lf 120409073901723) (lf 139100906021021) (lf 123709890978005) (lf 3391821)) (node (lf 11476967587) (lf 5033730115) (lf 9445746397716005191888) (lf 1089553))) (node (node (node (lf 630801) (lf 119856968712216) (lf 630801) (lf 630801)) (lf 16040468655) (lf 100949364644900102929465414) (lf 139104060407996)) (node (lf 117110136316053) (lf 136901614280857) (lf 14564368537) (lf 3375385)) (node (lf 12684861589) (lf 35738356244511) (lf 9298167940976811344076) (lf 3440987)) (node (lf 810740302977712260) (lf 11953868503918561476612) (lf 1108016365720846502) (lf 15033475168))) (node (node (node (lf 1302673) (lf 102266661453876) (lf 1302673) (lf 1302673)) (lf 797232803100295312) (lf 14027448525) (lf 1153061708849987774)) (node (lf 18143619768341) (lf 105016045559963) (lf 12765570287405265141786) (lf 3244337)) (node (lf 10671579287) (lf 140200686117023) (lf 8523604059) (lf 3285391)) (node (lf 6789194545579406164104) (lf 14027382921) (lf 8523735119) (lf 12080701492)))) (node (node (node (node (lf 1335431) (lf 10201735192) (lf 1335431) (lf 1335431)) (lf 3288703019) (lf 119860593524939) (lf 1728691)) (node (node (lf 1812111379) (lf 15436611648) (lf 1812111379) (lf 1812111379)) (lf 33538661834789) (lf 1744981) (lf 3219847)) (node (lf 7969822186296669536392) (lf 68723839311901) (lf 68725718605909) (lf 3440961)) (node (lf 7084274890716363292816) (lf 141300197728441) (lf 1585320401457250336) (lf 3506557))) (node (node (node (lf 188423) (lf 1884305) (lf 188423) (lf 188423)) (lf 1433647) (lf 15906480325) (lf 25502392380)) (node (node (lf 46732801122323) (lf 16644833376) (lf 46732801122323) (lf 46732801122323)) (lf 846776247694688404) (lf 990910679573102740) (lf 3244301)) (node (lf 1946378261) (lf 139101174472877) (lf 121510733455565) (lf 3375445)) (node (lf 12013854883) (lf 13624713411) (lf 9445746397715736690848) (lf 1376261))) (node (node (node (lf 1679505) (lf 138548666662936) (lf 1679505) (lf 1679505)) (lf 12819226791) (lf 16040730831) (lf 210015244632126)) (node (lf 7822230220957683957892) (lf 136901614182553) (lf 136904298930329) (lf 3522841)) (node (lf 2214846487) (lf 8523358271) (lf 9298154428528259072156) (lf 3375457)) (node (lf 1324083581831888902) (lf 14295867589) (lf 9076870067985174806694) (lf 2031749))) (node (node (node (lf 1433735) (lf 123157382692916) (lf 1433735) (lf 1433735)) (lf 434227) (lf 1728595) (lf 141304359002337)) (node (lf 1261025489527668744) (lf 855787295844155546) (lf 121510733373595) (lf 3473717)) (node (lf 14966579351) (lf 1144019871287689390) (lf 123710025195727) (lf 3482023)) (node (lf 828759099802173576) (lf 118761216065732) (lf 140203773452495) (lf 12886007872)))) (node (node (node (node (lf 1597603) (lf 12080783412) (lf 1597603) (lf 1597603)) (lf 4094009381) (lf 6241755211) (lf 17114783975)) (node (node (lf 10134659219) (lf 119860995244116) (lf 10134659219) (lf 10134659219)) (lf 1387137825643986964) (lf 1531274456545771540) (lf 3326211)) (node (lf 50031738724379) (lf 106115557187765) (lf 53332555767885) (lf 3227973)) (node (lf 8265006124671490523280) (lf 141300197630113) (lf 123710025179345) (lf 3408255))) (node (node (node (lf 1237127) (lf 16912621692) (lf 1237127) (lf 1237127)) (lf 4228243499) (lf 6376005711) (lf 208915598639164)) (node (node (lf 83417800140907063963435012) (lf 16913318012) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 170427658059798) (lf 188022797254678) (lf 3162383)) (node (lf 6241624093) (lf 7084401006900703232156) (lf 139103053766813) (lf 3539285)) (node (lf 3557072931) (lf 14161600707) (lf 126459072495778) (lf 12483338298))) (node (node (node (lf 1417373) (lf 12886278208) (lf 1417373) (lf 1417373)) (lf 1450033) (lf 14966972615) (lf 1720444884026638398)) (node (lf 204823) (lf 1531963) (lf 52233044189259) (lf 3178785)) (node (lf 4228112411) (lf 4228341791) (lf 69825498701915) (lf 3514795)) (node (lf 127005338427555) (lf 1468216364241534982) (lf 24294015018) (lf 17046741118))) (node (node (node (lf 1695919) (lf 139650057355316) (lf 1695919) (lf 1695919)) (lf 483379) (lf 5704933395) (lf 141304358772929)) (node (lf 119307817394327) (lf 35738222026805) (lf 120410684874907) (lf 3408183)) (node (lf 53328528793625) (lf 1581121) (lf 140202833862815) (lf 3473779)) (node (lf 3959791659) (lf 118761216065672) (lf 131407076245678) (lf 14630838362)))) (node (node (node (node (lf 172037) (lf 12886089792) (lf 172037) (lf 172037)) (lf 15906218155) (lf 14027432139) (lf 141303956054201)) (node (node (lf 10403111059) (lf 138552693194836) (lf 10403111059) (lf 10403111059)) (lf 103915996995733) (lf 121510599237829) (lf 3514795)) (node (lf 10404368998033204142098) (lf 103916399665325) (lf 68725987057693) (lf 3227975)) (node (lf 2886000675) (lf 9445602264933595480224) (lf 141302345474265) (lf 3539327))) (node (node (node (lf 11342651529) (lf 98966247473176) (lf 11342651529) (lf 11342651529)) (lf 7449600047) (lf 7449731147) (lf 139104127525053)) (node (node (lf 99516339626131) (lf 139654889193596) (lf 99516339626131) (lf 99516339626131)) (lf 106115288703129) (lf 15101272277) (lf 3293455)) (node (lf 14832345243) (lf 9298023808193998979228) (lf 139103322218701) (lf 3490135)) (node (lf 99517145063587) (lf 8338874188302428700867) (lf 127008828350631) (lf 14228168788))) (node (node (node (lf 253969) (lf 1884328) (lf 253969) (lf 253969)) (lf 97318524526761) (lf 1712209) (lf 141304358756543)) (node (lf 83573018345606) (lf 11584834534455804051498) (lf 12765570287955625001034) (lf 3309863)) (node (lf 10805829787) (lf 106115691405487) (lf 6510338079) (lf 3359083)) (node (lf 92919941079177) (lf 127007486173379) (lf 1957999) (lf 10201653272))) (node (node (node (lf 270353) (lf 123157785346106) (lf 270353) (lf 270353)) (lf 3959840787) (lf 6107586627) (lf 141303956119745)) (node (lf 101715631349909) (lf 33539064504349) (lf 990912328639266970) (lf 3359035)) (node (lf 53330676293657) (lf 1441187619047604256) (lf 1144037465621381278) (lf 3449251)) (node (lf 102816082665643) (lf 6107537483) (lf 202317522141232) (lf 1884295))))))
set_option maxRecDepth 524288 in
private def p2475905 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19c3ed8a1108e2021c04280ab05492806303882308e2154c04380851402203c50980ab141e0a964f482a50e5e044435180d31411284e043808500ce1f6c508c10b0146038a507c04b0f5202740674a019066280440b8a0d816627a4505c72f01ae1a8c504c739096d278e4f18294940f005c00984e909192806312838300d2019c191836c8e2311c424a468b940e1a2c2a9861309a2203c4e6881301ae1c443118667058a0d0440b826f052e24a415a47118cda1c4441b49e392e61ba2345c4c510461a2c268880f099620ac027804d0bba11c450086a30e5e27a42818519106e278c3204a07899620ac2628823107615743458966940b122c095468b88e2022c04287930f321a8c34e872f0e7a1a2a501c53109f1280639c89ff81ae12da250c4a113fb203c2688832894302ac25088370e2220ca4dfc2c50c451c46265882b0e2218b43c5869d0e6627a44df47118a3226fa250c711094220cc027804d0cda194a4fdc4c5106527e629586448943128438889f7809e0134329c5dd0c851286388804f009a012c32989f70bba191c250854893ef013c026859f13ed194e388804f009a194c29589f78bba191a329c83b0e2203940358069009e013402587a9105620cc33d85dd103e1784323817f0a06128406880cd0026005404e82850132081420682f10a02206c2a9858b12aa194a4fac40d0a0127a623884968e2327a441946a18d421c424f4c0e50112021402587a913d2187c40984c503e20a9c06849e98116021403587db009e012c3d484c501a2033415280150c460f4430a83e107e5278e33689e8929f11c428c894f092d27360da89cd13c527ce268880e93e30d0c4f6c27711d5273641989cd0d361bdc4f6881713df0b1440949ed836a02240428813059e07ac40781cd04de27024f5c2cb1025278e4f1881293d320ec4f3c5e113cb157432649e3811202140f849e186820d641cf831d103527364e6881293bf11ec34449dd84da035c4edc3430569276628c862c92470d3c49149d785060a1400c49d58dea1e5436349d384ee180a4e8c2f5055127360da8089010a20cc0f581f1039a0b141678817101e09bc4e683c113a211c44df49d1901e022c04280d7056e1bec34f873f0972273e1e983f2939b1cc426289391045272e1a789c98566242648486f8938f035c407468d8f061a3246dc8db00c9271630082b693870f4c25c421781ae12e210ac217042a0e024e0c0d7056d26fe2628822937b0d3406d89bb84de0ad249cc0b312711aae35580489373134440789b788e226d60598496935f132c419468b896612641e989ae8d131a2c34449b3861618c24d8c0b3052926be1e083f2935b07dc0fd84e109be045c08d840307fe2362329c3490ca50cee1d7842107a10ce619d8057067126ae24184fa935318c43c286a30f26234248fc331123d269e0eb85c6934b198c333836708b1268e21683d093430cc4322499f8c82190c19788df8a6e237a3afc6350f0a1a8c3af87710ba2136c301499d85920634088499b865a0aaa4ccc3dd0b89265e34d87510b15265601f811093270734159499186b225624c7c03f021d26361a7864e93170b1c3124989858e188a4c3c62d130b24443c2496d8f9a261406b896d0f55261606b87ab059e1eba4c1c55d12fd26063ca875a92ff0d3c328497d92b225ee48584b292f31dfc39e497789a218a24bac8e7096525ce3ca873892db13444b6497189a218924b7c4d10c4d25b631386150f9110e617d862e886f10dc21c49338046007c49946c185020c5c154469980ca1a64360496b8caa0dfc2fd858e92d31a8c3c989678bc219324b2c1290a01258e39887890ea1258609482f292bf0cb4322495d8c62231646286ec92b7231439949598aba19424abc5ef0cc52556488874e92a71bac3644951849e01e24a7c7350c621a7c3c748e191c21e4a4a6c6eb0e1910e621c864c92970b0431246eb8f121baa366c7570d992426484864e92930f3c25249478dea1e5438549458bd6193a368c7830da1250e2f3864c92830c8c176493d927a1bb249fc023003e24e249ec69d0f1618ba49dc4cb0c4924e62388498926f0bec3184935879a1292499c519093524c61658622925f1e243c3492d8cfe1882495c2c10c4524a646a86e8924f0d8c469492189062482492c6a312471e4c32749218a4e13ea379c6a10de5247e197805c923b1a7c39a491b852e246639a89178eae1bc248ac7890e61244e162862692231e543c9490f8a1218c236ec77d0db91bfe35186fe921b1314310490b8e7a24263bf87988e3f1df438f4907865a0e8a482c27106020a4a47cc6130ce6133c31248f3884623ca391c23103f91c5639187810e29116622c88f8920717c422c80789203074c2e548ff8c2a184247ec7850f2a1d7a47dc45511f3094c03c48f78b6a006247ac20305e523ce212864091e307fc17748c991920012477c0ab092d23b609484fa91d7035c15a48e9896e125c473c8e10e71239622d84f891c71a6c375829491c31a8c39748d7800a06e446b48df8a6a017246ec2870512006246dc6b90d1f012434786ac8d131a2400248d9800a235e02486890f021aaa46ac7950de9234e140831705d923461ac864e919f0c2c31748cd87b2232e20583be9193019434687830d71231e35c8064918b1a743c548c3837e0ab2460c0c70955) (q (ReplayFast.packedGroup 6 0x19343cc877f0e7a288c2594793851618423aac73914721d5441d86130c411d5652a853b105628e439c88270aae1e4c40f8755102e27dc312826f13c219443cc877f0df2271a4f0c089010e27824fbc615105d1e4e413855713ee0bd41a7897f0f261e543858629140f0df40bf8a069473295429d882b104e19b441d85570e7211e452c87990efe1cf451c808b010a0fda52cc8270aae259a52ac0fb01161ce4043804b009e15342d788270a0629544194a578c5a1e2c3bf873d0965295641b86731076294e2b38a2a94a3074c2e34a4f869e26ea526c5e10c9d28e61e984b28edb1dbc3b649178cf216ba39ac735122e0a524d7c3490c9d1ce64d7873893f7035c4ff834f120f0a9415a47558112021c1608906891b004c00b848c8d771aec03247398096013c4fd85488d3b11e42aa89fe8d3725542c546598eae1d5231bc04f009618dc51d854c8c6f28ec41b863706c6207c32c834101f6140c3ed804f00961ea4415855109061ce4308826d11ba0a0417488170a020c2c1d786310f0e1e2c34d869d0e1a1bb41be829502fe02ac40784ab099220ca39cc04b009e154424180fb00d6013c51888f7105d18de07d804f009628e4419866d0c2619d433988370cd6207c2a685510c6e183439c82ec8c6f120c28187db0f52184413688dd0502205c18586370f161a743768295052602ac4e68a4b879612aa524c8fd0ba51ce627681290e721842523c20505dd29161ed83be94730134025863d14720a0419f8675106528e651c8a3b8ce620ca51cc63d01f601ac027804b0aa2153424188330c2619ac30887391463005409489f48e7301ac03488f70bed1bd606b80e88d47081417540fb948a03ec4198a3b1472154c281806b00ce1bd42ca865f105615f4275881f106e1a8c39c87510d361e1c49b863110360bd451a4739810e02142c5817f101e13141638a308d47207c41b808b010e021440b830b04de18c43c287870f161a8c34d869d0e721d44376858b052a05fc055880f098a0fdc08583d301a612ea37aca45103e28e4419861301f628ec41b85530a0601ac033862109921304523880f105615f430080d702fe13ac2c5874f0ea21a8c34d86f50f0e0ad449b86310682206c17a830b146a205a523c4c90982203c506882a948b28e441986750c2628ec41b80fb0a06291c1a08363103609dc5248a430c62205c17a82c1148929263c286a30dea271c2628624938f0b344e382b4948f28e441986750112021c4f583a0948b022404383990cbe0e8a521c3010c61290634d8787136528fe34d87870c5928f64b9874e947703ec03580670a6214ec2be4a3981f601ac033857f0a4e160251bc7910de60a4a51ac28105d928ce14382049463031c0894a2f930a18c2516c62d130a1932515c98712cd28a62c58631144f24bc3a84a2584de0a4a511c3d307ed288650a86109303260437a4a1f81660a5a504c34f12fe0acc4eec79913731dfc37c43b78f3a247424a40fb80d6019c07d8a090afd03ee027804b01f615442b8854e81f703ec309883281f70edc2a980fb1066140c4dc866d0c4526e6268882308e2203c4dc881705020b0440d881f13fe0a944ee49b988e2282c4dc42a58e7e1d5c37d40fb854a019c0358a090afa13ac07d83b6943b274c15987730f121bda50dc26f0ee31a8c3b88602942b004c00a85b6932f1cec3c4877281f7184403387db106619b450a88f7094202a431180fb01c11cc64cb8730943312cc4738494942b022c0428a1507720ecc1f94a158116021403587db009e1ea41f083d107e523de3ed87a90b6623da504c593076f20cc0358067009e012c1db85950afe19b42a843b7904602141db808714120444407862508e2154c281806b00ce1824309857f0b0227fc2958739106e1a8c397878513d22804508c2f50c6128261db88230aa6140c0458087010a01ac3ed804b0f5228242ca89ef1422203c08580cf002a188430a83e107ed25d64ba89e8942327bc34f8816941f0d3c15c4a09904611c42a985031056282440b82c70582203c40f8a0d81ae05fc25b87390d461d3c2c54a0990461a7c503c80f11d30b3c409469f88e22832274c17f0b150ede41988230a06154c1db881701a611c4274880f016623a2274c81701a6208c238808b010e021403387db009e1ea4071826f0026005404b809f0142044c166881f09d21bec34f873f097a0f4c1e883f089d301a402682b506820d0c507881a876f021c04280670fb60edc41980e1058e044a1dbc0670fb6025c07142a58116021403580670fb6013c02587a909d2153c2c08549140e19bc2c98a11054a28240458087010a1f6c3d48a15101e042c04e83b6942b208c30784710aa602240438a15073e0bb440f881b142f27fc39f80d7068609dc34f86fb05692856307855300d201341a08a150e7e1a7c37d80d7056a09dc10282f11035285641184710116021402787a909660f4c1f883b107a1280605580b30556205a152c4e9009e012c2a485930a9e019c03585810cde281c41386071046154c2818a01054a203c33285df14261ce4351872f142a26dc40b4a158e761a6c3a284710fb21e9403d8323103626b439d869b0ec2174a509c47113fd2846033804b014e04b2507c20505e50a96411808b010e02143ed87a9054a283c0858a0981460ede00c83b707620fc2152c087010a) (ReplayFast.packedGroup 6 0x1dd640180188ee7202c00c47678fce00623abc7df00311d363ff80188e931f8c00c47458fd600623a1c7f700311c263ed801880df01bc00c406d80da006201dc03b003100e601c8018806b00d400c407180e2006201bc037003101263848048800b1c2400240658e9a0192349c74d0d251abe3b386ae8d2b1d9c34a46918ece1a42053c77d014d1b663be86d88d531df435446e18f061b8235ac77f0d691cfe3c48772883b1e2420e47298f121d12380c7890e011c4e3ca87428e0b1c4c38246cf8e261b3a393c7570e911afe3ab873e8c071dec30146bd8ef2180a35ac7750c051ac63bb8602888f1ca4223441d8e4e1072032c6bf00c91abe35e806480931ad402446978d5e012234ac6b10091001634b80048d271a5400246918d260012053c6910009029605280a69463122c51849a580762692543c2cf12ed2a061678a8692830a044a049038076240a0c0c07f0301060e03f81828173007c05c425d810209720ddc0210375073e01881ce87af00cc1eb43c780460f1a232c08308c924062da8900807b007401e40b7803e02da539c21b151d296e33d8a9093470b0436048dd81122372391c02b13450f8601d83e088db022c23640cb804e032a066c0270199033e01380ce84cf0224133426b811209aa0c7c087031d06560438194808300d40204197810e065a107c20f0e450646043819088b300ec22c40e1806e038206fc03701bd076601c81d881c700dc07140d1804e0342134c08904d1072e01481ca8327021c0c941db8072076a1e8c02b07a1072601481c8838b00a40e241c78052071a510c087144124c62108a5a867700ac19d48fb85720ad40e6860113861732472c1bf0386081246ec21904d11e1e0bf837c8edf052c2a8873d80b60cfa351c89d0d46185444d46a3913a24c4351889c8df327fc42246a38cfe2264351836311420e2c33d889f11361fcc411835f06c201e41a0855d12b21e643cb877f0f121be439e87870c5a140c28488970c4e0f741a087f31046134442280d713fe11bc30082bb039a173447d88e48ecb1dbc3b246a391362ab444e86a3063a227c18b886b07260e3c17a889b0c2a2a02351c6a311390d6e1ad864e8d4719d433f88a11532226441187f311360b2c4f287990efe1cf42ae86150f7e237413182650c4e134442289ff08de1a8c306828114e621aa53ac03f022529ce137861509a221142ae89e501ae1e643bf86f90e7a0adc25d81cd07a6172a46ec61505960e644b788dd144229cc0f888d314e92ab644e8aab8c2a24c2376c77f0dd91d863c48760954f157454d4a9995322a9c44e4aa98c2e1992553c2cb11361ae630a86228d5b184c33245638bd6019435c87830d5a158a54cca990cea227235bc6b700c92a9610f82049547147c550c3130c61158e317862d06260c4428e8048847b08fc11e82b286bb0d742b18650816302c418982948d6701243a686b2953f159c23c84b2953b142444b4a9b84de035c15b82a509751a8e35186109533178445046a38b6a1a8a346c68d00091c5e3be8716952f0bcc54ac07304092a4e30089fe95230c743214a8f834e0722546c03f02112a2e10d8204951306bc0d682ea950f00fc2688110950b14243164a8381ae2112540c26f12de211406b862f0f161dfc37686f905260adc0da81cd03d129fe48589fe91bb29cc306860f11ba189c1ed83eb0b9617141df81d508aa17e253ec9850c5d29ee3c487870c5d29e623585a894ef06d40f84a75850e0bbc10d81c894e70bb41cc8a2182be04e40c8478183e6174a2edc479112d17662ec805b0bb5029e0538a208e371e0438d4a7184ee0d641704a6f80b2015c2ee4a6d890614c432289ab14d713e4115813d11e601721b8c3dd0b950dbe1b8807306dd29a61ae856d8ada1942533c5450a8601722a0c53f0a820172532c55b0b1e10d42594a6380b2016c19b4a61855a0aa40a380cc94bf09dc1a182b28ee71dcc30149518072254252ec027005612aa4a9c9530529274e4018078877713ec27e83bb0819265e4e9899713fd1ade3c086b694b70ebc2064a59898a229a51cc603132e12ca503c027005612b2500c66b0cc60d8c34349f3894220ca4f7c27105251286250882e93af039c4f449238cda184c331473984de23aa399c7a90fb6275a31bc62d12b61252319c77f0e65128625086150c4218542508739106e153c07d85031246208c293882b0c4e27bc31b86751036207c17d86330f0e1e243868a39140d27be41588371076271e2ae8a2a924718542508739106e013c0258503091e154431686730cfe1e1441d881f0f2a178449147398a9e022c042852b0a6220ac411862108e219b441d85e10aba271a250c6150a9e03ec4f9860b0c1a1ce42508a590a62208c34589ef0a9e14c44118087010a18f430f81091402203a52cc04b009e29623aec77f0eb927ce02789f30096296626584c50aa1295639f87570f3a19324f9c54f0a62208c238852b10561854034806b13e619b441d85f90aba17842e2864d07a625ea4f9c6150a9e14c441189ef8c461a2c4f78817016627ca39cc06b009e1ce447b46cb8efe1b2a51cc3410686199c33a881e94470df44a382b493c309bc4d989178f1626e415a46fd8e261bf23aac0a502551ce600a809f13e9153e07d808b010e012c02787390eaa15242a7891710651d563aa8832938f))) (q (q (ReplayFast.packedGroup 6 0x2dae05980ea96bb1b3c3a0423184622d725b0c7850e26137a382c7050f212d7608d886110c62d842658b5c96d3247435e4b5d8aa619e416b8b6916ba159c42d4b6984e217841ac864f0f3226e415a86790aa6159c06b885b107a14ac5b3c18d0b552d861388b6110ae0d2417b86510f321bb45b384cf098220f44d8885896cf2d8442b82f7069209c432887990dda0a540558b65160221625b2c6790a7612a45b1c6070c412d864b3879912f22d8426784c1107a284c42c4b6184e20d644b3879913720ad433c80d7107a0b343128b5f8c2a217a5aec52b0b561904322814316b708ac19b4b598906149c2544b558982189207dc0fb16a92d5e013802b0f7e14ec25740fb810e022c07d85b096ab021c04585ae96a700cc01784b88237046c4294b518a3a18b25a7c51f060a18c25a6c2b501ae20fa5a5c9790c66275c2314ae18c6625e432c89e915c2118a513ca270c59046e08d88648d531aa434b4b4988e222825a3c47309292d1624185310951046e08d885c84630d641188a4c95e324bc37b48c5918a0a52576c47b0965046e2ae811a9567020c559411b82360ff640582318f2e08464978b16823721841fe8863023621642ae867b10ae0bdc1a487e10f5e204413886510f2e1c0439482df04222bc442d421190ae1f843d7881109aa09c417b83490ca21e5c38082df0f3e1a843cc86ed13de107410882308237157424783fd10c2218c33d885706921f843d786510f321e5c3cf86ed0d422cc45a2885b04e20bdc1a4870105c2046c08b82df14120a540cf8aec968b1e7c3508b31107a132413882f706921e5c38082e1022a120c2988b4389fe13ec57d84a496830b3459fc61512dd2cf60698462967711c42594b3988f21ad2576c0b90d862bb43444b3786921942225c44b08d92cd630a878896672bec27f4b2b965613e2596c50b16592cc61a48b2f85ee1e1a596c11709c12cae0b584fe965324c427f4b27827602640654b258e021c32591c13b013204ac210c3af084201d4206494d84e22532181c3030c5d27b61ac89ec95c709dc5714b2185f61e1a58fc817001a00440078766953b146454e4b1d95a610dc2c581818d6e04c40c04155828a044a08fc5090aae290c4c2865081270554049811e9637003c3a44b19801e1dd258bc3010c5d2c563c786590b152c4e2f586b6962311f404984b6961f05442c5456188ee02bc24b4443888612ca21bc561086d0ff61fe8852866314c4320864509060cc45354b078a062c1a586c55d08c50ff61fe885c96172bd44da847588ea11dc34643fd87fa21924a6c2f712992c2639a89e895e71cfc39d43fd87fa218224dc49b15e60f143554b0785ea191221bc4370b0d268629b89a0960b0b344bb4b0389a22b6a57fc4750d690ff62ae83fc929b02cc3c3894d05290ff62f083fc84630d24118865088c711c425b441d85ee05e41be43fd8c9a1e644dc827106b20ad442f8adb09a2035c41e42318f321bb457f87970e0209c41a482f704620b8416f89ef052a023c0ce811f0da61b5405386950786145c1fe846308392c0623886b495ff09c417f8abb816a0a52118c79f0d421e5c38087990dda09c41a482f705c20b7c14a837b011e047c1188aba95fb05941cf48dd8022003401c43318662247c479842f09fe23742564a6b8c8a190453584fa95f7114c4984a6d8a621914320822b0906281c5368af9028e017447984ff11bb026446e4af9890614c426284a895ef17844684af58a36145c347491b8166246c4da4af388ea11dc3444af188e614144d644818902029a577c82d0ffa236a576c47f0e7d2bae22f858695d31c0c3a389ad05bd2b9e350879e95cb0b343144ae386b20ad253fca7f10152b86073858a95bf1a443624add95ae202a56dc6150c412b664ff885095af1e6413b86b495ab046c46c4acf89922b3a569c08300fe163a568c72915921382413c827002200340078742959f0b343124acd958e1e5a565c6130ccd2b2625b81550e7e047413980a70da51c8647983bf085e10b43204005806610ec1eb80050e412b1e138873e958b145c1e28494958715544364ac19132155444b4abf88e21cfa55ec6b50f31060636b818095771b444634ab9957215742b388a2957322cc2aa88aa956f09dc1594ab5889a115c1fb4ab388c6118446d4ab181920cac1554aaf81ae12ea556c16b02592a660b281909523093412881b2951f115c22983be94e705bc070458d82fe1632480c45707c123760b5812a90170d64328480780e615fa401c029004e0ab23ffc2830c211fee038806d0afd1fde1e783f08fe705bc07147ef8b6617120d5c2830c2206ac15447eb85560ac414181c48fcf001c004828a8fc7035c42347df8956052425247db850a121c30847d38e8614243bb47a380260a143d147cb8052009c15847c3807600e42e744b189620ada3d1c0c10f2b0ab4155822703891e26262862680331efc00c477b8f761dea3bcc7d30ef11dde3e387768eeb1f3c3ba47738fae1dca3b3c7b30ecd1d5e3d687568e9b1f2c3a647498f621d223a2c7b70e891d0e3e187428f07185448040798f5201e2384c7a90e1100d601280348eff00a4539477d84822372020c025008100f603e802d007901e63d180788023004403c400f801e01e2006c00d00f100663f980188ef71fbc00c4779900e00623bbc7fb0031) (ReplayFast.packedGroup 6 0x9c014832d055d2f1e16082ac978301e400485ef0016001c3a647b18f620b2c0f64bbf862e0baa5dec4790e852ede1a0841d8aa619aa09bc347083904d60058009000e140c295874308e6125a099c671134904c609a837d026604c44f44135826e04d44f44bb38aaa161a5d8c1d504c6095258ec5710ccd29762aa84b6940f002c00480070a061464503801892e30d3c159428b80160024003828b0ee9241e0b582ee82c3001c01380250226043c0b080e28fcf035c48347cb8cfe252a14dc2cf0c4903ae5ae80ea85170024003800b05361d9c14589710f7e1f2c3ab80b30fce1de41368a5d127b24f414a4a5d800e002400587e70ef20a6c3b3828b0c120c2c3bd8a238cfe0b923e5c009000e002c49d828b099e001c01380250226043c0c480e285371f9c1458027004a0a6c3d684cf14460b1c5b9429b85020a2c4b887bf000e002400587e700a6014414d867f067a1f2c4f1c2c50e9125c630784c114b90a6e13680d705021edc14d82c10f760d0c15a86fd08e2180a14dc29b051524ee1678748900711c405989e313fd1f9e14586790c120b9626586208537182449d428b8c12183c028802b004e00940058009000e1f1c4b88503177e1de458e828b05361894255867b0c7a1efc3dd87cb0ece0b943d686538226043c0b081928537001c004800b177e1de426287c70016002400387bf163a13443f3875685170a6c3eb80070012002c5df877912e2183c5de828a88970fd422583f885cb05fc39889b685171f1c3df8471163a140c0058009000e0b943ab8653051609b416089fb0f751f9e238826d0e7e1cec4ff46538016002400382810d3e1d9a172c7bf04da0b345db429b8f8e001c004800b177e1de458e89710a060144013802505ca0a6c14087670fe6194c3f387bf0d3e1eb41668bb111f11f9e3078bbc8ca70a6c4b880070012002c5df877905ca1fcc33687c7163a182431284c50012001c00582810ece140c3048051004e009402a87bf0a921a7c2bc857b09d61eb403c810906d2064c332831d049a0bba14dc0070012002c5df877912e20b94307805100aa0a6c2bd8bc08537002c003800912e22efc3bc82e50cda1824329866508b61f1c58e857d0f6e19b413680530016002400387e70536200c5d987570f760d0c3d4465392e2001c004800b177e1de4172866d0f8e2c741368053068205c4329857d0fce200c3d487568ca7183c02880550af22f02172c66d00a60154172829b0ca52f065de854885cb1824336866700a601541728652963b1824307800b0012001c2a9855d0aaa1f5c3a1866d1246199c58e825317820dac174807908aa14025e0c6090cda199c5e08923178b094c1b68bc380ea17da5e0c3630fce0a6c5d94bbf92e2183c02880550c5615445dec4c514b92eee1b186750ccd2c76304860f001601542a9855d0fae198c33385ef0be2103403c81690a01288e029805105020b1c19e87ca91b30f141e188d892e31f1c00380090016288c3bc89710f76183c50387bf0a3211c41368bb90016002400389370e8a0a044d9876692e3183c50387bf000e00240058a230ef21f1c28c87a106ee25c433a87d70c5a157428c84710f161e143c7863312f2244432c89e913fe29a44f285e9163925c63078a070f7e001c004800b14461de43e3851908e209b44b882f50c622ee63b8878492e314643048027004a002c004800717661d9c14589710fae0d8c33386650aa61fcc22d869f0f5a0b34084839b030e091c03c4bb385821f2a4b8c55d0a321a7c3d68609059a25c2511ca230cf62ecc3224a2394461f5c3e3860f140e1efc1368bb78f7611c455e8982976b114c27f4a238cda19143e3860f140e1efc238860900a2002c004800717661eec5db829b05ca199c3f98bb114461d5c06b817f13fe2ed43a04a23804e009447cc4d102150a6e5d9860900a2002c00480070fce0a6c47c8a230ead2ede336864517661824307800b0012001c2a985551246199c3a182e504a613ec0b4836c976b09b40058009000e1b3c37e80e9056a02cc1a187b305021d125d9c009000e0cb418e828a8f531ea40058009000e035c15a86fb0d7e27fc2318479003229b43a14a238fce1f2c19687bb0f6e0d0c17a86090cda189413684cb0f8e05fc06b8a2291f319b40138025000e23e45d987f302122ec60b2819290070b1c5d883350a6a128402e88030c1225c25d9c9230cce094c1b6816d02c604225d8c7cb0c8a128446f4baf818e0aaa5d6c333066a01725d5c72f0e6e235436782b506f203a25d4c325064e299c02e8ba7885e19025d2ca6d0a6219143208325064e10bc02e4ba388e614144da4ba1815612a25cfc3ad07c12e7659c88aa9737156c5574b998e7e1bda5cbc2b511c7238c37b4b95912a0d0c4434b938c120bb4179821d067d2e46176821d05e52e3e30a88b8971b1e2c4674b8b846a067c0fe4b89946a0bc41258aa4922f0d3c1378917119d2e1e15a8b79069a1ada5b2c53b0c8219141158b6500ba10ac2d385b1071a2e160b2818e96cb051c5b24b83882a0f1a5c0c82b001e00343bb48d7836e235a5bfc3110c5d2df6139873e96f700cc3478b7a92330c0428782951232125a5bdc44102ba231a5bcc2b504760ada5bbc03f07e92dd60078011006d2dce0c6811296e3009c01584ae96df11cc2704b6d88f61cfa492c9250f09)) (q (ReplayFast.packedGroup 6 0x237a02ec00700b90a66059817f052e0a640778b0b0d4e00f247dc14b027e0bba46bc007007200ec304860d0b961d323f9c5670c991f5e09e812a8f8f1f1c33d87748f8f1f1c196895f0c8608943e7c4310bb91f1e1968645000e0cb43e783a30f8e01b432184310bba08a415482b10c121f5c080894b0ee91f5e0c8853b01991f1e19687c70f9e0e8a3e3c32d0f8d1f3e16087748f8f051432247bf828a06423ddc13f02591ede15582af058a07123d9c66f0c8111061e283c311ad054e25c8441096d035606a84b702a603a214bc1b704e60a5a3d6c4cb15b51ea6186862e8f4f159c4b347a18cf20b9214cc30703720a623a4c4790aaa12ca39ac4790e691d0e22f83f28e6b159c25b470782fe03a236ec5670ca111de23c8a5c85171464388423b8cf6188a119c4710971068622a840c804f08ec01340298342066c149402784660dea00dc2a50971002e13d84770e7d00264dc897911f5001e00d87b30516009c0058009000e00a43e789e305591b263cc898282c30da4175401b80160024003801b0f5a1b240b0893b0f9d1b2600d87ad09a21ea22d5c51914850d76520870c826b1b740e7411f84a60dca049c5e10cad01e6185837a80a70c2455d402b84de2afa012c3c3014d006e0058009000e1dd413780250f76002c004800700561f1c00d877900aa014c00c4055861602cc28c807880a7006c015805480a30934179401b804a1eec01587c704de0a2c02980510016002400380d7003600645e0874308f215544fd84b70fae1d04309866d0dfa0ad41a083430cce19943a2845b155a2a5c2be401b81ae00943dd817f04de1e9c00d80b308e203a436486c7122a1bac46a8973136e0a5415a8b7908c612e428b851b060e2dea015c26f01ae00ac33c835d0166024c401849b052a154c28186f10d9a132c07481750b55024e015835d0166035c13780250f76024c5d581348057132c01287bb000e002400587790616014c028828d067e035c137828b0056009c08f8503093600642558b590c0e27841a08343069e1d143eb82ed0ce62ab4333449b81661cd44db411f804a1eec18580d704de00ac01384af0f7e02cc40182950aa61ba437888d50d9a0ad4074834f02ea1f5c33985aa8127002c004800705ea0c2c3bc86790c8901e614a86ed0f1626ca012c00b0012001c01480790fae024c3e789a30ece00943bc831d0cf61914281849b06ba27e408f87430eae153623989b70ace282a24dc093000e002400580250ef20c743e7867b0c8a140c01489a30ece01e43eb87c70a9a281c24d87568a9b1f1c18e867b0c8a140c0048007001600a44d187670fe6126e2ae826f0516002c004800701ae126c00c8bc10e8611e425b873b0e821bf415a87290e0d0096004800700161f3c01280190c561d2402ac4c500a200ac013805509562dc4241854c8e9300ac01384c10cfe2d8c255449b8aba1a7a012c7cf004a1eda08fc4cf023d00960048007001600a404987cf13461d9c3a480b304de1e9c3d08025003600a416581ed039a24f4189831113820a5c0db8bc90c5a1e2c319849b092d2f2628c87c70cfe132c31449c193821ba25e3c5e10ba5270646a89c0978300ac0138b738a622d5e24184ac8f63155c328870789c20d0408a82ec862b0c5434a87068127024c3d4c00b0012001c3ba4093800e002400580930ef201e43eb867b0f621f1c3d487b78f5a134450347a98f6e0d6413b855d0f51281e0138025000e0b34089810f030e038a3f9c4d10f591ec6004800700162f243b3867b0f6e0d6413b835d0f62281c26787f30eae1d0c06b80b313f20ad417a88e2940f0024003800b023e1d5c4d4c73f0dee23aa3f9c7b706b209dc0058009000e133c3ab85670f51047e166811e8f6311c41aec00b0012001c00c84c116ad024e3db807901260d743d887b28fa71484316435d80160024003877506021f5c1ac827700160024003835d0982133c3df87570da3035c0598b9686bb19fc14687d70c520b2c118411f804e00945b9409380f21f5c3db835904ee1e9c3d0800b0012001c3e387b10ece047c18087430fa6290c4d4878b0f0a1bb44dc89110dfe0d744a282e105be08e446386d1052a0ad409780928fa7002c00480070a32281c24180188f63002c0048007178e1dd203cc28b004e002c004800700522f043f987790f620d041b1836506ce01e43e987b3159f0ab41c182ae8fa7001c00580090af21d0c23c85750fa61edc2a9830104ee1e9c3d0801b0d6a2ba2202c3a708091ec6003800900161ec43ba86130cea199238fc71f07ad1fce3d88bc1000e1fcc00580090eea0024003800b17921d9c13786710aa6014402a86130cca0d041b1836506ce01e42bc85750f521eb45678bcd0a920e143224bc18f620024003800b17962f043314bcf871216aa48cc47912312f06004800700162f3a587c55f161d2ef646a82b68f63002c004800717822ef43d8877497a3131c08547b186ce002c00480070c2619d4333855302de05945e6875713fe1d0437e80d7004a002c004800700522f1c3b3826f056e07343d84bcd804e00941668108923302cc48c4bc78516009c0148bc6977b002c004800717820d9c5de8bcd0cce2f3e33a8774978701cc5e14bbd80160024003857b17792f065e085f10016001c004874c979b002c00480071797184c3ba4bc98516) (ReplayFast.packedGroup 6 0x23de12888238096208a401ca9d0c5917d65a988f68463192c11845f384de200a2e6c04b027601722e4c5cd0b91152e2f980770be9151e2a380590a9523de5888ac8888311e4568402180421102118c28d046123a6138891891c71f2457740058752001246ec3a7170520ee3098b8e906f012c007800d00221d32419c4570b891dee025800f001a00443bd482f93321f0e025800d0022003c3e1482b80962542411c00f11b9207e367873690370c74322452181ae05fc2ae85211619205e1858a249027004c065480f8f1618b23ecc78b15c21e3a3adc48d0c211cce180893c8d17031c16182ac8963185c3084437835e076203dc4b113fd012e409883300f620ec21b86130096203c253c2cf0c4d10de02589fc883b069c0e243b1840a2e920c0c3230c8d022e26384a88113131c25340858586131c0638a7480d30d0420e858a80cf0d8c332404b809620ba027c9b911d50136338895e809720cc0c0806700f620ec399868b102e185c136804b009a1704044404d809a022c0428069009e1d6c2e5404b80ce01340458085009e012c1f983d1076223fa0c0c07b10761a2c40b81810c2e022c04284371226012c4e683f301ae0f0415b89810b7510de399806701160214034804f01ae10dc2e0875b83b20fcc00b83d08e67019c3458817030201ec41d8617009a022c042804f0b8a0f6c1e883f90096185c02685c507b61ccc2e3882308e2039403481d901ae004c0d289c3123e1d0430f86fd0cca0d0415c404b80f620ec033882308e21a2c40b804b1056185c162862301ae19b44e188370e761c2628c8a3e8d17019c41180b31066022c042804f0d161c241fc406780ce20ca035c26f056d019e409807b1076185c26286210cea207c3368837166a0604034806700d60b1458f80d7119e09bc3c589b9056d060606b81cd030209bc40b88330113204c044808511ed06060e68181086f208c026807b1076185c2e5847107a62bcc25c4181830206d4044808517b50606026807b107627cc30b804b1056022c042806900ce01ac0278833098a18841fc83f70b8e196c1e083cb07a610342dd875b12e611dc5058bd480f701ec4194087802a032a03dc82f00f6208c043881f13d62cd203dc087009620ac3ec807b103620dc28c862d0f161e143c78633122219642ae895913ca27a42c58437161e08fc5a58180903720bc043881f0cf62aac40947a5945e193a384c3f7075a0f42364c55d08e2146452b4087810e204a2a7c30b146e233a291c55712fd021e04389f71065021e04388328a430d3c3a089790d421d4c3cc896a810f021c411804b105615742388521101e27fc4bc86c88a430b3c2688bc0810f0d3c025882b01160214034806700d613144898b1f07ee189c13783d3059e203c2ae88eb054a2aba025c08b010e2f9c41b804b104614845f184bf0b52154c41986730cfe20ec40f882f0c2a25fc3cb892f1026233c48988168a43012c41185270a9d056e0ad84b682270c3c07dc5230c61012e41980fb091e133c02582c71781012e4748087010a012c0898111012e033a250c25914b903ee41980fb08e2203c5f38837091e01340348067009601ac25085230a1e148441388330ce619fc41d881f06e6238c40b87a505ea0bec40d828105da0bac09480cd055e0aac0d3861d0e12122430847a594f60d3c06b86f70e1a1cec15c837b13fe12e40a9802704b61e92471c0b3061609bc4718be49433132c31347a580f61f643d286ab170e09e435986df16f6073c15c44458bd20d6a221c445088523b624588ec8943128451d883a894311c40458085106612842658baf07f20fdc1e083d314312f9e5f1867910652f961a788ea97c720cc07dc4cb01f52f861568097123d2f7e3378644820b04a417840d1820a03425eec30b05290136026883297b3146431b45bf8a1e18b2026c04d01160224042804f105e204c26884c5101e208c5eb83f30d1616fc05981ef058a205a47bc2c503dd0136250860b01160224042804d17b2208c254882f0b6a23dc06083f7039216fc5edc1eb10252f66027848f17ae022c04283f897af0ecc1e84bd589f2209a5e9c12909fd2f3623c8abd0db92f2e54481d89793120c3084bc1810e02140338bac976b0c2c49e45cd8c0a17325d7c08b010e154c2ae85a910552eb60888113012e038a5d5c0c709512ea61fb8b9f07f119561a78654974b0c8c14082ea896318042584b7585020aa45b8c31f0642017210ec60905da0bcc0a5821d00b91abe16282c700811206218814b00b911fe23f8480887f0a045d741578e52137c5b78651087e055c047812f047e1abc35d86d5014e047413e873e96cb0f6c2e54b6386ce199a585c6710be20d943324aed8cea2aaa55fc3db00752aee06080c902592ab62418bb51355258e05a8a6b12c627a23abc80f001e00440068756952f09bc51c42b384de0aca535c17d0a36162a533c14701952986156809d123d297612d88da94830e945764a0b80d2019c035846f090612cc2aa8826800f001c5d24a07800e2ea24fdc0071759278e0038b7493c3001c5b249c1800e29aa4cfc007133d237600388dc8663001c198406f800e01ba3fdc0070ff501b6003806c806f001c01b4071800e01c201cc007007100ee003803a8f87001c3e1493b800e299a2a0c0070a81247e0038a6091bf001c48f46a7800e)))) (q (q (ReplayFast.packedGroup 6 0x184c3398b1c99cf18c464a8867136621e2672cc9519aa219a5decbbd0e5d338e59b888e999731446654ce1910a21fc28c887a99bb05bc66e4c4b989622f266fc887117e10e444a4cdd82ce13f266dc57309fa057c2d64cd984c208b2171c47b05c5335e4ff884a92732264437893910913356185887885c70b84171834306aa0d5c0fd87b90fda2322669c27714711b6636c887a99a3183c5488c6e95a72b4c41446d9860221aa0ddc6d90375025e04b8036999f0d0c4444cc38ae6330a666c5191159332e40588809993227c43a8939109d331e0de81b2998b2f4408782c90325330e27e85a902be04aa660c66b197613e265fc1c3055132f658b886e997711544984cb98ae615bc0074cb7869e21e265ac30105c532ce27c8caf09fd2b461378ad099632ab45a28caf82d6318a656c78d0c5d08261048254995714c43914ca9801a04aa653c5270e4528de51b886e994b0b04155445d8ade11724b2c96500e1071e14081c69947092c122822c992305c464841c7850e071a646c2811919328645988a110ee22543988850993f14b402e4c9d88e2227a64dc14902960aba64cc0d7108116be129866287130e241c585ae992f21ec450823110d52b3e1428ace992b0c0417d886899270ca41554c9180ea05a44988500991f04fc0b4812a991b2dc41574c8b91da0ebc27c4453801a114c5e9c48b17a5322644188bb162e21ca643c38704593216429823111011f0e2fc87c2979f0e2c5e74c3b910621cc1388c3a99072da43884c81910621cc13882e098ff317c4ff884098fb01dc1b643af92620ebc0384c7b890613f463184a898f310e44484c7785860aaa63ac9b9137531ce2bc84f918e31224245807098c702646314c4d913a22ec2388c4c98df1224245806e98db016402d833c98d70a1c1278c69840606ca633c36906d6003a632c17102d213f2631c13b0255318630b85cf035e1842067c10f022205040674c5f88e221ea62ec07700ea0dca62dc2c51841316616282a898af259c3cb876118ab17842e84c53917e15744584c518aba22b2627c5b511fd313644e8bd9115d312e2ae88ae98930aa415782c30199311e39c884c988b18b444485191119255e30b895697db2dc45f64c4382ce027c0714c41916e143c4524773801e1dca03dc73b0dee01ea556c483155a2ca220fc3c907e6107c1df4baf837e2eba56ac1c30561045e08b8ad4987f093c0ec4c3d86760fca61dc301162e1c1638282e08fbf0f2c25240cb89561f7c06541e784c6079a608c5ef182130e6185837c8ee7003400887728db31b6434b41438286063a61bc6b7186b1a9401e4c3382920332618c1ef03da08841344c2f8b6a16cc01b4c2d925e2a12615c22104cd30a62618bf70951309e2f785f113c50c5634f80d7143e17cc28c851b0a2e1c1c0dc8314946711c451c48fb886219ec47d839f07360514166805d043e0bbc1758a2102be0a24295812c91f710c4112805d027e23ec176824114650e76165839b073a09940a2805c962717b458944e58a1e1392194c32b065201725efc53b17bd2e162d88b850b4d309632186410a8627ea3e7c32d0c120aa4321895f04521f3a611c615047530860df82a885b71e643cb87610d6a0b6c2e94c1f8a761eca60ec60f03820ccc1574c1b8be2199260cc2f102d204b260bc60f01920aba18dc31b0632017260ac327064a017246dc3ff11b52926524862e98271e5c3808a70890322bc28288a68097012c24046af80961aba10ec04b04392dd60258b748267012c09940078096001a503c04b140d27ee02589fa93c3012c4f049c180962702536c04b14d9267e025899e8663012c198400f8096003a006c04b0019004602580109277012c49d4541809615024d2c04b1349237e02588de8d4f012c35349038096240a020c04b00811166025845880bb012c02e47bb85e20bac0b487ba98230f742e44c0f91521b7445f4c0d8096208c0068011001e00ec2e4423984b208e42ff4c0b809614cc297805c9813183c2428487055a06fc01b41c9844e0722603c5b50b661dd2602c04b13f6190c601c229055d2c6602580111631274e02585790af6274a5b8c04b16e13006115822905612ffe02583f307de13440204b1b8096004458d4bfd827e28ea5fdc6090c1a172c3f78bf984a207625fbc04b0a7214f402e47458096003c00680110e892fd630a862697e7005c1024bf18c2a171a5f7c5f10cd528ee0b38a3a97db0484178497d88e225f256fcadf016d2fae186825b06f52fa601f84d297cf0b3c53a4be38f2e234215dc35904ee0aea5edc0dd00d92f56316898512fd2f064d7898508712ebe0e981ec97070d6432bc73f0f2e195a5bdc5e110ed2c3e13b8bb895df0eb43914ae184ee2972568c27710cd2b2628c847114bb2ee43164a578a0213e409f812a947f015c2a84a3b813e04aa51bc869107e219c517c3431641278e025800d13c5282e54e88990a1e228a1f3c3e507ce10ca4fec25703d127de211840c93e727ac28084f9027e10a42a849eb8892107c236498f8676140427c813f085a1542398c17f0e6226d2383c0b30e0d06560c981950282263a4f2c9ff109d273612985f681d309bc06b80b302fe23ac4ea80e88ef3012c0078011001a1de24e1c3e113330fd41fb842707a1260612281ee92d70f041fa4951807e07c248cc03f03dd) (q (ReplayFast.packedGroup 6 0x1ad22d5cbb90b5537364bc8cd69b771344313860709f227ac6dd4dcb911227c44224b9984ee2e644f84daf884a177202ac055110222e42f088d10f322e5c44d4c8f88a20fda5e2c8a1110e1f54404883910a221dc44a83451165126e24d8876934b2264444886b108a0e0e59789470e71015602a86130cda188c5658923178a27345e1899f05960b344d28383089e11546c680410c8a0fcc6d78c8f19562f9e244850096630a546b486e8961327745714af5872607c24efc47d13bd2996521895b136d1496664841b0a4924264848738929b13445f34347899e0b3c314434585ee09c4238817f016625344d88b09068e0d1437486f10dd625cc32c870d14ca0e04463825b15e92b9e44c8889114221ac422834916622b9c4ac4dc9851624e26e3cab30b21371663e866a994f0d0c4214bcf999e226444488451642251c4f8405580aa22da172c6130ce60b9202ac055179e3712572c67f099e2b925e7c67f09962f3c3148c8591720b041658c84979f19fc2658629059a0b2c0208613163a26945b18365179e0e241fa84690022329a6e2c8811136223c587c471161e10e2665c5a119960fe26e1c60709f213ec19d8c43099600fc54085a507f1370617d862f1b7f1e2c4dc89f09b7b184c33986209b770cec1f783b508a20f826d9c3d308be0fba665c3f7075a329a02ac05519963646165885e9997332c02a8d5f8c2619d43114055916e01546c882c71102357c4564d91915a332c309862709a222046afc88f1b22212c3c886a1145d015602a8d5f059e217a6afc881113622b444788711b66212a02ac055113222346af886f08e236e202acccb0c26220444d888f10e209c402a896f109518d643c8c950c69332e45b8d910f0a244466588b88e6709c43994db98d6a2e326d8c2770e7e1bdc5f24b37912a36c443b4acd959a2cda6cbcdb705560ab46368d9695af2b5c59b4db7813204ec0664db584da180447782aa9b6709c402a4db180aa21426d7c0a5002a122c0d085009b5b14d435389fb0452190a6d5c99f0cf60b044d0832d12be1f3c3538989013708a460082a9013603326c5cd8b109d126e450849b10a127d6036807100de27d25e2c613178934666a68285018234646054bc595962f143314da9807601c40f34da78906149c6d2c4c10949368e0d280389b43120c29889c09afb2f0c6be4bfd89f22ff42804b9784ee2c02010c0b5004102be06c80af172d367e38182e09b3b09dc5644d9b86ca0d9c58c470584ee0bec21c83430e09366609c819298fb01d463e4d97844e04f402e4d4f9a9e35825b1c67716c536562d28bac8223058c0b681109b270af40df82b099270af46494d9199da18b26c7c2650731363602c84311409362e44f89b710e936261b5806d1a6b122c69a4d8785f6361a696c40700b9318e2118500935726ac5ab816918c51e4e2758d2c877b005400b83bd0f2527d6654801113e9361e13b82e0988b18b46708439188936160bf86f49b070b241d04d81992a18ba482c905146d34e602b8d389aff18241554d7d86ce15ec3344d7b86d6319c008800d0031008605780209af314c424186450c820c8c4fd842f084a32cc5ab4d7793722f926bacb27155935ce26384a48117120c04546558aba19526b8c67d13f135be203840907c11d2e6a1879683cf11b41f841d183a2079a292c0490e9614926b6c841108624dc42740b98a5211ac2d34091812202e25d5c4c7175535ae4508b491905340e1438d0295fb05c457e424b84960bb26b4c2710ee1281627c8a0509f92e060088b809acf0c6c1af839e9acb28546b1c2890c21358624184a49abf21fc138886e9abb020c03f85909ab70c7c0e1828105513566164818d07451dde00c85190eed2fb61408bed00b934d61448d349aaf01fc040837e9637003458d4d5593f6191a07dc31301f534be24184bf1a5d107610d841c9aa7157442e4d5182be04e40c74d4f96ae131c59342db8f2e0b6c53d4d4d81822d5a6a5c0750ae60eea6a4c7650f3523062638483118134e624180c91a71351e67e86509a8b0c6410f82ea9a871d842e84d079a0e22f26a0cc0b135534ae2068bd298e734ac6394d3f93720aca69ec2e90816140269dc3250d4d04161448104930f261c3274d39981612b269bc48909f613e4090840900b934d609488ed17220bb42808c0b193e052c2118550919b23340384d3386322a246814b19801a2c62698c60f05e5327e2948c9e9a5f149c2524d2d9722302a695c40b00e134a62058010947f016c51f4d27946a0bc412582049a4b089c19f4d238912004409385009a430d645ca4d1f8c1e13b45c84d1d96e20a046754d1b8dda205a68cc1c30559342664682810436342268bc31b05dd3456388847116d1267e33d899e9a2715e42bd8c1b002123c619288f09a2313245d54d0f88b617e2686c281062e0b0417582410735306e30b8c1a9a1727fc4244d0996e20baa66cc31903fe3362683c34f1121341609382f298d30a1c2da8c6903ae003a681c20103653406304828719ff01bc038806d0f8533f61a7888e99f7233c4474cf9850216d40df81d318d133de27982f299eb049c2b984fc99e7226c666863698d331a40074cf182362152403c077100d2c8e2418cb316462ab2677c343111d33b644d8ccd999a22da675c2af05520b1c0664ce98c1e13fc5958754963b) (ReplayFast.packedGroup 6 0x92c0a380d097db076c0f744e58cf613925b4c1210497092c1784a8f951e21da59bc3f707ea109c2364b0d82fe20f24d8c87f11322234424886f05ee26c2577c82318612ad644688b1119e21ba4fbc50113ee13ea547c26f166d0ece1fa83b3133126d6137883e92ef089c0e5469b918a18c2052cb691369024e34d8093058202941408317055602ac6d5895b913622b445b8ced13d2256c4ec469b8126029434d882d113622b443888b712b309bc564482d86c619d4272c4e510351a6e41688ad1136024c052867b1036267c35382250d362564165886492b319ec40d899f0d4e089418e839b07460d844bb87be8d3711c433d881b0aba1a6c16684e5068225646e687988d3719ec40d8503063a0e6c1d1834102ea157434d8958862b09bc23889ff0e761d0437586cf0629238628c855d0ca223844f4482d915a22e445b8ced138d009631986b5092a09ec13c80248127217c44d88ad014a2c3404985b7199a11c430987c90ffa20b444788b719e618b41e1878b0f1e1e4456489790cb21a8413d82791226134466b8dd5014e212c2ad86bb02fe0d2a50ac27b014d16de14083230cda190c3228a6f0d4e36b410f810519d5024e2db8093014a2c341408323142a004c29b86a7038233aa50ac093161a02941918c5b002e004c140818114de33ac0e081a717da36bc5d2842f085631941b9807707c22ffa049c0930b6f22b444d88b70a3218b43c28911117215746a34093814a2c341408323151e28542db83b9156a2bbc093812119d610740e28ba500b608a41a081810c86140c42c8373115a01dc23680930d5e187c1fb4ab5951e16dc0528b0d06460a041628c590556070c3538d271a6e2ad46db4a8f814a2c341918281151e122c09481050c22349c5c4821b0c8618741544a8f814a2c341918281151e226c577812119d610740e28ba504520d040c086430a0622b427682810c221874049c7950156024c2ae88b8812727a43978911012622e2577c2811a4e0bc402d8057083a3472547c0a506460a041628c590556070c3538de71a4e06042178425024e36dc2158aef09f22a3c3fd4aef89e62bba4bac47112e92a3e547857e9b1315ec6c44de988e214645064de796e201740908d269bcb2e44102434b869609641bf4dbb8af60dac3334bf384de26c2586c871161a223a577c03f059e13445778dba961b226c5f9885f115a22e45868dd38f32279a586c55d105a1ff43e4847112f20a6458684b31096034c1e9803f059e13444cc8015019d2d762388b168e0f1c1c5ae84629b7320e414c885097e721c45f9888f1b7222b214cc6330d961bb414c4db99136217c3368a8710962c1e0748b070682154c5654d3b8c8234ec3214bf390e222dc44d87fd105a2fca6dac36906d61dea6bdc4d1094d35c61b48d7a97e722b44478ced061626cc4a7878b0c661bb4145802114492d4e1378db895af09bc52e498980e6049c27d850108461dbc51f82f117e6103202ac88100aa15c42a9889b117211c456e458987e605d422f858883db07c40f6824303b509fe0bf89f113aa1bd2052c8b5014a09fc456889b110221c46d58d9d116d09fe02a8553014a226c440888f08e209fc56b88b884ff226c456888f110201542a9861308e221c450b827f109622dc3368988959b1e644bc8b0c94232454497873f142236d213fc51908e224dc3c5878f0c6625e435a8659127e0a2c4f48b53148209fc13e8a6b0b161a240bf86c3016d029605288b4958f0b2c314438d950e212a052cdd3014a15c42a9889b110222e42388ac70f2e338c33f8acd071a22da566c89b08e222041388acc871b14ac4cf838d1ae1342e3cc8b1784de1ad21c6c8df0856132c2d8838d0c512c5641d8620959b1dc43c28b16868b01045d442a5854a1ce2052cdd3115a226c4408471014a22e4563879713cd02961a286751136220454c80a4868b226c23888810aa6223c1a28acd11710d1644d88ad105a22043e487fd111e0d1442584710b5622dc3368a99950e217a4d0c87f110a338458a862c8faf26dc4ad862c814b19d42bd85790aa60a3468589a1153237844cf86750c260d94332824707420e7c16588df065e012c0e58425082a13fc05287d69bc32c1c3ab4d0b88e2342c4cb884e9a1711c4138873f0e7637846854de3936e21426f0c4710b55377e00680111bbd2ad6268803f156a15fc0b7816515012c1e2f98b070d3d377e00780189bbb10ac2364ddb9566163a6d4c7650d612bbe1fb8aef07f135863c288ce9a0302d428d84968bdb02d424b401f88e6007a2b1c5ed0ac5331601f8cc493c319e44f046d184de1b42630c2891a0118fe2988c6089cb18fc52d415788e6139200fc01f02ad0b8e30082e2998b131c6624cc399ea330a6a7c0351b51278626089e09997167c6654d338a62353a680c60d1a01349e1408d2699630a1c6994c619962334247dc5b518c118fe31f88fa980b016c60249638a36258a5c4c281171134361af8d0c919b31c44664d0980b63422591c4a316452fee00b8bfa976714145d949db84de276a5b1c57716c532d61388cb488a7114c4764c5b8506316a5f7c61717dd348616b8d2099a314c46b044158c163342202c41508092c2e30b8b0a809708ac02545ab84e216aa6ecc2c912a1375e03f8081070137562af81790b15374e02a88b49ba32ee46734dcf95a2))) (q (q (ReplayFast.packedGroup 6 0x1c8c54481d3063610a42e0c3dd17fd169624d80550c2a31c467f898f0b470f7c465449b8936015229bc1c70a6e0a1c02a86150a4a17e412682f309da313a29bc05500a2139469a861519fe18541ed859a882b0a0447f43258596075413181e8863319ec55541c780a2015430a88ed04c2072c0e3832519fe0c6427c846f07ba0dc43c18da31512268c17a88630c5e104e665878a8633185417341cb80aa182c2d985b508b9071e028826111da015430a81c70c1e122467f85d90b3614942e085f9048e10541268d2705d613dc18b831b06320f9c0e582cb03dd071e02888ed00aa185427c84fb024e1f0c0e38c61189e33fa0e3c9f904c234dc1da831908260bac0e385d919b1098633d881a80a3015402882610c1a16cc2da8071025234d44768b910d4d0986028807700ea015430a83dd105e113c2d182611a6a14dc00b87830e462ffa29bcc71131e2332130c5a30a060154028861500ee01d441785df06e2073417383dd0a6e1a9c13081931a3e1e0c3088501188609b41448a81119a0f042d288a110a21c4406b8bbc8b4b272c68a88888b47014402a861500ee01d4417844f06e2073417383dd11da0c9427c807108de2a243c182f517fe0f041e8842f0b4606042d28655914222cc5ec88be8b4b1694444888d17b2224a2d2c34f10c6354c69d45a390ca32e439f88570dee25c2192c07700ea122469484f880a301541928d3500a2126e30585b30b6a263c4f9849a80a30c9469a80550c2a168c2cd83db18c233fc308852509da01442fc45a3864a34d434180550c2a188c2cd83db18c233fc30885250bf2105469389f902420bac1518d248b37172c2e282510bf1104e30a81d50b950c9602a8413064a16cc2da859b0a6a32ac2368a3100762ffa2cdc0550b6a16cc30588ed09f2322c01d89eb17fd0c9620980550c2a0c943538d1f0c2231842c2c3db17f50e262f088b2864b104c02a861511da0e24307848919fe14942fc89f9082a0bac1928ba5039514962e381d7035a3414606441380aa104c30585b30b6a117429a8cab0a3711b4518849b807600d41f9445d91da13e4645803b006a27ac1f9441380aa185420986a71a3e184463083db0a4a172c0ea8d228827015430a88ed071211bc307848919fe1e0c0e983d30b8e177c2fc80731a4e27e41238cf902420bac66380b900ba0bd420985a30b36161428d849b04de117443b449b88ba126a28dc51b0b09168e444888d112a21a4421855d0be5166e44c845d11411616459886f10920d3c368451b8a3611743ea8809107233b443b855f0ab616146dc84a10e1e0e0222ec55d08b9152e31383e903dd0e2630884f909f60e2463045258d4e0ed427785c511e217e222ec97b0ca90e261da8127068f172c47b85c4868b122400b8c8a85cf115422885c484c314d460a8bca80ab01541728092830b0dac1b48341163e35c46da87790b461d5a05cc2cf1231015604980550126061433f84cb158e02e414089a3062e0b046868c2b07460aac20e818d1b6e0bc205cc093030a19fc26580b906c20d7c41b856f08d20e2431440b98126061433f80b90ade15cc41b82e70c12098433f84cb158e2b941a2426188d6166c18d826116d2017205cc185012619fc26584e50bb2152c69a80b906360b9c30286091a3a0bac09381210efe01746588cd90e9a117441b42e7830a288c049418590be061404984cb12260b14314867911360b9c1a08347116e22e4303884b149a11c43cc879712f224bc50889ff0c5e140c2a982f509f636dc6bf42e7830a024c17388b909960b1431486790502176467e8a4d0f2e24bc317862d05ea140c62c8a3518b6070c094874d1bce0f24235840908650b9e26582c50c5219e445b4185812606141a08525068e0b9c3d2886485cf19e429586450c8236b41928c1505ce10940e584ff0c1631ac6374525830a0d04049858309aa36ac292898d0b4a223c1858870931b228444a887710a2168e18586d08a4b1f4445f8835112621d442785a30e720c2418386f7122a14946c54347899600fc167811106e601dc1a347a58bc222dc3278797125e18bc447830b10a5061604981851b56226c45c84710f4a33f45268797125e33ea3d2c89310ea342c4c645a59136212c67e86d110e106160c2807300ee024c44d8dc3068f132c01f8347059e36545d44185812630c46d584cb0a96061441b856f08d234d422e874d050e169417682eb1aa2080464f85a88b4b0bd40a185a90a0616945a488bf15ae21da2d2c5e10b4633f43d245a391260d3c679445d88d20f64694845c830b36ac26580750ae6049c69a80df02e606145c986210b46169427e8d4b1262359a618c89b1862370e4328cfd08e229343cc8ccb8d6a32e613788529863024c265803f068e0b3c66586271862370c65c81da9b5b16b42b78573106d36ae26586790a5619141938c1508d62e126b7ca13108533ee67d88709acf35bc1f749618512258269dca7d0ca134c606b88429a4f27e469884fa9a3b181c10e84fa99eb01cc03b824d11ee0bcc17581eb02423492679c89f10ea1b444274ced914221dc2f9885093f323b410181ff1a6e01ba130c2611acd26362f0898c8d3709bc34d45ad8cf214ac4fc8d3b10360c9c60a842b11e616b42d38cf5099e063a07cc62701f20fe2666c3630ccd262603a898881a30a24094800d0152) (ReplayFast.packedGroup 6 0xdb433081690a020ef44fb47a58e1e1e2c51b89b30c69001e0038cd08edf0c2c149476794ce0bba39ec4830a6235e4322800714ce12b232ac613121916f62bc89568b6f0d9460d45ad8c2619d448645a58cea15ec1b38aca8a97041c173850086430a1447f431b8cf21882151c9f1109d069630a837107ba11a4151414b85ce0ed41a341059ade2222068c0550c2a014406880750af60dac0938dbb17762c743368d35020a0a1c176831b064215440cb4105824e0dac2bd807300ea36242ca8489050213ec18d8a3f148d0346068805100aa185433a8363105a2eec3328c1b163a344c2a98579184e2e046ef800f001a00d43bc84710a3218b43c5878f0c6625e432c89e913fe162c055875702ea23e2068c051029615e406880550c2a126c0d28015051204a4006824b0be20da460d82f512c219b40f98241049204142e485250aa2152c42c4551858e2cfa2a5c1290512122c07080a90156218c317878b0f1a18cc3b285d707f62f4c28189e88a4b0b142a5449b8b6a0a1c0078c670be214920d2c051029615e42a980d100aa185422980111bbe303401c803b006a196c1d981a509a216dc6f0876688a717c403783db0fdd069630a80111702377c3bd87791bd200e401d80350eae13441d9414b81a2014402a83df034a015402883df0026122c09488ed001a14042f784071246052a1efc36917dd069602a81a50b6a014430a800f0bde20ba0d2c0d100a2015430a81a50c1616cc01d803500e2117439183f305d310a423641a58072061422c8bef002106162f783df0b8903460288b1d00aa15c4339895706d216b430a86230c42133c0c282c51635014602a8051034a16cc2da80d1024e05c42c9410585d21dbc69540d181a2126c02a81a50b6a16cc30680510c2a15fc40387fb08ae116c09484530b9216540ec82cb155608ec1c38a3f020903460d280510ade126c33f80550b6a16cc305861515ca1544311862112560384068803a8b3323cc5e9449b80a2126c2cc84570afd166602a81a50b6a16cc30680510aa201dc038812906e616522a8c5511056094c2e445518aa230342e4806f049225822a8cd0f049a2584037449b80aa185402881a50aa2126c2b785b50b66183426586210c4e19e42cc85bd007630340948bd304962bec20683f90d5e0ba22ccc3f707de00d419d8bd28b2f17cc424459380e601b41448594834b01442c9817100aa069403980750bf21854143852489eb13d42048d168b27014402a8615020e1f0c22c85370b26183c67b459380aa071c02a861500a2041c2c94573869e224a0d2c573034a014402a86150b36201c02a81a500a218543e1812702e20f6c63085959bca0bca2b9c0550c2a069402885730b2711641a387c30a6e258455f45518b2e16643104537849209342e3449b8b26165431041a580aa1854028810788b620ca082c205020901460288055020e16d42d9860b034a19fc555853700aa01c447687230935069602a81070b6a16cc30581a50a6f0d7c276c06f00da17e460641a580a216b402a81070b6a16cc03a807700e20dcc69a410780a20694083442390ee1ce442841a58cfe1eb402a41078a6e108c143801700aa01440d2807700ea18541b881d3035a0dcc17984ed0c2a132c1ee84690c4e26642d48107008114de02a81c70845126e23485c08847014402a81a518e201dc30a837105ce1404094807107be171422781d90c2a0a8e26583f703c6189a148c75d0b760a4435a42479bc622820d2c05100aa06940f2c67f0f59069624d828700aa18540f281a518d201cc09385f905e206b42e341a5850e06940d385c704a60baa0f2c0550c2a014424d84cb0c4e004c2d681e516e20c8415186af0a5211ac6348cc312620fe20f2c2f50c2a0a1c0f2897718d201cc2fc85250b8e0d040e68863084618bc5bd8d3f0f15079614381d317e217e41238a9104a6079467a449b80aa185428d859b06be2afa211c865082b29f4327435f82521054476431b8ede0eec174c0590e79072e159886e80a301540e5807705d2182c2d985b500e204a44768501084601440a5ca3f0aa208140a5810480a3072c174860b00aa16d42d9807102521404476842300ee01d40288c15020a2a9452d837285d3072c028834105d20d7c18d849b00aa11bc03b80750c2a0dc40e981a513460f7441785df089e2ffc1e08b410caa193c3cc863312f2332449c8dc90aba1be224dc2e9050e313c02a435f85d20a1c02a86150c220c6c13084ed050e14d43538c1504020bc2174c0510396015430a82e88637014462e81ca85d331c418d86111a7a01c20e5c2e906be182c24d81cb025210566318a3086bf01441af828705d20d0402a861508b2049c12985c703a606b4178886305ea18bc3c28911149a21921afc05100aa185420a836106be1f0a20ac2e900a2015430a84590b36105428dc489091600e220ac12700aa10544c48501076a318222cc347105611642e342e980aa0ba42da85b3039614d4391851a85d3014402a82530c2a171c415812705d1094e12985f885d3015402882e9050e0d040e981ad05e2305429a84fd07f62194272c5e10ba2352432742e98c2a0ba418dc48b1ac50ba630a8039091218441748501076a166a0cbc0df032e05ca01cc0390076172a0e3c287189d014602a805109ca34d424d8615038e14dc2d28371002e)) (q (ReplayFast.packedGroup 6 0x177c2f78b19024e13ec280850307f618b412fc8fd0ba1090e03c84830a6213ec699819189f2322c4988cbb030b114447d88b482ef0dac0938b9081c3254c2e8408980f2274c044817701c2302c45a88610be207540e1825f06621722070c17715f60f3c1e5807913a62ab4070898907c622d42f885c903aa21820bdcd5514de17743aa841a82ef022403c89d3045e22bc40087cd0aa6230442681850a06302c298820d117618b43c786590b0e162c0bd8177156506162bd80891a7223040c88079109a274c4578579090635345ab88b50156185c2f88c070b8e1844415824305020a7414f8883073209fc448408980f2274c04483c1030a140c6058531117618b445a878b10c217c43ae825f03aa16ec2e481b506630f940f5418580f222d403c808907960f3c57d8aad01c2220c08a8873115e274c2f88331117632240c2878506821bfc60d8cb50d0e21840f98bb0866301e44418b23155a045443983310116089e448884d05ee0d0c3c940e18af615e45e981210eea017432f822718d222d2044c07910e6274c2bc85530112140c605853111761764316878b0dda25e443080e111060c0445a821d1b360ce451281b5194508762f8861703aa17241e9825f0cca0954343821b1bb22abc42640e180f2274c07085f11169022603c8873115e274c27a863f19121e2c4bc8861116a17c403c89d30aa6120c10e81d50112172442683d3155d18fe03c888304e2154c241863f16e60cc426380ab1966224442683fb05ee05fc14a86ef0de21bac3b286590e1a17442c785fb070113d603c88af13a60da441988bb146e13d4126876689eb01e44e98369117628dc45a807913a60da42bd85790c2e2aa446e84f50d0d28de4b08bd3051204a40f983fb05da175c17a89538eca32b246ec775043a197c4bb8c68906701e44e9836910e6120c668883316e634cc2638671015613fc478884d112236bc0bf864705ea09bc4a986f48e2b237438a84048ecf120c2528b57098e2c9c3b348338a6235e43208645106608ac2ee49a78c2e24144d3421d8c2e28c2070c4eb0a5e01e41b480e1043a199220dcd5513f6300a20cc41b0832161a518c1d508a616d42e34a0794c6191a48cc4b1120b16cc2da806e811302f404448d7871e0e545d644f589060f2c1ed85b30b9e0efc12484f49067120c1e784251a6613fa3edc48309f62c9c5ab47a589862d9a3c9cc81164a1e1a3b7c6711b41197e143800f0406319c175463594de2d6a2d6c22b1b5d0cc633883308b47281c322445d8c2e01d44e543478b6616d403642e38c5a35b44f88892845b185c2f88bef0cc60d9434341ff925e18b443141b194be22320d4ccbd10fd061661d88ba82bf16cc2d1801082070a1c46b40e1981614bc29884eb03fe345c34340cb89f223b405040ad8c2e16cc0c240a18c2e0b9c2da8c7280f3038406585ad0c26028447c80a10196120c26286130c4219b40708673166a16b408183cb164627dc51884a9022a140c6058079024a00340a085f117de0d0441585c907ca042c05688cb10ae218c31687850dfe361c42a40ad8682176419c8383194618b43d281b50f221bb43b786a1120a21e203cc4c509062cd40818b230952302c28183cb13ee045451889310bb21e4c52b85b5189e06c40d481af02be09b414185cb06720f4c1f2822d0216095c03c881d10f22234449884310d218d464a88330f4a02b43c28a5d12f21bfc5cd82e280f323dc48c862d0f221a8451b807906160e040bf8ca7108102860658483098a184c310866d01c219cc59a85ad0af215ec32d8c0d02060f2c050806f0b6a313c0d785c6814313142418b3502062c8c25484eb028213142548503166a028430680a901a629cc2a884a710c618b43c589b910ae2b4415a834310a902866068611068e171c3ed80a107ca07545e882d08207131424184a50956140c29780ab08da0fe435781031066246444940e18c26131406586210ce62cd424181c70cbe0f7c51d80750bde0f74608882f0fde0764306845d00e2129c0f1812901c20fd425180a89477120c1af87938f260f2c01a803b166d1e4e24184a50a5e353c23683db07dd197e24180cb038e184c26286210af215ec32f865b181a114c14481290f262d0a518cbfd081a27dc02c8a3a944707542e44a1182fa0df218fc281191a0c7c10d82f0939719ac0b489f70a0226361da87ee91f317bc6e248cd8b661842462c127032d1f265cf8b368cab15e42bd80108197195433680cb116d1d3618589b304de2312065c5ad111e23e432a86730b5a184c262898d0906359426288cd01960f041e587c90ffa212c456887119f61d340bf80d7061609bc3c58199127a1b2c14880ed13be30d24ccc00d002200d20a0c19302820514254498198fa0db4415898091f3184c4cc88f89313120c4c4499989922636253885e931332cc254407b8f1624bc4bc807b155d25ee43f8dc1109124e653d86f691f3184c2d686550ce619b4466888f11ee23e448cc88511ff0d0c1c148f995a2212c440887101ae05fc1a1866091ef21fc4248dbf1569233642f88cb898a244a3b7cad10f161e4437686a10ede28da03cc079146d0e0e44288931162213c1c18874906720cc43c873310d120ce4198ad10f161e4437686a117ba28da419cd811366219a14dc4c905351f0e1628d5a8cc30ad44a38c38877b) (ReplayFast.packedGroup 6 0x255c6cd4233806600bc119408b80f2022c050861711f206143e68801106222bc58c889d1122220c0a6847104ee1af448e8ac5026309dc23886b50ec61af435f891d0c061a8437e8343056a091406c85d30ba207e40fd80050262156c59d424584ee0d0c238823d088604c2104c61708ba182c528851a8117022c1b58185031e022c1b5820910c1085e2da882e8413185c0c280a100f2303441780ad07ba05dc305827f12c905de2da81d306e1022e104848b0912183c30b80a10cd606140c781270b2605dc17982ed04d2069c0d68327118a022c43042098c2e028433585ef06be01e40c2818f024e0d1c28089f70662184413f8bfa831f17bc58c4185814201e4104805517de093c0c2807900aa17c4309860b0b8d061603b8079041201542f880a117de093c309807301a20614491824506ca0d044fb81150b920f4c14e8217031e0a7c16ecd9d11250a7e14f870507061494431429f81721c14431418f83c215440c7421798be22146708a5d188a2b443c5855112f2085c420429d90fe22c4382888c84ff0cec4f5821d17d20fba104c8b500f2082405083df115e2274113c8831b3a22ea098c93f0262231a104c209116908764f58c3c84132c2c44880a117de0f7c1138471068208bc45782090abe156c3e688011062220c46382770ee21cbc3858ac5026304c46ab84a10d1e0be41bd4185802a16cc0c285ce8413089c0508bef049e17c410483d30b9108261ef827f1105061624483b514ad028603c85530af215ec0508ddf0caa00345c0800f006a11c401d81850ef21ddc31686370f1e0f0432c8208830b15ec2bc80a1030a01e402a821d045b1dec5768b1a843b061433680a10af615e403c805501a21d146ef84710aa6285c581875684132bac1f9418593a6028603c80a1030a015433a85b6830b22d40508b0b0aa6061411388af11761464316878b12f208b40098861161617c41b2826303aa0874104422d8be2185c4d38452830b0284585861706ca15ec2bc8553030a089c45788bb0a3218b43c5863312f227a4055849b08a60a240948b3d0151089e03c889c83c321ec5e7889e8143028403c805501a2154c0f08551044e08b414e885708e2285c41e429d80f2154c05080d100aa07842a88227045a17c451183d304ff11c4669425d92f622c2116c61310fe21e4420817f10aa082c4d042278c2621ec5e7889f10b2082e33689be83c307841058553044e17c4116420b90fe219c105885483c3078443d424388e212d2116cad110ae11c41a18a390c060f4c37e89930b91089e2f8855315a2288c1e98a32841720643da86130aa60c546bd884083c3184c0c7cccf134a35ec42c40a1916a028403c85530be2063c441889d08e2218451183d319a506c60d8887e831f17c430b8369050219940c28687128204a448c40a1916a01e42a980a110e6220c44e827108e217c451c886107a6288a050c5f10c2e154c1b486650d0e063c4578079113a2244439883110021f341b485f10c2e21845188129051225845e9824b03e61df43bf83fb05ea0284426829902fe1c3c3a987630b1e0e042fd85d483bf191431a8640831f1a9c27588f0830b183c27988f518dd05ee4f4889882c30e7c07f839a82bf0cc42804139898e2dda050c1d5011700fc0f540898096300a03cc48300f2149c2b884bf124213e4044893100ea11a422885a70b520fdc33b8139031e03f45ac40899a5e01e603c808902c2022c0af80a11169057e03c88b5011601e404486171182213469c8161110622bc241817b117608b40ef85030a5e18b40af878d0bbe17bc3b28b190ba20fec0c241df80f222bc44188c1109a05ec30b848309f213ec6a689ab16ae288460386670c221a1c141829f053a1dd4095839907b617341328bfa82f701e43b78b73112202ac13f40a180f20f3c0bd822d0c2e2c8c1e58483014214cc24f81e113d613bc65d893104860cc433588f918220ebc1fb8acf03be07620f0c617090614040f08125068e1ffc03641e18906140430b8a5719521d5400988f91822324c0ec40a18c2e13e46608cbb126232441b6866301420ca41c581ab850a0aaa0bdcb23090614c427d84f9084205ea0c2c501024a0d1c5228611050627d20afc079045a185c69c84830cc619ac343836707160e1c0af81ab13ea34643d1408b80f202240c28873078205840458c890f161d7445a822d0c2e21842dd81b9036a1e1437f878d0eda176445d888304e222bc1e783cb09061ad423e847b04ba045427d85011a820cc44fb849f13d632ec12183f70b92255c47c866b04160784643408b80f205844418873115e06145918089090614c427d876f01160454113418580f222d403c808910e60614298816119121e2c30b87850dfe1e343b2876d1372220c45d88af181608342418d6908fa11ec12e81150a020cc41fd89eb07de175c26382dd188d09764418873106220043e68c3b196a1c141a0835506ae07ec33580a70bbe1b9c35d825d08c217fa198c451076a27da121c017081a068422888fa830b02240c2419185922652095c059081201b40954185890635cc3ed4161811201e40b0833100f2120c298819082c301e41218089066201e414084830a6213ec191818109f235340b08127084a34a40d08b19030a1dd20b0c9f902c1090e044807904860cc645a80791176120c30b83df1402))))) (q (q (q (ReplayFast.packedGroup 6 0x19e4321864104bb14fc4fd405380a62fd402a40538596014c0288b95112a0b1443b88a1059e214444382f70da1014e162887710762284167885101660b2c44a88ab00a622cc18d88bf0616143c34d4053914211cc43b826f112a214445088090faa160c0bf85051746328448d8737122a156437986a10ea2014c1a582151b8d085e10b85831789085e33d8a6d18460152098c88710ee0bdc1a1813083c32254428817f01ae20e440481e1110e27c450b86fb1372156c2af86cd0e1e03b41a58c3683c30c8c02885310c8e078410482c510c9082614082ab16ea0324114805c83c3014419185310c8e120c0c2c42f098a12920afc509141905462828a0c829b073c36d86df0d1a019423d855b07aa12ca098c42310a226e43878786824b0ddc1468ce681d3006c43e40cb97ca26e45c640a18cb619740b9407982a2053c15a401b80360b9405080790b7a22d203cc8b50c2e02842f7807501d2085c05080ad003619dc30b85710bde19ac63e807918e21dd40c280cb0252016c2cf85a102be152c5eb83ee814303a458c80a1029a220c13b813100f2227423881250d6a1e2c45d8d7d18f1049603c889d08e203a458c80a1029a220c13b81311176006c30b8b6302562242050c0a11106006c33b88910cde22ec03c84390f162e5c44e40a180f2227423881e101d22c641b58127003619bc45d80790cee224444e85710bee049433586070141078600d866f117603a458c81e10f1a1d943c5857106d6049c30b866b0bbe174c35a81f304da0bca0c2c01b0ae206120ffc2eb0eca1e020f0c127003615c4317862d05ea140c13f860f09f5061664f84f904d213ea0a6c01b0ae20dac0938dbb1a3a181c29484fa8263006c2b881310cce14ac0b48c6511e6352a074c01b0ae203a445a81458c2e17c433141318c0e006c2b8852b138104ae5dc843881d303a445a412584da0a045808b8d10e503a603c801b0cde19dc2b883df113a220c45d8b0f1121037e0c38d8281430a7c2ca408b9a361e2a00dc08b01d216940a6801b0c2601e406880550142037c5658341056604942378b0304ba04ac10481e10a3226fc431412b85662c0c12e81850256218c62287910d42215459081308257061430982b3160609744df8ad1062a07fa092c08b00f2015400d80e90142037c565861302d201d464889f313ee057c1f985b317fe172c0f1862281bf0494245860f0256197400d808b01d21694309807901a2015405082b3028a08242a881e104ba037c28c8d97058a218a104c2b3041235ec151885c841333840f088f70a3223fa0a2c0790116034400d80e90b4a0acc092848b0c1e11bc095865d00aa02840c281450aa2097406f8d970c3e1abc16288630c5a1e2c3c786330cb212541e083f908be2c342c8414580f2022c068801b024a11bc0c280e90b4a0acc245812b0cba184c0508ad104be045406f8d7b10c62b2442e40df80ea037c0cb817300b205141dd41258256177c00d808b01d2169403c861301a2028415981250a0613ec595811507f60a746a186f704120a8e6bd88590a32218a104cce103c2146415141258116028403c801b13e6263c09580e90b4a01d40688055041227dc08a812500da313c159826d0506097a159c2b31111097e309825f1af6218c382885484bf0a740f081ff0e0a23fa104c5df0c260f6c2d983bf07de0fec2688d430c22078437b826d056609740ff825f05c507fe56488848257022c03c805501d2169403a801b01a2184c050866b025608241a0860b08de183c244848b0b8e07346d181ff19c2218c6228af1156d0ace44682dd10f107fe0c281ff0aa2010448f88630c3e18b43c58633092a125c1e080ab07f20abc636846c83ff07fc37b8ab70566219a0c2c89f15c221ea099cc9b19d504ae309807500f2272c02a40e9826603a4045861300f2034402a81850142255c008800f0256182c22c413381d2022c03c80d1030a19d41b6412b801a27dc52b800d02561032074c08b0c2601e40688055030a028433585ef120603a200dc133003601e40458055014219b44ab8acb06621224245806d0f060c9c29a8cab08da2ffa198c0a1011619b4565813302d2169400d807900aa248c4ab861301a2061464883bd0a0227ac4df8bfe8267006c03c808b00aa028433689570c2603440c280e9801a208c0078999043a172c3058a56803701e404580d107a6184c05081330cda2b2c02a8923120605a40af846f1606006c0a6834101d20be418a8503064f190432285ad18c90c560988277135104c613b88430f561f744068c83078a04c217cc88d17322122074c87f10f221040748867137e215200dc87b1506006c6e542e1916e290c438418f999e063a14fc01713ed089e0558a8c835b06b40ec418f913222244358b2f1089022e03c808b115e227411388b5011602840c78363117601e444e88af030a185c33585ef1632049c469895910e5063e45a80a100f2022c4578891053e1bdc45d889d0a320be41a08315051a063c44182fb126e1e2c3c286330dfe27a440087cd13e209dc17082df15fe04bc04781fb15bd0c560458079115e224444e88bb0a3211c443989b30f0a063c6b4888285f3185c3438666853f22ec03c8709113909fe093836b05d909a60908d2c831f022c34380a10c2e198c0c28dbb031d022e45a80a10c2e022c33882458cce) (q (ReplayFast.packedGroup 6 0x36f45c0403b807600645c0867f0c520b2c58d422d8e6a159c52a403b8032132c5c04019801e0044006803b006a160c1d78837166e08b41d7801b104e003c008800d098a006428284d10eae0ed62aa847914190ebe007800d002213b441b43a184de032a159c55d05650e7e23983b70a450e5e1378bb487232f7c29d822b0f650e2e23587f6870b14ec254438395ca19fc59382c10c510dd629c8a7886db228428c88be803f007c326436797f2172a1afc42d055e326c251854886af214444a8a17110d06ee3558b8704de09e40dd43558cfe132c5634347857a356a19dc825003620e219cc42f11bd0cc62608b588657034455c42e385c6213a193c9550a450c56446884913e221fa171c2e311250bce2da8347120a01c460642b38566260a171c8bf18a625fc159c799137225e415942dd89060ebc3fd806d191631ea159ca9317c90a9e2a88848854727fc4bc87990db90a8617c887e853f11c444c429d8aba25f2144cb490036095a08fc2f105d605a408f427f83b21722136cb951a4232da131c34f1115095e23885da81df207c07742518e66335449e42158ade11a42d341ed8a76168a0eec97f069e31d43cc4103982a040c17641d191a232dc3274161912a22cc43b8887172a276c4a38160835721bc527888c831732fc02e416789820c6a0b0c895165e21946bd885082070a240814109860e08545124101941622a44588505113d03d639c89d51b0903761e9896a8147221c43f8867154e210204fc2e70819025e44e848113d100de01f80f50212059c02e82c905e600dc05d829d001a028c1e08097099a13440b084c7189900de084816700ba03d4164803f175e025c268809f006e0f6c3ba409f87921dd201bc10902ce017407a82c9007e2ebc179809709a200dc3ba809f04fe025c08080ab0212059c02e803f01ea0fcc22f84c7099a08740b082c905e613442d9809f148a06ac30384890fde172c2ef80dd054e07741cc83a306ce1a0206ec09709a2131c0b084cd115e0b246ec82a904ae0bd42ff876b0ed218cc49780dd05ba227a0b0c10902ce017407a82c9007e2ebc1798161031602ec3e383db07920fca0d5c60d0c1e0efa0c5c32d006e0b2401f899b151a364c1428187013e1f1a0b0c32d085210ac323409f879200441ec809e821300dc16480c303162a3207ac2a3012f00dc01f899d01ea2cdc01b8191007e0b2408780bb133a031c04b80f5030e042401d83db0156256a07ac16101ea00fc1ee83f708ce06aa0b0c077006e06440c382c9007e22d454388d7072e316c5f64109837e074400740b98afa006c2bf4097821200dc01f82c9021e02ec06380f5012e1f1c0c8818707b2004413183db02c220ac05c88b482c300dc0c8803f0592043c05d80c701ea025c3e3818707b2004413183db065a058433d88b4821300fc1648037021e02ec06380f5012e1f1c196899d021206ae02e8167838609946ec410987920fc42338ddd0852191a07bc4310a9103d616480c301c7062c53a40dd88e20acc24b4097837e0a0c1968c48806f037401b803f01c601d40c38085012e005c4e14097806e0b24071818714ea030c055808501ba00fc03a8ba902ce05b404b80f503da0fd415081c3054e0f4c1da805d08d610a42158cdd05da191c45a8d5f1572226c238897519a63382071c0dd006e038c0848913116903d604b83c906520174132829e81bb00dc164803f05e603744f183dd04a2038e05d80e281bb0b2401f8baf006e03740b6818700da29d41ed80c307ee0fd421383291b1e017201bc2c9007e134426684c705462ebc01b807504da0bd419682e3065100de01f82c905460bcc0d580f5021203dc26684d113c60f7401b8329062a0ac40ee85cb0c1a324a18ac32901c60a144cd8681074500de151803f006e028a179c1d504c607ba171c0d301ba01b461783db083e1224171426d81ea0a8c08482c9007e2ebc07b82b104da278c06e816d00da30bc1cc83db03ba172a051c3dd013f119c1f9403781ea0a8c164803f175e131c26684d1079210b401b82850146027c4cd82ab06760bd406984ff05c506ae26380f5099a134406982c9003606ac15882f5065a0b8a0d5c4d1098e13340d582f5065a006c06982e391760b743c58979114e11dc45741ab854603d408482c9007e2ebc07b826d05c607740d5839885c730444f180dd00da30bc5b241ab86ce06ac07142dd941618c2159ca0b0a0a22a2151c4d111690a7e5f6826d80ee01cc13181ef10560e62128c2c9007e29d41fb83f50316109c0edc32915aa0172084c03f0592076c0f782a3059235fc01f81db03de0e4453a84cd021202141c98a8704c6182415681bf1926266c302860704a2278c06e826d006d09461ee82e283b70b2430482ad037e35fc18b8c9313361814303803f03ba076c4a68a75099a0acc30b81d50b86107c14f829d06ea1a041d041db8592182415681bf1afe06340c38385072a2a1c16e81db00ee094430c801b0afa19a216ec03f0592182464982ad037e06340c38d7f072a0b741958cc513362a1c0ea85c310460b8e23383f30782313216ec03f01ee0b740ea85c31046119c1fb42dd83b601dc59b83e1056b005407142b3929a22d2151c2c91afe0e4c54388b4853f0b2401f80371b462a341c881ee853b037413fc187151909b61ed841e84d3190421585b084bf) (ReplayFast.packedGroup 6 0x5aa176c86b107e21bc290886885d30b3c59f80d10a8e052431e866d071a35ec30482e882d30bc4175816906e50ba6167803f09a20ba403a807706e62eb46cc82ec85d30ba45d4431f8a460e7c4b181dd0f321e5c1e180d912f211020b5c8690d3e210a0a4ca8702920f941ce80d10a8e0034281816a850f116c5e180b882d721c434f884a82930f941ce838d01a2151c00685030d720b3c0a4831f15522b2c60d85ef017205ac2078287083f1234627440f8a8e164c2ca85b307b6183c3908549182a0fe65378642863f0dac1b480111822255c22b844d015a078c39183f28293034412b82d719420fd40a4886f0a9a21220a4c31f12fe1e643cb879d12f21ca432c8b6f1622052425943f590da222c4518731108d0fc6455847319410fbe1b5836900210f961ce838d01a2222444c8503150e211412b8a0c873b0344560855301a2151c00685030656184c333834104ae0e74437826f0c061bf439c8a8710910e7612b8ac3073a2a1c2aa8846873b09bc052438d81a2151c00686a30cf62aac52d8431063a0e741a08363115a229443888b90aae19443cc863317460e321ecc557145904fe1768d45027e0172075c0eb08c50efe2848b6115090ef6405887e86e316d40eb8a910b8d0326064853d09510d862f0885085cf183c53040bf8aae226204bc36105d500e601b832d057a025c01c828513360aa405f822900ba10c44af409d8b8e0dc42fc4039812e0af401c895f086229bc0ed4039812e00e4619895e8137122c244806c812f18e433e806f065a00e415e809b0c0e18246bf82a9015636dc11480971b5e13fa04bc8af109a025c45388e70d39026e04e832d00720af4537809b0bb9027601c806f0856109421780590cfa134c3388639065a0af41f783db03aa266c1548db7019a06fc04e8b8909fe0ef20eac60d05060a1467f406f8c2a07a201cc2bd007201c42178425086207542ec832d00de0aa20f4c67b1255075606084870959062e15e861515ea24aa037c1bf00da16cc2428a4480db01b40374071857a2ac4194818a8073182414282830c1a00e430782bd079607542ee822900e10756307860d084a2912038c5dd04ca07a40ea83db148a171417385f90036103a037c07100de00421dec8bd109a229c441856708f229fa1ddc42f095906460c684cd0321091e144824711ce2b621dcc5671151099e33b85b6843308641334385818e130c1c243af88e629721d4c6dd12161cd21d2c8950036222a1afc68d08ea0e9424c431f8aba0c7c3a9897902090c7e2ae831f0f3a259a18fc8430aba2224282858b123a1afc4eb8734854700bc018806a847f14ec322421b8c9a08fc32842098582079e33f8628830b20344088a871061054663e866508b6199a01dc42f094900361df86790cda080455c800d077a0a04191803b03ce0d040c288b31156214423c820902a22282104c48701820aac30f84a90a062832100c00d077e19b402883e311da2f4c57d8d4c83cf003400982810646250404c8d090f6d061655c808d05ae079c12b818511460a8c424418584ae06144238521112d079e0098281090e030415587b7058a187c02d831f09520454281885d13ce1e5c394885b08f213820c2c6dd0f321e5c3ce89790e52196425984b71506052653585051766375427084df086a04741d4871f0da500361de8281064600340c08149030a0aac53780cc830b0524068800d03020a0419182c5030a29bc6754185883a29bc1d74149829200340c084c50bba0ef4217842b19a2061402083f8834f13146684149801a06041df866d0cf619e41de82810646016c02b821f0f8608245d282f1075e010430f861d024e120c66883730c2201dc48287c8801b0efc336867b0cf20ef4140832307c61eec0a4893b0a8a1f0c2a1821b0402010415482af06be003430f861d093a0eec30880750772079a0a4c133034e086c0a480cd0f6d0efe191864507b20efc00d83e38a6201421ecc3230c86191421882810026052402e8b89013230120a4c05702921eda1dfc3230c86191421882810f76087c49d805d026605240d387b6877b0a0419182c7087e0aa415580d1018602ec1d7821b00ba0ef432184310c890ef61408323058e0aac05d82a9087e034406183af034e086c33d866d152a0eee140812d04960dcc51a400d80e201bc036800c875f0a0419183ae876f0bc41d8c24b0537069c545403b8cf600ec2a8888e807719ec01d829b11150ebe60c8ba4830b0a0419182c518b632fc15580c101922e24096807302d20ec201dc3230cf619e4446866d112a00ec298848303020ebc162818504110ebe33d8856853719ec33c888d0cda22544218557053619ec336896711290a6e3cc825d92f21a7201dc28101a2222444585050aae11cc01d858708be097439789110e261ec212ec495092e0f0405582ab0d5e032e30f83f8807711cc28282810ea21d3c39489110f6100d63e9868e803319bc3d9825d0c8500460068b18801f09bc50f400d9636006458f803b0022003c0068035058a2bba00cc3af0ee600ec3bd801917020044007800d006a278c14d86790ef22c6c1378397019602ac3ab82cf099e043a14dcb1b0536185441b429b851a0ebc3b980191702003c0068011006a278c2f083b70eae0b3c14d84cf019d0ede1d7877300761dec1a78908875f00645c084cb0032))) (q (q (ReplayFast.packedGroup 6 0x185400d8051014603c433c84cf0c4a262c16681de81e3028c065c00700aa185400d80510aa235ec67840a3800e015430a801b00a2028c00a80f1019619e409881d504da04f40498193022a02640cb82f507f1064e00d800700a203c4051813d0126122c27f83fb0325065e52687970e02065c538887b1082148443f419794e221e20c9c26d09c904f60038055014603c406586790262185400d801503aa122c190801300a2064c30f8795196636dc27d8553008209b410e813d07a6063c42c41938082006c003805104da0ecc1e98859031e22cc14481e0831f0a7442e414b8c2a244a098c0cb0cf203c4051848b026213e42a9800700360144568813d12ce1e643cf89790d6a1a8463f8471031d04c607880cb0cf2006c00380510146005402a83fb0296068420684510b92073413681b109ca04c444a414b884a281a065c6410c8a08ac051848b138203c400380550c2a006c02881df1b5e17744df8b2b085e10ac065413d85120d5a078c0a30916001c02a801b133e19ec32289c111be23cc217842b16562aac065c5c10f5a15fa051c00700aa185409380f100360144065899f14de33a4308848900da19ec32288df08560cbc555895f12ee0dc410381b3039a04f42cd801107a6336c08d80a2827b01d40838d8c819f19e43d640cb800e015409380f10036014406581df0cf2033c5378647027a13f427f8489100e01b4687845319e1033e00d800700a2032c0ef867900aa049c07880cf19e1049e2d985b500d9033e00380550036014467486150c22052c28d817703a617e45f840cb81e2001c02a86150036014407980cd19d2032c09080ce81e701645378d54819703c400380550c2a006c0288ce90196033e03684891199032e078801b000e014467480cd008201546278c1d00ba033c3228647055610bc21580ca819f001c066805501e2006c0288ce9189e307402e800700aa006c0288ce9189e11bc30a85b5024e10bc195826d10b20a8406780f300ea041c502414b803601cc4038a04824f001c02a801b00a233a4627846f024e10ac31d87ad0036001c028826d0082216415080cf139e0a72093c00700aa006c0288ce9189e11bc2da832b086609b442c82a1019e03cc03a844d140903ce30a859b07a60a72078c00700aa185400d805101e2191c4cf809f00b2102453180cd00da07540798121858a230a079c01b000e015430a809f080e102403685b501e20cac3238051133e298c0ea8c4f09ee13c4237805907f60dbc0cb8011054214dc0eb8221019e177c3a581d081e3001c02a86150036109404fc0f1131a0bcc04f40f188aa17e40d08073120a052a003c007034e2c8c57c4007898a001c33c853104c2080424184a5168a2ab40908127164e064c16e80f11502217a078cb45040214c424184a5155a2c9c07880f3000e19e409382610242064c5d642dd8a62120c2528aad000e19e4094801b038e0f2c16e43e381262192003c01b07c603440038645099230542cc873c84d70b3c35c41459596255c0a2836b002109562c78a3d13fd092e3368b06840b0bc41258204844309540d9822104d5114e0e98bf0836321bc13789b1125206c2220c40111b510fe26089e10c4910d636580ec885b09c435e442990b6159c43244278a7e237a05fc0bf112d108e45284731135108623c88aa815302a4036441f8cca05c4331440f8c2a09bc43843f9858a0aaa09fc5671149019e309867500cd012e218804b027d0fd60c684cd0b610d9e1b385c481ef191407b8642866b0cd41fc43f19586157400d887687cb2b344f341af835e107a1f0c2cd047505560618154873f0a0c142806c86e715d41b9439d8cda0a1e56582870cc90e3622d80b886e715dc008432b8cf21902089c4cb0d0500d6387878b17d6044c01a41bb8f321e5c3ae89b912f224bc475815302261f4c3d4827904f623640dd85ba85db035c1d442478fc6245c445421785020bc20b0c2771439042632789851b01040e685897e81eb12cc25c85550fc5037643b848f019f0a24006858306ae078455c4093819e228406e809310ee033c45084c5162a19ec44a838d11660b3c41d885101ae05840848cd1168a0f3c1e580ab164e03d41a08102821322cc0bf80d704de20243ea88ab157211e434e8a0d0e761d044bc850b0dd61bf4350875316f226f40848dda819f024c43b838d1166123c06782cf0596214444a80b301ea035c136832b0e0d033e2478093071a22cc067805500a22cfc10b40cf891e0a240498877071a22cc4558ab90a0a033c44a867b150e091a049c2c5001a221c04986b9150e18a442884c509960a2402a8ab9132d024e16280931142037659a88b8812719e4459867b058a123c23880dd1572024c59f81e081bb0b1433c88b308e2123c33d800d110e0bb402a88ab0a0a0d5c2478471007e134413b8d6b01ba28e2067c48f06ee0dcc02a8877071a0e7413780cf01a6065657984b6819f134401f80cf150200540ca807507c22cda1cec8ab1166141424783f0871b19e42658b1486e7123c35c8b3f0cf222cc1768ca10a0a22ac028821685db2cfc006835685d303442a381490cda0e3400685031572095c1748ca105da0dcc4448899141a21121b9cab907ea0dcc42489b70e5e24441c487f286e70b5c1b987990f2e18cc4bc8729127e34043888b6f148217d21b9c6dd069e) (ReplayFast.packedGroup 6 0x21040d3861502ce03a443f4223898224b2110c88103b621520d8c1b1110106ee0dd82c510a9087633987ac81d30acc1da80e883772cd444041a78376069c43d8881043a19e4339867f110a09b443c822110ce2e344dc89bb03623262110c881034e21ec0dd84c10296215210ec8810f5a06ee10e81bb110d087643f81a710f6220400d887d0a122214103c66d03c3131456d41bb90aa06ec43c81a710f622040edc2cb166906ee43f81db1102069c43d81b180a621520d3c48f034e160c28281d719c1069e24788810c2a1ed440c87e910fe07842a884cb063636f44208209110a09b4443887918be326401ac1bb10f2220430a87b510321fa40d881a703a2251446385df001200d20f0c87f110207840f2887883c3220430a84cb0636078444242018ad6250a0f0c86715a20e5c5c684930d69076e159884083af001c43e41d58cf214ec2608607094a191419c8640839f155428787d9150906f6264862681d303a444341b186a615b20d3c5e906a2193a0d0c3730ccd065e36f81ce832719dc1fa418f8cda1ab2077c0ef092d062e1378660815f09bc05741238246164a096c09b19150306242812c80db03040364123824601b205ec0bd00d902ee05d806c825304a4036412d890e01b204cc09900d9005600a812c8027004c096417b9152155445841738ae622fa045c86d1152222c04589b282c722c4449817f109d04f643188590b7e216a06ec0dd160504c619680390c85049e063804d057e3094600893a824314241ec4109862e1b046868c2b074503765a08682819b257414940cb82e21162051c483181612942548aad079e173204fc0c70ca5014602880a3059e0b1404f800700b2006c05182c510e20b3c42582cb05c6035c084888e8147014402c80dd000e032c051801b115a131431486830242140c066862c8243120c25284a9079e2ab41e585cd01322c9c0368265007e06f40f84109922e0422065c0510196131431440cb8196006c003805101ba1a0c4658c5b0906182430d8d7f00e20304297893500d90376065805109820cc46d385270c52189c3048b23155a026406e8cbf18b6379c1e6806c81bb01446d38527155a310c19884c109062c9c06e84f90b3a2a0206ec931089200fc64740cb80a2032c6d38331164603741e78b7081bb014406584c1000e369c1988527155a0e0c0a38b271a4a0cfc167822312a1032e17a801b00b222b406e80ca8213006c45c40dd8c5e03363c2891113ce22e2065c0590147001c45b405980a2131402c409f866202366d385271ae9016630a8621000e006c5fa82cb0d060164028814b00a6120c1988da70a4e2c9c65d84fe80b301445fa82cb000e1854310801b00b20f742e481e307ee11a434140598296014c02c84830662369c2938b2716510166003801b0c2a18845fa82cb0d05014e26482cf17e9014602a8051059e2cfa028c05900360144003809f0146023426580528147032c06e80a3019903764428c9d1b62224a051cad1014602cc12840cb8196213a066c889114221ec2f083490211032e428836110822f0442140a390d22dec43b8bc110cd027e04f867f00b2006c0288007011b023406e8884813f2aac02a408d95a2032c36c808d06022b24437408d9082219c6708c5f0149016602a86150036052c162808d024e0164083859b07d20f6c5d7806c80b3023402c801b00aa04c427e8c3317ce048202cc0550c2a006c04f80a300b203340904131811a015430a801b1b6e0484051801b00aa02346db8121091204c40938007131e2912090c61503aa0484036413180aa03c6265814a8147006c204809e811b01540a584cb000e006c02880f100360144003808d10fe221467089c6811b0a1405181b5011a001c00d84d502261d744bc8af7026203764278c5301b904c63cb876106b217845e384e505b616ec0fd829f08e2008c002884517361c52089c79915ed032e06580f19166221c14488bf06da2b82065c0cb12ce1e643cb8979125e31fc317884f01bb32744cb40cb98a618bc3c289110aba0e24468887e8147028c02a814b0c2a26fc00385d9058a006c0288c5917c20ab417a80ab1b6e051c19e805d0cfe062c1928387072a0fb41f580cb01ba154c62981730c5e00443c584070c6610cc281855d02f503762ec8c5712ce0fec3cc87970f3a10cc319892f0cb2140c0bd862f0b16227c5a5884e81972284459894f117d028e1628055029618544df801b00a2001c02d81c301460a1462c83290225028e0e1805700b6006c48f80cd013e076c674859f0d05001e00380a30d4e032c09e833301ba070c1628c5905620a1461940dd814614d400380550c2a1a9c09e833301e2006c028852b0262058c3088bd7189e032c146826d10b203740c783d317fe11b4227807704fd037606e88b282c7006c306828303aa0f6c1b3413d800e006c028813d03262b440b141938036024a0b1c0a30a56032c00d800700a2058c0c9881910f6210443f87b50fd2219c14c8dd2832704c4051852b0196006c003805104da2b9c2388abd1499058e00381310146032c2818889108621a423880a4827b028c295801b000e014467841318196028c29a852b0d4e001c02a801b00a2267c33d88df044a2aac0988133858233c2098c3a30736058c3df40cb814614ac06540f18c1e12242458133038201b2051c00700aa)) (q (ReplayFast.packedGroup 6 0x85656e809283d331043164113812617840f482cd042a044c068800f05c2314c16c8be285c3024c2f082e10f2e218c16cc761125e178431782f5194a174c05582d910ba238442c42e18c9a024a089c093059a2d042f08ab9020228b408942cd80aa0b320f4c2c103d219ec3e742cd9572040451588b68413132c1044113913e213c45880d707c9013e13b8359009e044a128c05504a20412152c56704c5093e38883c10b0e36cc59d42158b0a0e7a084c17f01d9025e265894b0c120b044d18d0d062e042420e8ca5042e025c0c68db7157600442938214823f0bac08f8169049e171a0e7c07700e616020c7c34f124a233a0a4c50f14a5024e049887702921e14432805104de10843b8409390ca01444558b8f1226232c0498d7b0996228445f8851039e22ca0a4cb8f031e052445088cb10c9063e0c7814911420a942608877117e233c44a867f1629075629d867903aa03342d181de84bf14ec33c80cd047e097c21789fa831f063c152c3e3117e22cc54288ab00a221920a4c14907c622cc4ec88be8293052445f818f819e22e20a4c62b091e18b428788ab00aa03440f28cde80d3002417285e1054a019c0348895029221dc078886482930b94467830b04de1e2c49e80ab02920cc45ce414985121ad2034c5e100120b941aa886480cf178400482e5054a033c45f4009854a18542f081490c56019c166800900d21a0c0f08a87137e2a3c450406980121784152814900ce1f5416682cb166a0a2418f8051115500262ef82a50292019c0c782c5059e2bb400d82cd0bc20b8400d86150bbe01a40048503153a1424262886d16a60c2c137846f174224f2034c84700d220fa0c7c2a500ce006c16681490c2a17842ef8b350512282c1948d7b031e1554004884686530a9403385df15da006c0a482cd0bc20b8619f8344859b019c0a482a50712185400d85df15da22346bd8849114611e406b82e110de232c505862d059a1e2a170c8a308f22d4a033c149054a177c17083290712223400d80670cea0c84451800f03c22c0c437889911d22122194c5e10652006c432432982920b8415285e10bbe0ca41a2c8ab1116019c33a8321001e0784581886d1416225c5328846865311e41a281e106a219d4194435188f21f5418f43458aaa11e42ef880303621e2c13b8979001e0cfc0338b4115b10cfe23c83298f720c7a170c149054a1784432885d0036216c28483b5107a1544429806984de06c2004c0d702fe18b43c5878f0012196403442cd92f20b320c7ca0d0f560c7c423417180ee01cc05c83de829317840a4801b000e22fa0a4c2a50c2a17840a48421051211e426282e1115105262ef82a50c2a0ca419f892305c2063c33684c502e2188c05c807708ae041c60880ad089a16d40ec8aed03c605441f98149174e0f4219fc5e107c50ca60bd85e1117e0a941948615067e09bc431873f1af61cec4f2433f8c2a21d419cc8cb10c50ca645488b10c2a227c080832910ea1544190832f909e0ed444943298d3e218c6bd884e863f155454281b1077e1e2c13d827912f2001425942cd896e2edc00441bd859a06f2170c66d0c410a962f088b905c222dc309866d0c4213442f088b905c2184c45b866d0bbe248c311841f05ca364418f884b0bc222e400d88a50bbe0b8445b818f06820b9445682a510e10b862f088b905ca22b400d85df0c560ca4452833900ce0c8400782e10f1625e4197869d10950cf633a8b048673223c2f088b905ca22b400d8329114a0cbc1da884a865f178445c82e500360ca4309832f10be0b3c0de842315ad0cbe2f088b90c2621c4195c2c712dd0ca6456850911490c96069811501510c861608d5e863f00340a880b885e70b0459a427f83da09fa073c0e7187107b62d985b500d903fe26086790c4a14ec0f6823f01fe10fa152c2a50d390b76436883f05431f9c34e429f89821f2a14ec25d0f15068630b86770b6e068214cc5550aba0e92142c5650ad21aea13fc0d10c2a2f22128c8950aa61574446825104fe1e642f081d084ff26e42a9855d111a094443c861514320b1c4f6884284a30a0406883310906149c6d38921189e0d1404c422181a2003a10ec479162d058623c816083af1994331836906e503fe60a84af01fe09a20ddc005097906c628481a788f2297204fc2c3013d059e28a8aa0826b2fdc3d2412593da03be4ee899081d302cc07740d584f21cfa066c6071b4900d626184ae801f220430a8035001e03a4495400f824a21ec06688411932317c0d388190fd2219c56880b3136e1cbc39b88d512e61b3c379806b16f2054c06a800f033604d435d40e9819a326401a812510f619d433f888707ca21fa01ac879019a21040d3888101d221fc10e812510f603344208c9918be059c44288790f6a20643f4888704da00d20b3c879019a21040d388810c2a03a43d0887e819b2204066855110cd03364408615019a22141f084d1024a21ec4408615019a22140b3887910fe069c3da87e90c4219b4443855d063e075a0b3c4cf06350336137828d024a21ec0d388190fd2059c43c8ce5119e1d34066878b0042317c148416796822202092c22110f206c442081bb10ce059c4428125098236f41d08886824b08840dd8167110a339443381b1108221e40d3887f024a1e44350878704da006c1da887c82cf220411088790362) (ReplayFast.packedGroup 6 0x43e06382c3098e00fc5d58c09021d0ca62d98a448613183c1b742ed915e154c2ab8a03114d0b4e425835111490ae625f8b84827b04a409e41e3837e0cfa085c10d0216078c16942a5898e12ba12fc62f1175093e4578c4b0aaa006c453409789ce138c152850b0311018e32c824e801300240318615116d02161378af30d39018e309809300c6185445680970a12021455c8a2a812f021430a88a48013002413b800f001a103a004c0090c2602140318ab9012618546a38799012e1ad212ac2550da907a61848a108013021430a8009012f11e4452404b88f221b2004c04b00c6002404b41c192f2284a025c67b0c26024c1a083590096003a04bc613010a018c55c86570125018e04286130c2a018c12b81c106aa025c42c81e915ca212a04bc06303820d543098097081d07a635e86bf0852284a0f3c3550225075611981348383018c30980930c2a33f40e0884b03aa19e454c41d58c26024c30a8085114a226c36e8797125e07a445b41c1810a1854309809305da2292066c1ef0269018e26080850c26024c30a860700c6075409f888f1a8e0d3c3cb892f019a21c412f826f0a0612a40558bb503cd033606680630c2618540498085027e351c3cc89b9111e0d3c26086070c0a032419884a91a22212c06b89f10572003c0e68329079601b40e08d028663018c30981d50c2a024c042813f111e140c45b861317aa024a066c0630c26075430a8093010a04fc44780cd0a062f5445b425f869e21c413789b303cf2f34454403b8c0e2fdc01d805c83ab097c0ea406380c60b2c5af40638982079a016c02d00c5010e021833085c3010c1704285805a010c1424357808600b4220433b805a0d7a00fc02d0086007a197c02d008623620a6c02d0086053218fc02d13bd00960168024863700b402184a08043010c0168020822f00b40218116856b00b40218b12854b00b423f42a3805a2aca14cc02d0d25095601686908483010c0168ae8814f00b40534233805a1a2210cc02d0086231a0f8c02d00861aea0f7c043005a1ada0e8c02d00861a62032c02d008601920e4c0430d29062e02186b28093010c024418980861a5a0c2c0430d1d04d602186aa8213010c016856281d300b402189ac810b1854028885e81070acc41f40818532223203fc277110500ce120821880630e7c30784c7018e292a017c671026100b6400802d12e600bc01980311012006c3fa847900fe12f2018c0810ff200b44b988d5006200bc019855d138a12f2040c02d11aa1ff430a8031005e0b9440480810446283c3f64081805a25cc11987f0805b1ff430a802d005e1b1c04187ed010208241118ae50fca1fc45b587dc8103020c3f6872f0ffa1fe4040801b064219d43fa87e503c21fc45d18b050fb902063fc80830fda1ff430a880901021f94160892b166a03a43f840818ff220242ae80830fda00cc04287f1167602043a040e98066020c3f6867b0d922012042c7f9101215743fe8615006200cc0de8a9b0fb9020e36387fd006200bc04287f901d21f742a887e504de0adc37d86bf005e00cc25d84770aba020a074c02d005e0422042c7fd0c2a132c18d88051ac21f9448987e081070a9440440818dfa0a8a03fc5670aaa024c17287f880fb031c042836d007e0b0c0c4839f056a043a031c279142901861f8886e80bf0e4c0f781f103a60722023c22101a20742022c8b1065e22a200ec043003a1aa401e4043808a010c023805f00c2018c47180e90c9601f4414835706e225a43a7407d9062204403e80f1102901f6074864b102220c430a807d00fe04d440e808100a6088c406835701ae10d43a94081826a2074040883501d220c44108083104a034440c821106020d643cb86d1132220345728828810711c409a881d04de020441a80e91062020c287854d101a2b944148bb30d6a1d4a09ac0e9010220d4418881100fe0d3c61c818b0e1a1c2c06b82111222203440c86dd00a60d82040c8310102185411d881d063e20a4074807f01060dc42c787590d4204d2040c0e9102220c4040807f058a0b3c1658815101a20741a7826f06fe35dc38740e9902220c403f808310720cec172882901d220d4336826b101a0dc423c825481d303a440e883910620b94414833b0a1206144188811058a20541ae8368830b20c441c82e5105206141b28820830b2cd441840e9907220c433a88310c2a20444df881510720b94414833b121a03a40c24135810201fc1a7837e81bf00fc164818d03222eb40b7816d026a099406f404b863a182440d804b0c850dc62aa855d06750db61b6836f8d1606fc060436d818e1a2c0e18c2881d301f403f882108e6141407443698616375a1b2c519144e35721b0c0d110490d5e41488390aba2b4a1a8c50907690d1654f88a8867f0af436043318c5a145428986b286532fdc02e83cf01990c7e33c862284a3185412841a18c2e19dc0d082d90bde366a170c8010f9a232216cc6650cc60d941b940cb820e032a166cb0910150a9600d87f4810f0f2c04384aa84a31a0c4df422d812622f209ec09b166604b2089c0930bc2217c2a880970126044c09e82218c9a0a94327413d8f2e24bc09e41138126044c068800f03a21e643cb8979125e10e412841139126213c0b9864f01ae1e6411689b9115227c411040978126044c33f81e500aa095c04b800f027e)))) (q (q (ReplayFast.packedGroup 6 0x76421b875a825f05cc00d802508e6058c28c848f00122c0c32e8d7b01c204bc2e485c70c5a0f4c1ed860b0c1a16d43c587850c6625e43898497048613840558324825f06bc61f40b788e61e2c3c2878f0c661c4c32c849709c213a4535808f016d0476047812f023906a60348a2c832f155c41f8869064e13a20b9c1630126038428c8a2a82c722b42478163141605cc268884901c2065a0b9c48f02c6282c012847302e621720cbc1c1101d05ce0a58ad710dd058e00d8093091e034407083bd0f321e5c4bc892f14260a9c0d4414388060ffc0fb81d480c7007c00040458ace024a00fc0090f410006000805110c5000602288bf0286327444f80250772000443183551162040400f8a13109e019c26880630c99007e39d8979122a1e6438884970786007a031c79900c61e72000c001008a009445f80670fe5000602288bf0f321e5c4bc8761068a00042f3843b0ba100060a1889f008a00943cc86330326327445f83b902e625e41a2879d0cb21e6c3b688930fa206b40c2825b00020f5c38d872b00ce17fc43184650b0614142c58683150e058a000c045117e25e41a286330286327444f87d10012000400183c3032e0cea0d6c143113e01143cc8633193a22fc4bc834500121c741eb83c30932065e38882910202218c43a84cb1225064e1e2850d0e2105ce3cb87290f3218cc2888497025e13820a1c8630326130445b8143109e0114004814b044621d40b9873913721e640288c0e8327218c0bd8143008a0b8a077c0ef15c505ee16580090f11011645b8045028700246bd8862810b09240d640458012021419c82e5028619d400d810100890216172801b004a11e443a884f010a22c20a1c2e500360784080889f02f62c0c42782e51162006c01283b50d3e224c1908874817302e4335866900121a1a070c0fd0012050c04986751256018407e80090aa6065c55c8675199a003c1388301004a01a40c980e0832f006c049814398a2192c55c805902c904ee370821881fb059407180fd004a04ec26d84d70012065c1628069010218b40a1878b001e18cc1408205055a23bc4658ac0840b03f401280690276135c316878d0eca174c3b6878b0eba02043c2840309b60ffc20081b50b76008c2aa85690ee200b439681f108ca08e209dc19701fa2ae40348025010209140df81c30286003c070817105020bd447287b7040a0bac09d809906d60052122c197058a03f403480250102050c00780e1050227420cbc0690102018418588cf0f1a1d9413785d101fa01a4012819389ae1d7a07ec0fd0c56055600d868281fb055407e4165818a217207ec09300d203f40078bc10101055603480fd001e020400d81430049051e14c819682870bec38284dd01c103f600480fd121a034207ec55315720514071c8ad018b15742aa809300360092026c0c501c500e619680390c8d00ee31d853b028e08ac02e82690856169c0b2842f094a1214060803b01fa050c026881281fb169c0b2814700ba064c06380fd066e0e2c0eb8903120103de30584a881c70b24071409f807e0b0c0aa809e81cf190c53780f681171a0c0f04025804a216a031c63312f2018a012c02500121e84073888b004a022c44b8009114635ec42382450cda26fc125886c848b024c45180091af6211c12380e7804a002412240258116009408083550116009408088a501ce03c443640e79116022c012810105ca024c454830b04c601a420a408b81ce002448680090116232c436408b81160d3413780250f820acc049866d1152233c28e851f0a9e1e2c0dc81b70d6a0c7c09a42478566222a045c0e511460b942608093011619e433f88a9114a052c123886c8117002448640258012009444b890d004a225c04588a90cf219b433d88a30126222c15980e7908e0b3c1b6408b869621b401288970012229402988470c5a1e44350808b11460b9411180931116098c1cb80e7122d022e012889701160d3644582cb06d9022e0128897069621b4452862d0f221a843c786590f1a1d943c586ed00a6211c31587c106ee0c2c0bf87870702096412d8069011629242e8826f145e0d340db81fd01620a8c372858d087a01921b6c00914b2189a1a5c025112e089600488ca804b0094423820b801235ea012c009044a21b401288a90416228c33c89be8417089443680251152002410589bf00de19b444582b30125082e1a58583004a22a4112886d0012082c55c434b844a21b401288a9001a003c00481c10f3226fc336867b19c6024a012c22510da002448984cb11460b141b68d5f111605fc24782570f8218b43c58791141a0094350855f0ab60d2c0f8436d844a21b400489130996228c55c87d90c59089600487d711520894122c2cb0475089644589b70e5e1cdc46a86cf0de602cc37a873906f22fca0d0c281177d02e603b80730171049e33888b5048a068430b86450c8610c400d8a6f0bba03dc106822515fa0e343328363110601fc33881a10036229c23c824f115e140c1b6812706df265c426436d8f9a21cc21686b10e4e1d9426f8b2d01d213842e981190bca0d5a122c617048907e60fc81f706ad0a1e004828686d30024172839d0cda0cc44e6841e86cb03042564283850616d4308436185862b521afc06d09510d7633d82d08107020c43443519092035c0d54331801202e400885af1595) (q (ReplayFast.packedGroup 6 0x11400d84830146024c06e81c700b6015c0d480410896021c281813c808b011c0f08043000203840088069004a011433a80930c9a04843cc821d10dd011601280430002004402581f708f2104a021c043004a0b94049804700d2018c008804b0012088c0fa88568087011c00482e50906149c6d381c7025a04f42b785b3075a166a008c047050201642608011004a09fc5ac4011801a00240238059053e0b94049804512ce1e5c49784d50096130400081a90c5e140c17a814f0b6a215c02181cf0196041c04e8011010a241a021c00d0002011c02c82e5012601144b38797125e012c260862f061a0d3c0d48503029e06643cf86a10f361db43b0806905ae01cc3d78bc700861b9410740738bfe0dfc22f81750409011602c82e50089016602382f3001a011c0458059001a006c012800100961544616873b0d3a20f202cc85d0097011c00488cb008e076c02381e100960b94049804700d2016411087970ec224bc26080bf0002014c316862f0a060bd4039860d01ee2c9c3c082f080e7012c1728093008e01a402c82210f2e24bc05f80010c5e0bd400480730c1e030408f81d304060272039c04b05ca024c023806900b208843cb892f017e000431782f50c5a140c3cc8979137200942608053001212a459384790ace01dc03a80730b3602741e981cd097a086406b89b480ef002407e8077011d03f60d28010809702fc0aa804700a602fc000802503ee1e2c07e8145004a21a4025886f02be20fa05fc04700a6002407f80bf0cda024c034800704421e644dc8351010605161378b39004902fe0f08047817e00840008063001a011c416866d028a154c0a582e904d6191417a816b0b2e21ba0b5c0210002003406880250a0a05ac012850508e6283441f826f0c06320c37985b90525052e02380bf00420004336882d001a2c0c00482d10c45011e05f80210002018c06880470cf60c740734047808e215c05f80210002011c049800d01a20094239814b0aae040c429414b817e0084031885d008f024c05f8021000201a4006806301a200942398319008e2ae43cc8797032e26e411981b50a1a144428287c510de06ac06c80d504de0c1c57f81d4817f0344121888902960004031800d10d6072c04980bf03ba21640048238839721640a5800100c619b40688ac1001a21ac137802504d62a0c0ca414b829621ac13782431112233c3c280d104ae1dc20a5c8590486222406880250296072c44c8a850f1615444bc825701fa1be2121c6a310b1072e1728093069e018c01084cf15060ea20dac093004a08cc4bf879f0d421e644dc86ed069e090c43783510396289416781cd036a27f41bd4243804a095c049823312fe1e644bc84b70012141411ccd7b150508ce44485051119065e0688257004a0024119810310de35ec0cb423380122224118cd7b02d508664b88d31056d065623c8194840b13042d441f7950a18bc437830b111907d63f98797125e233c42940a18a0a1fcc3cc879d0c6625e432c8711078202820ecc02100c622b423985050e62212c00481c99af6217a08cc27102321ad46cf417982f20d4c1be41c5801e220a0e0c40307fe07520d7c275014d06b62228218831f0c5c14082af05560af40e2414f81821f7c0a74025804a229a0c1c46b11bd01e603c818282e7185c33b826716c60b642f78010821f030449a814e813f00dc263809f021d058e0108000829f03041af412f98360dca091c15106d1047659a835d03c1043635a8240816f02dc031410584de2de207cc3ff0a1a137a05cc88f016f0b9404980a98bc2063a047c4590a6e0bba010c62b091e008417284cb011e02dc0078093017202a443485e1178102a6247802105ca02dc05c800f04221e5c05440b98c56123c01082e50996023c05b867f06aa02e407ac00f0462024a05bc48f01a202da05cc7ad10e102de01082e5004a052404940a9812601a4023408f8012244c08940218042038404781730036009423981630a3218b43c5878f0c6625e432c80a909a20b1c23b84970b16034c0558175021902a628c862d0f1625e42398cd68143161c22f89cf1675023e0108173003600940b180e110e211cc28c8a850f161e143c7863312f21c4c32c8933092e0a2c2b0847709c2162c520814f0d6a16ac08e827304a900860b980210142123c070801b004a11cc0b1851910061e2c3c7863312f2196424a85870782117c5ff83d301e900860b980a1091e038400d802508e6058c28c8021051a0c84034862d077e1e2c3c687850f1e18cc4bc87650e2619644998497092a04142708a6b08320e9c05b808f0d861b142e9823303ea0722010c1730142038400d802508e6058c28c80a902d618b43c5878f0c661bb432c8497092a13a441f8021102d02a65768172814305cc19e80091af603840b1817309a2006c01284730a320024050860b0c1a16d42d9862d0f161e143c786330e2619644f4828b09c22ecc05583c1022a117c07c80a881432c0c070816302e61544097801b004a11cc28c848f001218ac05c85ef0be200440d6836707b6048c5ed8ce519ce1e143898a2909c205d405041ad82e618ac004848f025e2c0c05c85ef0be2004407081630aa2006c01284730a3212340e3861119ca339c21b878b0f0a172c4bc871307a628a425a84e102ea034c050c115014102e600d80b90b8e) (ReplayFast.packedGroup 6 0x2cc201dc03b183d027e02d841a80df01bc04f401389aa004a00ac4d50029028626a8410804b13fc012409d89f2009204dc1290049025e2058024812714c4012408f88120092046c5350049022e2b78024810f14b401240858a560092041c52900490206293802480ff026c012407d8906009201dc03b17bd01de26380de80bf0e3c02f407388e603e2037c4cd00f9008e011832e809b131c0264069897e0dd2000c0010215019e000824e80c7000417640618002049a02cc00104bd015e000807e80ab000417040518002341a025c00105a9011e0008860808b0004457404180021f32013c001112100860008684803f000445d401d8002227200dc00110e50046000884c801f000445a400d80020dbc44140098002292445d400788d60fca000c01d000e004433a800f00220c84172864b00120a2400f800d000208ec1658020801f2c14008400d804e192c144801106420034007867505ca006c004801f000208ec16580e705ea01042f9883c804f192c144801106420b94006800f00c20cf44cb883e80430b940b2401f801a003c01080e1108a21ac01389fe803b001c008800d003a007c0008021008a0d540f38c96808b001c01087bd01260034007801101c222644c887990f2e1d744dc8979125e2d3c1818b51031204d45a08717108a2a0c25d89ff05760eac18f83c7033616ea00fc011001a003c067831900de046a00ec01d003e015455c82570126003456e800e8083265c422401d80960002003c0070022003400e81e503c22cd433a82cb0265007600e82e51159007600884c5003a0034642401d80220024312867f1159001e0038011001206f2003c58300220034007800900820114003867b03c2011c1a083590039011e012800d001e09dc150883c808b003400782770b0600040228047003606c40124047801a003c049812510950116008800d001e078459a86750582046a020c17b002100761ce822c80230034007800900820114023801110d20204031884301ae0074444890d059a08b400d80250cda11dc000802784221cea00ec0d70be61a7c059851705fa0bfc00e80ea8023009c116800d0022006c0128479008e373a008c045008e00340078041004e08b400d802500b20bdc1a1805715a20024381870f0e8e1e2c16f8b2f026e07a41bd825b04b2243c000866d02a20cc40628479083e177c008826b0f5603a41ab81fb0546141c028831b07aa111a008c027045a00340228059001e0bdc00d80250f16243c00840638416015a013c04500b2003400782f70686011c56880c5132203bc3cc87970f3e25b406d80d914121c04350802705be067c4bc814c80b3011c006800f0686015c568804500120164116801b1af60b7202cc04700ae01140048d7b0105015e02b8857008e214c023800d001e006c0228343004a2b4417b847900b200042848dd080b3006c01284790f5e011c0208165001a2b44007866d03be140c0864051822e014202bc00d001e010408d804780120cac023405380360092023c047001a003c4258cef10be003400782770012232c02a84231351014604b850709c5013e2e981f90ba1011e020800d001e013c0288047000204040108889126e1e2c4dc85511b95011e027855100a2095c02280c5001a003c0238845142e2222023c04f001a003c0288257008a031400480470d5e188c3368214808f014401280450a0a013c0208551001a003c12b80c500a608b433680e705ea09dc02386b50f56329c1204053808a18ac06280670141014600d8007009e01041288112809f013c020801b000e022a027c551044a003402280c5004a003c41e804788f2265a022c04700820034007804501ca006c012847905f100460088000808f0104049800d001e22341a4804501ca29343cc89b906290116020885d0082082c424404180c600840208045008e21ac07880630097008444d404780c6008402080b7111101160238041808a0024465804505ca024c031800d001e0104029826d15a2014401286dd0f321e5c4dc8211169901160228b3510bd0116022800d001e018c1728093058e012c17d804f1085012e172800d008a0b1c00780630126012c41e89ed15e210e2025c843127227b2022c2e5001a03d4429404180c602e44384011801a00243368122801b004442f8045001a0a34020800900960344012805701022224119823080af011402582e90d4609840b1404b808200440bd888e808b0034008800900c602e4010867f008a1a8c1658b54808b0114006828d008e1304025808d16b1012e012847900220034172809304de1ad43cc813f12cd011e031802110b10116006806300222b9405c400d80820034008888e801b0034008820910e100360208011111e01a400480450126011c003800d004a21bc3f983e10f32097441f4047808e0b0400486270002008400884c51135011e0088870808b004433a8363050d0106022802100020034031804101a2009400880e303b221c2022c0410022226a021c13b03f90106008885f008a08b400d8011008622b400484c5121a129c3368040808b004402188ad00120acc0e4884a808700441bb80090982018c05c88711226217a020c2d3000100460238041040e010400380250086004402580470012024c55c811d037a214c23c810310ad010602180110096011c00080e1098a))) (q (q (ReplayFast.packedGroup 6 0x7c022822d00ce006c0118041091e086c32685eb004a1e2c3c6875d0dda1d941378a690d6a06c400481f103a2019423d847d0d861c9437280a7036e0a5c2dd8293080a0c4418985d701222e2c03d4025845a019c326801f008a006c0208a690211008e116801b07fa007a004c2b506b607ba000c001001100860008058803f000400f401980021762005c92f0ec2059c3168b7f0ba2144c0c4840309b2002a009c1b7051e0c7c39f400d800e0b2402f40078002007c00d801d000e00340294007845a007400d802b0f2e001c5ae878a801b09bc07140078002007c02080fb000e29a410081ac800f2dfc3e981848003011c007800700ce01140008013003208b4029806108f2237c18e805b001900660038013008a00042f089e70f321e5c3ae89b912f21d8462a85d300320b2401f805b098e0134225805d0782099453b85ba8033019c02280410002004406b89ff0d3a2abc23e8093000a00e40cf806b0035004e0338045000200742388013045a014c017801b0a0a09bc54b80a50e7e1af464183d300221cec3a8891d07820b2401f8589017d004e00e8471008a192c1f280e701ae006c01b8010800f001c2668018800f00840008173045a006c33e85e1000e004c29d84790ace206c06240078022035c137801d016611c439f86031352001c39d86f301d20d640a98297052a084c0214021800219f4098401980020264034401592ce31542a980dc8027000433e853b103601f4046823f045636bc46f80250775001e6d485d28003001c00a80010026006c00e80190e761d44029801d008e11cc022850504de019c5098bb30966004422f83d3007e0fcc1e08c828033014c022850508e6009c48a80630ac21254375805308e600645be8022802b0054007401983720c1c51240158026001c0298001003a009c00d80b9002a0d040e282f7038a09bc2398041016e02bc39f87710d62046405186f70e761cbc3748765016a064c4f78029019606e411e844301990056337803b0171004e023800f002601140038053000200742828473004e019c5068011007e0b0c5d78015038a015c669873f19060f4c3a883c10e862eca00ac2c306460a040b88c77055202ec14d80ad07de2e92009c04700020074003805308e619bc19a801300ae009c0e2873f0dee27c4008800f099a001c3378335002602e4161803f02222602009c0190cde014c19182810c8a150410f8089174a085c1b580130029002e010873e800f001c11685e10002002c3cc879712f21d842e885d3003a0114020806708e20f94259873f012a068c002406388e614442f64007845a001c0008027003a17840e28471135e1e6402b86b4809f014432740078002001c00e801b16ba1e64005c22d00a22932003c00f06460a040008007030202142818541041a08b400e85e10f4e159c3cb87290ec201cc2e981f3010d001e000822d0bc2014400e847100820c8c52684e50f321e5c02389790d6a1d8400385d30022068c06b800b000a12e2003c281058631dc01f82a9175e033c11480bb0b9a0f6c1e480068077185c1f785ef03ad008613981ae8003003c000803b00ce0304303846f0c16008400d804703a6172c1e98a96800300ec027800f0042006c13780530c2e11e403381951472034c06b83d3008e004401f84c702722cdc1e5807502ee304405e8141000100ee027853b0f660e4425f803b095e0f3c2ee404f8042006c137822d00a2178452689c90f3226e44dd80d9149a1e5c5b687610082174c11a804b833e051a01ac097011500c6087805c8043008411680310a76307c5ef866f01e627ec217842b0572031c01a4031806224ec02580c701d6011a025c0310a060114010822d00a6009c1da8010806303cc02580c7006203bc04f805c8097008411680f3008a014c013801100ce1a7423c8741142e1b3c0e28d8506460a04055809f05560abc02e804b037e0f3c1b24021804e0d3c52684e50f32011c4dc89790042013c1848384809f14ec1fd801117ca180413d8279009e154c2b3807d0139013e06b8041037500862f08027069e29343cb87610f3e1a843ce8659008e13941fd864b008a008402786450a06024c49d855700c60044063836080c705fc2c685fd06fd013e022834f00820bd4191837d02f207140be804f00c503be1e782a481d70ccc1b040e982ba056a065c0410ba2050c2e940c58196071202dc0c50a86016c19682bf018e00e43f540c58a86006c06283cf098e11bc25780ab01ce018417a831d01460712073c22d1a16279a072c3cb065101b61cf8c2100d9038e28783ae81c3094c2fc824d034101de2da8a5080bf131c026803f031a017c0c840698cfa01a4213818307e901a633e8d590c9209942a0405f975a05bc0b6806900ba01dc02f8d8e81b7036c06c8054817f11e42828463092e034c1134099831a176433e80bf0bba10ac04c40bf84ca08ac6ac408b8116027204cc67d0a8216c2043c47300821ca405f8b6f038a045417840838106021c02e4015802a0262042c0850301037e3cb87f2808708dc02140dd87f60272068c015002602ea067c3b1042d02363218641011a237a065c0571705009604e8caf0049018e049807d004a018c08a8c130ca103162638948817f1ca405f840309bd02fe394873f16de09f408b40b98cde185c0978666816f05840e240a384e2) (ReplayFast.packedGroup 5 0x5cc013805f005e002c00c800d002e16d402581d3004605dc0d985cb1a0602840f9877d000207ac17a83e700620172005c01f000e01042f185e500160074239850f0c5a1e2c3c2863312f21c4c0d3827904f600541e180db005a004c02a4015803e001c00e850f168d004e14281bb0049002e00480070006003c2ef8013004e011c03b80c1008611e4008805f00c200bc2588045009a12fc006803d0a72002c01940138006003c0b9801a8013000c30b800e800f014c001c01f045a000c004801f0082000c11685e1000e009c028804f130e01642724007803e015c0e2822d0bc2000c0908045097e00ec0234003803e010411685e100ae07140178007004e0144027898709ca1e643cb84170eba24bc3b087a90c5e174c17a830f03e6062c02481690dca1c6411781fd000603540ce85bb09220f1a003c04700ae0714015822d0bc200e402d8045001e0084015802f002a004c01f802900460edc041809b1b6e16cc01a83db006e001c2e24039801e015c0e28039008d015e00f8041045a178457b83590f2e0b6c4c384e5125e1d8420b862f0606174c182813503f60c7a012c01f0a1e11cc01281568037014c022801b00c20054008401b803e014c022850900c2069c008801b00ad018600f829d1509017e00f81c500ae04aa02dc01f005e007428c89d9130e1e341a081fe80b31e643cb851509b21ad449780d504f61ea40e0403b805e016401d853900bd00e603e802f0056008402c803b0072018404780e4807300e402d400781c2001a030c06d000d017e087800680b7063c003405983c6001a026c1ed000d012e1418006808701bc003403f867e001a01ec0c9000d00ee038800680730d1c00340379afe001a019cc8d000d00c660b8006805f0a04003402b862e001a014c1c3000d008e0df800680430af4003401b800e0afc18b8053124e0d8c0d0841d00660ac41cc80c3030e034200ac037000d004e003807f037e0b9a006c007097e053a005c007038606fc5fb8030800f001c013801b003e233c3c2800b004608b2005c007004e006c054801e800f001c0078173004100260a4801c800f08b400d8041003e001c2f0800a800f010400f8047000e004c116800f0036160c006801104de0ddc03e80810bc2035c014820114d2002400a86a50dae1d8c01e86cb0dda26e4058807901d900a613787990f2e26e435a876116da0414035847d0096174a011c02300a5002e00580de804b056426f402388f2286a010c045003e004c0298509003609bc0d34013808a006c00f8041000e123c01187990f2e1d74497802116fe2d445518049026a1c6400985bb04de2db41e34023800e)) (q (ReplayFast.packedGroup 2 0x104003800b0002007428780e30c5a09dc13c827b0f161e3431989790eda1d9400a85d30ba20f0c1e28401000a00b4371872d041e17fc3a484648003001c0078003008e11e4021801100c201140b9802700be00bc0008bf70a7200a4019804d093a12c2000c0030012003c0038479008e010c0088061008a) (ReplayFast.packedGroup 0 0x3e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475905 : (runProg 6 (evenMask 217) (s2475905,get4 s2475905 0) p2475905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h43 h44 h50 h52 h53 h56 h58 h59 h61 h64 h91 h100 h107 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u114 := (R u50 Z2541 50)
  have u116 := (R u52 Z2647 52)
  have u51 := (R u56 (R u52 (R u50 Z2648 50) 52) 56)
  have u60 := (R u56 (R u52 (R u50 Z2658 50) 52) 56)
  have u20 := (R u56 (R u52 (R u50 Z2660 50) 52) 56)
  have u117 := (R u53 Z2700 53)
  have u54 := (R u56 (R u53 (R u50 Z2754 50) 53) 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u49 := (R u57 (R u53 (R u50 Z2493 50) 53) 57)
  have good : Claims4 f s2475905 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3973 u60 60),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1035,(R u53 Z1866 53),(R u57 Z2928 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4084 u51 51),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u121 Z1249 121),(R u57 Z2083 57),(R Z3311 u120 120)⟩,⟨Z566,Z1488,(R Z2328 u125 125),Z3591⟩,⟨Z760,(R (R Z1613 u28 28) u64 64),(R Z2434 u107 107),Z3866⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3993,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1095 70),(R u70 Z1938 70),(R (R Z3099 u116 116) u122 122)⟩,⟨⟨(R u65 Z408 65),Z4122,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1303,Z2156,Z3339⟩,⟨Z616,Z1513,Z2346,Z3651⟩,⟨(R u1 Z806 1),Z1638,Z2475,Z3897⟩⟩,⟨⟨⟨Z188,Z4018,Z188,Z188⟩,(R u71 Z1139 71),(R u7 Z1976 7),(R (R Z3205 u122 122) u125 125)⟩,⟨Z457,Z1414,Z2261,Z3390⟩,⟨(R u70 Z670 70),Z1534,Z2371,Z3724⟩,⟨Z876,Z1693,Z2639,Z3921⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z4045 u20 20) u60 60),(R u7 Z286 7),(R u7 Z286 7)⟩,Z1191,(R u56 Z2019 56),Z3257⟩,⟨(R (R Z525 u91 91) u107 107),(R Z1451 u61 61),(R Z2299 u61 61),Z3519⟩,⟨(R u71 Z717 71),Z1563,Z2390,Z3803⟩,⟨Z983,(R Z1798 u107 107),(R u56 (R u53 Z2808 53) 56),(R Z3945 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3977,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1055 u69 69) u117 117),Z1883,(R u121 Z2938 121)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4091,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 Z1261 121),(R u121 Z2107 121),Z3317⟩,⟨Z574,Z1493,Z2332,Z3613⟩,⟨Z772,Z1619,(R Z2457 u44 44),Z3875⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3999,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1102 70),(R u70 Z1946 70),(R (R Z3104 u116 116) u122 122)⟩,⟨⟨Z417,Z4138,Z417,Z417⟩,(R Z1317 u122 122),(R Z2166 u122 122),Z3353⟩,⟨Z625,Z1518,Z2357,Z3683⟩,⟨(R u65 Z826 65),(R u1 Z1653 1),Z2483,Z3902⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4024,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1148 71),(R u71 Z1988 71),(R Z3210 u122 122)⟩,⟨Z466,Z1418,Z2265,Z3433⟩,⟨(R u70 Z677 70),Z1538,Z2377,Z3739⟩,⟨(R Z896 u114 114),(R u100 Z1720 100),(R Z2643 u116 116),(R Z3927 u51 51)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4050,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1213 u120 120),(R u100 Z2042 100),(R Z3261 u125 125)⟩,⟨(R (R Z550 u28 28) u44 44),Z1466,Z2303,Z3563⟩,⟨(R u71 Z726 71),Z1575,(R u43 Z2395 43),Z3827⟩,⟨(R Z999 u116 116),(R u100 Z1834 100),(R u56 Z2815 56),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3981 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1063 6),(R (R Z1904 u69 69) u117 117),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u1 Z377 1),(R Z4099 u60 60),(R u1 Z377 1),(R u1 Z377 1)⟩,Z1277,Z2122,Z3321⟩,⟨Z578,Z1499,Z2336,Z3619⟩,⟨Z787,Z1627,(R (R Z2461 u44 44) u64 64),Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4009 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1113 7),(R u70 Z1951 70),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z433,Z4145,Z433,Z433⟩,(R Z1321 u122 122),(R u43 Z2185 43),Z3376⟩,⟨(R u6 Z644 6),Z1523,Z2361,Z3708⟩,⟨(R u65 Z835 65),(R u65 Z1675 65),Z2487,(R Z3906 u20 20)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4031,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1155 71),(R u71 Z1997 71),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z473,(R Z1422 u91 91),(R u100 Z2269 100),Z3443⟩,⟨(R u7 Z694 7),Z1543,Z2381,Z3759⟩,⟨Z925,(R Z1744 u114 114),(R (R (R u53 (R Z2721 u49 49) 53) u54 54) u61 61),Z3935⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4057 u51 51),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 Z1223 57),(R u57 (R u43 Z2067 43) 57),Z3294⟩,⟨Z555,(R Z1479 u125 125),Z2313,Z3569⟩,⟨(R u71 Z732 71),(R Z1583 u91 91),Z2411,Z3833⟩,⟨(R Z1003 u116 116),(R u100 Z1847 100),Z2850,Z3957⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3987,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1086 70),(R u6 Z1918 6),(R (R Z3050 u91 91) u107 107)⟩,⟨⟨(R u65 Z399 65),Z4115,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1295 u28 28) u58 58),(R (R Z2141 u44 44) u58 58),Z3328⟩,⟨Z596,Z1509,Z2341,Z3641⟩,⟨Z792,Z1634,Z2469,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4013,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1126 7),(R u7 Z1968 7),Z3198⟩,⟨⟨Z443,(R Z4157 u51 51),Z443,Z443⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3384⟩,⟨(R u70 Z661 70),Z1529,Z2366,Z3716⟩,⟨(R u50 Z863 50),(R u65 Z1682 65),(R u52 (R u50 Z2557 50) 52),Z3913⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4037 u20 20),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u56 Z1172 56),(R u71 Z2003 71),Z3244⟩,⟨(R u43 (R u27 Z490 27) 43),Z1430,Z2281,Z3491⟩,⟨(R u7 Z701 7),(R u27 Z1547 27),Z2386,Z3764⟩,⟨(R Z945 u91 91),(R u100 Z1773 100),(R (R (R Z2800 u114 114) u117 117) u120 120),Z3940⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4077,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 (R u27 Z1231 27) 57),(R u57 (R u43 Z2076 43) 57),Z3302⟩,⟨Z561,Z1483,(R Z2323 u125 125),Z3575⟩,⟨Z749,Z1590,Z2422,Z3840⟩,⟨(R u53 Z1019 53),(R (R u100 Z1851 100) u116 116),(R (R Z2856 u117 117) u120 120),Z3963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z3974 u60 60),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1041,(R u53 Z1869 53),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4087 u60 60),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 Z1251 121),(R u121 Z2096 121),(R Z3314 u120 120)⟩,⟨Z567,Z1490,Z2329,Z3593⟩,⟨Z763,Z1614,Z2435,Z3868⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3994,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1097 70),(R u70 Z1940 70),(R (R Z3100 u116 116) u122 122)⟩,⟨⟨(R u65 Z409 65),Z4132,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1306,Z2161,Z3341⟩,⟨Z618,Z1514,Z2348,Z3661⟩,⟨(R u1 Z809 1),Z1639,Z2477,Z3898⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4019,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1142 71),(R u7 Z1977 7),(R (R Z3206 u122 122) u125 125)⟩,⟨Z459,Z1415,Z2262,Z3412⟩,⟨(R u70 Z673 70),(R u27 Z1535 27),Z2372,Z3733⟩,⟨Z882,(R u50 Z1701 50),Z2640,Z3922⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4046 u20 20),(R u7 Z287 7),(R u7 Z287 7)⟩,Z1194,(R u56 Z2025 56),(R Z3258 u125 125)⟩,⟨(R (R Z526 u91 91) u107 107),(R Z1453 u61 61),(R Z2300 u61 61),Z3521⟩,⟨(R u71 Z720 71),Z1564,Z2392,Z3805⟩,⟨Z985,(R u100 Z1827 100),(R u56 (R u53 Z2809 53) 56),(R Z3946 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3978,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1056 u69 69) u117 117),Z1889,(R u121 Z2942 121)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4093,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1263 u91 91),(R u121 Z2109 121),Z3318⟩,⟨Z575,Z1494,Z2333,Z3614⟩,⟨Z777,Z1620,(R (R Z2458 u44 44) u64 64),Z3876⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4000,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1103 70),(R u70 Z1947 70),Z3158⟩,⟨⟨Z421,Z4139,Z421,Z421⟩,(R Z1318 u122 122),(R Z2167 u122 122),Z3372⟩,⟨(R Z627 u69 69),Z1519,Z2358,Z3689⟩,⟨(R u65 Z828 65),(R u1 Z1655 1),Z2484,Z3903⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4026 u51 51),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1150 71),(R u71 Z1991 71),Z3211⟩,⟨Z468,Z1419,(R u100 Z2266 100),Z3434⟩,⟨(R u70 Z679 70),(R u27 Z1539 27),Z2378,Z3749⟩,⟨(R Z897 u114 114),(R u100 Z1721 100),(R Z2644 u116 116),(R Z3928 u51 51)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4052,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1215 u120 120),(R u100 Z2048 100),(R Z3263 u125 125)⟩,⟨(R (R Z551 u28 28) u44 44),(R Z1476 u125 125),Z2306,Z3564⟩,⟨(R u71 Z727 71),Z1576,(R u43 Z2399 43),Z3828⟩,⟨(R Z1000 u116 116),(R u100 Z1840 100),(R u53 Z2820 53),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3982 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1065 6),Z1905,(R u121 Z3026 121)⟩,⟨⟨(R u1 Z379 1),Z4100,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1291 u28 28) u58 58),Z2124,Z3323⟩,⟨Z579,Z1500,Z2337,Z3620⟩,⟨Z789,Z1628,Z2462,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4010 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1116 7),Z1952,(R (R (R Z3182 u54 54) u61 61) u64 64)⟩,⟨⟨Z437,Z4146,Z437,Z437⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R (R u43 Z2191 43) u44 44) u59 59),Z3378⟩,⟨(R u6 Z648 6),Z1525,Z2362,Z3710⟩,⟨Z840,(R u65 Z1676 65),(R u121 Z2528 121),Z3908⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z4032 u20 20),(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1156 71),(R u71 Z1999 71),(R (R Z3235 u61 61) u64 64)⟩,⟨Z474,(R Z1423 u91 91),(R Z2272 u107 107),Z3445⟩,⟨(R u7 Z695 7),Z1544,Z2382,Z3760⟩,⟨Z928,Z1746,(R (R (R u53 (R Z2722 u49 49) 53) u54 54) u61 61),Z3936⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4060 u60 60),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1225 57),(R u57 Z2070 57),Z3296⟩,⟨Z556,(R Z1480 u125 125),Z2315,Z3570⟩,⟨Z735,(R Z1585 u91 91),Z2412,Z3835⟩,⟨Z1004,(R (R u100 Z1848 100) u116 116),(R (R Z2853 u117 117) u120 120),Z3958⟩⟩⟩,⟨⟨⟨⟨Z35,Z3988,Z35,Z35⟩,(R u70 Z1089 70),(R u6 Z1923 6),Z3084⟩,⟨⟨(R u65 Z402 65),(R Z4117 u51 51),(R u65 Z402 65),(R u65 Z402 65)⟩,Z1296,(R (R Z2143 u44 44) u58 58),Z3331⟩,⟨Z599,Z1510,Z2342,Z3642⟩,⟨(R u1 Z795 1),Z1635,Z2470,Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4014,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1127 7),(R u7 Z1971 7),Z3199⟩,⟨⟨Z450,(R Z4165 u60 60),Z450,Z450⟩,(R (R u27 Z1348 27) u59 59),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3385⟩,⟨(R u70 Z664 70),Z1530,Z2367,Z3718⟩,⟨(R Z866 u20 20),(R u65 Z1684 65),(R (R (R u50 (R Z2566 u49 49) 50) u54 54) u58 58),Z3914⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4039 u20 20),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u56 Z1178 56),(R u71 Z2004 71),Z3245⟩,⟨(R u43 (R u27 Z493 27) 43),Z1433,Z2287,Z3500⟩,⟨(R u7 Z703 7),(R u27 Z1552 27),(R u43 Z2387 43),Z3775⟩,⟨(R Z950 u91 91),(R u100 Z1775 100),(R (R (R Z2801 u114 114) u117 117) u120 120),Z3942⟩⟩,⟨⟨⟨Z315,Z4079,Z315,Z315⟩,(R u57 (R u27 Z1232 27) 57),(R u57 (R u43 Z2078 43) 57),Z3303⟩,⟨Z563,Z1485,(R Z2325 u125 125),Z3578⟩,⟨Z752,(R (R Z1609 u28 28) u64 64),Z2424,Z3841⟩,⟨(R u53 Z1022 53),Z1852,(R u56 Z2869 56),Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3975,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1053 u69 69) u117 117),(R Z1874 u5 5),(R u121 Z2936 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4088,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 Z1252 121),(R u121 Z2098 121),(R Z3315 u120 120)⟩,⟨Z569,Z1491,Z2330,Z3596⟩,⟨Z769,Z1616,Z2439,Z3873⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3997,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1099 70),(R u70 Z1941 70),(R Z3101 u122 122)⟩,⟨⟨(R u65 Z411 65),(R Z4134 u51 51),(R u65 Z411 65),(R u65 Z411 65)⟩,Z1307,(R Z2164 u122 122),Z3351⟩,⟨Z619,Z1516,Z2353,Z3670⟩,⟨(R u65 Z821 65),(R u1 Z1644 1),Z2481,Z3900⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4021,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1144 71),(R u7 Z1978 7),(R (R Z3207 u122 122) u125 125)⟩,⟨Z460,Z1416,(R u100 Z2263 100),Z3417⟩,⟨(R u70 Z674 70),Z1536,Z2374,Z3735⟩,⟨(R Z894 u114 114),(R u50 Z1710 50),(R Z2641 u116 116),Z3923⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4047 u20 20),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1200,(R Z2033 u36 36),(R Z3259 u125 125)⟩,⟨Z527,Z1455,(R Z2301 u61 61),Z3524⟩,⟨(R u71 Z721 71),Z1569,(R u43 Z2393 43),Z3806⟩,⟨Z991,(R u100 Z1829 100),(R u56 (R u53 Z2810 53) 56),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3979,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1057,(R (R Z1901 u69 69) u117 117),(R u121 Z2943 121)⟩,⟨⟨Z368,Z4094,Z368,Z368⟩,Z1269,(R Z2112 u107 107),Z3319⟩,⟨Z576,Z1496,Z2334,Z3615⟩,⟨Z784,Z1625,(R Z2459 u64 64),Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4003 u51 51),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1105,(R u70 Z1949 70),(R (R (R (R Z3179 u54 54) u58 58) u61 61) u64 64)⟩,⟨⟨Z424,(R Z4141 u51 51),Z424,Z424⟩,(R Z1319 u122 122),(R Z2168 u122 122),Z3373⟩,⟨(R Z628 u69 69),Z1520,Z2359,Z3691⟩,⟨(R u65 Z830 65),(R u65 Z1670 65),Z2485,Z3904⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4029 u60 60),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1152 71),(R u71 Z1993 71),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z469,Z1420,(R u100 Z2267 100),Z3437⟩,⟨Z686,(R u27 Z1540 27),Z2379,Z3756⟩,⟨Z898,Z1724,(R Z2645 u116 116),(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4054,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1216,(R Z2061 u120 120),Z3291⟩,⟨(R (R Z552 u28 28) u44 44),(R Z1477 u125 125),Z2309,Z3566⟩,⟨(R u71 Z729 71),(R Z1581 u91 91),(R u43 Z2401 43),Z3829⟩,⟨(R Z1001 u116 116),(R u100 Z1843 100),(R u53 Z2821 53),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3983,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1069 6),(R u6 Z1912 6),(R u121 Z3027 121)⟩,⟨⟨(R u1 Z382 1),Z4101,(R u1 Z382 1),(R u1 Z382 1)⟩,(R (R Z1292 u28 28) u58 58),(R (R Z2138 u44 44) u58 58),Z3325⟩,⟨Z580,Z1505,Z2339,Z3632⟩,⟨Z790,Z1629,Z2464,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4011,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1122 7),(R u7 Z1965 7),(R (R (R Z3183 u54 54) u58 58) u61 61)⟩,⟨⟨Z440,(R (R Z4155 u51 51) u60 60),Z440,Z440⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R u43 Z2192 43) u44 44),Z3380⟩,⟨(R u6 Z650 6),Z1526,Z2363,Z3713⟩,⟨Z845,(R u65 Z1679 65),(R u121 Z2529 121),Z3911⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z4034 u20 20),(R u70 Z276 70),(R u70 Z276 70)⟩,Z1158,(R u71 Z2000 71),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u43 Z481 43),(R Z1426 u91 91),Z2276,Z3446⟩,⟨(R u7 Z697 7),(R u27 Z1545 27),(R u43 Z2383 43),Z3762⟩,⟨Z931,(R u43 Z1757 43),(R (R (R u53 Z2724 53) u54 54) u61 61),Z3937⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4061,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1226 57),(R u57 Z2072 57),Z3297⟩,⟨Z557,Z1481,Z2317,Z3572⟩,⟨Z739,(R Z1586 u91 91),Z2416,Z3837⟩,⟨(R u53 Z1011 53),(R (R u100 Z1849 100) u116 116),(R (R Z2854 u117 117) u120 120),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3989,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1091 70),(R Z1926 u54 54),Z3085⟩,⟨⟨(R u65 Z403 65),(R Z4120 u60 60),(R u65 Z403 65),(R u65 Z403 65)⟩,Z1298,Z2150,Z3333⟩,⟨(R Z601 u5 5),Z1511,Z2343,Z3644⟩,⟨(R u1 Z798 1),Z1636,Z2471,Z3885⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4015 u20 20),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u7 Z1129 7),(R u7 Z1973 7),Z3200⟩,⟨⟨Z451,(R Z4166 u60 60),Z451,Z451⟩,Z1412,(R (R u43 Z2196 43) u59 59),Z3386⟩,⟨(R u70 Z667 70),Z1531,Z2368,Z3719⟩,⟨Z872,(R u65 Z1685 65),Z2632,Z3917⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4040 u20 20),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1184 u20 20),Z2005,Z3246⟩,⟨Z501,Z1442,Z2291,Z3501⟩,⟨(R u7 Z706 7),(R u27 Z1553 27),(R u43 Z2388 43),Z3778⟩,⟨Z978,(R u100 Z1778 100),(R (R (R Z2802 u114 114) u117 117) u120 120),Z3943⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4081,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1234 57),(R u57 (R u43 Z2080 43) 57),Z3306⟩,⟨Z564,Z1486,(R Z2326 u125 125),Z3579⟩,⟨Z755,(R (R Z1610 u28 28) u64 64),(R Z2430 u107 107),Z3854⟩,⟨(R Z1025 u5 5),Z1853,(R u56 (R u52 Z2878 52) 56),(R Z3967 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3976,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1054 u69 69) u117 117),Z1880,(R u121 Z2937 121)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4089,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u121 Z1260 121),(R u121 Z2100 121),(R Z3316 u120 120)⟩,⟨Z570,Z1492,Z2331,Z3602⟩,⟨Z771,Z1617,(R (R Z2456 u44 44) u64 64),Z3874⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3998,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1100 70),(R u70 Z1944 70),(R (R Z3102 u116 116) u122 122)⟩,⟨⟨(R u65 Z412 65),(R Z4137 u60 60),(R u65 Z412 65),(R u65 Z412 65)⟩,Z1312,Z2165,Z3352⟩,⟨Z622,Z1517,Z2356,Z3672⟩,⟨(R u65 Z824 65),(R u1 Z1647 1),Z2482,Z3901⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4023,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1146 71),Z1979,(R (R Z3209 u122 122) u125 125)⟩,⟨Z463,Z1417,(R u100 Z2264 100),Z3432⟩,⟨(R u70 Z676 70),Z1537,Z2376,Z3737⟩,⟨(R Z895 u114 114),(R Z1715 u36 36),(R Z2642 u116 116),Z3924⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4049,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1212 u120 120),(R u100 Z2038 100),(R Z3260 u125 125)⟩,⟨Z528,Z1457,(R Z2302 u61 61),Z3547⟩,⟨(R u71 Z723 71),Z1570,(R u43 Z2394 43),Z3823⟩,⟨Z998,(R u100 Z1832 100),(R u56 Z2814 56),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3980,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1060 6),(R (R Z1902 u69 69) u117 117),(R u121 Z2944 121)⟩,⟨⟨(R u1 Z373 1),(R Z4096 u51 51),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1274,Z2117,Z3320⟩,⟨Z577,Z1497,Z2335,Z3616⟩,⟨Z786,Z1626,(R (R Z2460 u44 44) u64 64),Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4004 u51 51),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1110,(R u70 Z1950 70),(R (R (R (R Z3180 u54 54) u58 58) u61 61) u64 64)⟩,⟨⟨Z431,(R Z4144 u60 60),Z431,Z431⟩,(R Z1320 u122 122),(R Z2169 u122 122),Z3375⟩,⟨(R u6 Z638 6),Z1522,Z2360,Z3707⟩,⟨(R u65 Z832 65),(R u65 Z1673 65),Z2486,(R Z3905 u20 20)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4030,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1153 71),(R u71 Z1994 71),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z472,Z1421,Z2268,Z3439⟩,⟨(R u7 Z691 7),(R u27 Z1541 27),Z2380,Z3758⟩,⟨(R (R Z921 u20 20) u51 51),(R u100 Z1730 100),Z2646,(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4055,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u57 (R u27 Z1220 27) 57),Z2064,Z3293⟩,⟨(R (R Z553 u28 28) u44 44),(R Z1478 u125 125),Z2311,Z3568⟩,⟨(R u71 Z730 71),(R Z1582 u91 91),Z2410,Z3830⟩,⟨(R Z1002 u116 116),(R (R u100 Z1846 100) u116 116),Z2849,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3984,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1074 6),(R u6 Z1914 6),(R u121 Z3036 121)⟩,⟨⟨(R u65 Z396 65),Z4114,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1293 u28 28) u58 58),(R (R Z2140 u44 44) u58 58),Z3327⟩,⟨Z590,Z1508,Z2340,Z3635⟩,⟨Z791,Z1633,Z2466,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4012,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1124 7),(R u7 Z1967 7),(R (R (R Z3184 u54 54) u58 58) u64 64)⟩,⟨⟨Z442,(R Z4156 u51 51),Z442,Z442⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3382⟩,⟨(R u6 Z653 6),Z1528,Z2365,Z3715⟩,⟨(R u50 Z854 50),(R u65 Z1681 65),(R (R Z2537 u114 114) u117 117),Z3912⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4035 u20 20),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1163,(R u71 Z2002 71),(R (R Z3237 u59 59) u61 61)⟩,⟨(R u43 (R u27 Z484 27) 43),Z1428,Z2278,Z3469⟩,⟨(R u7 Z700 7),(R u27 Z1546 27),Z2385,Z3763⟩,⟨Z937,(R (R Z1769 u36 36) u51 51),(R (R (R u53 (R Z2725 u49 49) 53) u54 54) u61 61),Z3938⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4062,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 (R u27 Z1229 27) 57),(R u57 Z2074 57),Z3300⟩,⟨Z560,Z1482,Z2320,Z3574⟩,⟨Z746,Z1587,Z2418,Z3839⟩,⟨(R u53 Z1013 53),(R (R u100 Z1850 100) u116 116),(R (R Z2855 u117 117) u120 120),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3990,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1093 70),(R u70 Z1935 70),Z3097⟩,⟨⟨(R u65 Z405 65),Z4121,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1301,Z2154,Z3337⟩,⟨(R Z602 u5 5),Z1512,Z2345,Z3645⟩,⟨(R u1 Z804 1),Z1637,Z2473,Z3886⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4016,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u7 Z1130 7),(R u7 Z1974 7),Z3204⟩,⟨⟨Z453,Z4167,Z453,Z453⟩,Z1413,(R u100 Z2260 100),Z3388⟩,⟨(R u70 Z668 70),Z1533,Z2369,Z3722⟩,⟨Z873,Z1687,Z2636,Z3918⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z4042 u20 20) u51 51),(R u7 Z285 7),(R u7 Z285 7)⟩,Z1190,Z2011,Z3247⟩,⟨(R (R Z524 u91 91) u107 107),(R Z1450 u61 61),(R Z2297 u61 61),Z3505⟩,⟨(R u71 Z714 71),Z1562,(R u43 Z2389 43),Z3801⟩,⟨Z980,Z1784,Z2806,Z3944⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4082,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1235 57),(R u57 Z2081 57),Z3309⟩,⟨Z565,Z1487,(R Z2327 u125 125),Z3589⟩,⟨Z758,(R (R Z1612 u28 28) u64 64),(R Z2433 u107 107),Z3861⟩,⟨Z1032,(R u53 Z1860 53),(R (R u56 (R Z2883 u54 54) 56) u64 64),(R Z3968 u51 51)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475905 ok2475905)
