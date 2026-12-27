import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2477157 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3162407) (lf 286725) (lf 286725)) (node (lf 10699552938607316860963) (lf 119856968712216) (lf 10699552938607316860963) (lf 10699552938607316860963)) (lf 68723570810909) (lf 69825364418591)) (node (node (lf 647175) (lf 3539273) (lf 647175) (lf 647175)) (node (lf 10920724715757726105608) (lf 125358956118106) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 6644392003) (lf 136904835899561)) (node (node (lf 47830433718291) (lf 3473779) (lf 47830433718291) (lf 47830433718291)) (lf 8707709976289488486564) (lf 129207314768067) (lf 8523735087)) (node (node (lf 102815008776339) (lf 1105937) (lf 102815008776339) (lf 102815008776339)) (lf 1396149973103861798) (lf 1540278906820018198) (lf 2072825))) (node (node (node (lf 1597603) (lf 3522861) (lf 1597603) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 136350717116456) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100905971885) (lf 23623090208)) (node (node (lf 139273) (lf 3408215) (lf 139273) (lf 139273)) (node (lf 8560081976655523119240) (lf 138554169589866) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 117111747289283) (lf 131407546245291)) (node (node (lf 118209782210711) (lf 3441021) (lf 118209782210711) (lf 118209782210711)) (lf 12819226795) (lf 1695823) (lf 1144045712696983726)) (node (node (lf 10805813403) (lf 14630469639) (lf 10805813403) (lf 10805813403)) (lf 31339772715033) (lf 136903762026649) (lf 3383707))) (node (node (node (lf 1122439) (lf 3506487) (lf 1122439) (lf 1122439)) (node (lf 30239321546787) (lf 117659958689846) (lf 30239321546787) (lf 30239321546787)) (lf 12819325103) (lf 59930162274341)) (node (node (lf 1220755) (lf 3490145) (lf 1220755) (lf 1220755)) (lf 129204227498147) (lf 56630687948871) (lf 68726792478797)) (node (node (lf 10330428900450345582600) (lf 1089553) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 797232803100295312) (lf 14027440272) (lf 25233924152)) (node (node (lf 4228112411) (lf 11274616849) (lf 4228112411) (lf 4228112411)) (lf 12416622745) (lf 122060556427418) (lf 3326223))) (node (node (node (lf 9887797121271134814212) (lf 3277119) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127005875298467) (lf 139650460008506) (lf 127005875298467) (lf 127005875298467)) (lf 1564849) (lf 1612349146651181126)) (node (node (lf 86321931657363) (lf 3391851) (lf 86321931657363) (lf 86321931657363)) (lf 4094042157) (lf 1663051) (lf 139104127590573)) (node (node (lf 7969822190145161576584) (lf 14630469637) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11363464596172608667668) (lf 1531270608053633044) (lf 16980353213)) (node (node (lf 1318945) (lf 15435874321) (lf 1318945) (lf 1318945)) (lf 1414164371814563866) (lf 1826911) (lf 3195163)))) (node (node (node (node (lf 286739) (lf 3375401) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 136349643374616) (lf 11476983971) (lf 11476983971)) (lf 11658900734477227884572) (lf 122610245099679)) (node (node (lf 9961593105864873607174) (lf 3293515) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104447402149) (lf 138553095848026) (lf 128104447402149) (lf 128104447402149)) (lf 111063963566275) (lf 136355080077480)) (node (node (lf 47832446984211) (lf 3375481) (lf 47832446984211) (lf 47832446984211)) (lf 4228259887) (lf 1679437) (lf 69826438324271)) (node (node (lf 837756402579759250) (lf 11274616839) (lf 837756402579759250) (lf 837756402579759250)) (lf 1396149973036613654) (lf 122610110881943) (lf 3195139))) (node (node (node (lf 172037) (lf 3260721) (lf 172037) (lf 172037)) (node (lf 125905424130211) (lf 102266661453876) (lf 125905424130211) (lf 125905424130211)) (lf 34638576148527) (lf 7181475939)) (node (node (lf 1319057) (lf 3539287) (lf 1319057) (lf 1319057)) (node (lf 1400875) (lf 139654889193596) (lf 1400875) (lf 1400875)) (lf 954875284410613892) (lf 130857723322538)) (node (node (lf 7896026205551422750854) (lf 3359103) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 16040583343) (lf 6375989319) (lf 7449976881)) (node (node (lf 10805813397) (lf 15435874311) (lf 10805813397) (lf 10805813397)) (lf 66524279119913) (lf 136354006204568) (lf 3293449))) (node (node (node (lf 1122313) (lf 3227961) (lf 1122313) (lf 1122313)) (node (lf 56628540153895) (lf 128655075131446) (lf 56628540153895) (lf 56628540153895)) (lf 12819292319) (lf 1603340847750348836)) (node (node (lf 1220629) (lf 3375461) (lf 1220629) (lf 1220629)) (lf 129205167055019) (lf 127008023044291) (lf 7315693613)) (node (node (lf 119307280507029) (lf 11274616837) (lf 119307280507029) (lf 119307280507029)) (lf 1482899) (lf 5704933443) (lf 16711884985)) (node (node (lf 6375858207) (lf 12214255633) (lf 6375858207) (lf 6375858207)) (lf 136901614280857) (lf 121510733455565) (lf 3178773))) (node (node (node (lf 1286277) (lf 3178821) (lf 1286277) (lf 1286277)) (node (lf 8486322021408760414342) (lf 126458065109076) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1548449) (lf 131407277777095)) (node (node (lf 117108525670547) (lf 3162479) (lf 117108525670547) (lf 117108525670547)) (lf 7315365933) (lf 58829979607107) (lf 1135037413930401964)) (node (node (lf 50029859676187) (lf 15435874309) (lf 50029859676187) (lf 50029859676187)) (lf 1387141674136010772) (lf 119311307415701) (lf 210015244632158)) (node (node (lf 10625473221738958618640) (lf 16643981329) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 12819325099) (lf 6376087583) (lf 3178785)))) (node (node (node (node (lf 1204357) (lf 3506473) (lf 1204357) (lf 1204357)) (node (lf 29139809902627) (lf 100066832859176) (lf 29139809902627) (lf 29139809902627)) (lf 16980091067) (lf 140202699579551)) (node (node (lf 1302663) (lf 3195219) (lf 1302663) (lf 1302663)) (node (lf 128104447402121) (lf 136354743648356) (lf 128104447402121) (lf 128104447402121)) (lf 46734412128323) (lf 59930564976683)) (node (node (lf 84023517546408279781031942) (lf 3473785) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 4228243495) (lf 1495254455082893380) (lf 140203773485287)) (node (node (lf 1286173) (lf 12214255623) (lf 1286173) (lf 1286173)) (lf 12819292311) (lf 999917878962077846) (lf 3293443))) (node (node (node (lf 1220741) (lf 3424565) (lf 1220741) (lf 1220741)) (node (lf 125905692598437) (lf 125356405981236) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705567) (lf 6913024067)) (node (node (lf 1543675923) (lf 3539291) (lf 1543675923) (lf 1543675923)) (lf 58827831894059) (lf 1026937276964839556) (lf 1941613)) (node (node (lf 18143619768329) (lf 3473791) (lf 18143619768329) (lf 18143619768329)) (lf 3288719405) (lf 16040730831) (lf 24696963120)) (node (node (lf 14832607389) (lf 16643981319) (lf 14832607389) (lf 14832607389)) (lf 12416639157) (lf 1558297154224275482) (lf 3260685))) (node (node (node (lf 756683911430455428) (lf 3440955) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 88858040197222780681601030) (lf 116560715481146) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200551866551) (lf 130307497435301)) (node (node (lf 46731190509587) (lf 3506533) (lf 46731190509587) (lf 46731190509587)) (lf 1053944578930204834) (lf 1035945575395639430) (lf 68726792429613)) (node (node (lf 88520954912905) (lf 12214255621) (lf 88520954912905) (lf 88520954912905)) (lf 1532067) (lf 5839151123) (lf 25502392428)) (node (node (lf 14966595743) (lf 14227767313) (lf 14966595743) (lf 14966595743)) (lf 136901614182553) (lf 139103053766813) (lf 3227927))) (node (node (node (lf 1679517) (lf 3162439) (lf 1679517) (lf 1679517)) (node (lf 22542605918217) (lf 139652204838996) (lf 22542605918217) (lf 22542605918217)) (lf 855787295642878112) (lf 130857454854342)) (node (node (lf 117110136316053) (lf 3408241) (lf 117110136316053) (lf 117110136316053)) (lf 12684992683) (lf 113813212455107) (lf 7449960551)) (node (node (lf 50031738707987) (lf 16643981317) (lf 50031738707987) (lf 50031738707987)) (lf 12685058213) (lf 118761551593620) (lf 17114718431)) (node (node (lf 725166411895472272) (lf 17046683665) (lf 725166411895472272) (lf 725166411895472272)) (lf 855787295844155546) (lf 8523604047) (lf 3293473)))) (node (node (node (node (lf 1335431) (lf 3244331) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 119858042454056) (lf 29140078370853) (lf 29140078370853)) (lf 12685058205) (lf 1144036915530023070)) (node (node (lf 1695903) (lf 3473749) (lf 1695903) (lf 1695903)) (node (lf 128104447385737) (lf 136354877866086) (lf 128104447385737) (lf 128104447385737)) (lf 6778626117) (lf 13355938164705535279146)) (node (node (lf 118208171548823) (lf 3219847) (lf 118208171548823) (lf 118208171548823)) (lf 11879702695) (lf 14832738501) (lf 140203773485231)) (node (node (lf 2214830101) (lf 14227767303) (lf 2214830101) (lf 2214830101)) (lf 1515577) (lf 122060220711062) (lf 3449251))) (node (node (node (lf 73735) (lf 3359031) (lf 73735) (lf 73735)) (node (lf 8412490009117514285188) (lf 138550545711156) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 11732696719070832541726) (lf 106993846205060452603936802)) (node (node (lf 5570224147) (lf 3375457) (lf 5570224147) (lf 5570224147)) (lf 10994736881380318609451) (lf 5839118407) (lf 7315742765)) (node (node (lf 31338296188937) (lf 1105925) (lf 31338296188937) (lf 31338296188937)) (lf 97318524526761) (lf 14966972615) (lf 2039929)) (node (node (lf 2214846487) (lf 17046683655) (lf 2214846487) (lf 2214846487)) (lf 101717107875993) (lf 122610379350171) (lf 3211535))) (node (node (node (lf 368645) (lf 3277117) (lf 368645) (lf 368645)) (node (lf 100617059377319) (lf 126456320278586) (lf 100617059377319) (lf 100617059377319)) (lf 140200551833759) (lf 129757741613220)) (node (node (lf 46732801155093) (lf 3424615) (lf 46732801155093) (lf 46732801155093)) (lf 3020251173) (lf 180324605132808) (lf 130307900350637)) (node (node (lf 6789122479188201341064) (lf 14227767301) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538930286629) (lf 1744981) (lf 208915598770236)) (node (node (lf 12819095703) (lf 14630469649) (lf 12819095703) (lf 12819095703)) (lf 34638710399003) (lf 995415378645057692) (lf 3424537))) (node (node (node (lf 385041) (lf 3408201) (lf 385041) (lf 385041)) (node (lf 26940786647049) (lf 128657222615126) (lf 26940786647049) (lf 26940786647049)) (lf 5570601027) (lf 130857387475110)) (node (node (lf 7822230218758660702340) (lf 3506545) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 15906250925) (lf 129207314784459) (lf 8523735143)) (node (node (lf 102815008792731) (lf 17046683653) (lf 102815008792731) (lf 102815008792731)) (lf 1499191) (lf 47834326425623) (lf 140203706269886)) (node (node (lf 6644080675) (lf 100065759117336) (lf 6644080675) (lf 6644080675)) (lf 68723570860085) (lf 52232909938719) (lf 3178789))))) (node (node (node (node (node (lf 155655) (lf 3211559) (lf 155655) (lf 155655)) (node (lf 11208532131) (lf 125354526933016) (lf 11208532131) (lf 11208532131)) (lf 11658617006051033448476) (lf 105785658223678075989245982)) (node (node (lf 385055) (lf 3162443) (lf 385055) (lf 385055)) (node (lf 10920724719606218145800) (lf 126458467762266) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 13356277955) (lf 136355080093924)) (node (node (lf 30238650343447) (lf 3506547) (lf 30238650343447) (lf 30238650343447)) (lf 1433647) (lf 981897982156300482) (lf 69826438324327)) (node (node (lf 120407194820755) (lf 1187975) (lf 120407194820755) (lf 120407194820755)) (lf 1396149973103861782) (lf 1540282755446259734) (lf 17047716088))) (node (node (node (lf 873787397950718084) (lf 3178801) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274378863047984037892) (lf 138549740404776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100905971869) (lf 23623090208)) (node (node (lf 270353) (lf 3424599) (lf 270353) (lf 270353)) (node (lf 8560118005452542083208) (lf 139653681234026) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125907840311491) (lf 130307900137643)) (node (node (lf 6715326495144419672198) (lf 3473789) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 16040452267) (lf 5302214727) (lf 1076488969238724782)) (node (node (lf 10537361557) (lf 14630838362) (lf 10537361557) (lf 10537361557)) (lf 66524279136297) (lf 136354006221012) (lf 3178761))) (node (node (node (lf 1237127) (lf 3522871) (lf 1237127) (lf 1237127)) (node (lf 56627600613411) (lf 119858981978166) (lf 56627600613411) (lf 56627600613411)) (lf 12819325087) (lf 1603340847750594628)) (node (node (lf 10403111059) (lf 3514795) (lf 10403111059) (lf 10403111059)) (lf 129205167038635) (lf 98531217821735768159698950) (lf 68726792478765)) (node (node (lf 88520954929301) (lf 1187973) (lf 88520954929301) (lf 88520954929301)) (lf 1499317) (lf 14027423888) (lf 25233924152)) (node (node (lf 6375596059) (lf 11275477032) (lf 6375596059) (lf 6375596059)) (lf 16711622837) (lf 999920078253801626) (lf 3358995))) (node (node (node (lf 1286289) (lf 3309887) (lf 1286289) (lf 1286289)) (node (lf 127005875364007) (lf 117661971955796) (lf 127005875364007) (lf 127005875364007)) (lf 1564833) (lf 1612349146651181094)) (node (node (lf 99516071190675) (lf 3441003) (lf 99516071190675) (lf 99516071190675)) (lf 7315267629) (lf 58829040083011) (lf 1135037413930598604)) (node (node (lf 7969822190145161560200) (lf 14630821978) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1387141674337476644) (lf 186922681532436) (lf 139104060407996)) (node (node (lf 2214846493) (lf 15436226662) (lf 2214846493) (lf 2214846493)) (lf 12819341499) (lf 6376087639) (lf 3244315)))) (node (node (node (node (lf 548883) (lf 3408169) (lf 548883) (lf 548883)) (node (lf 1368227) (lf 138548666662936) (lf 1368227) (lf 1368227)) (lf 12685107381) (lf 140202699612367)) (node (node (lf 1302673) (lf 3342667) (lf 1302673) (lf 1302673)) (node (lf 97318121824393) (lf 139652607492186) (lf 97318121824393) (lf 97318121824393)) (lf 1613893) (lf 1925227)) (node (node (lf 47832447049751) (lf 3408249) (lf 47832447049751) (lf 47832447049751)) (lf 7449485359) (lf 5167996997) (lf 69826438291535)) (node (node (lf 981871590655615122) (lf 11275395112) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416639143) (lf 119311441649815) (lf 3219847))) (node (node (node (lf 303109) (lf 3309873) (lf 303109) (lf 303109)) (node (lf 125905692565667) (lf 116560312827956) (lf 125905692565667) (lf 125905692565667)) (lf 34638576148511) (lf 6778806339)) (node (node (lf 1450129) (lf 3359067) (lf 1450129) (lf 1450129)) (lf 25841543503907) (lf 1026932878448541828) (lf 1071986469458493610)) (node (node (lf 1253401) (lf 3383707) (lf 1253401) (lf 1253401)) (lf 8781505959783715651750) (lf 7449731143) (lf 24696963180)) (node (node (lf 14832378013) (lf 15436144742) (lf 14832378013) (lf 14832378013)) (lf 66524279119897) (lf 1794139) (lf 3178765))) (node (node (node (lf 2751668233) (lf 3309881) (lf 2751668233) (lf 2751668233)) (node (lf 56628003266595) (lf 136351656640566) (lf 56628003266595) (lf 56628003266595)) (lf 17114325175) (lf 130307766132933)) (node (node (lf 29138736029715) (lf 3391845) (lf 29138736029715) (lf 29138736029715)) (lf 129205167022243) (lf 127008023109831) (lf 8389501005)) (node (node (lf 119307817394327) (lf 11275378728) (lf 119307817394327) (lf 119307817394327)) (lf 1532087) (lf 5704933395) (lf 136904835801273)) (node (node (lf 10805829787) (lf 12215001142) (lf 10805829787) (lf 10805829787)) (lf 12416524441) (lf 139103053766869) (lf 3195157))) (node (node (node (lf 1417349) (lf 3195205) (lf 1417349) (lf 1417349)) (node (lf 8486322024707295297670) (lf 128657088397396) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1515697) (lf 131407277777063)) (node (node (lf 117110136283283) (lf 3285391) (lf 117110136283283) (lf 117110136283283)) (lf 90673421238059478307651620) (lf 12175256455500821782594) (lf 9298226494919463764140)) (node (node (lf 50031738724379) (lf 15436128358) (lf 50031738724379) (lf 50031738724379)) (lf 11363464596172608667668) (lf 121510330671253) (lf 210015244632126)) (node (node (lf 10805829789) (lf 16644186232) (lf 10805829789) (lf 10805829789)) (lf 12819325083) (lf 6376054863) (lf 3211553)))) (node (node (node (node (lf 1335429) (lf 3522857) (lf 1335429) (lf 1335429)) (node (lf 55528088969251) (lf 102265856147496) (lf 55528088969251) (lf 55528088969251)) (lf 139100906021037) (lf 1144036915530088654)) (node (node (lf 1433735) (lf 3375445) (lf 1433735) (lf 1433735)) (node (lf 97318121808009) (lf 138553766936676) (lf 97318121808009) (lf 97318121808009)) (lf 55530505150531) (lf 61030076801067)) (node (node (lf 87421443301523) (lf 3506553) (lf 87421443301523) (lf 87421443301523)) (lf 7449468967) (lf 13758980293) (lf 131407411994831)) (node (node (lf 2214830107) (lf 12214919222) (lf 2214830107) (lf 2214830107)) (lf 12282290327) (lf 122060287959190) (lf 3326211))) (node (node (node (lf 1351813) (lf 3473717) (lf 1351813) (lf 1351813)) (node (lf 125906229469349) (lf 126455917625396) (lf 125906229469349) (lf 125906229469349)) (lf 69823216672815) (lf 6913024035)) (node (node (lf 1812111379) (lf 3162463) (lf 1812111379) (lf 1812111379)) (lf 58827831861283) (lf 1630279) (lf 7315742821)) (node (node (lf 31338296188951) (lf 3506559) (lf 31338296188951) (lf 31338296188951)) (lf 3288719401) (lf 13893198023) (lf 24696946736)) (node (node (lf 8117414157133615939732) (lf 16644104312) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12416639145) (lf 1558297154224209946) (lf 3293453))) (node (node (node (lf 237585) (lf 3522875) (lf 237585) (lf 237585)) (node (lf 88859811084653856798556166) (lf 117660227125306) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200551866543) (lf 129757943210180)) (node (node (lf 46732801122323) (lf 3539301) (lf 46732801122323) (lf 46732801122323)) (lf 1053944579064422562) (lf 1035945575865442438) (lf 110016824868412175078228012)) (node (node (lf 119307817394325) (lf 12214902838) (lf 119307817394325) (lf 119307817394325)) (lf 1532051) (lf 6107586627) (lf 208915598770236)) (node (node (lf 10671579287) (lf 14228267092) (lf 10671579287) (lf 10671579287)) (lf 9150418326558640242840) (lf 139103053717709) (lf 3277079))) (node (node (node (lf 1679533) (lf 3227975) (lf 1679533) (lf 1679533)) (node (lf 31339370061863) (lf 119861129461846) (lf 31339370061863) (lf 31339370061863)) (lf 1597507) (lf 130857454854310)) (node (node (lf 117110136348821) (lf 3441009) (lf 117110136348821) (lf 117110136348821)) (lf 15906218155) (lf 120410416455883) (lf 8523735147)) (node (node (lf 10404224882845128286226) (lf 16644087928) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12148056213) (lf 120960574849172) (lf 17114718399)) (node (node (lf 1335331) (lf 17046839422) (lf 1335331) (lf 1335331)) (lf 1548349) (lf 8523603999) (lf 3359011)))) (node (node (node (node (lf 1597575) (lf 3260715) (lf 1597575) (lf 1597575)) (node (lf 55528357437477) (lf 125355600674856) (lf 55528357437477) (lf 55528357437477)) (lf 16980091061) (lf 1144036915261587614)) (node (node (lf 1695919) (lf 3490133) (lf 1695919) (lf 1695919)) (node (lf 128104984289417) (lf 138553901154406) (lf 128104984289417) (lf 128104984289417)) (lf 6778691653) (lf 13355929156955920744490)) (node (node (lf 118209782161559) (lf 3375485) (lf 118209782161559) (lf 118209782161559)) (lf 12819243183) (lf 15906480325) (lf 140203773452495)) (node (node (lf 4093911069) (lf 14228185172) (lf 4093911069) (lf 4093911069)) (lf 31339772813353) (lf 136903762043093) (lf 3482023))) (node (node (node (lf 188423) (lf 3408183) (lf 188423) (lf 188423)) (node (lf 8412526037914533249156) (lf 139650057355316) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 11732696719070832476190) (lf 1876069)) (node (node (lf 10109185061857406386195) (lf 3408225) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 102816082665643) (lf 6912860231) (lf 68726792478821)) (node (node (lf 10330428900450345598996) (lf 1089543) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11879702701) (lf 16040714439) (lf 3080313)) (node (node (lf 4228128799) (lf 17046757502) (lf 4228128799) (lf 4228128799)) (lf 136901614297257) (lf 121510733373595) (lf 3244303))) (node (node (node (lf 368669) (lf 3309885) (lf 368669) (lf 368669)) (node (lf 127005338443943) (lf 128655343566906) (lf 127005338443943) (lf 127005338443943)) (lf 9371806279240076607646) (lf 1892455)) (node (node (lf 46732801187861) (lf 3457383) (lf 46732801187861) (lf 46732801187861)) (lf 4094009387) (lf 180324605132808) (lf 139104127639757)) (node (node (lf 7969714099905612644488) (lf 14228168788) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538930286613) (lf 46734814781461) (lf 208915598770236)) (node (node (lf 14966579351) (lf 14630920282) (lf 14966579351) (lf 14966579351)) (lf 1414164371881812010) (lf 1135028616763703452) (lf 3490073))) (node (node (node (lf 647185) (lf 3424585) (lf 647185) (lf 647185)) (node (lf 31338833158153) (lf 136353804124246) (lf 31338833158153) (lf 31338833158153)) (lf 6644342851) (lf 136904835916005)) (node (node (lf 7822230220957683957892) (lf 3359091) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12684992677) (lf 120410416439491) (lf 7449927759)) (node (node (lf 120407194837147) (lf 17046741118) (lf 120407194837147) (lf 120407194837147)) (lf 34638441930791) (lf 52232641372183) (lf 17114833145)) (node (node (lf 2886000675) (lf 102264782405656) (lf 2886000675) (lf 2886000675)) (lf 68723570860077) (lf 69825364451407) (lf 3195173))))) (node (node (node (node (node (lf 286727) (lf 3227943) (lf 286727) (lf 286727)) (node (lf 11476967587) (lf 126454038577176) (lf 11476967587) (lf 11476967587)) (lf 11658900734477227950124) (lf 122610245099727)) (node (node (lf 647199) (lf 3195211) (lf 647199) (lf 647199)) (node (lf 10920724719606218129416) (lf 128657491050586) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 13624713411) (lf 128108541542568)) (node (node (lf 47830836387863) (lf 3539315) (lf 47830836387863) (lf 47830836387863)) (lf 3288719403) (lf 1053955576194228418) (lf 61030076833871)) (node (node (lf 120409073901723) (lf 10200743943) (lf 120409073901723) (lf 120409073901723)) (lf 1396146674501730326) (lf 12617996332616565440534) (lf 3162371))) (node (node (node (lf 1089541) (lf 3211569) (lf 1089541) (lf 1089541)) (node (lf 95119098552483) (lf 139649252048936) (lf 95119098552483) (lf 95119098552483)) (lf 9298010295745849426076) (lf 2883616)) (node (node (lf 401425) (lf 3473751) (lf 401425) (lf 401425)) (node (lf 8560118009301034123400) (lf 138555109113976) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125908377182403) (lf 131407411765419)) (node (node (lf 7895918115861830975622) (lf 3506557) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12819226791) (lf 6375989323) (lf 1144045712696787118)) (node (node (lf 12684861595) (lf 15301640199) (lf 12684861595) (lf 12684861595)) (lf 66524279136281) (lf 119311374647448) (lf 3211529))) (node (node (node (lf 1368199) (lf 3178809) (lf 1368199) (lf 1368199)) (node (lf 30239724216359) (lf 125356540198966) (lf 30239724216359) (lf 30239724216359)) (lf 17114325179) (lf 1603340847750594596)) (node (node (lf 1237139) (lf 3195235) (lf 1237139) (lf 1237139)) (lf 102816082649251) (lf 118211393151171) (lf 8389501029)) (node (node (lf 84122774184073) (lf 10200743941) (lf 84122774184073) (lf 84122774184073)) (lf 1532085) (lf 5839167571) (lf 16712016089)) (node (node (lf 4228112407) (lf 12080021521) (lf 4228112407) (lf 4228112407)) (lf 101716973658265) (lf 120960977551514) (lf 3391763))) (node (node (node (lf 1417361) (lf 3350935) (lf 1417361) (lf 1417361)) (node (lf 6715398561535624495238) (lf 119860995244116) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1548473) (lf 1612345298024710182)) (node (node (lf 117108257235091) (lf 3457387) (lf 117108257235091) (lf 117108257235091)) (lf 4094009381) (lf 58829979623499) (lf 1135037413930598572)) (node (node (lf 1269787) (lf 15301640197) (lf 1269787) (lf 1269787)) (lf 1387141674337476628) (lf 121510599237829) (lf 2089087)) (node (node (lf 2214846489) (lf 15704342545) (lf 2214846489) (lf 2214846489)) (lf 12685107371) (lf 6376087631) (lf 3277083)))) (node (node (node (node (lf 548899) (lf 3424553) (lf 548899) (lf 548899)) (node (lf 1400995) (lf 139648178307096) (lf 1400995) (lf 1400995)) (lf 12685107373) (lf 140202699612319)) (node (node (lf 1433745) (lf 3457357) (lf 1433745) (lf 1433745)) (node (lf 128104984289447) (lf 126459138850916) (lf 128104984289447) (lf 128104984289447)) (lf 5704818755) (lf 61030211084363)) (node (node (lf 84022336846697872777953286) (lf 3424633) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 4228243499) (lf 7315497035) (lf 69826438291503)) (node (node (lf 981886983818403986) (lf 12080021511) (lf 981886983818403986) (lf 981886983818403986)) (lf 12416639127) (lf 122609976533143) (lf 3227907))) (node (node (node (lf 565253) (lf 3375413) (lf 565253) (lf 565253)) (node (lf 125906229436579) (lf 117659824472116) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705591) (lf 6778806307)) (node (node (lf 1712273) (lf 3391835) (lf 1712273) (lf 1712273)) (lf 32438613270563) (lf 1026937276495052932) (lf 129758144315562)) (node (node (lf 18143619768341) (lf 3408255) (lf 18143619768341) (lf 18143619768341)) (lf 1450033) (lf 7449862223) (lf 202317522370608)) (node (node (lf 12684861589) (lf 15704342535) (lf 12684861589) (lf 12684861589)) (lf 66524279021593) (lf 50033349713947) (lf 3195149))) (node (node (node (lf 79790579942186610048679940) (lf 3359035) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628540137507) (lf 138550679928886) (lf 56628540137507) (lf 56628540137507)) (lf 17114325167) (lf 130307766132901)) (node (node (lf 46730922074131) (lf 3424613) (lf 46730922074131) (lf 46730922074131)) (lf 837765199746654370) (lf 963883583311200390) (lf 8389500973)) (node (node (lf 119307280507017) (lf 12080021509) (lf 119307280507017) (lf 119307280507017)) (lf 1499299) (lf 6107619411) (lf 136904768684216)) (node (node (lf 10805829783) (lf 12482723857) (lf 10805829783) (lf 10805829783)) (lf 16711622825) (lf 121510733455517) (lf 3227925))) (node (node (node (lf 1679493) (lf 3227973) (lf 1679493) (lf 1679493)) (node (lf 1384489) (lf 136353669906516) (lf 1384489) (lf 1384489)) (lf 1515681) (lf 128108608413863)) (node (node (lf 99516339658901) (lf 3342703) (lf 99516339658901) (lf 99516339658901)) (lf 11879686315) (lf 12175328513094859710530) (lf 1135037413527748780)) (node (node (lf 32437673615379) (lf 15704342533) (lf 32437673615379) (lf 32437673615379)) (lf 12416622757) (lf 120960776315076) (lf 210015244501054)) (node (node (lf 10805829785) (lf 16912449553) (lf 10805829785) (lf 10805829785)) (lf 105015911211163) (lf 8523604055) (lf 3244321)))) (node (node (node (node (lf 1597573) (lf 3162411) (lf 1597573) (lf 1597573)) (node (lf 29140078338083) (lf 116559507521576) (lf 29140078338083) (lf 29140078338083)) (lf 139100906021021) (lf 1004422578034032798)) (node (node (lf 1695879) (lf 3391829) (lf 1695879) (lf 1695879)) (node (lf 128104984289445) (lf 139653278580836) (lf 128104984289445) (lf 128104984289445)) (lf 55531042021443) (lf 13355938164705535475786)) (node (node (lf 118207768879251) (lf 3539321) (lf 118207768879251) (lf 118207768879251)) (lf 7449600047) (lf 14832738507) (lf 131407411994799)) (node (node (lf 1946378261) (lf 12482723847) (lf 1946378261) (lf 1946378261)) (lf 105015642742935) (lf 118761685827734) (lf 3350935))) (node (node (node (lf 1613957) (lf 3506485) (lf 1613957) (lf 1613957)) (node (lf 125906229502117) (lf 128654940913716) (lf 125906229502117) (lf 125906229502117)) (lf 69823216672799) (lf 7181459523)) (node (node (lf 5570207763) (lf 3277151) (lf 5570207763) (lf 5570207763)) (lf 10994520702001000833058) (lf 5839052867) (lf 8389501035)) (node (node (lf 31337759301641) (lf 3539327) (lf 31337759301641) (lf 31337759301641)) (lf 3288703017) (lf 14966972619) (lf 811091)) (node (node (lf 1302559) (lf 16912449543) (lf 1302559) (lf 1302559)) (lf 12416639129) (lf 1558295504352788506) (lf 3326221))) (node (node (node (lf 368657) (lf 3178813) (lf 368657) (lf 368657)) (node (lf 96218610196643) (lf 119859250413626) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866527) (lf 129757943210148)) (node (node (lf 29139004497941) (lf 3359079) (lf 29139004497941) (lf 29139004497941)) (lf 1417261) (lf 22012280900) (lf 139104127639781)) (node (node (lf 119307280490633) (lf 12482723845) (lf 119307280490633) (lf 119307280490633)) (lf 837769598329962642) (lf 6107586579) (lf 25502392380)) (node (node (lf 12819095707) (lf 14362001425) (lf 12819095707) (lf 12819095707)) (lf 1531963) (lf 139103053717661) (lf 3375385))) (node (node (node (lf 918828892453732484) (lf 3342663) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 26940786663433) (lf 125358687682646) (lf 26940786663433) (lf 26940786663433)) (lf 4765294659) (lf 127558852591782)) (node (node (lf 6641530511650192507012) (lf 3457393) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879686309) (lf 120410282221763) (lf 7449960527)) (node (node (lf 10404368998033204142098) (lf 16912449541) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103915996881045) (lf 1761367) (lf 17114587327)) (node (node (lf 2617548835) (lf 92369177608216) (lf 2617548835) (lf 2617548835)) (lf 33539064504365) (lf 52232909938767) (lf 3391779)))) (node (node (node (node (lf 1335443) (lf 3309867) (lf 1335443) (lf 1335443)) (node (lf 55528894308389) (lf 126455112319016) (lf 55528894308389) (lf 55528894308389)) (lf 16980091053) (lf 2883678)) (node (node (lf 927837191354318982) (lf 3539285) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 6789194545579406164104) (lf 139653412798566) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55531042086981) (lf 13355938164155175485482)) (node (node (lf 118208171532435) (lf 3391869) (lf 118208171532435) (lf 118208171532435)) (lf 16040468655) (lf 15906611405) (lf 140203773452463)) (node (node (lf 4093878293) (lf 14362001415) (lf 4093878293) (lf 4093878293)) (lf 31339772813337) (lf 119311441764505) (lf 3514795))) (node (node (node (lf 319495) (lf 3424567) (lf 319495) (lf 319495)) (node (lf 8412526040113556504708) (lf 102266795671606) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 11732696719070564040734) (lf 59930162520133)) (node (node (lf 10134659219) (lf 3440993) (lf 10134659219) (lf 10134659219)) (lf 129204361732267) (lf 6912925767) (lf 59930565189709)) (node (node (lf 10330428896601853558792) (lf 1106053) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11879702697) (lf 16040845519) (lf 25233924152)) (node (node (lf 6375612447) (lf 10200743953) (lf 6375612447) (lf 6375612447)) (lf 136901614297241) (lf 122610245001371) (lf 3260687))) (node (node (node (lf 630813) (lf 3211583) (lf 630813) (lf 630813)) (node (lf 127005875314855) (lf 136351925076026) (lf 127005875314855) (lf 127005875314855)) (lf 1564861) (lf 61029808365639)) (node (node (lf 83418980732527781374738436) (lf 3506535) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7315234859) (lf 22012280840) (lf 139104127639725)) (node (node (lf 7969822190145161576596) (lf 14362001413) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 31339638464533) (lf 186922681647172) (lf 16980484317)) (node (node (lf 14966841503) (lf 15301640209) (lf 14966841503) (lf 14966841503)) (lf 1414164371881811994) (lf 1135028616763637916) (lf 3522841))) (node (node (node (lf 253959) (lf 3457353) (lf 253959) (lf 253959)) (node (lf 10920724719606218145828) (lf 138552827412566) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 5033746499) (lf 128108608659625)) (node (node (lf 1237015) (lf 3391859) (lf 1237015) (lf 1237015)) (lf 15906218149) (lf 129206509461699) (lf 7449927727)) (node (node (lf 120407060603027) (lf 139271) (lf 120407060603027) (lf 120407060603027)) (lf 34638441930775) (lf 1540282755446358086) (lf 2089213)) (node (node (lf 6644097059) (lf 116558433779736) (lf 6644097059) (lf 6644097059)) (lf 68723570860061) (lf 69825364451359) (lf 3227941))))) (node (node (node (node (node (lf 548871) (lf 3309863) (lf 548871) (lf 548871)) (node (lf 1351843) (lf 128653061865496) (lf 1351843) (lf 1351843)) (lf 11658900734477227950108) (lf 140202699612375)) (node (node (lf 647215) (lf 3244363) (lf 647215) (lf 647215)) (node (lf 97318121824421) (lf 136354072559706) (lf 97318121824421) (lf 97318121824421)) (lf 13624729795) (lf 136355080093864)) (node (node (lf 47832447000599) (lf 3252619) (lf 47832447000599) (lf 47832447000599)) (lf 3288719399) (lf 1053962173398221003) (lf 61030076833839)) (node (node (lf 120409073868947) (lf 10201653272) (lf 120409073868947) (lf 120409073868947)) (lf 11437260579666835849238) (lf 122610110881991) (lf 3187075))) (node (node (node (lf 73733) (lf 3244337) (lf 73733) (lf 73733)) (node (lf 99517145063587) (lf 100067638165556) (lf 99517145063587) (lf 99517145063587)) (lf 1564735) (lf 6913040483)) (node (node (lf 1187977) (lf 3490135) (lf 1187977) (lf 1187977)) (node (lf 8560118009301034107016) (lf 139654620758136) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125908377247941) (lf 130857723322570)) (node (node (lf 7896026202252887867526) (lf 3539325) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 16040452263) (lf 7449731147) (lf 1144045712428351662)) (node (node (lf 14832345243) (lf 15301927012) (lf 14832345243) (lf 14832345243)) (lf 31339638497305) (lf 136354006220952) (lf 3227913))) (node (node (node (lf 1630343) (lf 3211577) (lf 1630343) (lf 1630343)) (node (lf 56628003282983) (lf 126456051843126) (lf 56628003282983) (lf 56628003282983)) (lf 12819292335) (lf 1603336999258325028)) (node (node (lf 1269907) (lf 3342691) (lf 1269907) (lf 1269907)) (lf 129204361715875) (lf 127007486173379) (lf 7315693645)) (node (node (lf 101715094462613) (lf 10201636888) (lf 101715094462613) (lf 101715094462613)) (lf 1482915) (lf 6107603027) (lf 16712016057)) (node (node (lf 6375596055) (lf 12080783412) (lf 6375596055) (lf 6375596055)) (lf 136901614280873) (lf 122060489179290) (lf 3522835))) (node (node (node (lf 1679505) (lf 3547567) (lf 1679505) (lf 1679505)) (node (lf 8486285992611741450374) (lf 125358553464916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1548465) (lf 1612349146650951718)) (node (node (lf 99516339626131) (lf 3309933) (lf 99516339626131) (lf 99516339626131)) (lf 7315234853) (lf 58829979639883) (lf 1067481769849749676)) (node (node (lf 32437673631771) (lf 15301910628) (lf 32437673631771) (lf 32437673631771)) (lf 1387139475112755220) (lf 121510599237781) (lf 69826438225983)) (node (node (lf 2214830105) (lf 15704662122) (lf 2214830105) (lf 2214830105)) (lf 12685107355) (lf 8523604059) (lf 3440925)))) (node (node (node (node (lf 9518817198302440767492) (lf 3457321) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351717) (lf 98967321215016) (lf 1351717) (lf 1351717)) (lf 12685107357) (lf 140202699579599)) (node (node (lf 1695889) (lf 3162451) (lf 1695889) (lf 1695889)) (node (lf 128105521160359) (lf 128658162139236) (lf 128105521160359) (lf 128105521160359)) (lf 6778560579) (lf 59930565173323)) (node (node (lf 84023517438318590189256710) (lf 3449251) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 7449468971) (lf 7315497029) (lf 110621361574202983892762670)) (node (node (lf 981886983952621714) (lf 12080701492) (lf 981886983952621714) (lf 981886983952621714)) (lf 12819292327) (lf 122060287959238) (lf 3260675))) (node (node (node (lf 1122437) (lf 3391797) (lf 1122437) (lf 1122437)) (node (lf 99517413531813) (lf 119858847760436) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705583) (lf 7181492323)) (node (node (lf 1204243) (lf 3490139) (lf 1204243) (lf 1204243)) (lf 58827831877675) (lf 8412670172895966150788) (lf 130857655943338)) (node (node (lf 13745439023113) (lf 3441023) (lf 13745439023113) (lf 13745439023113)) (lf 26941189365801) (lf 14966989007) (lf 202317522370608)) (node (node (lf 14832345237) (lf 15704580202) (lf 14832345237) (lf 14832345237)) (lf 11511308765289750265880) (lf 1558297154224275530) (lf 3244301))) (node (node (node (lf 684626317392527492) (lf 3391803) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 56628540203047) (lf 139650191573046) (lf 56628540203047) (lf 56628540203047)) (lf 17114325151) (lf 128108474179749)) (node (node (lf 29139004465171) (lf 3457381) (lf 29139004465171) (lf 29139004465171)) (lf 1053937981860438178) (lf 1035941177349128326) (lf 68726792429645)) (node (node (lf 119309428007063) (lf 12080685108) (lf 119309428007063) (lf 119309428007063)) (lf 1499283) (lf 5839151171) (lf 2072701)) (node (node (lf 12819112095) (lf 12483436602) (lf 12819112095) (lf 12819112095)) (lf 16711622809) (lf 139103053766861) (lf 3211543))) (node (node (node (lf 1417373) (lf 3342661) (lf 1417373) (lf 1417373)) (node (lf 26940786663461) (lf 138552693194836) (lf 26940786663461) (lf 26940786663461)) (lf 1450145) (lf 131407143297191)) (node (node (lf 117108525703317) (lf 3375473) (lf 117108525703317) (lf 117108525703317)) (lf 11611234469) (lf 12175328519692063694914) (lf 1957999)) (node (node (lf 50031738740763) (lf 15704563818) (lf 50031738740763) (lf 50031738740763)) (lf 12416622741) (lf 120960776315028) (lf 1720444884026638398)) (node (node (lf 10805813401) (lf 16912621692) (lf 10805813401) (lf 10805813401)) (lf 12550758555) (lf 6376054815) (lf 3277089)))) (node (node (node (node (lf 1204359) (lf 3195179) (lf 1204359) (lf 1204359)) (node (lf 55528894275619) (lf 117659019165736) (lf 55528894275619) (lf 55528894275619)) (lf 12685058221) (lf 1144036915530088606)) (node (node (lf 1433759) (lf 3424597) (lf 1433759) (lf 1433759)) (node (lf 128105521160357) (lf 128658296356966) (lf 128105521160357) (lf 128105521160357)) (lf 5704884293) (lf 13355938164705535475754)) (node (node (lf 100615985504407) (lf 3187075) (lf 100615985504407) (lf 100615985504407)) (lf 11879702699) (lf 15906480331) (lf 140203773485263)) (node (node (lf 4093878299) (lf 12483354682) (lf 4093878299) (lf 4093878299)) (lf 855785096552431766) (lf 999917878962077846) (lf 3416479))) (node (node (node (lf 1105927) (lf 3522869) (lf 1105927) (lf 1105927)) (node (lf 6641602578041397330052) (lf 136351522422836) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 11732412989545260630046) (lf 7181459491)) (node (node (lf 1812127763) (lf 3318163) (lf 1812127763) (lf 1812127763)) (lf 10994736874783114616866) (lf 6912794691) (lf 7315742797)) (node (node (lf 18143619751945) (lf 57349) (lf 18143619751945) (lf 18143619751945)) (lf 11215841098488869093392) (lf 16040714443) (lf 24831082578)) (node (node (lf 2214846491) (lf 16912539772) (lf 2214846491) (lf 2214846491)) (lf 16711622839) (lf 122610379350219) (lf 3162383))) (node (node (node (lf 630801) (lf 3195197) (lf 630801) (lf 630801)) (node (lf 127004935774371) (lf 125356808634426) (lf 127004935774371) (lf 127004935774371)) (lf 140200551833775) (lf 127558718357668)) (node (node (lf 46731190542357) (lf 3408231) (lf 46731190542357) (lf 46731190542357)) (lf 3288703019) (lf 180324605132808) (lf 130307900350669)) (node (node (lf 119309428007061) (lf 12483338298) (lf 119309428007061) (lf 119309428007061)) (lf 1482805) (lf 102157552558725185994768402) (lf 208915598770236)) (node (node (lf 14966579355) (lf 14362484822) (lf 14966579355) (lf 14966579355)) (lf 34638710399019) (lf 1135028616763703500) (lf 3408153))) (node (node (node (lf 253969) (lf 3375433) (lf 253969) (lf 253969)) (node (lf 31339370061861) (lf 126458199326806) (lf 31339370061861) (lf 31339370061861)) (lf 5033730115) (lf 1071984270166769830)) (node (node (lf 7822122132367603810436) (lf 3482023) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12685025453) (lf 129206375243971) (lf 7449960495)) (node (node (lf 87421711769747) (lf 16912523388) (lf 87421711769747) (lf 87421711769747)) (lf 846777897163456660) (lf 52232641470535) (lf 140203773386943)) (node (node (lf 2885984291) (lf 98966247473176) (lf 2885984291) (lf 2885984291)) (lf 33539064504349) (lf 69825364451415) (lf 3457315)))) (node (node (node (node (lf 1597587) (lf 3457325) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 128654135607336) (lf 55528894341157) (lf 55528894341157)) (lf 16980091037) (lf 23623090208)) (node (node (lf 1187857) (lf 3359063) (lf 1187857) (lf 1187857)) (node (lf 8560118009301034123428) (lf 136355146301546) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 97926681115943859833552900) (lf 131407546245323)) (node (node (lf 118209782145171) (lf 3416479) (lf 118209782145171) (lf 118209782145171)) (lf 11745452199) (lf 8707854109071898132676) (lf 1144045712696983758)) (node (node (lf 10478020867438799962132) (lf 14362402902) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 66524279136309) (lf 136903762043033) (lf 3547567))) (node (node (node (lf 581639) (lf 3473719) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 116560447045686) (lf 1368103) (lf 1368103)) (lf 12819325111) (lf 59930162520101)) (node (node (lf 10403094675) (lf 3473761) (lf 10403094675) (lf 10403094675)) (lf 102815948431523) (lf 56630687883331) (lf 59930565189677)) (node (node (lf 10330428900450345598984) (lf 1187845) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11879686313) (lf 8781650092566125297862) (lf 25233924152)) (node (node (lf 2080595991) (lf 10201735192) (lf 2080595991) (lf 2080595991)) (lf 12416622761) (lf 122060556427466) (lf 3293455))) (node (node (node (lf 630829) (lf 3244351) (lf 630829) (lf 630829)) (node (lf 127005338427555) (lf 138550948364346) (lf 127005338427555) (lf 127005338427555)) (lf 1564857) (lf 61029808136231)) (node (node (lf 83418980840616371454885892) (lf 3539303) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3288703013) (lf 22012264456) (lf 139104127590605)) (node (node (lf 7969822186296669536392) (lf 14362386518) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33538661720085) (lf 186922681647124) (lf 16980484285)) (node (node (lf 8191210140627843104918) (lf 15302008932) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1414163272302936090) (lf 1135028616360984732) (lf 3162395))) (node (node (node (lf 385031) (lf 3490121) (lf 385031) (lf 385031)) (node (lf 10920688686960707141640) (lf 139652339056726) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 6644359235) (lf 136904835915945)) (node (node (lf 30238247673875) (lf 3424627) (lf 30238247673875) (lf 30238247673875)) (lf 15906349229) (lf 129207314800843) (lf 8523735119)) (node (node (lf 120409073885339) (lf 1187847) (lf 120409073885339) (lf 120409073885339)) (lf 34638307581975) (lf 1540282755446358038) (lf 2089209)) (node (node (lf 6644129827) (lf 117657945423896) (lf 6644129827) (lf 6644129827)) (lf 68723570810925) (lf 69825364418639) (lf 3309861))))))
set_option maxRecDepth 524288 in
private def p2477157 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ed43a68b9717cf01440b0815f03c203c45f34bb58b4225645eb8b6d984a225a5a5c95d101625142cf80fd185225646098b4b1129233e340867f119e25944b4837f0c4e1be45da8b6c986f30dc4b448cf8d0219fc4b2896916da1be4467876b0f3624c261cc1e102c130de5b68964986b022421b88618f7a23ac4304c33847e199a42bc91910ad2d1e3178b43897a1982405c80b12e22d0c1d58b9e96872d0c5a389509167245c4594b43901625c41d28b4298630cf42384c13805a00a42b147c18e9e1e0a3cac0890f2a1f02405cc13101530be1fc83dc985b20bc3cb88bb0c4530ae46a892b10ed2d6e2a685e30b61202e4ae80fd101604cc5ad4bf197e2137a5adcb5b0b362f9e4ac802d00522f9a60fc89517bb247c45d4b89805a009c5c44b5b805a00a45ad89590ac622543cb88bb175e187a5adc02d004e2ca42ca85e10966136c3118bf910f5226e24184ce9017257407e802d0052009c60f8b5b084e257407e802d005600a4013878112ea30a44ac8563112a225c44d87970f321e743eb880b124220d40a087550ea207841f986c512ca2f743a684710d020cb4142894897bb00ac01483c317b930a60168027165216542f084b309ae309e43d8c258f32308e45e861c98431c2c3b44b5b92ba03f40168029004e1dfc4bc8b5b183f166c4ac8563112a1e5c43c88bb09ae18742598c1d8bc216625adc02d0052009c5ad89590ac622543cb88791176135c30e84b30bc2165a5adc02d004e2d6a60dc5e10c45204e140879f8f3e204a406c90f101930663b68c1796f623225b6c02d00562db260ac7a11252300a609c10712a20d0c4a6834b12aa00ac014878112ea0fe45ef836898232aec4184c0f9576225a606c6f91817189c3304c098c4e1992603c6270df2198a602c25d0ce5300e2f6876c98031dac56acad512512ffe30f876917fb2dec45c4bfb864a02725fcc79911792fde2f8862297eb21542044bf3923e20ba5f8c87917df247c4654bed879a1d325f5c91317d3230c3ed4be78ac622543cb88bb0c492d6e59485950bc212cc3b68b5b12652f963cc890c8fbf245c3ef4be3811205d43dc87e192321f825f0c6c5165d2d7e5af84de97bf20c43cc89210ea92f761b3894c97b715f4295876897b31e84494876c86eb0dd432c4bd7805a00a45e94bd592222c3c3314bd38a8a1582407c79b101d2f463028bcf89fe171a5e6c6e100e92f2e37f876897931f8448c87ce978f242c5e2c91f12392f0e3cb891d0ea92f065bd882c977f166c3a64bbd905e1e5c4058280968b00b40148b44977719ec3a6480990721e844044bb987022b644164bb78c0e17025dac8cb0cc62ece3cb88d69763179c3b64baf8bc2164a5accb59050120264048280975b18242cc4bab967e0d8a5d4c5010b8d20de3cf8836974f22543cb8ba592161cfa5d1c41d00e92e865be873e973f00ac0148b9d8e82242c5cdc91f105e0d9a5cbc6810cfe25944b48627172d2e663ce889a972f00b4015802709be21e43cb88cb0c8d2e562b08b93919e23dc44c4b9186ce2e3e44d88c310692e3643c8b8b923e22525c4c6f909be1dac5bd8876970f12cc33a4b85878e1d325c1cb0510652e061df8233053d2dfe37c87430ed62df64848b7b925624a25bcc9110f3621f426f4b77966624225bacb150e812dce486890f11e52dc6303859896df12ec3304b6d8c4e191a5b5c87d11ee24425b4c34f16cf0d340114b65920e20125b1cb61129921363d0884c96c300ac014836696b32d644074b5f90fe20425aec6ff0ed52d6e26d887f8f3a21fa5acc79b16af24443a14b55898215f4296866096a7228c487892e96a302242618b4f8f7621ce4838872969b15342fa84c10af92d2e3cb8b4990f22cf25a3c34312992d162a3856096871d0c5a0c9110f3621f459e436186c22cfe3a08b13962620ba59ec02d004e137a59dc34312a12ce6417879710f2137a40dc8eb10352cde1fc8362966b0e6c12483670cca20b4599c92b11a92cc624d8646965f189c3224b2d8362177428a851d0d592cae36586cd00c12ca62cd8592964f195c32a851b09510b1629d82c4964b1c7429d809c96470b2c3574b218c521acc34b4b1f84ae19fc33a4b1d8c521aec34a42c58652027215fc17f030e061458e8023057e0b1403a84f301392c760bf818509ea13ec03a82bb01392c6e28b82f300e92c661f385c0962f0aec1f84b1591962c4e48f890a9623042c0848ac4961f23dc46d4b0d86c62c2e1078658961311543088778960f061c2e04b058f36233a581c10707052c0624d855c95ff09241c04afd913e1e844494afb8cb2194c340823695bf003c10f8ade95f3173c03a4af7882a2b3a57ac35106a6008a579c6a90d5e0bfc28b807495e31c6438b809c95df1ee4576c0610f171e2c3d64aeb8de2198a574c78701a62b9e3c2800e95cb14043564ae381b62b860078adf80c21e1448b87aa95bb1d041c08adb92122b66495883895af227c56ac7a115a7242439d4ad191aa1982567c6dd0db601d2566c4ff1597182c2df4ac9885a1daa563c4fb09112b16126824f1587003c044878912321ee2560c78b157f1ee40444abd8ea22aee3cc8920957312143534ab784ae19d255ac11b0b292ace12e8674956308b41a48373004612942b84aaf81e215c2556c189002201d2555c031017e068c0c4808b00e9) (ReplayFast.packedGroup 6 0x248464fc799119a1912649c9f318f717b43b44c4b8de61caa55dc49b09bd1f6e55d88cc81bf312c06f47ab897a19923cec0ab014e097414e47878e06198a06fcc93138632ac10e89c701be0f044df40df8f5627ac63d8c93138632ac1cc874112261e743ed89090f4220e464f8559043a271c10988fd13ce18a44bf893f06861cdc4e5854f0aa2041c1c2800f196209c43c2813f0f0e066406f4cbb8932190a65cc54f15cd32c61cc813d04e20ec41c289ca9957327c3d589eb18f615d464989c3043a271c1078cb1137e0eb43a0890912261e843ce88390fb632ac1bb83430192272c083838504e204f2655c3f31926270c10e89c7123a106c6554cb18152029c045898301e205641a48343025132ae66289e6993f279c63d88fd0c52274c2a2873698f7324c4e1821d138e275c65583c1123a279c65c89e711961eac64989c3123a087410d821313ae32ac65d89d3137e225463d848b193d31ee46587ab1926270c48e821d0436084c4eb8cab1976271c31d8c7b0836019c0328cb098f7324c4e1821d138e1eac4f58cab18f6279c314808f0116260c03380630bb233042db8505090e0d0c6328598997726fc4eb89c313d6271c63d89090f42235402589e7198e32fc2b48567194e12642478cba997f279c65f8cb89997122c2b94cbf93ce18a465f848b0aca190c664c6b10ec532fe04780670ae632fc2e58506998f0fcc20d8cc593de330e35d87529983270c48487a111aa32fe4c18943068e0d241a180231396122425984c913c632f6124866499770e644bf893f013e15cc064874312261e743ed81411976079c5704cbb873204f41d880ff139532ae48e89e7195632e64f78cb38d761d42655cc93138608744e38895041e32ac4df859d13a6126c6598cb78192158a65ac5490a962b82659c41b06ed32ae64989c3043a271c107863b1956106c033806506ee159c658c6e70ec532ae095821d138e083c20d8caa995f0d1c1a480228d7b18a435e849d0c8532ae031894306ee0d2407b4c9f8c52190c2b1855d0d7a327a3d5c8cb13ce18a43d58ca2993f152464f47d5907224ac3ea4c9f92fe24fc04f80cd01ae2b823d5cc931386126c4e985a1137e012c24784991956190410e89c70426086c47e89e70c521cdc2d089bf13ae25fc49f809f0aa2003c3c287870f5601840f389bf13ae327c656c3431395327e1d08107027e1f543ec87a10f3220e4479838504de1cca649c20f0156029c64989e3193e27ac33f8749054d32ae2cd849b13a5327e64f89e71196329a654c6ef0ce1329e3148ca38d66190a64fcc9313c6083c4f380ab014e327c4e5825d07660a7264fc64104da232c39d890d0f3223cc64f8ca3194e1cca3c4c9190f11329e16f873b121a1e6447986410c5225fc04f8c7513a61cac2ce86f50dee26fc0818ca581121edc3c38823066d328e39d89130f3a1f6c486879911e624243d088390c82232c3148ca318ea274c2ce89bf074a0e12651c64104da083c4bf893f0156029c04f823f03ea0a741cc8c750932274c399872b0b3a0b7c18589bf04a620043c387ab0ff2018411080d503ce04ea64fc739041e02ac0538c9f047e0a741e585a6993f275c39d89090f4220e43208739123a02a40538c9f01fa041c4df8ca307320e7c0ac89c701e2168a651c9d7123a190439d89090f4220e464f8107137e03f439c882f07020f2c6514aef95de0222651c427015602a405381590192168c07889c706ca32861f98470993f02ac054838507120e641cf8427138e11c41f9841b0ea627ba64ec2df0e65326e083858081bf1f2406f4c9393ce18a435986f11925326661584d49927232c3218c9313d6325e39d8c95921a1e64479872a9927126c4e9859b13ae2b4625e872b11de24ac5684c918d3a1a5c28684ea991f0f1c1534c8d81aa0d925e9c0d917a5322e4bf893f013e03fc0818ac4991317842e04c878f560182642c39f0e7d320e3be89f299031d5463fcbc70e7d31f655e890c98f70e6439f4c798a8a31de06c855e98eb126c3214ac195821eb2639c3ab0e7d2b9e3c38ae698e312f42be4c6f92262e642af4c6d81b20d92635c2af056616c42d7816b02e213a42728ae09107245c4414c69890a144c2574c678eaa246c3d0892915913196062812298c70ecc630c25d05492e8e20f8ba298bf14642544c5d8a3212ba62dc3a70096050262cca7f0b3629c262bc5e7150d31562e385bf0b32030c2e8818895f3174457c4c538b3a1652628cb150e75313e19f82a6989b158444a8c4b8f2e3126485873a988f2b543b64b4197ca1cea467c8cf16821cea622c8f710f91e6e26d887d0f36244439d4c438d62194a5dac23f0cf12e6e2f1861e969310b46014b3b9716242a59cc7a1113e15f2467cb4912e22cec016802b0052009c5cd87810efe25d44bc88cf12a20d2c4aa83f916720da2467c39b119e25225cdc399101625143bf8979173625742f68bb50e992e6e1cc8b9a98831d445f3cb7b12352e6e40589451697167c3a64b3b929a2d241cc897116962cec3bf89790e8a0e64405894501fa24fc49c8025119e2f9a5a5c80b128a1d342cf895d0efe25e42f68bb4969325c45a5894d005600a45cd8b48987f24ac4644c3d980630ee5a9857c9853243c4514c2595fa15f25cbc92b113d2d2e5a5880b128a0f2407e893f127200943bf89790bda)) (q (ReplayFast.packedGroup 6 0x370c68d858f1ba227cc6ed873d1212376449586ef10721de46eec4270705376e03180671aa6177a6ecc4b30cb6272c04589831216244448f88f7123a236c6bc86610cce279c313823f04921d444ef89c30d62319405580a71306023c08a83cb053a08cc11484cf1ae60d526e8c4b3139602ac05486f90e76242c488890d123e23dc487891d11b624bc3aa86670ed60fcc1248427138637446ebc3cb08e1373e68d859296cf346c2c9877d13e6346c6e185cb13a61cec48888f711b6242c48f88951286260c6e7811b023e163c4df84b31bae278c2648b669baf1be433087350abe03646a34dd5884e1daa6e7c9cb0efa27cc68d873b121224ac41c80ab01520234045858f1b9e0e641cf89c7083611c46e9c34508b5373e4e580fd0706272c07e80ab0152109c21689cf082211c46e88dcf07093746045898318c9373e4a189830796270c12489e31b8b132457a4dc393b6370c6e289eb1b1e320a6e6c21d06cd372e2be86611b932c3c4524dc796fa1da26e2c7811b87018c03385dc9b831b1463e48a38ea2228c4904dbf84ae19ca6decd5319f6272a6ddc67b0ce5228e48788a30af936e667687429b6f081c32c4db58de6357c6714db3926236c63988daf91ee23d26d6c48b1b5712f426a4da995ea0b3259dc73b167615726d3c54d0bc6369625e861d1aca15f26d1c2330cfa195a6d0c6b31989367e37c8d9d897a366e61d876881bf279c35980df1989366633e865286ff0dfc3334d978f76022263ecc7d0e75365625e85809b2735e46c8cbc70e7536166c2861c9b1f179c68c4d8d874a1d0a6c5c0890f7a23ac3f781e89b132ff430f4d87917a18926c2cbf90e85360e4898d818c4a35fe46188c09afb022c4c180f101d6048a6bdc4451ad535e635a87509aef007c0c38cc09ad71dfc6b54d6f8e8a195a3cbc7971add35b65e3875a9ad727ac68d87791ad61df46b64d7581fa0e0a6b9c50115ca0fbc2e34d6d868a271c1a589cb073e260c4a18af51a36019c03189ef0bbe17746b685010b8e1cf41f7890b15ca35c63cb86b11adf24743a84d6d93de0d144e3834b13960e7c1a8898312862bd4047808d00ce019439186e9059e0fc46ab85bb13be12943298669091135ae68d808f011a260c033806500c6250c3b089ef06962bd41a8834507ce1de44e589c70efe27ac2ee839f0b8e140424287230dd2355c4ef86590ca619f411b4d698d8a190a6b0c0a9014e0f242d08d4c97bf2f7c1b147a1913e1e8448d87549a37358468d8d258efe27aa68dcd611a3627bc39d890b0f2e2474692808f011618542db87510d621ad44f387710d4d359e1fc87549acb2e5c45c4d6384920e126b0cd25011e022c30d4d578e7a1b1463e4d418d8a1d4269fc627197934d6599891a9a5f022c4c18147017a048a692cd411a5e34d469285e1011e022c30c85b71aae27ac2cd8d3e9abf1cac6aec9291ab724ac4774d3f939627cc4f78d3f0e8e0f341e18d5b12521e8448d87510d621b144ef8cf50ca9356e4e5808d13061da43b68ce30dde1be421689e713c6273c3398b2304c934fe4f989ef0e9a356c3a8891b0f4224a43b68d3f085a0d144e74d5b811e023435886c50d6a277c4f3867b1ab31c9c3534d579a5e023c04586190b7216dc6a089cb1a6a27bc4f98d250bc2354c6ab845f08ca1cfc04680651212242c3d08797125224743b4876d0ea21bbc21686b1139e0fc41a886a7059d355e6928d411396354c6978d3513de27cc2f0873f015602a4484890b0f421e5c494891d0eda1d546aac4271941354e05480a707320e7c1d289c7137e16746a6c0f102c535066a089eb1a9a1cea6a8cbe70ea9353e5f387689a9b34bc69a89ef13e6178405580a91212242c3d08797125224743b68755084e0fcc23883b1138e0fe46a5c34b139d352663e873c9a8f0d0c4e34d458df2350e56a87689a8334bc4f98d350bc2023c04583b70c3216dc1a189ef015602a44e38d3f12521e8448d875507e60fe4238843f139d34fe05580a900ca018c3b4876d19c61bbc21389e708e21abc1f284249a7b2f1445d4d3b876e1d3269cc0a9014e046c69bc3bd02c134d6692808f0116172c30c4d3393ce34c6378862f0cc134be03180670c0e1df42ee4ce78966339a695c0c91a5534b608d8c529a57122c2b84d29843a2cba61fcc3f1071349e56a8ce29a4b346c67c4d238d4e1bbc3b44d218df21da23ccc8d90f3224bc3b44d1b8bc2346a68fc67b0e4d34763588642969f2d3c0444d1b8f0227ac68cc61d17f21cea68bc7691a2b24a43d08d1391721872688c0d906cd343e3138d0d8492198a5d9c2490e6e198c5d988fc9a170e04684c92f1a0f243c41e4d05925e340e48788d89a03046c1da816099ff036467ecc6f0e8133ee05480a707320eac4df811b02c133e603380630bbd33de0cc861e99eb01944a18207046d229e45388c3108133ce450891f11f933c62a284bd093615f457e855c97f32fe44864c25984a336a677c3ad0e8133b65cb890899d7041c2bf4ce98a8a1572673c6ef0cc1339605580a707763182671c6f30ed133862e585be99bf31445984cdd87e61d8a66dc5450abd33663bf89f299af071c3114cd598a21912669c743162a1912668c2610cf1333e1308674999b1bcc3b489290f42331e4648644998b18a43224cc18a0a171a65fc7030cc132c63798c7a9957) (ReplayFast.packedGroup 6 0x1caa593cb271c4b00d432b48fd91fa1cda5fdc04517f5388e01880350ae138862a38b009c3f166c2b74e1d9366027270dc1d90b31386600f8e1780420d5270ac6270c522a5a679c73719e633aa709c9170f6d384624285049c0b1cdc679857c9c0700c401a85729bfb36b44f7889513be1b144f78dfb98fa27aa6fcc4450ef123a648b88e89beb022408687bd11d61f4a6d6cdc30b9622546b58dad13d52e4e2ae8b930c8d36b64ef89d30a8a33e624d8b3a99b30fac0c44c939b9215f25eec49b09aa2e342ae48958f022252558cc4118f523063588750912b22544f18da91ad6225467c88c113c6250c4c184bd1bea277c5ee88d5125623bc43b872b1b5a1ac4558865297bb22544f18d6b097a37d44ef89ef19f223044a189830cc22f7448f891d0ea2336464986b115631a0432c8ab119e92f764508bdc957b190c466cabd119937d64f786c5112a278c6f2c6271bf219825eec8bb12fe02a4053809f127e199c33087350c6218745ee85810bd626fc07e8b111bea05826b4c6271ad133666d6887b121e22f430e85ed19b123064f78cf91ad622544f185650b4226fc25e88c10e6a02ac05387490e8a3794490890f10f6236426e8665009608fc6fd4de58ea21ac43628de4918322544f18cf91ad612f42d089bf0aca27bc5ee891f123a23043a28c930cc236a637c8cd89927189c3a88c4313bd230646a88db125623dc45c8877114a23025eec879114222ec460c4dd0b0204c431248959b8623042e58c931c0a37f46b58d1b112a14042e38ddf0eba35ca44ac9df13a615142ba8983011e133424d86710aba1c4444a8bdd1c0523066498e051bfa370c6b58d1b13de36a42ba808d00ca250c4c1808f099a19c438888c113e536a603280670a02171c6ef86ed1ae5324e6fe8e051b8635ac04680651286260c70889ef0b961b544e986530a8a122c2ae8893125624a46d486ef0e22324a708cdfd1b8635ac04680651286260c66c88c18bda187445d88c1123e230c48e89330ea21da435886ef1b51383e3628e0e912f243c44b4e0f893638362ae8e0b957a225a702c67b13be38144f786c500ca019c3768dfd1b8602344a189831b521bbc704c72b1c0f1e5c4784e058cf6277c6b58dc30b96274c2a2849b0aba225448f88bb0ef6380e4f98e018bda18726fec9e71bfa35ac3bf89ef0d6a27cc2f68dff9882338a6fecd6b0ef627cc37985ed1a2d37ee15289c2995732ac3a84df7921e23326fac3bd13951f6648787d89ad735ac4f587811be9373e6e789309beb37d46b589eb13ae018c033859b0bbd37d66fa89ef13ae35ac4f58d1b00ca018c2c980fd19f237dc4e38dfb084a33644e78d671242243c41e89cb015602a4046808b0eca10b422d8383073211c26fdcdc31a36275c2c9858f015602a44a1898315ea121c24185c70ae20f9c1f58d2f08e137de67c8d6b13d6346c4eb85931bea022c4c18d6118c937d64f789d71ad627ac68d806300ce177c2cd8b290b1e166c1db874d1a7226fc259811f1bea37da6fccd350ea137de03189431306023c44d8571068603d26fac67b0cfe277c4e186c51be7012c3a88df189ba37be4908ded921e21ea6bac4271ae937ae0cd861e9bcf18bc3818d0c9087219c4214de58ca6277a6d4c6a70d5214041068da89b9f2c3c3304d6b81be275a62ac0fd0b312d9e00f80c31981037e6e180df0b9627bc5b38d9313cd2d9e6e180df0b961ce43c18c5513c6370c5b380df0b9627bc2ce8d1b0116260c38887791af6112c4e78d470e76242c48f8caf123a359c4e34c559b86037c5b385cb13de159439d890b1222242448f88f71256247447a883911963154213844b088a272c4e78d531ace0e046ab89c70ea209244ef86b1138634ce119865898ab346c05580a90ef235ac37789cf0e56359c35886c5138e1d544ef83f30cb20db423848cb8e721e0a06fcd331a36370c2cc80fd1b9e272c67c8b67015602a4045898318ca053c39d890b1212247c49588cb1072037c1a289c7073e0e0c213841108e1037e4e5859901fa03144c1808b18ca053c6f380210156029c4e78c5506aa140406f89df1bca0e0c1c483a3047e270c6f4c2330539379e4a1898315ea008c4e78347138e0e7c1c18de5885a320a699cdc319f2274c68d89431306023c03384b31a661324254873b122223dc57a887d09aa126c4ef8caf1bbe171c28286d50ca6196433e8cf49bbf022c0318ddb818e0622699c4b31b8633e44e98d1b0116018c4f1873b122223dc43e88db1bb6007c24385c70312135424d89df1bbe34ca6f1c6f10cc1377e36a8d729bb7260c04784ce9b9f370c68d8dcf16d2121c6ef85c69b9f346c6e189d319f2376c4f1873b1216247c470882f011a022c0478599023626fc6e789e70e4618bc378834b07220d0c4e78c550ef2271c27089f30756036434e8b7f07ae0d926e7c08b1286260c6e74ddb9a36376c08d859909922da26f0cb6b09a92da64a1898316d1377e045806306960d3c0c44ddb96ce1ce42d44dcf8b32047c1a5834d18aa14040114d47803e1324091859899f7189c3628c7496cf2d9c6e78d4713de33ec39e890b123e24746b38d4a9ba31bbc3954dcf96ce27bc68d8dcf13c61cec2c784c91216247c48e8dd09bb3126c2b14dd19286260c65789c71ace2bd44e74caf9286260c6574dcf9396373c07e8b6713de))) (q (q (ReplayFast.packedGroup 6 0x247c4704b2b850e19ca578c5ed1c912b0636b86a70a26194a46dcd6d0e7d227e2a68a628b2f1bfc38085970ea121f670980888b2f1fec41785969073137426f8475093d20be2008754900b0c5418983808ff710d43d6c5f30ed9165e5608b2a857f165c3d68af1079627f41a58a3f077e28ac232846b057d1eee06a840106c90afe3b28a6d18e624244958839121a243c49788bd122223dc43e88f51216247c41789d112b226644e9895b0f061eec73287310e56299417186b1057e299c3b18af90c3a18941188301037a17c40f382c314d61dac35b843315dd1eee1cc89d113321bbc38086f90dfe29a431281e501121eec48388050ff619cc338823f09660e14430c13109b91fee534839904da2664147867d0cf2299c25984dd026204dc1c28367042e094a2cbc7ad14da2bc41e589fd069628fc1df8a2b18e62424495889f1072243448788bd07320f544e8899914e2165c531810707060e1418887fb0bde17ac43047fb8c46160c0f284b910c1165e57883cb0f5a16a43be8a6f14da27f41a58a3f077e28ac639890d121e22f448888f711b623d4485891f105e0e6413689d112b239147208e610e621cac3bc82e30d6a29ac3888a690b2e39cc12787fa95e32bc453887ad14da3aac5788a711b8a1eb45368ea714de104439d8911121a23dc48788f5117a3ac44cd895b0dde1be474b8a689b8b1eb45368af114e23a9c53784110e76244448688f7121e23d445e8dc51d631cc41968eaf88e23ab60f086249b8b1eb453684111b8a3aae5318ea98bda34626e2c6f914d21bbc3d68a6d0e76243448788bd1336256c31281e108e20a346e286789d4f2bc43d687c08f67018445b87b29d4b17dc751c54d0af93a7e39a86429d3b2d044794af18f5a29b41a58a3f0efa29bc39d8911121223dc49588f511b6227c5788a631d3e3a72750c6b10cb13a7e4e8895913321bbc39586b514d61c4453484bd0cce198472787350c6215f42f58b109d3b1eb45368e999cc21de2749c6b50ea52bc61a58a3f0f5a29b439d890d121e22f448888f711b623d4485891f105e09b44cd89d112b2274c73087790dde1cac39886b50d8a1b34365832d14d61c44578834514d228ac739839f1d260fcc1b1836504461ffc45b87b300c206643124e9388e207b40e68e918b52164a730c5e11a31397e6af8c7a8f6f23d447b88be8f5b1eb4531877f14e217b43db8af39a2a31ea3dbc77f14e21eb453185ed069628fc1e6826d0dde1c0437c86ff0de629a4535867f0ce219cc259823f04b60d145158e4913fa2bcc3db4e49820e0e741c288a70b052bce4e9895b081e0f9457947b7933627444ac899913a6256c57a812b0966131c243809d0d4e06d40f686b1011211c43db832d122e1ccc3d188f3009a24a6487887b09b920f6259858e8f73392439547ad9d320f341a58a3f0efe1e045388a6f068a28ac41e859f0e8a27f41ce87ad0f7229a241ece930e9a19fc53447b99336274c4ad804f14561ee41f9840f081a119c03a82a5054e095c107823d06c620cc47b8af511ea128c621872a8f73266c4e9895b009e0d2c51f87b9065a1cc447988ef121e24ac41e89290ed2178457a84c90cea166411f88d981fa0e123dcc2a508e2096c57a8e5f099219c42cc81d11cc11eb65158a3f1336274c4ad865b1d26167c3a289fd009e1eb4398872b1c520cb435886c514d60a941538a67040608c457d826b15ea0c9c55c47ad93a225644cc88f311e223bc487891f125620c441e88d9123a24a43b58769086610d42f880890f72246474887ad047e0a8c107836701aa2cac3a84e939d26299c74dc6810e993a4e362872b11e623bc487892b11b224a460684b31d253a66377899b12b61dfc53886f914d219fc74bcdc50ce1315662a83849d2b189c5334e939cba1da23c4c789001d3a461c2866701fa12cc60e87688ff71fec19b89191049165e484892b1072244447b88db070a199c07e84b30b2d1fee36687fa9d1f35e45354e418dde39023c5c33700c21e2c412486d920e21b2731c1d30b8d0afe7328a651336274c4ad86b10d6629ac74782c31cc62be42df82bf0b813a3e5728af49c8b0e641e68a6d0e7a244447b88f508da1df453786c51ba23912746c309060e0e02722cb091c8a1de2745c3f301920d92435c91910d53a263598a6a9d0f02fc0d180fa9d0b07842384e838dde3a0625986709cff35743964e7d820e27f273dcb5319d539e65f387529cef1c443bc4e758dde1de2739c24d0c66198a738cce314d539be37d86fd10c30224430843a9cdb145c3744e6b8bce39a638187689ccf0b0c1f84e658bce350a731c5e11a85398629e809c8ff71eb43fd8b2b044603541b34e5f839a319272ec5e10b1d396e30387789c8b1df4537834b147e266c4e9860f013a0cf47228d569cb3072c0d081f09caf07843114b7796ee1cea727ce4f0cc1356e39588d59ab6235272ac4fd0911394e47b86ef11b6199a728c54d14c9393e39a85809c9b1be45344e4b8e5a39263a98e47978a23c2722c399073e28ac721c40b08e139063bc8e3f8bc2187271ec6b10e651b9635886a88dc71b8c03986e490e3245c4384e3b885a0f7271cc07100de1b9a71bc1d903ba2ca271ac73f19da160a719c921117a37ac3aa4e31886a18043b64e2f9abe2b22716c5d50ba601d2715c5eb0c4538a63788e278d6a) (ReplayFast.packedGroup 6 0x243c1664ee18a7214d42444edf808e010c2ca4edd9c522812297c52f01591e1e31787869da73b4c76dcaa30d762a5276ccec719c6292276bc6f10d293b560eb81889da72a8c7658a949da33854767c6bb0c853b3647b88c31d9718a43214e2580663892764c015127a2aaa763c42d0ed93b165068a251d87012c26e4d3f952a289454e8d3f149d3b06309853d0c32025c0ed87270cd2165275fc53d0e4e185e04b861a8c27185c04c86129d7b0254048861a9d77076c0944eb986ee0d1c11c4051814e014275bc5710ade14642ee81ab00a2058a75ac6b50d8a2a3a759c1890b892aae25285010ae61a9c48785c50dae2aaa758c01d063e0b3403280169d5728040838a429377008410685030d5d24163538535120926de4d785dd0ad926ce01a84a5132d26be2b881af0ad924f668d85c9127926ae1a082f905da1aa24d3c4850942260a4d1cd670ea21b14518499f8d1219ca4b1c3f90d8a258c4cdcc110ea5265e1aa8043008a0e5a4c9c5c51306263e0388188931700cc0188376930f011c02286788af315e41c249838d4e243c3764905920a1aa44c0c659120f08344834963843a2cda49ec5b70b9a243c03a4939837221f2495c50109f216dc48fc4ab0ad9246625289178a021222487c6a705e61aba483c2ef046d241655c84a70a061a9a011c95f0045240e4ad89029203254c48048ff92ee23fa47ec97311f923ee4bd88fa91ef25bc47b48eb929e23aa463c947118d23164b588c49187259c46148b7929622da457c957115d22b64b188ac813b250c04e48ab928622aa448c941112101060178040806f24ec01b4865804a2192028c02f00a1013e017804e809b028401c804c813b24f404e401b8036027200cc0190139005e00b809c8047267c01149039336008a480c993004523fe4db802291fb26cc01148fb9376008a47bc9af004523ae4c78022918f261c01148c59356008a461c9a7004522de4c58022915f265c01148ad9346008a455c983004522464c080228127024c01140918122008a023c047004501160228022808301040114037806e008a432c9390045025604a80228087010c011406190ca0182007c865001d022645b80888f2322dc3c84889916e22223f8c8b70fe11ea645b87a88f6323ac3d8479391d61e4a3c7c8eb0f1d20a647588288f1b241c3c64849920e21223fec9070ff91f4648387d08f9b241c3e647a7920e1e9a31cc9190c71155e48c8556910b246444248179232205a3e5c9190f951f1e48b87c6902b245c40a4801922e20023fbc90f0fed223e48f88fc8f87247c3e140bb923e02ea446c91f1159213e48f884e8feb24ac3fa47bf92561efa3dac92b0f69219e49588aa85d7219c17547bd90ce1ef2429c86710a51f7643387dc9043230c457451191ee14423e2c8f70f89080647b82008e6f241439b481f92061cda3fbc8ff0e6d1fd647d87368fe7240439b4639918a18e23f3c8c70c71155e44885568f8f223c2ab4511911a1442175c82105d51f1640f82ea84031fdc10047c38fea08023dfc7f30401067e3f3819e81771f1405d47bd8f8e02ea3dac7c3017502263df80888f631ef404440618f6a01823d7c7af00c11e4e3d88060801f1e4c00747918f22003a3c7c78f001d1e363c6800e9cdf1be47374cab8d8a32aa588c03b16212b1601e8ac49a8f0eac67f4d398036351a3c2c02b0f092d1e3788b46973f0e7c5cf4b25808e2c92087c03b021d07a605181e881bb00a406e4337814a0cda110c02b0441088e0158222822300ec088410d80760432129c03d04a5094601e8250898700fc261449f805a127a026c027009933962cf8d389137011c44d4c5f806a317a632c67f19c9317601a8c5c8a83010c63240ad815a1502266c0470999134602384d089a7011c26944cf808e133a256c0350959014602080508a8702b42a140f5806203d207cc03101f103de01880f681f700c407d434181560d02027c041009d07c605481f0858b011c16241238086048a092c0430249049e021812684cb01141324129808604a2254c035095109a6022826884d701141354267808a099a257c035095d12ae01a84aa896300d4258423d806608f211cc033047108ee019823a846f00cc11b4e5981523962743c0311d0d38462898e1098d300d463447858c4e18c4319800f04461e1448b87f89d4f13fc3564e8f899619e2654c4ff0d4d247611f8adc921b0e04684876a90f713fc2df42bf90f629b415f844514e2109c39d890d121e24bc48e8c0095eb13fc38986a6923b0afc2228a711336274c2208443013a109c48e8c0314c524763798a6b0dde109c3b685e71d4d21ee43d82bf088a29c44cd89d30882110c04e842712b61e045378ca90ed624b448f891d15ea19fc33887131d1d32a615f899b13a61104221809d10f619fc4ad8ca915eb131c57a487b857e21ec5368a69088a29c44cd89d30882110c04e84270e762434487892f0ed6300c3b686ef0e06298c2f38a6b1d4f299427f8bd107da1aba47ac4ff0a7d21ee53482bf08be118421f844514e21104213899b0f0229bc37c876b125e24c448788f710f623d47538a670d021cac35886530caa122c11484df04d601241524ea78df23a5e362872a91cb23dc4724e4598fe330a720c4330ed52e1e11f8b869c2708c41534dc596f6338a418c90f106135b6118865491c3)) (q (ReplayFast.packedGroup 6 0x44605b81109fdb20cc622804b15753fae79584c9164d3fa633d8a9b1fcf1be47f2c24912193f8e10482cc9e2f10c478b4fe1905a2fcc5bd8c030eda29f42f0859f0b263f7c08d8a4c9fbf20ec4968baf87061db407e8bae9f7b1cfc4858bf31e82244c6bf82111f823ef47eec7670c393f6e2a28a7e998f1fd46634fd9869a0d3c47d4fd79faa09842cc86051ecd3f5613084cb1ecd3f4e3798a9e9fa3365c3e8810d01a6126c2b04fcf8e7e242c5f9836701b23e5c4898d7f12122dec488880f0ed61db42f985f106263f3643e8fcb8fd23d527e4c0a1014a0a12156c2ad07bd3f1e0b285c09f8b126c2ae873516610c4e185831304f93eee39f890b17163eea7e0c73f12122dec3b685f10be61dac4858bf31f2e213c5c5821100563ee47e085490aba3f0e23d888e9f831e3c3c687e51b2e05d418783e09f6b085c39f890b17e63e5c4278fb91f820d7c7da4fc18e7e242c5c58cfd0ac63db424e8c869f7f21f4643849d0ac53ef639f890b17e63e5c4848b7b17161da43b585f30be210bc7ddc87d1b2e321c2488fb90f193c265f98bef043a3df47844fb98a96034c67e44918a9212442ae4fb7936227a47db882d15b221341c18f15016e0f727dbcf9706ca034c4d889e91e2a3edc41d4f158706201478a810e9f6f213c7dac3dd17c60f6a7d9c55d1f63122c32c4ce5939626fc67289d69f5f126c3244fad92ce1b54379896e9f571bcc5474fa98c5229e27d3c3cf076e27e27d2c5490c6a1fda7d1c2c10d513e862a2857e9f2f0fdc06d83649ecf006c00b80448e1329bc5118aa51ece17b42f885f30bc20ea439f890b17e6242456c8911188a203c42787090ece3e5c1fb8f9b86ca06541ee4f978dde29f45f98a23154a0ea44f689b514de3e5c1b38f9b149a0e0c1c08805016208fc1248abf15361f2c33c80dd096604bc26e4f9b8dde29f45378f9b0df22a6a2abc557111d3e5e3778a23154a0ea41078f97149a0e0411f824904e22a6c7cfc6791f3b12cc26e4f978de63e7a384ca7d14462a9453783a90e7e242c5f98f7f12122dec470884f0b5625d44f689b50ed62b242178a4d157e3d74505870906c60d9410880cb01aa3e543c48aed09c618d435b86948e1329f45648a4d14de3d7450589ed136a1dac2178abf14462a945f98f7f11c20ea44ba85ab07ee0f641eb8aed1f3a0d9c065870915420d341a788ff08e6140479387890aae1324447863315351c267cb86350e113e765648a4d041e0d7c7ce8f9f95420d341a788ff094a1404793865709921a1a7cecac9149a23844ba897713da26d47cb87350c6a18bc3848a9b015e02ec07e8599069a13240234f978d2e143434e4f678bda29f42f885f30bc2288c55283a90e7e242c5f98f7f12122b64488880f17de25d44f689b5152608747c683f71f2e1bbc3b38f6715363e6c5268381047e267a7cdcf5d069a0d3c50588ff009613247cccbb505013e5e4848b7b122236bc4ba89ed136a1dac2178abf1f1e2bb27cac7e1102e0adc1ef80b302e93e4e36c86589f23012c26f4f8f8d8e1caa7b3c21d0c4e34a43868f669f1b08745d54f8b8d62122c3244f89843a19225f1c30f17c53e1e29a8e109f0b18c43198ac28e1318dc3c48abf085e1c243b54f838de62b225b6c54716da31da7c0c8bb0c393dfe1d48f409efb0d9c7bdc7350ab6191a7bcc7350c893dde37c8ac89eeb084410c8cb497072e0c1b34c6b86ce2e465c78562926b16542c984c9098a186404b826689030e9c197c0d9172231da175c481125a223449a8c6b0c6e1394273868f0f122b9c6438abf07ea086419782ea9ee7120431687890fd63dc60f486209edf19ec32b4f6d8a92152c5734f6b8bc203f45944f698aaa1e327b3c647157e143c5764f658096365c26e84df10e63d8e23a84c29b6b1acc6da4f6193c226a45774f5f843a34ae5f78bf30c8e34ac1b34f5d8b3a3d5e08d85929ea728944f889b912f218ec2ac8f530dee21f43ca87e910d221d47ab4f5b8c6a3d662a9888e9eaf289431d85590aea130c26e84d50096127c02e8f5583d218927a9c3a90e621cac19a83330d6e21f44348c8710720fdc13c836284032c3c317888f0aaa154c7a886630e0e365c3c682b3042208027a8c24704862b0a7a7c59d0ad93d363818f4b9b8e1cf27a4c20f0ca93d1e1d4873e9e8b122c7a1c6570ca60bf411b4f4187ea08641b14f3f8aaa154c0b78ac29e7b307c2ae4b399672242279dc6f91a2d3ce6245820f0cad3cde6b2861c9e6b2d4c3b44f33885a0e0a798c62f0e063cbe447892d0ed13cb629d84cc9e5719ec3384f2986662bba793c4a509113c9619987309e4710c42178aee9e4305c457047cd8f9a1eba78fc0a30c453c764ed801b002e00644564f1b9afe187278cc1b9016e064c0b94f17885e37d278ac7d11b2d3c4e1a682669e233b1c787c88f12593c360f48f0b8f261fba784cb8b17e6223c1b383630c5618b406d80d307ea2b9c6438f07893a1572782c627111d3c0e51785e314593c063f481e89dff22142764efd9dfa0e8c1d48a269dfb283c1cf8a109df33be477dc5e70bda29ca77cca7f0bc62a2a77bc2bd0d553bd6307861100353bce08385829de33bc450883ad13f13bc61d283a313e93bbe52486bb14893bb61d6804b05093bae0e881f09dd3097c33c4ee7949629747638aa69dcb026c29a8ee38d5e) (ReplayFast.packedGroup 6 0x22f442889710b56189424083671fde20d41f08b9905523efc35486d51521120640b87e1043a084415b8ff11fe60f8444981750fea002c31c407f81b20e9c2f885f318e6361c485807f17e63f041b3419f8146028431281410fb222f2088c42f01b20e9c2f885f31b0e2a944b889b120c6044409dc897106231dc8098366822317c42f9842f1b0e26c46cb87d101b20e9c2f6837909020fdc0f38f97033e20d40888be9027512062f085f30be210bc6c3897112e627ac4d890630bda29ec42882ad11e622f43b380d9074e39c43eb8c6a855b0b541fa821915f212042e08ff102ca0ab2635c97101b20e9c0958aed1d2203f409e87310e5609e42878c6aa00f09d43334e7197162fcc8088f4106ce08448034d8781b20e9c6398f7f1216244c5c58bf317d22d841b382111ffa00ec01c813c97f30de41ea8bf9144627044e1894b1312288450a89f51b0e1db43b48427086210bc37783b519c61bfc37c8a1f10fa28743f48fd720ee285c44b8c290a8a404478b857e9b0f27d44c489c10bc217cc2f885ed142e046c2cc84b31b0e1dac380873b10fa24443d18c45009a13726c3c5ed142e178408d85990966252c4e183d5084e1d9c1da8fd7072e1cec50e823f12222c3c3334bf99b0e1db43b48431085e1bbc5fc8a6f13a6256c4e8899914da0ea473886ff0e7a21f45f287e920ed2fe683c89e917f23c7a83cc7690dde1db42178431084e0de41ea9073154a25cc4f589b114120ed467186ff0df22a7c43e8a990fd241dc44b8c2920223c5c7eb8fa114f53f5e08d8397069a0d3c13189971fae13245d6507790a222f430f81e903220fdc0c98acf07be41d615486a8a0e73d1c838cf1b1225361e2f085ed1b0e29bc4e9895b14da27f453183a902361cfc2cc890b1222244c2598bf3188a35fc02883b50c4a13540f0848b02b2032474383670b82171c107821d15f2173c243853314ce3e4c2824d879b0e1dac834d06920db028c4f490678c4a2fe65fc8f469b0f0f5483390250146361a834c5ed0bc241b44188ded17ca3d1c5048a7b02361664259906907ee036c7cb906f86d209ec26e5069a0da2f947a385ed14f628242f0811b0b3212cc4d88971112e40446f685f10be616ac83488bb109e1c0455f84d50fc2125c0ba8aed07ea0f72836c6ef0bda1784428906d07ee41ac1ed83dd154a282453d82a902ca046c2e085c70b321d742e784870a661aa4282506d8b5641b45048945130a3ef2836c8bd20d317b42d5906914f625744ce8fbca0d317c42f985e10b56046c2cc84b320d226c43808fcca0d30ea47a3890b12222fcc6228b611f7a3f3e01c84dc9f7b0ea47de8fcea0cf0f54812906920cd40966818be51e8e409450450698bda41ac504906914f541ae1d4873f16263e5a834c051076a046c0c888bd069e03ec7568158a0cf22f48334f7f87523dfa833c42f0bda17c42f99067133a3f32833c42f0be217cc83383b5130a3f32833c767084e17841ea9067007e24ec01e89b1130a0ea408d873f0b3224441a6834f132e2c3c26486671351419e21785f10be63f32832c7011e49418e218842f157d41862239058a0bf0e0c07e8592a0bb300c3b68a2d0bc2405a82dd0170b3e3f7c5135059938e005c00d801911d524d608d8397069a0d3c49a89969e033c7c802861f10fa066478050578bce187262bc5e7209125f6490891b17ca2dec39f8c570ed9003e276888b00c225f40075055837e02dc0ba4c7f98fe359a7b7c4dd097a3dbc54e50538972137259fcb3f06c9414600c88b6a09f3bf41d5903b13e941363048605088e3872825c01911f93e565258f9514113e6e1fc8f9a973f2e7c4a84f9b905e248448d8831109a3e6a821d04320931db4823c92d208b2f146b35043933227442d585ed1ace2f8c5318bc513fa167c7ef5041905e30443dd4be38be217cc1fc8d671242246c418884d16f60d941ee83db0ed6032c5f147cd8f9a037281fc925207b35fc30f502f8b3a40ba086c5830afa02e4086503b8bc217b47ae8a16a0731f6c3a95037816215442bf50358e062a62819c0c90add40c610c8368a05f046c6298397069a0d3c2b6848300893e562f085ed1eba29ea271c42f08620fe42f887671b2e2afc3c68aed1f2a138c36086350d2940b62cd85a113fd40ae3f781e8804f00a4013880b027940a651f89fd202e298a813c11b02bd40961da9008a04720d45f4813c9c6b00fc01d8e35136140861b18f41203f0844570501d894a15b27bfcb3f1efd1fc63f881c91f9706ec30f47f199b6036c80887f1061a0f7c0ba87df1f951fc621e88630fe202240f48e2a8d27248448d88310fee21341ee83db03fe1a4c15b805b043205d40698368a0371a4c15b501981b60da280bc59f1ead40561b4855f202708447f850118a96034c2af4bdb8bfe2f6a807c52b0af930ee2ff8c3b184140364c4894913821ce4802887d157e21143f083af01b231dc1b4854b1fe207dc1ef81752017079c312500992e6109c2f085ed0ece29ec08d83970b320d341a78997047e12cc26486671531401e7fd90058be218727fdc87d1ff62afa801c6291469400637c8a329fff1bcc51a4ffd90fa2afc7fe8ff119f93ff606b80cd1ff7321c248878885bb0b741ef4ff98c5a18ac3c44ff78bda3e827fac1c707053fce63b8ff18a92152c3c44fef8386079c0ba854b0901)))) (q (q (q (ReplayFast.packedGroup 6 0xea483b8c8d0e7a242c4898bf31afe38d43098f1f127626144c883b5126b167449a4e3587521cf44858bf3122635fc3b684271d8e172c7018f1f130a264471a83b5205d42061318678a0ef07fc0888c8d1d8e0ea4840873d1216244c5f98d7f1e3f3c7c83b5081930a26447ae8e34a0fb41b42b9907989163e42836c1a3017e03d271ace35133907fe08885e10bce07fc5108aa5150e25cc4f585cb0b7e170406a876b0de62a7c27c850117461d8c6c38acf09563e560d185728e13179c54385ed14f617847ca8a09073616747db82dd97e63f7a06ac5e10bce2a1c2e585c102ca17b453d89e9136217c4216876720c63e5452583a701aa0fd419a8f41106620b46d7884d05ba1cb206ac5cb13d227ac4b989710e1220cc41a8daf17d241e406a81e718b51c261d3812b0b9617044f489eb12e625c44288aed0a122e8c02587630d621cac4798ded20d907fe2f381110ab207fc3848a888c73087454941ff8c720eac39f890b122236bc42785f10be6179c2f0811103fe27044c48a190b9617040b2907d0ed60f841ee82db061e0fcc044876310561ac483fc3370e6541f64c489c10be217cc2178767011241d641590678e561cc4171833683ff18e41d5873f1216244c5f48911188a203c2f685f10be6179c0888f7f20ce1dac0ff89a113b21be43808f648aaf012c1afc4dd1ec6137a0ffc3ab109e17842e585c102ca0f841ee81ff014602840a0835f1f9107fe18785ed0be217cc2f385590de63f3c55f8817056e002400681ff0aad419e7bf83ab0e7e242c5f98911188a36bc8339074a0f712cc26a5075875621445b09074a0f32bb42848ba319921caa83ac7670be23f3c831872b15da143c7c84fcf807e3f3a836c4dd09be12cc24585990ae6047c0d180f49f6f172c701856d0ade17042df80c9034602fc0c484850a260d9404c808b07e6141456787628c7304442f685f10be6179c2f090670c723be44d08a1914023d741d48f471486242c484842d1f6e2b2231cc5ed0bc218e45118a0b14fa0ea47a38f5d0b3a24245268ad9085a417a31cd0670bc2172c2e085bf02ca18e2833c0a320ce270231cc5ed0be217cc2f086391312413c50b89f50e7e3d744858909122628444278ad91afe2b244028e3b0f620fdc83646398bda17841d48f4712122b6431c803b007a26144ce83851eba264231cc3a91e8e242c5f98b61122635fc470884f1efe17c42f986390ed60f741f083f7061e3f3231cc5f10be610bc3b390630f621fbc40b84e11c063d541fb836306ca0f7c10880c9019e0adc2b987890d16144c7088635011e1a545d18cc882773f4400486388223044403f876d0ed204ec4e0898914323ef450a413b827641d453683a90e7a242c4898bf31afe26644e890778eda10bc21887690dfe1ec43f78f711e020fdc1b250758eda1da48398a87136227a47decce30dfe418c44285470c3a22f445d88970fee22342ae85af08f6142c276407f8bce17cc2f889a113b228645328a8700fe3d1c8358fbd122610bc6bf8fcca0db1fbc7aa50138e763fce81e89129b0f1b543b142ad82360ab42cc4bf98e022afa156c4870a660144267811b076a05642318fd682230f5408882ad1d8e3b9c8398a10855b17cc2f885ed055a27044a48989144228545088efd0e7e10b45648fb9121624245c58bf315b23c541c0880501b231dc55f836703ea3fc2156c5f10be616ac5fc83a7055a27444cc8a6d147e31cc7bf842d1592242c4848bf3109e2b6442883830702201407f8241157e1f8440b86f302ea0adc1f042ad874e17c42f985ab01b2067c03f8aa512e226c4525842d055a2b2203fc5f10be6361c217807e97f317b42f885f317f227444cc8a6d147e0ea42168ac90e7e242c4848fb797e62b6478a838307022014004800b016202e41248abf06ce223c379821d0c712fe683685ed0be217cc2d58bf91362292c216839b15923edc1fb87011fdf21f43f481e90c4a22f444b8d0720223c525fcd06b1e8e242456c8bf91f7a00ec01e8fc1871226427dec3a91e8e242c5f98b611f792fe67a389131afe17c42f9842d085e26447e6411197f2044409d8c8d144104ee09d8a6d191b41c4639413b874e1db421784310ed203640cf8c8d13621bfc83189b112e20e9c06c861d027622f27dac21106cd32361d380d9033e31cc6c389131afe4012088c5ab0be617c40888a23138225244c48a21142a0eac63980d9121624445c58bf31b5e158c7cb836506ce122c1fa820f071a1dac3798fb5143e286c635c6d50cb10e362f885f3085e1d9c831887d15da208c28783370e5d04462f885f3025616ac1d3811114de27444cc8a6d18e63dfc485891112262fcc4278daf101e35fc428838d0ed61bbc379870114d62afc3f088170c4a31ac1b3820f043a299c36a86590d4e0d341a78485120531ae1d380cb026e05d41ee83e106be0adc0fd8280871b17b4531899913a217c42f985e1084e10bc3b3887d071921461fb8c8c871b27444ac895b13a6321c31287310a1207841968ba308e20e347484111874e17c42f985ab01b2067c088876b00fe2a944b889b1055b1c041568897106240447a08f9706ce08447fd42ad8bc216ac1d380d9033e01fc4b8897313d626c442885f30be22afc15686ef0df21bcc54f8c6b03220fdc567907507b531ae54f89b1074e03640cf8abf0fc2) (ReplayFast.packedGroup 6 0x25d44f689b5022224bc44b88311bda34543848a0b155629341cd8f1e8e130e9c06c88511f220d9c24b8f7518ed12062a2857c82771be439541118b5627b44da81110be617c42f6813b14162aac526842d07362b247f087011f2e3fba09dc5ed0be217cc4ba89ed136a04ec3b587010de61be455f879510ea1c2443c8bf3109e1202384c04b1ce104ee2f885f312ea27b44da842f0ece1c24831411193de25d44bb89ed136a0f543b68ec70ed2338c2138431085e293408886ff0df22afc54d8c3914163f5c53e85450c3a22f444b8c290fee3e842be8f1708fe04ea7ccc76d1f7a1da27b9c11b0b3e058269bc11b0b3e34da738cf9109ba373624684c2890303641d38f971e8212041b34c2d8d4e1d742df4709985a03641d388bd11e61cc419a862503ce39c457688790e1130e63b486ff20c6308c616c8311bda4094384c4971f2118e63848f731512179c4bb807f07aa373450585a1079e30b44978933106230a46bf8051187229f47f9874d149a10b41cd8fe90c723e6261cc54d0afe188c07e8c389f33282c1b380c91f3130b603f87091ee62a246e68a0b079e179c4bb89ed136a0f54763876d149a109c49a8a7d0a9a30b41c5861d10ce22e26e6c5e71a2a0e9c2f3897513da26d42ac876d0ed210c421786ef0dfe1be43ca9063153621bc0259009204a20cc4078c4509ba373441c5025874e21447a08aeca013012c30e88bd1bda3e4426e849909663cac5494f999cae058a6e6c4b3043a3e62384c07f0e123dcc804892f126620c46838ded1afe409450585a1079e40c4526839b070603f43a680511fd2057c6e68a92a0632aac30e5025a04a166c7008a7ca04b012c30e84dd0bc217b4259858f14f940264ba89ed136a1db4601876b16ba17842f98a7d0b3640245058f5d149a0e6c7ef8fe1109e3d041e7874d0e021bcc7f48abf1526205c10e8d2b06ce18b47fc82b701660f82804cc0314fa166c3b685e10b1e2ca43b583a7096603f437c8a9b0992031402584dd11fe21dc1a68ad9070629327b9c78100fd2aae2f085ed1ee526ae1fa90308e1301fc38489331afe10b43c08a4d0c3a17842f68a7d13563d745054709885a0f5455587090bc217b43c08a4d14163dce80b8a7c955710b41ea87090bc217b44d5c12b0f02293453e859b1652163c08f89930b9a03d42b88483069a23fa4c9ce1f20da1702482c5330a091c263b486ef0e12172444a85cd0b9625dc526807519c62a84487834f069a140447f47098ed21bbc3c08a4d19c62a841a7834d11fe2aac280899305d726ac2df4111876e03563c08a4c80ff1f04088892f1a060f5406a8ad514422a9453682eb07320e6c1d38a4b141234542f6807f201229ec834870912093b9e2a28c7096db196448386ac92e7036c66d470993d625cc773904d1fad0bae06a811115aa29b44f489b112e22a9451089331afe24b4446892f1062225c7cb870900fe2a1c2a38b6d111e16bc2d884e102e205bc1758f73153e2a4436a86ad120e3eca384c11101aa2b545108aa514da24bc68a8709141217b453d85e113d226c44b88d0307aa3c7c525902520d23b9c4824f1f8be217cc4188f971e82341c44b842d0702090412290111ff53b9e08d834f069a166426488fc920b0ed454c811b120a18bc3138a9f15221b541a7834d11fa2b9448386870ca924164f586610cc612cc11f8599209a0e5a384c9311b5e24bc418889701b20d9c107821d1522158c24586590d621b546258a9e81ab04444978ded07aa3b9c2f085e7120a28845528a8701aa172c38485c1025641f2482c111125e2f9478f8111125e2f946398ee70bda179c2f0883107aa241482789f51432285c2ce8fb6a1071ecc47386d30e5541de3588fb09fe716741da811b126a118c0b04f63953e18a45484dcd8192373278fcf471445241648281109dcf34540884e3583ca188a646c5cb0b3a15bc072856d1c06046c2ca8483069a011a482c92f17ca3d1a458c6b70e551d7e1d48f8d1f120fcc664438b82d616c20ffc4dd1ec63e42088c11107aa07fc3b68769084e1bbc3af8aa512e627ac4d889e91dce338c37c8a9f15320e2c50483b5120a2a1c49a8a7b0a9a22c4616c76d0ed21bfc7638c2c916306441fb816b159e16c435488b10552214c1ef4c2d8a9a10c421787b10fde3dc445e88bb185222342d8857f02e23c5a482c5cb1fae32341a7834d20ee261a1c5c3d51dce1da43b686f91532338c54f897314421bbc213838b191a2a1c616834f069a24144c34c2d874e29ec2a68f1f1c6a086419a8f41106620b4616880f172e15fc09882849e3f079c61688509c6b29ec2a6876d136227a43b486ff20c625c4576861d117a22ec6f6888d0b5e142c7c84c8d8b9616fc1a7834d0a02261a1c5cc8d0c260d3c1a6838b130d32361a7834d130e14047648f1e8ebf1e0c0ff87690dde1db42178431084e3b1c08883d51c6a27044c48a1119c61bfc37c8a1f0f6228743f78c8d13ea0ed48418f5d0ebe285c50c873b0a9a1db4218890b1fe622340f481930b61420e4a59083126a184a841c94b1386172c7eb834f069a22dc83bcee50a02186c4d5c1d70b8924162648599072619e23afc5cb0b7e170428080c7069a22da1c5cee5099218643388679012e07441c589ab08e21a243af89049e3f1abc48782cd04c6267a71ac11103fe1db42138ec707aa)) (q (ReplayFast.packedGroup 6 0x12c7768f911d8a0a041998475199d08062f0807f154e28941d4873d12122b641008a0d13b63be42ce8f5d20be293a100c07f154e28941d4873d12223114407890b17e627cc4f889b912f225ec83c8c6d0b96174c3ae87611c5a3be454585e50bd2252410082a915463e4c35486ad041e14dc0258eed06ce140c1408333019611cc667c1fb158531b603f8a2507521cf44888c4520f204ac2f0890b17e615cc064906d06ca0fcc6c38aa30b823be454585e50bd208025a8cd19154d276e1d4873d12122b644888b0f188a36bc4858bf313e625ec2e589db0ec61b7c370807501de067c2ce8b5114fd276e2e583f317460d9425389da96a3172c4f9897b1b0e1d8c55186b10dbe1b8403a80ef03de15cc0d9848b094a192c0be88fb09aa137c5a38733096609d454e8381199e293a3afc3a90e7a242c5f9821d06ce03245f7875e93b703242b9443d80fe28948398aa684e301fc5538a2507521cf44848ad9122231146d7890b17e62aa44f889b91a3207244ed8f8d06c60d9454a820f01922d4424584df09aa41e413c82710a521cc418a80890f62218c3e9843d070a15ec058810e96a315cc3ae865893b701fc5538d190392178451283a90e7a242c5f989131afe24446d78aa913e226e41ea83f307ee0f5c4a48a0d13b63be45458f5d0bca293c2148fcc93b728340e485e113e226e42e58fb70ec616743588a7f0e5617ac18a8fcc929301fc5538a2507521cf44888c45101e242c5f98bef13e226e44bc8949152a08741b380c913b62a2c2f28eed1f220ccc24c9025157d276e2e5875f99961d7a4a4c07f154e04ac51283a90e7a244c6bf8911188a203c6d7890b11c22fcc4f989f1137225ec4a48ef9151615d42f282011546361c36a8e2d1d8a3e4424584751f26194c10786871dda196c1998b50840328941d4873d122635fc4888c451b5e242c5f989f1137225e47ad8200929317845128aa707520f542e58fb70b7e361c3b184e115461ac4395869b0a5a1bc431a8f530b4d165e2ce856e840308047a9419f8b9615ba088c6b10e5501fe03f81110e9e0fe40cf89c11312165c50a8d671242246c4928897106221345bd8d7f1292315c1ee83db0eda2d743b581c3061e178455f87e11432059450a85c10b8e14542ef8191202205d24a4c431085a10bc508861d0bc2179c2f68a17202e27d406c900d06c9165e0cf811100fe276c4c489491382411c3b68c0316ba1dac2f085f3142e1c0437c859b0b1e2ca46cb8a1d099203f45b280c5116e07cc1a6825314220e242cb8bc51075276e03f819f131227040888739086210b42178a11076e276c4fa85a120761d346b389211246246c4188daf16f61da437f86f910fa287441188450cf60ebc50d8b370d8a087c83f49db833e01fc21784311312252c4e189c1022204ac61c85e10bce17c42f68767143221f450b8823132617242e68d6700ea248c16a8daf09c70cdc398419f822201fc27189db18ae0fe40cf90490bc217cc2f885ed18da359c490891b178a341c5bd876b1ce21a4c4de89d51b9e167c1cd8fde9ce300ec01e8985133a0e2480b89908d27246c42683db061e0f7449088311fd202243d88abf103a1f94349854b1fe205d4108901898db067c82485ed0bc2315c532902907363e6c8214c11895219620cfc3f9208e1db40cf8bc917c730446b3419f874e067c8208c5713322f8a5e4c3a718d9276e2168c390bc217b44ed90291b9e2f244c28991202e26726e7c9bd1392405c4ea4bc987f2359c4908831112e17c48318bc91ace10c406d85f1085e1ec43f789251afe3d525e4cfe92029276e1fc83a7033e276c4cc80d91ace2d866088364833f274406c819e93b70e9c82085e707f2359c4908923123620c4472884d1fd22cdc1b28f411e3d26ce25d866693571c2c25d8dcf184126062a7857c89c701fc08883f90e9e3c5c2f085e709c63be44ed859b130239c45008f5d1d6e290c064842d07360b741b249818bce27644d089610be20e9c8208be30ece359c8318921124620c46d7902510371b2c39544e38bda17cc2f383f909c6260440d839b1ace3e6c490891b1062341c426836507060f74059810f1792415240dc5ed0be217cc2f385e107f2206c5b08d671242246c418884d16f60f741ed876b0e021bcc04487b1103a1f944d5817500b6065415b821106d126ae00480b313560ada4c0c5ed205a17c42f985e107aa109c21687671f4e206c5b08d67124624946d78d7f1fc2064439586b10d6a1b144c0858f16521d344d989f91492291408c81150cf606245e885c70a02133a4d9d02d0e9a2ca42c7811b0242047c5038a03031203d433d8bd1113615c24c0ca4114f229d41a7834d004626cc4c08ae49fd300a401583689fc310bc7e64b61930a26447ae899c903726f44e48f5d13a9138e2f985e707f20e9c82084e31ace248448d8831109a0d9459b8f4107ba0f6c065821102ea1f9440d8b7b0ed61c0437982b689c70e9c82083f91ace2484491891b106237b46d788e5109a2d841b28b371e82032c1088fcf0ece179c2718fbd814a1cc27cccdaf0e5d3c7e065821109c53c5e61c81109ce33e9c1e7842d18ae280261cc9771acd2aae5cb887692ef3c6c49247098076160c4528639988a3f3a088c07f02221e04511411180fe18e43c08a6f02222a242f38d150bce27b44da8f988223) (ReplayFast.packedGroup 6 0xcda83ecd5f0ed141ce2cd858ea0df1be4362872b0d8a381a835caed20b941a656c87f507060e0431880ff02062b12830c60f0e361de282fc1d30245417629481c9157d416e1c183110709413e2a784b50b01413612e83bb05454126065836495d718bc57550438032006c02150418b2a14e444d503b8142137a818c5fb0ed140a62a385b0a04302f407a4b1381b231cc5898364a03307dc16c82b69b371bfc25c8d9aa02b36443a9500d83f2088a6dcc5451b7215fa804c6310fed3fd648d88670b5d2ce639e854516713fce42989269fdf05c40b580dc9fd32e84763481f9732207a7f0c48309553f7e7fc87f49faf121c29984cc9f9b30a443a4da1843a36825c7cb8f0ac13ede3b48ce30df22a5a7d8cca7182f305c6714fa7960a1fca7cdc42f1f1b1c043b54bcd8dbe2f327bfc8f10e553dce01f803b0b013dbe317888e9eab0fdc80c4ae99e823e5c1b38ae9190d30b6196847090eb12f4372c6610e6a15f2086cc330d26080451d89c5131a2534507810d0bc217cc2f885ed145a3d54616887d0f2a3d4c43a89211246246c5e28d071bda36bc5bd876b0dde1bcc37c8a351466155c4fb905d20b6167c513858f0b26132426580fd023204541c4905911d609cc16386e50e6530b6380833318593d562f68a2d0be217cc2f089c5131a2534216842f0ece289c43e901713ee012c7a98921124637b46d78f9109ba1cac24584b30d621b142c78a310e8a194a7a9ceed1e3f24d46438f178d961d4249ac3fd0ea904361008a3b021a07fe68a876c821b080451d8d17040228ec2168a27085e10c42138a0f0d2630cc02889c5131a271c4a783d50df21bfc519879510ea0434516893513ee012c78b81ff124124d61db859f02363f5c7b9815f126a07bc1a780fa9e2f309c78b410d92ee0432784c6cd18470cd4399410d885e10c44c689c50dfe365c3e886f914661bbc2168c231bda30a478b8f0902193c5e37c8a330dde012c26e8f0989663cac4d14eed87f63ade36687529ce318746d9cd3d0ea130ce3e08693840228e43c08692985b36cc3b541ff9bda07fa349c201147228ec3498a371456283c39d890916f62b644888b0f188a242c5c583d51a3217842f385f30be217b45178a2d1ce227dc619876b185a1be477e8a3302363adc2658598985b1bcc51a86ef13ee28b44e2898d07aa2dfc5198c2d09fe3adc51383831e2a152c058855e9d6f271c4a783b51fae11248304c338bc2271c4a783d5084e10b43b38a27076a046c7eb8599072e28cc2598c329ce304ac02585a9199f20f426e42438c66090c3314c8d8ada31b624287f18a2612aa349c201146e283c51d86931dfa0eb44fb8d190bc217b47ae8a2c8d27080451b8a3b138a2634507873f12162424489884f15b22dec6bf90050d2627dc68c86250bc2179c2f985ed145e28b464685cb0b82289c0b28ac9100a38ec0cd8d8a8d271cfc4888c45147604ac68c8f910bc2179c2458a2f0b96156e2e0847ba0da15ca100c07f144a08041fc82ad154e11ec1d38a0d0ab62a5410e86c50ea624846fb88311f120da424580c90d26126c53846938b4215c22adca25055a2a9c23d839b074e0e64028869314e22f8c2ad4693949e28341568aa707f227c44dc8d6718722484491891b124a225c6d7884d1afe18940f081bd1ee63be453f85ab0bd6336c06d87f11b161a4c792455b8736293c1cc83a7141a16843a6867b153a0fe46b38c39124217846f68f5d0ab629fc06484bd20dd11ee512847b12c62a5223dcbe318da29c46b389251afe24841fc8a2517923e5c59b89b912f230e4667889706ca034c7cb89f1137225e42ae87f708f6125c8104c6d944a01446364cdd9a7a1892636c2ad154e2cdc10783f906ca03242ac855b0b423164506804b1ace24846f690791edd156e2b88d67124224946f68d7f20f2189450681e1079e058a156c3a918fd080603f8aa90f0201fc51289f1137225e455383a9040229c47a3890b055a3c2454a443d8c3a06f431242ad80fe2aa4100843d144a2a9c7a389131afe24244888c451b5e242c4708bf3171629c48358f7f055a1d748088a25075227c44dc897919ba31b42ad8e7098db0ea46364cdd8c7627c44bc8aa319ba156c2ae848b0cb2241c35486ef2106373e287872a8ab703642a285470ab618940de81e90fd222cc301852909a9333e1088f6d0fd2333a66ec3670ac611fe1078fb0855b2aa45128ad920d63dfc1d489f1137225e46e7847f1546337406480d901a628341568e718fea157431b86350f1a125c3d742ad944a27c44dc89790a921d8c15683f30d6e408266eccdd06c911fe1d489f313e226e44bc897b1b0e0fcc5d1836306ca142410780d31eea408432c87f508fe122c26a4dcf95b228944dc89790d621b545518c6d019203640698a0d055a1fd431b86350f121fac667c625037a07a2156c5e113e627c44dc897912f60f5439a85450a8e29fc54585bf09c20ab434d8695149e0ac4159852d1ff607247fa4c6d93e226e44bc83670ac6157c4edc4971ee925262a3855c8ebf18d43c64271896a2602100c07f1552289455383a913e226e439e8911122636bc4078d7f04e210f41008a95043a3e343af83f307ee172c54585e50bd218944a48d8b06660c4c398494980fe2a9c51283a90e7a242c5f983671222311440789f1137225e409580cb1292))) (q (q (ReplayFast.packedGroup 6 0x19644b390051f1e2afc43e90df0d923fb406d8c869c07380c3ae90b29c0742cc1bc90a513163c044848b7b12162fbc4a0893b1c061d8c4ad86b121c6437c55f90e58dfe17c43b450e3a1661d8c358898b1e0224446d78fad0e55437e4af893b004a4392691c015002600444c58f0112122dec85985e121ba25ec67188f721c61d7486f8d22a1c742cc1bc8013002a004485285e113163c044848b7b21ba25ec67188f712162fbc4af894112760094701895b0ec6361c358896721c610cc2168435115e0d1447587690dfe2afc872cff90fea191410b8ff0a1c717844c58f0112122dec86e876d12f543861f282cca1bf005403685350b6e140a4c5c379216600540098011113a23f41cc839f129e42944c550dd8efa42ce00a8013002242cc47f4d9b8bfe366a86dc25b067a0caa86bc013002a004444e90cd8e7623f2859d0b3002a004c008889d18fa23f24afc0150026004444e88fd219a24041a1834b11d6255c4af874312162f1486b8d6711fd43662f1861ca1af1df4008801500264334480889d11fa257c3a1890916f6242c5c5834311d60d2c4ab897b00fe435c46286f90ed2254c808895aa1af004400a8013219a24041d9889d11fa257c3a189111b5e0d2c035802f00660974151829d0cfa0cb419e8967059a1ccc39886b10d661bbc35488f6a1ab0fe446d495f928601a4035806d0022005400990cd12020d2c1cc889d11fa0d0c47583ab128e42a455683a9129600c401780330e7624245cb90d302b203f408d83930722257c14e85510afe0cf42f085e30bda0274456897b0b8e14dc3bc50d392263ab66bf8eaca15742ac2e050d184b2111c1cb50cd802a004c008889d11fa0de48668399073e253c4c583f3214a23fc8599014a19b00540098011219a25ec868877d11fd4346780890b178a1d44859c035006642ca866c76506f200540098011113a23f43c190a5219a0e641cf898b129d433644e87650f06005400980111e02244c6bf90cd219f240c4a9861ca19b00540098011113a23f41bc87650f0642942a58cfd01a603344a789470782262a863c433100a1daa860c2c90d5142de2e58572a1472f1431e8750a04f09041c0463d9716223c31e855c9fdb0d9c32085629e0300540098011113a1cfc47e4e258bbe16fa6b7c21d19a533660ee81d707e1254e01a8031002a004c00885730b96179c456489d9ade22744a7834512ae004400980151c4a262c20d88ff07e633648518755123621345bd806d00d2177c1a189531d8e38ec2f085e702ca17044564e25913a0f0c4a74e239bda137a67dc62b0c5a2b9a44ec0110026005444e8e2299bb08747f68366971f126c59883670e6a2e3a44ed0c11e02389466c90a312b600c40178cfb12ce1d1c44e80d9128e058c0f086c519ba1d4267dc01500260044712867b118a00cc0368cd9214630443588cfb0e561be46b74cfb802a3364851803300da30443588e06913b005400980110936158c44c889d160a20dc1b3821d129619fc67d88c49e0343041cc8e2519b2005400980111e02251c81389530736252c3bf86810cfe42dc4bd4f01874e3c044a5868112cd409e018802f204d3c0600a801300220e9c4a5877f0cfe3c044bd50c18e8a389666c90a312b60d5c00a8013002238944b390c107321d342cf88c709360e7406c89010ac60d2c44b89571242268a860ce2512ce3364851895b0936430441a8b99218e158a865c7350ac1431e66c90a3218e256a864c62b0c5a2b82860ccd92146256c86090c781b2251c862c59f21870f3c3a650c19c4a259c66c90a312b6126c017803306ce08744a583cd054e0cb42b186c5113242fe6d787329337266c1b250bd92421d4a811d02306cd42de4b38f01a0de23126d2c5451b493366008801500263364711c78111fd2e4e24d821d172533664af8cd90bda35be3bf897a99b3257c780806900da1d3c2ee85df1c46005400880130b42231c3a28d6f12ce336446284bd0c4e00bc01990b712a63bcc4528b0f0cca08fc124894b079a0a8a66cc95f19b225ec85e86ef15e542f64af8069002a004c00886730ce208fc25984cd013214e429985c703120d141a588eb1c92254a66cc069002a004485e8671099a026430585330ef233642e350bd8e223ad47384d6f806a00cc6b74f0192be00d400a8013002200cc701895b0f0223fc78083430696255c85c89670cae1a0485dc77f021942e62a28e0ea16f0d2c4ab8343005e00cc3bf897b021a41bc826896aa16b127424a8ae09e03254c701895b0022004c00a878111fe257c49d803500661dfc4bd8f010ea242ce35886c50cb2259a780c5ed0a8a248448d8925112e30a45bd8d7f19b633ac7188c7b0e023c02858c7f5123542be2a28ceb15fa31da856c7131dc542ae29a85c4a15300c401781ed022e0562853c345115d42960098011083610441aa50a38b36388a850c21f1989427e36c86d700e942761248631070a04243c646eb80e201bc3754c2b98561372555c4bd0096326c55584dca13712fc2608ac28843108421180748e6f210c39b509982fe171284bc5eb1de542560838a0ca127189c694824911922ccc56c8663070a42461c081c51cdd423e3958b730e7942361198654a1172fbc478508990620d8a7d3cfa70c852b7e10b8adea10f0ffc368c6d10ea54216316888ea0d700fc8355083904a) (ReplayFast.packedGroup 6 0x2ed2894c9bf0032006c00b88c6a24f1bc451a512395fe29da4c0c4751301108638886708023004421050438022410a5e6c0111799427e008909ea05f00448174fd580223f527b3c0111ecd024e00880929d7b004475e493d802224f2048c0110121010e0088042932f00444cb409580220252022c01100893b7e0088ede808f004402349878022261a716c0111c592e8e0088ba295f3004457c4b1b80222c6a57dc01115f501d60088074959f00445674af780222bda889c6270fe9346e2438d1b0116023c2f084c90c2a17146ef83ef2226447e3be89eea22739c435886ad0d6a279a87dc15708e1424e0d881a707e1378e1cd9092915b43ec0089113115a378c8928573008a011c88f8675118a230c35880410e76242c5f78b2f041e448c07988eb1a5222dc150846b0545448e0088045008e447c33a88c50e7624446d788ad0d6222ac567912111ed447e88f87452245449628d84aaa247004447e8de3115a1ac402280470e7624446d786831ba219e288fc8ad222615b428d84ab1bc7447c87d4c998c5e12f464c8de2a23f004488988ad0daa23dc3588045008e1cec4888daf223e15cc3258675118a4486378872aa23f004488988ad0dbe447c04a86d50a0a22ac5e68091034617143be8618a23f004488988ad0daa23dc4558bcd008a010c023859900461cec4888b0f168e231433a864b0ae615b40088043008e166439c911d81de169a88dc5f70ed1446628b8504a22f18a488ac0330e75444e3ae88ad8022010c023878111fa1cec4898d7f115a008c887ce3f0b3122b63c088fd221e1cec4898d7f0b964364456511180224442887d10f0ec5438617890e0a223166c76f510f8022106c22e84650822265a886c1a50311442e3778678a2130b4c18050cd925e2f94866510795aa2b22882c2ef059943f600890fca20706ac0f85101873e2eaa6f4c3bf1bd143fe3888678a1ef1df487b50fd8dde1be44c388c4a1ef23ec87b90fb8f0223f287bc73b21ee43e61a18900a1ef0044022804712122dec1a288af15921bbc37c8679118943d61f090f383f6094a56fc49d092a2b7a878c5810a5215fa189c2470626198a877c21b04262b82876c44b21830ecc1cb496781b2259a5f1cbe3166d2e5638a90c092cf126c5ca8966a1d712f4874c54d0bc615f2873c6090b25438e5f78b30a1bb1d940864cdd8bfe3082133ccdd04cd435e08d85a899bb0c9c66e50a98a9a42a2867c7030ed5432e247862b0c8d42ce11f82a2a15317dc2bf50a78bee1db2826c54d0bc615fa80fc67f20993f2e2a285809f5b18c4319878c9f3f16fc780c53d0d4d3ade38b860b0ef139260dd81bd0ed9380e0fa83629b07152c4474d818936432c63a4d23820e3e82676c5470abd1ef606987bc99bb0c7c3544cd796ca094a60ac219203d2f56379876a971f18ac3c64b5782c62ab60e68128931719fc3a6497b8bc633aa4b7c0d919b91f5609e87d5070925ae25e8e4892cf08745c7495f84ca19e24adc4350706071c3b649578d9e1d424a9c0b302e5252e1ff8eb6928f10d40818382928733b42c0494188121e4c42c493b873e31fa44ec47709d5218642183848fa717bc7e547ad821615fa201c79310b2100a1c6c4cf0b31027630685be80db0f3c0ac406b961e2d5a034c73d00671fd4484402f84920e8c5ea873c804b1674091401587320a72008d0b30efa0042009c31d068100460088015002600bc48090b30066435c4848b7b122236bc4858bf31716227447e834311d60d2c4ab874f128224ec012897b0d261dac732826d0ed222b42f089530bda256c0118069118e0eac06c88511626158c1fa838c80d30ecc1a5894300d601a403690a902362ab486885990b8e14cc04e4033a1ae24245bd8911188a004400a8013005e24041a58957068623ac44e88fd128224ec377803307560ea44a590dd12f63e6c01a86f90dfe21f44b587a304ba01347cf4033a1ae244c6bf80150026004485990dd12f6433c0088015002600bc480834b12ae435c4848b7b006a3e6c1a188eb0eca04344858bf317de1bbc37c86ff12d63eb4602803312cd00d621887ac805f0054009801113163c044848ad91c060e0c8598d2301fa25bc01185990efa25ec3e981b9096600d41c08b7b122231145ae8861005d1f4e4c58f0112122b647018383122635fc5bd894716ba335c3e949478256348c00a8013002222744c58f0112122b64701838301fa25bc0118593122635fc85985a912a6188a3e9c98b1e02242456c8e03070625bc4888daf12be250449d810f1e2a1f4c3d880319d1a1cc2017c947128224ec018802f03c2362c0ac82450796252a4b7c98b1e02242470190dd182a25ea01ac98b1e02244c01a894f8336360201ac0351316360c780403593163c04701890b109e2fcc0cc8193002a004c0088365129e0f748534033a16600540098011006a00cc32c867d0daa2314378896ea1bf066466d50a5833a336a701ce0321ba25ea7d6c94112762afc43e90a49c070054009801113163c044898d7f216610cc2168435115e0d1447590cf13163c044858bf317de24248598941127600d40198e030dfe2afc43e90a512ce3eb432c50a592be250449d802521be3fe436486c70fea321c7f880db1fdb085c1b34e0393163c044898d7f121224446d7890b17e62e2c5f78941127600d401280331c06)) (q (ReplayFast.packedGroup 6 0x87c17083629b7b374c4848ad9011e0234045836f20b2247c4f58bf7137e0eac4a3890b17de25fc04f893f100a2afc2b98ff91ff935d66e9890915b2023c046808b06de416448f89eb17ee26fc1d58947122236bc4858bf306ce087c6648d010e6635564bf809f1d1a3292680c6ff211d30ce05580a9076610fc2384bf7811e0234045836f20b234046ba89d30256374c4898d7f12122b645bd890b17e62fbc48f89eb12fe027c49f8c3313960e7c3fd8d550796270c10e836701b6034c7bd888f1ff21f3c3f5810f03d2416c5fb8abe9aab247c4f5808f011a022c1b79059073e374c4848ad912162fcc05580a9014e3554107821d13860a7411f8381070a109c07e84711d160562619cd7513ae0dbc48f87650c7602ac05480a700ca018c1da811b02b20d2c07d89cf003a30cc11e879d0d060a9a6bac9d30a8a17b46e9890912162e2c047808d01160dbc82c8fd1111d3406680859d13ae17b48388dd29aab02ac05480a722020d9c1f980c908e235d40ac4d019ba6242456c890b17e6023c046808b06de416448f89eb0152029c75489d71ad634046de89cb1aaa0f2c4e1821d20660d9a6aac0ab0152029c0b0816301fa46d46aa83828da30fec368436f923e0dbc8b5c7650f053ff624586429ba7247c8c14b839b221d521b7c63b1b5a106c3b1891f13d60dbc4e980a9083602ac5c1847107320ec44e583bf1386374c4df916b0436084c39f890915b22dec4858b8b12fe027c49f8345128e273c5648f9b0dfe3ff28b5c6b1123e27ac1b789d30152106c0558b8308e20e6439f890b17de3eba5c1c7651705374e20d8765015602a41e084711707023404583431ba50dbe20d8765015602a4046808b06de0f041a284710686116a1b7c41b0c7636b43b28b8309160dba5c1c91f13d618ec6d687650e7624244858bef1706106c66486430c92189c10789e322d60dbe05580a9011a022c2b98343068a0dbc8bec45b08e145ae56c8b7b083615a41bb839907620d1465789cb139e120c5da4cc98c7636b46644b838c7636b448f89eb1d52275c2b680670956120c04585950686150248fd1d513a6225431d806300ce45f48ee891f0ade1e048ef89ef01ea1b145c18575011e023404590590eca0f3c3a6916b0cfe35f61008d4a9707023c046808b20b2019c31d8895123e02a4053806313ae387c89c80c901ea122c0958d0119ca35f44e1821d1f120e6c5c151dfa2fa1e044f786c500ce18ec44a91d513a647741e18d610e9a26fc33f89c30096477c4eb8e1f2272032424584ab1f22132443c88811bda16545f787dd11e603f4324873304ee04f28efc3c3015602a42f691df08e2109c68a8c02a3bf1e044f783f308161d4c1a189cf1236272c5bd8ec6901320241c251dda3aa274c2cd89d70bda1e044f791db8d8a39c248fc01f123d476600f80f4a2fb45f44f151d79a0a1dba8eac78113de474e3628751124237dc44b849b1d3f3a7c2ae51d1874e33928e7cd510ed5228e2f685451145472e046808b011e17842f38f1d239617028e6c89719d9472e28091c0a393189c33151c78bce1da28e2c6c9190d470e15382a5040608f28e0c08b00c6470400e82cb0311470604680651156061c16651bf890e133a8dec7010e6135f644a80ab014e023403280672272166c70f84ab0042120c2ca8d2f1afa1d3411e867f237709ac14e51b98bda2c0c4538ef2a36f12945b451b581920d9407889c6934f12944d351b3897a393a8d8c7270d5146be3b681c50afd46b62a28b3aa357125c2ae51a98152029c031816302c202f407d4f139e260e5a8d3c6530cb20a5c34351a58b5e1d4427086b10d4d468e06481589c831c04720500f8a5a403a5edcb9716f62f6a8d0c70d0ed5467e497892d112e2f148b0855c9887122c621519d981e33b26efc5c1068a377a8cdc20f050146666b586b513ce16fc2808caea32f031c6ef919586a222aa8c9c52d0e55464628085be9fbf0b343574fd18a8a2e5c2bf8b7b12fe027c49f87690eda1c0437f81c5157e3fe47ef81011fa12ace33e8ab299ab1acc66a4b1387562c4a8c7c45d0ec5463639d8b150c8d462e2e58dc296ef2ddc5a3518988ca0a728c3c6bb0c89461608f8598a3071cec4f5518181ca169a8bfc54716752af63628abc9c1b1ad4706517da0de45e28bdc1870b8945e63c089eea2ef38a44789175978a35e28b9c49b0e56422c321517189362af28b7c20b04c945b62ba8379079645ae05480a70116458a8b4c0ab014e09741dc82a4a2cf2dec5e54fdf92fe24fc0848fdea2cb08fc33a516382c6058405e8128a2c3122c6218750a2bf12f437c86e4a2bb16fc78e515b81e215ba8acc2570541390e05580a91c85455e36b84a30d4e14ec24451558cfa1bb28a9c41f159d454635986948fe32ae43f8514f947a29846f38a5aa29b06bc62f914b803e03da8a4c2cb0d5923b63ca88eca28f0d441a98900a28b1c643bc514386123e328a0c67f17091b965998b970dc920864108932a27f0ca422d80990e4931d63598c74a27b29148378a46a27718240c185c0a273166c2b651378a3a06c403a4f698aa63da289ac25b0ce51b3e3678cbaa267272c00c801700362402898c34706924442897c349068e261c1a183451dc6145c24284870cf209946d186eca25b00b40158648a2571cf458a8ca6976b10b456483810dde) (q (ReplayFast.packedGroup 6 0xfe44e78351069622ac13284830cea276a6a5c20113be19ec4edcffd13c51eee1d380d912fe027c49f8897106231dc2b18d4b0f76276a6a9c0df0e9e018c07d80ab0152029c03283cf02b2323c1c88ce5869610942384c8f80c603ec05480a7011633921c9c0df13a6018c10089df015602a4053808d0116023c3408c8f20b203ec1e682a7054a083c3a889211062352c4df83931aa5352e06c8d1106d20e741fc8d4b13950e4e1c981589aa7018c64780fb0152029c04583d119cb46a46fe815881bf08044ef8c7d13d622546a98ce501be15cc04686810156029c8db8d5504d635ee1e682a49aab08044ef80ab014e08a410582a09aa731f44f58ce51aa6323c0318d549aa708044ef8d2f8d0243d2647c20113be1a0405580a7191d34962f88c20990b03c42d34c578a9a178c2d74b1f8ea234bc49040df99ca08044ef867d18ae3194642801f094a368c58f89eb01be275c6928d530ae2169c8b48d7b06a9354e10089df0cfa018c07a856722d245b44e54d2593d6023c046808b0402277c6d190590cfa195c107856d0ae6169c064916922e2272a06fc06301be15b42b9859d01e92c7e44a9139163d321662b8ce50402277c33e874f011a022c032808f00ce321412e89cb1aa6133433887110dd2423482c8d25073e3f426a9cce518ae321412e89cb18ca22ac10089df0cfa15d46b5918313d6354c8b58fd10ce1460e0608e1ea2d7339462b8c85096615d46b5825d139631944558d530e7e244462284d5091645660608572990b3194455820113be19f43a780ab014e01940478067054a19cc33a83990e2212cc26686e90aea194c6b5848b190a27ac6f08742990b1dc48b54c658402277c33e80ab014e08a48ac4ab7899a2ada62bc9f319ca08044ef867d011a022c04791d520b2315c00f8021190a273c1aa91b518ca45a449089eb137e34be5f28c72990b08044ef89f3011e02340458ce523aa416462b867d0696272c3a8892123062f946978c8513d5460e00f820113be19f4490891b17ca2dec3b486ef0ce2132458f918298af2da48cb89cb18ae273c1a9919498af0234045808f236a10b448d8c5716f63c74601876d1ad632228eac20113be32bc2528da2991f08cc64751b587f21d4a8b8c39f17392c7e10089df011e22548b88573094a22ac2668b1ea2e308044ef806322e216842b48da301e945c610089df0cfa018c5dd8b8507a203d28b5ce1f017a2ca287ac5a107a21d32697c8950bc217b44eb8e1f0b361d346978b28a0670ea486a4ce599ca37ea7e8c6ef211d35861c281c50701346e046844506a60d448b787791156346c87f4ce593863f4481989e319ca12cc6b050798af233aa6b0c20113be19ec33886ef0efe35844f94ce593863f4481989e30402277c33d859b19ca26fc025808d011e13746f688f30e561bbc7958673099a0084252826506863d0a819c59b13ae33944df804b097a24a47fe486190c2237a7e8c20113be270c7e88bbb13c633944df804b112a3ff46f68f9109ba122c25e913913ad3ff64798da99b521caa7e8c7471fa1322e124804b101a341c6f6828305020e147c884dd0666084423a84bb19153f463bf808d076e270c4f98d610dde1be44f1916f0ce5358667289bf112a1cac72f88f313ae37b483c913899cb023c046808b1ac241642d0812b0402277c05480a70efe0f3c4f9816101fa1d3433d89e30df21cac72f88f319ca341c1cd8d629f17189c8b84e9f890e3b8a6fec59f0251374e07e904c9b7b081411c4dad81920dda165c2cb0d5135d65c58bef1d3d1e76260909684031e744f7820113e61dfc6e089ea9aab030407a4d018d8a3a7a66ac88d0b5d332624d8abc991725fc04f893f020603fc5614bf784a620045c7c823066d247e31681f50c8923b6476870e8f3b0804641436f8c523352100cdd312162fcc047808d01160dbc82c891f13d62fdc4df83ab0f3a270c10e82010e6a35bc1b183f319921b144f74201927e027c48f89eb011e0234045836f20b22fdc4df83ab1ba6242c5e2820113de421c417879d1386255c3d79085043a2fcc4bf8367111e032c5c742018c7637f448f89eb011e0234045836f20b21d943ce8201139e270c10e8bf7137e0eac6e9890b17e62fbc20883671a2203244e987631f1615ca619c4110ec51e766e9890916f6242c5e2808f011a022c1b790590c7630cc1ea879d1916272c6808d6713dd340632d8d211b5a02340458063011e17842f685e713ae3c742e085bf0312047c8df85989917247c4f58c331ba6242c047808d01160dbc82c879d0c4e223c4848b7b21ca2fdc4df8bf30756214401a8ad9109e25fc04f842d1d8e2b241c183810bce20143818c8b157e11e43f08817231a415480c83e08f3b247c4f58dd312122dec61990e517ee26fc4858bf3011e0234045836f20b20eac428803504da2b64427897f013e278c3ce89cb085a3b1c56483830702179c4028abf1b2e1f845b2905521e91e7648f89eb1ba624245bd8c3321ca00d4047808d01160dbc82c8bf7137e0eac4858bf317de18ec4bf809f00ca24fc1d9879d041e08f41b390cb03e63e6c0658ac29867273c619891f22d530ce136808f011a022c1b79059123e27ac5fb89bf0756374c4848ad9122236bc4858bf30c7636b42088c331396251c6ba80c901b2032c4e98cc91a0236f43968d551d17) (ReplayFast.packedGroup 6 0x27cc1c380a7011a019403384210f761bbc37c86a91572278c254918b0ec610444e782cd18ca1a4a3ddc90916f627bc3be89f3070e1eec2f68dc68f7727bc4f984211ad61d8c20889cf15921a4c4e587690f762f22210c9e71b5232c44eb43878d6233944f3873b0de6325204fc9eb1aa6037c35880a70916023c03386b513ce1cec4888c4509aa12cc04f86ef0d521a9c55c850323820e1c4f184bd13ae35ac5db43878402277c04680650cf219c45b48fe30cfa346a04fcd1901be1ad44f386cd0d961cec485891112122f145f98daf188a2c3c56c8731105e029c24584d50a5212cc26f897f013e0234045893f011e1ecc6438aed0ffe20ac3d2842110fa417419b85e90bde071c1d48f9104ea3c744eb8387137e272c08d8b70884312cc10089df06660c1c4e1804d0756377c4f1867d0841377e100897f127e12dc331863304462b9c6bec0cb06cd354e4f580df12fe027c49f89f30e76242c488890917ca2f146d78b7b105e1b2c36690e517f2321c2f9887d228646f2656ce110b7d2f26046808f13e61c9c35491cb0d4d029e053820113be019403386530d6233944f386e9195a2f244f54cf58c5e1bc4046808b011e27cc39588f111de23845bd869519c613842f085e722b932b603280670402277c0538dc30ca52b4e3788d5b168d029e10089df014e275c56989eb112a1a0433d89c313c612f467a8cad0cb208b46ef8d530afa15144e983730ae5354e0468065114a2e5c5878d7d1aa5377e046808b011e17842f18ddf1e39370e67287810dd133d656989eb014e275c10089df0cf6278c64189f300ca019c67a865919ca1dec3744cf58402277c3408cf49aa712f443b84dd11de2d1c4f386a90dde401c3984c83897a17b437c86e51a252b4e05389d70402277c569867d1aa6193464189e71b863aa44f94dc3811a019438886a9120e08146bec3450599320e4eb8d7d0d6a27bc39d890916f632c46414d7d81be2f244f74d538402277c03280670cb21ac467289e70dd22f2674e8c4b19052b4e05389d70402277c4f18bc915a62ccc5a389e70cb2339610089df0d621b546a94bc98e721a1c4f180a713ae08044ef8233052e1cec4848bc919ca27cc2f6915e99cb023c046808b20b20e7c4e580ab01520194031877d089633925e4c0a713ae278c25e808f011a022c10089df0e721a1c11990590e76244462284dd12162fcc5bb89e7052e19341078d7d13e62f244e5834b139e2cdc88f4bc9811e023404590590e76244c6bf890b17e61ce405580a922020fcc1b38bc913de2cdc4e7844508e12f2610089df1b0e370c2e58625179204dc4df4d7d8bda1d0c8af89089a9717b42c18b531805323e08d83b51e25322e00e80f4814f15d46b5820113be0234045808f1a9627ac340867b2272270c05388bd11e624bc64590591bfa35f44f1824906f2323c656c6b101be45e2647c08f011a022c82c89d30402277c0328afb0cb200741078bbd137e0f3c6474bbd80962ef46884c8b93c6270c656820113be25fc04f893f0492322c4df83a100961e044f780df0d961b34358861d0c4a19640de81e7041e2bb4140881110fe137425d8abf0dfa3c92645c3c90efe27cc37c876b159238ca053c5751ad6352c4f5913913a608044ef867b13c61a044e180a9014e225c6818c8b1c860e646568249074226fc3bf859f13e6058c37c80c90cc61cd42af4e439a9627ac10089df0d0219ec2ba8d6b2272322c683880d195a08044ef867b13c61a044e182491c8626fc0258281041e1e0432c89ef0d62037a721c20113be1a044e1867b13c6092405480a70792167c46c81609c67109c72189ce9917341c4f189c30aea02a4053808d0116018c04790591bfa35f41248c8b070a26fc07e859f02b603ec2ca801f099d35f6047808d011641644e5877f1af937f61cd91d09a972d046a54d5381be27ba6a5cd53125e1ac46a589ef0d6a279c36686cb125e352c4f7820113be02ac054808d00ca19646fe89f31c661aa410282cd088a0f941a28471052e241a719c20113be19641078739015602a4046808b00ca018c04787110d0e469c11990590ee611c41f9842522020d2c4e54dfd8aea37ee6b5808d0116023c5fc85e10bce3c742df85c10a02465a5fcc92f21ca22f44bf809f127e38cc311876915da39245fc4d4b8aea35ac10089df011a023c3a7877d1b52361c6a5841b08221c9c4e7867d0d2536a62ba8d6b0efa27cc046808b00c6023c03389e719c6179c2f08f1d0b8216fc3b185050822355600f81889aa723cc2ba8d6b01be1cac4f786ef1a96279c3798c829a9708044ef808d00ca1b543548d870cb2081420882cc979308044ef86530cb20a5c2d191a89723467c63d47bb8402277c05580a70cfa318a06fc0df1bf51d661d28d4887270fe44cd40df81be274c046808b011e0e4c00e801f01820d4c0628349069e273c82c89cb07f21d6449088310f7626fc4edc0d9073a0d923ddc20113be02a4053806502b2056c1e8874b046e2c9a1c9c20113be1d444918daf072619ec6d489e287271eec1a289cf0ea2246c5bd834313960e4c046834704ca1dfc4f98ac90dde1be433989e28f770e4c4e180df13a608044ef808d0116023c82c8cf51aa626fc06c87bb1a96195c2458b91072633d410089df1386354c4df80df13a6023c046808b20b21eec6a586571792)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19ca790c16b1e410c961928264a48f184430780a6a48b0d3c1a688aca4870d3c0485241944648fe7618a0aa417482c308860f0ee210841a78263069a489c33c520b869e482c3bc9225069a489c2cc520b88ae11643b9920b241a108404a922d072a19e291ec3f9236a3fcc1ee523b823648e61da8396a46f0fe474952358ae226bc07a523382363d741dc8ef504b309641cb52318ae605242b6522f877248aa916c01b098a47fa915c4592453045c1cb52278992011a912c1212401488e63a8674a44319f433a5217899611242239216a43f012c41c521d899219e290dc4e10b5d486600b801b11f5485e00c920ca42b1c543898da8a4271ff43d752118cde1662907c50122a1483626484cb002e011a905c26100321c6c74752098036005c00c8022a40f098c7ea8598a40b06bc07b52038e2e1de25f5c3ad00961d0c5f5813c96b30eb40258b58a4031c6c38e8da8a3ff3bd42cc51fd80a2168c0af51fb953a289451d8da3152947e62288778a3ef29441a58a3e8543082c10382a0a3eb0d241a388faa3e7151470249438a8a250c39d51f18832105c03a51ef8a8e33f28f6ce1f227206b428d8074a3d717042df817f09f201d279ec49b1e7a43623ccc7030f321e1a796c6731e5a19d28f4c78114f940c64858909178a2dec7cd91e923d61bfc81851eb88623c7e7768f1ea3d324245bd8f9b12162f14776876d16ba17f478fc87d1e3d0b1e1638018a3cf18bc034440f881e103403a51e58ec6478e20a91e1882601d28efc4e515dd47764278e3aa2a70fb488f406380c6454a89bc063226d00460318010979b018c5e6509f80c6427a7eac0631fa900660318018802f018c00b401b80c6006a77ac0631de938b60318e2c9747018c5d14af980c62be2592c06316492c6e0318b1a809f018c02742c580c60b1203ac06300e92b3e0318ace95ef018c57b51d785d2100a8eac54500d147462a4854b15892b761248adca397087c59782e906c519de03180a7002e006c00c80470ced470603185cd0b9201d28dfc59d0ae146f607881ab0add46de3d781671b2d461e3149186a097018c00d904a9c3b018c305860d1c3946a60318e2d0dd1466628d851d0ae5465e56c8384a32b0bfc17e8376a31703b41e08eb8a307018c56786a8a2fb018c03a8af909ea16fa828c063003641428bcc6b51af2391c39551718a6e45b62e38b710b7e2fd60d38dc68c8f1cec525452b817a048a189c39b0492189c10e86471192234c5998ad90f3e20dc8e4866507020e14189827d06c60d9c29581c505c2067443e8bf4a2d719d43389169864e09928afc6f922bb475c60351578b9217128a8c6ad0d4e0c8c166512780c6006400b801b115d447e19082cca20b2c3c49886f918f543be2f68d9e9b9312f45a38dc90b05438629984870a05434633f8672a1430d4c1a888eaa137025c04d84cd024b007c092505f8e3a1de26e3c1d31b8d41760ee81d50b81410e518906f1471401e1d28a26987b151461e4ffd849209341104feb893213524a9c5b50b5e070c4a94fe3885a0e227e8cabd0e6a383a089c11301213dd66a787509ecf04345144f6184ae0a8a7a8cd4f19653b3e3148ece9dcb14542824ed18d8a3a762a28e43a1621d42719ca57142629644e68a3d132a31926feca57043a284a6fdc5c70b7e069c0c44de380de177a6efc6c514ad371e06181889b87126c26a4da980c6005c8214d8b8c4e190a6b7d127146535ae6f684d49aa7152410b8ae29a3731a42e385bf19eb069c28c85de99cb0ca43914cbf80c6006400d801711fd32be35886a71d6931d619380a780c6029a580c545160131963628de296d30d5c5b44bfb84da43724b7c3a712dd01fe1ab807e97f319ec7f54bc98d163b425dbc39d16051c8635f90a08e3f018c0d180748bb71c7c04d87208baf175c03885da96d309b40864adf805643ba4f9c02b15bd27be01f909a93d70d5c08649e780563dd203fc76500fd278e01e8f5089e313c48ab49df875235ba4ebc0a31b15274e4b48f60939f18a48a849cb8a7a3b924e3c62f197d270e3148c74937f0ecc868497f863e3f8a49fc533237d22ae10690e0912b081488247bb8186417a349c0630032005c00d88c48843018c00b801b0032261a1c3ca2104ba2a6206fc06317f5029e00c8f66813f29bc5548ff714f9023e11b8658811b2dec63d4067885a0e02032c3f32201018e0328067013e370c04f806313ce45e435a80de80c7029c1c3808d00ca023c03187270d5208344558353059908062f38769015724cc054cd7f20ad018e05383870402277c04f867b0caa1e04031408b97fa3802031c0ab01520234045806500c632bc5b48207046e22ac1e68353084a45f2053c3870402277c04f80a7015602a40468065011e008424284210f0227bc06f86b513ce2ae43568727059a438433d834507d2195411b83cd08e110860538483070e027c44a820113be023404786b119ca279c3928f2b19ea278a1c3c77f013f029c10089df013e271c1c384a5195d0e1e1c389ef13a6037c4f5809f138e029c245808d0116023c59d8d190a8a151c2f091991e390e1e3be89eb13e60e1c4f989eb013e271c39d890912262f945bd8d7f0d2610844f780df0d6a1b2c36689e717f217b46fd44218402277c20d8d8708411a4e7008d6a813f27ac1ab809f0e7624245bd89ef0efa) (ReplayFast.packedGroup 6 0x2dec3b58a6126ab2a8c91b8a3aa6a3263c7599351094e49a497592c70896263c3278eb3018e0d548f8935388be0dda9a8c44d26a1448e5209123142d4d46975848b263e182c3bb86070036005c210920911ee231448185450c5e207c674534f87ba29729a6c07f14714d2e529807f14594d2635a8a78a68f2a8c53f8a9d097a151431786f11b954d164858909178a2dec3a9876d26754d0e8bb8a98a6832a9c54f8a7b1532433c25e8d05138d4cfe0138944a67b1ad452d533b8d6a2a8a6e4ca6b14c628fc5348dc913f94ce69608a5319d627ea975c0991c224baa99bd2e3266b4c9c997807f2667296c8bb8a58a65f28cc8bb8a34a64f043453053239d664c7e2e085bf018e2fc24c7c98f26330fac93452b9884e122c95c4bf19c22121404a498fa31e263c82e8eb326322fc422d931f20ba2fc422d809b0c361e0c9918e1ea5534aa45544e45a44e16525f8d3170bc24174213848b1c8a4c9c95c85a117e219fc9574bf1a5f22fc43b6892f126237dc6d7932f06860434998cdfd14514cbe324932d98962a3a5f8ca0d144a2fc47694e45888e3914992532b95aa4bca994ca4f073e28ea993d05d264615ba722c4470c0a166c2ce801b002e449c65f834320b244a4461904b11ee0fe41d58e44a64b181400d80171dbd4ae658a876d125e37dc5f292b8a6474b1c93453218b26163c6d4811f098a011a98fc09b19594c7624184cca6372a843818a9aa6331dd498bcc6d0b7d4c5633f895ea6270924575498f931e31a41f585c4a57f341c5f2873d0706292a4c7cc6925d6263c95f5311821a2942987ca9514e22a8c554862919914c3625e91f2a61744343b15303952a329c55152c7817e4b1a949ca6d154a29ec2a292929f1738547c5876d260324bc4968df7178a328c977ceb50ea1328e5498ca315414b1675a87529f172a545388aa9153a3b6c7c54ed39da62aa24c7c4ad0962007c4c74eb39d664b1482e92faa5db37dc3214eb3a58a4bb482e801906420ca4980864f0d524c0c70892690b7e3acc0b281a50ec61d1406f801906420ca401093091dd20d341a386a90636109c3ba92ef0c3537260838dc8a5df17842ce92ef009e0a741cc930b154a2aa45bf8a9aa6174c2c54c8a5d154e2a7c52586b50e0638ba985c73b121624244278b7b0eda29846178a3aa613161c266530795422a6c982cb7714f94c069789300a60700742b792c724d14c0604b8021003a12ac038818924d14be675a92f91525306660c864914ae291454792ff8de638ba5f8c04b17e14bb61a892eca5fb114c22a8018a5f7110400c52f98d662a8297bd0cf1a0a379a97ac10d25762972979c76d0ed61be495052f186520c8435452efa5de1db44978be5257628845fd8a5ca5df28945538a3b0752289454e8aa715ba293a976c021095201c42898eb39d664bae0ee81d50b853ace00e8eb2a5d34b8c0868a6114ae41bc52c52c783460622962c351258e4b12973c68125cd4b1604c809b25894b9e0868a6114a6296494d8a5aa5cb28cc5168a3b220a4b62971c10d14bd4b560868a5c8f5729fc3d58a9ca58f4b1c1a88099003a182c56685bf215614cc29b81650312068c0d2876325a94b765498ca715414b56245856f25aa4b5c3a28427068e4b74970ca7d1542326454d52dda5ba1cec54c8a9f14f64b7e5a388d591aa38a296ec90b1222213c58792d9185e4b6e5298a59168e296a96cca33145a2d1c51a479b897a1e6a96bc20b0cf14b565b8859d069a1502963c021258e13cc25452d382be05840d480faa5a318bc33152cf94d618bc53452cd954a2a845118a4d15364b2e37892c98c5e00ba963c3510136026456592c5869a116a94cd29914fd4b0e5d18762a583294c2a28a50a57f31a42e252bd951e29d454684bd138d4aee77e873ca5731cec54f8a911d9e2a9258acaa715521cec58a8ed2a56f4adc3b55035a06a2a7a95bca8f0e062a3295acaa7167629c2959c73b15314ac61248798a55f4a74956ce151d6a4aa47db892f1bee340c955c643151e29d45a38a8ca5532a8c54e8ed3211638a2189ca93136a27b454d8a23149a0c4c51c52a7955217b453e52a5a54241bc951c5ed14e94a862f68a76a53f27c44dc8a25152a2a7451d8c65149d4a765548a7d15422a6c94dd105168d4a665388da515393b7676e8a069c2b3854547862f15194a5e5548aa10f322a6a94aca7f19d229c2949ca9f1c1a29b2948c5ed14f54a3e19f8300a51b1bcc72f528b95420dbc549528995522a847d88a92a50f368450a528594ea329c53c5283949238a45235281947228dc6c98a34a0d30d148364f85a0d21fd42198f84a4ff2b141c0527da0de230a93dc51d0d4d49e60e980c3025149de2e68e1e884b01c40398424a4eb1e24938527382c63a6c028406b80d64722938c42908562afa937c233077e0dda936c3f914c149ae0f2861f038e04fa90cc0192431354e59890110ac6354c2ae5079914220ec83c5269a15638442e252678ae6032459f4f61844e3d82932ce750e55498e1a38349008d498612b9220a4bf19c433c867d04c9497606c8a26823b04742cc525b8cfa08a459352598916368a92bc349068e489a621cdaf188a1cac62184d4a4ab16748ad52538b3a492c078856f0a3238b40089251845e0dda927c58f0b26132c08c8da8a49b1374024829ca49703c48df52498cfa)) (q (ReplayFast.packedGroup 6 0x4e649ce85e1084e4d843f8838f2066129428c85df036206bc3279352a73b4e641c79033094a120c6b7848b0cfa4e6c9ae81dd06864dbc30d539b83ba181406f801b065219e29b1ca7922ee29da819cd6f03ba1fc41c7937d0ad615949cc90330cf64d8c9b3c61b26ce4b9a9b1c1dd0c0a133c2ca83910a820f3c2319272a0674e6481987f126fa172c2b5838f1ade178428c84270d0e4e349b0d39326c21cea819d3990fe24df42e5838f1ade0774213867d26c6186c819936786864dba9b1c38f27321fc49be85cb1ade0774213860501be4d94194867924c64d8c9b353998eea35ba99ed381267a1d429cbc45b17464e56230832106014d8e9b184470c0a00629c5ca6f0a8a29f29bdc34706923b7a6b7c7f126f635ba9c0cd6726af35e451a505d912e2f9482e532b94de46b453e4d6f871e1fc49be85650b964e2c6b7867b0d024cac9b79357099e163c973532b86864bd6340867b266d35be2e585650ad6146421392f50d0e35bc9c6939326de133c2c7932aa6df02649c04d6f86864e4c6b78f57265535be6b79392a5eb172c213867d272a44fc9cb810d25ea296c52f936f14c14e5e1a48347130d4e5633e85cb084e0d0c819538ba7164df29c9ca9f154a2a6491b93919c8e38a29c7ca53020e27ea5a3caa114fa2d1c54d538da3e249ba9c5c7f123820e3c327844d08c21174180820d05a54df662f87f0a6bb4b54086935994a24b0459d5357884e0d241a3926c9adf4d7439d890b26ae2f146b787511ace4d6499d4ba7974e33a2975c7730a7d0e3e3f8838f26fa07742db92eb26f22ae49c4c53d00354dfe1a692429d4f0b047538018a5730d241a38090871f1fc428c8fe12642172c9bf937d0bc2077495c861b013614f422d848b071e19e495752b9a5724df40ee87f1264247042b2856b0a323f8430280df0b2a36a419484471fc212ac33c801f00421a141aa83cd045e4e1e8f88376a5734df42f0937f0fe24c842e592b8a70b4be494487511242246c6fb8b7b0eda3b4a9c1c25d0cf1347e68f929ca703026c22d537f8eea4df2628ccbf1c3a1aee00d8019002e23dc46186bb18a23b2a9bec7f126f24dee00f84851d654de63f893778a3212aa9a8c34d069e02524c7d35118924be44c753758132075470885c6a6a32a4455e8aa4a6431fc495bc5190961463e53391ad152143364688b051732244482ec73b14da33a453d4eb390f6171a68fce150ea2248448d8df716f63b4c32192b6931f2fbc5e28751194521ee0d381d503111fc62138eb3131e1fc49a892f110f6129482e93751a3e463c04a90cd0cf61c9c99053759a3e1ddc990c3e90d51347e1f585c090f74dd40ee87f1131e4d4497893211d66109c9af887b0a7a006c68f90cca6eb4d7c2df53518fe2263c63685c507da1ab2990c4450fe121ee35583ed0b891fc63f89321094a3acc82e898f25e221ec4e58017224e109c9a8845b11f60d0c82c90cd0d0201fa866c01721994d46990905d131e1fc475984a50eea21ee97884270b8216fc43d8165031213fc457806f034a447c3b186a911fe1bbc3b9845b11f60d0c82c8c2f109e24b43b55321931e4bc4759932103ba272c00d9318a643263c7599191263121ee43d8016a6334d7c98c84a88fe34c844c7905d262e4d4400b853d0fe14d46759898f20ba31b42e2818900de45423f8c7f10d4d4c864c783290fe24baa98fca45074a280a98cc07322a14bae19486a6931f4c644c750cd91f61784866526d920223ec47b88b725ee2312866d0cd0ed9463e00b853522f537165838bf10b7d263e8c792eb131e3acc9a88dc5094a49b433d931f08b6026c04984cf06924c8430d8e1f0b3602f42ca53218cf641cc973531f8cf6111c1a192e70b364c94990526d931e3714252935125d63acc213931f08b6024c1a4926d0bc24d849b9876d125a2f1439d923794ba2a7c5529237146d4dce55393290e7949b64c7864f1b8a129c75984a526a24bac98f845b0126026c708831b0642170c0be926d00e94c7e975842706864c7c9b9936326814dce213867d20654d069a0932ba6564dc65518a9d16ee29fa819d2d52066043439d8a5b14be4dbe3799356a06729845548a2514764cec819526d88ba0c026e2d351131e193c6e2926d0cf61a0499b92eb08b6026c70883c308ba4d129a4c54526914db65508a4d1536379c511536b95462aa48bb8a9ca6d316642c7859f0f754d864858909178a2dec3b6935594c24d54554526da6a237144c78eb3084e4c7c2f0936126ce49b43b6892f17ca1cec9a1ca9f26862a92936d26d15514d9e2f0867d25aa4aec484810d16f61db45305361a6a24bac6e2845b013638444c7864f08ba117c9a2c377258e171299ac6b5189549b65518d93154d453e52c914f142537169a892eb131e3acc6e2867b0d024c7c936932386864b9a936c4470c0a32fc1a193349b8b4d44975898f1d66109c24593230bc24d8c1a1936126821cec936890915423714554526d8e764d14484935716f635bc3b6926ca6c319f496a93610e754d963928420a6c3242c4848b8b16f64d829b1c5e1088e109c302801b002e449c65f904b068623ac1fc9345a68a1cea9a6d34d14bd3ffe7ff8a3aa6c34a54601934aa6bf144c24284a8a6bb2aa454d8aa51472282c1d58b7ea6b7297454f8a370d6a48f29acc6f914b14d5e4858909178a) (ReplayFast.packedGroup 6 0xf7418682b696f305ec03a479b897a33a45c684d4813b359c5294041808218342e08183012205ec04e851300ea01b42578cad1f461a9437781d302ca39dc0da80990c9e122c9bf8687099e2dc48c4833f00920c041f9879b16f225c44d889e914ba2a6453d8a4b097a137c43c8877178a213c3728f53269e17ac214887c995b183404c8cac9bc3005c0be93cb00e92f0e5238a4916ee290214dc02311fa231439d84bd1bc1010698c829b159a12bc253864f00da122c9fa86070ee24c749c286a70d5231742de868727ee010406080171d6215bc9e583170b4e01d41e581ef053a06cc02483f317861e6e5528a9b0f3629f25e1c4df178621e25bccb790e754fb69f68a4080830114049804106aa0b3419f8de8a7ef0d0c1a783b3132d4fd656685c10ef239dc96380c718ea1c6434380191b524e34860835485374c640369269258e0a6c2b753f3851a11c214dd2c7278a376c06386070c1606940d085a7263a4fcc93c93f50d0e0f2c0ac829b08e14fd63b893e2a7e70d0c1a683b5132d4fc635a90d4a7df31c452353ed9b56291a9f5ca6918e2298a9f2d2d11541484e9098a50a6334f945669318a7d3036462653e783de056a98cd35f26324f6400c53e580da4f143058e110b8a376c03884a8a4270fe45154221a42608829f1c4211dd2261a9f0c4f925854f7e08489eea6734ce451e53dd817a010a9edc1a51bb54f6635383230d594f5e1cf83ab13f14f5652b8ac914894f4e37c937794b23b1c523527d802e32fc349801924fa4862257d377095e1a0a77bc7191ded35a600b8cbf0d2600646b488c2a7a32dec5a453cf812e1c9c7d153cd812e1c9a9e5c719057a1aa29e4c1830121462619f820d044a082c8c4830098d31b148da44af95ea12bc63684ab131e1a9c8ab80710e2a075c18d4c5d9cee2bd4306877121fe1aa418f8420895f2bd462e84af18d201cc35682eb058e45429e3c71d04b619e29e2c779273e16fa9bbd377262e49a40eb84ab00e2376a9e1d06f14894ef698b926924da15ba9cfc5371c214e6e1fc83dea72b165405e8edea70b0b1c3544fa382f6060c7d18074a6f3092403553758b7e49b42e24fa39f4602429b1ca7d18e22a6a9a8c42d147d4c86934819f24db075c963518f9de21cf2777c42d1495347e52f842d14993146628842d1a3d2ab60b18349155a057a769ca9515462aa476987db19653b3e52f8a9b154229343818ac89a3f347c52b4c5198a2291268fcecf14b531465248eef1d95263e63684ab0a3216fa3f8c21d14710e3e305860d18a10c6e00b818880db122c3f8851906360e3c4c78485231e4dd468f84a50cf61a041a5926d00da01bc3c085de9b931be43798a9680db014400f842715f201d40bf81af0356171c9b585e10eda24bc44b8d0326da110400d8605025201b46e48ce926c5347e18d898f231e4dd4241848500420e3c3f8842709164c842b285cb25f249b4220801b0eee347c1a593150a7a4ef2975c5e10b8d49b69df93bc931f0e3c18d87f10a32263c9bc864f0cf630448e0844526a1263e1c7831b26f21114213867b0d020d2c1a9835124d91dde83993850b2908ee1a2823a871f0c6c3f88519084e0e3c2428483231e4dd44c7864f0eee2be420993950036150c975846106020fb42e385e1273d4bae9df92eaa713171c942c1a70bbd263e18d838f231e4dd424184850fe21464213848b264215942e585430d064f0c9cd898ea31f121435692f115720fb42e381dd27114336866918f14ce329c535518fa19a4a148c791ad194e2a7a9cdd39b0b1d4f0e229801b0c161c6c29f53c18c862fbc478872ca77f114c305801aa77b0fac2e353bb948a0e7c51853b985861ab25d3ca71174e29fa1c7c7f1071e172c3bbc7770f054ede37986b51cbd4ed62f68a78a767364c55453858c0a36a29bac1dd26e93ea61a983511dbd263e58a9385131e17b47d48a74a7631eec2c8423b86a208ea992c01926494ebe54f8a9914f64b7c55253ad94fa28e45268bb7141523d6305871711e94e86303858e871f1fc418d8c5d0c9e1ddc1c75351a5e20b0c35486ad09fe1c9a1c7c78315f211841c74ea7954e2a7c5108a9925ee292a71bc6b514911dde222831a87c746b4481438f87d20f8c180431b8fe214641c7864f06364bc43bb93ab27464e8433d8681182201442b591c11d4e116c0ec81cf1c6e4ae40ad896b821a28f45098a611452296452989fb049217b44b54ea78d024bc49bf83431d4e3f649a8834f115e01fc82c53ab804235bc4e581dd00354ea69a58a7ea74f16dc35393a58a7a1c9a9d1c56518bd4e863bb87f118be4e762e58782a733010414e4bcf821a449a3bbc31b0fe21ddc3bf8bce8eef16dc3bb86a6a6fb29746b38a36a6a70ddc1a480f6979f1fc418d8d6f25e24df42e691c126a6112c2278ea706aa376c5e78016a72f2bd433e8711263a4d9e8b78678a6a71fc418d8d6f26fa15ac1c792f10a324d4c9c68686a6a70d0c33e8711068e498c4af5033974e240a759c3a315b935be00f85011d650c6e1c7864f0fe214646b79033094a4e6418d93530cf607749b3535383ba181400d935315f2111c9cb53538d0219ec2ef81af03624cdc9a0c3c306ed0c6e9cc939d0636109c9a0431b871e40cc6b781dd0fe2193c302801b06420c6c9a98af90ec20c029cfcd1926c307fc55353539ade))) (q (q (ReplayFast.packedGroup 6 0x1d8c45b83511b8922de3bf83511f0e45ec2f0848b11ee23fc47d86b5116e3b345f788f1189522de8bd88fb0cf61a0446288b706964ac44804b75853601041a88b75160e16fc8f58093012a0b0c354877f0e4e19ec6364b7585361dfc0208b7518da516c2e24b7580820d4414d867b1f3e35649af83532222024430d429b96ea4e5ca25804100da122c14d4d6986a60f9404991b085370d446b4860706a60a6a6b4c5e106a6428447e88fb28ca51725bacf4d272e0104a25806d09162c1c2df85c128b213fc0c2946906a2428447e809328ca2dd46b454699e9a01048f582c30c9e51aca34928ea8d74e5c3435469881a47aa12ac25506552f2654a8aa317922aa2a33c5451e613d3602083511e99518e2df85c10a2605fc03a4f4d808237147c3917b11fa01b4a2588eb28ca23dc9cb88c50bc2518c7a688faa8cb010c0228399073e0e5c4805463808237149cb93f50c0e061c01188fd19862312a2cc04123d6104c3b15397a8b24e5c02084ad18da12ac8ab945b87de1ab29cbc04106a251640208b9506964e5c33e944b28b617841a988fd11f63bf4a2ed0fd1e95516ea2c8041172a0d2c9cb944b0cfa2c1c8f5804711fa010c47d82c325761aa448486ef16f6166463d8022a72f01b43888e5b272d5166a2c804100da516c9348185030e51746198782a8c3338c3798e7ea8bf14e429e8678a8bb122c9e286070c164c74a2e80190e3a4f8aa2ec093115a0e3aa2dc4ad28b30104a25867d24d2061c1a583e706a21d8c47e898711ee23fc77e86ef287d515e1a8944ea8ab368450854539b92353aa28c28906551fc63f88a22a89f024c04a809126c91d7e3af8d96a89b1bcc55453efa7de2902a25c3450081512676f8ebca87f1ad48475347a35a008a661cb7711ed2f265e487db19853ac68a4809517871a9c9ec872692d72f0c525404188d20104758896a8c2f026c30b52ad828611c2952d2a9253a4a949564eb198da3ac42555131a6ea15ba7a3c093012a024493e4e63a0de295a4b5c4ad08d301043c08468918f4d1c538446980821a04028867b0c9e3d1c2458e63094e231c9d1856b23820b544b59131264e4f3ca20943f079e058c0af846908de04541808edf05820434a0e914f288b34d46bc544194be2a6c5118a39149a347c12486f915920e6c685543fa7fa25544e68a1314b228a451e89fb04921be47c8887910ee2f145bd8b33105e1d443b4876b0cce1b2c219906aa7fb01fc5198a0f13ee289c12486f9074210b46858ac8a79f4c9c9d4810d1426296451e84bd220a09249c3c6f90ccd44c634093fa92d70f0c9c348c79cc6129c02086810cf63d1c03688c712d644c4932856e92d74fec9e785a10b3625aa9e7d3fb0ade3e7c9e785c10bc20324267943f27fa16549ca87770a56050c9c2831d079e1bbc23883f3264e1da44978831021a284c5148a3d07360d92a1fcf9f279e1704028861b03a2076c4b583cf02c14deea188aa8a4cb4dd49348e11246f026496351318cf6166c97348c79cc6129c02086810cf6193c7a383c306920d0c8f8837701e247d48988347115e231445b80231202231c25e842d074246e26acd3d91f3e3562758c5191d613d1e3bf80409c6738cc5144eb1a6ea1d142b74e6398be4d7c3278c1118bb01c4257479b94b229443cd8a52895f17141758dda8083010425785cb18bd20f637e887c895f12bc758867d18ba510462e84af1d62010433e93a30916398c0869327142628a47a38d19122217842f68c4514a620f426a4e63a6f60d248fa83471d52008a62eceb10082317c036944518ba2974552943f153e48dc51b86b5124630e46d785e124c93176036804127463ac42578c5f288a15ac33e8c5d0e76242c4888913178a31146bf8e632702511e6c98a5a9cc701442458a230c3a17847c886250ef2417c50581e10e364e7c65f8e6302b5511673b8711127931761a49263068e317447f94439b2623daa20ca5d021a50fe1a4834711f950f625989c69d633ac43c1543b87523d2a758c06d00824e8c2578c5f287215ac28c848b1d6229ec54c84bd154a1a1c26a8879178a4e349be4eb180da01049d184af18be50e42b5851909163ac43435439a742396c29d84ce9d634e3439d890b12222f1462294370eaa3ac48c4ca531ace28b2758ceb107f24622a1bca9b1b5629f2020c4af00821d8ca1b84a7174550de9af85c505d64f6aa1ac20d0d5950ce4f18664a8634db46828ecea8332b24a0c87689bcf379c6828ac8a85f29e46748a6aa85b029c6d48396a857164ca14c539099d509e5b58f90a84b1784a11cad528433b646718a5a9ddf371c2e04ea794ba3bbc75352cb954e2a8c54e8a252596293aa0fca5b0f0e2962a0eca5b00fe28d2a0dc0c300854ad67ed92b4a5b737245e1873b122224245878b7b15924b6aa09c1db282550662f68a40a82f4a44553541583a616629b8d371154d504e0e985c29fb73f6c5385411a7a61da2a07c34f012550365d08ac8a81706846ed540981de15ba7cfc4ff1f3d501e15e940586760c02a01c043008a4302780c4ff1e0150062f68a52a79f4f3c963404180821e0a9ffc39f167d4ff604c93cf0c1217029fdcfd927f30d341a788af00fe23aa9fac5c10b8a182c70840418efa010298cc4b7158946266d58a589d6336ac5194cad94ee33ac50242e38e620b8c3954b8d87be) (ReplayFast.packedGroup 6 0x22de14d91c10b9a1594168851900da193c25285430082306445b81870b76061460b930d1945305e1a88c169947176c268853f2432006434992091b9223dc3178ca2a553189c5a14c5198a21a0a35dc6bb20953146628829b0b961594168851900da122c252943900824aa497088b7275e061c1a89442a553470416193b90b7637fa628cc510d0535a660c91c098a30a6c2e591c10aca0b44036848b094a010460c8351116e061c47b8c17275e364c9704c19a7720b0c2dd84ff06a235a41f84c17808e010c2c848b78b8e0d441a98bf0871f19ec25842d1916e0e3c30486050c0e0b4414d85b70a3201b425884a90c9e19ec00d8bc30f02177c0d781b1182e4d0497a4c17836206ac8498317255d22de14d85cb238217342b282d1071e181c2dc85b70a3201b424592b51fc212aca3d8595003e00849ec8c170cfe4c8c3a38dff06764c8c2f08ed318320fcc8f8835521021bbc086941d0ed2295c31488b698334be42f0847106023bac107811b1832347c3a887db18a1305e9548e150bc2305a95ac60505a219ec252889b008251ec62ec35106a6024a58bca511b4a29621c7c38f0efe0b421c7c38f0f020b421c7c29b0a322c5c25886170536146458b8fe105a20e3c0108c5d0cfe4ad4a3c931525da521a95ac29b23820e3c168806d15ca3c0417882ed0c360744957c74708e1317614d91c1162e17842458ebf255e0a6c2db8ab90d560b0c0204c17a6023eda58bc2d1053616dc2f085190cf61a0475f86170d4e2c5c254948329012c5e252838f80820d441a98ebc85a331741c7860700da0a6c2dc92b515f20b44a428b170906178428c848b2616305c99585e10e76242c4848bef16f64c0ca1087690dde4202995c5e126561cec60bcc17154d4cae485890917de2dec7db9302a617120c327930b0cfa4c8c9958d1925a94cae0089404a6470c8c9cb530b9a3251f455348c782a211c21c7c38f18ba122c866829b256a2be41c782d10906178432788c70c16183400d930b0e3a19e43b0831f28d14c2e68c8a6d14f6369454c48c798ba0a6c95a861728f2122c036851905a20084241838f118e0b4c3278af917460c0419f868726ba0d0c92f48c795f216e42f08345162e0d2ca3c925f118e3724972896b26162a7c53d929b15314c2e1cf8f4a962f104c58b52b5871e317424592890c0e1e0a944d29326561cec4858b8b178a35e4a174b15a15e28221c7cc5d05a2120c14d848b094a172c34186890bc22c549e3838e962b4be458a928918fa305a82ec2bb1bff103c1f84c5d85a20a6c2db848b15723c049ec86ef290a006c62e8dfea067122c33e935d068611c41cc9033174f2e9c55350339e962974525842d26c137fe30685e1256a1da482e892e98bb0b4414d85b727b23c0400d860d27390b4614d848b00824e8c1688c5d0b960d441a9890311fa3b7c9a34c5d86a20d4c3cdc8f711fa364c47f42d1853601049d1944b0b6e122c1a88353069642848a386ad11fa3b7c1cf82c300464704819429b8536007c242879b05a216fa5e4c68526960d0c98a479b8ec6171417583e722190b46168877f1bfe0a6c2428b7505a21e6c04b93bd179231742584f8ba5f251c25e4c4850c9e128c97a83c323e24d123cdc5e1091651e49de94852646520433f930f1c2a37247db8bc90f363b347c5892d07ae2384590930aa9034c8ca40948786864d2aa42c6050c12006a991c67b264652029dec4a527794d2e97c932726964a34a0e547b8c121dde2cd8776a8f314f439253bd8e8a4ef2976c4830042122c252834b28f537fe168877f053612142e2817f05d617845ba82d1091651e4a42945125f2521c33f936b1c2a3edca38892f25da37faa43d45125f2122c1a2930f290e51c65508a6f28e22a4aa43cdff119a51726ffcdff151d52162f0801b0a7a520e1a594818906008498a947fa6d651f668a8fb6a8f30a6c24285c502fe0bac2f08b7505a2120c010806d09161294a3c834b003614f4302947ba62a4a92a2ed45d1d9628d2a3cc48309161294250807528ee19fc19c85db257a0fcc5e4547785761a141f3823b06020c7418c8678a8bb3b2c7c48a1ea8a3193c251930d881e514403a530b94ce29d49868a8c85a30a6c24285bf0536121400f945d05a21714175930aa8d70e8c51f42d1a8ba0a6c242806d16ea1e0c24282eb0c16006c3038021003e171476a806f05a2068488685e128ee1a242418021003e122c252868725261cec485890917162f145cb946b285d51de3b89474a8d71c7433c831904c60d5423883c11af251aaa3ac33d08e20a3c19554738d6651c631486f322e5517614d84850b8a51741f38762a8df28ac10e8a14982f2a7c54886b3182d47863b184a123c1517614d848516ea17140bf82eb09061e0c305860700365174341946da78e1a22a35ca7d14de29346918a0aa8bb120c245864f094a128c03a82bb28ba1c741f3867928d30c64180545da5261cec4858b8b285e2f1434392e106723a4c1f98300982f2a7c5488c171d9551662069451857650129cbc31f0cf14af615d945106014ac6132945e96eb0bac7cf93d90035095619e82548537010414d8b7516313d3653a8a95220a4af2766ca97154629e46e48ca3a20a2d0a5bac04105362dd47c383e70b892f2670a8bc91b921da445bc92f125a37dc5e292c519450a6e5ba829b0082)) (q (ReplayFast.packedGroup 6 0x4542036c4150f064d042d58dc902da0de40d08a9914ba2a7c317864704da3224497892d1262340c4708daf00da1e1c458873105c612dc25d8307066e208c400888304a213ac159869c99132a7c54c862f1b923edc3b585e1084e4e8c64486b10eba1cac2df930111e1322632c823115f245f403892c28c8f06840b68343082a4b520d0c16d068605b420a878303422b546e493151f6e109c2f0864713c71ac464b4647a68232243b1841f0c8e0a2432c46479dde43020d0c16d082a1e0c0d086b1179a174456a8fb70bc23724a0e810d14b228a4509862f07524b6c39e41a195aa3edc2f081a10ec6107c20e917d27f5108e1a7834d115d06867db9315039237242e59311283a04344aa89cd14b228a4509862f07521cf487289111f722c3ca0f866113c6152423a8b3a82db372420a934103422a6452e8ea7153e292c216826d0c5e2b24497892d1262340c4278daf00da198c73988b1096e12ec0b68d330d6238ba0b6c24f14ba27a44d88971146e1cc417183371046209443e8ae715da05b41fb934e834310543c193410342108c6998bcd0dbe17449c681a3284a1702211c1a1082a1e0c9a08d690d622f3432685d1084650b46e492c90e7a2df4323542d87324ef477846479b92508456485e1148e2924317864725b7242c470942d0b7d35a66b4841b0ec535a657c8b69846a19620d0c4150f064d045b48d690d622f3436f86e10ba22e8c56a9421262a178421381a10ae6068c97a41a19b924b6c39d89110b8216fc6d781a1127e1cb41968471079616a49d84d698f0610545b4934119121d8c20f94250b82371c96d8c510b7d322657c82310cb12da66e492bb259224245bd8b68882b1e0c9528bcd082a17440bf86d50d6237246448a99153e18bc39588f111de23845bd86970ed60aa46b4542d89c21a52644cad519123eda471cb4111c55016280928923224fde2e381a7213d4f0632686d7213e47c49dec0ed06ed4ed63188660a59329645098a5b259228f29d1c34d27ed46ce3588b0a86ff12f41bf91b2a73b1c7c2b95397a5ea470423d538994560e7c51f43b18122024c1d8942ca35b03cc8d6536182fa17029aec34912014d661fc83daa13b18cc84e534b87520eb44fb4b69959228445b48a26a68f2c2c1b3534594260e8c51e53418c960f8a996ca1d14662da452c532b87f2319a98acdc90ed54c2e6d78e28a60313844708694a5eb47042e04b15962a2b2a976c4bd14f94afe1f584fb0b8d4ad648386a8a54b1e0c02086590d0e08c457c8c3297b32dec5ec92a1219e4ed2944c50109121a9c942c53b178548e6620876aa35b47042b951478b8216fc0bf84f500e944262598d30a1db34c4550429b920e0a6c11b504b802e412a819c5451b29378e84985de9b630d2c8a34d69884e0fc2651c599190b04642d44c51927e16625e4c01b1b520e3221fc43f24712e9e2b68c850ae52c5627d80948d7713ec00d42f180e6378a168c34b02450a6e17d83f080db2a644e38a9e808301043bf83e300820a6c28c838f0b9a19ec63682d10b8e1aec255801f0312072c04b809900423f8483985cb238201b458a8ae505e20bb49574b158cfe19ec3928bc88d770f8c020829b0a320e3c33d8c6d05a2171c25580210b9647047f0867f0916516c1a59477068a08ec1f383ef25f24c5423483010dde1c6c1968ed301f61d445508a930c524f0207dc921124637dc6d7945d2659010607d877d00da0f8c16880fb1cee1de49cf866b0e36417c14d8519162a1aec020801f0042006c16985c702f6074c03a8689067e43b41aa822f23e20c0235dc519091635dc2e381850d7632fa58ac06d07c60b4407d8e770ef24e7c38d866920be0a6c2458b15008245b42529288962b14646bb84690b8e06141a8846b997e510c8254469803606142e340fb85361e0c2e5851909620a6c3c185cb07c603ec02084830ba20b4424285c71b8e007c0c48bad0396025c04c802115f21464036848b0cfa4d741a1801124be1bbc3928ae505da11c48198399282e11a45d340fb85361e0c2e5851909620a6c3c18af90826172c2e883e305a21464245864f0cfa0d2c2a1935f0952171c00f848328a20d140c2801b01f6148429f86ef07de0c04196846b194649e48fe8c5114da29eca0b8a4b162a28da651c5991a7203f40958c51136229b45108aa7149628dc1cd873111e623e444b8d07257e35fc2b1905b086a189406d89d698a34aec6d88910916f4be463e4469a6b21cf44848b7b15b22ed452091ad147d0f8e45b83e3256e0a6a1f1cc510f020f8c3be8c5087c70f8c234801f053631442e8848505a2171c0c4809701322be4010864f0a322e8c3438bc3067e4422628c3e308d2121445b82d1053614649c44c19942e29dc53c8a4104924b421f1c3e30efa22dc168829b0a324d7c9c443e3916e0b4414d851907c64d7c2e3878125090f8e32788b705a20a6c28c83e315f21744986935f0952150c9dc84830bb6171c29f818500350f8e45b82d105361464036848b183201d40bf909306a20d4c2e38bf10a0213fc16493a31dbe0244825801907c6482260cc8b7053614646f14c17942a092451f48b798a21dfc62882d10536146445b8fe120e6172c2e6848b182e010400f84850b8e062404c8bc32549305e62882d10536146445b8fe120e6172c036848b254a47046b482c315c9) (q (ReplayFast.packedGroup 6 0x54343402581862d9c2e385150b8100564758add0dde1a0c9a0806d29c21c8c193831d002a1cec4858911178a2c3ca6a873b12222c3c6d782f715362a8469884b30e564e842cc86b10b520534062811b0cb237a41148354802b2b7447594e10e460c74193809719ca1a0c9a094a3238208c40129399153629f45a384bd11ba2c3c43f891109ba1d0c0248014a7331cec17bc90b178a4e62012c06d2682528c2e491c10b9a0bdc6ed85c7127e141462893a1003e009217bcf5d0766013c0f882f708e1538634188eb15ba4d04036853b0a6e45b439d890b12222f1458794d5a7322d1aa53c2f10b8152868c8943985e24e129fbd3850db23e4c750c2ef15c9328e6518bc905e216fc2e081d318a123ae036868326821a1c8f5826d15ba1c6438b93051946134c48b88eb294232fc9bf8a4c91d74d0403687170e321a1c8f593051946134c48b873b12162f14475806d089e4d0434393050eaa1d441f986b1234e1964114829522a211c427c81eb00e923ae47582331d41328e0368bc9294e4e142678ca328714e16280919127ee45f28f5d1eb260b08c47c94adda70a2a6c56e8aa10de218bc03694cf149a26d44ba868704da4c14537873b122224246d78b0f05c61cc45758e7328a20c1c5c75305a70a1a1c56e8aa115361a0c98286f1268201b472d94a7296217348e082310cb21ac439588f11bb623842e384e11dad2b76343938500da533c5268683268209b4a6d80ad29aa134c56e94a1953629f425e89ed136a25d4537873b12862444484810b020e04246228b0f172e50dc26e94a1091a01342f58ac50f461994a6fc63315cd2b76a6c85c115ba528aa6ecd79152d4b269648a590de2296a9c2d3850e76242c5e286870d064d049cc54758d6a1bc464a53998ea21ac432c823326794e16341934100da536ca6a84d3122e4e643434de1a70a378404941b18d0e0cf49a0927b0bbe06ac0d381b128ea11c42e386a3234d23ae00c801711d54e663bc844f089a118422f94af01be006400b864d27315356a6a806ca9b7026c27f94d30d5e08341664ed78c5e3b5aa6cc5cd2382427c7c982ef0d51535e737837e95bb05ec84f891915ba3e8aa6ace5b294e11345e454d389fe243aa68d09f295d533e22587789d433a843a851138d26006c00c9209002e240c46185452225073e27f898282c3073c0ec8160a923524419b54cd802e006436288c2a9970efc1138376a9933504546527b89f249eaa63c44f0ef15316226844f197d530e19f8470a983329439954bf9bbe1d4298bd317294552f65378a7d0a8a1fd288ec9af223a15caa5dc353012152e611a91c1174d52de28a85c6a96b305c1c08a3ea247448c50b83a3148152ce82c83f9224d52c62e0857303aa4b1aa51d4a30b8152be97894ad8d52225432c547b89fe51ea9cec5510bde2b124f0d39d13c152ae00c801b118552a6562866499832a345338ee714e90c6e18d801b1981529e30381d903aa31442e354a586a2024aa51d2c70ae5528654d8ee714dd2dd62808b74a35b01bc8d6549d878a52740af549f878a058ca4ec29906ed526e08a80428eeb1dd48a985c6a9332c3c6d786fd23920c1c396443d8dfa10f455f549785860d4c57288fa93e7034c4f95495a6ea15ca036c06d0d05524e1fa82df06c55246444882aa91f13e49ba548d8a8a3cbaa45ca29075627eaa44c31f041209aaa43cd0518190bde17d82f70539520e5678762a903106c1bb834708361d8c567834501ce4dd428090f6a6a70efc20d85cb15f217441179352a8f7243c7775477a32a4702a38c34f069a3d1aa34c39f070551768378a6e81bb41bc53e40b5816a0372a28cf6d0fe9512e7be88d6a85b151451f54259b8e16627becbef17e63df4447541f803a03daa07c3bf045e0a729fdc34d069e500a9d1c1e71e454e7605089d5260312f426e52db897a3bca3edc7210fb6421a6a9c49b17de2e2c6a952cb8ac6157406d8cb4a54b28d41fc8a5aa41f025428251eba3824bd42df84f9273936b61078daca2fb00849074225844a0b041805051809a137a475c8af1ace23aa7fdc501121d3bbe8e091ea9d4f028c3124dbd802e4142008c0110ec535a60cd86249a67091c38691c89a3b00fc01e866499132be48f54add89f2147a1f1c48b1a3a0f8a323c2ef1b7913ae292889c882b286c6868a4483432f146594167a36a4b62036c06d0f064d040b386d5254a19640b68add264d059e0368aa7153a4d0455186f102ce068411989e30cb10686036816706864b2a0b3c06d153a2a8c3788aa7137225e44f88a3b03422984993826d0e76242c4888913109e36bc5878d7f11621cc41718d3115d612ec18383371046209443e8aed07ee059c0f183dd0392188a0d0c06d154e2a7455186f1254a1ac41a59329211d05b60b684ea80db1e0c9a0841500da1b5432c81a115ba2974323810c83434d043c1806d0daa196420a81a115bb08a4118915115f24f820d0d3410f0601b436a865925121054323890703421aa435684f909fe4b0c3938af90456503a323c41b09d708d457c8d868343083c36a89071dfa1aa435686ef09f213fc961872715f2172c18182d504561cec988809312162444484810d015e2e2c5f98b0f16f62b644aa8995139a296451e8a29142639cc880836704922b740ce8385038a43947fd416d85f61b54116801109f2) (ReplayFast.packedGroup 6 0x171c28a850527ee385a4b3c3a712cd3d9e32083689993083c8594cb58efe32d41e183cd25d132d665a8f6696032c0453b4cb5aa1a332452f8975136a27b45378a931552544c51c8627202e4e8c50580d928e229341ce8ac9125e24b449888310fee3df46d78fed10a2087c7c78cb4a8e329bc5548a931f1645cc358950305e245f4a385017955229f4953948c99935434a7b901719922a5280bce63202e1be44d1906f17ce4f529d1c0151695405ea2e8e63202e1be44d18cc91242248c48d892512ca26944ee8a031462225c6d78b7b1afe03643b58563200a1894171849727455436a8694f714de2a4c5548a7d254e544c313948caa1b4c2ca8683432a2954361a382f1168645f41a48f46a9ef53dca7c545da8ba299aa82c0bf034603daa79ca6f14a229c46338a3ea7f328c43598a34a7ef007ca7385c6a5b328ec512896f1419432640f855c955745cc538408ba192465200ac0150f02541400a8aab14b22a7496c868101163d3603f8a3281172aac54d8a9d14b2022c54b8dc90d6a38bc1a18a4681174b649a0808b235a3d3296ccaab15362a740458a59002a2a3436292d9146646d44928d7f29e64f3e950861ca5b32aac54d8a8d0d8a2a7404586852a1a2a5c6e481a11efd432606080f6811754140454d0181a64322045caab14b22a6c0458a3314d200546b389211bee225c6808a8d0d020432045caab153a022c54b8dc91f9b45e454d408b9556296454e8343148e10b400a8fcd26824d7453b808b25e53f365558f67953629a454694c9124237dc44b8d018936340246ad2d911aa28d25dec39b074e27e2555c0150efe00549e794f3002a3f343408aab25c64fdc5558015279e3f343409341264e04347b393110df2284c51e8fa3073609242cf8e0913f61ac45858bbca7ef2aac00a8fcd0d02108e7b38fd900fe4cdca5084229fb34daca508fd8a79f00547e6868126822aac97393cf264e4fdc9fc54fb8bda2c5a7e6c01529f653cc7e6540597ea0e5a7e6d5051f9a2a4c5548a7d220b12f48828c0ca3bb05948ee4fcda80a2a5453a92a3279a31ec8828fcd125d501600a94fb0d0a09b455586271cc650148e082d50d8a41bc55e89a312f226e451d8a7f091e24844918cab0fee36bca4c82170e6615443c49082a80b4c5c1758c6d28093326313906f199229c27d3c49b1f4d54562e085bf127e4da2a81d19128e14c2e97c936b1f161d44a81892326162a3aa89c6f915514f3637c8a949d9b02649e64b438a3a1bb2555c0150efe00541e18b4315564d0400a9405002a2aac5a18347268246b4a798f4d06861a04a87937b0b92470411a951101d63b340c4865909a61ac479384e12a263b5c47088f11c51544e5518e5f14f1544611a91950cb13d369a0909f2a112d0ea828b429d9b024404a809306352d0e00a868515565434a798e151e9a3b3494e95111b922d0c06e551194fe543c5a1550d802a0f1ca868c6d131e01042df84a10dda15ac8ca550d802a53cc8d6951106925432a88c9170312134a9ead3d51529543e6e486f1154554361a38f46aa17396423854058e8a15b2555d505002a53ec3408aab280a2aa41a19430a80b2aac00a94fb0d020d0c0e3d36b1b9245dc52d89ad143e2924633842d159209241fe892f126224cc6838d031b5e35fc1c483810cce1cc430e8625038e0e8425d833313ad30ae615866095570054a7d934106862aac9aecfa3280a4ae42cf92630a821662555d4fb002a4d04a84864d213e1b5c1a1868126ba3f6c53f8a25149e0f0c8f88aab06ee03b4506535d8df24d04a8486b126ba397c529535d8d621be41a19341280a0d1c717935caa1319649448235045a454427f95090692024aa84c727295921d66818c2914c617b443a54fba9f6541e00a87451f4554163bf8014aa0741bc9b54e639cc62982a7dd4fb152629bca80ca7d0a8a2f7625e8bdca957005ca5554f9a9f22a52a7fc77f14c153eea7b801529f653f63bf8a94a9f753dc00a877f29f3189c5388ed114fd53de8378a672546369453a54f5951e4edc53a4aad81e20f242d08aaca9e7166c7d14dad89361fd44648893166236b42b05399840601127d1cfa30b252d0e5a181a111ad438e8718878a6a3007c09151eba6a229427d1c58f127e2fd20d8c39b146d005600a81b127324d0a5fac5bf17ea171a651c10707420e12571c231060106c6036877d002a1a0c9a0806d0362464456685c10b7e13e457187192096060c0bd88fd00ea08ac7c94ae380da06c42df84f90b822b348c880150d063e8c84f817b29b6412a0d8c68700da00540d887170e32412c3778aa50d064d0454c91eb14da328c53d84d3122e4ae42a289e9136225c451b937d1242248c44b87f71b5e336c8d590110c6618c41718ae299474d048f58ca2a9b711343bc41b1802a1a0c03694db0362531c82541b1a6825364036844d036153c68c894efa79217024f9c0db13e53e8e7d18de1209553b6226844f209553ae370822b0cb153a657c875d16d1539e29b850486eb0dd43b154e594f22c0c50354e38b96528aa70ce390ec5535622b87788313026400f84fb0312171a9d0cd870b820bec0d2c1a500e9005600a93998efa01b28b8ca310c4e28ca6f4cbc5267932a629d8537091202525b3c099012e1c8a56eca5914a62ddc52d48eb8d962b8217bc7171951030e29d9170802b))))) (q (q (q (ReplayFast.packedGroup 6 0x7cc0208fd89e171dfc0e385e11e1615147979298a603071c2f08a2d0efe28ec37c8af29a9f415471d4cc1868e024a04ec09d14ba2a6453d8a6d2a3a3304313862f15222a7c6a786172a5a1b547808bc3274e4f826a7ca5d0bc21df461c8aa499830274a9342598772096243ac6270e6a367c53a47a1952a1b54551409daa3a21d43c0809d14b2178461c8a9a813b17843bf8781013a3cec530409d8efe17843d08a7f14fa1be46a7809c8f431cd43bf862706ae043466085e10f421a0498093eb8e6a367c554530186ae4c045c8c6f9172133062f08a710df21da44978c2927d51e865498cc107f21e8243ad51d0bc221d45348a770a8a47a64478f8090eb54742f083570efe21d453f86f90ed224b45e2918923d121d62f08b1710ea1dfc3c095292a26405a43ac77f0bc229c437c88750ed154c65f38ec6aa5f005c00d8019120554a62a29390aa3b071c5368a5d153229ec00a95290c4e18bc54f951d2a5b26c44b88aa507f218cc31885450eaa248449288971afe548c808952b95ce1fa49bd5529838e549e5368a5d14f6151454c9391154a1df455394171e5f1be479755259e0e5484576952381b6157aa90c6c9043e2cbaa8fcaa52a3b4cbc54852e78cf64b9aa8dc35328ad4c862e59320a31710648c55253878a494aa87c5470b6947b689b91eca4ff0e0c085810924fd3cf62a28f3c91ab196c46a51678bfe459a61dc4c118754c86990850aa4fb006c93e54fb8492465a8c5c06f23152fee1ab8bfaa66f18cc99b54cd803653321d8c095076149962b59264a4b7008492d54f3804245aa8b6c60722d91ef62a587bca81f0cfca07540b8cb6543a6b7cd6f23214efe0ee93bea3db0bfc8f653f78a8e31da8d4c51d23513ed61d48fb49fab098c7ea450b8b9615b2275c50b09d54c2629c9308913b142c44e514d8ad645329edc3e727b54f4e0e5940aa1430d14850513785fe44da9cccaed190e2afc99b8ae6a72342c46b3537b8a8a31dc30e86250bde07a29aec6d50ca94cde37e824b0cc54cce37d8abe9aa7189c88a47078e0e093c96841c78f02071a5c4c6f90c4e45cc36386c909361dac5c4892f125a37b481d8fcf1aa54cbe36a92d98ca63b3e9fb865482db1b540b686549cfb2b8454b4cad995a291a65ac5170dcd2f765388a9514fe2a747ed8bdc994b4b6454a4ae18d6645ca422ce7d14c5071e0e383b7196a21143bf83cd0786005499b94a12a2a2c9c1788207046d0e366848f32838f211465a80150e9a167c027838d0efe2b840e38343194939b63298e6d09113296211937a838f2b843bf936b1b92071c8bc8a96838f071c570c845196a1dfc1c683432942545462f935c838f1dfc4228cb5002a0e341a1874d0b3e013c0e38423868e08cc1c8c2a705460cf4135438d908a32d400a874d0b3e1dfc1c6936b1b92108c52f8a9b136a27b45378a3914164b8c5508bfb15c20e446e48b0f1a0624c44798fb7006a3e6c39882e30be232921c8c74d0b3e013c69892d1096608fc8c2859905460a941c88bf5024208a419e86bb132d2b8654d8aa10c5e297c4f689b512ea2934767839d1c5e24bc49686b70d7220c46818fa51b063e5c7398ae08847211465a8015071a1d342cf9391265e4cca1c6c845196a00543bf874d0b3e013ca508b27040e0e341aa9399132e11841528422871b031c0628bd107194cbe997933d07f224844918897106236bc76e80d906d23ce42b15391802a32d43bf8a5114d228ac53883f90df24e44a508b27040e240c1a794f2a72329ac9c887549b2b0acc64848458efe211454d8a6f14fa2aa495385451b3d211600a8cb5108a1dfc1a38d9514ee29fc7ec834314813f6637c899d13aa25745298c6715920fec1fe892f125a340c5e28d790ea229e435886cb211a19543d78a17046a3434121917d0c62008c057878c9b2b21141a18015196a211478593d3196a1dfc7ec8d949e171dfc5388a6306863c2a65cc55119713c2e5288a69147e2d2443ac92f0df221d26cac77f153a29847ed8a71149e365453889f1137225e454e92990bd617bc25e8f0a9b2b27c44dc8979020e53ec4508d94a9f72e2c5e2888f19b63d4c3188633019a2b9a422c77f108a4cae54d90ef95524a9ca898d16908b0054995877f076e1d341bc873921de298c52989d5133a28b404e8a7f1242246c4928bfb10622dec6bf80351f36401443e88450b4a04ac1d78f9713ae1892877c77f29f628cc51590ef147553ee3bf951d29f6546c9508c38aa3743bca8d4b918a8a2e42877c54521dd54769808a60aa37546c5284c0f9ace303c63c5301a6022a72a8dc3f914d229c42f686f91aa335443b4532ba6562a6c5378a7d0a8a1dfca8ccaa9254e367a995ccb5002a1dfc9958a5114a64f4c530532b8efe546453b8a41145a29fc37c932aaa3332d43bf80152a3229a49e98a9caa3332d43bf8015260254649e9c5450bda467c9e98c7aaa3328ac1fc86f929e54c06086826d1fb625e44dc8a711476359c49088971bda1fdc63c90110c6218cc57387a3009a4c02a86d50d0c493c2ea8b88bd124218943a889351dda07a43658f0aaa2f151444b8c291a061fdc66d85810c6218cc0588b110f12199c37e8abeaa1b1bf44eb5503845a2c9aa7bc233211a2c9ca46c6d9270951c632993f7a6be4e8e9ec88950d594ba60d581dea167081c32a4e178b82) (ReplayFast.packedGroup 6 0x25944d289dd15dd2ef63c080dd0696545417884f11cda39f45558351068a08dc32a934115f52aae28e86e88e97011c021859889e31e0427880dd013e54cc2f086050c120d4455544f18f020d2c06e835109e20d4c93e86050c122ef46ce844127d6006c3a59448977b03741a5878106a213c41a9927d0c1218141a28e6d00a24b4c6ce8427088244cc90c8dbd003641643498bbd049243f44864d9d81ba0d2c3c0835109e20d4c93e86090c0a103c736952d2a6e0b2404983f10a0216e46ce553780361d14a24552d8c0a0d141a984f106a23d0c9f5935f05922f0c6ce9093213d4b4e2cf8b4b25a63b7c9a0858d122d49f606e952d2a2939b61a280dd0f020f3415f834b2a6e178493e8e7d26d63edc74d868106a224bc2cf85871062013c1c8820f046239b4a9d83532a7939b6a4284411cd954f6a9e88c49cdb5214736833d09460a942078075063e05fc1f8553da2ee23daa9dca39149a282ca9cc39d1a2149f606e86090c0a17843c082bf06a254e4555d27d05920d4c7a3850115ca1abc35886ef15562a747ba8a9a955754ec7ba8a950c4e2aaaa9dca930c4e45caa9cc0dd06a20f343c0834b1d361a041a9859f09e2013c2078391046201d40bf93eb08820b241f853eb8c121814a429219197e12a487e93eaaa6f1e041a595331cfa03741e695150f023a6c34083510b3e013ca9b844108c209ac152553781ba0d4417883532a6a048c62885990b8e011c0bf84830bbe147432955358132025c0c2809108d20b3c28a8dfeaa671e041a8953301ba346c1a595151e024a241a98f46aa6703741a8878106960d4ca8a84f12a5b177c0bf85c718a2140402152eb8b1e164c49f92eaaa530f245a5552787a22d2aa64d4c91535547634083c708454c2e342874c9dcb171c77285c09cfb027c70a930f2a3a4c2c6e48e7ca64b18143049324aa4b1d8c28f91e2aa3314cc2e355019b5e20faa56c4f523c54f7e2e88af9179a35b2975c7bb0b8d46c62c7893f0b7d12c628d84b082b716340ad4d9d9ab254942e248fba95a4ee206ec77f11f6367453a8a7f14ee1e0406e4d9d91f61ce46ce809c96c32d843aa4ebf903e31da6cec78114fa29dc6ce917714f136763c08a7d14fe29dc37c835106a6008c2808ebf0d62427c7ba817f25d52f7654a93cd18f52c06a808a9291f71dfc47d8781013e36745ee8c83151a1b143a88921112e2c026cec8fb013e2a6c54992a719e123ee47d8739068a0272685c5ed1f6d304627f85c491f71dfc47d87810e7202746858c11057e29ac53885ed0f320d2c60b4d0b953a2a5c9db8a9a98231e0447d8c11154645dc5544c118a8a37242f68d9c91f71dfc39c809d069623ec534895913a20afc5158a1514e228fc60b86f9073631ec685892f086a10cc6838d03070a090c9ef866691f71ce404e878111f62a7454d92a11a2a0d4463d835321fa3afc5c8c61d0d6236ca47dc739013a0d441a98b9111f6140475f909f02fe171c2f08da497231ce404e83512a322e4439c809d09e20d4ca9386b11d7e304404a8093120e46c2a93c5ed1d3a228c32e8f7498231ce404e8ebf18212e4639c809d06a20d4c5c888fb0a023afc84f817f0b8e178494c552582fe427a5c8d5190d022e42a8cc5450f02546275fc5011ae63afc3535517aa2e428c9044d0b9a164bcaa8eca8d152645dc5474c258a8a3092a8bcf0f2602006204fc09f14d14e9e2808d5925124f649d38d1aa9f301c403786e89d6345ec47d44f18dae13e49ec8bc31ab24e9c27885c7030e3ac2a7bc65900821952a56c5bb07e152967878eb726021a4aa50c01b1b611dd63ba86aea8bb1da455453b5897e4ed2761c4bd1d854fae32986b11c114f860f3861ea7872fbc5c595249e1f0d4c787530186a2428e04b860d29763f6628084689e1f1c6416494a51e1714043574f0185e22d0a76dcfdb15523b6c7214c3b81ba29d258bd3c3149921d608593de813f5174538409d813e02745538a7b153229b42a294171b3d027604f809d146e29ec58b8a5d10ea1df454c8c3b0c5e2a7c3198631154a29b42a289b113d225c46d285e10bde0054a7b8a21049215ec768883b11420e242c0834712e227a452e842913de02bca5088fc9da32e2c5e2916119d115ee2f785eb0af60424a8b8ae712423d4a61dcb1714da297443a877d154a151454c89b113d225c444787f5114222ec46b88931236157c0648e9d0eaa3bb449a86cb07e62bb49378a2116aa10f46864b178686292a43aca990efa2a443138a6d1da22a9204fc09d038e178404f87350f022c5c43a8a6914ee2a6c3bf8a9d18762e2c5e290a319d21d44546848b0d625424a6e4c3b925a0d0c9bb4875813a027c3c081c70bc21dfc43a93eb14f921d604e809f0efe071c75f86170c5e1cd42f08875187629fc53c86f91eea1ac47808bc3295a2ae435484f9112a304261dc1c70bc2367c94c4875838e178443a94f8962f071c2f08a33145a3694515409f838e178404f8a6914ee28cc2a2877f153a0d0c7879376813f071c2f09301013e2c5c529409f86861e043bf81c70bc23c2c53e8a6f12ea27b45549513149a15143b48c3b125e30a4681809f0afa042c08484bf158a198a785c77f038e3afc3c086170bc23c2c4ea8a7f12ba26745318a4101ba1be46338f751d8e29d41fd83fd0d621b2c35a892f190e29e43fb8f6d295a)) (q (ReplayFast.packedGroup 6 0x19ec1a98ebd0a023094175866916570bc45a186a692cf03ecaa2834b03ba3d441a8834503a2076c30484f112ce0d4c75e850105d6468c24186570ca63d0c84f9137079a424c23886a11655468e3c0867529e612241e684a31d36103c2ef85a508e206bc145815892cf03ecaa286091ea21e041a281d103b602642f091a30966133424382eb05e22d0c35386ef2a7e259a8d1d5451ea20d44a5d8c258a02122495b82ea92cf0144a2b951b14de29f44b38c25079e468aa9fc2bf28ae546c5498c271b85546e3b4892f125a30a45e28d412a7d515e55491db15293d461a884f101f655140ee878103a2182404b8f510cfe19eca2b8cd9255e0bb41674f5181f6551430484f12a361e0404c85e12a9212cc24382eb05e22aacaa792f916463e2c45194f50de63d42aa2d55109e25514aa983ed0031554e27880fb2aa21e04aa9867b2a8a55542108cbf0dde53347045555aa8a19fca2f834b04c9554eaa5953d0c3613242c38fa8aaa31e041a884f12aa219ec371804101f6546c00f8ac70036554c913861aaaa7110499184890b7a13d46ff555186a213c407d954b06a652da969ca4125a615f2aa5c5390a7a19c21c7c51b071d551638a82c90d5e140462e54b78c36489ca9e5367863a0c643394323863e0c8c3395365873629225dbca7f1476293c5db8a0ca57f3eac54a4edb930e14044c14d77830e35dc5834b2395462a543148eda87db13fc3898b2281f70d4407d92bf07d94bee2638488a57f0d4c95f80949aef52dc6bb43ed81f60fb422192fa87db03ec27884430882378c9b284f10cf61e0407d9545030a061c1f6936723223c04572554589e219ec3c085c70a020d4c04893678e9655126f1d53d01be0b1433942d1808a011c33a423b8b7e17040c2953d090e011a07dc4f106a603ec11d80990996163c2cc859f05a108ee1a8823a99a3370c547423b89e21e0407d83530476334468d955d2aae1702668c35309e2556c780919106a21d2a11dc3530cf60d44aab92270b823344aa440fb89e21e041a9823b01f6378caaa835126cd515ea2b930ea6cf13c4a278d1b158f131c5634de381360bc433d953326ce2aac32a8653040614641678de2a6cf1c4c1a88f2b098e261a07dc3512a9613c43c0835304760bc4555954f25f2513ca9a801b068a03ec33f930f1f1653d49b38750a8df380453140fba5f25524259930f11463e2ca7a8cb3124237dc11e955101f6461c24d946eaaa30f3412d833d053d553e33d86532a92120ca8d554b847613c43c08353179e33447808b952a95334633d954f213e05fc84986a30b8d08ee2788b0704765544aa9944f19a216fa558ca7915622a82a2bcf8b29ea4be41f9840b0eaa4d9e48d80fb16f6126c5318cb114d5334604d85372a6e14cc668867f26cd228e4518a6a84772c1c27885bf0b820614aaf93650476515a451ca7911462a8211dc781228e121caa495470cf608ec3719458aabf17040c28781160e13c48c88351008a011c33a867b2a895576178944f244e122428a85df21264c8c167555b86a62f3c5ca9559803600643a5555786960d449139368aaab2bd447d8f00aaa7026c04c86bb0b7d5546583919106a20252aa7c353179e2e54aa6c01b0032011c911554b80365512aa4c6750ce20c9c39255478cfe096c33a5223a4464f8aaa2c4cd27c61c54a979209197e42e4a5555438de629aa47dc5cf23c62be42e88acf058623ea8f9c62923e555066448b190dba1d8aa9fca6714ea2a549518480aa7b19d463a8670aa6f14dc2998670aa6719cc29d8674aa5b13340228674aa1313d428f547f8dde48e273cce790ed9259e53e8a6f152628e45118a0b0a8a259aa16c0211e854f06161909f0d594e9e82186530a2e01d2969d42d148130ee61d8a76a087195c17e8652962f293c58b8a46979f2f3c7a3c35306a202425e7c09701323f624cbc3d11d3513c63bf80dc838f0264584930116cd037627880dd038e17843c0947e81bb1e0406e84f1132e0d1c1a48f46932f03743c08bcf09e2071c2f08997171328cc8218a3a932f027c4cb89772992359c731499795362aa45498d1f1711037606e8bcf09e2071c30486050bc2265c9d383c3068e0d2496993412a12427c326841906ee06bc9ba8501012654da969c0dd09e2071c2f08781179e265c9d393c106920d1c1e186050e9a161c96980930a02245c5e184a30ca247c41bb914d26e94b4e30292d2a7830f0c5a59341278254229d3d3271a2a50424cbc78109e2071c2f080dd079a3a6c340859f009e54744cb833d054a0a9c11f831f064e083c35486b1274e54b4a9983f9147640047ba553394b2298437c8f74aa5b1d4c490891b10622deca088a71141a28eca24c0d906d14e9e54d8aa91472293450595131a3e0e7448649978c12181422d94850032005c4cb4bcf8f0213c45e7834f069a3d1e7a38501274e3c0425793eb80e201bc3764bcf876e037427881c70c1218141a1834f069a51249f59341179e024c2238501122e1634a9653eba89203741a6834f0f020d0c1db84f1038e18143a68f430b124d7c5e186d727d6111ca96c397063e545619386aea89303741a6834f0f020edc27881c70c0a3a6c3408589137e4b4e3938ac127d549f6a298750977b2a6c5118a4d04924a5a278c4f10f022ef42f0947e9cfb167c2c74e6d92da26b44f28aee9b3b) (ReplayFast.packedGroup 6 0x1c4449e88e300261dfc55b84cd130e007c2808edb0b8a01c476a4ab7a8da54f24c3c4cd0906261c285431b8efa4d6c18d8b1d0026559ca8c85bf0b8e17348e080c71bb6410c04c84a5263a4dfc55b916f0ce95466a9b8e110ca653e49d3535b8efe4d6c2e595190dde55bc97c8c96aa334d6c2e591c106362c740098676a1030264ab246778ef2109c3bf9567089e117423086772a6e4202990ca9119562a92840c6e30b8e37ec0b2801d06920b4c180820f26424a2c794cd9126792ade55b809086372c74009877f210219f4ab495710b9a47042e485cb05aa559c4af86ef0e360c6c0da9519068655b43588659041e3ca454f86b515493ca639d890b1222244c5e28bf31b5e35fc99e897513da26d453e8aa1144628e430e88b107520d9c1b185eb0e620674794556d992a1cecab65519a38254643588659297208ac70b80c706a9546637785cb2ada1bbc64b495faace1de4225895f22de0c6c6ed95190cf155c68409569163a004c3bf85bf0b82031ca5894a30ae615b43bc866b2ad602442d38b1902ae48aaab5c021040e539c28b8658aad3192c02054c18b7e026c04b8e112945257e04c81d508b23b942e38021090e257a840c77f26b6172c97c90810dde325cab750818efe2c749ad85cb2ace004c84092f90b92470416a85cd0d1209b43bc844f06361484a60873b136227a453d8a9f154a55bc2f786f720ff1d4443e8923104636bc83f54c1a5f2242c4888c95178a36bc3a889ed136a29f455085ef0dee5302ab3c44d20bd4d6e58e85bf18da1dfc0098ba70efa4d6c3779545a9621de29add2f9192a1cec5528a5d146e0fe43dc4b1d8efe178458e93f526b654962e59080a7eb182c3068ebd2ad21294aa2535b963a183430580132a8a54f4a5d848329292c763bf85e1163a172c68c8db3953e2a9430e86b51b65420697c8d192acd2c7658e877111c541763598c96963b1c74305860d1d7a004c3bf905d2102133458e93e2a103129458c85732102121c9ba505d802641743bf860b0d121b8c9e38041099a121ca4a5321a6b62a9282ec71d0c16183475e80130efe4c844c393c721021a2458c88ad163b030406393f49633007c2528ba706a9261e9848483090e4dd485b4013930e004a471c60b0c1a10823cdc49915dd11ae563801a802711ac3bf8b1d184a238c1a8867d06a6004c8e085c90b9637e438d879b162b0d141a884a5003611540c2829b1bfe0bcc32c4013868a0d4c6128dc50b7e17042b9856d162a2c640c2817f07d603d400d85050842055c0a98073002611c2471cb1d08d6238c0208c6d19c21b8a471c46b0efe1a2458e8c2520ba238c2e58df90dde1c6cab78d771dca061475e956a91c71dfc58e8c250b7e170458384e1030a50fc6fc86ef0e363af447188f6a87f0d44456505d963a30943bf801f158e11a400d84f508aa061497a8345081e0cfcab84b1d88d61dfc305860d1d7a417433e834b06a60d1458e8e1d2ac2108477e88ad11ee1bbca1f8cbe963b41741a283530efe0d2c235867d0c1a182c75e852f0bc21c742298093163a12942b9856d0b4e055c0778153257a0cec11b86590d625494ab3ce7115490cee206833b08e1549635895250b7a13d458d8dfeaa4b0d1495d89111b5e12242e2866d07de0caca56c32d0e654af65e68763295a549282ec60b08d61dfc344905d263a010489293c72ac141763bf85e120ba460668c8e1ca0bb1dfc306860b1d7a114c58e905d0126061c9fa91810ad941763bf8453163a11ac344871d0a5e4f1c24385c502fe1df4371851f081e0cf495e8074963b47042e485b920b911ae2359465163a4f6aa32c4a506a251929edcc25131e31b4ab34b1d88d6182c306931d2a7911ae9ed834b2ae611aa471d4ab209632fc4718b1caae70d4432990432352451ca32c35305a111ae3be834527b61dfc2228df90e3635dc37792f9184a11ac2e0818506a2006c825946520b111ae22293db0efe37e438d8d77184a47042e4840d08d606146ff8ee50b8e0bb424394f32ae3375c2d392349baf07b46eb556fa5f255b67048aa488d70d4400d846aaad7510c65f53db86a24f6cab4c60d0c161dfc82186572a8a54f4a5c82372ac22c94a96c25b24914f6e3be952d088a0d4497c877f174e183430585730ada169c0ab815301ca4f6c70e95610cee41643779465a8ca423a9edc09329764d9c2e293db08e154b6222860b06a247042e485b91bfe0d4c15d95612a593f6668c8a9e930f1c441a88f0f06a655744c395611fb15516305860d2a89559e4b38468aacb1de40ea8ee50b8e558e2438670aac3182c306801aaabf37dc5f050a3a1463c3c82c955d8c161c5ca3d50a38132428aaadcd651de50ce615e8339065551de0728570955f16848ad80f1079251dc2d083c9155e01043a6507992422f1461490791de5555e63686aea7eb4fd42b948d591aa28caaaac6e30081554e43084bd0e6a326aaa8cda12117422c3954861897a09241d0810710c232f289ac7152269553e38981ceaa8b1334a9e553f964e3d0c11b80730951546e37990b914f152eea9b84872a790e3e278838f008139f62648e7d1a71515e358865325f1468e38a86ae8313171c2df81a703113d463bf80fa9d7b008400c84cd0e3a3ba2570c62915c13096229905e92cf1c6c263867081f703ecaa28f5106a213c43c0860912ce))) (q (q (ReplayFast.packedGroup 6 0x1bbc25e891112121b945878b970bd64ed43338b111c9d259e2f7887c92bf055c38c844d1cb524e60b3815711c71c64a6d45bd8b96538c8c8898f094e4e849ae41678efe39840098a9902ae38747878a5d0c0e29ec25e83030efa2a944f489b112e217842de84d51872122c51b8ba7238216dc0b38e708b7b21e443b8c45178a2e5c37288bf1ea6160c37d89390c45071e77691b50f5e1b14436849e82cf1ac477b415780261dfc0ab8a9f15321df48bb8aa482af059c00981572382172c2de81c71f4600542b2904311ab4be439d890b12222f146d78751153644845504677867e384a0e3c77f02ae172c2de85c9238217340b38013088a103472d8353038e1bbc33b88b706a21d2c2528ca920862f24343873b0462242c6b8930c8cef2a8439d905d1222244c5498daf1afe0d44398872b0c4a1d2c19686b103c212948d384708b7b19dc0ab85cb0b7a004c0b3801523824c1c63e86b125f21aee11a86548cef055c2e580130b7a2b749838d91270116f61a2877f0026055c8e085cb088a0d4c1a5840d07aa25ac2de930711aa1aec82184a50ced1aee1cf873f122635fc4848ad912161a1c19f86bb22ea539431283cb1d091aee1cf873f122231144f089131afe24245cb8b0f12162f146bc8a97135a29e43e994d68b7b4be439d890b12222f145878751168d115e54b8cb3151908ee115865482af055c00981670b7e24fc2e0823b236216642ce81d31b521eec29b94ce8477055c0b385c102ca16fc009877f0efa115c2de848b24ca31b49cf8513299e15bc93c85a704764e341e0805127a6056211dcadd047625aa2dec01302ce16fc2e081570efa115ca518b672a89115e58381850d7619da19dcbcd00ea1d8c17d865482af004c0b385bf127e170404d80971c22055c8d885990b3a1eec1a594a282af059c2df809b1c22025ca5181670b7e026c708877f174e004c3be85c11aee11342b9856d20da055c0a9833b228e19da15dc0f106ed059e3bf8607002617840b385cb1a324eba11dc5bd118a238c39d86f1122229e46228daa82cf181c0b3823b057649a4252801326821df4063845691c7231439d92e1121624444848bc5109e2c3c5cb8e9307ba0dfc53c48c5952e28cc54d839f27e116f697083f911a914be51983f91535115e76a85bd29f242ca15dc23b02ce15cc9ba860b0576008428285171b6d0aee0b385730c0e1dfc2b685a701ca03bc918823b26ea1df400993af0b7a14bc9d38b190d0e115c12c423b82ce181c00982bb04763e1c252917b0cef0d442dec8f70046231496f88fe847715cc303877f0ada169c072801306a208ec2978e1c84770d44303877f0026182c2698453047514be306860b0c0e55843498cc3241108ee2b9856d0b4e039411d80928577059c297860700261dfc1a882bb09163e1c252917b11ee008c64c88c4857715cc2b685a701de039495e943e82cf17843bf95250576183430380130efe059c24592690b7a385433b45bd818e4434a708ed482cf0aec3bf80130c0e2e9c3be92f927261cec56e890b12222f145878167168d0aee3bf85e12a4a1dfc00985bd0ee20aea2dec60d0c16181c9df845325fa38743499209002e330a15dc77f0026385430382bb091616f433bd2f90cee1cec485891117de2c3c95545bd857649a40bf8f8722f6122c3bf80130c0e50fc8f083ef2ac2128435886e705f20cac11f85bd0cef29ec54f8ad3153116f670a873b121624445f78b0f0c862a345758a8e85771dfc00986070c1a182c2f082bb1c3a55843499209002e006439d84bd11ee242437886e485771dfc30380130c16134c62e823b891216f427a8dff0576447403a4013802608ec33b860711c62adc73b8acd0b8252c40ea95691bc5238e11d80130c0e39dc58e86778e22181c612947b1612108211dc23b0026181c33b871b0e3a238c4af91c10b96259ca8c904317ea15942c94967802608ec33b871b0e3a238c303895f0b961dfc8e086ef2ad219a48b685990b76489470b82350cb21ac4ab6495f8b7e17049cf956b018e528c913941491c7181c1a88353068a489c3a58599094a11a427a801b023255cc9cb867d162919de11d80130c0e396c6b786770b9a17244af95670cfa492412b844f241a19c233bce5b0c0e16fc2e094c12962075421095692a6d0c6e0c18ee4847708ec2e5877f11c508ee18d823b0026181c2df85c118da528c89d81d3175a164c26480470b3a539c0398347272d0c6e11d80130636181c72d90811d7a259c4c794b129c619dc8e04ebd8c0e4204ab384208477004c18d86070efe30941a593db1ade1bbc38d8d77047647042e485cb2ade3af422a818506a2103c6ff922705da166433a80fd039a08fc23883990e7e242456c8385149a3b266c98a489d7b1c6c2358b25244508ee1a8823a9adf181c6fc431b8efe0c6c2e588e3a5f2238c00986072ace396ca67844f0842132c49ec5990b1e16742a048e38dde55b218dc0130c0e16fc2e08c6d0636238c3349415262d238e30395448637181c2e085bf184a2c1c0c286bb0e96006438d8df880270c6c471893d156e0c6c009893d1cee35bc3888acd29621334ab48670927b0c6c38880130c16183449e93f51d9213349f1956922b1238e18d801311c639dc58ecd6f131e39dca588ab78e2239dc8e094d32ace261e227842091c7182c3068ebd0636) (ReplayFast.packedGroup 6 0x29ec6bc8bc5131d2c5639d890b178a2c543178d7915352c562a2888e956f004c535877d156d268e53c8d9113452c463be85e11cc236ca56eca6b156f364c53749e18e7652f448449a39af229f24c7c6f10a8a18bc6e584bf098227a44b888a111ae3e845758b110696292a4b5c9c314e916f62de85c692bf2de497a49398d8a379248ccd35181123f604c84ff1bf523d654d8a3321aa2962459d3d7200e27da43dcaa11dae2a6a372c26b053d16f629984871dc913465b384d08a5f19641078b9c838f28e48808a4c82cf1ad449188e51dad055e2978a5880472a843148a9280271dfc011887b14ba004c0b3801502ae071c2de86e50b9a47042e5909f0476410c5528655094a083c11a823111fa28dc510834f17c60e6c52546e5a32216fc2e084f902f6060c03a909f047623f22dec1c7036a1dfc0118013153221ec52e89e9136225c40ab868b1522189c2de91c10b960b5455286c5157a4c843a88e090932246c49286fb0dfa21346bf8abf102e2bb4312901907fa064c1ef45bd80261dfc0118a991522189c0e3809902ce055c8c885bf11b6263c53d8ba7097a28dc2de86ef0d3e2b4495486c511ae23745528bf310fe42dc3b184d501920fcc7b345bd82ce1704268c1d50ef1071e0ab81c7159a1c5ca6991c0838f055c268877f0046004c54c904b12be29ec26984bd1232071c2e691c1213e4f2a0e3c01302ce21ec00a81570efe008c8258719158216f45528a5d0b82528c6f0848b038e1ac426a8a371bde46d2268c87b1166026c37284d09167004c3bf802315322a44313887b02ce00544f4897102ae412c38c895f14f612f42de8aa5299e1b145258abd15a239c43a8848f0df617bc4908e431a061544a54487b8046055c3bf8f0f2aba1ee6980904a838f378484f817d198105b652b92a914a5047611a8f928047059c0ab80131272008c08e801502da3e8c1a3859d0f721cec4888b0f038e1b9404c88db068647042b2826b0ffa1bbc821873b12162f143aa8099122231146d7804f0ab222cc1fe875105aa3ef46e086cb12ca280c3d7940f10da487c50d47fd889e396a372c15702ce004c3728bc8838f055c0b38013002a0d1c0e38fa30b3a013c3fe809911b60d0c8e08565149a09aca62940f2086396c5118a930dde343a3fec15702ce004c00a8347038e1b9465f47b982ae059c0098015068e071c7d18a9b0f72026446d91c10aca37048218a8c8f73055c00986930dcb2b345e885cd1bb5071e2e594f10b7905b6011877f02ce04740098015127213440b681c7068606d437287b90ffa122ca5c86568ffb1cec4888c4527da1cec4888c4513c2242456c8daf12162f143fe8fcf167a3d4c26a84bd097621f437e84290e56448c358908c8ffb36ac52947b98e76244462289e10e76244c6bf8911161e31146d7890b178a1ee47e78b3d1ea61ff453a86c50e56526437d887c8ffb3f3c25e861d1b8217ac522887d0dfa093c33347b98e7624445878daf12162fbc1ab899514a634646ef8a57147a12f42f5873329322cbc6048d9705be1ff47fe46e580261cec4888daf12162f140b3893900460474268816d038e06d400a8a5914ee24d477686e5298e2304377908d0e561cc46218a1d0d9612e419989d28dcb370454641c7802a482434984bd0e76242c4888bc5188a135424594a323821d4482194cc82db1dfc0ab816700460474009801502da134449c8a9b197e25d44f689b514fa06d425e873b1222244c6228b0f156e35fca1b84dd0dde1bec37e848b299e365c43e8ba7149a1e9c8e094d90c4a0b5454986271fd632f464381e7009905b62e5816d2322263c5d3411d868a008e49c816702ae004c01180150efa071c7d1859d10f61bbc38b8bc90dca1cec4858911178a2fcc6d78b0f023a1ee246dd1910b82133c0e98b70823b055c38b86ef0026059c00a88b31346230408e48b38e561ac408e8dde8f7306d451c897513da26d452f8a0b0756214439586b100d62a4c08ec6530caa226c2528207023a0242035c2e30e62189c0358f8f0cc20c1c64384bb10f91b9652c8a9b0a5e1b943dc81210d621b145d68a8d1136194a43dc1c70026008c0b38fa30b3a013c3be80151272055ca678e5b089e118422f8bc90e762b345e884ff121624442e6856510f645b45e28c4529a20074259826b054a49044d18e32838f008c3be801302ce005449c876509a2236c37788f512d61cec4888ab70e7624446228b0f12162f140da86ef002a15642d58add0e76244462289e10e76242c5e28935122635fc4888b0f188a36bc5f98eed167a1cac7a986c50d9622cc57687eb038e36bc39586b11886195425e84bb041e28b43018b370c460eac0f441c794ea28c425e93b5038e135256ec6ef14a612f495484d522c2295a55bcb0f14fa12f49548c43152525ae009815702ce24e4011877d09a2236c47a86ef09a6005452c8a9b0a5e1b943dc86c5151a0d3448c924291eb1bbc00a8693197e4824a5984bd0e761ee44888c432999236e01184d10efa004c0b380151272533c39d890b178a531c8938cbf20b244cca5991b522021ac47a494cc89a3059c0ab8013159a13fc0c485c909a2150c47a46e59466296454d852f148e44041cf88db041e1ac436286551519008e49c816702ae004c5e7835306a255748518693003652841cf8df91792224401188650e7e)) (q (ReplayFast.packedGroup 6 0x2a4422b8a371b46288470486f70dea46ac3998abf0c4a0cd40cc8aec88af225c2a295231bc903463be8069154a2a7c53d801314da15144d889710d6a35e44908925112e35fc1a28a372a46404455b8e9c80d31df4068806908ae1cec4858bc5260e0d0c99e4457869601a63be89a301a2181c03480150efa004c22b475b97020d1c135445799821d6c6f084568eb7278454d40698efa268c009877d01a233043f383450e761514485890912262e2c5e28b971afe304c66d8d791a1e4d5c417894b0ea236dc75380d314920e7c36580691f5a1eba22bc54525f21cec866890b122224245f78b8b178a2e5c66d8d7908ae1d6c6618a49151e06743d6949917c212741728e6c8fcf2a845bb8a9a81a31f9c1a580d106863ca26f2c89720222ade7d286372a551f9e06887e71b2629e23f3c77d156e03446f28f291d0a1f9c764860700260e8c6c98e25143d1f9e2a28dc10cb61cfc67e890b1212244c0148b8b178a3b4456c8b971afe33a46bc87510eaa19f46db8ea71492296c36586cd07fa287c7ec8aed00c217ac24691d50fce49c48134e859b82364c5474e258cfa368c846951929f2146c7124e3394820e7c5164de581a2181c3be8df90e36181c2228353004a004c7198b7980362de2068cab70efa29f40688de51c570d0c51c4de58a8a2a844da89751d7a38ac1d583a9141637945114e2b9d0a4752068c0130efa181c55b8a7d0a8a3a4c1a28a4d14be3af455080251daa1bbc38d8cbf298a06d406883a3144619f46d1908d29f2146c2ef93c481a315144da897513da1cfc8ea8cfd1216244448489130c6a18dc5c5884f1b5e2b645cb8d7f19d2122c6d18a231b22373c76b90a5032a03440cc83dd0f1238ac9384ed78f5e321c3c68ce50212416a76aca4d14fa15143bc8427089e117c23185a30e762cec484848b15b2368c51180510746458c5818a0a9d7b008c88a4e93949a151455089b512ea28e41cf873f12121fd4742c6350c6e393e39f890b171625cc4898d7f1f7254aa719c1850b820bc41a895349c3b004c56e4e17a4b23832709c2ef059d330e2608cc29c0b05fc5e64df5849e47226f7c6f71e493796559825d1b9648bc5924dcb84ba49226dbc03f00763f2c4ce4d918d720cd43964ce590fa2b9c08490f0998717ac2404c99807e00ec4a1899c88a7114c52d4c5d84ae54ca577c49b1899238e24b8aee90eb126c54840258026009462e84f0804b181c012877d089a417c3bc87192685071e2598dc2804b181c47186070136071c43a877d1346025cab394db19ca31d4012923b069e32641a680929933004c30588c58b52163a012c013038e1df43039567184a21d44d194db063a026c04b8c750dde005464c88c50e76242c4888b8b178a36bc5878fbd198602bc0128b71096643b4333866118263d4c01e863129bd330e3be86070136071cab3809729b61bbc39d8dfb1c22181c00a94571929231654d8d0f148e23146e08921151a2f945c0873f0746287264cca6f14d61cec35a8c94984b511c52f498f9b8628c24b3ca511b86295a229c9c314ad071e1a5877d0c0e114c00988751e1e259c4d18e5b063a026c04b8c750dde30944c7873b121624444848b8b178a36bc5878ad91f7a071c550834514924d5c475ce73154226b44b6839f20223264318882f0ea2252c4754c9992da198433184b316e203f47ec83830a522c560e49318838f1cec4888b0f12162f141a98d791a624b34259834516e2163c091814d0796052c14e8471041e0fcc0e3498fa59e28fc15f802f1429259e303877d184a3c3c6db48758606004c2d585750efa317443a8a99013a3c3c5528a9f13d226c42ba898f252635e435a85eb0bde248c3ca88e51116227476b48758026181c3be8c5d1986259c64c80151b962c5438c94d51bc215142ba830313da25d44da8a4d0e7624245cb87ad10ea17ac55f94bd0c6218cc3c4810920652c5600986070efa317466189670606536c3778b150aea1cec485891117162f146d79175285e296c49a90711b9e3bb46c84b15962a2a826f0ced118912786550862f13c1372e54d8ed112164aca6dbcd0f12422f949594d7198e628124b3ca6f14a226644e8895906061cec4858bc51ea634642f58966993332642a28c5d0c0e330c009877d06061cec485890917162f145cb8bd71ee635c438c94d51b66370452b89dd148a3d4c68c87ad0bd621f26d9c5750e7624244858bc529922a4c31394bc9ae31cec48585451c2a223a64cc01318ba1df4537860711c63262661c77d18ba3c3c66183030e76242c5c58bc51ae22a843a8875520e21b2c36690a51b2317bc2f58e6c9ae31cec4858bc516ee343ea6e8a9a99871df47878c5d0026330664c8a6e8f5b17bc3d64c9994d629a4a3a873a98bb181cab34b118c523812306c6a923061d749b0460b890e37ea303c0130c0e182c3068b112a5e558490480170032011c62e84f1193252ac3be90b9197d326633d953c98bb2c442f0918096f3005c00c944296231dfc5884b67807637d25a3c67f22692c6653e873b12162f141a1918890eb27b454d8975149a1cec2a2890b1212223c5cb8633090221d47d04b1196223c3c30380131632398404e4b1d868628aa58ccb110efa398455285e11f023c3c30387190c162f143a886b10d524f2c18f917d099a43fa588c77f1621263e54f8aa514da) (q (ReplayFast.packedGroup 6 0x2b3447e817d0ee904563be860700d2092c21080c3116e005443d916d09f613cc2c78b710e46396c230845f0eb6053408a920f068e235411482a691ab4b3495d8de9121522de034860710f62dc407e84210efa1c8c12580c31cb6109c012925f068e498494092bb121624246f48ad928d2293243dc4210efa1c8c30380690496030c72d846108c6117c04c8025096614cc26595070eb637ec2e38bf5003a4b1c135815900a22e0439d890b12222f146f48b0f21da343a391c60700d2092c21080c30efa004c39184ff16562b32391c06908421df497c872322da138446a873b1216238445b887a91ab092c03484210c0e030c391916d09f613cc3de445188a229ba3dec58f16e2004c2d481150cf2483c33882570d111c8e3be824b00d2132c46a44218026092c0348607084247e429d8b7121ae163a210c24b0c0e1f9c21080690496181c3be84451cb6004c830853715ba0d1439d890b178a343c5b880fd0b8e059494089150f7a242456c8911161e36bc5c586ef0a423ef439192831af223aa391c975149a43b49f29469162a3462210c24b00d214ec6b7424b8c0e01a4125802505ee1df498084210e4620f641e875a91b7122c2b1483da602004c08c8b7111b650e4267472380d2092c3be8607004a0bdc98084210e461d6e00985a91f451c8e980801302322dc446d84cf0af70bc422bcb4322f911566e18a8c8843181c012806904960bdc2278e76849701a4303802505ee0f5c72d872300d2482c03486070026009417b824b175a0fb6642858e8497092c3038069004a0bdc1eb877d1c3a396c37784b30992498c77292810306489c0f98c2507da292449d8aa087db364c4f68975136a29341cf873b12162444484908f17e636bc6228ad90d6e1ae47cb873109aa1374746848d0f1609e457443d783b207542de8b7085ef005caac424b80d200943038d770496396c3be80d18e4601a430380251aee092c72d801301a2061477285c100420bc4a9a424b88aa4bf400d874a81a336a45928b7080d3181c009806901a2092c04e8e770e220bdc27f94d30d5e083488f42f780d203443038013049602740128420849701a41258eb70896092c0348607004a034475b84270efa0f5c00a846105ee29f45298a7714823acc49d8dc1142e28b43ad8a7485ef181c03480d10efa092c38b80251d6e118422f83d7002a109c27f801307da534c17b86af0d6222544bf911f053e0d1c77e873f11ea195c485890909162e2c56c8ce929690fb603480d10efa092c1eb87171d6e117c23083ed09fe1cec4858bc5195e1d42228cdc114cd0fb63038015004a1c5c75b842709fe2a6c5268eb31446534c357889512fe0a7a1ebc60700d2034412584ff0e2e39dca6986af223e007447e424b80261df40688069004a181c12583d707da112c3bc86ef1632114400a84570e76244425e8c4288a329bc528873b12162f146b38b1c87af01a412580130efa0344012860708420054228857b12ba27544ce8a7d14a629dc520893b145a1cec485890917162f1456c87550ea23d4c3588653211a19542458a172246083c2ae824907ae1cd43e18f6c8af7004c03480d10efa092c2bd8607004a10842288421002a37822bdc607004a10840098451197e5314303801508ae1cec4848b9719862b644888b0f149a25d44f687790dde4ed42bd8eb324fe288c1cf8a39211a523495c457b8e7624445878909172e0dfc52644579bc22a6a228c95913a226645318a6f14a228fca978a69036a1cec485891112122f145878ad9172e3d4c22886fb1079114673993b519723394573824f085204241c4424b8efa03440348013004a181c22883ed08961de437784570e76242c5e289111b5e2c3ca64857b1932244c6bf8909172e2e2c5eb845919862c0467489351d4e359c3aa875107f653342878aed190e06d455f824b068628c2125c6272392092ca28457b94de3a5c53344518efa114422bca7d1b8229d2228c45100261df401280d10e76242c5e294c9122635fc4848b9715b224445878b8b08ae32645eb8cc308b2261c8898ce90eaa24d40da8ea70ea20fec2878aed157e37045229071087a4cdc938824f276a15ec1c4498780261df46d948fb8dfa37d222cca5f1b82295a22bc025002625644e8899914c629bc5288a3f2a5e29a453381b50c4e1cec48589111212244c5e2888f161e2e5c6bf893508ae19942bb8d1888af15442a7824f049a2b1465c89ef0bd6425c3f48f7088a301a40128607084339dc38889868413082413243ed9cee1c4422c842081a301a40128607002603441f688fb0f710fb61f6904b08aa115a068c069004a181c009877d08a20344a8b88fb8e2e13fc56585c705e205fc93d807488a30de42288eb7179e52823f3c7171bf1034622280d08eeb49ec2ef40d18c0e0d4c0348bcf0026009406894a51d6e1de4a979133003600643778865006e1cec4888b0f276a39cc850839f1c9d0fb638b83ec88af23ecaa043ed89fe2b2c644875d05861aaa068ce770e22115421084ff07da534c3ba406980260094303877d00d229b453d8a9f154a034404e8a5d0cb64a4c6bc848b124237dc22b94cf0e36412c1a18a37181e28241da834d245619ac1c3825d1b423d0c5484457954a29ec54f8d791242225c66d89251afe248c6d78c290d6a15144f489b112e2292c3d68e9d0c52) (ReplayFast.packedGroup 6 0x2f2479ac5e320e12f2665f904b0e76244c6bf92091c7e2f221bfc90915b209241d18911161e0e045cb837e98032e2c7d948c3997e300482540d18036006400b88c3197e034487b8782918732fc825801b0032005c82c8f350e760e7c484890116f6230a79acf3501a2486465f904b0e7e24245bd82f78ed217842f682f69187034490c801b0032005c46194029e6b034490c8019002e006c87e42f785ee4822461c42721210cbe2a3832e81a332fc825873b1216244c6bf8f350d2603440098f1d111e153446192089e6b24245cb80131e3a43ac90489131afe230e71f82f681a3006400d8017008e029c87f867501a219f431488c29927324c3334edfa15217dc79a4d9f8a9a17dc6cf4cbf8efe486465f92090bda006400d801721fa345a65fcedf0e8a006400d80172222240c85084f11e3a151c3c08cbf1c1e52ac8cf877f243243f48e350a1802e553276fc01b002e006476f509784920e6c0839553114e0e1284ac06f0586460a391c54f0e45424600d8019002e1db460185e10e964822840c56d0b6e1222820d2151e1540ce2c785950c121502813c5710a32387a803cea112922a222c6c58d03b654f27fed54b2a7a076c2ca4c238d72308a7f5c0d70abd393e1a183470a82489c72749e18f0227827edca651fa3126c7e88a889fb33cac8b486749f972acc264867d069e0d341684fad819203c47d3c55f14e1142e1dd8e9a833f2a2c0cf92650a153e8e2528573226e1962758cb751d613e4e4ec801313e1002e00580b32a1e40a429284ec9ee317b42f18a4f0026290a475c349068e0d1476f84a511d640727b3c59b227215bc6fa889b0a5618242c74f29949e02ac787ca47149e1be48e34db39b663b0a4f0c5a113c22abc925915b0a32177277bcee10c313b9684490bc9db701bc2ee4ed785620f6a76acaa90bce2a22764cded1f213af625991b8987b17b461e4e519fb6004c5b8ce5116e2298a75bceab14e53a8624d8a929ca32dc472847578eda24bc4968c29178a15f43ab8a7c9d2f146403a489b9bea226c04c852a9d272aa4a8987688977092425d86fb0ccd3a160cb91d69cb7179c5214e4f83b6163a091c5950b1e076c0914e259bd214aa70ec5e7150537d62cd9041165137a604c81db113641ca091c52b024615bc00f85d3095502f62b89235017a007c59494290b29339e48b8ce71ff537962d094769a031b1c8e24b3188422a546fb8a71112e27c44dc89791bca3ebc59886c70d921cd4a918d010ac1379644b8df713e226e44bc8217043e379432187352a4615847838d009bcb225c4f889b912f2378636392ca9ac72a745278249073627c44dc87511c1224846839091149e358c54e4db390ee2e5c8754d7d86a650fa6bbc5590b42425462c4d6f896e12ec5614d0f8f022aa2110cb2f0e5a247c16f826f044133a631b888e99cb4afc9ea4af194c2294c51e8a2915e227ea661c487198354dc2824c9992fe5452644c1db0c2932165388fdb0ac12c466238a9514fe3f6c5888aa2988729b45488a7b282e47cc54f4c3b854a0a8c19f823c858b3014559844905892e06485892d170130965bb8a6c97ef004c3c146158c2a004c30d4391845e0e425ebc60f0b1d2f3e54c8aeb153d2eb61e580ed02862caa036c01300d92e06a10873b154d2dde2af8b718a8e15145394b2ba3e2530c03a4b2584b60cf41524b1d850e19d258cc73b15492c5604d8097067a0a9406f8470960347c4928807495d330ec53f4add803e04a2566c3ab1af92b2e4f78a0d0ab20d0c8fa8a4f094a46b44d78a8b0b3631642a68ef9020e187455bcd650afd27be697805113c303cc1e485a1237a058a4ddca7f1df236924d1c5bf05d652da4c3c547151525ee1e6898b09e124ee0fa830705be2fda49cc20d13761aa428b86ae922b004c52a48fd947a46d451348f7841654cc33987150d3e0bac00c48f58a9a25ea3b9ca5d072628da3b8c7710ee6077a021c58f0b2a183c30880c5008636a438c89ba91d7427c32c8235045a454428a807491ab172c2f38a54916f3a848be487b802601b4ab4913909e11ff673085e10ffa2a7a41ec0130c0a161caa447fd80262a9c3f3cd1519c51ef67ed87ad14fd1ee61a294208eeb275c3adc1bb03720e0a391c635111d1c6e359872a8c0f108498144f39c0229e2266c04909bd117e5519423153d1086538849b15290fb643a8a6c87af29bc33d92f900463e9c549424b8e3253520b3c67d211904564fd89db1451034600d8017003223da061c6291c8501a624384cc804b382453740138efe01a430380130efa030c012811501a2092c825816707ad092e009871708bd059e012811520960fb40b384b3022a1df455280690ffa1bbc12543ed822a0344012904b02ce030c3be80690c0e20f2125ca9912722a420b3c0c3022a01a43038e77099653b2061c1150efa2a940688069153e0fb48b684e101862a640b38d788187092c03480d107da181c0618e5b004a112c21092d724bd10863038069049603441f6916d09e6030c27d87bc87db01a412581150efa132c9a143d787da2dc2125c0690c0e009408a904b07ae396c3778a9f0efa45e455240d1822a009430380d10fce1ee2068c77d022a181c6fc80d10e364d0a068c6071bf2009406841158842181c034824b0186396c2258607049601a421080c30efa004c08a845f97a2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e9e44b8b410ac629b25c0c1dd1c3522b689a8acf08360efc1bb94cb068a0d2487b9227086e19d40f582871b51022e3ae877d0f02106c04a83bf01162b3c89a88ad06ee532c1a18345069243dc21b81eb036607540bd84711df236f414386e70ce61bbc6a148ad812a1e040459135159e1df43ae83bf0346039c0d48347068a0d0c1b990f7024e52043098ef91b7a1b9c21b81df084e311a21bc017297642b2045c4370efa1e0404a83bf0d62022c6d18233068a0d0c1a486eb115a4c74aa448ad813254dcaa584c71bf619c477c8dbd0dde013c153832d0dce39fca1046e7941a293c53f8a71074a041c6dc408b9c72022c37344378efa146c28b86db086e4bec3754437812a1b7c36d85170efa1d7421b46eb868e0d24a27443786861e041df804f164a005c1a282eb1df22dc46de8b41170224bc447845f0c523392049ca8106de2a12048c09101250b464978b4882473be47388aa8812b0efc1a38349012a0b4467e8123086e129428d86eb160203c41b98e88886f048c04a8cfd1b461b8a091c09519fa0d241a382d1077e1e040918da31c7222b43738b0105fa03c421b48ad8a2e14744564437989e1b9a091c3bf094a146c71c86e716020bf40788e88812b0d0c1a283bf0cfe19f404a848b0a363f845d384371c722c0493280f10ad21df40918ef91b7a1cec63ac90b12122fbc5bd9421260510de21b8c74974f19f428d84ab0dc645544d38c750cd603c4027940e812b19fc1a483471cf601cc28b851d0ae603c41b9804f115a19b424492b90127025404980168cdb19f437183bf0cda19a414e833d225d22b61a48347115a12249138ba69cf719f433f834906860d141a383bf23e239ec3718e390dce22b4580833f01e2013ca07866d09121df477585070ffa4d4c5d394250b813bae04c936f03e211c273dd1f10cfe0d241a383bf18ea03cc0788acf00ea013c19f940f04b619b4022848909fa005c3c1844f1cee3bac2384dbd954e28245438a4b14ba29ec2fb854d1cf63b1a67ecc7506e60d1c0798acf01e203ac1df82d11d1233f46de4f9f809e0a9a794c69f0ce13a2628d8dbd80ea313e0278c4e99fb44d40398517225e1224337804f054531d667e913518ea46646d8c3bf232a4e343764c7599fa0efc8ca86d5159e018c716837729960d141a488ad112a15cc24195570cea1c4c1438c7503d636a60d981d508e133f61df919519fa36a46d8877d159e018c716834306ee06cc1a2829508e2075422d4cfd8cfa0efc8ca871504b633f48ca86db1c5a19e47f085729b5319f46d480170e2636c403194cb068a0d2445684fd1dc536c633e83bf232a33f65a18cfd0dd936a61df919503d62b3c5808b4319fb146c2b94cdd88424a5260fc17b0b892f462fb8a88834f2f4427f86050b7e069c3898af5121e2b3c5a1434185da0d025e4c02100e6146c8a84b7998da16fc17586151f3e146caa74b53a6ea41a42e249418dde5032481c20304c924062a38e4291ff429c5a990a88f9b085c0048fed06c606743e648c392fe1aba347c68f0b5d22be00988af0d521a9c88f807321c122be00986d70db2438488f86ae91234704a4a4865807600f41c2899090bf1da418a876c8e9719fc03f471f89e23ca45214693949e446c520443f8a3615b221bc0f3159d0ec62b6856f0a361c7a17bcd2114ed034630e80a7983e3882023cbcd0c9a4ef200dc50b2a3900667448a66802f006400d8017008e23fc068877d2431011e01b86930036034490c80170032011c05390ff197e2de482540d1997e412c39d890916f6034417b424786ce0d8c0ce82e91281034637780170036006401b8693008e4f8a01bcbc9243203446de8cbf2096006c00c80170e76242456c8037115e337487c83a30492019a01bccbf20962f2490c873b12122dec8488cbf20962f2490c8d45048e006400d80170e96240c65f904b01a236f45e492190e76242456c8911161e219401b8767048652841d182492142343431883850f1a02c467e42478032006c00b874b120632fc82580d11b7a2f2490c873b12122dec4888b0f112200dc6d480a70762416466e83d5118636c43b481c9086e091c219866312021cd421f8d47225110de42f8d97086e09246104db1997e412c5e492190e7624245bd80190036005c1d88cdd1186224401b870b0e1a365c21a8db099bb41640688dbd0036006400b90a2876332fc825873b12122dec4888b0f11862f2490c80d11b7a006c00c8017112200dc21383b12266092421984351842365a461cbc92432006c00c8017112200dc461876d16ba1c342f98d968e9732fc82580d11b7a2f2490c873b12222c3c4848b7b214a092461083a30e962b64485801b0032005c4488865006e223c759895b0c6618c42198cdd1b2e42cc3c64c2198421c2c2948666a16748240688dbd197e412c39d801b002e00644848ad904920e8c1c280471b5203fc629912899bb256c84e8cdd1b2d429600d8017003224040688dbd179248641a190591b62428e5fd88aea1431cd468687671d651d2e39a8cbf209603446de8bc924321cec4848b7b12222c3c00d8019002e2244432874b241233742a8854f214218042bb9432a1432f2465f904b1a8a48627d9c34302191d2e65f904b1792486400c801b002e1d2c2f08d449e3b01cc11b4b6d8daa2db25e4c0131e3a196c65f904b0e76) (ReplayFast.packedGroup 6 0xe745064e85879a3a6c2cd8e7f9df2187273dc357152a0f34727c3511e860d4c25280909c8b51947a14e1baa6619d4796931d2859382e37d872a9bf71e242498aec8e6f1cdc1c04dbd8d5214dc3564db98e263a3a6d8c6a90d5e145c28145818a661aba2bec57d0b02178c7554da98b420f24078815e99fb132caa5907299bb29c465ac5a1218532a627889ba84435484364822098eb15743588e0a81af3d441ea83cd0f0231d43408345169625344e28a2f147227dc2a385e70c3a22f445d8897178a157c8d587510eaa035c8eb4c758f023d441ea8ca918ea18742a388bd1176225c5e2888d200e38845a291ab0ea21d542d889dd1d0932a63b285e71fb6038a63acfdb150103460688a8c989f1be488d46118c22005a621c7b70c3930962f38f74975b03a40484ba78be63c7a583d191160e02425c2ce9315352cae538905714c92c768ce87508e1b1c34217876a918f3fd43a847578c623d6201bc44f089a00da337c1cd0365097e00b825f058e1c54195458d8b2a16342c7466d8caa194c11a84a700e912c650686f3140d102e958801684730bf411c4291aa9654f212dc711118643fa07bc09b0e263f7a06fc0df0cfe0d1c0738161068a03da0b0c51721c23ca207bc0df068e0efc33f874d012a03dc28d83490122122426485a48247179ca9840f781be0d1c073877f011602541df8db1019219fc3a68b470d620d24771837301ee1bbc03786ed1b46122c02785a5054e15d419681230ac63e6444c41558ea22aa2091ca6518b2415c3db872e81cf19fc3bf8b470116025407d8349012210dc28082eb0a3a48146d840e3952a179c54040df8116025435880df213e01141f991f1226e102c28b80e30cfe549c3bf8343095e2dc477c80e70dde19c425981230eae347c3a98921123637b46148b7b12ce3b1c96940e79df20094073815515263cf454441559df21d4c6a88921112e3372073ca7f1aa229f2071c04523e2145c2059137012a022c06f909f0d6212bc1f980e301ce1cec4858bc50ea62a24750917e81cf2a9454385471655038e536901514dd011607380e3008a0d1c048404581ce0dcc0224151859211aa022c045098e121c26480e70116037c84f8095077e1ac40b086ef0e221c54334866f002e0a8c14f8155067e2e145a182eb1df22dc40a88f750521058602280e702c219cc24384c70042022c1df83450d5e243c771860d0cda0cf44634161808a121c010825b068a3b8a022c0e701c6025404580df213e12c40b087130cf2095c72a804482c3022c58e86710cf219fc12d8161002e113c3c14b1d812a022c06f909f09621a7c38a801709124ae20ecc2951639039e1df837701ce07b40ec8b5716231c4c22dc715002d076607381ed077e022c06f8b010a2e46540ec809b0e2644ba0ecd4cb002e2c445a387831cee18541a4922681cf0efc04580df1602145c1bb909f232a2d0c04a84b10d62116c19e8295050e0a4c33986752a6605640b186ef0e221a841a180172826162c0ec81d307e2048c77c80e70ed2310468f445b8692116a5abc671051219e2595ce0f15212c4630691a3002d116e1df84712996116a306d11f0642117e221801688b702442138345095e122488f92270d5e1bbc38880e685232a9c538828d88422cea0a8caa51a862aa2073c1231df21da491c8025125e225c80340df80e201bc20c80ed24de1bb2045c3bf0836022c06f8acf0dba07bc076837729960d0c1a2834901221df43ae81b301ce11c48a981d508b6063c28091a281cf0cf414a8293086e074c0ac40df877e022c3c0841b012a1df43ae80df232a0ddc93794cb068632d471c84b106921bac24480e7244e0a642d18b572939037e3ae877d01161e0404a80ed01c60d1c1a180df179a12c4073c15301220d140a884b3090e310c257873b1df2039a0a9d22702a319c4654954881bf025404580ed179a12c4071834701221d743be83bf0f02037c0a892270912145c5958bad02a616520a8c08b012a03b45e684b10efa1e04071834701220d0c1a281510132026c2358ef908be039c39d8aa715220fb47d8415186e6025420d878101160efc3be875d01da2f341a380df02c20a3400b833d08e2054414e428d8836022c04a8781077e1df43ae80ed179a0d1c06f8161068a0d0c04b81ed0e4a530c33c860d09663be45d38c4282c3096c1468dd7002d037e0718091068603b41df8427068a44fc9b78c250b462c4433c829102c2037a588c4b3090e310c2578ef91621309691386791702037a5d3c0e70e752bf633995330e4922b650683a5149d039e4848c7516f65084210408b8f0202542d4808b0692393c1a38e4481170d0c3be8781012a022c20d83bf115a039c77c837705120d146de86e70e7624245bd8b970ed21db499c86ef085a19e425992d281cf032407348ad81161d743be8781083602541df88ad06ee54142e094810ff922b633e82fd044e0a24306c75d115a16fc65a85010d461a7c30690f6915b185c3fe945f0692005c048850105d5039e0738a09149629ec6128a8715fa23d2073cb711df21b9c39d890b12122e2c5bd876d068a157c8f5408b8efa022c073834706860d2437592272a920264aa58d3881cf2b3c3ae88ad0352039c06491350f02106c04a83bf0d620d1c1a290f7244e10dc33886ef0d3e12242458b8108e20cb45d388f30e59)) (q (ReplayFast.packedGroup 6 0x2b1e5698aa29563166c5f648a395261e040098aa91562228c9534ab1a636357c7db48a38f022a6c0098aa92636178483984b31ab63032375c5e1096641ca305c0190f0219fc0c1831b009e182c1e38f610dc62c9437588a3054d25ae81c864891470d2411791c10026024489988a30ae6120c2df947916ad228e8e080f30ad201d456380ad2a111bae009833f08ce470457e828706ee1bac8998b528c1700640c1831b009e166c33f83cd0b16097433f80190636166c0c1804f079a162c11f87810026182c153820f11462a8c5068a3b152a2aa45278d77073a461c61f83849147166c009878125f2228c558859b12d61bcc5918e5f14e925ae2cd8a0714f229244b585ed20f21d42591c6f32116461a451d2f915422a4c01192a71999182e00c831b0b3619fc0c1804f079a162c12b823f065a0cfc009878125f2182c2cd8ab1114625ae2cd896b073a281c946902c95633ffc72f8a2c914747042cd878125f225ac4518a07205a17b4a30496b94924a3452048a391460e041c2842d020e4e3c53c835328c202442f09146914742fc41f460b941a28ec5278d770e660e74a8083848b1712d461d40c38cfe0eec06145059a120e1219ecf7114810c6e1e6898a847b0c6c2e38bf12469060e2d080fb87a2262a012c59f0232439a00cc02509e22254278867f00261e0407d801904ba12d40c1834f2a6652dc11e4019a61e3e2ca7a92f9003218a4535951b156108f633f825d069e19d43058f2c8033006474e91628307025c04c8725261e3e2ca7a92f9180a552425988a30c521d447218921258237dc4b5916882a719fc1dd834d009e030e80f8c6105ea08f2012cc5d09e219fc1e680251af6030c7cf801f003a054c00980fb0f0208f4039806f05e2141425740c3804a0f3462e801d02a613c433f87810c0a132c8c29369009e0a9ca53823c804b0f3419e846f08c231740a984f10cfe004c07d8781069e030c4c5883d004a552400b858b0306077a012c0130f024c3c8ac8f8b25f213c407d84cb0ce21bbc99e9239004a24842168df708a5030e59180c31a36008c5058cf31499346e68d92a48637007c04c831a98bb004c2788c5d1af6008433f9227227e551c33a825d21ad35ee3c0801309e24be40a9867f01f635ec259930f0b4a3e2c45191611a37346c0614d7ba5f219d4338825d0dde2c8c0618ab11a36008c80b8a6e9a374be4a7a86292426346c1fc8e9d1459346e4fd8a2925823afa62ec091002613c433f8c5d04ae19cc392831d009e35ea0a9c4f10cfe45040a9883d0b49054e00984f106921bac01091410cfe1e0468d81530b4944ce00984f5226545b63148caa99e74a9c67940c3a5f245b45518a951ca2030c554516da2da50844968bc5258a008c5058a4d19e74e2c6798a7ca2db4a9c2f68a4114f2294c3798c66a19b0d1c866516394ea51cc53c5159a2c6292200cc01922b229428b4c01922b125ae2a2896aa2c72914a398a3ea2c30eec4c5515994e228fcaa18e2ea2a70bac30a5133a266558c660513f899219c2899c5370e4a539c04b94ba95a72b4c54e4d658c46359467551299552383c54a5127a2ee2a1288ec10d264e3f6c52a48e38666238c7c8511394e22a2c1978a0ca0b331dc2ae90591405444603f89faa21b34f43aa50fd8e2e1c6400b4ec18b1e16540ed8ec10c3214d435350f983f6324240fd3f70a8e207a87bc6812a4e013ca8e50f1940a31dc51950d7a1ae1c9404c8d38a1af491ca3c50cd86860d24913916a9ecb24b443c8b5d1ec9430e27391de827f1f6409f4737885a1cda85ec5e714c942ce541854714d142b650c8547142942962958570a14729042a68a42a00729fc2a68a8a994b47ac5384115947a04545284987a00628c2444cca514e117f64c38a708a4b149415a881d111202242fe84ea993f327c4795091894a19625a0cefd141e2d048518a230efa043484850a39242359c848c34b142541a61ae8560a0b3126c4fe504b80de1b546358e8f868e3a3a803c3c527793fd61d08fe49e0728b478185ed002628ea453c107074233ac4538f329a0b34146864f9989663e626d2c1071dbd06262f18da481cf0f0c3bf80fb2a52013c7ef823302ce368c59280e7164e2fe49af947903121c927f6ced51e753f7e01095029fb7179c79d4f998dde3caa7acc34706920242794c5e719c53c7e37086ba9dd703f476f4eab8a7a1852749cd5d19c53a3e1a2834922a2121404848958cfe549a298c5d70a3e02b404d8531112a1aaa5dbcec91179257e1a980908aef0ee491444b580423cb209ac9251afe248c6d78be5141a31cc553804f06ae12d41cc839d149e04d433f8c6104ba0d341968c3b2492156e3778730826b30a46f68a0d153a12f426e84d5026a122c2c185e10ab512d65f28a0d18e62a9c6f68d07106229841fc835713e226e44bc8b3706ca412410780c90ae6122c26f84d5026e12d425c84bd0c462a742bb901f0fee293c5db81f924e90956530909f0dae1b641ab86b10b8246442df895f02ca05f434f86a309fe005c91e8091084e09549934e8995522a2c742c7511a7a43623d0ca6113d629842ac850b149e1e843298655094e12941078231045201d404880e90ade17545548be319ba3a223d0c50b149e298431d868b0d621e8484f8aa907f246d44908925106235fc74285cd0ade032407783651d13) (ReplayFast.packedGroup 6 0x3d8430b91c10026427c33d88c311ee0d540be80e925ea15bc93b88490c3503de36a81330db23a747b086170026427c35880f71ab616740ab834f04be4ca4719873b121624245e28b7b169223f21a7caa725223d7a12fc73f21aa242451d8a2d27a2289a0abca5d14c23aa452940f7802604cc36c8e9d1ec2185c35880f725aa3bc46a440f78db204cc8e0809d0dae1b548aa88f70db23a740998f612382027484f80f7012205f407492f50ade169c984913b2a7904ce04e86d51d3a1ac41a7815702662a9452e8a3714da28241fc80d9181e266c53d83a7073a28847e58a4a8267004c36a8e9d02664b8c35886d500263a740ab809d0cf604cc0bd88cb14a228a44fd875101b2248444b825f0ac5232e00981330219097e1a68f4482f74b8c12f817b021a28f212fca6114e228345128a3b074e03641c9417b821a4c447b88a290ea203644908175912e20c42b18f392a7104ce35886d51d3a004c04e81570db219ec461909f03222d1c65f817b0636169492d8609270a171c2e08b2701224dfc34f81ab041e031486881df047e109c0998a6f14722934505953b073a2ee2099c751124220c40ba813314e22834a9c8a3a82671d444928d7f123621344918daf1242341c1c08389007604cc4fb8c6713f504ce099862482eb28f451389f9147e0fe4a24415782ae0d3c0098e9d25aa055c04e86d51d3a1b6433d81751186378c65f832326ce468c12f85012a7d230e27f8713118654ca0bac013004a4c9c97193a90bda4c447688f8082af0d3c04e80130daa3a7436c86b1119605d45548aa514de03d492d92a7168e03dc65f81571a3e07fa424d09f02f6307c2e0869f26123caa07bc4ff01ed05d636b86d90daa4554136812b00263a742d5909f03221ac43a88921124a225c4188d7f132626e45538a6114e203d453f92952022122c30e865726f618942f785eb041e1fa43f689d7166e1f7c42483af02ea10a491e49938d623a743a889251afe246c42689231b5e04ac84f8191132626c452e8c678c3a18942f985f113ae1c04217872f060a4d624c9c6b10ea204ac07a89251afe246c5bd8e9d213e064430e8e010c4a17cc2f8899d14a63e6c4eb48cb947228dc07a87511e0625da1a7c0130daa232a0abcab3096609747e58a7d187a109c2bb41359552347c526839f0e7e24245bd8ad90ed60e04377823f2491027600986d51196004c36a8e9d0db2427c09a815709e202745528aa714ba2a6451b86f907f235448e78c670bc2109c525834f270a48ec105809082af004c6ad85a10b3a2a9c54c8c8314f504d609a815684ab347c9d6415780261b5474e86d909e22a945538a5d15324b5451b86f907f235448e78c670bc2109c525938527f504d600986d51d3a1b6484f86b123823d8412a8783026a166c9928992826b004c09a8a5915362a740ab92a11cf210b45238617869a0d3c04841358026185c9938a61155229fc51d91b5026a248230bc0131f9a405a12ac6d91d3a3d848e080130daa427c04d8783099e3d9c30b932b0db23a747b0909f238217040be8091069a059400986b104aa296454e8a33148e10b491e42558db23a747b0909f2382004c35890171f9a095451d501794c2320c5294f678b3649dc7b3834d27293f3637c8d5f0ed22b242f085c1132605f419e834d01213e7e0be80909ee344444fb4f618a0212944484f5f954a28dc5538a5d149610b41fc8e788f431e8451d4e9d9d7e3a747a84ebf80261b543c14e9da13e05fc36c91c11cfb1714714c50112bf0d444af425b921e096a6f2d26124bd32f61d1891112120dfc5878ad9172e53ec65e810b0e6a427480788051b2d36a633e808b211935ee04a81669ab703bc2e6856e9a9b0fcca414aad80a2278455641299b520f242d08d4d039a379492581289a37046c6fa4d0b8b421d32666cc6d199933ce02089a7224933364d391250d4d331e2ee85150a3a1a9c9428ec098bb189c1cd8f5e987f087466343538b3e0f3c3a68bbb0f022d4c012835306a23ea49138e7d0b2a1ddc8409323008241043714bf1804213247ec4b538b3e2ad4591c34f16450e566f195332a960e549034b35883211c2591c34d244d08ae0ee8de281eb167c4cb84f1004a228c0d38b47002d006e3c0801326d613c43a695690f02004c74d801b01ea0d2c00a92e70bc24c9405e8447247608fca29933d252d03d66e484f12ad215b48e082d50ae203244d7878101ea27944b68aa1152e287c5248a3519060e6c1248a7916c2243470480bd080210d421986cb025639b43c985f10fde07a45ff40f59b92032427891c12ad21e047e6862f16462d4c587820f120e0bec17a822b1262342c7db876b0bc2109c00a835307e24abc07a80910b76050c2448b29096628b419e8b35142d2d4e0098dc92ad213c43c08b23161e340c49888f31f6e1dac2f08427002a0d4c20680f50cb20be49578143165238a494e4b239b9213c43c0936d138e12cc59186b524f92c8e2f085ed20e6306200dc4f10e9a55a42b691c1003608d46e48343068a196400a86b10bc2357ca10401b8e9a13c4557804f0f02004c5518aa9153a38a44798d0315a6006c51293130686293a569c6851147182c00c80130f024be44518751124636bc5698aa322422a72569d2f91b921caa375ce690dd6271a451c78125f2228a563cae925f24a7456385ed24f9))) (q (q (ReplayFast.packedGroup 6 0x398c77ac78114bd3b5e8758a529d7f1e0452f8d2f1cc53aee10b8d5921093ac62e592c29cf72dec7184e798d6213c43c08a5f1bbe1ad433d8a5b28e253da287c72b0e66464c185887c88ef1b2410d8fae810b13dc8a8400b92aa151c2af8755033a15743a8850f139a0ba464388830fbe16bc23b8d790a8e16c42d7800b02e602142764dfb8d6618a46694df98bc217b47ae8a529bc717cc6dbce490c3d35ce2f98e349ac7034c1b34d598e6a3df2403c80704a5351e7fc86450c86085c6fd466da13e19b20e1c1c303924d3a3afd1b51fe64d6234dc51b0dd11a6634c869b0dee1bd43af4c67812a4232620c78d0f12365c9388ed6983f076c90a4c0f8d6a1bcc7044bb99a3a4e62110c05f0441010e0098042826b15d409a4437804210da5ccc0131d612e160099496966f004c9444b3580263562268c1d709a1096e388825a95a72b4c03641879ae6257a075c7110d4d0246075809082ef05dc04841818302024208fc11f01210386070809081cb039404840f9830e0242063c0c7012103060608090818b031404840bf817e0242057c0af0121007e00f80f8831b007c0c6418b803e062a0c7c01f031d049e00f8126803b00740c549ef96a6268e1a18fcb02a5264e5ac8a22927b151c24b8b3a8fa71f4c4c986d503122a6c358893d192a2c6249ec6d50dde544c4d185e11cea112c6fc844f127a037436b90e1115e26ee10686ae934741c458c49938daa06245528a9b01ba1ac439d8911121236bc5bd89291326109c3958e611ce9264e36a8aa50e76244c6bf89111b5e242c4468b8b14de03742eb8a890a8e427c36b86b1134607840f7861f141617844c98a2313761caa4d1c6d501ba2a242a38aa50abe032484f86d70d62268c6a389931472288c8f881b302ca1cac36a80dd151226ec2f0902893772a9473a844b1d6629324d1c9b503221ac430e872b0a5a17a4a86499b877e2cd24c9cd470abe28e447ec0c927191f4e36a8189154a037454487d30e7629f42a68909172e4d8a453c09b012e185412541898d621b5406e813301d206223e9ca890bc629f20c4c77f11fa062453740e98266229c34080e901ba1b54a9387d3132521264248a8a8c9b1934506499394722a245378a0b27ee224c5bd877f12533b545c247d3914e1ac406e80e902661dfc34095270ea224844918925112e36bc6bf8b2b0fa628ec54593f714191f4e326884919da03643e94133914e1a0455880dd0daa1ac43bf813311fb3be473848f795162a0c465cc8314e51e8673d87a0918728bc03f8a54914f427c3bf815705ee03a41db834b114e166c4d7864b0e99229e086901726590bde0ab86d50efe03a417b834b25c50bde1a480dd01d21ac417b8a2f0fa74004612465d8696295217bc3490d620bdc53486f91c110bde028834902ae03743bf909f0d621d444908923112e36bc17b80d919da212217bc751124a35fc4918daf0c9a0bdc424464d86aa187217bc921112e06441de82f703de058c0648cec85ef24946bf891b16f62484614859f25e63be46db8769062a0bdc81f90050fa6275a1a4c1570daa03743bf80e90d622aa451d8a8b0c9a29c432e87511242225c67680d9141a167c1a4465d95162aa451d8a9d0ea2248449288971afe26ec30e93f70bc23d5c506464d8daa037484f86b10cba192c4d785590c9919762ac86d501ba1ac41db874d0c9b3a2462c461b94323f9c54141578cba1dfc36a80e902ae2aa451c8a9b149a288ca89861a82af1dfc36a865d01ba03a4358810d02ae1932424c13b1505055e0ab92390ea24004490891b1a0e2dec3b68e5b07362bfc70e464d8c9a2aa238fd11d265919763bf86d501d21ac432e932728821d44491891b1b5e2deca0887670e5519763bf80e901ba1b54358865d15522a6c54495130e3d19761ea865d0c991c7e2f3907c8cbb1d4470489250ece3c6a326ca3b1ac6289230dc39b1fc90d3e70c8b2684bf3bd42c7418995362a240c48a7c82fb0314093413598e232b2074c77f01d104be490865d125103a61a286d501ba427c36b86b101d203cc56583c323e24e341a1837713de19444d7859b1df204d4620941081d30d0c36a80dd01d22aa452f8a9b149a1be456489331daa3c6a074c6d723e20f0c1a180dd0d6203a4340864d06ee03243a889251732097c3a88921025e055e50e861b1e7504be38f8d03112e1d4448d8b7b282242f42af873502ad03a68f883c30e9a1d44490891b16f60d3c074941121ee167c72d817d01920ddc10783550c3604bc70e461b8bce2862097c249025d0d562f38a00869f225c8f883c30bfa2a745278a710abe03249c68377144a083c124812f141a54a41a4cef9253104be683880d07420a04097838484bf17f47d3417d8ea2246c5bd89211a06225ca0890bd1cb6157c39a90ad02af42cc37c8d0c826b2aa454d8a231416347c52695131fe904ce5548a7d1536367c54440f79552297c5268a7d1446229c50540e99df22dc40749411233e3292074cc4125e5037636c80131d3a027475f80e901ee0372074cebf013a3a7400986d9213e03a433d80f70692230c06f83c317760d1c04883430a024e144d185a500a23aec30d81d1035e056207bcf611eb103a67ac8501270a1324a4293232345027600986d51d3a1b6404e81331ec2185c07480f7154a4b8c09a8a3881d3027409986d91d3a) (ReplayFast.packedGroup 6 0x19ec5f8483d87f2276a0bdd1790026167c278867b107a1e04a8c8f5100162fc48bd8fd528ae410c55586e90ea2170c28489211246246c492816526d237b46d78b7b109a35fc259817b1fbe4f2490683031d8a45fc8c0cc4b149145fe21687fb1c7640145ea83fb07fa39b28bdc4f10cf645e45f8883d0f02546462f85bea2f3004c2788fcb071d3f5633d865284c3166c7a8800b0e9e09841a1938084c3166c7a88260976f0d0c51d445788ae27f450a8bb71655193671188bc88af151c2ae88991716311445d864d20ae3e44512438f86963ecc00542618b3609841c7861705e2377c22b42618b3613c41c782610e2a3f348c88616871f166c278838f0c2e132448b42618ce644fc33882610b0e53bc7ea5175a3223d628b4cf59219a1404264838f09112bce1dd825d164a2bcc57e49cf8de6273a638cad718e145662cd867b017934d66bc8d351a61455687b8570a24344841bb51538e561ccc16f830b0f15451e49189251b5e35fc395873305be0c2c19b861d104617bc28745fb8dfe17ec7a5513b820e12cc899d1651fc544867d18f5886eb439c1ba8bcd223b03cc888c57321ef12947ac4375a22243dc1ba51118ae643de2538010a1cf17547168bcd046a43768488f58a1af1b2432250d58bca187285fc0730dbe023a85cc10d21673d4400550ada3b2322c9ca507d8a564d442558570a0f32aa454a8a9d0842189c55e5071835a0fc2179c2f307e1410637e9332a073120c7a1502d94020364532501fa1ba002a80bcd5d22353fd640b88249fe7178483945f98a9a17e4082857e9fcf093c1c046119fce242a307c60f0c213f9e2a6888e9fcb14e429985be9f9b182430280169a1334245a44fa7821a002a7b8c601235d3d9e0098aa89e8b111c22480169deb1cfc5be8bb0803b3bd40e9801c9deb506c0e9818a9d7f321c680821f0c913ab624d8735231a087410b8f6d0f46158c26f80d9009939e633e806c9bf328a40058a5d27fe28f25e3cbc5105d1fae39d8bc7105d1e6e1cf895a8e171c2c5b741d9873e02362008c8080170234528879b0fd619ec3bf8a6103b228f43c08a5f1bf21dfc530808d14a2179c0054df994aa377c6078a5a9bbf037430b88b70ca907660ec808d14a21fac33d879b9bbe295a0ecc79b03b24e3c529808d14a21e043bf8a5f14c23fdc4508bc51da252fa0ecc1d914ae02345288ddf8f02474c52f41d99dea1fac0468ddf0efe29846fc86710dde0764073816714aa0d3e3588c2483b31fac6fc8675047e19c43778ddf079a1dfc530879b13f60de40468a51145203641ce890d16c2109c1f9834f041e0764a9c84711d5a20d26fcc7eb1bbe1e6c4fd808d14a21324593820f046628a41ce9539065e20c452a89211cf21d426efc7eb0f3602344fd837912aa27345098bf10096377c1ab8fdf1fb212cc26e8879188a2f1445f8f170eaa1d4431281e723ad377e3f5808d164e083c3cd89fb1426012c5288a292a7e54e410188330cea31147ce4af19da222ea3cdcef50f36295c1e7808d14a22d2c85c8a528f37023452883cf0efe2d2c5308a531da222ec700408d8f021e6c7a287eb1bbe19ec6fc83cd0efe2efc5308a5315e238046e588b90dde02326fcc7eb1bbe19ec3cd89fb1e8a284c6fc804b076e1dfc5df8a6114a6386c7008261117a3d0c6f6848b09bd37e66ef8a5f29fe1e6c4fd8a1300961fac33d8f4515e2166c5f88cfd0b1a12cc26e8879188a2f1445f87510c3a1ac42f086551652081c0624ddf8f363d143f58ddf079a19fc4c5877f0b362984027858b04ba2bc26efc79b13f63d145148a13074e1dfc75f479b8fd616843cd83bd17761dfc3c08a6114be37e44bb94be8f371fac0c18a131e8a28a451e839b0b4225544e689950efe0f3c53087811776297c52b93311bbe3824a5f8bdf0dfe1c04490891b07fe10046fb8d0716f63e244ad879a9e8b1fac1a18f4503062ab27a2c3c30fd627ec1a18a3d1e8a284c33f91410b36294c3bf8a611c0217b445e88b918522dec7798e8318f53d164fd877f068628f41d0826d0fd629843c08ebf0cf62efc1a3916b14a612cc70085ed2ab53afe530804b0fd6196c4e6899514be377ca5f8e09124224945e287010fb235fc935861d1cc738043b38f6497fb309c7c84bcb8b424762579c61723221404aa5915295e3294c2f68af30eca1fac37786710ce612cc11f8af08bff17fc5e5400b8c3a22f445d8897178a22340054915841e54e23f5ca591d7e398c52c8f7114262ff41db87eb13f63d9c48a859b0efe298437c8f45040229527b3cbfd076e3d9a6d9c11f1be92ff67d389fb1ee2284c52c8bfd0b36245652990171b6624525fece631f9a0f0c52c877f14c2405c5df8f4514aa179c82b8bfd28213f3652c8f71142628f4514877f1f4e27ec1cd8249202e166c05e848b1bea3e4407e919710ed3e9e3f58e629ee30f3473186811ecf2efc529877f0aea405c52c4f618bc239a2731c77f1cc629627afc0fd1e251fae52c87eb1d7f294427894ff14aa1be42f38769125e24b444b8bc5111a1e040058a5e8fd70f3c0958a5912aa27343bf85a11d7e29845098051202e1be43c08b4b13c2297c5148f4514aa179c704876917fe354436586cd125e07840cd8aed1a0e34dc3f58a3d03d20e6c3ad4f458036005443d80e90b6e3ce69d194f69d7f29643bf8ebe9cc7)) (q (ReplayFast.packedGroup 6 0x4f43ee84b30f422a7412484db1027289402586030692137432c8881041e204a26dc7a10fba136c44d8e1e8f4304f431d859b1776180c1e187a089b704f43ee84b3144a4534252848b0b362834025895f0f02136c0058aa910f22f146b3915514751f762cd8a0d144a41cc2ca85e103b614ac2b8848b17f904f62cd88a9027a41cc2ca81db0a56409a09ec8a9144a2a545068a4f0742012c259813d2272174c5548df11a8104f6259859b141a122c28c84db1c3e220462280c90fba22fc09e48a991522fe62cd90730b2a076c83e48a9944a283452783a10b36012c25984dd10ee22046228b330fba22fc69f84c9095615c4064813d827a03f471f85928f4328ec54a867b0f422eea430ca4f14fe22a439a8860915329fc52784bd0492326c45488430dc52d3e35486ad0a6e140a4f2d0170e61180e30189231b5e2a8c06b87811c4e2aa245ac3c71d35041608281011585180e55187810c051f5e2ae87b989163f52301cd79155113ce3bf8a4e877b1dfc5454393877a342a094ca7f20063be46b240d787261f5c06b81290dde180c279877f154626e45388a2514fe1bdc37a87b90f023cac5548ed1096635e443c88bb1242137430e8625112e012c2f790df13ad1ee606b86030efe3b12279c60301ae1e0427987b90fae04a41e687810726180c06b8e510dde372c3bf8bbb149e2a8c4dc8a7114fe2aa47ff85a50dee1bd46bc8ed10256248445088bb112e1ef4312952313ad1ee63eb87810726180c06b8e510efe2a8c9878a711c2e2aa2301c3930fae035c0948cb50c061dfc5068a7f0f022aa499d87b91476025484688a31d111ee606b8aa926760e4c53f87d70dde3a244518dcb2492293c11f8107073a0e143cb883a8407195c1018f428c0704a43eb86ef196a180c79584b301ae1e043bf8aa9141a289499d8df28e531e5c43c460381ae180c3bf8a0c8c07035c301877f1449180e1c987d701ae04a4377804b0c061dfc51d86710ce612cc11f84dd10ee2b641a186e394fe328c527460381ae53f43c092f9043a035c30185ab0dc645b45a746e38efe2aa2301c6031ece2a22301c21d0efe45b455143938fae196c06b83930dc60edc1e783cd0c06166c3bf878115462aa45068a2525f21bdc37a8797009609dc43c8a8b09ba12cc81946e382522efc301c7810726035c279c77f261d0e4e09490c50dde04a43eb87811e5612cc89f80d707262efc3bf83c3079a2834512804b09ba21e45e2895f26a90e4e3eb87810c7615d432d80d70efe2a8c4dc897913e22aa45068a710dee1bd46bc89211246249444b8daf1afe187431281bd03ce21f43d888b50c06151c9fb8e0d2356122c6438f0923f509863f281730b6905ee3178e4281af04a406b817b196a550a0bdc6f304c205ec53c42618de6035c3c08aa11b921d942cf83cf1776474c95f417b8de61e04550812923a638045788faa81af1bcc3c08aa101ae22f445d8ded178a1d4437987811542372437786b11d6a3f54795848b20f5035e379878115421d9406b8fff09621bfc3808dc902f6550c06c8e011ae629e41c989ef14920e745b0826108020ffc3658e6c8727372409486ef0de61e045508765096205ecaa180d71ffe380453c913f01b2287c1d382611d6a2fe46dd82032a7d098658e839321662a120bdc76501ae3ffc25886f30f022a846e4865b02f6287c1d3826125f24afc10e8ee508020ffc37989e5135a1bfc380861d0be61d9c2f68f651cda2f144ab42618eca3ffc3798a1f074e1e045508dc90dde3cac2598dbb047e012c26e887911022f143cf82830e521d420bdc6f302522ac427940d78de6372409486ef02f6287c06b9057150a228c6d18f2b0466120c6338b2681af1bcc094817b143e0d0c45c8b7b01ae2ac453c85ed0f71035e37989e50e0226b437f8781154204a41e1817b143e0d0c52488b916f61fec43e88bb178a1d341ab896d2a8616947a980d7001505ee13681290eca12c41e1874d0de6012c371887910ee31145e28b7b117e187482b85ed150a29e45df86f30f022a843b295430b4a3d448e9826102f63392371c1291b921bbc190ce8109b90b4e3798a8482531e043eb867b0252004c371832105a51b8e379812900261f5c33d92bf154219fc371804125f2196c0098aa30e02287c4f289ad0ea224945e28d7f196612c430e8d731cc532ce8e98a6b0ea2248441880131546287c55785a1146a15c410e80c9283a0d2c9b2836682531f5c33d92f902522a845a7ca850efe2a8c3ecc75108eb179c4bb412982521dfca2641298efe04a213bc04b1af224844928ded1afe13747c88fcf21b21874753847522f6130a094c6f30fae19ec95f862925f219fc028865b137227c41908a250dea1bdc9878e8919663b4c655892112462494245821d0fb237b46d78d7f1ffe1ccc094827904ee28342ab926b169d45ee2f48b4e9aef502c54e47d79b921f5c3bf940a8faf1dfc54e441795361bc455043219546502c54e867b257e18a433f8a25155232ac10e83431ffd0b4e1698013114628943c08aa90dc6010497c8a4f22f615cc2b680c91aee1684506804b074204f43cb87d685a7004c95f8aa30c52228c512878115524be4371917b238232cc6558923124a083c10e8daf1afe3ffc3998417065a0f0c1a28301068e0b4c1908eaea2f7004c762c781261d2fc6a898a9a9557) (ReplayFast.packedGroup 6 0x1dd41f8472586ae004c553956927be28941d48725264d1dd6213895f1d66120ca798a9c8e4b004c2e5848b14e22a9c1a58a4f2ad24f7c512856301b2036c4dc873f122635fc4848ad9122236bc68c86251bde464c3ba472381f212940098f51154e53dc0bf84a300ea08d451d8231144a0ea43a0890b17e62a8c4bc85ab1f26083c1ea933b0d6e091a373cdc51f0e1712371c725019229c406c8a3b0f06106c9378a25019a2a9c52783a50e7e242c5c5812b0ffa23142ae848b29d22a9c52783a50e7e24245cb8ad9121604ac55189f112f226e42e087bb1d2229fc3de86e70dc6223c39185eb048a07f456148c59ca23a441a28f5917ea121c4624725954e293c1d2873f12122b644858b8b025629c466d855f14fe17f43fe8e9101fa1eec2a083850b7a026404b823f0e4a19e2249d3e102022ee21d6c3f71719078e1208384837b1e0c0de8aa70e7624446d7872b16e60c2c02d890b17de191410789131afe2e2c4f889791372189430e81e703c6464c5068089157e20ac19b89df042628ec20d83c106ee03c47d68ff114e106f6553873b12162fbc3228643122635fc4848ad9122236bc4f8897913722b7c02f84931f1e18743128b73232606f418589d71b2e0224415833713be084c1d6826f14761e341a18a4f01fe0e1256fcaa70e76242c5f78645122236bc4f8897915be08748a94adf954e1cec4858bef0c8a190c3c18a3b19ba123c1a18a4f0e76242456c89111b5e27c44dc8beb07320efc1e08a25141a2b7c07f838504de2dca5f5c20f08360d0c52789f112f226e41bb80c901e228348a98adf01fe2faa66ecaa70e76242c5f7864314e2125432289111b5e27c44bc89b9111e152c56f915299671e4c0de902a99530bac30a85be96e71cec5b987328dd3194c82186e8994703cc5e64bfd8c5a1fd25ddc6f520b92e665c58de11ae905060cd819d02812e4e07285708fbb1f745304acb80422d3a409c5cb0ec52046114823100ea3e7c97a47b981c6179c76a906f1505057e6a0955f124104f6512813d02be28343dc8a3b1022204c444c53110c3180c54a8a7f0f022aa43628e89068a3d64280883516f246b425748358b923824377898290230f0c50688130cf62eec30188110b49204e54e834310c12046565866c8f73180c6878811144a057c50683a706ae012c09e88130d621ee4440879f106a2a7422b8860906b19ec70d8655047e466a3dcc15f141a04f453f8a251d861ee47c848138e9e2044512815f141a04f453f881310fe3a247618f9101ba1ee63dc8a9c90271d3c4088357027a29fc47c8e890e56037437792b529ed204609e8a7f144a057c5068a950f022aa41d3804b13e225e44dc86c512c63a24005880910fe137c26e848b0966245c4af48098d8a08741d388d1124a23e441a90cb0c8a3e24784882f0c5a12643d7836701961e32342c6851a751c7e252895e869315bc2b680ef159e47820afc60302be1c7c55685a1027a29fc3c08aa9264e0f541a48a95253e1b14744835112be14043d088090b92470489b898305861c4c38a846919b2005a404cb790ad91e865cc93b923810d260af871f155a180c5278a3b144a0e6c09e9327079e168453f8bbb153a0d2412484bd12be12942b886590192083c48383670d52394c419471f827a14c67288a7114fe180c3c08aa9225214c433d8ed11176187477c8f5101ba3b3c7ea45318a6229c20afc13d02be29c42988e5114e229fc3018781155244a433d8ed11176187477c8f511bbd14c66548a9c8977122c635415f872604f453f87811552057c33d8a950d8a3a24557845786964c9a0afc3930d0a16841a5932702af03c48aa413d80a204f42cf815714e2057c5a983931a3634b469b8f57127e074429c84cf1e8a18641a580212476224430186850db2099a0afcd0f00a204f40ab8a7113c228ec5128a4f0736167c3a7815f079e2eec3018a950d8a258c00583531f521324704907318a61bbc0ed89a71ded057e028813d02ae29c44f0810d253e014409e815714e22784993874f14e2167c66e86030266257c252901d135e2cdc6634157827a1e040ab8aa90ab2167c0288a2513e225e44dc83cf17762a742788603151617f417b84570686293c1a2800b02be224c25d87f482bf15641e7859f177613c42fe83470c0615747d6848b24e6057ca88865903de526c03a84f70a6112ee319863122ee224c44c88971666219c6d7892109763c247a98f171e42220c276950e88af055c09e859f079e2eec2ac860305ee13c45a5871f12be0d44760893f09064ee457d4157944a2a542ac8781155204f40ab8a9d09e2189c54585fd1726388451d8897079224843aa83f31b59055e2ac878108423b4c55481570bfa44a20abcf5122d2002c51d8d671662248209ec781027a1e845fe8a4f14e2283406c8a2507422aa4454813d0f420d5c5fe8889141a3d444af8a8b1556115c24581568f4304f451d87a10bfa2a2c5fe8a71141a115c894848b02ae19ec86641578c06289452783a100962a740ab82490cb2204c10784b30502202440880fd1afe443a5fec13d14e228945db8aa9141a0e9c06c834b1153002c44dc3f916c11e8627891690c0504f609e87a120e61e0455485e10696002c61c8bb68fbb359c51d47a1827a1e8424186168f4304f4591859b027a136e1a180bc827b28345128a4f0742)))) (q (q (q (ReplayFast.packedGroup 6 0x17f681c94f28a63450c19b428783d606ca0aac225280e1b9209ed045189104a64af83510a021e82073c13d02520c6c0aa8603025204f454e828714fe14c454a86810266195432982290462122c25284a700ea36ac5d68c450ade22fc07386e28a631e041438a7f15521b147448aa90d8a2a74313828714fe055409482fb0ada122c32188d110fe36aa143ca9d02aa180c094813d15621e043408aa9152a1b14313828705f615b467983e30dde422a143c13d02aa2ac43408a950c4e1e0455486c50c061a2c1368979137227c45458d4102be382455e879712361bf437d8499091e23c4433873302d30b7c8a983371046220c43e84ed02d217a42d9415582aa04a45f6813c82ab055409e8681152a2cc44908d411a1d0556094813d1476450445a878120f104a609e81290cfe05542cd82871476319c43042878a620cb4094813d079a19fc3c08aa902aa16840278a0d0ab231642cd8357050e2a542c586c50e6608fc12e88f3149e341c083839d07090a1e298812902aa180c09e867f0f02156462c859b0bfa3f5432a84a5050e3cb22fec6b101ba3a22298c12902aa180c09e83cd0cfe1e0455485a1009e28342ac8c590b36318415382a5149e083c11f81070a6228ec1ce8385107621045f990451afe0d9c53086e301920bec2b9946516f114c609481550b3604f41198860825305542ac8c590b42013c09e86030f022aa429881291476547454a86c51d120bec8ba85e11ce114c65db81550c061e045548a9d0ab2316425e813d0a622a5434081330ca6122c26a834b10f24114530453182aa1e045548a9d0ab2316409e826d137227c4362834b14c246d44908df7228e2f820aac1550b3e14c20aac781009e04f41e68a71155217f434081551476180c1a1842301be42322fecaa923a62a52094ca9d141a293c4bc89f10ab2166c62c85fd117220b443b8a4f097a28341ce83570c0604a43c084d51552122c1b283f914c21b8c17d857320da39f2371d0d9151504a606484d509ba122c09b812905f615ca2fec4bd020e0e7456c8b97070a326c82792db0f3a4e720aac5fd0a62293c3a78a710d02549c50680d9073a2b7c545911319da083c44b865512421ac40aa45fd94e20d5c34083bb0a622d2c7e58a0d09e203642fe855f112e24841a587dc8ceb509c677463f96f600d22f7c9b112e22b0a115d54b0455142e1e68e9a871b0e741c68ec688f315cc252861687a318fc806439388f23f0a17ec73b12162e2c8088b3b2a4642d217dc01301ce2a5409e83930b96470455482fb07a2060c54e862705fa37dc6f68d0317c2083c19f850b14fe1eac11f84bd2499142e0738013027a228c1c982fb0b42172c54a8183153a2aa436282fd1bee362c2458d030c4e47046738b9315620d4400a85b710690bf600980e7152a04f41c982fb155e16842e58aa90d8a470445188f312421f7416183510e561bbc7fd955717250bee00980e7152a0e4c2e58aa90d8a470416a813d04da26e42d58f9305fa2a7431382fb14fe2b4437e86fb1ce217bc83f42fb802604f407382fb072647042e482fd152a2a7431388a30b364bac5fc85e10c0a3f8430e84cf117a340c67342fd81ce004c09e88a3072619fc5588a0d0b962aa48e082fb149e0f3419f804f11120a9c1508a3b041e0bf41ce8be3170a29821c9c01301ce2a54538878123a62aa217dc013027a0bec33f84f1068628ec2e58aa90696298400a85e118710bee0738013027a228c1c9834305f50e4e009813d01ce13c47a8897b226a097430b8675256e132423593ab0aee169217dc0e7002604f41dd8a950b9647041c9834d1552013c061833f153a0a9c313820f1955039e00980e705f62aa43718775027a142c30180dd211a194c2b28bea8eeb004c17d87828dc7004c17d87750cf61e0a17dc0e700260bec3ba83430cfa115a073c01301ce1dd437182fb15511dd6009806d0eea04f2391c48b196d1b8e00980e70dc61c8c27886032382037411894f68e47004c3e046e380261d3c46242fb95f20bec82140e780261b8c3918bf7027a1a0463380e70a611c8e17d94e88dc7004c3fe86e30b9647043c1813d0d020f3402786768dc7004c51d87fd141a1c8c53880d915be2be42e882fb179a1e04a7590430dc639e45c2932695bf004c55487831ea222a23fec0131476293c3fe813d144a04ac3918979137216ac7c9937312162444484891317e636bc56c8d7f0f064c9c2e58af90ba20bec5e694eb14e20b54a7b8b85041e2a8c30e83671bde189406d875b13ae32cc37a88b08ffb004c3fe85cb03061e0a3fec0130cfa4f7c3c1867d0026549c29847758d0201b2391c0130e46037456f872300261dd451d87fd0e7239e435893df18fa2aa2391c0130eea28ec3fe94f704622be48e08aa917d61c8c5534beb802629c4a7b82310452083c51d84f115f63d44245800b07f21f74490889710624a54a24889514192b7e3018aa68ffb04f451283a9154d1dd61cc80130ffa1dd411a823315f2231609e87828eeb1dd41bb47fd80261ff4553813d116a159c278816701be180a3fec0130e721ff411a8af90f051ff60d7801329ee03745e693b315451dd689b94f68e4b15ac2b291548e471ce45fb42fbaad22be4370823b002653dc9ef8f1f05f60bbc09e8a2514762a9c1d493270e7e0d2c5c2890b149e2a8c5c587250e46) (ReplayFast.packedGroup 6 0xc7f8483580063db23e0c05320491ede0018ff88f67000c0298fba8f63014c0018fbe8f5f000c02990628f3f000c02989e68f3b014c0018f228f2b000c4eb47938006014c78a479180061e423c7c0030f1d1e2600187888f1b000c0298f3e8f0b000c3c6477580062b9a394c00300a62afa392c00300a6365a384c053000621f2372c00300a61e52332c00300a61ec2044c00300a6022231cc0530f2517f602987b280c3014c030458580a61eba296c05315d913660298c8688b7000c3c243d98006014c737437d80a62b121a0c92f1a0630a496d92a914050c6e0eb8eaa862f4ddc54e41bd953a2a5431381bc84ff09fc52e8a3d14c2296452b8a130df24de213fc2610e86242c4848bef16f6504454e8d8b1529098654c8a9114422a9c52586f9049210b48ae425584aa4c8c10442558d5e14d430c8db1012e008413241cf9b72116a0bbca3f14a242f476340b995aa02963b48e651cb62b2452a40a383da04640ae401d803a1652040c0530006213c5648ec7085a3ccc863895b0a5a3c5404480b9016e20744478e3b07c20b6c80d407d862e0d0201fc41b2906361c8c5403d87b60f840cb905480771df45274039a1520df4853400f8dae13dc9d14007846a1c9432c400583d62eb40bb81b28007000c00289b080071dfc4dc8003133a17b401f80030e122672001c781136a000c4d286c50e523f3a001c007076e000c4d0800707321dfc4dc886501522102001c007000626a433d800f078e4332007c003135219ec3c089b5000e0e644c68865107641140058f5112be0d4405285fc800f000c4d4867b007a00ec5df80071342004c7a889b9132a003c4c88fe30c7220fa007c003135219ec5df800722f22682003c003135219ec5df89990a8e2d2c4c2803d0072001c4c88fcf10f222045c5879f27ee15744c6848b1b46195c4c4820f07420a02003cfcf000626a433d8bbf13322d2c4c2887917164fdc1a1898c800b1cec5b58fce8007014c001803d007624dc01f80a3121624444848bc5111a2c3c56c82551a3a199c69889b90e6a1bbc4d680130efa26844da87510eaa1ac436586a709c216d42d781970bc2475ca6783d91f81000e0518053039e26e400989a10efa26d40408007000a01f40018937121624445e2888d208a2c3c3a8894b1af220bc68e86cb001e1e4c39a8260839f073c0514255807a00fc9c340a381461cec4d841cf807a00fc4888b0f270d028e0e789b901462694837831a839f028c4d2803d007e1dec4da89191a81028e13f8255039e028c4ce865b007a00fc3b28781136a043400586f90cce2c3c49887690bc2179c4d084f10b36163c8d8893f0b9a470469a93c113590c6e3c089b484ab095413fc77f13710956051899d0cb63f6c4d084f10b36095443d87472ad2470408e801a84ab028c4ce83c3177d073e051899d0efe26e432d80a509e23f6c4d040a58b36142a051c0a51342153432d803d007600fc05189b10bc6161445088a5111a2c3c60486650cce269431786ef135a062409fd21b0d4d028e05289a10a9a028a052c013137217b40528c29125e3482052c013137217b401d803f0b05028e56b8f728143002ca0c892f125a341c822825480f72f4453e40798ce2073c034898280ef222c27640578cae120c59340558c1e493a029c4d913d21b9403b807900aa01ec02980570142274c05286f91d4e1edc39840a1906a0c6c4ea80a1138a1f041a189c9085a0d144e640a1814227243ce89ed1d4e22ec822877481430c6c4ea827f138213644f480a1014621840c189bd1d4e041c1ce813f1179218618d89d50f3a27b441a84d913d221844ec8f51139a41144968b4890c30c6c4ea883504fe270426c89e90cfe028c2fb90d917fe22f43778c291d023a9218dc79d13da09fc4e084d913d219fc1e689ef177e27244e8831b1d4e167c45e88bb137a20c45e287510d62474c4ee908d0caa24544e2431b89b227a413f831b13811e7626c879c8f83028c3e08d89180520d64f884d90efe27a2416c42707011ff6378908e8fbb439c88845398a723d123e0c5e30bda3e4a371ce9f0c2d09fe13f84d913d10a0e2f38fb684ff1b8c0528ea7117e36bc39887c11bda203403b807900aa01ec02980570506274c05280a11d4e22ec45f8bc51b5e350439989dd0d6240ec26e848b0cbe09fc32c47c180ee01e402a807b00a6015c14189d3014a23cc39886f90dc91eae06c8c5a84ff083c13f46e58efe27c2301ceb51a910a0e37289ed05061eac4f480a10e7624446d78c451f3a180c33844d989b21cea3d5c0a51d4e22f445f8ded1b5e1ccc35886c513ba3f54245903a8f434d7478f86d50ca64e8c289935f1c5a0042372c6e50f3b1e044f446e58dca1cf426cc9131afe3a9a141c4d913d21e0402a805700ee01e403d80530506367405289ed0d8a381c399477586962732372c3a3075227241a189c48dc71e044f646038dde3ef226cc2830e7209b4344447f899219e42c78c1f0b290a0e23f867b13d2029405084d9138a0ea43a089111b5e203c141823f22163ef226cc67b09b227a405280a10e8224446d7880f188a3f2426f820f091638f432c44d98cf627a41d18343139111fe33d89e908fe271425980a1068627241d1860288ff12cc4f483a913d202940508741122236bc4078c450e663f2426c86b108fd180e3a08b6b09b9)) (q (ReplayFast.packedGroup 6 0xf0c1e782f68d3707ac0b0878115121dfc5419177150a039c37c8e090d6213bc1aa834505ee257c30d859f1d822d2a30dc48718c913be1a581eb83d60d54277851187861e0434082332a4e013c1a182a708460cfc6d1908d01be1a6a277c77f01ce186c2f985f102c229941aa800b0f022a244b08a1900a21d144d687090e522484491891b124a221444b8daf109a35fc31284ef1e12078426c83fd03ce064c5008e3b1a6e290a277cdaf0d96124424b8511189613ba3a2d0651aba3e6a30dc1eb00161dfc073861d11722dec763850486ab1dfc77c8a730f0205845328a8911ee187433d8af083d7002c3c0816114ca2a243bf80e7145e359c822892112362284496889703d629cc77c8b7118f23fdc5a4885f17b63dc4808899c83d707ac517800b0f022a243a2861b15060d5489347458efe230c073461b8f022a240b08d67124220c453295271f96280441e8a4286ab07ac3c08a89001605845178d67124220c43bf80e7208a24b41fc8a651506062437c865500fe1da4107952728920d520f5c77f01ce1a0446141618f021dfc07381610d0219ec3a288f70c36314400581eb00fe28ba628c67b068a257c80e84a5198e06bc8df91588c371e043bf8a8902c219ec47b8a8301ce2a1437587d483d71dfc0b0867b11ce28040738681001607ac282c343148507ae50c83a10c3505863bf80e7196a319c2cd8a7311ee058457c8347068a002c1a18a431d6e3f6421684b31a9505863bf8c670b3623dc0738a731df21d2465a804f140228bc6288b2503d6002c1a5816114863adc5428afd073a32c411f850483d71dfc073878115124114496876916921bbc6e58a4282c31dfc633859b11ee31443a48cb5009e2c94517861314e62804073834b12be290c09384a5073a194c84f816118b612cc26391b9002e109c0bc81eb03bd31463bf8c5101cd319e3bf80e70a161d341e18c519c9e230a3eaca8501ae389a30dc42d0c350bde50c8a43145e0e6c124865b01ce2804816909700961f5453980fd1e7617842cc8c5109660bdc54287030c5e30aa17bc2f712be31962628bc298c31accaa84c5b8912257a30ac09b012e185262ccba31b0d310e5d1928e855f0ac415789c09883122c7644c359c4a37d22abc55710e61c92618cec71ed63cca60fca4925061bae47988ef1a062dec3754c159bd237d2604c77f01cd2fde57d88e78b42055a369c5fd11ce1b4a5f6ccd90c312fae183878a97a3357c7354bab81e238b43b08baa978301cc76d4bb981ba53da5dbc0dd1e712eae1e29250974f1c4c3574b998eba50245674b938ec60c047164b8598861caa5bcc09b22de54ca5b5c5cb19512da62ce805496cf17842f38ce1150d2cc62648f2695ff03c41e2823322412be6697804f078e0d0ca8e44b584ae12d21e3c23322820f1c6d1856922412bb60798b6900e92b9e9d1865895bf03bc0d94ad183b61502563c6510ae52b165178ac3868a29522dec6ef0d52110e06b8fd285e71bbc6e58dc885db026c1d98f45186108f610c83ff220107464af802105e606140098345158a07441a585c10b7a172c17681ed039a08f42cc84430f051b9e54f8a35073e2922221c0130e8a228c8b58ac685db110c1a2818503a217042e48dff25ea0bb456280130b9602642e38e11081a257c01081df08e20bac56f823c85d7053c0a3857083a32b14221834512be00840c281d115a20bac37384f50ae615b4561840f1bfe01bc17690fb23b12b460098ac5069607442218185012e0bcc2e591c10b9210346ff82ed08e22b448b783cd0f052b7e3a4878295a307440098609012e2b443c192af15f92b460098ac6958b110c4af81850a020bac8ab91c1058637fa179cf4705e63a7455fcae516ea0b0c8e042f3894a008455f8443030a0d141798ac325e90bce8218e7905e52b0e010809723820b3c1758cd909ea103a55fc185012e0d4455f91c125ea0bac38f85731e8e13d42808075059e06b466c4abf8e3e0d440c28443068a410c34082f38536196417f82f293e74f5c5d549f18be21e524f6c751126a27a636186c109b1220653d94170bc6004c54341b19dfa28840d88a4a86d72f041b5447d92122b641d1837f110220143924077911a2f146bc87510eaa16c42d786cd0d96065c23e852300c201da4f3ce9514d127769fe800a93b32b6457f41698eea1362029ca771506369450240038006014c0b445ef80a617ba17ec00300a60bf2249c0530925275e0298f0c93ab014c0018b9893a3000c75641058006014c08249cd80a63afa4e4c00300a64102404c00300a62022287c00300a6143a4e2c00300a6310234cc05300061a624e0c0530006430a471c0530006238a4dec0530006351a4dcc00300a630d24dac00300a632f2292c00300a61492110c053044126c60298d008f9b014c3e649ad8006014c5d349a980a6000c60a49a58006014c6b748ed80a6000c476424780a6091a035c053000601aa4d0c053278526760298b669333000c65c499580a62ee23c5c0530f1526460019450931b014c00189f2887b000c029843c8807014c201498980a6000c965498580a6000c938497b8006014c7904937800633ea48cc00300a63e1248ac053000640c2462c053000646da45ac05323ad229602991d09113000c7b448818006427243ec0531ea52196001805318c92186029906a907f) (ReplayFast.packedGroup 6 0x15cc0ac84850526266c9b781d516d6063a036c0f30d061ac4027806d0ae612ac2418485004208e42b783bf0b4e04ec23782a5193209aa09dc1b3162a1eec77193a50b3101b607983770ae615bc7ac8399077e11b424584830b4e06cc13f87bb183901ae031834508361df43c088130ec60b0471690e702760bbc15e834304d60984027940f00da01aca08892f17ca463c094406b97b601aa036caa7141a2a540de8a2500da190433a426187820aea09dc06308361d8c71688130efa1e047ac86a90d5a1bbc76684850a6e005c9789407063a0dcc1b6857108e20784881859d1df236243b48b508253098452e406d954e2a745068a25149e09245ac406b81722d3a031c78100da018c208813b169e1e0459a806d00c6104409d873b122635fc3858e2d05861d744888daf02522c3c6c78a83140225845a586f9075635cc398806b065a2a045c98acb04621a1a385c06308221cec4888daf02761df461986b10f6a212209dc5cb290638a484c4129a002399451788130d6204a2031c78100da2cd40318b4f0f6a2c32031c06d166a1e042e580631b0e520c3b181910d6204ec4b88a3715322a4452e86f90c4e1cac47988ef1bee340c5bd95211b161c2c3b584990f3904ee39d89111b5e04ec5cc8128827704ec52c4b998e76242c4848b7b122236bc5f98b99075604ec5024b9997f63e6c01a90e50e12208c39994930a612c365418a87145e280452a86f918e60eac5fd8f4b122224245bf85f30be236bc5bd842f0e120b8c39888230a61018e3b08063161a2e8a5a5c4111026402c50047b59b1e01b2094d0010e5502a6054891280db2cd4027877d0f0228ec506806d15161ed409486b10daa06f2094c7810efa2a9c54e8c73122635fc4888b0f188a36bc1d58979186638b42e98d1921aa189416a82c30bd2079c0948687144a2b2c7c88a95093201ac232c52d087904a616a8aa7153a31cc4888b0f12162fcc5f789791886083c1188acd152a06f431390cb0d8e2652036c7810efa01b456581bd0d62204c094841d08ce11948e19326966b1df43c08143166a2a9c54e8a7f0e7624444848c45172e36ac875848b151642dc2e580ef159e04a4a478eb0966b050c59a8b4b17321e046a28a7b1522367c565806d150d2e663be87811df24a8c0368aca96971e045a54b358f022cd45a5ca992542346259ac6f90f02441453d873b1cca24445398daf0b961cac3588eb1161b13e459a40e58f021b545658d870d0e0fcc20f845d08ca2e8c2538c6b041e4e8c114828909ee15cc06480e520420e5c459836090c3129c93347b58f021df4553873b12162fcc51d8a9d151624245cb90eb14fe050c50683ab14c221444898d7f12222c3c6d7932712f21ed468c90d50c4a17a40f0886101c606f44d8806b0dfa1c22430c3b30daa2b2c30b84a5173a31ac5868f45052a32823dac86117321ed43be88b302863be468c48618efa1e0455393290f6b1df43c08bed154e2a2c5308a3b149e4dcc68c89091df2050c5068861019603fc0b885550f6921865539373122635fc31281e712122b644888c4512162fcc5458d190bca2a743ab85e9149e28ec4bc8b4b06fa04b4098838106ce0d9426f84dd0852083c172848b10c231ac24c80e297db2e6439e890916f650440528bdb8df238725ccc781169f2a1c7ed8a9896972a9c4bc8a8b149e4dcc54e8d19121624243ab85e915b2272e1be8384899f4384267853b0d4d050e3be87810b3a2e644e58e2d0ba6172c3b08b4b02864c9c08692d511aa34625a5c2c327722d3c87084fd17da163a4e5cb990efa1d8c2b78c3307e6117423280c9028640bc0868df88287050c3b1856d0ade2e8c2508513286a03920a1c3cb16961df471685d305821d8419f89cb0ad603945ce8bdb002e186497893d9298643840a1859097b7375c2248e18973b131472a49cb879646fc05189cb09062ad470c49cba9362d3c15e80171396164a5a5c5cb1ab644c4a4184f917452bc620d808b0ec52b2e36a935d0ca6129c2528ba31d622d3c6c382ef1c591a6e54a912b15450b062e98e2d0b960b04565463f875208745ce43bd82ea1cec54341758efe058607381750c7e230c0ba8a1902c22a0431f8a2f0f022a2417b8a6512c21a6c1a5895f15e22804404804b10fe35fc26e8f910966122c62d84f7077a39fa578c0e702c22a04544906f15061b140ba82f714ca168465a879714e6132423f907313c319ac12a47978bda39c231fc34502ea0144073816115021e0454486c505ee299450c896100161e5c5398ef91cbe1d1437f89770c3a21f445c863f0e1126761a18aac8fab23c44778bc516f621f401a87088da33c2472386d08f2f058454086c502ea28644f08a010f2e1f5247bc6ff0e511f560258879117613742598ff30c391a6e0b08a810d8a381c3ea44ef838e2ed2240cb7b172e1dbc741848086ab1e9c39241eba27230d470f417583d60bdc5328355150619fc0ba89251afe0f343bf8bbf1cfd0d560b0835515010ef62cd9139135e17721aad06f07790bde0f5816115021d3c7e841eb8f022a220bac1611a822a020b0c1eb05ee0d1451786810f0205845328a890efe039c4b083552a4e2804816834b14860e745b0840107fe05d445e8921125e35cc78b900509b2390438442f785ee0d542778aab12be07aa17bc4ef0efe05840f58a830d36))) (q (q (ReplayFast.packedGroup 6 0x7ac2e48bf90966303446e8d7f0c3a1784975402584aa29340748a9300f6060c54d86270efe2fc41368975004a0584494892f1262340c3fb8daf11f639cc444873105c6209c19b402580f643d40c180e90efe2a6c8778255149a2a4c3138bf10b422aa44518025059a302c259858f0eee24ac9ec86b11c5e1cac52f88f318b637dc1f142cd9536189c46b8b0f1a062fbc49888f307c62b243958a5f0d622cdc4af425580f6060c3bf8bf1153616840748a93155243bc7ab8ab50bc212cca43876880f701ec3bf8aa9133a0d2c80f407b944616840748a930efe2aa4526807b1536092460388d7161e24c44948aaf18ba28e2050c7950c4501ee5268aad1472288c1cd80e915261fc465a877f0b42043452f80a117e634ac1b183670046067403d895e81432ab43bf8aa9021a297c2d08739117624b416683531daa1da437784431f52028426482550b1d0b36953861c80f703a4549877f155225d45f78bf3111a34ac1b38735019215c424589a71f1219ac35889b108fe010449b816100f602cc2d840e981d21dfc995877f059a058455480e914fa09ac285c8bd117230a45bd8ea51f32446a235c6ef1dd60e5a166c0e914fa1dfc55482cd0a1632d40278a0b0a6e2a6c23585bd1446177c1a58dde8bbf2a84658928d125e3104a2b45bd876e19dc8e08af288d70b343bf85371536142c65a8a0b009e03a49538a7d1552293408385bd15f20f345928a39071a297c0e8895f28ca11aa2deca4d0a6e2a6c166850b196a282c0748a7d0efe2aa451183a10b7a0d141a38d1f1d7a3f622dec77f0a1603a470d82030e3e4b8a29bc0e90efe43ba285c0e90efe19ec99542cd89e219ec7a8877f14de2aa40748a7d059a28e47ef850b1a3e30f42598fd9211a037c0c3450b9c560b3607484f10efe4a9c7a8800b0cf62aa403f850b0b4a0b341628c0504ba377c2bb90c12a323aac5fa42cd801603a453e877f155229340d0cd15169103a607484cf03423f2c3bf8aa90a6e3d4468f867b2a4e013c92d8a6f0e7214441e68677164a0b342bd892f0ed6110c06e85bc8af7282c5268a39073a20c4683953b19920e0229bc0e9099e19ec0d0952714161dfc53782f704d622f4288889727ee28e2267c77f15522a6c2788fec834319ec8628a231416012c0d08daf188a48fc26f84b309163cac7ea86ef02210686074877f117e24c413584cf03422932267cf5100161dfc554873915924b8c8b48442834322fc3bf80e904d606847a889310cf62aa46ef8bd5154109ae76a861c834303a43bf8aa91ea2347c1a192e281d3166c28580e9177e32d41db83c304d606844af84a5017909ae5268bbf07321dfc511859b1552002c4ee8cfd0b1a12cc91f887716f62b6461840e98cf61dfc2cd853704d603a42bd84a5094e01042678ec08af719ec3bf853704d603a42cd850b155244e44d7865911d6331c45b8617288109ae54d859b0a161dfc5548aa128621bac62583b70c2e0d341a186b1003609aa29bc67b0efe166c285834b068a257c25280bd079e12bc5de801b1da912be4af84a50cf6166c62880dd166d082618f820888d34d447ac43a7944628e43f883a7050109ae252901d17822bea050d21d1f5101b6242865280d71d3c2f0809d00d602843bf8ef909e23d4433d951900da3c0c0c3826b1faa195c37494f90a3a170c7ac8d550686025c4818afc84d713c433d83470b7e317c24183431fb1061e278867b2a323d448468da329f23d6425185df095d01b6035877f1df23d4400580a109e219ec04e874f2a32039c03685e1208a24b47c1833d076e061c12e82c52809061e3bf80e700d63be47a8807f001502860508c0880d701ac2f0877f1df2039c0508187068a3d6425291ad20864e9c44841878cf60d1400a40a1813a061a035c06b0efe3be2035c06b079a027445186811a5e013c33b91c101ae004c0738f030e9e17849cb92f5094a129ca31807501420d347cf406b8026039c04e810d001601ac0c381a186a219ec722406b8026039c04e806d00d6043400592a10e060d2c19e82490c5e5114331418783424a8a04ec5e10efe3be4073809d08d203745dc8187116e4e8c00584f91eb22044086409d8efe3be47a884f10a6e09ac04e867b25b109ae2f0877f01ce3be47a8800b0a6e3c0c822892d09e21ce43a792a307ba407c634867f1236213430b833d159209ac377813b0ce509ae3bf8ef901ce3d4400583f9085a09aa29bc5e10efe3be43a784ab9eb211be2788f5107ba2ea48c880dd0cf633d43294469a54611a400587651df21d3c2f086c508de3d641a1850123220cf42e4842d28fe260a237d2a30eca3be4234846f0d8a002c3a78f03208a0fe48da892d1236213480f81830cfe054c19e842d159209ac37785c900f111a63b28ef90bc23d4477782c308d211be83792a088d3257c2808ba7234611a20d0d06f25421b143b28ef900da182c03581a100160d1478188cd1b41068683792a10eca3be4305806d01ae04340d0892d068650621eec57b23210dfe178917c863b205c39442bb868a002a152c0d301b605a2035c06b142d09fe3c8880684d71d9477c85e11f8e0f7209dcf0105e225fc2de406d94f201ae2f685e301ce004c0ba406386fe1d0201fc7810efa018c20d834500d61d7436a8acf0db61b74079834300da00fc80383c124a607bc56f8f5924f2) (ReplayFast.packedGroup 6 0x3d408b80e8830f0d2c00541178776262c12e867f030e0e5ca9980f7022e05345928016830f19fc12e95331e8905ce45b861682c31d3c5748d1501a233c45ee40e381c603d61a180aa81d30d2c7d340e381c603a405540e381561d3c0b080e31346039c2ac84f102ea179c2a3861d117a225c79d90f081c702ac2ac80e716a6167c07a8d41132e038c79d8a8c82c3039c2ac89251afe05845a9859f01ea265c3dc861c82c324946bf80e70ab2268c278905702e902ae2ac816101560bdc07d8f51001613c433d80e70e9e035c0b98fd528ae230491c8923085a36bc8c0417382e601ac2ac816101560bdc07d80d709e219ec7a8800b01ce122c0c3810d2702549c490891b112e2dec2b18ac924ba27e20c3c0e702e617c403585e10ab2058405582f701f6035c278867b0e9e54647a8800b030e3f7c5558fd90952317c26585090b864f2400b830304562b244a88a491c6e1f54625422b8be617c4384892f125a225c5e28c130ea21d5449a89ed05d239b20b9c55902c202ac17b80fb01ae13c433d8f510016039c3a781732842354449683f9178a4d5c0c390cc81f703ec27841739db224b48cf8bc526921d42055c0e70156039c2f3854702c208ac0b9855d0916039c3b486ef1f6e50440c486530cb21aa43408345120d05ce0b0822b0a8e05cc35887d682e709ac3a840b3816606540b9422b81ce179c2a38893112e219c49087510eaa0ba42d881970d6216bc28684e10eda1da442f81c10dde1a3429386a71cd905860b081750456039c2f38d150ed2217c13587550ea20ba437f8d411e2e291451887fb105e3672135c47501cd08ae07385e71a2a25dc6a080e70bce1db4522842d0575076e2789169034f13c47a880df1eb20dfc5ba4161a3a615647a8800b0e9e05844968933178a41146bf92ef146218742f084aa82c3039c52285591ea2002c278874f1d8e01ac0b08a31021a359c3a589211062549c41e8a0282c3039c7a8800b148a3b1c2f084ab19c904ee1a8916a81f73d4406e8bb726be3f5207bc9ef0b4a4582074c77f071d029e1fe879c80f7476489240258c4e2eca00cc77f079200943bf80e900f6006405390b880333d4427880190c2e097433f8b4707ba10dc0ed822b2181029e1a1807b804a1dfc526807b014e167c1eb8f510626002a053c0e91526009453780a71446282c4b78a3900f61dfc55485a501ee0e9c27840f781d22a4c0128a6f014e288c5058ea10efe05847108899188a3e42053c02501d22a4c3bf80f7014e058207bc02501ee01ec2d280fb009e03a400c81a7168e005c7e6802501d200643bf8aa91ea2347c005867f149a29bc39c83cd08de3d642bd892f15921bbc8688257027653ba07dc025099d03de03d802514de03a4549877f0b3e29f495380f719e22a6a07bc07b0efe167c953802514fa03a45378a93155219fc79e8a891ea2347c2408d1280f701ec07b826b01f6288a135c02504d63d441ebc77f0793058401280e91526029e0538a6e84d709ac136877f073727ac005426b84da03dc03d8a4d004a03a43bf8aa914720f243a6826b15120e6c9c583a7a2d23e2a1cdc0251ea2002c3bf826d07ae45a4189ca7d15524a9c0d0426b8efe009453780e9152616ac053c0a704d503de18980f714450c4e0128a6f0efe13c40b0854701d22a4c54d862700f62aa45268ea104da09241d38a3906260e6c39b43a781d20f24985407b949a01ec50542638e020914486407b80f603de1e680251316133a03dc0e9152600945378ea10efe2aa4511804b12de28e42678f8b09be21dc6228b7b117e09ac7a8916900162d2453e402580f603dc012811f8cfe2ac2012c0f700f6136c591877f01d2009403d80f709b60d0c1db8bbf0b36282c549858f0b2a076c1a6811f074e005c30c8263210211fcaaa43a79446012ca2f8ee1047e122c5af83a689b703dc03d80250b36136c234d2570b1e16540ed846889b70094526877f155203a407b859b00f64d3426d81d10b062fe42ca85c90a56387a26dca3901d21dfc554934d15261fc4511802514160e8407b859b00f6136c07e85950b0713247d444db944603dc2cd802514161dfc02590231daa03242b882cd8916193430e4151868e024207bc77f14fa01ec0128a0b01d24a9c07b8a230cfe0f3402784b5018629340838151068a28e42c5839d047e0e1478d884082a3293433f877f1552002c68f8b491a9624bc2598d072265030e1a180c281ef09b43bf92a714fa01ec0128a0b15521ce416686ef088603dc26d8a4d0742041c29b8a5f03a2257c28089a702a21aba29bcd091e6503de3bf8aa914fa4a9c16686ff0e0209b407b8a4d09b70d2c1a1901e81ef29f43bf81610a9a09b40128a0b254e2aa40748a9312ea0de41d0810711ea03dc47f88a1086a2fcc394834514721fc4447836707c7032c3db42cd804a282c1668a4d020e0e843bf8aa912ea0f8c4978d071852160c2bf85790aa2153c1228241128e1e2425c872887c71dfca2e42cd81d200943bf8aa904aa1da4505892f126237b46d78f91247e1cac24584b325f2245c30b425582c2446c49981f19afe436203dc77f00f603a454d8aa90f723cea03dca9b004a03a43bf90ef0b3601ec342804195620d3412a8db3008230542508fe123da4fac0f882ed0eed09562cd84da80f71dfc54d90ef0b3600940748a931552)) (q (ReplayFast.packedGroup 6 0x5d45438403174a100c0ba8a87044e2a0c4b08bc50e7a24245bd80351a4a1c34384887c8a5714f47668618844f089c38892d7041a160449c4227951605d4543834d148614ac544857b074a0e8c1cf8a01143228bc20d822704c115ee545834d148605d41a88a55150e15ec39f890916f62b645a4806714e608fc6dc89388af705d45438941151514ae279850d86a22952279c42d080605d454389611fd225f439f85f112122dec56c90c71359136ea2f8c88899f100c63f44afa4ae163a255c1210b31120602687890f490ca639e890b17de54844888daf11c23684359912b0d2a1cb47059499292222720eec32903ba14f400b447596fa3e0a22fc44108bd11be39f891317d20504640446987e62e0a201c40302ea2a1c2348a1907461412234c40308d229941dd8a8104660ef44858b8b178a1d543a883f30d6249bc391865888d305d42018a8708d2290c1d28a0115fe370454044698686100e0ba8a87145e0e7c5178175150e100c52144378c8a0d643a9442394aa411448583bc88070d2c09e8a5487bb335c39243d7833a100a1e6c72d1b9e1e2a1e4c78f0fdd0f1e3198784877705d46e08a8686a724245cb900f211d0c8e540801315290b3e19182ce81bf0efc06f42cd922635fc1159005137109565ba895e83d70b2400b407980f229240038a4b1b2604ca09ac90b111a2f143a8868f0c2101e603c859d067a03560038d19149501e606a89f9026a291c0038a4b00f207ac68c42038ef21aa41f486a90d4e52bc106893f094a03142cc41eb8026290c2f485e5000e292c345855912a21df4526873b121624444898bc517e622343ab8c45161e35fc3a887550c4a1b3436581e70bfa01842c284d90ffe21bc4458709107213b499b8139026e22243c2822306ce16d40b888b4826b035450880071496169c09a867d148a1cec4858bc51a8204ca09ac711002644fc3388673226a161c26582571cee005c6d88b09223e01cc870890e81ab01e452280071496035435886d518fa293206ac079148a001c525826d01aa16744fc8ef100961d044888c451f22137424584b30ca61964343820f0e2219e411f8b5881ab001c525826d067a2b5c06a41338efa293206ac0132146290452190e927de12cc38883bb0cf101e63be800714963704526400789e6035400381352279001e09a877f000e29045278c83148d001e1eb8135040604cc03c83530efe07ac5278a47000e47041e442038efe293c09a8a470f02293460f83d680f304d41eb835300f21dfc2cd8a4f017a1c7c4ee41358406095403c8a1106a627e402587810efe293452780ab147e166c09a8a27059a137c26e848b096615c44d790ac859b21e46229045117e002c82b81d102e909563bf80d5149e0cf4520820304aa291436280ab147e06d44a88e5f0fb21bfc380817512ee1c240e8887d147909565278a410406025c03c867b276e292416683471fb209941a280691b762edc3778254859b01e433d8203012e043470d800b06a20992101c3d7078e035403c8a1106a6289c1018a4513f2012c4a8880910fe35fc7c884dd091612cc166833d0c390b362cd90a50b29080e1e380d5144e01e4508835313f2012c33d82030b362aac67e858d0966137443c904512be002a101c3c706a627e433d80791422012c19e8e1b059a080a1e3c0d5026a0cf41a989f900f2284402583c70cf60d1c8b584b3184e13721e3c135067a476c522439b81ae382209ac3530b3611a203cc0d50736290409a867f0e9e0f1c52286c50efe293c3ec8e5f02ea1bbc06b867100f201a493d8422878f02ac51f8135078e289c1a9839b14820cf433f804f0efe293c1e68b250c3a142c1ee817488473f9465443dd917622e48228b7b001631ec0e880d7002e3a7457a439b826a19fc55883d6826b0f741a9839b067a290479b813487bb291c1cd833d21463cec0098a4e87370f341eb8bbf0d021dfc3c08b1686a70f5c2d083dd0e8e1e043bf83530d02262c58b43538846289c3bf843706a60e6a21bc3dd086e19ec5228423144e284452480d718c10d4e1ee83d70f02293421b867b148a1b143bf8a4f06a61e5c52043538efe16847d48353099211fc4f0858e886f0f5c2118a270efe293c1ee8781148e2c5c03f800b19062904257877f0f02293c5268c0f1491108e1eb8aad07ae239c52280f107ba1d1c2d0898b148e189c8ad85711756122c55e8a4c87bb32d41ebca3f015603521e4ce5b1e750eee10486a8874f15bc2b680ef094e0cea1c7caa5149a363450542a3978a22348d240df868a08cc84683430cae1ac428d8f59271a12948a5848509060324a82804f229a108c15185c515e219c411f94f90dde1c4406f83a7077632945368a3f13fa0e3c53843a7949a282c5528a5f074e2aa21ddc3bb149e28343ac8aa687772c745218a87140229541d3c42d071f0e94486437f8e32183a189c05f21aa3e3c3638b730c3a0c2c2f482f7866e0aee044882a84d72c7c54d422b922635fc4848b7b1bc501a6a9b8068830f0874a9c416189da254a074c62701d1045e3e785e50bd203d6394810f20b503a62a386c51c85038e886861c81571dfc05580e300d603a40b080f50696045a07ac0ab01c601ac07a80e901ce1da480089771ace061a0b0c55909e205840ba41178ab2038c07484f116e203d4005810d0d02467a074c0ab0ab2) (q (ReplayFast.packedGroup 6 0x17c42f981cf14aa01fc21680671e66431c13687290e4a1f845b28465a1e600f20e7c0a5150217843be8ef902ea2a1c39f89111b5e2a2c0e78a8505a61c6a052c5e10efa3be42328175150e00dc517873f12122dec4888daf12162fcc545874f12c211a452180a507aa073c54282d312be1cac45884a50d622c2c12340a581ca2a0c3be8a8b02ea2a1c01b88c3014a19f456582d288d30394541877d1df22a2c01b834b1f96230a232c03701ca2a0c3be8ef9151629942328a8508d22a042798a431f96043432e44f394ca05d45438037145e1cfc4848ad916f6242c5f98b8b0be217cc4b090c70e521c943e884f30e6a18dc31a95230f661e240698d6305ca0d92279c88514ca23845f985f10be617b42f089611b06223c2a4883f09e604ac0878383070a1d9c87c44f394ca00dc517817514023a44a9c80fd03ea0e12234ca6502ea2a1c01b8a2f0e7e2444622890b1716258431489d1111d1196232877d1df111960728a83006e28bc3be8a8b08ca0ca45218a55084601fa232c037145e03945418175150e178439f890915b22dec4888c451516073c52a807f1592019c5da86ef047e12cc9248dc31501108e12e8db91e8a430430b8121242a4872194cefb0bc207640e7c41101ca2a0c0ba8a87006e28bc1cf8227039e13244af41cf873e163c2cc80fd0e7e242456c8385047e19e40e781d302320fc416186a1186638b42d44227884e117c48e8db881cb03945448175150e0ca4532842307aa196c4b0873b122224245878b7b044e2a1431786f125a21df45458ce3262a34942f983111372229488a4227865205d454380e51512089c2118037145e1df45458d45151629940ba8a870e76242456c890b1716196c4b085e10be617c42328a8112be1b54239861b069640442cc8a4301fa0e7c4e5446594ca05d45438961089d089e0728a891196089a194c0e51512196c01f842303b205d45438037145e039454484230cb61df4542862f15161be41ea8961073e00bc39e83291e962dfc48589110be617c42198bf31b5e2c3c0448e7310921ffc45886b90446091a227c49b0c4e1cec66f890b043e085c4ea43298c4e1bc4194442381ca2a243be8422887b22c426c4423806e05d45438a55021a09b4545873b122224246d78b7b0e1a00d469280890df241d2072c037145e039421143bd8f2a18921ddc3ff13ad09f61ff86cd202903960ba8a87006e28bc201873d12162f140728a65178e244c6bf8911161e258478b894b0a5a136412d827d106a0d2c7398a4284fb2e2c447855f0c6618c4152425b8df610f2072c0e5006e28bc0ba8a8708061cf44858bc51296244c6bf882f0df6258412d86cb08c9096e0ba8a8708063522072c0e504da05d45438037145e100c39e890915b224446d7890b178a1cc440d894b105e100c4b0878b060e0c241c081d881cb0f5450c80e503b30d2c52140e582ea2a1c01b8a2f08061cf44848ad912222c3c4858bf312c24c4c1248865047a0e041c28a851502071407283d91ce600bc31881d9192a1ac436585850f0a02bc05884a5268d08b607f8918817310cc8d0403781722a240ba8a8708060d0c39f890b178a0d1452a822d150a096c54183bb15021d443588a4312122dec7bb8a8b17163d6401b8a6508d209f432c86550916158c34380c924dd09f63588175274608cc343806c806f3d641168a8504b62a0c05c8a8902ea2a1c20183430e7e24444078a43094a0474573865909fa13dc107836d06e60dc4119803700ea15cc50c81ab049230b413e425b81722a241a18a43077a02e45448175150e100c1a1873f122635fc4848ad9148608b4542825b047e20b4144ce3f1ced096e1a180b9151205d454384030e7e242c5c5825b14ca0a245bb80c916e229cc1168a850e2211a44848b9721fe19cc2598b39128615f42f080fd078239dc2d191fd08c6527a144c0b9045a2a145448175150e100c1a1873f122635fc4848ad9148618742f08e77089e20b4226823f1b72005a12dc22d150a02e45448175150e100c1a1873f122635fc4848ad91222203c4858bc5148625842ac84f30e223d641a28473134e295443e825b0aea492c90e84c9140208fc41683851cee03fc2f0860f0f8e1dd431193c7111e04c450c81f90501096e1168a8501ca0d147ac871101722a240ba8a8708060d0c39f890915b2290c282825b21fe19c427b823f23e220b41c28e771d6e1854130828922dd14163888487098e1abc4878ee30c1a185482f44f381722a241a18a43077b2a2c2798ac281730d0c3be8175150e08b454283bd0a0a022c39d89131afe242456c8b7b1216213c5218a8b0c3a17cc2f88625068a295405c8f9b085a1bbc39486a90fc20aa41ed803d03363ccc1d287948a0b1df452183bd02ea2a1c50c83a30e86242456c8b7b15160d1452a8b4914e605d45438a1907460d1492b8bb514a9133e0588788877b1df45458a830df205d4543834501710b063608d48845b05d4543822d1512100c35a8d48845b14141ab8227077a24245bd8f831589089e3be8a8a81cb0394540822707762a22113c34d0efa0ef44848b7b1516089c5418a431eee1432072c0e506a229541168347145d08b60ba8a870efa133c54440e58a1a2a2c113857b15121f4c07282c1045a00442538c6a81cb2a2c2bd8a89044e1f4c16083d502ea2a1c0728a2e8af7) (ReplayFast.packedGroup 6 0x6400e839a817f1dfc128407780ee0276055850480ef1dfc073801d14d6303c28240538f02382400c401d80a61dfc07386f90f020064055801d057e0d2c0298c17000e28544ac8f51006e42f43b4892f125a340c3338d0d0e6a01da029c781003202ac00e82bf1ea200dc1a58a690efe039c029867b027602743778c250d623f54241895e813b19ec6dd8ac104124384357405386a200743c08019015629a4533834b057e014c04b8265017e02748ed40bf803a1e0400c8f51006e1dfc073895f243a1bbc3628c2480a71e0400c80ab003a0afc7a8834b03121dfc4af84c9017e014c04d840a83131e0400c80ab003a0afc7a8803706962dc404e818905922e548d1818b8d6213844634189802e099438986790a6632bc738417d84120c941f840bf8c32014e2c785990b3e150200ec95f00a60d3c1f780bf0d5a121400e90931f29007602983ef017e1ab424284f709c22afc1a2816509ca00dc00e81890dde17743bd80e71df216cc4108768817f0d3c02983ef017e424c567851d0d6200740c486ef003202742ee8f7505f502fe1a28053017e15cc2b681a3179502fe02983e7068a0d4400e8189069e128425280bf00ea0be40be856f23b232d495781cb035a062a0bec05307ce0d3c2d08e5902f906b67558b0682fb1d2423840bf80de1e04376405383120d3c4af834500a61a841f882ff226e2bdc05f84a1094a1bb205fc5730ada06b45e54053869e257c1a880bf03a205f42b88573028e1684029417d89420bac03a4053957e006400e809d069605f41a281890dde0d3c2b285dd17822bec27b93d918b614ec269871101ce104c02941d1869e06244af8abf017e0d148ec85a103a2095416182c90d4a01d42508c5b0efe14ec65a86690e4d09561f886ad165a12142b641d18692051e3b08e671c5902fe1a7818912be00741a580bf035a06bc07781a907e209543b1817d05921a940e884a5028e014e00c809d0dde001c073861303be32fc389876900a60d0457441d1869e062400e8c5b0a76134c00b8711098d02fe1a7818912be02fc24286a5212615ca05fc18912be007435683e5017e074407590fd0e2e134c2448565050d074600e834b069e062405f85a102fa1ab40e883e527b21bbc07386131df20fa40d9841383c22ffa1f4c5650356316c0ef853b197d02fe0c4895f00de0074377856f1c5a06ac00c809d017e051c68b80e6828f1dc487e40bf803a0d2c56e812701321dfc1e7874d02c6014433f8bc2803b06241a58147003a257c2cd89af00e21294242848317f24f642ca858f1ab6097c08c853d0c3100764af8351028e007403a857b017e062425084f7068a316c5ce93d922ae4764264801702322ca41bf852a817f02fc27b945a803b051c2cd801d0ada0bae4af8485277100761a7859b028e007420982c300e6257c57285dc803b0b0c1f8895f27722b94243801c828f166c0c4834f087e1a848f6834512be0fc41f48075159e0be40a384fd0ae241b45e085b916520bac95644fd8b36120c2c785b91781051e2cd856d1c3e120c8368595028e4ab21f4c06f21260ec20c4c3e903a2257c0c4859b0af910fe28e843e898f184c0ef418987d20fbc4af8345069e0744164834b0f021dfc309857d0b4205f4286856923b201c40d481df002e13f43538c5b098e06244c1450d86960d3c1f482c303a2257c2be85a102fa1dfc30983ef059214342b985810d4e13dc27e807525d232fa2c0c34f0a1a15cc1a583e9058607444af857d0b4205f43bf86130f020fbc16486a30a3a316c03a81ab03be005c263818916851436286895e8afb1e044d3856d136e147428a86a68a1b1e044d341d185920b0c0e891c1002e0fbc85543e987d23c2c4af43e98a1a0fa41a7834512be1abc242856d0b42476483690708a1b0d3c849857d0d522b3c2ee43e98a1a0fa42bec51d0a2a1aaa1f4c34f0a1a424c1f4450d8ae61c7caab43e992be460c4d385dd0ae50d3e1f5895f088a039c3c0801908be143401b84fd07d21abc35686ef069d15ee2cd90268a1b117c60884ff2382171c0ee94d28a0b1e0400c41538306054a279c53f002d13a63c0801901560afa272c56d179615ca201c77d04a2179c01b85e108221d8c70285c08653002c52e425181ce2a9a0b4c4e909ca05a20eccf8f09b1020610e89df0c7e0d8c0ce89b0801b09440fd800d192100265ae808100121e4a0bad49b18a503963b183f324cd024e3ae8092814b1d8c049c6a9058638b201bc175150e00dc51780931512100c194873f121624448228daf14aa039454280a5151611143bc86ef1c4d02963b280a481cb00dc5178093151205d4543840301ca2a0c194873f1216411452a8469014b024c5448175150e100c39f890b178a3c5c0528a8b0be6024c5448037145e05d454384030e7e242c5e2894b12122dec872882f208a29544b0852d0e5239040ec4469888a39da194c5e101490b4e4af828f899219e489f828f27e5073e0cc83648127024c052c1751a322a1a03ec07d08e1024e2f0877d1df2024c0728a83006e28bc0ba8a87073e0ea41d58a431432280412e811b2476485c2cc40938efa3be45458175150e00dc51780a51502073c52182d31432043410e8a550652024a169c0e5150605d45438423150a0b4c82e41cf82ea2a1c01b8a2f01ca1cfc4848ad916f6242c427877d1516)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13e627c80368af708140bb402b804213248b540038056000a110c5ed215d016602c82208083151c020456b8de22f42000c0010f99006e00d8172803300640b942638866098a031c3a300c515a689689bc8acb423c07b453387aa5042297c99302e5114622880f688b31164194452ba51605ca28ed123022d0a960398c42805300a4152410590160412288cdcb1bc914366b880c28a1700ac4d4419f840a067a282c51317910ee61df8b00858b19f416241dd8772077227ecb9f03b50f4617383d089e31b6435d44e99c66045a272d48b0651134e9dd80aa898f4e2407b44b5a68a0ca2250d32904a111ae5a0828683bb046c0ee44618b7e00da0eec25d072e185c264921d03ba1662209c5c7006d096608d8258881703cc0354007800e40d21c7c007071d0fb600386e68363001c0d843e9800e22021f3c00716cd04a6003812887cb001c74843d3800e17ba0dec00703790f3e0038f628387001c0e143c3800e2f3a1dbc0070ee50e6e00383ec870f001c43a434f800e547a1a4c00729d90d060039372864b001c9a1431d800e4df217dc00725a90be6003937085d7001c1c342b5800e267a157c0070b450a1e0038a2083b7001c4b841b9800e2a7a0d3c00707a5060e0038a4a82ef001c3c14173800e2a920a9c0070b4d045e0038a7a81f7001c2d440f7800e29b2073c007146d03760038a0881af001c34340c3800e2a6205fc0070d0502ae0038a90814f001c344409f937e3eca00dd2ed003501a60348670813b1534721406ba24a15ca00ec007175a03842d4401b94fa2b5c87440199536354c5494015800e2c62009d20d24bd002e5068aa904a20d2c527834514764ca40058a950822004c38f91be802703240778bcd0ec615ac297400b9476094431d8a0d155215d44bc800b0b9600dc0a1873d1546242c48486b30c523d6c56c8cd3042e223c2aa8789022e3612005c59d04a2165c2b680c901de122c59f8d4d0d35001e39c80bf0032001c00a801d001610b43b689331afe004c82b80368027006c1a1801d0026039c00a800b000e014e68a8ec680330d0c00d401580a6006c1e1801d0bc200645df90730efe039c2f3803724ae005200cc78100d60062029c78100a61ce400c80ab14ce1b1404e8a63013e09440098e85006d027e00c80ab013a298c035805314ce1b144ac801b003a002c3b28e5f01ae1c0437986ff013e069c50a86d112ee1d4c43e8957014e20543848c03125e24b44998df71852213c6bf8623036e06e41f0857f20323de204fc01900a602ac53386c50ea234f4595409d813a006402980ab14ce1b1400d801d00161dfc073809f16a6001c71780d703b61d445f3817680a7027400d801d0f02006405589590efe039c06195290a2219ec50a84f114d20d0c01b90bd0df205dc029892f125a1b2c6818243055d030e3c0801901561dfc0738a63190629a406e803701f64edc535409d813a1ce405f85050eca006c00e80c3165622e45bd834302ed030e4fe89590036007400584f1018624bc4968931126637b45e28daf1afe21f407b806b14c61694311914103ca2854025905320ca1c2207bc74f0036076c99a8a6a81871d3c00d801d001603dc0ed80d71592030a07bc01b003a002c0358ec701870d0c003401b8f02006a020c5e70c3a22f444b8e2120b228c200dc041003a002c00c80ab1456006c0358c38803700740058019008202ac5159045117620ec3bf80e70036030c44a80f713fa001c312839d1e6604b445440c380820064055877f05f102f6137893a8083030c05e801b050e060c33f877f02a61e0407380070082006208fcc9f0e55030e3bf801b003a002c08f810c817b006c00e800b0cf61dfc05e8ab1021902f63c0801900d6007400580bd187228b205ec01b0cf632d43c080190efe039c0208007003a002c061807f276e28d405e803701bb142c82b404180d6006c00e800b1d8e24bc4968d071852411451689f722763bca00dc2eb003a006c06e82fb002a01045db85b710f5010606e82eb003a004c07384f105f600547e6831d0f0200640058b89056a411449694110082046c4df40dd85d6004c3c0801901ce01ac06e8a2d190628ca06ec7810032007461c800a817b00745dc80dd02e5006e17587810032004c073801d00160c7400d8fb7208e4b9200dc2eb09e2166c17d8ad3003655a41e780bc85f70bac00980e709e2007417d431d85d6004c0738781003213c400e85e100d6005417dccb5177e2ac41db89dc85f3007498842eb806e0074005877f01ce179c3c0801905d630e451942eb8efe039c7ed8036813f0064055809e856b00747d342af911a2f1400e800b1dda24d42c288890b621d5c4bd4287803a42ec00540c381ce0edc2ba81830cfe097425a804f18c6030c2de84611b9611ac01b4265841e0d8a12ac97b0b650816009803683a3163c568859483971a5c1578694827712cc61540778be226aa00ec7810032007409d80770efe039c035947c835b08147094189863a0ad209dc7810276007497c839b003104ee09d84e9013a04ec03b801d0696001c5358a69142a4c4c46b8bc51af2141209dc59b12be0084252901d135e04ec0d68781031106b6039843f17ed062603b801d0bba0f3c00d413b8b36257c2528571135e0d148ec407782761ac40c480770e3e3f520c4c13b003a3ad4282413b8f02) (ReplayFast.packedGroup 6 0x104c2c780fd0f76053c0a583eb08e20cb439888f3112e341c0f1898887bf257c32c848909f6166c22f829a83830a1c07b81db0a8e179c30e88bd117622fc45c8897111a36bc5bd9523205216bc6f7876f038227021b5c4130b52145466042ed80fe0ace2d680ab000e19f435885cd0ca6122c2738173004203dc0dc819317aa24bc44b82b3065230cc28c80751292167a159c1b90d6216b401080070b9a05cc0c98bd5125e20c444b80ab0cfa1954107865309161adc35c816701ce03dc0ed8f550b0a1e9c15982ed17a654e408b8fcb03050bb604d81db0b0a1e9c4978ded0eca19f4136804d09ae12ccaa442b383721d945ea892f1062083c07b80ab0cfa09b40d681832a7201340dc8bd50916388c49741ad84ba2bf20c9c0ab09ce19f432a8653084e064c04d81ad05660ca4216818304ba54ca159cc3321263a5a0c9c0ab0cfa194c0c98483263a317c7e58c3303060956216832883271d94055867d2a91001e35885ad0156008412a836b032606e406180f707be001c20887630b3e162c03a823128b20a942ef82378cb20fbc9af8412800f00841b581b901ee030c0c9834501ce001c0b982370c5e076c159892d219e34943fd84330dca1c24394888b13d220bc20080db1242248c4188fa50fee23941b4883f03ee3242159c6c10d86076c5e28f6f105e27a429688350566433c69287fb08661ca2159c92f1a0639ca0c9c5ad0156008412a836b000e030c07b81b906520bb40c186110c5e2b244968d83109e24bc3fb8fa51a0e10b40ed86b90d6e138c71d83db05620acc41a87850c2a23140c9842e89c710b435883f30ec6167c2c5807504620a9415483e1032e18543ef8835007a09347f1442f8be22ffa176c329004209541b581b9000e184407b80c30d620f7c1bc826d0c5e1ae435b84e30a96152427a8e69125e24b449988311a06213c4708d7f0686039c2e782b30d3a0bb4218842f0bae148c4e342ed8c0a0f6c2be85810bbe0fcc7a282ed04b2440c3b145d78dca0f4c4458d9489eb18bc2f085f30be213d4867892d109e23842f7860489eb17c42f9862f085e1ebc38483d3110a208c159833719222384478873089c718bc3fb8f3111e624bc2f985f11f361c2441184e286d706e4061860901ed095612a832906960daa1efc11707d2519a1b5c25506520a1c0dc80c30c5e001c01080f7030609241b5843508662ecc3cc87870a8e152c2a485450be2235c46f87290e4a0f4c5f988e1108622143e88c9103ee0d1407381b1070a54e4087436b850e030c0c192f70371095614381b90186001c12a87651f650086010861084ab379c0c14189861a0622100c4a50ca50086358802108221d8c2c68443040108de1a58182804306e42d680ab0d6209541ef80c3088613d42f380ab0ec60fcc20d841d1746039c25386530cb219f41078237004215cc92280c90ed206c41b544f586521d8c1f9841b1746039c25385730ca6196406485dd0cfa083c27a9245030606c41b58f8287bf09542d680ab03721ac41ef876308362e8c20f84a70ae6177427a85d701ba3d3c94d81168baf04ac64580c087bf179c0dc87030c5e196c12a832903b61ac43b18fb707e61ae435b8f3107be24b212ac3290b5a02ac0dc8e2d21ce039c35882550186139c5fd828689cf19f46b642558b1a179c71682d521ce039c0ed862f0e061adc671892d109e22344708255111e1a4427383df0bae0fdc3ce461981e21f72305c59f0c15185635c86b709b1184e1f487e704a118462e681728c1b1384230460b8b1601d2304c5e70a8e3cc2302c3e10d3a059427084128bdf0ac415983d28bbf16042be80168b9f076c41f8835108e13649f083af1f2d16b631d85ce87bf223447083df0b5a09521efc88d109e0f7c34885b282a316742cc906d099205422eec46124da00da2eccf871c2248dc2d445d78b5a0f8212ac69d0b5e0acc2a982548ba329e435a8a7c8b9f06e435980aa8a5f14bc50545cd8d6a06e22e5c343024117262f082a28b8f18bc3828b6e8547151c15142458a9a31c2090c0e70e761df451c890b178a08143a886cb0eaa0ba44898d7f129a171c2f48121048a0c264eb8624848b1df451c890b178a1d544a7891282431df451c890b178a039c3aa89131afe048451383a51ad208142e385e9122635fc3be90d51472242c5e287510d961d541749357061228c44848ad90242289c4a688b50a5a26143948381047e093c1228a33141e1c4492445c79a32039a184c90b0efa2f146a08a388243039c225894d040a1cec485891112261df45e2884f1b5e35fc51c86250ea234643aa935721aa078417486cb0bc217a4781819b04961de490184d9116a005c377870902421cc418481df060a05941f041358a9a04d22e2c357075613948228a0a8b87151c85887548007000c39945c1866a238a02cc05b00b101062ac80408b7f132430d44bd897a26d2288d52d0a2116f603793c08b5716ac2ee45bb8b5617620c6c5ab0319063e2d5818e8b7316ac2eb45078b56141a281c5ab0a0516de2d58612806f171401b45a98b8200da07cc0f9006d169e7cf80368b4b16dc01b44fb89f600da2d1c5c9006d16862e680368b3f174401b459b8b7600da0bfc17f006d06160c280368b1b172c01b44f589ea00da2c5c5cf006d1606304803689ff13fc01b457d8c0a00da280c501006d)) (q (ReplayFast.packedGroup 6 0x2d601d88b3029e039a04dc0b50aea0bfc250809b073a04ac26986b1036209b41b487350bde047c0a184c7073615248b986430df21bfc468887f1b86137c261804d10e21e8a08fc39d013600ec26982ff0942033c1b4873501ce1ac41f6844325fe1cac08f88f311e223bc10b821f1bee23845bd86430d2e273c2928ce28bdf0bfc0bb438988be11c21b4c2ff02ee0e740d8803b01360bfc25080b502561ac413680cf06d221e4478892d0e561fec37f84430e12050c3d1839b20a10da61ce80b50136039c26986b1111e0f3c0a184c707360442163c017058e468a088cbef171641a47d740bd821604241e940b5873a0bfc25081b104da00ec04d84d301ce045c0ed86b1019e14c405a84350c0238c4085892f126237dc4188d07185236bc1c4891f02221be412988031002208c3998337017a0b843228369206e1eda298c6ff1abe17fa067c6b10e02357c72040b5873a0bfc25081b104da00ec04d84d301ce045c06781db02561ac438487290f92208c2bf85ef0a8a153c2a88789042e191446488d317de2dec41b88f10e6614c4170805b016a0da22f7c7f30fee2c146d7892f0c8a1ccc10f85308aff04ac394811703b61cd41e787b7159e04240c8879506b3045c1f48ab70c45033e0ed86b102e641bc2f78b7b15b22e5c71885ff1c821c24392872910462d940678359042e087c3a982530a622484725857f0fee153c2a883d28aff1cd43db810907121d9c2bf40cf8bfe1c2441181730d62033c4b5864907fe2fbc29888f10e65033e0b9812b0d62126424780cf00b6421c3ca89250bda40f2067c70903b613642008753124237dc418864506d218b40ed870907a6033c26c45ef9192246c47790870ea60d642008649093214b472f8733104a1c0419b42ff873a1ac410282ff0efa0cc6198817285ff026c1ce84d307320bfc263877d23a605ca17fc59d0efa05cc10280e70d6235047048921124624943778df71b5e35fc399832d05fe15f42138445089a0ca402a923d0ebe05ac061817102de0b5c2b489c88afb1de423885e11cad0bfe17f843f0dd9156e3138f2e8a1f07bc2cf80e0886f2fbc5e284368807151c637873a81c305fc1a881b301c2140401b439d836209b401d839f013604ac0908a3b09a60e743588c971ffe13d439d890916f624446228daf18061fec3b684e90a1e050c3d184c7009a2aea1cec03b073e026c26981339b8228e204dc09b02661b5401d839f024205da099c1330076026c1cf81211ffd04ce4f1809b813604ca1aecf830ed2100c194409b8efa05cc3588751124a35fc71f86b101360d240b98751124636bc1ae832d0ab61de21aec6b10362026c01d80e7073a03741a4835d02e615f40d280170a42030c8a285ada2ee0fb20d2c1ed1bae046417f81a503bd15f635881b1013600ec073839d01ba0d241ae81730dae145c28d83ed22ee030c29081e3002e375c4af84248a431c74a96435d82e60814198c751124a35fc86c811681371ac4099877d007604841cf8173073a03740ed82050a42026c3a889251afe436408b860f055603dc2ce8bd700aa164c49f853b098a030ca4d9177137606e2155c751124a35fc49088971246151c30e952319da157480891ab0c4a17a41ae835b091a1e540f489d70fd20cc43ba82ab0f8904ce09986d502ed04ce099803b01ce0e74250839907da110c0bb80d581ba1ac45e681ef01aa357c3b540d58dbe1ac421680d506520cb43ae872f08063a4a099c6b100760e7c0bb86d51ffe325a06ac427085a11c420783288077060c01d873b12122dec2be84a10eda04cc5138183075600ec2be84a101aa293439d890916f62f541f68bb1122635fc4858b8b116606c42f0833d0286131c2e7859f0b1618942d680750332236c98245cf9b0e118427c8ba28b5b17cc5ae86251f1a1e5206ac1830e7624245bd8b5d122635fc4858bc501aa20bc3b585f30e020ef22bec183144e1cec4898d7f12162f141d58951040a1df45268d19105e252c3a886250bd21b2c4eb443982fe16a201dc439030606c4136873b122224246d78b7b1a320aec01d44398306289c4a881b104da293439d890b122224245e290451b5e2dec417894b01aa072415d843910ba1d44365852c8a4708a432c43559fde0da2099c183026612842698a2712a206c4136873b121624444848bc51b5e2dec27a8355149a1db43628957210e20bc2f9850f09b10d560c18a270e7624245bd8911188a04cc25084d3075622cc0d8826d17aa2d741f68523067a17cc0a184c70936137c3b5804d0e020d52291cc47030513d639d890916f624446d784e39a320aee2f985f10ece1cc41719143057614c2099c1330306370426944d789f21182249c5e1284110be27f86a687df05fc01b43eb8bc6124a1d4c357075211aa176cab30cfa4c7432942b38eea1852139c0f90b51078e264848883830974860414f873a03720a5c487120900863be8250800f001c12885cd0efa05ca003c1b9000e0084073814b06520acc22183431eb2060c216828717aa24bc49889331a0e36bc6bf861d0bc20fa4264859901fa3f8c79982730e61052e010834501cd00861598007004206e43b285ad01561ac417683290b9a110c0b986b90d6e30cc0e086130ec2167c2c58357050e03dc0ed834b06a2060c0d8895f005613241ef848b0c9e4d7c98685df0b32) (ReplayFast.packedGroup 6 0x340c0cb8d7f2022036c3128305849e0b5e3f681e882e31be40ed868b0c5e001c79d872b0be623cc4788d031b0605c2155c0870186026c01f876307da001c2b5858c832f340c44b86f92022157c39a8f3b0be605c20b5c08701861be43a7803b01ce076c0d8826d085a3ddc717892f125a24c400388971a06213c6d7868b007e39cc39882e302d6131c1f083db032e0d6c0c081b79b9e158a0c0c78b11f61b4a0b5ce2f0e620b8c0038305066e1a2c7fa82b6823f1df4071c177010e05cc04d80e3088a05ac26986c5023e08140b983311c121bbc3bc81798386183a08fc08702e605ac26986c502ee038c222820501ce076c0d8826d07da0f3c3ed843711e235046558e090e662af448d82170dde1bdc37a83370932219c3bc8823104e1e2c2f087091112047c0db85b082d705dc071808702e6026c05a81b102d6030c2d681c3081a030c22282051b4e045c307877921fa07b408c877102f201d4155945b09ee148c0c042ab8a26128c8a4818083870b2438c86a882d705dc0718445010e026c0d885210cfa05ac003871101d639dc307806882d705dc102808702e606c429080e703b602d409583310ea22da449284c71afe070a071c08702e605dc1e980ab02d605d407186cd036214840738329208a22ec10281db016a04ac1988b69098e070e86a82aa82eb0c740b940e382ea06c4290808701ce0ca482288bb040a02d409590d9022e2da42638547123621344908831112e039c194904511760fe40ed8f552356038c31281c313ad05d60d8867d01363d220b5c08702e6039c194904511ae05dc102803b03b6026c0618175000e1b2c36686b502d60c3437786a905520b5c9cd430d8652411446b83f91ce60b5c9cd8c2f171a0c341bd842b102e26cc39442d786520fe442989270ea9093e73981710c621e120b8ce730cc6198412789a482d705bc0b581710a5a16144e48e730f0a18c425b866082eb021c061817301ce0ca482288f107f205dc10281db016a04ac8da8e0b124205d43af923d05ae0c3c1828e4a85af05c40b7883107f21ca439287cb0a9218cc0fb85c306a905d604380e7065205cc8da891b109a248482288f10186382c1e980ab11ae0fe40bb82050076076c04d80b5036209b41bd842908560f0c384872510460b5c9cd8171084a1bbc353893f0a9207cc31985c30f7e1fd407b820f0a9a42440ba81168a9322248048784884b39cc4d2866685af0aa435486ef1c960b5c19b43d3810e05cc0738329208a23c446b8177040a076c01d86c5236a248448d8df7084a030c47d8e0b0c4e2cbc6c587f5042e123c2aa878d07a610ac91e4425810e05cc3628e09010e039c19481730d8a46d448d884d124237dc31d83f902ee08140ed809b016a00ec0d883990dde10941f683cf230e3b2c3ed86f50d9e085c247897b247a10ac3fa855513891096073832902e61b148da8921112e411447888bb040a03ac354833105523884399875f01ee0cb4213859d0afa418402a8425278e121c28142578452095c14f44e9816e16d2206c33f081a0b0c571442f8d4e101e280895e880b1c0447b43019c821fec47b8768823f40fc41740e19c821fec3b486ff0f2902e6389842e810f00ec1cf812102ee038401d839f024228ec05a873b12122dec04380b915922d247ff814309d102e651d874f080a216472087fb21ca1992043c03b073e06c405a80e1098e048451d873b122635fc4848b7b122231146d7874f0172196c095826d1c02021c3778fff06020f5408f8671265e12cc4c74301836200ec1cf8121147609b405a812b01c202e432d874f0e7624446d78c4512122dec26389131afe380404386ff0e020c043328859080b101402d8406860300ec1cf812114761cec4848b7b0ff5021e56482e30e62101442a885b10b221c43d48829009a0cdc26f84dd010e373205cc0e100760e7c0908a3b1466400405c84d30e7641bc1cf890b122224245f78daf161e2dec6038c0d11f63ddc1bd8059080a1dbc42a85290be61c2205cc03b073e04840bb854907da0c0405c807500760e7c0908a3b200203841f98d871cca167a05cc03b073e048451d9001146602e41ce83ec817300ec1cf812114764004519894d0e7624444848b0f16f639cc7bb80b90ed628a41bd843506a2198c3338c210e4a18c42598785015e128c27b8488860306c401d839f024228ec80080e107e6026c19f8231060215241f682c3220e28a22a4c03b073e048451d900114660e7639d891112122c3c5bd92d106f61daa070c54909a60e74070803b073e048405a8fff0e76244c6bf813302863c0c30e4549873a06c401d839f024228ec2a4867d20011526070839d00760e7c0908fff159605da1cec03b073e1cec4848b7b0362048451d89111b5e09b41b4c76b05ff0aec3b4414f8b3a139c33e8e2d074d038639d803b073e131c0908a3b01362444622814f01c21bbc7ff90010d4e19c49af84b30ca6263a070d0d300760e7c5c18a3912122dec0908a3b159228a4208809b016a399417f836902fe167c2d480e10bc2338c1f6436980ea00ec1cf81b1024228ec5648a2908220e646ea94c285ff162c619414f898e047e01d81b1073e048451d890916f639044888c451b5e02d4095826d21ca1fec39280890f4e20ac026811f2002419a08fc1b10cfa2aec269409b813602d204ec09d022d))) (q (q (ReplayFast.packedGroup 6 0x329c44e89ce8c333ca451a46138e5218463d9883f2a4506264848b7b122236bc48588e1031118367ff8f031e9518262ff85f50c0b1c8426c45ff8a8e548a267cf4d14b1127639487090a5a26c424e8d8a805318ac01441899d760622138cb970a8a09c47d08aef17fa133a2fac5471e0d17be3db9114837f02dc0df8698887310e45e6418999c62f543799193039206222d8ca49138628fa165c4210d35004e0e187110b622c24165920b0025176633e94651b31073e1fb81ce8b873b5c52c45b18e221aa407580691fae19f487f8907041216be84886168b5b035c72743618daa1d8c1f991e3094e15cc0648360875b22244bd8819075a16122a0c5412705160e3638cba8afb1da437780a48ab706741b14541869a1b8a282c5830b1d0c1628285a908c21674182453984e24214082452782a641b4256856c8a4705fc25685730ada03bc0a9451f815606e41f48db48a2728c451a93f91d9513ce0bf8bcc85931a8416484f28a0b323423044fb8ada0e9c253864b23c901ee71c807a860b41b4182418983122c8227bc79513ae201417144d3952a29fc551854d222d12e63a18909172e17ec53f84b90bea3a8a263c4a10add12de4fd88f514a512b601b8f870b5112862ee85d90ad9124641190668133078c28380990a6a34e2242c5e30bce29fa240ca7521d62a32220cca30fb910be2f0860c80d303ac3888068885717842cc84258f7619bc2a043d3809e02fc15342d58c4e1bec5b74195800e1ac416a8dc9078616343b1819507e62e8c4308a8e8787179c7a542d587a6001c4b686b1081a2a3c36481950b1a0f0c16a83ed14b50656003873d12122dec0a8890b109e2fcc36386c912da1ac43b18c3307e6296c1b190e507da1ebc10b879d102e06545c6440d9b32139c2538e2d25850fb639e8b3f12120fdc5bd89b1006a3e6c872870885ab0f4c003896d0d6230cc1a5858d1c5a29242f382d509ce2a3c363873d167e24244898b7b1afe1884180819b0a590f4e00383570d6250746198d8f0b190f0e2f380070d8e1cf42fd8f4b1212244c3808b7b1afe05443108199037639b21b0c659041e0d821bdc5e90e510d6e1bd83550ba602ac1ad820504a20e540dc8db507d20f9c2898f4e872b01cc0389483159e104401d435b86f6174c038835b0372520c567877d082209441948395015e060a1cac073069a021430b437b8ba601cc30c841b078203c45788eb886b7174c1ad8f4f0efa122c28984a704a20f9c7d880aa86b70fa41aa832f01550d562e9877d0dbe129c6cc8c3305f50cbe6da802083473d7481785391a5905465d8858d03462e8c208841f0eda1dac60185e108c216a428984f91b8e15b42b98dc902a20c3a0d1c1a30ed90c6e01b8b1b07e10c362c6948307de14046be41a3976216343b185e10bda11842d48517061a052c187831b179a068c2b99315090a38449cf864b0a2249145bc431b8b1a16a42308e3918da15b42b9859d20da0d146e3815126290c3e5ea8a78861b1634a418d8703460c16636857283ab1634213876504e61db42f084610b52075496385730ade144c63681531746361c3b193151c22192c1ca936e84e71634619845f088209cc0a9856f068a41b42d48535006d09ce2c685df08c216a427d817f068a09cc5e68c8b00d507fe2c685e703fd02d606e80b5065e039a177cffd0b1d0b1e2018172857b4e8c2ee8376855313e435641d7846643720b5c03708c2075c6ed411f8dde10bc22140e38a021a9a056c21f0c89026e2a3855a810f36f4089403b817213e48a8803708c2075c1634039823e12840718087013602d401d80ad01ee00e461982a90ec62e8c0b581b9028613e43538037063611820b5c3290d1605aa154c11f0942021c071809b007230cc19480af007505ae00392fe815f179c029403981c6021c05680f7023e12840b5809b016a00ec0d88e2d0b1a139c2f384d31b6a06e40a181171c0222f445c8c2916f600e2056c11f0942021c0b580e3013600ec0d882ab015a167c2c58075015e0fb42218ae109ce02aa057c1b10076021c07382ab0b3e162c03a8559013602e40898329085a0af415480af09ce0e6c17740af810e026c01d82ab0b16167c03a80b902260ca40578ac885df24bc4968897109e158c1ad83da857b021c2ac803b013606c41529183041e08c437784d307362b24717892f125a37dc44b863d1ef6158a089c2c32772117c2cd8dfe815f00ec04380e7055606c42c58ba30b3e01d404d833f044a02e42ac81db016a1bbc35386a9212a4d7c28085a5057a0bbc19480af002e31ac76380350226134c1cd83e9080a1edc2cc90c9096620fc26a821721c50aae2f385470c3a22f445d88b9112e22345bd855d0b5e338c3b48301092e12342938efe815b05ac071809b036202b40718559023e1284043816b013600ec0d883ed08862b840558d9906ba30cc3b1935f125a0ca41f991dd006d02b62ac8c33017202b43b18ba3083a13e428f91510a0a496c256416b823e12840718087018605ac19484110556131c37c874f010e039c0ed80b5025600ec0d8826d02e20c140c088bd125e18740cbc2bb0ed5060637c830505c61cc418688971bda340c0cb90111ce6036c0c08dcf0922120426f43058df223cc47c88971a06065c6bf901101b6187431285f306090c3637c872b170a23cc47c85f3112e) (ReplayFast.packedGroup 6 0x1cec2f985e7034e3bc44898be9267e283c327816d143900be68c8041024e179c0d38a1502da393453489e7005d10565228a3f144e27e450880d90c7d0c6654686f90829089e800802f146505b62088ef1044e0d440be82b50e2a2c442ef818502da257a0bed16f0632542c0be46358f6e0202093c34500824aec4848b7b024e01042eec0a7007e00ac4af45bf947e29447bb8a6888cb3ddc0338f33085a119224ecc3714ae28f44fd8a590df223ec8e48059114a3fac24e4533894229e47c1833c8313242c5f786b30e4206221ceca5714520e462278a5882db1404209407b8e7e28fc25b8a50808301ec39d80fb12122dec0b68041068a50842f085e70bda07cc1c8859f0b160ee48a5941f27ba0f921c8caf10739010603d873b12162fbc0b6890916f603ec01c8041284233942f085f30bda16c40f9873b122231142c784b70966259a0f9d16314c5010603d804102da0afc0f9873b122635fc700916283e703ec0f9858b1a3217841f2858f0f76052c20941f39a3217842d487bb07c905b603d873b12122e5c5bd816d03e6363c1c884a128321bbc37c808b254214ca045c08b01c63d621c8cd8f03e605b41df807b0e7624245bd80fb009e122405f85bf0b3e162c1dc8075283e0e422dfc39d0bc25042244c08b15e24adc2448f5883e70d140b6c07b0e76244c6bf8909172e2dec4888b0f1b5e242c5c58bef04da13f4020808703e605b42508f9b21ca08ac3848e010c4a29d44ff81e713611286a009338862f5064299876725e505b65bd831709421be47bb816c8b6f0e545d144a180722b645bd831709424a8ca0091931f36019c4ad8725123e335a250cb9716f63b1c99c4317894228fa0f9c07b0082021c0f9859f0b162b3c03a8ba3067e089418b44898a0216fc24445a58b1e164c49f85958f76104a29cce19018a50ac2ca43179c3203141f285df0b4a4f620f9c07b0082021c0f98316896f15d44848b7b1fd22b2421685e10c6912865228a2713f203646c0431789fa1cec4848b7b01f60e742f08533062e295c514844f14a10e7623085a9127e4ec20f9c07b0082021c27e80390e76242456c8b7b1222311407d826d0cb60e545d18e1903a21d8ca4184b30322259c1ce846303e600d401c8f9b131e43943928b650f66094c1fa8067162627e2231c6dd018e030432e80370366177c351869f08c6436a043c4070b3e162c56780750586021a203c4112906101c1f740418e7624245bd8041057e32945d84315a8420cf429c9400851f179ca10407b84da01ec25080390e7e24245bd8315051e386425b81d50b1a00fc18282c90b024c242ef8b112646436a29cc42d02a112de01c873f122635fc4848ad916f624446d7890b17e613f42fd84b7148a28f451389f9062621440a8879d043e0fd44f944b7807217ec720895b0e521c242f384fd00723fa452b8a2913f60c4c9f0852d13622dcc10f82e113e50a3e03d803f09420c5420883d500721cfc4898d7f12122dec18685fb051e27e40a885e72026217c0f289b8851f257c11385e71e961bbc72b828e887f1edc321431580721cfc4848b9716f6242c0a98127062a0ec62c682c8862b00e48e38bb109720c543b383b1148a27e4520854d0a7241321d8cfe9096d0b262b6856f18da1772093c15308220c348e38bb10b6e1bbc2139095012602941d8856d0ade520c21f912507e231b40d485430906049c0ef82c8861b104418644a180f600fc20d83bf15e21634716873b1212244c5bd8d7f238e2ec421387671cae530a03dc6bb0d5600e439f890916f6244c6bf86c102a615bc03d868309411b062c683c31fba2ec203dcc330ada01ec2b746bb8d5600e439f890916f61aeca1086bf8bc2179c35ec58d06091aee39f89131afe24245bd89111b5e1aec82b858c8d7710441368c330d621cac0a882bb0c461bbc6e4842703c20b4a35ccce30bc2179c18246ab8e7609b448889091b5e2dec1a2942105760542235d34b08d51a965028f0514051a467c18a2687c31a44533439d994a2ebc51f42b19b9229ac5348ca5147e0e745bf41bf8eea18543c48785138a1c944c283f520b60ac41f08169037d11d601c8a35144e28a423a873e8d33287c7c18a108ac31a642b0463d807228cc51391712002198c5bf8d45039218f2350c49b15de1a664e680d3126d1a4e3a780d31ac60d9417284088d2329ac51582bf250d1a3e5358ca517a91a363148032885f338c21789ce8d0b151c44f46838d061cec4848b7b0d0a50842fb8a788d0b1bcc3424689a3b2185a343c4d30e861bcc4848b7b0d0b3e0c349468394c2296c51e8a53271e1bcc76f46818c6619fe3c480f48cf71e2433bc0f50c3f17a43ad861e81eb1f3c07a42b9849a0ae43e14673861623b2337cb8b0bfe2d1430243c78eae0f1c4474667900a23b21bdc5e506f5121e38880eb02ce1aa410490ff090e3d62330c4e119a9135e2f084d68cbb135c2d4859f00e9193e313873f12122dec4858d251d76445441f87288c9b084c66f40b38a8e2e2c05946498bbe04642cc460597de18143148ebb106a223a2afc6290d7e1922059c88d0abe02cc814464984361912320c83f111d18f6452888e8c0b1af43024635921624245bd8ad91e66002407e812b07c9135e2c584d68c431b5435486a7120e4d7c63540e1a7ee038430f44fd89fa253230dc8e117de)) (q (ReplayFast.packedGroup 6 0x2840869331262228a46ac8f072a461a8488a40a180c600e439e804100f609b439e890b17e62d8c4848ad916f6213c8728e4112b61c24394872510aa1f845b2846514521054528407b92122dec2f38bb11d8e02ec652404180721cf44858bf316c624245bd806321ca01040868a3d142609c4514404184da00e439e890916f60102031c411005e018c03d92bf01420f0439d89111212244c6d78b7b1afe1cc43b5832d084e3aba050c06300f62a3c52292bf12ca00bc09580391462028450d92bb1e96098c4858911121217842f685f30be24a8c5f78b8b1b5e2c3c56c87290e4a364498987d1151a04041f08fb9021e0e1412086108203167428240a1951e4afc136873f122224246d78b7b0ed6020615d8ce280f7018c03d834507aa00e495d890b17de02041f081010142049a080c90916f6242c01c8619017619bc524408180724aec4858bef17e62d8c4848b7b11c20f5404081010b1a10bc5248a3521ca09c2080c0390c3217ec6d08271149101ee1a2806307aa00e439e890916f601ec15f810114920624513410187aa1cf44848b7b020201ec15f80a18e7a242c5f98b6312122dec8728e410ff61c24372872910aa222c20a861b1469018e1a28105148a059450d83a312ca0f54017812b257628c4485891112122e2c5f98b0f16f62b64050830d08da02e45338a8d06321be44ec8e7304921cd43188063086610d461095230cfe1c2442a869281430f5405080bb14cd05960828a45005e0d1401c808707aa028415f80bb0e7d02860a18a7507861cfc38086ff1212244c5bd8e7b1afe0282082c16507aa00bc39e890b17e60d145b18105144e0b34186846d017228fc2278a46859b1cf44848b7b0bce2ec442f82cc820b00bc08283d508160c3423680b90635089e1138a0e86371cf44858bf316c624245bd8911161e439472087fb06361c24394863d10aa105205ccacf186602e42c5811300e911b6208850e882b2fcc5c58ebb107e548c88a86930f6d0c6e39e890b17e62d8c18d440b8e7a242c5f98b63122635fc4848b7b07aa17ec05d8e410ff6028418dca1504e228aa050c5e7082204ac2be8acf03220282138c73d12122dec7208ad9122236bc3a7879b043a18fc3849101033a215420482e113621cca082c10502cb0d1401c4105810e0406136873d12122dec27a8bb0817724245bd890b0bce02ca03dc26d008313d40a8402f80823bc4017807b01762e8467240bb805e01ec0208ef10e7a242c4848b7b284243942f380bb149228f45ea861b110a1eba05dc02f00f60104778873d12122deca1085f30bda179c872890b1c821b94445861b14b629e42168151096d01ee01780411de20c6c03d8a4514ae1d0c216890916fe2dec5468ec707c64a8a03dc041005e0c6c778873d12122dec03d8951147a3e6c01a90e50e5202ec51f8101067a09c452041019de21cf44848b7b21ca00d47cd872913f228444a88911161e36bc4858b8b17de0f8c52386f90c4e2dfc603864d1f1e016441f8feb0f3902ee03d80411de21cf44848b7b005e28f487280351f361ca438489f912a2244c6bf8b9712162fbc18d841b02da0cf452081050b1a1d8ca4186b10dba03cc75c857308da122c0d98643087e059439a9037020202ea082cb9727c2153482689b117fa04040828981087d05b620d84150bc2179c2c6840a80f70104778873d12262fa44848b9715b22dec485802f063605b499f807b094250640338f33085a2d2401a8009080a211407f8a170f6e0904320407b9de21cf4484891317d24cfc56c8b7b12222c3c6d7890b17162fbc2ba85130be617c41f1807b093a3e6c7bb80671e6610b456480090e52287412080ff107e17ba289cef10e7a24245bd841481671fec18087e1016505b60208ef10e7a24245cb8ad916f600bc18d8e4102a243943fd842d0e52255450989fb0a2650045298ef319d615e42a7855102d9144e20d84150bc223542f3840b8ec6520c230850108151056a0883e3814e433218dcef125760434485890914ae25545148a3d142627ec6fe8bf316f62b644a38acd21ca390438486350e5100be1a2802e82db09043c44081943e1bcc82e402f80824aec4858bef005e0204522812794925154513408180824aec4858bef005e244c6bf890916f624446d78bf317160f54778808107c213f430e85f30be2049c95f8a8f140628c450d876b01b236442198fb50c25049e4848b7b121623845f781271ffe4fe451a8513141e261c720869519a61a5c2af82130a49049e4858bf30312287c0c38a068103010495d890b17de00bc4848b9716f623845f984111de20544093860d09fa020454792a319c50206040858d0ec610bc3588a1f140e29e44ef85ed0e6a33aa093c127257e2a3c732858d0d71049e0a8842708222d8c040858d0ec610bc3588e390636287c51a8f8920da332a040c4350866179c30c85fb0786338c18087090962287c31f83e3010100be1a28041024e105468c8041024e1cec4858bf30bda00bc78192a314c6285c0c389fe805f3464020873b1216179c0d38911161e2e2c017865d140628c450d816d151a428463b465d805e3464020873b1216179c0d38ef10cba27dc4fa821d02da3564352465d805e3464020873b12162fcc2f385f1034e3bc44898be9267e24245bd8911161e390432e818702da18f232ecd190082) (q (ReplayFast.packedGroup 6 0xf0c2ca859080831b5433e8d9909ce10349ae820f008200e439f890915b2289c4fb8a2b00f6251c25b407b8176021c514404193e60fcc6c3851900ea363c2cf400d884600fa004c00906860032017c41b01e61634a41400d8012010403d800d257e2a3c1a58a57021a0344546802f25463512017c11b137e1cec73289110bbe2c3ca1e8598801b01ec020800906f200bc086826d01a2372470a81890e7639944858911121223845878b7b1f3600d48728fb70e4a1b942f692a116ca222c53c800d180d062608d89bf0e76399448885df1eba05b2068c1dd0e7624245bd80d118060c3a068c73b12122dec4888daf04da138a017c07b001200bc1a5941d14524cc431486b30752334a017c07b001201040688dc9005e417452d40d18696077452d94011a4d01ee004804100f628c40178a57021a2fec0688a8d0e761be46a28911121236bc5bd819681a307747548a7480f70104004834b00f6062408681f304da1cec485891317de35fc61b80d104260904950844f1e0509066a293ce81a31cec4848b7b122205b42f08d4501a229a20b6c11b161e31142cc84b302d9034608d89bf069a35143b68769084e1bbc9fd8ee301a21402109c90916f643947cd80350e12208c4888daf1c9a419a0f9c26d0256077439d89111212244c6228b7b1afe3e6c01a90e50e121e8c0268abb28dd071e12e87690dde071c33c418980f60024020834b12aa28a452881f307520e7439d89131afe062439d8911188a046c10986ef0e262c441e18f450b02484491d4213814e3a044b341f394a21cec4898d7f12aa0e440ee81899c02294a03dc00900820d2c39d890916f60544213807b021a00fc0b2c25d0382185c2bb92150a824e0c19c84831c5a48c203dc04102861cec4848b7b02a200241a590e5122635fc1bc940110be36dc4dc4041801201ec0208a031462299c0b28c7312122dec4858bf317160eac06c8f9b006a21448728b1307ea3674045c4970ac5010603d804100121cec4848b7b12162e2c5f78379069643940c48f9b006a1ca438488850482022c0f983ab128a281c304861a81171cec4848b7b006a43947cd8729110a242c5f98b8b16c6084c7cb808b0c0a281a120ca350c32186a109ca6b2a860f0c30d418989ca296c8fb81891451010603d873b12162fcc0048041021a0d2c2359331262227ec6888a288083002403d834b008107ce4fe83ab1455022e7cb80d916260fd43d840418e76242c5f78b8b12122dec0458c3712222c3c622816d096603ec39d890b17de2e2c4848b7b011601042f685f31cba500478192a114c627fc7cd83ab0c9d010639d890b17de2e2c4848b7b01161da46a2804120020eac502416d981a115453440418e76242c5f78b8b12122dec0458911161e1da43b68d45200239340208a0501b20fb46c0408b88460d2c04585ed1e06500453189ff01b236044ae83ab07d9022e211834d069609743b4876d0dde109c33c81c11fae426c771407b80f6280c5188c7312122dec0458a8f19c617842f386bd2545022e03d8009011604340b2c34b14ad022e01f80090696022a03dc02f00f60594235941d021a4cc46fd416584da1cec4888909122636bc5bd8d7f02a20aec30e410f85763eda03dc02f00f611ac01f808b8012108c39d8153121249145bd8151084e070409280970a821bbc73283b080f700bc00483790e7a24444848b0f16f60544872807b021a4cc450989fb0116133c69980631a89022e872815100120de4045940110be04164dc8e492025022e92284c91426029c8b28b5880f71cf44848b7b02a2109c0178009007e108c0e081530c2e049404b85410dde0f0c1d84041a1ca0de40208a59180e351418880638be626e2020c42706f2108c0e094010c2e049442f81b5137100be1a5800980c601040048ad519c900260208a4500c6295c216802f02560414093873b00f6311c48589090bda17cc5bd8ad927aa3ddc3778009151a022c1d18a1a820b0104522806314ae00bc01c810502861cec7f485f3096d04169518fe88083018c0178041020a043c39d890b122224245f78c4516f616c487294210d1e1fec72085e10bda114c39281f31f063ddc4398cd10966130c1a3859908e6526a087c105005e018c56a94210bce0282082c02f0082018c0958105024e1cec485891112122fbc5c58c4516f643940878a3d147e3e6c01a849b0e12137c3d1804d04f63f12087c063008200bc093873b12122dec8728911188a0414095807b07461fec72087090f4601340878b4915921bbc0b2808b014e433450b4165957616fa093c3c1083603c4130803f02023d6475c8647014e53cc36e86ad219a3f5a082c02f0082018c39e890b1212244c5c58b7b1afe0414872812712a228f451f8f9b006a126c3848d750ac618940cc89b0824f1cf44848b7b21ca2b644858b8b17de04ac03d87fb1c82049c3948165085a2d240048ac882cb25545288fc519f2084c41f41278e7a242456c8b7b12223114485884f21ca1fec72087290e121c943f087a316ca1194026810f95762942082c41b04c200fc080820702da029c323823922d63f5c3564101807e2eac57840a1862a16342ce84c68083018c01c873d121624245bd8bf316c601040508a3d144e28fc7cb8f9b006a439475d87b307ea087c1b140a18082018c01c873d12162fbc5f98b631716) (ReplayFast.packedGroup 6 0xe4050801d033a043439e89131afe06b60898621265e380406b8a530e2a19a43248b1082271b54203860b0b16044a0cec3cb010e1b54997873f0cfa24446228151032a361c3058231067e0894a0391ba82a3012414c84bb09bd028600e80091b1e163405083b5034601fc0878151021a50745098a2928021bcca1d41518012363c03f826d01420bcc39d8911121236bc5bd82ff02a102866c7800900fe0074087803917420282087c58d186613ec5e6859d0a4501fe2c680411b0e2e8c25384f916d9007600e834300fe043c235873f12262fa499f890916f624446228daf021a067400e834b283a4c4451489fb14261bcc67190e50f5617cc0f385c10e61043e004801d033a09b4027814b0e7624444848daf16f6043c98a419d80fe00740048d8f06960674235810d26221cfc4fd890b1222244c5c58daf17d2284c51480d912aa1a2c31d874f0c421bbc3d5872b036e079c17186d2833b0d2c36a83b3020a1b5402781951b0e065e305859f0b164c149af84a90d4e2f0c766853d1aaa104a0cacba3083a119c15484f912fe4e8c14e408586961b546c38ba3083a11749fd834d010904166e584230e260bb203fc00906ea01fa054c58d0b5241b423c407f820a11ac004801d00fe0d2c2c680a9248a1cfc25289090ae62dec83685a90bc2338ca0e410595aa01fc054800903aa0074027814b0b1a3edc2f093fb0b52129423d407f832a11ac2f380a9003a0de439f890916f60544872861910be01fc08241958bce02a400e800905e6350a0a5c3b30cfa2c940d640a9803a002436a804106ea02a4483814b0552163462c414b80121b540208375003a02a448386a90dde11ac1e140a98daa16ba03dc0d9029654e200fd0bf0131007600e8ef1003e1cfc48589111212244c5c58daf161e2dec5cb8be9267e01ec054834528421a3c87285ed0be6065408a8dc925924c547cd86990f5e2b2438489f9148e29241218d91107e3fac21e41958a6650820c4c60b1865045692b811481a30d1414740a980f6106c00f801d1de21cfc4848b9716f6002436a8d871b1e0d1430587a1046a501c7ac916f01c61bbc07d80d708fe5064250407b803e0074778873f12262fa499f8d7f12122dec4858bf300120434054807b0c3a17842f985f101a217b419e830f1e06294c4ff8a1714c610cc06c95391f6a04fc394820f107e3002068c01f003a3bc439f89131afe18742f0807b01a202a400f801d021a3bc439f891317d24cfc4848b7b12162fcc5c5817d284211d49888a3d13f6284c87285f31a2239043948219042218420bec95f0992045607d81d08153007400f810d00121b540548ef10e7e242c5f981150c16162c0898a1313f628a451e8911161e2e2c0be9311099e1be412486630e6a31da089c11309fe16f208acd87080e0fcc08a417d821a02ec9888a2913f6344406c814b841e236c63540bb880e167c05c40a98012007c00e8ef10e7e24245bd85e70ed21bbc310401f80120dd400e8ef10e7e2df400f80a9003a3bc439f815312122e5c05d858d0a4e15ba05dd1c70de612c452488f514f1007e054801d1de2002405d8dc90296163439f8911121236bc5878b7b003e338c2f080e1229e01fc348414b817602a400e8ef117420a0a05dc0a9003a069c778873f122224246d78b7b017616340ea814b284217842d4846120da1eec2b98599099638420a5c41106a2257c619817d0d62374490e40bb803a3bc439f890916f602a40d381510bce0f0c21394210dde10441a8817d243a257a054c03f003a3bc4004873f122635fc82b858d0b6e361a00ec009003a106c6d4823324de3d640408dc90152452c03881af13c60042054c441212102067ac841b24de08cc020904b2295007613680090c7600e400e80a901021cfc485890917162fcc4708b7b0176179c2f685f30be20cf47818a7913fe298c18784330de603644ed95390e121b9417287f91116088c2b1863703ee13ac34e413f8eba10e2040c0a9003a00e413681530e7e24444848daf16f60c5409f8dc901022f6209fc009081a1b848d4901d1af902a600e80390012010439f890b121222345bd8b97015204fc0438317094104fe2f386851a8a32b2054c0410cfa02a4043932e81531b542f391c70d0a1bbc09f40418daa103401f401d808202a405d85e1003a00e439f890916f60a0c06840e1882216a4279876281a303ec2d240bb80723612054c041003a372401c826d0e7e24444848daf16f60544040c081003f28d40ca872a803b00e439f89131afe415c00e80390e7e244c6bf890916f6002433e8041015208c430580bb08ea1044619895f0c3a2f3400f84c9085502ee004873f12122dec054820f12162fcc1b1836707e603243b18bcd0dbe10941f285e10b020a44a10814b07dd02a632a86570dc22f3430584ad0f7605fc24983e480f700e4054873e803b002433e804100721cfc4848b7b02a2109c03d822904620b3c1188e2d045210345e68651083e15b42b9906d003a0fc470c407b8caa195c37086df235212946609465284217842f3846080830024020803f00721cfc03d80bb041e08c4068407b92122dec5138a2b20022b2403d40d180721cfc4898d7f12122dec4858bf3171600241b1836707e606746c3860b1cca179c78780e11c9902ee004803f0daa31ac07d935f17861a9c377853d0a76))))) (q (q (q (ReplayFast.packedGroup 6 0xe402083cb14e21cfc4888913188a35fc0a381518daa044c020932f0cfa05440ca8d870c16167c30e93050bc24d7c62f8ab908263b346aa41478e7e244c6bf890915b22444587890b171625e42ff854723de157406990d50c3e122c6cc8a9d091a369c312867f266e1e52072c01d0daa00e40048a4f14762834639890b17162fcc03d8a7100fe010499381a708220d8471685d3058616f46de845f0a06051c8488e5905ea11c200ec00901ca1cec4858bef0c0e002400e845700122a540728a71003a28ec39d8911188a242c5c58bef12f2113c0c38a9d12e6108c53f40e581ca00740048a95147625e40b28aa30c521acc4ef8a250e76325c1b781bd16e61bdc10b821f03ba1a3419b8a7f1332208a0b2c0e5003a00241a59327007e03e60b28449088e2c442a040e5801228ec5068c7301f2002451d8a0d18e6244c6bf89111b5e242c5f783ab003a2a544bc818515461a6c6d0872106de122c10b81490b1a03942b98e390d110616004801d152a0d2c993800d030a06762c681530591061651d8a0d18e6244c6bf8909172e24445878daf12162fcc5f783ab12f209b4006831314fe15342fc90e9209a12cc07e8049153a189c8e58b55097e0faa024d38303821124588401d801228ec52780390682242c484891315b235fc024869b030a0b2c54a8aa30256122c5f78da10d662fcc4bc819b0b1a499c24c8d690039066e5dd8bef0d66331410b8f5b222e15342aa867a830b002454a804915460d044858bef030a270c53841858012283451d8a9500922a8c1a0890b17de1acc662821700721a6c24587211b42244c6bf89111b5e25e40a4858d01ca15cc71c906d23b216a401b85352231052618991171112402c2c2404980122a54024818514e2052451d8341122231144858bf317162fbc01c8979010e29847cb8186832f03f482d418793a2445478386a0830b05240048a3b0682242456c8911188a242c5f9803902860c34993826d079616345278979007e0e545d1876329061ac40c881ef01de06cc00e9279093213340ac414980120d044858b8b02923884538414980120d044898d7f021b050c068c4850c3901260048a9514760d044858bf3149e283402480d1144a4c9c0c3830d14e103460048a0d14760d0406880f994e22444622890b17162a544bc842113a24fa2068c04901431634043803f05920e540a98ba3060a1d8ca4185df0b0e386423187151dd101260048a0d14760d044898d7f12122e5c56c89111b5e242c5f98b8b0072293c47a93f714fe29c402485dd264d0126004826d152a0c4c3458979007e196c805801d0d9214b430e861f21aa0dec3338030803b325c5b988051d161e2a004c0490686002400e8049014203e439d8911121236bc5bd80d1068a50842f0841b0bda075402380d71b921cac3588763021a1952023c3c10836495c25790cd0b32011c0a4876306ee043611a860a81f3028400e8049083600246d4823324de0d1457f900701921cec5e682b1121619645c588da8143007402483c10836002436a8d8706ea018c39d890b12262e2c6bf8d8f0226182c3d0811d046a035c245935f18be120c55c83770d5a2c4406481ed0ac601f45c0946e80c70dd420d8d870daa36a411983451eb2401c635935f09462ae45e185bb1d9a14f46ed841280932b5402483790142363c00e800901f204341a58a130e7624444898daf1afe41940d68a5b19c62f54872806281f302840248d8f001209b404282f30ed21dac39d89111b5e0aea042c6d5022604140cb808480930284024810d00720074095873f12122dec07c9311142628f451490e50ff6066a07cc03901421cfc4898d7f12122dec4888b0f1b5e242c5f98049033a363c00e812b0012079c305858b0eba150c30e85e10bda17cc2f881f30de62f5421381f71832176c06b823b0caa09a448382f505360cac0c2859b01f2005c262853e83ef012401c80a10e7e24446d7890916f606744898d7f03ce187400e812b12162fcc2f985f103e6363c004875d171613f40fb8a2714563c0c7208c4b0e12257c1a886250c2a13240cc88db07bd07de024803901421cfc4888daf12122dec0ce89131afe187400e812b12162fcc2f985f103e62f5415d84fd021a07dc0cdc9131afe24446d7890b17e6066a0fbc6f30e7e24245bd8911188a36bc4858bf3001218ec3a78a3f142a159472087311162091c384827910d220e20f9c039146a287c535819ba0ca18943ca80db03360d920f3c4110072028439f890916f624446d7890b17e613f4024819d1b1e00740048c330d622f3409f819103de05fc51a8a1f14d61cac0d9906516e61bfc06483351f6a1ecc2f98d1883ab290453c8f8314a50126136819d007202846c780090e7e24444848daf16f60124a1085e103aa022c30586e109cd0756a1082bb2629022e33e925b0b5211849af93a71c32169a024c03901421cfc4848b7b09fa00741e5819d1b1e002415f808b0c161d742738231067e0a94a44829d0092079c51a8fb903a9079e67185e1046d07566e4873f12122b644888b0f188a36bc5248a971a321cc426e8e730be63a344d2408b81420afc20880390e7e24245bd890b171613f4136819d1b1e00740048c330d622f3409f819103de05fc51a81b3192e2dcc0648b3f0e020b84045878a835f30cc09fcce30bc204fa0cec0091b1e) (ReplayFast.packedGroup 6 0x182c11a8c0081db0f040f780ed02c5011e730804681cb007c004807d144a293c1d180650e7624245cb890b171629c40028979141a045453f8e510f7a348c7f585eb01c31cec4888c45101e012c33a85c109162dcc8d9828481a3002403e806514e22894201873b122635fc86a8a4f0746242456c8911188a36bc4bc90d914fe24f430e86250bc217a40cc80d1025613da068ca0d01f6012c667407d80120194538801f000a106c4bc826d068636a493783bf149e2a74064873b0806244448489131b5e31145878d7f02a22a8c6bb862f0e0e39cc4c8849080cb007c1ba8004803f00141a1800900ca29c454a8a4f003e28941d1873d122635fc4848ad912162e2c5f78979084211dc33a8d750ac61894363875b0332275a032c009149e007c51283a30e7a24446228005083601942c6876301a2283435881bd144a029c64b86ef00f903461308207047101f6025832080cb0024527801f144a0e8c39e8911161e019454e931300f901960048a4f003e28941d1800500ca28341a28127014e298455190cd0d0d01960048a4f003e28941d1873d12122e5c47a8a7f07c6001200fc009000a106c00f80d10e76242c5c5806514e2167c2c583b9019210842b140d188361634032caf10ec61ac40de401f8012007c53885470519007e0048a95000a019400f81bd0d6601f601f8aa280cb00140049253024e134a00fca4f141a22b439e8909172e23d40058a7e803b0b7c3c5400b95e23d642e985d509920ee42b381d0800b002c002800908ad002e002801d001228ec005801f00ca1cec485891117162fcc6d78b0f14e22a741368979010a2a8c6bb834b05c61cc457588b114c20c1c03e878b03ea3d52032c3b300fe163417c834b0346131c53080a90b12027c2ef401f801228ec00e800500162a744bc873b121624444848913171636bc5878b971afe43ac53f801f141a019453885470bfe404430e8625078e17a416b4065808234b48848aa2803f2a74136897927ee402c5388041154635dc57582e30e6222c45f5400b9b962acc7e586ef0a76325c35882ec800b002400e80e5003e0014005932715462894527803914761cf4488810f14e2244c6bf890915b231146d7890b17e62e2c09589791bde308c032861d0c4a1d6c045848b092e19644eb820f01b60d9a045c4d50ac614a406d879480cb1cf44888daf184637bc4848ad912162fcc20886b1179a1d7464b8b73032207bc0bf86f5036603241b38fb504de35843d9400b801203945518039149e28ec4bc826d001629c439f890b12222e2c6d78b0f00ca2a746bb87071ce601f639888b120ce0b8c411878b106a548a032c01d0cfa00e40048a3b00161cfc4848b9712162e2c5388005003e03945518a4f12f201f453f8e510f7a25cc068808b09ce1954305820f00ca1d8a045c0390e7e244c6bf812b0d621b8464b83530c161bdc045879518350346002801d003e0f2c06884e70311034620886b1179a1d745b981ef07de03841968535071101f633e925b007201f470c8b27018e083c118836b2202182c2c083f30ec600dc14886df198501f64888daf12162fcc3a783d512be44fc377872b11621ac47a482468017007c1e5800501ca0074004858d021e067c2ce82f90cfa10343588bcd16e6107c0f780ef065a2b7c2b98257094a169a002c01f025600240728aa31476293c01c874f00fa0014993873d0016244c2428f1a80fb25e4538854723de1cfc069890b1212244c7ad8ce915b235fc3c490d921aa19da002c00901ca2a8c527803912f21cec48589111212244c5878ad91afe001454e8d771ede1c1c6988e730c4a15543ad89a4800b002451d80e50e7624245cb8ad9149e2a8c4858f5b11c22234427801f025600e44bc807d14c2001453f8485097215348268109071633a43d681be800b007c072801d000a053a03ec73b122635fc3a7800b01a1007e0048039149e007451d8a0d18e6242c4898b8b17e62fa400f8165144a4c9c0d3804b0cea122c03e8a7113b654e424b81410f3e31da03ec4110b1a09cc3b18573179a41b40d4807d07e105960048a3b141a31cc4888b0f1b5e242c5f98b8b01ca293c00e863b12f209b40b28a7113b60364a9c820f05ca061454e8d771ce606dc11187f90ffe20d4a9185fc830b283451d8a7101b219f407d80570cae0bbc2458c8482cb09b400f8009147628346398911161e36bc4858bf301ca2a8c01c8a4f12f216340b28a9d1aee1c1c3fe873105c622c4358878b186621445304165803a1634004840d179a00140a98523033d007e0048a3b141a31cc4848b9712222c3c4858b8b01ca2a8c527801d11ea4fdc53f8a7102ca28949939313153a257c1a884a5003d05960048a3b18e6242c52780e515463d6c4898d7f12222c3c01c89792016059454e8d771ede1ff473985550565059600480e5003a28ec639890b17164fdc5388a4f12122e5c47a8a7f122635fc4888c4517e600e433e80051b321954245820f09be051e1b381370c49001600e867d0d621b845e691a9192e107c37785112a5a44fc6df80052419043633e9465081a1b7c04c895e81cb00e400e80090daa051c993873d022630cc4858b8b01ca29c42a3855d091631ac5b689070a2a36f42dd845f212503960048039028e1cf44898d7f003a4c9c089810d01c9051e072812b003a1b540048a3b149e)) (q (ReplayFast.packedGroup 6 0x10341ae8bcd125e24c42918d071b5e0ca426380670e5e054c11f832d079603bc563829e807f0014061804104da0ecc175814b058a2acc1cb9245009e053424181450ae1007e0028021000a02ac00f80c3001600148828116806f189c02c83cd0c85007e002800b0efa094428f801f0efa0014128834b0016045c01b80f900160ecc1a5825d009e0d340ce9245068630ec01f80fd024a3b7c04b86ef0a8100fe1a589bf009219a42a040378016007c002877d04a20fa4055811703b603dc1cd8545006e0d0c02380e6806f21e449681c6806b002c00280f707d2045c4508c29125e2d2419480b3010d007e002800b07d202ac00f832f0371007e00281830156002c08b81db0efa094400f812b006a0d6c0808ba3007200dc2c6830d0ec6520c19486b1019e03bc5a485370a6215cc497810b0212122c6fb843f0e5100de002800b07d2045c2a691e9000a002c08b812b006a00fc2a68d9b015618b43158037065202f476f88ff06b21bbc0dd857f014900fe219870113ca0c1c4864037969214dc4978931017a341c6d78701006100d6002800b07d202ac08b81db04da03dc1cd80350a8a0aac084808706522d24788892f126e37b43d19050803f1df400282510306002c08b80dd020e00d400f800515e20d1412a81fe803f00140c182510016045c06e8107006a0fa405580e7007202841c6904d1dbe0ca445086ef0126007a01ac0050016045c07b82ab1fee021c61482d10651002e00280350efa094400583431b520d140c180c306521be4717800700c60202005c0050efa094400580070372110c01b8005015600fc39583e711e2138447089ce807f36d40554037800a002c1e7877d04a2110c00380ab22e603da005c035006e00fc9298423001500de002803501ee00dc00280ab0186189c3be82510df202fc8b986b10686106c3b183bf03060aac305833f045e055201bc0050846060c07b80350efa09441558488806b1df402f800504a2003422181b9000e00dc7e580c300f603dc1a583290ad618bc03b872b11e623c44778fa50fee23845bd854b1f3600d42eb407b800a017c0068fcb01860ecc12884430372001c2b5872b0b1a23bc0d18b7b1ec202a201bc05f000a094400680e70072060c03d80f7006e015e061800502e206e201bc67d000a03dc0c1825124b60aac03e812b0796026c26480570182031ca4d823106d6182c2c38037095a05740f793a6813700140c1863b04a206e42219221047e03540c9890c80fb03dc06e80fb05de132402b8fa9041e0ca4688842d05b901ee002818300be094400684430372001c03d80c30ad61cac2c688ef16f60d7203dc05f001a19f403d859d029e0e9c37091a880f7017c027867d000a060c01c8251001a110c0dc800701ce0d5403d858d081a0cec1ae86e1126236bc397832d05420b3c03e8e19018e330401b407d84e605fc6ff407b800a037432d818304da110c0dc800703b6179c0868ce3065224bc4968931085a0e344188d0711c23d6c6d7838101fe040c428872f060e072c0fe827e80bf00140558251001a110c0dc805f15c203da02fc00504a200340dc800501561afc6da400d800a0034032805f000a0034128818300f603dc17d82ab022501ee002800d05f60014128805f00fe179c36a84111a2a15f202fc05f001a0014032c34b05f5017e00280e7001a0a1c055821d04a200e40c182fb0bba03dc02f80c30492189ca258c0680bf0014128800d05f6177407b8183055602ea006c00504a2003402f8423018601947ed808480cb0014128805f0846030c37c8379001a03dc13680ab0c4e01941a5832900fa01ec095811b075e027c42585df0f521664026813a80fb0014128805f01ce003407b8423018602ac032834b0652189c37c81db00f6046c04f917300ee177c36386c902da20cc4988f970f3a1daa03dc005001a03dc07380dd01b2094402f8423018602ac05f804f07660d3461d8dd9047e224c5998c0680bf001400680f704da1a2c12880e70072060c02f80c300fa0aac08983291eee24bc44b883100f604ac00281db0e9e060203dc0f700f6037203ec00504a2030c37c81db0156189c0328087065210b47bb890d125e24c41268df710621fdc6d795211f2e20d40ec40658bce026a02fc039001a001412880e700be1b5433e84e7226a019430585df0b9d01960c182ab01ed017e002818301ee09440ed80ab070e0aac043832900be2fbc5f98ebb008e3e5c39a88351362190a02fc83b10f224b4277404797de2e2c4478f072a461582006c03f000a050c00681830072037402080ab04a2039c05085e700be007c0ff875d0ec2187421688b906522dec2be401f97de001412885e7003e1cd42aa804700a60ca2023c00504a2104461994830d62064402380ad0ad1017e45d892d0c461da43b68ec703c21bbc213832908220b4a00fc00504a2179c0ed8bf3111a223c00f8329071a0e2c07f89370f6e26c4023401f800a09440ed874f07aa104461994830d62064402388570f6e007c824805f0811011e180892f1262341c6d78947080a1caa00fc7b70a5a032c10f8366800b1df40024009a1b229d2002c0050686002403e8a250e762444587801f000a293c0688047153a4c4c551811301ae1e82023c0d10012019403e873b121629c400f80050836039402880471ca20abc0768bcd0ec6) (ReplayFast.packedGroup 6 0x20bc2c2886d0a5a244c6bf890915b224446228daf1a3217a41bd825b1072189439881e113ae04c4196833308e2416c50d83b31489012658481eb0d51007e0008a3100462a3454a93cd000a2dfc549873d12122dec3b481c912162f144a589111b5e3494417881b003d00de11683848003001401180011aae2a6a000cd5700460084090800d000a156410280530d161cf44858bef2a4230dc4278bf30c4e00dc02e804914be2144447875700020eb2029c00525f2105c64b4049800a081439e890b122635fc4888b0f17e6189c1a58a4d11f600fc4478757042e15543c4837b19ee37ac59f40378e7a242c5f79521186e24445878daf0c4e08142ac80370d160124447855500ae1b1ca4c805280af1cf448587570c4e223c5f79521122635fc4888b0f109e2fcc29683ad266e000416a862503ca1ca201bc005186e2c3c6d7862725f2105ca4c89df006e198a024c00514be2fbca908627040a1a2c1a58a4d11f6223c2aa80490d8e014e4ef856921061cca024c6270b0a17f4444881d042e0ae201fc55b06cd008e0028023004200fc549812119020fe452b8e6108d100fe00280230c062a4a011c73d12162f146a080050e7a242c5f98b63122635fc4848ad90042048401f80230082482c5268047099653141444047a1fe4f1c11f860f18a90106002873d122635fc10290d914f9008e002826d0e7a244c6bf890915b224446d7890b17de081497c8023154219140198721042e15340a48a7d141607740cd8a4c807f001439e890b17de24446228021024208140068a230fe23684550871100823e24245863f0192011c05391bf007d011e0028909172e29f487484b3014e19c2020c00517de04845118da115421c4410286b101d61aa427080412416082415a4041800a223462b8a7c807f0014511852f170e48fa017c6cb1a910036002800d015605cc014d1d301ed00961e787f480230ffc10f9088801b00142288005001a00444b28a9314622a3439d827d0fd6242c5c58bc520223c5c2c28029040a0092014c547078d00964898d7f12ca14b412d890916f624446d78a950456439400fcd9d22861cc2008c00d003e004401082050a8e31245f78bc5210a30dc84382fc8023001400f800d12ea113c54d400d800a00345158a6f002200140068a6f1aae299a006c005001a2a4c5188029000a2a4c39f8c7f121611645e28bc712963c5c9778025152a0c8c23487110b9100964848b7b21ca08ac6ce8e4106962912006c005003e0034012802980720d2c09e8458804b355c006c005003e009401c83a90756282c0ee800c804b001400a89131afe242c4ba801f0af63aec4468bf31716151c8f785ff0cde17d486a8fb916760bf44c6849506c61e141fa87e3110e0582010c00502ed007e002813280230e7c09e91f6801b001439d890b1d424e2c0888aef111e421436386c90051002e20080db16c1001e28081e2800b007c00680210efa001c002837504a2009406e800b0bce135c1f3802f0b1a0044280806a804b0dd4093400b801a00843be800504a20d14194801f03063b1c4978d0706ea002c094842d050e0e8458183e3022d0086006841b003e002c0028183050e03dc010877d04a2001c36a8d87004a044c30587a1065204742458f5901c61bbc06b8ac9162224bc4998745036a225c6f68d7f0ac63e4430e8625033227c2012c77d000a094407b801f0556060a010c00501ee002c143801f03060034055877d04a200841948041004a030c01f83e9008d009637c8024808f007c002877d00420ca40c1805304a101063be825100160a1c0c187350a8a045c01f80c30df234147bb403f80160f8a010c3450019001e3be80050372001c00f8183001a09441a292ff065100363be8021000a002c128803f00821b5403f800d0bce045c2a6804905f5010601f800504a2008400f8183000e06e4221804119c60d742f3858c808324c46d78c4a807f0014128802101ce007c0c1800b050e00e4055803f001a0bec08b83e9061a153413180410c5618b40234049861a10443b1857d1c5a24b433093b8808f045c2a683e91b3602f479b90a88083104461f87f70d6224bc2be403f800a039c0058287015609440dc844318c100863be803f000a03dc00f818304a2010415580208083001400582fb000a06e4003825100824a3408b4041803e00141288041003e00140c180e701ee00fc12881b90556002c143803904c6001c0be895f06a204ac2648c4b11e623bc47c88971a0e37b45bd8d7f12b6338c0d7813f07be1894245808a808303dc02b8182807f1df400280ab01ee039c0058287003e060c0ed8251007e003408b83e905f6151411080dd055611b456780b9023e030c124915f180e324c219843511ae13044d08728807f001407b80e7003e002c01c8251079e001c14380ab043a110c7be8f7e806b154c2aa87890f1a05a41bd85b280430014005811305f5007e3be8343000a0194005c0050042002c002801f0372001408b83e9008d007e002803f01ee007c31d874f0daa00d4061867d020a060c1a782ab010d00d6005800507d200fc07b81170082060c01a8ee680831d9400f800b007e00141f48117010a3454627403f803e002c0028041037200fc08b85f7008f3454658403f803e1d940058005022e01040dc929b007e030c6d48039030619f422180070b1a))) (q (q (ReplayFast.packedGroup 6 0x17cc2f8873515b200da038c04d005600cc4598001004208140388a1d140a1434156890b14b22e2c9fb85ad14d101c60158033009a008410287651166000439e802f1a92320448589111212244c36686b508020fe44468b0f15b235fc27e90d500c218e42c2852d11161f9412d810101b603d473987570c3e222405b8784809b008410281210eca00ac01988b3009a1cfc5238a05017a242c488890912261b3435a86cb178a36bc56c8d7f105e435430f86670062274a026c03309fa0084102812104da00ac45980010c761cf40178d491902242c48889130d9a1ad420083f917e636bc6228b0f1afe435429684d90bfa01843d2882504b61f7c44187ff10de040483388390c4a4cdc0268223026e0d9a019c02b004204840198071143a0ab41a58a5880e30d2c235873d122635fc4888b0f12162fcc1028c8107f210046a486cd0d6200bc00080ef13f62554509852d09b2096c30b82430eae42443ba820f159900ce0108033024200ac01fc34b018d00ce010844b27f60d2c39e89131afe2444622890b17e604841028c8107f210046a486cd0d6200bc000863b005603bc4fd89550ab24244030820f10de051c41c402b805601c4040807700c6014c1d4873d1216242456c8b97006601f41248eb3070a07140108205007e01742a68b4d08fa223a01fc07100ee00cc03e802b0752018c39e890b004208143ab800100a62444587931300fe1f4c4848ad904920e1475989131afe2fcc0828575040a071403b807d010204ac00f808d007e0fdc86a8211167e02c433f408d885203e2019c02b00e201dc1d4873d12122e5c4888b0f00020ed401082050896023402e8033209a229c7af408d80c648ec1a6823f15d601fc3e9826680e304ac01580710042048410281b1016625a45238a1d0e7a0ab4046890912263524017823d14b22b646bf86b10d6a2a5c0828a770c3e275c5cd410583861114307877921fa07b408c895f03be47fc49f945a816700ac0388021024208143b281b10e7a3524640802f1222242448986cd08020fe46d78ad91afe041427e85fd0a5a218c12d90d91482285c759861f01650416015807103621cf44898d7f12122b644888b0f1216223409580210242081464083f90802352436686b5005e1d94000857501b613f486a80610c721614296888b0fca096c08080f51ce61d5c30f88890cfe02de27687290b6a02dc82d40f58b5a28fa06dc1b10e7a242456c89111b5e28f44aa8a130bfa09247598863070a07141ec80b3806210ea038c34b0056008409083a9089608141da80710e7e242c48480db208a2e5c4538a531ba63c4a038c44b191e48ec1938e98805704ac03880390042081409080f50102018c03e873d1216244448489130eae2c3c56c8b971afe00ac22280b3057e151c7dc888f21aa187c86c86808167081405990eb00b902ce2ce8d850bc2164c2c78779023212cc87e80b28057018c39e89131afe242456c890b17e608143ab8081025600ac00f8575020a01942a38fb9111e435430f8680820b0814095859d1b0a4354312861f0bc2073c2c981970f2903d607a83d50042048410280710072000431d826d025613f439f890b1222244c5e28c451afe20bc3a8894b1af2435436580610c721614437888b0fca1e9c026883902031cfc485888d1716151c8f7855d12a60e4c27640f98c3a17941de40f5804204841028071025600ac2ba8121040a00e427e873f1a92242c4848913178a22348228ad91afe20bc4a58d79147a296430f90d50d961d5c030852d11161ca407a84ed20b61554274407180420814090800d069600ae015806300ba178c122402b80561cea006c44b040a0f2c08d834b247609649fd922d0c1e48cc8ff848303da077c268800d127e3a1c0c68ae702b201c414581a4818f031c6244033840a017403f80630a9a18bc01940ef94a227ec2a38cfe81b7242c8228a5b14a6178c09a402b921624248228b970b8500962d0807480071b146a089211bee191448d8867124636bc55e872b0e660c2c0014011800201ec05580e70d8a00841028d41124200444918daf1bee246c0ed802b037200946d091870aaa154c10b877510461cac39986f7066d00ae00080ab01ce008406d807b0d8a081400280c30d1601ec05582051a8224840088765241603bc1368963014e00ac4af832881df35044918daf0d8a1ccc395830b124a35fc19b882311d2435438740db80f6036c072d1770371036e102807b0d8a35044908df7124636bc48d88670c4e52645f08d8b1a52382c34580038b06123c0014005800a0cc206ac005058d03460028174819f00142d540cb800a16e2063c0050b89030600285d08037001400d4019800a006205fc005071d02f6002826a8177001420b40b9800a3332059c00521d902b600284508153001422c40a5800a14aa050c0052a31027e00282f0802b001400a409b800a0c9204bc00525b9024e00292f88117001468f4087800a44ba042c00513050206002897480ff0014550407d800a293203dc00502e501de0028a3880d700145054065800a29ba031c0051535017e0028aa880bb001453e4059800a2a4a029c0051445007e0028a5e800300140008a930046007c1028a31151a1cf4485904514ae00342ac844500a5015e8268b9b1e322d6a029c005152632041f9873d12162f144b2894b005e) (ReplayFast.packedGroup 6 0x814000807b002603dc01184690bc20a8c7c0402380420814000801301ee151c00b807b01ce076c19480d1208a0fe49c88be31136248441d88bb004607e4069889721b2045c905818321aa187c2ae848d0cfd004e0108017000201ec008804308d2004c2f08b908087000400880170042081403d80e70652411444d883b1176032486c81172416060c70c804301ba187431285e1025a377473b4043840a16748df859700aa129c290844d20be033c021805103de056a019c205000201ec225800d2476323c18f820b04961c6413385e103161aba00bc00101860084102801701ee151c0248033007d0126024807a806700840268445040a000400b80f70a8e01ec00880c301ce076c030828700e2037463b88991716225c6d788bb124243543a880330d62096c0e1860f0ef243f40da8f250e5101c60108351000208142a380d700f63d0c082848b18e901860268021040a000400b80f70a8e01ec008863b0186039c136834b0306018406e80b5103e008c63b863307fe224c5c5845b04462b6445d80ff0ff2187c86a905b0e110186000807b009a008422280110796041435886d7213e1d4420781ef124611c46d794ac809b00841028001002e03dc2a3807b0186039c0ed8329063a41141fc8be311364e44490891b001623c406986310c5e18cc42685490f12206402682870432142c5c6881b02de2722026c00103b6030c31986310f221ffc03d80e7208a23c413683d1193a116a024c5cd02f606e200bc0110002008410280c30092005c01fcda7022d005e00080c300f6039400080e7004216b44af84a5173a11cc222855900f618ec0ed80170dde43f41bf8e09007e1ac436690910ca6083c14a829717be0fcc200847100c207840e6886f0c4a166424f88bd096635aa00bcb090ef2005c2f08b91038501260108205000201ec06180e706524114450804921d6045a024c00100f60084102831d124220c40738329113603245f1820f208a23c441d8011018645dc0dc8049030601c42ce91bf0b2e013425380cf050e01449f3824911b101c603d9045107623c401888d7117621e444d83f903b6037482490d50c4a187c09b812d0e4a13741c2865f049d013670c83cb0b3a46fc0518539094e43f41068043127e1aba024c44b0c2e12948488fa30ae6195c358909f01ae1ccc0d583b3185900fe3658e08804703645b04001807e012401c8021040a000402e8f350e7d000601082050002012401c803f00ee01f432d8575004601ac05f890b122224244898daf188a2b646bf8037006201340298057a1aa155a026c205006200dc5f985750cb609b430e85e50e4a2d94439835f0c4a04c409b838506ce07d41294031900a00c2011c021040a00fc03b804900fa000401c8023010204ac39d890b122224244898b8b1b5e2b646bf804d00ca24f42ff90d50c4a187c27b404d8e76242456c8911188a36bc48582050c7615642ce80550606148422680531a3217841bd8e770b26163c435807f01fa12cc7ad838509aa137424f82750d6e1cca024c001007e1cec4898d7f0042081490590d900b900fe0008021024200fc01c84fd009a00fc01c808d00020084090873f122635fc4859045178a2e2c01182050ea21ac402b80ef088a41840588d7927ee29ac388804880af1d443588057267a18743888e190d52178410680c51cee22bc2cc4057840a257c1a880130bb212948488f1d013100fe046802102420004059803f0e7e244c5f4933f009b1cfc4858bc51296081441789131afe24245cb9045111a2e2c01187511af2013435886cb00e213643ef8056816700849058000811b02340958021016300e439f890b178a04844a58205105e244c6bf84fd0ea21b2c041c52d0162020c18440b186f63462046c00100420484225920b011a0ea412e81c1245e480426d94ce811b0004010920b0242081439f890b178a244c6bf8909172e41144468b8b00461d44358804d1af24364038ca790026294a026c82f12961d446bc90d50d9601346098958809b018426c888b0fbe040402b8a628067252c78b882f0a5900ae30084310ed900060158033010201dc031806b0e760eac485890900022e2c56c804d00fa01c40298249070a040c07f808d00be08149fb80650b5a007c39d890b01020eac4848ad904920e1408180ff011a017c10287571d66244c6bf8bf321aa26143128789025a3ed2046c73b12122dec4888b0f1a8a3494850891880e300cc03b804d00fa018c015873b122635fc4848b9715b224446d7890b109e2fcc5c5806b075600040408021040a4fdc47a875700ca0174038808d003e111417180bb1cea1f4c0bc408d87560fd4880904905ce085416c8e0b0f1226141ed407180ba081413683ab006e01c486a87311d1a0bda038c6ef01761f4c71f8202809b00cc03b802b00d60eac0008063009a014c010844b0e76242c5f983ab0696007c7a0873b1216081431d89131afe24445878c451b5e2fcc01b80710c3a178473a8dcf1f2101c61d5885101021f042c289c904861cac44491e70da501360198077005601ac1d580010e76242c5c58021040a4fdc03283b30896244c6bf89111b5e2fcc9fd861d0c4a17840f08e750e621cac19686b108e242441f98264806f17a471a4033809a00ac01988b300e225340908a33144e27dc51d8a0f2576351411382491212)) (q (ReplayFast.packedGroup 6 0x10e243800080671cf44858bc511821cf44858bc50ea200041a3800b000200640048d7b0042172c02a86cb0e7a242c5e2803b0eaa0ba471b89131afe2fa44848ad9006601a42b88063267e010c0a980610069018e008806280d3002c0008019001200cc6bd873d12162f1401d80210b9601543aa82e91c6e244c6bf8be912122b640788aed01224cfc021850900c2018e86c80c080c30ff429684c90c3a17841bd81970b31015607587110d52018c1048fd721fd00d67ac8000804b000488e909e804700bc0198001023a2bb401285728013180c00c873d12162f140118009014e008446080688013008c39e89131afe00ec01a8685015a33e400440358002008c00c803b012a004c010871101d61aa401a8fd7278e2d5c45582608047000400c83e300321cf44898d7f12122b644888daf12162f145c5803b08460184a5f80230e221d4402a80ad190224d4151893d05d243542f48e2100623672011c73d0076008c6ab8a948047242456c802280c3000400c8423077e1cf44858909178a2b6401080611eb21324023807903a1018e00083430d523d64104921c807300047ac8501007210640b540559aae291201dc205004100d639e8909172e242c5e287510d8a280c53a88f51489008e0118915119e3cca017c0730b4600ea00dc90b178a35e45244019804200bc00f801b00d6018c3a189131afe242456c890b0102081400c80650a8e035486a80cd002601f43ab83c70c3e0154214872480331d0c4898d7f12122b644888b0f1b5e242c44682050032402c009807d006200d400087d300ed00d60318081017601fc1718e7323ce171c01a401980c61d0c4898d7f12222c3c6d7890b17de020410280590c4e00642aa855305aa160c312900b03ca26543648c9d21ad00be39e890b178a008410280970ea21ac400d80fb12262fa499f8d7f12122b644888c45171602143aa801305d2003449a8d7921aa00bc29680990106187486c85e1011e163c259893f09aa1374245804b15ce287a04cc0010e7a242c5e28021040a2e2c00d80970ea21d54174800d126a244c5f4933f010a2424009802f0a5a0fcc6bf8ad9122236bc93780c90c3a47bc1bd8031147d01de00b8076812f000439e890b178a02143a886b1012e01de06b8076812f075c000408f9482261428e40858e7a242c5e294bf00261cf44858bef186e244c6bf890915b22f140108205126a1d443aa82e9005e350486a8d190a5a2a3452289851fce0dea038c00b0b95006e038812b0042081400d8065002a03544888909122636bc56c8d7f21aa004c03e861f0c4a00c40cc87948037000403880630102006c57f801100a601740098743097a01f200dc00101e20f0403880630042081439e890b17de006c92a859d2496028c2458c6d0a32025c87e808480e304ac01082050e7a242c488891317162f146228d7f00e21d4401786cd001a020e49a8b3d0105023631285e913ad00364aa8a511e2e0032038c73d12162f1404680d700e200043a886b100ef08047ac40718016008439e890b178a52fc03885cb00ed01c600080210e7a242c5e2820507820184038408d80021cf44858bc5025602341198aff0ea21ac432c848b06860084102873d12162e2c02480010042081439e890b178a244c6bf890915b224446d78755126a0fcc93780c923de28fc30f803101f10236000873d12162f141e28021040a004ca5f807100c201de39e890b17de30dc4898d7f12122b644888daf178a2e2c01082050eaa24d405683fb0a8e46ac710861d0a5a2914018837a80e31cf44848b9712162f146a0848080c30004078859d2496028c97790fd017101561c0838302060df2026c52d06f501264a48a508087002c3a0891317d24cfc4858bc514b627ec50982c10eaa1d44025846f116900e60008501057900ce87b80008047254448a401780020efc119912101e6427c0eb401386860002008c0010b3a055a006c00b0eaa0f5c676400b86ae000600580390002039c006802100220fa403d8c3906960ca2008c00b241600e2006c0010022030c102803f001600e400882050002003407b8547002600cc04d4013800201ec102800b0072039c06e93f7112e0d2c490831c801b002c01c80130022000403d80c301ce0d2c194904510f222ec8bb81b9069a185c2528017001a037430e86250bc204e4a6784dd21fa12cc255401781ae3d0a009c00100f6004410280c30016039c05586270d8a350421b891b11e2004c08b854d0fe9004e00080e7015601ec061815f043a0a1c10786c5001600e41cc800d295a0f4a008c0010186000412886f9001600e4073807b06960ca48228bfb11e224b41b4400b8042081400080e703b601ec00985cd0ea224844928897106235fc00880f72022151c63b800b0c3a46ac01186250bd20eec1b1401180860004010820500f6004c2e68011002e0014222835112be41842528b310142141c33e80730a2e023a021c0010022005c02181830042081403d80130b9a00143a889251afe248c6d789211a0e20c407381b90cb60ca41db8be3019201242ce91bf0b2e01542538521019e1ccc143805127ce09bc46c404980f60fe406e90d50c4a187c096838520b6380c13b83dc80870004010820500f6004c2e680052416005a011c61d235618942ae85e913ae07a424682150791004e01080170e22) (q (ReplayFast.packedGroup 6 0x9dc0328cec8003000433e913f006900360008009001600ec02f800f0dee1bd40028027050e004413b80dc800b001c02f8e090016017c00280090156003407b92ef124237dc4e1400d800a0024005800f00be001c01d8061001a24946bf89231b5e24846fb86f70dea0f3c05591871d96122c001804101ba1b3c13b873320160072001c00700060082006c00900be3504055400b800a00240dc4007800a017c00485cc800b00340048013000e081400580048027000400a80070d6201c4021400b8002005400387112416002c35886d90026178473b844d0079004e738805e8017000400a8043000f0024009818304a20ca405780090026060c1288329002e001c08b83e90341001e0008015001600d402d80070a02192c02b806f013e05aa00bc001002a008c84f85a10049005602f80090016029c010820501561b14002800100b6002e000800b0e22005401c8511090600d200ac0090156002c10280190002002402f800f00161c4405c80ab040a1d9400a868b000a350470480411246249406e8daf1afe189439990d503ca19ca005c001002e002c0244017801a005a00cc0f70a8e017c0048e0f01ed005e0048329002e02ac12880130306017c0918d40802f003400b800900be00a405540178002006401880530056013c0178037006a01d401980e3067e011c33582a6802b017c00080090d621b1402480aa801f196c000400380120014102400180be002406180e50012008410280c3007e002402f80170186000c1438021040a000407b800d00a2035c02a805d006a003c06e804b002a1ac43a88901025e382200ac05d00da4542007c009006a0ca410280cb02560054031800f006600b403a81ef036605640e9818e8003002401080170186004c0c18003050e092400880dd006a0e842528b9d01ae194c1a4804b0cae0164358820f003e00cc0168281000220340d588f3295a11c200bc0090042030c00180ab0c4e005c02f800901561b1404e8204802f002402f80610c4e1b14143820502be35040748abd0436248c49280f7091652646bf804101ba126430e900b0099000e00480210186000c00b81171b4e081200bc00900be005c07b800d0652006c1028063025603ec03386b10dae1d44022892101924732033c0350cb22ae4241837f0b1d018e004805f01ee018c3a88e091242249437d86fd112e35fc676861d00cb18940cc85e90f29018e030805f0a8e1ac436686cb1802196445d848b0c3a18944a485e9112e275c49089348007002406180ab04da008402f86270d8a1a2c1028d41124636bc705800280c300240ed405f801201ea000d11100010176278800080b7433400040598cda000202bce8f000101567ef800080a70254000404982ce0002023d40f000101169c680008083492c000403d810e000201ccda3000100de079800080670dcc000402d86e2000200fc36d0001006e119800080330efc000401587820002004c001068a0022006c345000100260008009001a00541a18ef0802b00040068009002a00240068019002600cc01082050a8e12d4095873b1676346463e8b83127a244c01685e90d9a0ff46bf83088033000400c800d0042081400481570022004c03c83a30072285a00cc001001a002401b80158686007a006c0010026006c00a803d046600841028009003200342a38c7d20ee2cea01ec009002a004c01e4015803600841028041008a000403285470466035400a80c91216244459d938d180236bc24586b10dae1cac6d180ba808b0004010820500360104119812b18fa1cec35886cb0d9a242c489865917162f146bf848b00921d541f983fd24de03246768959011a1872020c01b0042081401b805900ca151c67c40378256008410280a90e7631f46e0890b12261b2c3668965178a35fc68c89350119006e0008013006e35ec57f80170012006439d8911003636bc1d28edc806f00240098037007b4c7c6e08018806f008410280370e76244c01e81f100b900f601082051b8229d401cc5e31a3100de00080f1004200241cc859d24aa492c28c8f5923e20ee4241826103de03b412f8293089a11c2019d46b142900c600080f10057000404a802f0772168401c401f80a60e8c03e401980fa0e94035400d947e0e944fe400980120034020801f001a0024015805300320814032801300fa1d0c4898d7f12122b644888daf01020354018861f0c4a43540cc80e10f290066004802b00a60064006801f002601f43a189131afe242456c8911188a36bc2ba82050cb600440358031006e015a015c00100120064006801f040a059c6d1851b0916009c032854711fa3132013cd7b0001007e00680090082000400c83e300320024006801300fa09b402c873d122635fc4848ad9122236bc31280310eb6007c03f8093014a2eec399870905be2e3a00fc00124ae011a006c009003e006402f80130116003477a805e801b01f402f802700ba1d0c4858909109e2dec56c91671f3600ac5ea80671e66199404487e5103a0032013cba1000201f402f92570e862b6c5da400d807a07ec15b82db00b6353a005c001213e106433e804501bd0026005800100660064004873f121624244898b8b178a2b645f48d7f004208146a487550d62172c1748167001a0ff402186cb1c6e187c02a80271af2435450f80e114d501566bc896d0611) (ReplayFast.packedGroup 1 0x6001c02f8e0900161bbc37a86f7001a00240028001050e0024005800f00be00ec07b8d79124a35fc49088970c3a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477157 : (runProg 6 (evenMask 217) (s2477157,get4 s2477157 0) p2477157).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  intro h32 h36 h44 h46 h48 h52 h56 h58 h59 h61 h96 h100 h105 h112 h113 h122 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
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
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R (R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123) u125 125)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u89 Z1216 89)
  have good : Claims4 f s2477157 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3498,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z814 u25 25),Z4023,(R Z814 u25 25),(R Z814 u25 25)⟩,Z1500,Z2401⟩,⟨⟨(R u7 Z294 7),Z3660,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z975 u52 52),Z4133,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u1 Z1659 1),Z2688⟩,⟨⟨Z478,Z3839,Z478,Z478⟩,Z1105,Z1895,(R u56 Z2815 56)⟩,⟨⟨Z618,Z3941,Z618,Z618⟩,(R (R Z1344 u25 25) u59 59),(R (R Z2194 u44 44) u59 59),(R u128 (R u96 Z3303 96) 128)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3534,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z866,Z4045,Z866,Z866⟩,Z1525,(R (R u48 (R (R Z2459 u40 40) u46 46) 48) u64 64)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3718,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1000,Z4160,Z1000,Z1000⟩,Z1724,Z2730⟩,⟨⟨Z519,Z3876,Z519,Z519⟩,(R u71 Z1150 71),Z1958,(R Z2854 u120 120)⟩,⟨⟨(R u70 Z661 70),Z3961,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1383,Z2265,Z3341⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3578,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z900,Z4067,Z900,Z900⟩,(R u96 Z1562 96),Z2560⟩,⟨⟨(R u89 (R u65 Z402 65) 89),Z3762,(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,Z1037,Z1763,Z2761⟩,⟨⟨(R Z553 u44 44),Z3901,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1212 u120 120),(R (R (R Z2062 u100 100) u112 112) u120 120),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u7 Z700 7),Z3981,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1413 96),(R (R Z2325 u105 105) u125 125),Z3390⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3610,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z939,Z4089,Z939,Z939⟩,(R u128 (R u96 Z1622 96) 128),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z448,Z3803,Z448,Z448⟩,(R u6 Z1071 6),Z1852,Z2797⟩,⟨⟨Z578,Z3921,Z578,Z578⟩,(R Z1290 u25 25),(R (R Z2141 u44 44) u58 58),(R u128 Z3200 128)⟩,⟨⟨Z739,Z4003,Z739,Z739⟩,(R (R Z1454 u25 25) u61 61),Z2382,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3508,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z830 65),Z4029,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1505 u32 32),Z2421⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3668,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z981,Z4138,Z981,Z981⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2699 u100 100) u120 120)⟩,⟨⟨Z490,Z3858,Z490,Z490⟩,(R u7 Z1118 7),Z1905,Z2821⟩,⟨⟨(R Z627 u69 69),Z3945,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1348 u25 25) u59 59),Z2203,Z3319⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3548,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z875,Z4049,Z875,Z875⟩,Z1545,(R u57 Z2493 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3724,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1004,Z4167,Z1004,Z1004⟩,(R Z1741 u100 100),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z526,Z3880,Z526,Z526⟩,(R u71 Z1156 71),(R u7 Z1976 7),(R u56 Z2863 56)⟩,⟨⟨(R u70 Z670 70),Z3967,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1390,(R (R Z2275 u100 100) u112 112),Z3357⟩⟩,⟨⟨⟨Z141,Z3583,Z141,Z141⟩,⟨Z907,Z4072,Z907,Z907⟩,(R u96 Z1566 96),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z421,Z3775,Z421,Z421⟩,Z1045,Z1786,(R u56 Z2766 56)⟩,⟨⟨Z557,Z3905,Z557,Z557⟩,(R u121 (R u89 Z1252 89) 121),(R u57 Z2072 57),(R u128 Z3097 128)⟩,⟨⟨(R u7 Z706 7),Z3985,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1417,Z2360,Z3412⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3632,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z948,Z4117,Z948,Z948⟩,(R u128 (R u96 Z1629 96) 128),Z2626⟩,⟨⟨Z454,Z3818,Z454,Z454⟩,(R u6 Z1077 6),Z1869,(R Z2803 u120 120)⟩,⟨⟨Z584,Z3927,Z584,Z584⟩,(R (R Z1294 u25 25) u58 58),Z2158,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z760 u32 32),Z4009,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u89 Z1465 89),(R u48 Z2386 48),Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3514,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z847,Z4033,Z847,Z847⟩,(R u96 Z1511 96),Z2427⟩,⟨⟨(R u71 Z308 71),Z3699,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z987,Z4150,Z987,Z987⟩,Z1698,Z2710⟩,⟨⟨Z500,Z3862,Z500,Z500⟩,(R u7 Z1127 7),(R (R Z1926 u40 40) u46 46),Z2843⟩,⟨⟨Z633,Z3949,Z633,Z633⟩,(R u89 Z1360 89),(R Z2218 u105 105),Z3325⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3566,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z884,Z4056,Z884,Z884⟩,Z1550,(R u57 Z2502 57)⟩,⟨⟨(R u1 Z370 1),Z3741,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1019,(R Z1745 u100 100),Z2753⟩,⟨⟨Z532,Z3884,Z532,Z532⟩,(R u56 Z1167 56),(R u71 Z1994 71),(R (R u56 (R (R Z2884 u40 40) u52 52) 56) u64 64)⟩,⟨⟨(R u70 Z679 70),Z3973,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1402 96),(R (R Z2299 u46 46) u61 61),Z3376⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3593,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z919,Z4079,Z919,Z919⟩,Z1573,Z2586⟩,⟨⟨Z428,Z3782,Z428,Z428⟩,(R Z1055 u69 69),(R Z1796 u100 100),Z2771⟩,⟨⟨Z564,Z3909,Z564,Z564⟩,(R u121 (R u89 Z1260 89) 121),(R u57 Z2080 57),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z721 71),Z3993,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1421,Z2365,Z3425⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3642,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z954,Z4122,Z954,Z954⟩,(R u96 Z1634 96),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z463,Z3827,Z463,Z463⟩,(R u70 Z1091 70),Z1879,(R u56 Z2807 56)⟩,⟨⟨Z599,Z3933,Z599,Z599⟩,(R u89 Z1300 89),(R (R Z2167 u105 105) u122 122),(R u128 Z3245 128)⟩,⟨⟨(R Z787 u112 112),Z4013,(R Z787 u112 112),(R Z787 u112 112)⟩,(R Z1478 u125 125),(R u48 Z2390 48),Z3473⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3521,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z856,Z4039,Z856,Z856⟩,(R u96 Z1519 96),(R Z2432 u112 112)⟩,⟨⟨(R u71 Z312 71),Z3712,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z993,Z4155,Z993,Z993⟩,(R u36 Z1705 36),(R Z2724 u61 61)⟩,⟨⟨Z507,Z3868,Z507,Z507⟩,(R u71 Z1142 71),(R u70 Z1949 70),Z2847⟩,⟨⟨(R u6 Z644 6),Z3957,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1375,(R (R Z2222 u105 105) u123 123),Z3333⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3572,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z894,Z4061,Z894,Z894⟩,(R Z1557 u32 32),Z2511⟩,⟨⟨(R u1 Z383 1),Z3758,(R u1 Z383 1),(R u1 Z383 1)⟩,(R Z1028 u5 5),(R u36 Z1751 36),(R u56 Z2757 56)⟩,⟨⟨Z544,Z3896,Z544,Z544⟩,Z1190,(R u71 Z2002 71),Z3052⟩,⟨⟨(R u7 Z691 7),Z3977,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1409,Z2306,Z3384⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3602,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z929,Z4084,Z929,Z929⟩,Z1579,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z437,Z3787,Z437,Z437⟩,(R u6 Z1063 6),(R (R (R u36 Z1822 36) u40 40) u52 52),Z2786⟩,⟨⟨Z574,Z3917,Z574,Z574⟩,Z1280,Z2117,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨(R u71 Z729 71),Z3997,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1431,(R Z2377 u112 112),Z3434⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3653,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z963,Z4127,Z963,Z963⟩,(R u1 Z1649 1),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z471,Z3831,Z471,Z471⟩,(R u70 Z1099 70),Z1886,(R u56 Z2811 56)⟩,⟨⟨Z609,Z3937,Z609,Z609⟩,Z1322,Z2185,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u1 Z802 1),Z4017,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1488,Z2395,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3500,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z821 65),Z4025,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1502 u32 32),Z2408⟩,⟨⟨(R u7 Z295 7),Z3661,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z976 u52 52),Z4134,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u65 Z1670 65),(R (R Z2694 u100 100) u120 120)⟩,⟨⟨Z480,Z3840,Z480,Z480⟩,Z1110,(R Z1900 u69 69),Z2817⟩,⟨⟨Z619,Z3942,Z619,Z619⟩,(R (R Z1345 u25 25) u59 59),(R (R Z2195 u44 44) u59 59),(R u128 (R (R Z3311 u112 112) u120 120) 128)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3545,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z868,Z4046,Z868,Z868⟩,Z1526,(R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3719,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1001,Z4161,Z1001,Z1001⟩,Z1725,Z2736⟩,⟨⟨Z521,Z3877,Z521,Z521⟩,(R u71 Z1152 71),(R u7 Z1971 7),(R Z2855 u120 120)⟩,⟨⟨(R u70 Z664 70),Z3962,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1384,(R (R Z2270 u100 100) u112 112),Z3351⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3579,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z902,Z4068,Z902,Z902⟩,(R u96 Z1563 96),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u65 Z405 65),Z3763,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1039,Z1772,Z2762⟩,⟨⟨Z554,Z3902,Z554,Z554⟩,(R u121 (R u89 Z1246 89) 121),(R (R (R Z2063 u100 100) u112 112) u120 120),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z701 7),Z3982,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1414 96),(R Z2326 u125 125),Z3401⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3611,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z942,Z4113,Z942,Z942⟩,(R u128 (R u96 Z1623 96) 128),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z450,Z3805,Z450,Z450⟩,(R u6 Z1073 6),Z1858,(R Z2800 u120 120)⟩,⟨⟨Z579,Z3922,Z579,Z579⟩,(R (R Z1291 u25 25) u58 58),(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u48 Z743 48),Z4004,(R u48 Z743 48),(R u48 Z743 48)⟩,(R u89 Z1455 89),(R u48 Z2383 48),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3509,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u89 (R u65 Z832 65) 89),Z4030,(R u89 (R u65 Z832 65) 89),(R u89 (R u65 Z832 65) 89)⟩,(R u96 Z1508 96),Z2422⟩,⟨⟨(R u71 Z301 71),Z3670,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z983,Z4139,Z983,Z983⟩,Z1693,Z2700⟩,⟨⟨Z493,Z3859,Z493,Z493⟩,(R u7 Z1120 7),(R u6 Z1912 6),Z2823⟩,⟨⟨(R Z628 u69 69),Z3946,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u89 Z1350 89),Z2205,Z3320⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3550,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z878,Z4052,Z878,Z878⟩,Z1546,(R u57 Z2496 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3733,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1005,(R Z1742 u100 100),(R Z2750 u125 125)⟩,⟨⟨Z527,Z3881,Z527,Z527⟩,Z1158,(R u7 Z1977 7),(R (R u56 (R (R Z2880 u40 40) u52 52) 56) u64 64)⟩,⟨⟨(R u70 Z674 70),Z3968,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1391,Z2276,Z3372⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3586,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z911,Z4074,Z911,Z911⟩,(R u96 Z1567 96),Z2579⟩,⟨⟨Z424,Z3776,Z424,Z424⟩,Z1048,Z1789,(R u56 Z2767 56)⟩,⟨⟨Z560,Z3906,Z560,Z560⟩,(R u121 (R u89 Z1255 89) 121),(R u57 Z2074 57),Z3098⟩,⟨⟨(R u71 Z714 71),Z3986,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1418 96),Z2361,Z3413⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3633,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z950,Z4118,Z950,Z950⟩,(R u128 (R u96 Z1631 96) 128),Z2627⟩,⟨⟨Z457,Z3823,Z457,Z457⟩,Z1079,(R Z1874 u5 5),Z2804⟩,⟨⟨Z590,Z3928,Z590,Z590⟩,(R Z1295 u58 58),Z2161,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u96 Z768 96),Z4010,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u89 Z1466 89),(R u48 Z2387 48),Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3515,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z849,Z4034,Z849,Z849⟩,Z1516,(R Z2429 u112 112)⟩,⟨⟨(R u71 Z309 71),Z3707,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z989,Z4151,Z989,Z989⟩,Z1699,Z2713⟩,⟨⟨Z501,Z3863,Z501,Z501⟩,(R u7 Z1129 7),(R u70 Z1938 70),Z2844⟩,⟨⟨(R u6 Z635 6),Z3950,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u89 Z1362 89),(R (R Z2219 u105 105) u123 123),Z3327⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3568,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z886,Z4057,Z886,Z886⟩,Z1552,(R u57 Z2503 57)⟩,⟨⟨(R u1 Z373 1),Z3750,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1022,Z1746,(R u56 Z2754 56)⟩,⟨⟨Z533,Z3885,Z533,Z533⟩,(R u56 Z1170 56),(R u71 Z1997 71),(R (R u56 (R (R Z2885 u40 40) u52 52) 56) u64 64)⟩,⟨⟨Z682,Z3974,Z682,Z682⟩,(R u96 Z1406 96),(R (R Z2300 u46 46) u61 61),Z3378⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3596,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z921,Z4080,Z921,Z921⟩,Z1575,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z431,Z3783,Z431,Z431⟩,(R Z1056 u69 69),(R Z1797 u100 100),Z2778⟩,⟨⟨Z566,Z3910,Z566,Z566⟩,(R u121 (R u89 Z1261 89) 121),(R u57 Z2081 57),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z723 71),Z3994,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1425,Z2372,Z3427⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3645,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z956,Z4123,Z956,Z956⟩,Z1640,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z466,Z3828,Z466,Z466⟩,(R u70 Z1093 70),Z1880,(R u56 Z2808 56)⟩,⟨⟨(R Z601 u5 5),Z3934,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u89 Z1303 89),(R (R Z2168 u105 105) u122 122),(R u128 Z3246 128)⟩,⟨⟨Z792,Z4014,Z792,Z792⟩,Z1481,(R u48 Z2392 48),Z3477⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3522,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z858,Z4041,Z858,Z858⟩,(R u96 Z1520 96),(R Z2433 u112 112)⟩,⟨⟨(R u71 Z313 71),Z3713,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z996,Z4156,Z996,Z996⟩,(R u36 Z1707 36),(R Z2725 u61 61)⟩,⟨⟨Z510,Z3873,Z510,Z510⟩,(R u71 Z1144 71),(R u70 Z1950 70),Z2849⟩,⟨⟨(R u6 Z647 6),Z3958,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1377,Z2252,Z3335⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3574,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z895,Z4062,Z895,Z895⟩,(R Z1558 u32 32),Z2541⟩,⟨⟨(R Z391 u25 25),Z3759,(R Z391 u25 25),(R Z391 u25 25)⟩,Z1032,(R u36 Z1752 36),Z2758⟩,⟨⟨(R Z550 u44 44),Z3897,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u96 Z1191 96),(R u71 Z2003 71),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z694 7),Z3978,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1410,Z2311,Z3385⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3603,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z931,Z4085,Z931,Z931⟩,Z1586,Z2594⟩,⟨⟨Z440,Z3789,Z440,Z440⟩,(R u6 Z1065 6),(R (R (R u36 Z1823 36) u44 44) u52 52),Z2787⟩,⟨⟨Z575,Z3918,Z575,Z575⟩,Z1281,Z2126,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u71 Z730 71),Z3998,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1450 u25 25) u61 61),(R Z2378 u112 112),Z3437⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3654,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z965,Z4129,Z965,Z965⟩,(R u1 Z1650 1),Z2675⟩,⟨⟨Z472,Z3833,Z472,Z472⟩,(R u70 Z1100 70),Z1889,(R u56 Z2812 56)⟩,⟨⟨Z610,Z3938,Z610,Z610⟩,Z1327,Z2188,(R u128 Z3291 128)⟩,⟨⟨(R u1 Z804 1),Z4018,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1490,Z2396,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3501,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z824 65),Z4026,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1503 u32 32),Z2419⟩,⟨⟨(R u7 Z296 7),Z3663,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z977 u52 52),Z4135,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u65 Z1673 65),(R (R Z2696 u100 100) u120 120)⟩,⟨⟨Z481,Z3841,Z481,Z481⟩,(R u7 Z1113 7),(R Z1901 u69 69),Z2818⟩,⟨⟨Z622,Z3943,Z622,Z622⟩,(R (R Z1346 u25 25) u59 59),(R Z2196 u59 59),Z3317⟩⟩,⟨⟨⟨Z35,Z3546,Z35,Z35⟩,⟨Z872,Z4047,Z872,Z872⟩,Z1532,(R (R u48 (R (R (R Z2461 u40 40) u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3721,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1002,Z4165,Z1002,Z1002⟩,Z1727,Z2742⟩,⟨⟨Z522,Z3878,Z522,Z522⟩,(R u71 Z1153 71),(R u7 Z1973 7),(R Z2856 u120 120)⟩,⟨⟨(R u70 Z667 70),Z3965,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1385,(R (R Z2271 u100 100) u112 112),Z3352⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3581,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z903,Z4070,Z903,Z903⟩,(R u96 Z1564 96),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u89 (R u65 Z408 65) 89),Z3767,(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,Z1041,Z1783,(R u56 Z2764 56)⟩,⟨⟨Z555,Z3903,Z555,Z555⟩,(R u121 (R u89 Z1249 89) 121),(R u57 Z2067 57),(R u128 Z3095 128)⟩,⟨⟨(R u7 Z703 7),Z3983,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1415,(R (R Z2327 u105 105) u125 125),Z3403⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3613,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z945,Z4114,Z945,Z945⟩,(R u128 (R u96 Z1626 96) 128),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z451,Z3806,Z451,Z451⟩,(R u6 Z1074 6),Z1860,(R Z2801 u120 120)⟩,⟨⟨Z580,Z3925,Z580,Z580⟩,(R (R Z1292 u25 25) u58 58),Z2154,Z3211⟩,⟨⟨(R u48 Z746 48),Z4005,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u89 Z1459 89),(R u48 Z2384 48),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3510,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u89 (R u65 Z835 65) 89),Z4031,(R u89 (R u65 Z835 65) 89),(R u89 (R u65 Z835 65) 89)⟩,(R u96 Z1509 96),Z2424⟩,⟨⟨(R u71 Z302 71),Z3675,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z984,Z4147,Z984,Z984⟩,(R u36 Z1695 36),Z2703⟩,⟨⟨Z495,Z3860,Z495,Z495⟩,(R u7 Z1124 7),(R u6 Z1915 6),Z2824⟩,⟨⟨(R Z631 u69 69),Z3947,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u89 Z1351 89),Z2214,Z3321⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3563,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z880,Z4053,Z880,Z880⟩,Z1547,(R u57 Z2497 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3735,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1009,(R Z1743 u100 100),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z528,Z3882,Z528,Z528⟩,Z1163,(R u7 Z1978 7),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R u70 Z676 70),Z3969,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1395,Z2294,Z3373⟩⟩,⟨⟨⟨Z162,Z3589,Z162,Z162⟩,⟨Z913,Z4075,Z913,Z913⟩,(R u96 Z1569 96),Z2580⟩,⟨⟨Z425,Z3778,Z425,Z425⟩,(R Z1051 u69 69),(R Z1794 u100 100),(R u56 Z2768 56)⟩,⟨⟨Z562,Z3907,Z562,Z562⟩,(R u121 (R u89 Z1257 89) 121),(R u57 Z2076 57),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u71 Z717 71),Z3987,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1419 96),Z2362,Z3415⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3635,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z951,Z4120,Z951,Z951⟩,(R u128 (R u96 Z1632 96) 128),Z2630⟩,⟨⟨Z459,Z3825,Z459,Z459⟩,(R u70 Z1086 70),(R Z1875 u5 5),(R Z2805 u120 120)⟩,⟨⟨Z592,Z3929,Z592,Z592⟩,(R u89 Z1297 89),(R (R Z2164 u105 105) u122 122),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u96 Z771 96),Z4011,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1468,(R u48 Z2388 48),Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3517,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z850,Z4037,Z850,Z850⟩,Z1517,(R Z2430 u112 112)⟩,⟨⟨(R u71 Z310 71),Z3708,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z990,Z4152,Z990,Z990⟩,Z1701,(R Z2721 u61 61)⟩,⟨⟨Z504,Z3864,Z504,Z504⟩,(R u7 Z1130 7),(R u70 Z1940 70),Z2845⟩,⟨⟨(R u6 Z638 6),Z3951,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1365,(R (R Z2220 u105 105) u123 123),Z3328⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3569,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z889,Z4058,Z889,Z889⟩,Z1553,(R u57 Z2505 57)⟩,⟨⟨(R u1 Z377 1),Z3754,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1025 u5 5),(R u36 Z1748 36),(R u56 Z2755 56)⟩,⟨⟨Z535,Z3886,Z535,Z535⟩,(R u56 Z1176 56),(R u71 Z1999 71),(R u57 Z2926 57)⟩,⟨⟨Z686,Z3975,Z686,Z686⟩,(R u96 Z1407 96),(R (R Z2301 u46 46) u61 61),Z3380⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3598,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z925,Z4081,Z925,Z925⟩,Z1576,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z433,Z3784,Z433,Z433⟩,Z1057,(R (R (R (R u36 Z1820 36) u40 40) u44 44) u52 52),Z2784⟩,⟨⟨Z568,Z3911,Z568,Z568⟩,(R u89 Z1263 89),(R u57 Z2083 57),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z726 71),Z3995,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1428,Z2374,Z3432⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3651,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z957,Z4125,Z957,Z957⟩,(R u1 Z1644 1),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z468,Z3829,Z468,Z468⟩,(R u70 Z1095 70),Z1883,(R u56 Z2809 56)⟩,⟨⟨(R Z602 u5 5),Z3935,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1312,Z2170,(R u128 Z3247 128)⟩,⟨⟨(R u1 Z795 1),Z4015,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1486,Z2393,Z3479⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3524,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z860,Z4042,Z860,Z860⟩,(R u96 Z1522 96),(R (R u48 (R (R (R Z2456 u40 40) u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3715,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z998,Z4157,Z998,Z998⟩,Z1710,(R Z2726 u61 61)⟩,⟨⟨Z513,Z3874,Z513,Z513⟩,(R u71 Z1146 71),(R u70 Z1951 70),Z2850⟩,⟨⟨(R u6 Z650 6),Z3959,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1378,Z2253,Z3337⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3575,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z896,Z4063,Z896,Z896⟩,(R Z1559 u32 32),Z2547⟩,⟨⟨(R u65 Z396 65),Z3760,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1034,(R u36 Z1754 36),Z2759⟩,⟨⟨(R Z551 u44 44),Z3898,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u96 Z1194 96),(R u71 Z2004 71),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z695 7),Z3979,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1411,Z2317,Z3386⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3608,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z933,Z4087,Z933,Z933⟩,(R u128 (R u96 Z1617 96) 128),Z2606⟩,⟨⟨Z443,Z3791,Z443,Z443⟩,(R u6 Z1067 6),(R (R (R (R u36 Z1824 36) u40 40) u44 44) u52 52),Z2788⟩,⟨⟨Z576,Z3919,Z576,Z576⟩,Z1283,(R (R (R Z2138 u44 44) u46 46) u58 58),(R u128 Z3198 128)⟩,⟨⟨(R u71 Z732 71),Z4001,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1451 u25 25) u61 61),(R Z2379 u112 112),Z3439⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3656,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z973 u52 52),Z4130,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u1 Z1653 1),Z2677⟩,⟨⟨Z474,Z3835,Z474,Z474⟩,(R u70 Z1102 70),Z1890,(R u56 Z2813 56)⟩,⟨⟨Z613,Z3939,Z613,Z613⟩,Z1328,(R (R Z2191 u44 44) u59 59),(R u128 (R u96 Z3294 96) 128)⟩,⟨⟨(R u1 Z808 1),Z4021,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1491,Z2398,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3505,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u89 (R u65 Z826 65) 89),Z4027,(R u89 (R u65 Z826 65) 89),(R u89 (R u65 Z826 65) 89)⟩,(R Z1504 u32 32),Z2420⟩,⟨⟨(R u7 Z297 7),Z3665,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z978,Z4137,Z978,Z978⟩,(R u65 Z1679 65),(R (R Z2698 u100 100) u120 120)⟩,⟨⟨Z484,Z3854,Z484,Z484⟩,(R u7 Z1116 7),(R Z1902 u69 69),Z2819⟩,⟨⟨Z625,Z3944,Z625,Z625⟩,(R Z1347 u59 59),Z2201,Z3318⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3547,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z873,Z4048,Z873,Z873⟩,Z1534,(R u57 Z2490 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3722,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1003,Z4166,Z1003,Z1003⟩,Z1736,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z524,Z3879,Z524,Z524⟩,(R u71 Z1155 71),(R u7 Z1974 7),(R Z2857 u120 120)⟩,⟨⟨(R u70 Z668 70),Z3966,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1389,(R (R Z2274 u100 100) u112 112),Z3353⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3582,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z905,Z4071,Z905,Z905⟩,(R u96 Z1565 96),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u89 (R u65 Z411 65) 89),Z3774,(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,Z1043,Z1784,(R u56 Z2765 56)⟩,⟨⟨Z556,Z3904,Z556,Z556⟩,(R u121 (R u89 Z1251 89) 121),(R u57 Z2070 57),(R u128 Z3096 128)⟩,⟨⟨(R u7 Z704 7),Z3984,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1416,(R (R Z2328 u105 105) u125 125),Z3410⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3620,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z947,Z4116,Z947,Z947⟩,(R u128 (R u96 Z1628 96) 128),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z453,Z3816,Z453,Z453⟩,(R u6 Z1076 6),Z1866,(R Z2802 u120 120)⟩,⟨⟨Z583,Z3926,Z583,Z583⟩,(R (R Z1293 u25 25) u58 58),Z2156,Z3231⟩,⟨⟨(R u48 Z752 48),Z4006,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u89 Z1460 89),(R u48 Z2385 48),Z3454⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3512,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z845,Z4032,Z845,Z845⟩,(R u96 Z1510 96),Z2425⟩,⟨⟨(R u71 Z303 71),Z3697,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z986,Z4148,Z986,Z986⟩,(R u36 Z1696 36),Z2706⟩,⟨⟨Z496,Z3861,Z496,Z496⟩,(R u7 Z1126 7),(R u6 Z1924 6),Z2832⟩,⟨⟨(R Z632 u69 69),Z3948,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u89 Z1359 89),(R (R Z2217 u105 105) u123 123),Z3323⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3564,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z882,Z4054,Z882,Z882⟩,Z1549,(R u57 Z2499 57)⟩,⟨⟨Z368,Z3739,Z368,Z368⟩,Z1013,Z1744,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z529,Z3883,Z529,Z529⟩,Z1164,(R u71 Z1993 71),(R (R u56 (R Z2883 u40 40) 56) u64 64)⟩,⟨⟨(R u70 Z677 70),Z3970,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1400 u32 32),(R (R Z2297 u46 46) u61 61),Z3375⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3591,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z916,Z4076,Z916,Z916⟩,(R u96 Z1570 96),Z2583⟩,⟨⟨Z427,Z3780,Z427,Z427⟩,(R Z1053 u69 69),(R Z1795 u100 100),Z2770⟩,⟨⟨Z563,Z3908,Z563,Z563⟩,(R u121 (R u89 Z1258 89) 121),(R u57 Z2078 57),Z3158⟩,⟨⟨(R u71 Z720 71),Z3988,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1420 96),Z2363,Z3424⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3641,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z952,Z4121,Z952,Z952⟩,(R u128 (R u96 Z1633 96) 128),Z2639⟩,⟨⟨Z460,Z3826,Z460,Z460⟩,(R u70 Z1089 70),(R Z1878 u5 5),Z2806⟩,⟨⟨Z596,Z3930,Z596,Z596⟩,(R u89 Z1298 89),(R (R Z2166 u105 105) u122 122),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u96 Z777 96),Z4012,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u89 Z1471 89),(R u48 Z2389 48),Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3519,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z854,Z4038,Z854,Z854⟩,(R u96 Z1518 96),(R Z2431 u112 112)⟩,⟨⟨(R u71 Z311 71),Z3710,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z992,Z4153,Z992,Z992⟩,(R u36 Z1704 36),(R Z2722 u61 61)⟩,⟨⟨Z506,Z3866,Z506,Z506⟩,(R u71 Z1139 71),(R u70 Z1941 70),Z2846⟩,⟨⟨(R u6 Z641 6),Z3952,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1373 u123 123),(R Z2221 u123 123),Z3331⟩⟩,⟨⟨⟨Z88,Z3570,Z88,Z88⟩,⟨Z892,Z4060,Z892,Z892⟩,(R Z1555 u32 32),(R u57 Z2506 57)⟩,⟨⟨(R u1 Z379 1),Z3756,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1027 u5 5),(R u36 Z1749 36),(R u56 Z2756 56)⟩,⟨⟨Z538,Z3895,Z538,Z538⟩,(R Z1184 u32 32),(R u71 Z2000 71),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 Z688 7),Z3976,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u96 Z1408 96),Z2304,Z3382⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3599,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z928,Z4083,Z928,Z928⟩,Z1578,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z434,Z3786,Z434,Z434⟩,(R u6 Z1060 6),(R (R (R u36 Z1821 36) u40 40) u44 44),Z2785⟩,⟨⟨Z569,Z3912,Z569,Z569⟩,Z1269,Z2086,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨(R u71 Z727 71),Z3996,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1430,(R Z2376 u112 112),Z3433⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3652,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z962,Z4126,Z962,Z962⟩,(R u1 Z1647 1),(R Z2645 u123 123)⟩,⟨⟨Z469,Z3830,Z469,Z469⟩,(R u70 Z1097 70),Z1884,(R u56 Z2810 56)⟩,⟨⟨Z607,Z3936,Z607,Z607⟩,(R Z1321 u122 122),Z2181,Z3257⟩,⟨⟨(R u1 Z798 1),Z4016,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1487,Z2394,Z3483⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3531,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z863,Z4043,Z863,Z863⟩,(R u96 Z1523 96),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64)⟩,⟨⟨Z315,Z3716,Z315,Z315⟩,⟨Z999,Z4159,Z999,Z999⟩,Z1718,Z2729⟩,⟨⟨Z516,Z3875,Z516,Z516⟩,(R u71 Z1148 71),Z1952,(R Z2853 u120 120)⟩,⟨⟨(R Z656 u46 46),Z3960,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1379,Z2259,Z3339⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3577,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z898,Z4066,Z898,Z898⟩,(R u96 Z1561 96),Z2548⟩,⟨⟨(R u65 Z399 65),Z3761,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1035,Z1760,Z2760⟩,⟨⟨(R Z552 u44 44),Z3900,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u96 Z1200 96),Z2005,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z697 7),Z3980,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1412 96),(R (R Z2323 u105 105) u125 125),Z3388⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3609,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z937,Z4088,Z937,Z937⟩,(R u128 (R u96 Z1620 96) 128),Z2613⟩,⟨⟨Z446,Z3792,Z446,Z446⟩,(R u6 Z1069 6),(R (R (R (R u36 Z1825 36) u40 40) u44 44) u52 52),Z2796⟩,⟨⟨Z577,Z3920,Z577,Z577⟩,Z1286,(R (R (R Z2140 u44 44) u46 46) u58 58),(R u128 Z3199 128)⟩,⟨⟨Z735,Z4002,Z735,Z735⟩,(R (R Z1453 u25 25) u61 61),(R Z2381 u112 112),Z3441⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3658,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z974 u52 52),Z4131,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u1 Z1656 1),Z2682⟩,⟨⟨Z477,Z3837,Z477,Z477⟩,(R u70 Z1103 70),Z1892,(R u56 Z2814 56)⟩,⟨⟨Z616,Z3940,Z616,Z616⟩,Z1339,(R (R Z2193 u44 44) u59 59),(R u128 (R u96 Z3297 96) 128)⟩,⟨⟨(R u1 Z811 1),Z4022,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1499,Z2399,Z3495⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477157 ok2477157)
