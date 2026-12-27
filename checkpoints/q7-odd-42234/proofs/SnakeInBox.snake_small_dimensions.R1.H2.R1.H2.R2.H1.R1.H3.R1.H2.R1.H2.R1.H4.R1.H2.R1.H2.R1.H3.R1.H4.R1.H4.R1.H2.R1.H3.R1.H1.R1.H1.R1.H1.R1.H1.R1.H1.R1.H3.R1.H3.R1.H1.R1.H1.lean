import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2438096 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 141304358887615) (lf 286739) (lf 286739)) (node (lf 1333091880732508196) (lf 117659824472116) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 125907840311491) (lf 9371954918370892693662)) (node (node (lf 117110136283283) (lf 3195163) (lf 117110136283283) (lf 117110136283283)) (node (lf 8707709976289488486564) (lf 139653412798566) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8560226109437932765320) (lf 130307497435301)) (node (node (lf 10671579283) (lf 3227975) (lf 10671579283) (lf 10671579283)) (lf 101716973740197) (lf 62128917192777) (lf 131407411962027)) (node (node (lf 2886000675) (lf 3309933) (lf 2886000675) (lf 2886000675)) (lf 103915929829532) (lf 136904298930389) (lf 9372026984762366017742))) (node (node (node (lf 368669) (lf 3162371) (lf 368669) (lf 368669)) (node (lf 128105521160329) (lf 131953878499386) (lf 128105521160329) (lf 128105521160329)) (lf 56630687899719) (lf 141302345490641)) (node (node (lf 47830836371475) (lf 3375401) (lf 47830836371475) (lf 47830836371475)) (lf 11745452199) (lf 15772246211) (lf 131407277777123)) (node (node (lf 12684861595) (lf 3342673) (lf 12684861595) (lf 12684861595)) (lf 4228177943) (lf 5704933443) (lf 13429734148749316948012)) (node (node (lf 55528088969251) (lf 3252619) (lf 55528088969251) (lf 55528088969251)) (lf 8523341871) (lf 14967087259) (lf 141303419363561))) (node (node (node (lf 1543675923) (lf 3178761) (lf 1543675923) (lf 1543675923)) (node (lf 102815948431523) (lf 125358553464916) (lf 102815948431523) (lf 102815948431523)) (lf 127008023109831) (lf 1859683)) (node (node (lf 1261025489527685140) (lf 3391797) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 97318524526761) (lf 14832771277) (lf 132506789404841)) (node (node (lf 4228112407) (lf 3277149) (lf 4228112407) (lf 4228112407)) (lf 11584834534455804051498) (lf 121510330671253) (lf 69826572574827)) (node (node (lf 99517413531813) (lf 3506559) (lf 99517413531813) (lf 99517413531813)) (lf 175925887369248) (lf 14832804045) (lf 9445818464106941382832))) (node (node (node (lf 29138736029715) (lf 3522835) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094042157) (lf 126458870415456) (lf 4094042157) (lf 4094042157)) (lf 119310502125765) (lf 15504007331)) (node (node (lf 119309428072601) (lf 3277117) (lf 119309428072601) (lf 119309428072601)) (lf 3959840803) (lf 14027448519) (lf 8855486620552901755048)) (node (node (lf 53328528793625) (lf 3506533) (lf 53328528793625) (lf 53328528793625)) (lf 846779546229620890) (lf 122060287959238) (lf 132507192090855)) (node (node (lf 6912532515) (lf 98967321215016) (lf 6912532515) (lf 6912532515)) (lf 1613893) (lf 15101321431) (lf 141303956054201)))) (node (node (node (node (lf 1597587) (lf 140754603065534) (lf 1597587) (lf 1597587)) (node (lf 101716168335525) (lf 128654940913716) (lf 101716168335525) (lf 101716168335525)) (lf 125908377215173) (lf 53332689952801)) (node (node (lf 117110136348821) (lf 3211553) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228259887) (lf 139653681234026) (lf 4228259887) (lf 4228259887)) (lf 1663051) (lf 1062975421309026468)) (node (node (lf 1286173) (lf 3424585) (lf 1286173) (lf 1286173)) (lf 103916265447589) (lf 132505178595533) (lf 1071986469458690218)) (node (node (lf 11208532131) (lf 3375473) (lf 11208532131) (lf 11208532131)) (lf 4228341791) (lf 136903762026649) (lf 9372026984762097385646))) (node (node (node (lf 1417373) (lf 3227907) (lf 1417373) (lf 1417373)) (node (lf 8560118005452542083208) (lf 116561655005256) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12027664488512367419458) (lf 123709890961569)) (node (node (lf 87421443301523) (lf 3506473) (lf 87421443301523) (lf 87421443301523)) (lf 16040452263) (lf 7315497035) (lf 128108608413863)) (node (node (lf 14832378013) (lf 3391829) (lf 14832378013) (lf 14832378013)) (lf 170428463366166) (lf 12470386349580669698066) (lf 132507057873069)) (node (node (lf 29140078370853) (lf 3449251) (lf 29140078370853) (lf 29140078370853)) (lf 105015844126878) (lf 14899970202) (lf 141303419363505))) (node (node (node (lf 1812127763) (lf 3178765) (lf 1812127763) (lf 1812127763)) (node (lf 129204361715875) (lf 136353669906516) (lf 129204361715875) (lf 129204361715875)) (lf 1035945575865450695) (lf 6778806307)) (node (node (lf 88520954929301) (lf 3522869) (lf 88520954929301) (lf 88520954929301)) (lf 97318457409704) (lf 15906611405) (lf 136905372803301)) (node (node (lf 10805829783) (lf 3342687) (lf 10805829783) (lf 10805829783)) (lf 105016045559987) (lf 118761551593620) (lf 62129856897071)) (node (node (lf 810742502202319010) (lf 102264782405656) (lf 810742502202319010) (lf 810742502202319010)) (lf 5570601027) (lf 1008927826794610844) (lf 679987))) (node (node (node (lf 29139004497941) (lf 3277077) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315365933) (lf 1835104) (lf 7315365933) (lf 7315365933)) (lf 128107668906183) (lf 1876069)) (node (node (lf 7969822186296669536392) (lf 3440961) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12148170899) (lf 14966972619) (lf 1925227)) (node (node (lf 6509830173) (lf 3424615) (lf 6509830173) (lf 6509830173)) (lf 4094124077) (lf 122060220711062) (lf 140203907735783)) (node (node (lf 127004935774371) (lf 117659019165736) (lf 127004935774371) (lf 127004935774371)) (lf 55530505150531) (lf 123710025162959) (lf 140754200232120)))) (node (node (node (node (lf 40134926082057) (lf 141304358969585) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160359) (lf 139650057355316) (lf 128105521160359) (lf 128105521160359)) (lf 1026937276696404162) (lf 12986944728738600452128)) (node (node (lf 954862087519248530) (lf 3195173) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 7449468971) (lf 2031736) (lf 7449468971) (lf 7449468971)) (lf 13893214411) (lf 61029808365607)) (node (node (lf 2214830101) (lf 3162443) (lf 2214830101) (lf 2214830101)) (lf 846777897163571364) (lf 132505178579145) (lf 1941613)) (node (node (lf 11476983971) (lf 3482023) (lf 11476983971) (lf 11476983971)) (lf 1040447) (lf 136903761928345) (lf 62129856716849))) (node (node (node (lf 385055) (lf 3326211) (lf 385055) (lf 385055)) (node (lf 58826892337187) (lf 126457259802696) (lf 58826892337187) (lf 58826892337187)) (lf 118210990497987) (lf 141302345441441)) (node (node (lf 86871620378770) (lf 3244331) (lf 86871620378770) (lf 86871620378770)) (lf 3288719401) (lf 6241755205) (lf 1071984270166769830)) (node (node (lf 8117414157133615939732) (lf 3539285) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614280857) (lf 51132995510293) (lf 132507057823917)) (node (node (lf 10773132750418941878306) (lf 3187075) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 1144019321196232862) (lf 1810525) (lf 141303419347121))) (node (node (node (lf 10134659219) (lf 3293453) (lf 10134659219) (lf 10134659219)) (node (lf 1053937981860438178) (lf 125358687682646) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 40136939708425) (lf 7181459523)) (node (node (lf 101715631349911) (lf 3473719) (lf 101715631349911) (lf 101715631349911)) (lf 1466419) (lf 6376005711) (lf 136904835899561)) (node (node (lf 12819095707) (lf 3473761) (lf 12819095707) (lf 12819095707)) (lf 103916399583387) (lf 52232641470487) (lf 61030076833871)) (node (node (lf 1026919682631073957) (lf 123155503644696) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 97322144410151951708749891) (lf 53332690001951) (lf 2039929))) (node (node (node (lf 10182836931263069331474) (lf 3227927) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 12684992683) (lf 131956697071716) (lf 12684992683) (lf 12684992683)) (lf 128107132035269) (lf 1603336999258325028)) (node (node (lf 32437539397651) (lf 3547567) (lf 32437539397651) (lf 32437539397651)) (lf 1482805) (lf 16040845519) (lf 13355938164705535475754)) (node (node (lf 123705863938201) (lf 3359083) (lf 123705863938201) (lf 123705863938201)) (lf 4094074925) (lf 119311441764505) (lf 140203907735727)) (node (node (lf 126455112851618) (lf 128654135607336) (lf 126455112851618) (lf 126455112851618)) (lf 55531042054213) (lf 140202833862815) (lf 2089087)))) (node (node (node (node (lf 110512261243017) (lf 141304291852528) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160357) (lf 123157785346106) (lf 128105521160357) (lf 128105521160357)) (lf 47833655337027) (lf 141302345490653)) (node (node (lf 47830433718291) (lf 3162407) (lf 47830433718291) (lf 47830433718291)) (lf 11879702699) (lf 15772262603) (lf 1612349146651181094)) (node (node (lf 6241361941) (lf 3342667) (lf 6241361941) (lf 6241361941)) (lf 846777897163456660) (lf 1080978823360118984) (lf 59930565189709)) (node (node (lf 15235113123) (lf 3424627) (lf 15235113123) (lf 15235113123)) (lf 4228341791) (lf 9150562459341049888920) (lf 1657386792527724592))) (node (node (node (lf 1695903) (lf 3482023) (lf 1695903) (lf 1695903)) (node (lf 10994520702001000833058) (lf 1638472) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127008023060679) (lf 9445746397716005191840)) (node (node (lf 1253401) (lf 3178801) (lf 1253401) (lf 1253401)) (lf 62125695672361) (lf 13758980293) (lf 128108608659657)) (node (node (lf 4228128799) (lf 3473751) (lf 4228128799) (lf 4228128799)) (lf 136351858458776) (lf 1531274456545656852) (lf 1067481769849749676)) (node (node (lf 125905424130211) (lf 3383707) (lf 125905424130211) (lf 125905424130211)) (lf 175926021685296) (lf 1567303803253391388) (lf 9445818464107210014928))) (node (node (node (lf 12013723795) (lf 3244303) (lf 12013723795) (lf 12013723795)) (node (lf 3288703019) (lf 136353804124246) (lf 3288703019) (lf 3288703019)) (lf 1477220814650114056) (lf 15369789635)) (node (node (lf 119307817394325) (lf 3391803) (lf 119307817394325) (lf 119307817394325)) (lf 3557187603) (lf 6375989319) (lf 132506789159081)) (node (node (lf 14966841503) (lf 3375461) (lf 14966841503) (lf 14966841503)) (lf 102816351084699) (lf 1540278906820018198) (lf 69826438291535)) (node (node (lf 3154452519) (lf 131951596797976) (lf 3154452519) (lf 3154452519)) (lf 13624729795) (lf 69825364418591) (lf 3080313))) (node (node (node (lf 99516071190675) (lf 3424537) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906250925) (lf 128658296356966) (lf 15906250925) (lf 15906250925)) (lf 128106595131529) (lf 130307497681093)) (node (node (lf 102814874558611) (lf 3195205) (lf 102814874558611) (lf 102814874558611)) (lf 1387141674136125460) (lf 62128917192783) (lf 13355938164155175485482)) (node (node (lf 123156108116120) (lf 3539307) (lf 123156108116120) (lf 123156108116120)) (lf 103916399665309) (lf 136903762043081) (lf 140203773485263)) (node (node (lf 26940786663461) (lf 139649252048936) (lf 26940786663461) (lf 26940786663461)) (lf 112713432342723) (lf 17114587343) (lf 210015244501054))))) (node (node (node (node (node (lf 548899) (lf 141304358756543) (lf 548899) (lf 548899)) (node (lf 1333088032240467976) (lf 123157382692916) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 125908377182403) (lf 1843297)) (node (node (lf 99516339658901) (lf 3244315) (lf 99516339658901) (lf 99516339658901)) (node (lf 1433647) (lf 131957099724906) (lf 1433647) (lf 1433647)) (lf 8560262138234951729288) (lf 1062977070778040516)) (node (node (lf 12550660251) (lf 3342663) (lf 12550660251) (lf 12550660251)) (lf 101716973740181) (lf 12396644407632502292552) (lf 131407411765419)) (node (node (lf 3422871587) (lf 3342701) (lf 3422871587) (lf 3422871587)) (lf 1564735) (lf 123709622493337) (lf 9372026984762366017710))) (node (node (node (lf 630813) (lf 3187075) (lf 630813) (lf 630813)) (node (lf 6789194545579406164104) (lf 136351925076026) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 47834057990211) (lf 141302345490593)) (node (node (lf 5838659603) (lf 3408169) (lf 5838659603) (lf 5838659603)) (lf 12819226795) (lf 1053955576194228418) (lf 128108608643271)) (node (node (lf 14832345243) (lf 3227987) (lf 14832345243) (lf 14832345243)) (lf 170428463464486) (lf 5704933395) (lf 13429720636300764741676)) (node (node (lf 29140078338083) (lf 3375481) (lf 29140078338083) (lf 29140078338083)) (lf 8523341855) (lf 14832722075) (lf 132507192074449))) (node (node (node (lf 1812111379) (lf 3211529) (lf 1812111379) (lf 1812111379)) (node (lf 129204227498147) (lf 126458065109076) (lf 129204227498147) (lf 129204227498147)) (lf 963883583378350274) (lf 6913040483)) (node (node (lf 1261021641035644936) (lf 3424565) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 132503030849709) (lf 15906513101) (lf 136904835915977)) (node (node (lf 6375596055) (lf 3342685) (lf 6375596055) (lf 6375596055)) (lf 11584834534455804051482) (lf 120960776315076) (lf 62129856929871)) (node (node (lf 125905692598437) (lf 3539327) (lf 125905692598437) (lf 125905692598437)) (lf 1597507) (lf 14832803997) (lf 9445818463007429755056))) (node (node (node (lf 46730922074131) (lf 3178773) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315267629) (lf 128657893703776) (lf 7315267629) (lf 7315267629)) (lf 128106595147973) (lf 15772442819)) (node (node (lf 6789122479188201341064) (lf 3350935) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3959840787) (lf 14966989007) (lf 9150634525732254580904)) (node (node (lf 6509830175) (lf 3539301) (lf 6509830175) (lf 6509830175)) (lf 855786745484361882) (lf 999917878962077846) (lf 140203907735787)) (node (node (lf 6912598055) (lf 102265856147496) (lf 6912598055) (lf 6912598055)) (lf 46734143692867) (lf 15101321423) (lf 136904835801273)))) (node (node (node (node (lf 1597603) (lf 140754602934462) (lf 1597603) (lf 1597603)) (node (lf 92919941079177) (lf 131953475846196) (lf 92919941079177) (lf 92919941079177)) (lf 125908377247941) (lf 53332555735073)) (node (node (lf 810733705035423890) (lf 3277089) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 7449485359) (lf 136355548954736) (lf 7449485359) (lf 7449485359)) (lf 1486230763086635074) (lf 1062977070777794724)) (node (node (lf 2214830107) (lf 3457353) (lf 2214830107) (lf 2214830107)) (lf 103916265447573) (lf 123709085573321) (lf 1071986469458493610)) (node (node (lf 11476967587) (lf 3408241) (lf 11476967587) (lf 11476967587)) (lf 8523341883) (lf 136904298930377) (lf 9372022478413690945710))) (node (node (node (lf 1679517) (lf 3260675) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123400) (lf 117661166649416) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 12027736546106405347394) (lf 141302345474257)) (node (node (lf 118207768879251) (lf 3522857) (lf 118207768879251) (lf 118207768879251)) (lf 16040583343) (lf 5436448837) (lf 1071984270166999238)) (node (node (lf 12684861589) (lf 3424597) (lf 12684861589) (lf 12684861589)) (lf 1396149972701069334) (lf 1744981) (lf 130307900350669)) (node (node (lf 55528357437477) (lf 3473785) (lf 55528357437477) (lf 55528357437477)) (lf 139650796044462) (lf 122060556288154) (lf 141303419347177))) (node (node (node (lf 5570224147) (lf 3195149) (lf 5570224147) (lf 5570224147)) (node (lf 129205167055019) (lf 1736788) (lf 129205167055019) (lf 129205167055019)) (lf 1035945575865442498) (lf 7181492323)) (node (node (lf 84122774184073) (lf 3359031) (lf 84122774184073) (lf 84122774184073)) (lf 131953275027628) (lf 8707854109071898132676) (lf 132506789388489)) (node (node (lf 12819112095) (lf 3375457) (lf 12819112095) (lf 12819112095)) (lf 105016045559979) (lf 120960574849172) (lf 69826572574799)) (node (node (lf 1026915284316102818) (lf 109961363914776) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 6644342851) (lf 1826911) (lf 203416228479026))) (node (node (node (lf 46731190542357) (lf 3326229) (lf 46731190542357) (lf 46731190542357)) (node (lf 90673421238059478307651620) (lf 139653010145376) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 119310502125705) (lf 59930162274341)) (node (node (lf 7969822190145161576584) (lf 3473729) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12550824099) (lf 16040714443) (lf 59930565173291)) (node (node (lf 6509830169) (lf 3457383) (lf 6509830169) (lf 6509830169)) (lf 4094124061) (lf 123709622509781) (lf 132507192058063)) (node (node (lf 127005338443943) (lf 123156577386536) (lf 127005338443943) (lf 127005338443943)) (lf 55531042021443) (lf 140202833862871) (lf 136904768684216)))) (node (node (node (node (lf 145138219417609) (lf 141304358969569) (lf 145138219417609) (lf 145138219417609)) (node (lf 128104447402121) (lf 109963645616186) (lf 128104447402121) (lf 128104447402121)) (lf 1026937276964839618) (lf 1585320401457250336)) (node (node (lf 954862087519273109) (lf 3227941) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4228243495) (lf 139654620758136) (lf 4228243495) (lf 4228243495)) (lf 129206509478091) (lf 56631493189671)) (node (node (lf 4093911069) (lf 3195211) (lf 4093911069) (lf 4093911069)) (lf 846777897163571348) (lf 132506252353741) (lf 62129722712165)) (node (node (lf 12013854883) (lf 3506545) (lf 12013854883) (lf 12013854883)) (lf 8523341871) (lf 9150593986187843240136) (lf 1657386792662171728))) (node (node (node (lf 647215) (lf 3350935) (lf 647215) (lf 647215)) (node (lf 58827831877675) (lf 128656283091016) (lf 58827831877675) (lf 58827831877675)) (lf 127007083520195) (lf 141302345375905)) (node (node (lf 117657945956498) (lf 3260715) (lf 117657945956498) (lf 117657945956498)) (lf 62125695688745) (lf 7315497029) (lf 1071983720075411622)) (node (node (lf 1302559) (lf 3359063) (lf 1302559) (lf 1302559)) (lf 136901614182553) (lf 1531274456545771588) (lf 1080994218402152652)) (node (node (lf 10773348923201055662114) (lf 3219847) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 4228358193) (lf 53332555767885) (lf 141303419314385))) (node (node (node (lf 10403094675) (lf 3326221) (lf 10403094675) (lf 10403094675)) (node (lf 1053944578930204834) (lf 126458199326806) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 44535120453641) (lf 7181459491)) (node (node (lf 119307280507017) (lf 3506487) (lf 119307280507017) (lf 119307280507017)) (lf 434227) (lf 7449747535) (lf 128108474212521)) (node (node (lf 14966579355) (lf 3490145) (lf 14966579355) (lf 14966579355)) (lf 105015911276715) (lf 47834326425623) (lf 61030076833839)) (node (node (lf 1368103) (lf 125354526933016) (lf 1368103) (lf 1368103)) (lf 13356277955) (lf 69825498701903) (lf 3080313))) (node (node (node (lf 10182981046451145187346) (lf 3277079) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 15906218155) (lf 136354743648356) (lf 15906218155) (lf 15906218155)) (lf 114912455598217) (lf 13134568224772871192612)) (node (node (lf 1270031589472165906) (lf 3457347) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 29140480991253) (lf 8781650092566125297862) (lf 109411845445267746617638954)) (node (node (lf 88521290514584) (lf 3391851) (lf 88521290514584) (lf 88521290514584)) (lf 4094074909) (lf 123709622509769) (lf 140203773485287)) (node (node (lf 126455515512999) (lf 131952670539816) (lf 126455515512999) (lf 126455515512999)) (lf 55531042086981) (lf 14967038159) (lf 69826438225983)))) (node (node (node (node (lf 11275534473) (lf 141304291852512) (lf 11275534473) (lf 11275534473)) (node (lf 128104447385737) (lf 125356808634426) (lf 128104447385737) (lf 128104447385737)) (lf 56629748359235) (lf 123710025179345)) (node (node (lf 2080579607) (lf 3211559) (lf 2080579607) (lf 2080579607)) (lf 11879702695) (lf 13893198019) (lf 1612345298024710182)) (node (node (lf 6241624093) (lf 3178833) (lf 6241624093) (lf 6241624093)) (lf 4228276263) (lf 1080987069898670284) (lf 59930565189677)) (node (node (lf 8338730055520019054755) (lf 3473779) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8523341883) (lf 9150593986187843141784) (lf 132507192107241))) (node (node (node (lf 1695919) (lf 3514795) (lf 1695919) (lf 1695919)) (node (lf 10994736874783114616866) (lf 139651399532616) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 118211393151171) (lf 9445746397716005126304)) (node (node (lf 18143619768341) (lf 3211569) (lf 18143619768341) (lf 18143619768341)) (lf 7583703085) (lf 14832738507) (lf 128108608659625)) (node (node (lf 6375612447) (lf 3490135) (lf 6375612447) (lf 6375612447)) (lf 136351858360472) (lf 121510599237829) (lf 1080994217999302828)) (node (node (lf 99517413499043) (lf 3408255) (lf 99517413499043) (lf 99517413499043)) (lf 175926021685280) (lf 15101305045) (lf 9445818464107210014896))) (node (node (node (lf 12013756563) (lf 3260687) (lf 12013756563) (lf 12013756563)) (node (lf 3020251173) (lf 1753174) (lf 3020251173) (lf 3020251173)) (lf 1477224663142154248) (lf 15369789603)) (node (node (lf 101715094446217) (lf 3440955) (lf 101715094446217) (lf 101715094446217)) (lf 483379) (lf 7449731143) (lf 136904835670185)) (node (node (lf 8191210140627843104918) (lf 3391845) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844221098) (lf 1540282755446259734) (lf 69826438291503)) (node (node (lf 56628003282983) (lf 136349643374616) (lf 56628003282983) (lf 56628003282983)) (lf 15235342531) (lf 12913153249393488019486) (lf 3080313))) (node (node (node (lf 117108257235091) (lf 3490073) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992677) (lf 131956831289446) (lf 12684992677) (lf 12684992677)) (lf 128107668971721) (lf 125909316706469)) (node (node (lf 10537361555) (lf 3342661) (lf 10537361555) (lf 10537361555)) (lf 1387137825643986964) (lf 53331750395977) (lf 131407546245323)) (node (node (lf 1335331) (lf 3178861) (lf 1335331) (lf 1335331)) (lf 103916332548268) (lf 119311441666201) (lf 140203773485231)) (node (node (lf 22542605918217) (lf 102266661453876) (lf 22542605918217) (lf 22542605918217)) (lf 117111478853827) (lf 17114587295) (lf 1720444884026638398))))) (node (node (node (node (node (lf 141841429446674) (lf 140203773386943) (lf 141841429446674) (lf 141841429446674)) (node (lf 1333091880732508168) (lf 125356405981236) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 117111747322053) (lf 53332690051153)) (node (node (lf 117108525703317) (lf 3277083) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719403) (lf 136355146301546) (lf 3288719403) (lf 3288719403)) (lf 8560262142083443769480) (lf 1062977070778040484)) (node (node (lf 12550627475) (lf 3375433) (lf 12550627475) (lf 12550627475)) (lf 103915996995733) (lf 12396716465226540220488) (lf 129207851638955)) (node (node (lf 6644097059) (lf 3285391) (lf 6644097059) (lf 6644097059)) (lf 516155) (lf 136903762026697) (lf 8855513644349823500462))) (node (node (node (lf 630829) (lf 3195139) (lf 630829) (lf 630829)) (node (lf 8560118009301034123428) (lf 1523770) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56630687883331) (lf 123709890961617)) (node (node (lf 5838725143) (lf 3424553) (lf 5838725143) (lf 5838725143)) (lf 16040452267) (lf 1679437) (lf 128108608643239)) (node (node (lf 10805813397) (lf 3342675) (lf 10805813397) (lf 10805813397)) (lf 170428463464470) (lf 5839151171) (lf 132507057873125)) (node (node (lf 55528357404707) (lf 3408249) (lf 55528357404707) (lf 55528357404707)) (lf 140200551866543) (lf 14966939803) (lf 132507192074417))) (node (node (node (lf 3422724115) (lf 3227913) (lf 3422724115) (lf 3422724115)) (node (lf 129205167038635) (lf 128657088397396) (lf 129205167038635) (lf 129205167038635)) (lf 1035941177416278210) (lf 7181475939)) (node (node (lf 1261025489527685128) (lf 3473717) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 132503030849705) (lf 14832738501) (lf 136904835915945)) (node (node (lf 6375858207) (lf 3277151) (lf 6375858207) (lf 6375858207)) (lf 11584834534455803985946) (lf 990910679573102740) (lf 69826572574823)) (node (node (lf 125906229469349) (lf 92369177608216) (lf 125906229469349) (lf 125906229469349)) (lf 4765294659) (lf 123709890928845) (lf 811091))) (node (node (node (lf 46731190509587) (lf 3195157) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094009381) (lf 131956428636256) (lf 4094009381) (lf 4094009381)) (lf 110514274869385) (lf 15772442787)) (node (node (lf 7969714099905612644488) (lf 3375425) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12550840499) (lf 16040730831) (lf 9150666052579047833768)) (node (node (lf 2214830105) (lf 3359079) (lf 2214830105) (lf 2214830105)) (lf 1548349) (lf 122060287959190) (lf 132507192090831)) (node (node (lf 10847144907794660253730) (lf 109962437656616) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 55530236715075) (lf 17114603743) (lf 140754200363224)))) (node (node (node (node (lf 13020446866) (lf 1153061708313116862) (lf 13020446866) (lf 13020446866)) (node (lf 128104447402149) (lf 136351522422836) (lf 128104447402149) (lf 128104447402149)) (lf 954875284611965122) (lf 1585320401457348688)) (node (node (lf 954848893111279762) (lf 3391779) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3154468903) (lf 1966192) (lf 3154468903) (lf 3154468903)) (lf 1486246156383649867) (lf 1892455)) (node (node (lf 1946378261) (lf 3490121) (lf 1946378261) (lf 1946378261)) (lf 101716973625493) (lf 132505178595529) (lf 1062978719843958954)) (node (node (lf 12013838499) (lf 3441009) (lf 12013838499) (lf 12013838499)) (lf 516143) (lf 123709622395033) (lf 1974385))) (node (node (node (lf 1679533) (lf 3285391) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034107016) (lf 123158724870216) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12027736550504854511682) (lf 123709890896033)) (node (node (lf 118208171548823) (lf 3162411) (lf 118208171548823) (lf 118208171548823)) (lf 8781505959783715651750) (lf 6241787981) (lf 1071984270166999206)) (node (node (lf 14832345237) (lf 3473749) (lf 14832345237) (lf 14832345237)) (lf 101716973658265) (lf 51132995624981) (lf 130307900350637)) (node (node (lf 55528894308389) (lf 3506553) (lf 55528894308389) (lf 55528894308389)) (lf 139650796044446) (lf 14765605018) (lf 132507057856721))) (node (node (node (lf 5570256915) (lf 3244301) (lf 5570256915) (lf 5570256915)) (node (lf 129205167022243) (lf 139652204838996) (lf 129205167022243) (lf 129205167022243)) (lf 1646665) (lf 6913024067)) (node (node (lf 101715094462613) (lf 3408183) (lf 101715094462613) (lf 101715094462613)) (lf 131953275027624) (lf 1695823) (lf 132506789388457)) (node (node (lf 14966595743) (lf 3408225) (lf 14966595743) (lf 14966595743)) (lf 105016045559963) (lf 990910679573102740) (lf 69826572574767)) (node (node (lf 1026919682362613922) (lf 116558433779736) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 5570617411) (lf 53332690001999) (lf 1859763))) (node (node (node (lf 46732801155093) (lf 3162391) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686315) (lf 126459138850916) (lf 11879686315) (lf 11879686315)) (lf 128106595147913) (lf 1603340847750594628)) (node (node (lf 7969822190145161560200) (lf 3506497) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12550824083) (lf 14966972615) (lf 61030076801067)) (node (node (lf 10625756950164884652056) (lf 3506535) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 33539064504365) (lf 119311441764553) (lf 132507192058031)) (node (node (lf 127005338427555) (lf 125355600674856) (lf 127005338427555) (lf 127005338427555)) (lf 46734412161093) (lf 123710025162911) (lf 1153058409375531192)))) (node (node (node (node (lf 145140366901257) (lf 141304358904033) (lf 145140366901257) (lf 145140366901257)) (node (lf 97318121808009) (lf 116560715481146) (lf 97318121808009) (lf 97318121808009)) (lf 1026937276964864197) (lf 1585320401323032608)) (node (node (lf 1237015) (lf 3309861) (lf 1237015) (lf 1237015)) (node (lf 7449468967) (lf 2080894) (lf 7449468967) (lf 7449468967)) (lf 13758980291) (lf 61029808136231)) (node (node (lf 6241394717) (lf 3244363) (lf 6241394717) (lf 6241394717)) (lf 828761849185206420) (lf 132506252353737) (lf 62129722712141)) (node (node (lf 15235080355) (lf 3359091) (lf 15235080355) (lf 15235080355)) (lf 8523341855) (lf 8265118743802991411352) (lf 1657386792662171696))) (node (node (node (lf 148439304618014) (lf 3416479) (lf 148439304618014) (lf 148439304618014)) (node (lf 58827831894059) (lf 131954818023496) (lf 58827831894059) (lf 58827831894059)) (lf 118211393167559) (lf 9445746397716005191888)) (node (node (lf 117658348617879) (lf 3309867) (lf 117658348617879) (lf 117658348617879)) (lf 7583703087) (lf 7315628109) (lf 132506789404901)) (node (node (lf 2214846491) (lf 3408215) (lf 2214846491) (lf 2214846491)) (lf 101716906541208) (lf 1531274456545771540) (lf 1080994218402152620)) (node (node (lf 95119098552483) (lf 3416479) (lf 95119098552483) (lf 95119098552483)) (lf 4228259873) (lf 53332555767837) (lf 141303419314353))) (node (node (node (lf 12013707411) (lf 3162383) (lf 12013707411) (lf 12013707411)) (node (lf 1053944579064422562) (lf 128657222615126) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 44535120437257) (lf 15504023779)) (node (node (lf 119309428007063) (lf 3522871) (lf 119309428007063) (lf 119309428007063)) (lf 3959857203) (lf 5302214727) (lf 136905372803273)) (node (node (lf 12819095703) (lf 3514795) (lf 12819095703) (lf 12819095703)) (lf 105015911276699) (lf 1540282755446358086) (lf 69826438324303)) (node (node (lf 2751782947) (lf 126454038577176) (lf 2751782947) (lf 2751782947)) (lf 13624713411) (lf 69825498701855) (lf 3080313))) (node (node (node (lf 10182981059645553156114) (lf 3375385) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 11879686309) (lf 1867876) (lf 11879686309) (lf 11879686309)) (lf 128107668906181) (lf 1603340847750348836)) (node (node (lf 102815008792731) (lf 3490115) (lf 102815008792731) (lf 102815008792731)) (lf 33538661720085) (lf 1712209) (lf 13355938164705535279146)) (node (node (lf 123156108132508) (lf 3441003) (lf 123156108132508) (lf 123156108132508)) (lf 11658617006051033448476) (lf 136904298930391) (lf 131407411994831)) (node (node (lf 126455515504802) (lf 136350717116456) (lf 126455515504802) (lf 126455515504802)) (lf 11953868503918762827842) (lf 17114587351) (lf 210015244632158)))) (node (node (node (node (lf 13423018121) (lf 141304291786976) (lf 13423018121) (lf 13423018121)) (node (lf 101716705222793) (lf 126456320278586) (lf 101716705222793) (lf 101716705222793)) (lf 47834058006599) (lf 141302345490649)) (node (node (lf 47830836387863) (lf 3227943) (lf 47830836387863) (lf 47830836387863)) (lf 12819243183) (lf 129206509461699) (lf 1612349146650951718)) (node (node (lf 10805813403) (lf 3211601) (lf 10805813403) (lf 10805813403)) (lf 4228276247) (lf 1080987069898653896) (lf 62129722662989)) (node (node (lf 1351717) (lf 3506547) (lf 1351717) (lf 1351717)) (lf 69823216705583) (lf 9150593986187708924056) (lf 141303419363565))) (node (node (node (lf 13825851550) (lf 3547567) (lf 13825851550) (lf 13825851550)) (node (lf 102816082665643) (lf 117661971955796) (lf 102816082665643) (lf 102816082665643)) (lf 127007486173379) (lf 9445746397715736690848)) (node (node (lf 13745439023113) (lf 3309873) (lf 13745439023113) (lf 13745439023113)) (lf 7583703081) (lf 15906480331) (lf 136905372803303)) (node (node (lf 2080595991) (lf 3539287) (lf 2080595991) (lf 2080595991)) (lf 1531963) (lf 121510599237781) (lf 1957999)) (node (node (lf 125905692565667) (lf 3441023) (lf 125905692565667) (lf 125905692565667)) (lf 1441185969645944864) (lf 15101305037) (lf 8892402629997261095088))) (node (node (node (lf 801725406134829203) (lf 3293455) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 4094009387) (lf 139652339056726) (lf 4094009387) (lf 4094009387)) (lf 1477224663142137864) (lf 15772475619)) (node (node (lf 119307280490633) (lf 3506491) (lf 119307280490633) (lf 119307280490633)) (lf 417827) (lf 7449862223) (lf 9150666052579048063176)) (node (node (lf 1318945) (lf 3424613) (lf 1318945) (lf 1318945)) (lf 855787295844221082) (lf 122610110881991) (lf 110620845065368920025317422)) (node (node (lf 6912548903) (lf 1245208) (lf 6912548903) (lf 6912548903)) (lf 15235375299) (lf 12913288357932668928030) (lf 141303956185305))) (node (node (node (lf 99516339626131) (lf 3522841) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906218149) (lf 136354877866086) (lf 15906218149) (lf 15906218149)) (lf 8560262142083443769540) (lf 130307766132933)) (node (node (lf 12550643867) (lf 3162439) (lf 12550643867) (lf 12550643867)) (lf 1387141674136010772) (lf 62127843418185) (lf 130307900137643)) (node (node (lf 2617548835) (lf 3195245) (lf 2617548835) (lf 2617548835)) (lf 103916332548252) (lf 136903762043033) (lf 140203773452495)) (node (node (lf 26940786663433) (lf 109963242962996) (lf 26940786663433) (lf 26940786663433)) (lf 125907571876035) (lf 140202699579599) (lf 1720444884026638398))))) (node (node (node (node (node (lf 1335443) (lf 140754603065566) (lf 1335443) (lf 1335443)) (node (lf 1333091880732491784) (lf 126455917625396) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 125907840344261) (lf 53332690051105)) (node (node (lf 117110136316053) (lf 3178785) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719399) (lf 1917034) (lf 3288719399) (lf 3288719399)) (lf 8560262142083443753096) (lf 1044961022799544484)) (node (node (lf 837756402579759250) (lf 3408201) (lf 837756402579759250) (lf 837756402579759250)) (lf 99517816152213) (lf 12396716473473078771788) (lf 1071986469458690250)) (node (node (lf 87650737709102135901454371) (lf 3309935) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228341807) (lf 119311307448473) (lf 9372026984762365821102))) (node (node (node (lf 147339658756124) (lf 3219847) (lf 147339658756124) (lf 147339658756124)) (node (lf 8560081976655523119240) (lf 139650460008506) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56630687948871) (lf 141302345474265)) (node (node (lf 10256777031044749778962) (lf 3457321) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 12819226791) (lf 5167996997) (lf 131407277777095)) (node (node (lf 12684894365) (lf 3375445) (lf 12684894365) (lf 12684894365)) (lf 170427658059798) (lf 5839151123) (lf 132507057873101)) (node (node (lf 55528894275619) (lf 3424633) (lf 55528894275619) (lf 55528894275619)) (lf 140200551866527) (lf 14899970250) (lf 141303419363537))) (node (node (node (lf 5570207763) (lf 3326217) (lf 5570207763) (lf 5570207763)) (node (lf 102816082649251) (lf 131955623329876) (lf 102816082649251) (lf 102816082649251)) (lf 1035945575462789314) (lf 6778806339)) (node (node (lf 1261025489527668744) (lf 3506485) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 132503030833321) (lf 15906480325) (lf 128108608430249)) (node (node (lf 10805829787) (lf 3318163) (lf 10805829787) (lf 10805829787)) (lf 11584834533905444192282) (lf 120960776315028) (lf 62129856897103)) (node (node (lf 125906229502117) (lf 98966247473176) (lf 125906229502117) (lf 125906229502117)) (lf 5033730115) (lf 123709890928797) (lf 811059))) (node (node (node (lf 46732801122323) (lf 3227925) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315234853) (lf 136354475212896) (lf 7315234853) (lf 7315234853)) (lf 119311039013063) (lf 8634112179769926238370)) (node (node (lf 7969822190145161576596) (lf 3408193) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12148170915) (lf 13893198023) (lf 9150666052578913616040)) (node (node (lf 53328528777241) (lf 3408231) (lf 53328528777241) (lf 53328528777241)) (lf 4094124085) (lf 118761685827734) (lf 132507192090799)) (node (node (lf 96218610196643) (lf 116559507521576) (lf 96218610196643) (lf 96218610196643)) (lf 46734412128323) (lf 15101321375) (lf 140754200363192)))) (node (node (node (node (lf 1122313) (lf 140203706269886) (lf 1122313) (lf 1122313)) (node (lf 101716168335497) (lf 1474612) (lf 101716168335497) (lf 101716168335497)) (lf 1026932878649893058) (lf 1585320401457348640)) (node (node (lf 954862087250813074) (lf 3178789) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4228243499) (lf 139654083887216) (lf 4228243499) (lf 4228243499)) (lf 113813212455107) (lf 61029808365639)) (node (node (lf 4093878299) (lf 3539273) (lf 4093878299) (lf 4093878299)) (lf 103915996881045) (lf 132506252353743) (lf 1071985919098699946)) (node (node (lf 15235063971) (lf 3457393) (lf 15235063971) (lf 15235063971)) (lf 516127) (lf 136904298930329) (lf 62129856946225))) (node (node (node (lf 13691617436) (lf 3293443) (lf 13691617436) (lf 13691617436)) (node (lf 1400875) (lf 125357748158536) (lf 1400875) (lf 1400875)) (lf 113812943986883) (lf 141302345474209)) (node (node (lf 118208171532435) (lf 3195179) (lf 118208171532435) (lf 118208171532435)) (lf 1450033) (lf 7315529805) (lf 1044962122311188646)) (node (node (lf 14832607389) (lf 3490133) (lf 14832607389) (lf 14832607389)) (lf 136901614280873) (lf 46734814781461) (lf 132507057823949)) (node (node (lf 55528894341157) (lf 3539321) (lf 55528894341157) (lf 55528894341157)) (lf 139650795946142) (lf 14899822746) (lf 141303419347153))) (node (node (node (lf 82814444134824463330082835) (lf 3260685) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 837765199746654370) (lf 123159664394326) (lf 837765199746654370) (lf 837765199746654370)) (lf 44535120453701) (lf 6913024035)) (node (node (lf 119307280507029) (lf 3424567) (lf 119307280507029) (lf 119307280507029)) (lf 131953275011240) (lf 5436465223) (lf 136904835899593)) (node (node (lf 10671579287) (lf 3440993) (lf 10671579287) (lf 10671579287)) (lf 103916399648923) (lf 1761367) (lf 69826438324327)) (node (node (lf 1026919682631049378) (lf 117657945423896) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 6644359235) (lf 69825498701911) (lf 1851570))) (node (node (node (lf 46732801187861) (lf 3211543) (lf 46732801187861) (lf 46732801187861)) (node (lf 11611234469) (lf 128658162139236) (lf 11611234469) (lf 11611234469)) (lf 119311039013061) (lf 1603340847750594596)) (node (node (lf 1269787) (lf 3522881) (lf 1269787) (lf 1269787)) (lf 837768498751226002) (lf 16040714439) (lf 13355938164705535475786)) (node (node (lf 123705863954585) (lf 3539303) (lf 123705863954585) (lf 123705863954585)) (lf 33539064504349) (lf 136903762043093) (lf 140203907735759)) (node (node (lf 95668787273890) (lf 126455112319016) (lf 95668787273890) (lf 95668787273890)) (lf 55530505183301) (lf 140202833862863) (lf 1153058409375531192)))) (node (node (node (node (lf 145140367032329) (lf 141303956250849) (lf 145140367032329) (lf 145140367032329)) (node (lf 128104984289445) (lf 117660227125306) (lf 128104984289445) (lf 128104984289445)) (lf 1630279) (lf 123710025212121)) (node (node (lf 1677910035) (lf 3326245) (lf 1677910035) (lf 1677910035)) (lf 7449600047) (lf 129206375243971) (lf 1612349146651181126)) (node (node (lf 4093878293) (lf 3293515) (lf 4093878293) (lf 4093878293)) (lf 846776247694688404) (lf 1008921229322191048) (lf 62129722712109)) (node (node (lf 12013887651) (lf 3391859) (lf 12013887651) (lf 12013887651)) (lf 4228341807) (lf 9150593986187843240088) (lf 1657386792661942320))) (node (node (node (lf 1433759) (lf 3449251) (lf 1433759) (lf 1433759)) (node (lf 58827831861283) (lf 136352864600136) (lf 58827831861283) (lf 58827831861283)) (lf 127007486189767) (lf 8302034753247350751392)) (node (node (lf 117658348609682) (lf 3457325) (lf 117658348609682) (lf 117658348609682)) (lf 3288703017) (lf 14027432139) (lf 136904835916005)) (node (node (lf 2214846487) (lf 3424599) (lf 2214846487) (lf 2214846487)) (lf 136351858458792) (lf 1531270608053633044) (lf 1080994218401956012)) (node (node (lf 99517145063587) (lf 3359103) (lf 99517145063587) (lf 99517145063587)) (lf 4094042145) (lf 1567305453124812828) (lf 132506789224625))) (node (node (node (lf 10403111059) (lf 3211535) (lf 10403111059) (lf 10403111059)) (node (lf 1417261) (lf 131955757547606) (lf 1417261) (lf 1417261)) (lf 1477224663142154308) (lf 15772459235)) (node (node (lf 88520954912905) (lf 3359035) (lf 88520954912905) (lf 88520954912905)) (lf 3557187619) (lf 6375989323) (lf 136905372803241)) (node (node (lf 14966579351) (lf 3539297) (lf 14966579351) (lf 14966579351)) (lf 105015911211163) (lf 1540282755446358038) (lf 69826438324271)) (node (node (lf 56627600613411) (lf 128653061865496) (lf 56627600613411) (lf 56627600613411)) (lf 15235326147) (lf 69825364418639) (lf 3080313))) (node (node (node (lf 86321931657363) (lf 3408153) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685025453) (lf 139653278580836) (lf 12685025453) (lf 12685025453)) (lf 119310502109321) (lf 128108474425541)) (node (node (lf 10671595675) (lf 3178821) (lf 10671595675) (lf 10671595675)) (lf 1387141674136125476) (lf 53331750412361) (lf 13355929156955920744490)) (node (node (lf 123156108132504) (lf 3457387) (lf 123156108132504) (lf 123156108132504)) (lf 103916399665325) (lf 123709622509721) (lf 131407411994799)) (node (node (lf 1384489) (lf 1376296) (lf 1384489) (lf 1384489)) (lf 11953940561512800755778) (lf 14967038111) (lf 210015244632126)))) (node (node (node (node (lf 13423149193) (lf 141303889133792) (lf 13423149193) (lf 13423149193)) (node (lf 128105521225897) (lf 128655343566906) (lf 128105521225897) (lf 128105521225897)) (lf 56630151028807) (lf 123710025179297)) (node (node (lf 5838675991) (lf 3309863) (lf 5838675991) (lf 5838675991)) (lf 16040468655) (lf 15772278987) (lf 13208364209366475784230)) (node (node (lf 10537361557) (lf 3244369) (lf 10537361557) (lf 10537361557)) (lf 3422871575) (lf 5839167571) (lf 62129722662957)) (node (node (lf 29139809902627) (lf 3539315) (lf 29139809902627) (lf 29139809902627)) (lf 69823216705567) (lf 14967087307) (lf 132507192107217))) (node (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 129204361732267) (lf 123159530176596) (lf 129204361732267) (lf 129204361732267)) (lf 127008023044291) (lf 9445746396616225063072)) (node (node (lf 18143619751945) (lf 3375413) (lf 18143619751945) (lf 18143619751945)) (lf 11216124826914795126824) (lf 14027432133) (lf 132506789404873)) (node (node (lf 6375596059) (lf 3178845) (lf 6375596059) (lf 6375596059)) (lf 94902964506261946789871642) (lf 119311307415701) (lf 62129856929895)) (node (node (lf 125906229436579) (lf 3473791) (lf 125906229436579) (lf 125906229436579)) (lf 175926021586976) (lf 15101304989) (lf 9445818464107209818288))) (node (node (node (lf 1220629) (lf 3326223) (lf 1220629) (lf 1220629)) (node (lf 3288703013) (lf 125359358771296) (lf 3288703013) (lf 3288703013)) (lf 114912455614661) (lf 15504007363)) (node (node (lf 101715631349897) (lf 3522875) (lf 101715631349897) (lf 101715631349897)) (lf 417811) (lf 14027448523) (lf 9150666052579048063144)) (node (node (lf 2214846489) (lf 3457381) (lf 2214846489) (lf 2214846489)) (lf 855787295844155546) (lf 122609976533143) (lf 110621361578709332567638062)) (node (node (lf 56628003266595) (lf 139648178307096) (lf 56628003266595) (lf 56628003266595)) (lf 1017924579749298371) (lf 12913288357382309134366) (lf 141303956185273))) (node (node (node (lf 117108525670547) (lf 3162395) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906349229) (lf 1884262) (lf 15906349229) (lf 15906349229)) (lf 7969930299079227113608) (lf 128108474179749)) (node (node (lf 102815008776339) (lf 3211591) (lf 102815008776339) (lf 102815008776339)) (lf 103916265447603) (lf 62128917192781) (lf 131407411962059)) (node (node (lf 2885984291) (lf 3244397) (lf 2885984291) (lf 2885984291)) (lf 103916332482716) (lf 123709622493385) (lf 140203773452463)) (node (node (lf 26940786647049) (lf 116560312827956) (lf 26940786647049) (lf 26940786647049)) (lf 117111747289283) (lf 140202699579551) (lf 141304358887647))))))
set_option maxRecDepth 524288 in
private def p2438096 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32b62da8cab8a42148c5644ca995860c9241bc16b0fb6269c41b838511d20eea653c6450e320fcc3364ca5919626e443a4ca385b61f2a650c3231676233a64fc6450e2619b2412c9b3104932760b583c095a72b4c01a4c9b84ca326612f83b8992f105c2ac4c95813e1562649c26504be0f02648c38f014a323e1698324991b1be437884a90915322e3a78c289913058c1c783be990f0cbc1164c8580d20be2453c06d114d320e34c8abb95762592640c16b0c2531fe1b383ba98fb14f418b4c7b85aa0d9c17b48499092009a63cc51f18ef01b429a4c7587e219b2639c06d159f2db4336482390462b3a638c4210aa931be4d6883b0a6931b603682f898d700d43ae885d128e261a634cb5f0cdd24464d8891086fb0f5425c841286f70df4014837a98cf20fc4db8ab097bb144c5ee4c6580b202c2631c4c3097e1a0a630c76d18bf07b43564c3f888230fa62ec4c50819316e005843f18b31aac62bc6af0eda07ba62ac4c50825314e3b687c098a319543434c4f8022031a626c58d0c79306e21b86aa9183306c4604c4b8ae2159a624c6bf0d59311e3e18c45853e1ee2621c1e7045131065b98536921726444854c3f8ed61aaa61ec7110d0530ee32081d30d6530e631180ea986f105c3594c3588121532619c3851863074c1914c2f87362f3a616c28b077d30ae5b289a498530e443fb4c278c82074c3564c2586621fa2611c3310fcd308632e86aa983f20fc4998554983b1d8c5874c1b936a228a60cc5cf182f0e443fc4c158b9e2f3c609cb3d0aa924de4d4893698232b842aa4c0f937224ca606c2bd040d302e5968958981307143668684980f192c602c4210d2d300e32b87ce98030204082805c9777071436686570e4a1a1242fc4d1177520ce2a08316905b00d4419885e8bb7216c41689450bb52ffe3c8861297fb14043094bfb92ca26e44824bf98f9a1c225fbc1050b5d2f165e2853897eb24a44da894c97e71f2429b4bf18c1611725f7c3d308892fb616982fa97d704141b14be98e5e00ba455c83d11552f9e3ac87f4914b26a44524be596aa25625f1cb6d16552f862e987fa97bf10243414bdd8e5e1f0a5edc2b5104d2f663a28bd78c861a5a5eac42117a7190c34d4bd18c861d1434c4bcf8b9e1fe25e6c77d100d2f2e21c86aa97932d544a54bc7854e00f25e2c92b0c2a2f0e41b894e95b72b6c4db4bc18d7a1f925dfcbb911cd2ef62e986131777134c3fa4bb9936a23025dbcb470fe92ed62f0856492b726d44ad487b92aa21ea59dcb3b0fed2ece2f5880a97631b543f2469f8e9e1a7a5d7c4050a852eb64658bab937223925d4c837134d21fe45c89b110fd2e9e4748ba5906e269c3ea4ba38db62d8a5d0c7f909ba1fda5cfc2e506b922064d9888096af1f5c5ab87f8973b155426d87f497371d2c3fa4b99907e26dc3fc4b978ede143c3df4b95881600ba453c51f0a6d20e641c88a6972717cc5c8c49f0b5d2e3e1ff8542971b1da44044b8b8ade1faa5c4c5790fc92e1e1918b85958222fa5c1c83512cd2e062e5856496872d0c1014b7f8bee15a25becabb11952dee59b82f696f312842d74b778b7616a2464c83d11912dd62ba8b3496e724a441a8b71934a1f5a5b7c7d9134a26d446082fa907720ec4974b6d8a6e257e4af899112592dae4978b6992aa231a5b3c90716cb26d44944b63865e1faa5b0c67116bf2b9c4624b5d8e8a2d6e3ed8b598fee2d5e4d18b55937226da5a9c7db0d2e2d4659689a2969f19c457ecafd0fb12d363e68310969717d42b44b498c8619c25a3cabb136d22764d0889c91af20fc46b4b439686229a42bc4391671209e01a882710ad2d1635b87e4921b20ec4864b43907226ac3ed4b418b0a1f9259fc4270aaa137434b4827904e22040794b3d926e2cee4d489bc920326844804b398ada159a59bc7d915f72bec4604b35902e1f92599c4390af2159a598c885116726144594b2f85a6077417d869b117e2cb64dc896496570fc43384b298c8619ba593c56f0ac902ee16989b7137a20fc41b88bf11ca233c17c83bb01760c92592c28504712c8e48889b111ed2c863438685098e1cc40174b1f8d0e1a14263840c963b13bc5884b1b8efe13bc01e4b19849a1c3a58bc6450e261bc258ac1e90d8a1aba589c7610e1d25c64dc897096230aac01e4b0f9022201a586c6450df12c2e25e8273005d2c2639f8a60960f12f42d64b05869e16a2581c23d06bd2c0633087ce95ff196c3e74afd92b62bee4da89a495f31f545334af7814a028c5794af591a225ae4c8896a95e707840f18af1954e0012577c19d0d112bb602c87ce95d70e9c2ff880e95d304142d44ae79072257a572c09f06492b8e0ee832295c32b6c4994adf906a230417c4add8cba1f3a56dc83f124d2b6634486830da20722563c005035e2b1a56bc7090e1e09fc56ac4bd005d2b4e42b884b804e209c4254ad18e7e1a62567c82100092b3633184a10e192b2e0378ac9800a2b1e013882113622122562c7d906462b0e4d18ac19372232a55fc555157b24cc55dc83f1573268c3e94ab7922226c448d4ab5893e2ace2fc85a695630e6c3fb4aaf88721582556c3f114592aae2178aa989360f7a553c035104a26cc42b4aa590ae00d2551c05f00b92a864ca89b913452a7e1eb83d50e0d2a760f486ae953706dc18a4a99810e152254bc11f005d) (q (ReplayFast.packedGroup 6 0x2c9612c8b24937312e46e549338da21faa465c09f0fae268c4dc88cb12660ca419281d30f92325c35848218c8619343278005036620844d8888e9cf31f1c16e81b10cdd39de13682ca9ceb04bc2e48e73805a0e02738c49f0b4d39be24f870c9cdb26dc3fb4e6b893e1c1a734c7bb09ca1f0a733c49f0cba1dd43834e65893e13ca5e4cbc90c2525de4c889769cc7082c2404e6187421fda72fc01901d939760e984170d5d396e37e85ac918726a44614973936a25ca72cc23d0559395e395870709721a0a72ac15306b9394e3938729005d215642a80349ca309cc1284e4f884237fa726c297052a0c8a725c3a31c9317543fc45db8bb600d2428c027128e2142723c7c50cd939165d2898c9c871eec26187c09c830b4c04f83271a26156a412c82500092fe65fc835a984310e46104e3f85120a1c1914e3d8e8a333271dc05f05f138e63e48cf091f326cc47c4e378db61f9a71ac6db0fdb16443f64e3380a6047c0484e318316073a717c01901c538b60c9819106b538ae39e84170d5538a600c859101d5389e04f89cc9c4b2cf46784e238b221faa710c26f06b5387e3b9880e9c3b1cf44074e1b86be0bac1284e1983c2193c34c4e178db615e43f64e158e9e1fd2709c24d06b5384621885669c1f0ff43414e0d855e074c1154e0b88621582704c5f5101d381e43a80c49c0b040c0ad4dff9bfe1a5a701c6d10fcd35463c989659aa22592700c6db0fd537fe3e285589bfb1c9c3834dfb937a1fd26fcc4070d052fa61b1835b02422b5a39ac73117d11cce399802d0e6923f64d888fc9bef19bc33a864707e937d616d839b06850eb60aa8159164d0eae1d6803707552eae5d589329be710843e98d030ab537c61d185d90ff1354e6a98ab09bdf1f1c6ce87f696771a744b4cb3b12d137b62e68613099e15526f5c7d516a21a6a6f4c315062204ac0464de78986145a6f2c2db1bc70e141914de18dae33aa4cbc9970f95377e0dc86849b7f07746df86969bbb1dc46edc3a51011376616287710f812ec62bc8bb09baf1b243454dd58ade151a6e6c1ad1b9a34f26e9c1550ad137460048dcf8016360a651c6430c8a29e2494cca3125233c25c1c4210f962e0c34b4855936221526e6cb5f05ed372e1ea84a29b931a5c605866c9b8f1f2c49485549b8b207c4034dc383520dc416b82f69b830b5417b4dbf95ea0c8a5b3c3f108ae2d9c2994dbd82d60eea6ddc8110fc936e63888db7857a1e626dac2bd0f2d36ce17287ce925726a44954db186b21f3a6d7c773100d257e4af866c92bb26a44ae4dad8d0e36ae18087ce90f326a443c4d9d9b3a26fa6d4c1ad165d369e19a87ea8e0b1c142d74909935224226d2c56d155d368e39e8c289b43192c3a78cc496fb2df41944d9f85a632a246ac8f111a936764b586969b37002402b8cdc9b331c141b14d9780b6041a6cac009087e02c42b44d9387e214e26c8c7451b1f1f4c4d3c9a7135226f46144d8d8e8a30a26c5c383077d36260b586149b0f155434b8d8592d624e26c1c2ef0f9d36064c788ea9aff2f6469087f89afb34843fa4d7b83d21ab26bcc2e5180535de35b86ac9aeb1e5c4c7c991131d35ce210850108ad35c617487ce96d319540e286bb0d0d24be4978b6905f135be1f88b7396e614ca6b6c42117ad35ae3898ce09ad31d142108d6798261fd26b2c09f19e20e4468983249ac72b04493432186421a726b0c32515ee0c8a42cc8590069357e35a8682954f00140ec8aa69abb1cf43df4d5b9a460c924a9c95512a53566004810519b9355e20b8cae9aab172c68c4d538f2626de4db8d51937226226a7c7890e0d353604380ec9a971d145db4d498e7e192c34b4d4785a60bda6a2c383101133e620b8cf89a7f017c69f4d4381020c5a6a0c337010e0cea69fc3e10a9134f60d68b288e031c041b14d3b8afa309269cc3910ff534de388866c9a6b2cb44934bc39a562f0c3e94d33907e252a698c4390d8615e42424d2f8af21faa696c06d05f534ae280860c9a5307743e5869917072e0c4cb4d278722305c692c3231a4726f4467c9a9119d34864de8d1f935225a268ec1ad05ee2d7c5954c6f98de1f6268dc65d0e0d34663eb89a3107f20fc4db8c169a2f0d9c1a14d15884214042aa8933107e252c3064d13927625544694aa19542328a4cac83f132a1f2a688c0070012199a494c935136a265a41ac929106a25343074ae18a3e10841f8855515c214ca615c7d7185633a2687c16b0fae183c5e1cbc3134d30466088ce89a1b0af41024d0b882e11fa684c09f02d6155c499883f1296183a683c33101d9341628f8abd0aad340e60789a299ef33dc17c4d0183321f3a67fc2bd0f2933f628f853299f7063c3e74cf98e7a1a5a67bcc0f117d33d63a087f499e7105c2404cf1813e155a677c73d100d33b657e8b2a99d70cbc3f34ce98a3e14d2673c1610c25339628f8ce38f962a8655087d899c319143374cdf8946169a66ec4a30b5d336e3228cd995fa19ba66bc0070012335633387ce91df270c1dd883d907a23ba669c4a30b5933463a78696999f1d04666c5cf0fe9332e41f8995194533260b58c4e998f0b6c1924cc583ba1a62661c5010f2533062808798997f1d3c34c4cbd864607e41dc4cbb8e320fbc3364cb987ca106422c4cb78a4a208a65ac09f018532ce04f8cb1870a0c92657c1dd0d35) (ReplayFast.packedGroup 6 0x121a7b1c5210ca221827b0c98f12593d7e0368dbd1ebb2efc17c4f2f8cca090c3844f278a3e155a774c3671da7058c1dd4c678b6a05a4307475d85aa0dbc086c06f05f1010e4e1883d137623644de88c305aa0e2c1b3834306820be41dc804301e60a1476940bd93ee2a443ae85cf0ba617542e587d5134a2ee41b689a3158226ac48588d905aa319c3f980bd06de0be40868342817b1cf452d8bb913ee292c79382fb064a0c8c726804103a607745528a7f10ca212c32a8da50d6601cc51c8417017a3ba2793c73d13ee0c8c72681d303ba07ec5528a7f109619546d286b31472105c774c4fb08b5319e7938a9089531bc425486f88ebb173c52d85d30baa172c4fb8a910faa26945dc836d13462b044ad82d514ea06b47a7836f18ce1cf43f98ee91e5e2a1c53f865d064a0c8c726809503a600d42b28e81130e1e343ae4f178d0e1a0c0c48f169eab19543928f549eb7195c39686889eb3004422e4f578caa3d5635a86849ea71c7427f87929e5f06b43218d3d0eb63cba774c6450eae3ba27a8c7d5134a26bc5dc88d9107a042e16a838b06ce042a7a7c1ad166e37027a6c1ad0ce93d2e546874514fd3bee4e1883d137623644de88c305aa0e2c1b38efa90cf010c08688278522209a085c2f906860ee46de83bb0086042c158807310ce21627a4c4e913713d1e0ee8d269e8b1d5c3fb4f438ec21aaa7a0c74115613cfe46f89c29e7b16d42d9884a86db0b541b64f3b85f61f1429786709e731d145584b85970a267279bc5011b693cd6290852310453c6e2d98f1a9e67172c798c095164d3cbe3388aa50966212a796c721004e260a216c3c508593cae2b787e49e5306b469fc95b177219c469f82fa9e4f1f54633cc6713453c963a78ab09e47076c0eb8af09e430d9c17c4f1f82c2215447b4f1d8e9e2eda78dc4fb0c193c6634386831e2f09f40e44f1598c6145a1b6c36d1e2706a417b4f1192d626fc5584f0f95061404519444f8a3e26f44e0892b126e113c4304c1f983e268a786c3e1033a314265ec2d5182e0e6c1b389bd1386230c467883d197a3702785c1ef1e13002c0c48b1e9e0f20f44e14f059ad228e2781c4f715a53c062108d869dff1b243424efd857a0ee277dc2f9068636f41dd810b008604d4079807310ce220a77cc39b06493bde325874f11e23bd64dd87f49de713bc2214ef18caa1adc3554eef88060f7a776c7d713462d547524eeb8caa1a0a159c2b30f2d3ba63378aa50e32212a773cb3713393b9641588689dc71af43f34ed985b63b62135c1ab06d20adc119826a9dc31b0c3f24edf8b221fa2227c9530aaa113c3064947857a251a76dc3f7000a23ea227c3cf099e14d42998067089e12ac76d4edd85aa23c2135c71b04d53b6e1fb88f711fa208c327842a90e321c442c4ed991e226ea76bc00512053b562d983f30a653b4e4408aa4933b0d9c4ce4ed185b60c8a767c23f0e153b362a483d30acd17fe2fe85ff00793b2e27184ed09093b261268be89d8f13fc27c8ad29d8b11bc23a87bc9d87027c2ad4ec18e6a00bc20586889d7f0a94154819a9d7b07b43594ebb849a394c3844eb99ca61c1a75bc03b09d23ad6387897d049d3ace35f86aa9d63055c05a4eaf82d61842756c4ed089532fe3258cbe9d571cfc3774ea982a6041a753c6450cd93a2e32b89b51d153a961cd87f89d471404008845a9d4313c43c48e9f806e180274ec6651d370b9c3e74e998f421eac3834e978cc61f3a74ac157016d3a4e32f86aa96132c245314e9185ce1f3c0c783109d1f0c4c18c82e703953a3608385ac9d17195c20184a10a961c1c4be85ad0e562a5a744c549025a150a4dac5c113693a1e13687089d0b021c0734e8387aa0ffc73c49b3800e0ba44d94e818d5a1acc23486e69cff00ac0834e7d8c86077473dc8f10d36154e2a983269cf31c1c4be873a9cef1c2462dc68912ab062c4aa49b58b3e170c4be802e936702044d8c315062609ec0e549a9894212642cf840f0a8526862c2899f8d861faa4cec2d5035a0bda4cdc3850771266632b8403132f12841ef49918b0a261636787ea92fb1c1c139870e92ab09bc0e4494785b60e140ee832312772eb41dc492583562ca2491c2d31cf1245e32f8c5a91c70a6473b402791c6009a002c8e30009225e4718896908f238c423486b91c621aa01ac947006920be4a3882e9227251c48b484f930a213a418c985106120ae4c2882a90b7268442d4829934220a2449c9a1112521c64d0887090cf268443348459342211247ac9b312f923ce4d98912915f26cc457489193662242432c9b310c922b64d888ac913326c444c486d936221b2430c9a910c123c64da8996830f26d40c348d9936a2362027c8f1009d237e47888de90fb23c443e485392aa214a45bc95512750f464c883d084d7264413547cb933e1f2a446c99d0f9521864cc87ca90bb266c3e54529924a14a242dc9230a510f4647983d090a723d41e8426b916e09aa0c3c88d030d013e430804e806b217401a484f90b600d2013c853004d213642680269063213c013400590620012417c82f000920ae4158004905320a40024b198cca2c626e4c6431b91335e02d8cd69bd7190c6f54e578cae395a71ac73f180d1a7e325869e9c630ccc71a4e29866638a2630c66118c12c4e32e8b12962b198458a4dcb8d9e34ba64bc26f1c61))) (q (q (ReplayFast.packedGroup 6 0x23c284fc56f0ac125964b28794a13b053c058509b8cbe4266330800ca12f13640a28aa4a12b0c9414983268833149420c8558a127018416c82f8a123151c2a4812f1729423e00c848295a3192c5684eb58f9a3ad2846c4052029422e3b086aca113149441250878ace13b45f750858816357a841c0510115420602f8b36a0ff1494478507da0f20d0283dc06d166d41e60bf825b0475359e3a5841d1acd41de43e893c983f1f5428f8c1ea0eb0a444fb507390762232838c64510c132f628f89e685230b5465e8a8d07160d9c148506f9baa15242e2906d88c641ae1e9840ea0cf419c55250698b76151a833cf99132935ae0d68d6aa0cb2dac29b5063884228a2830c7f519ea1d1453c505f993e2f9467a429185223bea82ecae710b9416e4c78792a0b30e743a687f6a0af0fc464f505587da115a829c645132941463a087f6a09f192c478504d87e61c747a64c778caa31da433c13f10cd412e78387f8852323a447388e5118623645aa836d1b820d0c1488340a09315fc2dd8fb8955f15cc55750478842411634b87c50aa9410e35e87ea9da73b4c552504185160a541025027a04e283a81fc84b0e3a1e6281ec16b077d40ee0ee8ed0a0731c7c3ca50378c9e075c34c50358a8640ce1ea90318972103a6fbc8f9109606ac6fb502f8b5240b67f3854aa0570e2c6de50298b62151a813c0431529409615e899aa0472114426502182d601ca4abc83d12ad407e0858456a03b13fc2598792a0371064413501982d204643075017881240562b68542a02701040534feb89623d32021c04314d13d467f5816c930b16444c2429197421fdc0cf813f05222a943a08f509f0f1a1434486cf081936763ac841f1b3a2f9a413c5250aa9042e6078904817b1adc3f5404393ee02f416a810b14960e2c1b38f8513ba32f42ea85d30b9e296c7c3857d0eba010c5588b8111b2209a808c57d0fd5403e0e98bd0a01b105c805c51f0aa92f2e3618bca933f16444cf4fe58af22aba7dfc38b1df70d9c77e410b817a14ac1cd8efb0a560b543fc8bcf1742172c2ea8a5b0ade2c9c04a8fbf13ba0c945c08f8715822364472810a9f7f1fe42ea8ba10fee0b541b390011fca23a447388c311b2321417c8fbf0681402675485aca00f16147dc50059baa3f9c2d44fed89ce128a57ccfed0b4d22ce3928682817b02f44de8ba911662be2801c9550e193ff62da806f19d122ce05e8ffd168e27d44598a48826f04dc192500187163ffe1b38dbc9ffb14ac77d80bc9ff7140469581150c2502f605e8a689ff31d045324ff789fa1c543c94ff58cca1f3a05ec0bd1d4930de0e98c369fe7004422c4ff182a601727f7cfe70b593fb60a985ac9fd7213c4454fe98c2612b43074fe7823e014c0454fe585aa0d9c6de83431fc7236447348d797722e0205ec8d70a5602f2216c01108b610b422e4fe187363f7e0ee8afb8faa2b0c76848d791ae299c57d8ea498ef1ae45e54afb947e2bec3ea89a5177223641cd87f717420d9c413c2d505f20d0c1a08067027e209a46bcc771d4a16c416a85cb11ae27d44f385a901de174c2ea839b0fee3f7c5d2cba511b53f7e1a3834304ba0a447eecf3d15493d46457823a98ef3a9416a85d50ba6173c46b89f513ce1f5c1cd8ab11ee626944d18b6517722b044388ed11c9a01b463b8aa505f605f462748d78ba6175446b8f511fb70e6c7c248d78ba6175446b8f519ea2292246bc5cf0ba617541cd8ab106ce235a642c2d506de32127c2c2d51f093f66009845a95f71f5c57d875c9faf3f2c6fa42b38e9a0aca77cc2db1df13f5603f81309fa70d041a282e301e53f460ee8ac49f9f12dc28b4fcd825203b27e5c13d009203ca7e4c4f7083a116a7e3c1450b9a2a927e2c4f708ad3f0e46188da9f8320c44a04b37966e0be27dfc061104d3ef627b86129f7710243454fb98812150a7dbc4030a853ed644280f29c7738ec2a34fb3918a3ec641c82009f5f1bb411d4fad8a46019c29a4fab92d621725cec5d717393ea626d85549f4f175c6098be690bf174c42f43e790aa0f9c5524fa58cba1aca7d1c06b018d3e8642a8aa51e7a313c637853307e60fac424806510493e7e35f8bca9f3b190c5954f9b80820c921f3c84907ce20927ccc6490c8e20927cbc5cf1e4d3e5632a865714c21d3c5314f9399d212c429b4f919e7a31dc627c5210a4620925f8c8c710f620ec462890b15ce01b400883f11efa2fc46274f8f8caa3bc421f8b1e9f1b215455288591052212479e83e69f1706441274f89905204f444180f29f0f22fc5dc8b55179e296c2be8b81919a26ec19287f9012a2e027c2c3671ebd3da62c88f689f07147c52e4f81925e33a27bfc57b0872159a7bec3f10a661f145954f7b85160a541004f758fae26945b28f749ef30f2c4784f7790aa2a944248f3d07e614e27bac85510b22a944248f3d07ce20a47b9c52300ce31ba1f3c52107ce14ca46bc2d51ee622fc56088d7064a21c402483429ee70b543ae82f900ce21c47b988cc90e30c947268871014d3dce46c8343104e0d027b8c4fb08ad217e42f860c916726f4461836d0eba0b544e1883d137623641c583671dd20ee41a183411b820be4158817f00ce03cc4418885105222cc7b1823a9edf0fc433a4f6d8af23b82598c0f3166208ea7b5c64514a93da636787e49ecf16447704f658af2) (ReplayFast.packedGroup 6 0x104a914c1050b59489e28083f10f2642d4336522587ae103a911c3d72395488647888cd15c9487e71681eea43b19543e7521b87421d343fd41d585ba0754887521983a61aba90bc0eb01da014405b52158a0a184a909c0870a8d484624290cb090d483e39584010e0e13bc1ef51e18d764782634c1ad18d22672906c7130ddd154e3e48552a0632a7c8184fe3944e368450f499b870a0b6c4cd8fe30681482e126870ca4070c54188812b240548261728311240f0ddc1bc802ea40b0b9c32d831506221a14343812b098e480e13f802ea4030e943bd880ea3ff1b145b150e7965a303c82285550ab61d643e285250a4e439a822cb2d181e41128fec32f0662006a8fdc59523f3006c24051f78cb61a228fac5f7020216a28f9c56f0a8547c6264812f005d47be17290d8a3db257446190ad0ce147ae28a857f0c6925e636088df83d61ab21a2cda510ae055c05842338c8a1c6c11986f7068a237c4bc51e98b7643725d3c607174d479e17382e9001947963fb8ba122f60a2c55251e39bc628928f0c6c10e75477e8b982dd1051438e87185a897eb01bc6338bf519d147761698322a3b713fc2d991b4a3b304ac04551d78e7e28228eaca532076285a8e9c47518b9474615d8ad2904f0f144134f9180da05ac8d49197018e3e444218016a39f04bc091835ea39b2aec71a51cb898e103a8e4cafd193d471e2c3808aa38b161c07251c384ee0b2a8e0c121020d46fe137824e96f70b4c5bd51bd968e322a8ddc313062e0cbc0e551b98a3e35928dbc5d9072a1fea8dac5cf0c192b1e1f983eb158d46c60b9863a90a72cfc212848d10a546ae32191ad23563dec8d851b38ab213642ab51ab965224948d551b19e462a94100826310953dee0ed8f7b0d3146be04e8557027603028d6c1ab2357068456451a9834e0b5c17d51a7813e03028d2c6d523313b862c58ee0a347147c5b6c06d16d9468632e87772225467e3b98808a33b1e7c31d4b6d87e22db4832519b8e2219ba8ccc58b0fc9465e1b881af05f946562fb8564a3270adc0d58200a323263c67f4dcd86ce0b546e6518f8bae2f9a832c1ad20ca1f1c595518d8e9e1fda8c5c3e50c8e19c28c4c16b0181461e0b18ad2a30b160440987e8a307147c47851818b4e45fe2788706a2fb1de42fc880ea2f704e409d87f8a2f30a741655177901e1e84405517585b223c2143c293050d060e0c1817d05ed0a1e14383b8a2e70b7c29188f0a2e3133c283516f82fa0c8a8b6c61509a21412878c3f121e231d28b5c3651b7945a61c18b8ca2cf20445e05165937a027c4678328a2c7040c2d45161902e2f028afc9bd18313c4e1b88f12a2bb0e941ad4c9986e2326417b515b83d61ac28acc37302d22e9a8abc763103d45562b88548a2a71b043565151a046004a8a7c4d90d2d45360c2889d03c9452e125870ea2930aac1d7514784960e941b1410d86e6043288ac39105a6445263fc38518fd451641889410b6d450e0a480b6a2831b143f5513f8b9a3ef2497c06d125e31e289ec7e90fca1b4419a4bf180da2fc2720c4211c812c5e3a08b16a27707bc35951398eaa215289bc4e70d650e8e1d1832502861fe289ac3a301360c92681c7d71a061562899c83111c144c657b8f26a25f0f1c245512d91aa0c9a895c0a50aad3ba62fd85a6990707746414d298e7e192c6944e498706172c4074be187123ba21cfc39f1c911d2e3a58be0a2531d2c2eb87faa24f0efc08983b8822b12ac2568cfc822344941dd8115022233a2892c11b022e33a2891c57b0ac944863a585d30fe9447e0d38c4e9c9b0ad472687949acf175c6b3511d8bca202a88dc06705f144660d7837105ed445e1d091159c9a1fda889c24b0e11444660b8ba10bb5443e1c88322a21b1d847cf4cdb835a336a885c1ad19b144260ac815306bd441e0b58ba7974e0eea882c3f10a022ac46a989bd0e3e257468f88610ce2440e70c91019e6a223c0d848ed921a23b26aec64303ba3b4446688d112b620e4485896b0cda081422e86990e220abc27a8d5ca1ff03b407480ad02e943f6323864910452fc60d68bf105f543ee114822d05360b2a832c1ad20c9259615e81dd12ca1a62832c3f116560bec3e29064a1f30ccc3f450f7857a080287ac1dd040143ce01c8444a1e31f1429b50ef8c8e192456450ed8c761f7431b4cf78a3e01b467b8cf0a16306b415e90b111d20ee2875c0ed01d205240ba4d158a3e345241ac16b106a31e2874c6c30885439e34d809d1e4543960ba814721be16a2871c4e90b5943860a883a8a1bf05340ba50dd8ad6151a670c1af19c1436e396872b005d43660438312a1af00ac0148738a1ab2fec22d50d383ba027c2108011192a24e449e883910fa235410280c5076a0ca2868c6d5090d433e212842715e1433607e85aca1970f4c22550c98b9a3b0a863c12306c143161928adf95be2332861c385144d43061ae827106c539167228792a17f051c31b50bd851a060411c4e51973e0d841518e50a177071434250b98c8a1d0433690b799fe42d64ad898aa0bb191482e8d6a9bef140c6fb891ca1670c9484a838f10a942c64ae88c3215f19bc856c7c705ed42ae83485bb1fce16a44d485ac8c7f18d431f814d02e542a625383f4a14f417433650a5838a1cb43958311062a428e095802e958f069c5634f438cba3d0a850c64905ae)) (q (ReplayFast.packedGroup 6 0xa949d0c4f100794e7e1ab933ea73b1d949cdc76700794e66332800ca72f01ec94053958a42148c579539385ee0bec3388117096621329c8c1af165209a417b538f8d7e1dac9c6c4370d614e2e3b48c490d5610dc5e353898b8617040175387810e4e160948546a70709ec0e753818cbe00329bfc65926fb196c006537b84fa0c5a9bcc5f926ef17ec01e4dc3904a370c4255375838a42ec34384c724054dce1c88a8ea6e3157c758536f83ba29829b6c39106494dae40b8bb0a6d309ec9b3c12f06fd4d9613f827d063122264328888a6c71b0c240847d0b22006a9b0c5610ad215ec058519d8f3a46729afc4eb26bb16bc5a585a726b7048c97153598aca4d5e02880b09cab056472a535583ba190c0d6867112b2258c56088ab11920c8c10083b305ed4d4e3e686af1d264d4615481eea3df151c2a5857f081d40fe2e285c7005d228615e903d13ba0cc41dc8365224e190c0ee903f144a0b948f783111496067410088a31142256c5968ac1165219c434d83230e3a1c7c1e2934f9f1e213281fc64319120ee48938ed106d223444c7896b0d361a6426d87491d8e40fc552534d8ff64d2e690925ea4db1d149368bd0a69317042d653478e1a1c1c152824ea0730aec81c53418e0e4d043855345870a35829a1c7631d721c2c40493418cca4cfe151824ea67b04b4189533b88123ee434186871d12132413e802e9c7b25ac4df8e3c9b0b108471a8d850ab53fc63e681571fe11276005849d04a103c624c802f0b7e03dc2d440658d8a1ab2027c84b104a0194078804ea67306e475f533785da4cd6175800ca6671dfc40753318c7218ec2b98518a5c7053c97147af8c721ebc31b532f8baa2a92996c15911314cae35a86aca6530fc422b53278d721ab2992c0fd06c14c8e21a8560a643006490b531f80f602ac073489982a216a2447c899111d4c760ee81e1036113f627e83ef08ad4c6e4178894a6331dbc403531783a6497a98ac0af00194c4e0aa805ca6231c4427a87b8a4d349a410ec21d00354c3e26f8fcea61b0e6c16d832aa61702a400653098f764c1e13682c8a60b147c2fa8a00a607058c76353018af2488a97fc1e904514bf62ba8560a5f70fc46e452f9807e208a97bc74f12d14bd62508442a5e70fc4978c4211b914bbe16d89faa5db12ec25152eb943606b44f152e982aa0ea2973c5af0b4e048c08352e580521722971c057020d483e405920f100d4b86321866ca3af282c8eb8a06a5bf14840d38acaa5bb4b6c2d785a7024613042e452db89be12dc28d52d986fa16bc2d38123098a172296bc0ad0ac94b567d58d48a31301b48c452d382560e02968c51f1b8e1f2c213842511aa3582967c99d177e3bea966c3a725970d9c51252c98bfa4b1e3bc8806a03f147c21083f10a02407c63852c585561e12961c2d3013e01b40b58ae5194a0302960c9f7147238c44ee4adf95be2b9295fc483090a12fc209525b853a08aa907c1551639483600c822ca3bf006411550b9855200f267bc7132171123e331848e99c30b4c67b4c778d6e31da3c1c71b19c11e063c0803b0f053e3e3e391de891f123c9074c7798ee3e3a741c3d71d05482e322920ca10b1cbc8424eb789e23ada668c64b19a125e63b689789d7b198475e50a98cca482a7d2c7731f490f1e1e390a89ddf19647774f8b85423e2a911c4e724b519e633c9222a37f062c8df509d80ae427295ec48309c2121a60dcc1b00794aee03d805c9f2f292c54a8f9714b54ae606092b790fa24c295ac64b19054ace204854aa5630e6c76852af872207748ee52ad8b9e108422b904512094aae17587ce83fb07f419452a9833a2dea953c9b90b4d4a962be83310fd53546280873f1aa238d2951c7e301c94a862ad8b3d179d4a7e003808aa53b1d247ee529b87b2169a94cc5d317cd4a5e0439295865a0c5254ec4431539321e0e28c86a5270e448ee5291832607ba947d27b03dd4a360c481eea25b44b44b7528b832607d2944c18b039544ce8998374a50f017c18c5285849a1c22941c09516954a062c385469c8f2d944ad8e46a4ff0cb42c380871cbd49f64ad8bb9215d432642a842721910a261dd83c105120afa93dc1930f9d49e61698326a4ef19240be866ea4eb1c4c3ca523f8c8a48fa624c769189149ce3ad87f70526497a938c2d315c949be004808aa4db34843fd4e479c8e14ca452c01102d60af42808613129e25444528909131e081c7ac866b198149ae2c49042a4d343448658484a4cf0fcc5b9526584c609a41e05263896a12bc30a526184c20afa7dec5d31f79497e3218698a4bb1c7c42449698722190c0ee89690d3139b63a08e6d19fd496e1ec8444a4b315c42b2515f926e457a92bcf3d10853a0e2018e82a4ab1fe40a08556a3a30ad48e8525383a64772928c51f16e5493e04a80e4a1cf2bcc34d4e618842439c4824e25871638943fc49498e9a39822eec82d1292177204ec09d0bb2155a7d4c4dd1f512e766078b55173949360df8316a4970e4c3ad87f6981b00446064c3d87c230f2924c0271291491e26884dd0f2549161c88ae4a48712842d35241849e1c3a91fc71319b148f616d8cb0a4770f6c222523987b6112a91bc2630771214e4268849105224444295235820a0d82919c54b00f6166a918c0810a9548be4b589bf19993c0628f8f00a45b1f84115522b87ae) (ReplayFast.packedGroup 6 0x533601e82a30cb60aac38494cd0755361604f8d84a99f157422154cd853a0aac00588030bca17d428b84430f7e3af4a2b54cb94722a1c53f8a5b239a2a32a64c81d0fd1531e00385472952508aa5ad4b514e9530ea6194c58cca52caa61c03719ee002c0039423020e52a40158e8da94a103a67bcaff00163a3467b865b0cfe52f4a60803d020605642d589b90932093420687090d721b2c3c454c185d60a9ca5fc247033552f61d294b1874e00f267bce8d15fe002c1c183e106fa104485485a702b200f45e383a519ee52c436d86d50b9652ee6518a95295a52e63fc89bd12ba52de33694b5950e1c4c54654b182b200f41d294938706524a67bc2470b960bac35f86c30cc21b1c0cd819d29621fe44de8ba90fa62a2c53989f519ee2a12a58ca771512517454954ad93da29b4537918d1a423682667cccf14f53a3600580071d1a19dc209837d005640242d34e8d95fe52b474686b90da61b3c36594b1137252cc01e81592966226401e54778ff21fdca3a874528ed52ce15582a30e1152c62d393ef0e0e5232746c00b08260df40158e8ca95f0b6c85354ad8016103401584b91d1b3a34a55c15902a216aa746c0071d1952a608f8106a94f409c51254a588ea151aa51ca75151a327c54354a1940e28045048e3513f949ee93d86b295ff2bfca4fc03b00720ea2a4ec0e901d60494048549b8c961a62a4cca21141629947c289d8a92f291c28f8a56a92b29143258a42a91b2a445468a8713ee29fc95ac73f25694dbe9b789eaa90b285c28f8a14a90711d4871c4630ac12bfe01d82eb15fe438c1ab94830cb619fc36686b528dd520e57f800b290a1b5420784b92905521e5378a5114da28bc2108cd0a90b521457f8383290e5234a49c5cb29232a545ab8a90a91f1f4c548548d95fe5214a43800b0b4e124424f840f0d7e0e0c54a8a910faa268c5aa8a87231a29faa45ca6f0e9e29b2a43d0e301fa00e400585f91566124427384df081e11d423c86d90ac2521ca44c8150c69521e01781750a8e350490b8fe703764822a42d45506fa520e5599468a9032d3c53a547f90361efaa3ec6d128dd35f60ee8d7ca76f0cbc9db5473947251cc546547b865e0c429aaca7514fe27dc50782d326a951e654a8a5b0b9e29a2a30d46114a151de53085cf14a551d65478a570b9e2992a39ca9514b62a1c5348a7f1c7a38d2a38ca7b084228d2667ccf714f12f965468a9514b62a1c53a8a690e2619b45f28cce9947328c537864b14d951be0f9819aa8db066c36981f295ff2bfca345465951e295c53285cf28c951ae52c85cf14cd51a601d946780720ebaa32ca8f150629c432287f917ca19b2a31ca87247e29d2a30c5cf14bd517e1888317065a0232a2ec645169d516e5468a95150e417c53a544f94be298c8e48a66a793294452b8c9f14a92bfe1758aff0bf2513c17590e306ae0d3407e85a70f9e1244275818f244a201c36d93c8a8b320f44b1544fa8aa513aa2bca8d1522296c51c8a7f239a2a1aa2ac65b2555514e1698fd0a8a323344d287d313b649c452c544f8bf2169c1f0849f289b2a44a25ca8d150e472453a5449897e1032a23c0fd02560d82a22cc9500e1510e081803ca88300bc24c8eb8a87f0b9438487271ca64c969039324a87b05540a78362a8770a9c1d75439829e015c05b54378b863752a1ac7132867191485354318842147c22b890d111950be0768933003d080e0d68202a85b2aec92f542b8d962f7aa14c2ed06c5509e4b98966a84b076c3a98698a5ab192c96a52df87e2256c5b28ca71f5b2cac7d6853925be14caa11d0e3137216b2840d0810a9550863df87b9053209b436682c8a5ff06dc97f4c4d8a2a3132a0fc6cd26e950762bf9406a8370b8c4ca5419a3ce1f3aa0bc7cd0629505632a86bb282706e458f4c3d931e242c3c98c3d08ad50462b89212a81f070418c515182d205ac8a8540d810e4552981d303077d502e35986b10caa1b9aa04c6550d761ab29d4c6552751501e32a86b9267550166b58713216d3a8e4ee8a8d1d4629a2991c56d2645500e45e8288a803069c41153ff8a923a2404553fd8c3a18642a153d3807a10ec9e9538d8efa4e328a9c76922a54fee2508706a7f310fc00653f78cc24fac35953f5920221329f9c43f0d654fc614e87bea7df13c40ac8b109f4705947d153ed8eee1dd401e53eb8ed61db401e53e98f821ee413c82c8a7cf224c42653e589424d1a9f1c44100794f8640f880aa2e311648b8845c859708ac114827505954f7e017840b0a854f760088b42a7b7138422153d98b0640fc2a353d7803e164c07453d5803e03aa9e9c5ff0ad118c607480e3023a05d4318880681e3179c07853d18ece223e16287bc851b05f4146825b111d4f3e0c9818d044d4f36173800ca797147c6e351398eae44e282ac11520a9340e28f8d02a79300ec017849f278e0b343998280a78f1ed43d58280a78b16a42d380fd27871264017488f83ca223c0d953c1919e21849dfc64d1ac12efe1dc8bbf05ed4ef62c286d51b754eee0dc86869afb1d3c6be8cbea7730af481e53b7836e0c42779c6ad1de61aba9dac71119854ece1c28340a763092401e53af8d661ab435c8442a75b1dfc4044aa18c962a829d5c7b30c714ea635c8c1aa74f0c446a0831698d71fdc5d08c6aa46f09a491b53a584820d6a9d1c8091016)))) (q (q (q (ReplayFast.packedGroup 6 0xec475b93890a7615042e185bb098a0f84aac8159100620142fa85f92a022f1ca7995652ace00f43f482a3053a1efc0ba956d0012002c1fd83d70f9e1acc177832f0dc155b620784790db61b0cab48667031e0a041b2956b944a29fc546894713ed55a63e7956b1ae20164ab4556b801a02dc173956981ca0cd2ab3c5f9100a200c0ac803d053a1efca6b55658c821acc651555987625564ab1c00907aa52baaacd55d0762131420795590751558693d913aaabf29a488389dcaabb00e40a8955b937216baaacc3b11d6e170c2dd803b006e0aac4dc85af020e201c66b86c30d7e207aaabca4124a229caa5dc96115ce20ec4d587d3149233f452c4eb78762131420a922b18aa530c67b837d07c23adcaab85cb0706524c36a94ba999f27bc6678a6caaaf0ec4aa6c37d18aa551e00494af95fe16ba818ca4b14b649445484eb780122bfc2d78159100620142fa85f9178e00f4359829d19461efca5a8a2514ea292c52d851f295d2bfe0918151020d0ec657f83b11d6e40c433b94b32a8e100c996954d2a7e0032a74c78929d155362d483551805551e1d890310cee52cc75b8aff2a9a0564a9f95472aab0ff40065547aa9a056475b83b1206219dca5995312a8d53a6384835318054fbe9038316a06353a49968eb72a9a40c4a9f83b115fe4fbcaa8c3fb00194fbe81993ef2a8540c6aa694e9265a3adc1d88aff07c200ec15583a5054652cc8d090312a861f34082849920660d8423a846308e24e5c903854726ae01fc59c86010c7e5544aa9c6db26a9554640c954f8db24d52aa6ceb707622bfcaa5d2432a932ba400654e9a9d23adaaa3d3a12a85551636a86c30f11550e38583570b5940c61558a9f00193ade1d890310cee52cc57f954302b23adc01e5543876240c433b94b32a832264a96ce7100795206a989541081940c69969031075151462d385a92066537ca52503195fe0ec4aa183e1055652cca9e8a9f2062190424c800d08ea118c2a38051167202049cb829d05460e0ca96819d039a1b6ca408a73141a19c44ad9450aa870df4a55953d007a169c75b84f1245600b49a05541805a4d1aa9ec2ab1d9e4d02a89d4eb2a1734848c643b195fe0ec433f950b2a8254f4a8983aeaa8300ec151829d137248a42d6800d069a03f4200952aaa7f00f42749228aa7b544c1d295392a7717e401e553995d2541c2d35537951228ec5478a81239a29726a1c2e91a85547651989f114f22954a8e89d6aa6b2a1c53f8da113ed54ce2b485610afa42727f1ca1d1fc6278aa93d527144954c625c83d5081954be5118a9320ea28328ead1d513d1542ea8583aaaa5b020403f837b2a570a040175529944a2a54a93d075141d549650b90751401548e5448a3b151e297454084210a3e192c39f8d86aa43283ca8fcf8513b954762108ff2aa332a4c5428a3714b229f48c684211a423342a85d513076219fc33b8aff2a16172c2fc88050bea26e45e395010d66546436486cf0f9e16b402d94df1d52048417783192a370cc46c25519aa160ec433b88052a2617e45e385f52a021acc2f294f31372200c2e58aff0f9e16b402d94df1d520484177867f07520a7400687bf07fa0c64a8bc6e5065a3612a8ad485142e33c44e45513807226e4a555511944a345e16a8d16aa1f409c513550d86ce41eaa85c5a90b4e05444dc803b075153963e785a90b4e016ca8343b187622bfca729422aa13206c3df86dcaa0f0f540065505a5d627eaa43c9bd12ba347c3369486a9ff53fc2d547fd950e283c52d8a7f13ba1d3c9388d230ff90ec61d883aaaa070204006550188c653eaa7fd4df0a8d53f630d861d0f7d53ee1e984429d1b2a1c3a78a7e98d353cc3df87dd10350ec61d88aff2846054474685cb0bf2201440185e50bea2f1ca79803d02a2537c14e87bf18d20f4c1fd83d70d661b742a385891b0931a6006805b29a61f3c2a38cd70c8211d42c487e30d8a26c4a7c8a8d144a29d454389f70e2631a2a7cca0b140a27f44f08a03114a271aa7bca1f1436288c8e48a20a9eb0cb418954f388e212fc28b4e8d8762508c0a894df0b4e12e41ea8e8ca9e31b1489d54ef86aa1f3aa76c2c90f7d53ae0ee8ad087630ec4a74c37d15fe16b4a72c10506aa539400654e7919e323aa72c3d70f9d53464de8ba9291d0ec6a68837d29560ec41be8ab30079538e53a8a870c8a2f92a6ec421279553461be85a729a25372a5dc6c30db652eaa70c51f20b9537e02994a8a9bb0df42d685a7075600dc73f85f529a61b0c36d8a25150e292c53f8a8d13ee296c16d94db8a3e34a2a6ccca329af2a443e989a529ab256ca5b54d387c25132a68c29d0556530c3df88030755531e4de895d296f52dc53a54c5944a283c4ce89f69cff104420a80091cfd530e23884bf08295306015802d06fd33de23183d308212bfe57f932d007a530ca6094c519ed530632d867f298133dea618aff19ee4cb401e83a528460d344dc85a70b9603f4175829d05460aac1c183e1298e2c04a6894b999464d5436b8a7529722a52a68cb0100165334a6893b70dc2101401781bb0501534636a87bf097e103aa66c7df1d21531ea618aff265a00f41d289b92926169aa61caff19ee4cb401e82a30556002ca61865b0812102c38494c71372169c2e594cf1d7a533436485890ade361651c8a8714fe296c5468d8513b9) (ReplayFast.packedGroup 6 0x33561d884c51cde56d41108cd50cee19fc3688f872712556caba959f075d5676ace909eab3f39bc1d884c519aa19dc33f8f872b3e4e22adbc3550b5d33561d884c51cde08841f08413081e15049c486db0d864d5417293ef03763352ad2c2e52b4956d636486d5081d56cead6880109e556c6151829d0501555ead6944ea92716bc09185c89cdf0884737949327430f5c1ea870d29662a7c1ab85af02b24e82a5dd4bb2aae29045238c9f1489555ea5d93c92aae49445428c9f1515524e1108e6f2ab60f5c1ea9493289d56be336895b13161e545465493a92656b61d2953aab5727c45198f5913ad558e122870ca89f53bc2d7544d89e600f2879c3a5074e00f42fc876f09e539be1d884c50706474c73785bb2712558ca2795a9289a102435d95ab21e6567e33f8677044255a614e9568a89b0ec47379563098a513cad491d307c241b420786c70b765134acf83832b57523c4d18b5528ee2a52acfd3892b3e0aac767859f0ac156a636686d9081d56762f9803ca89f0884a27955d8cee5192aadc1592ab9513e1d884c5044239bcab191d30b76556c1c183e120da103c36f959d289e568632e9465a66e1f3aa27ca95296a516ca6b9465289e173c7b5cf6b14a156766d2959f0b964684a2d555b876239bc110959d0cfe19dc2dd95632712206cad483af0072040c0ac95a12ab543ceacf90f3075d56a601d94f327e1569e84e8562ab3b0ec4262840f08e2558c73793890a8216ec110881b27e256741d7815502060564aae95a30f9e5684ad2c2eb0399568e3e686652add568612287cf0e121e941a4559f875e05540ac8562ab3b4e24acdc2e5240e4fbc13781bb06c25666082800cab1b190c5a75563876239bc2dd91d3044213141d283a72ac61024ac686bb0d9a147440f9597088e564ca2b55978bea53a458e8806ab1b08841d891d31cde0e9cab186770812007c2dd85c302ea1504262867f27de0cdc076958d2b2b2a441c187d513462b04ac8ca5b141e49c44ee558d8bea1f3c6328564aac70ec473785bb0442170c1d38175074a4e242a091d3098a0f84836840f08f211c4a74958d04f609bcab195972b2a564495581ccab2f09bc13d82e50382565aab1c6d92ac60b94acbc31306c20ceca1c91c4ab1b0e9c1d293ef2b1a558cac895958d8e5364ac9c03d1ccb17e43bc8e64ab231f3432086df15ba535aac6c3a7074a558caba86c729b20914abd8708aaeb0e94166956986921f3aab1c6bf2a9d53a62fa8560a7df0b949f74e6f8762088462a8c5d0cee1ae436986cb1cde53a2a9ed4b3048a1c24386849f0f1153a662a948d29664b34a74849f0e1a0d5c2d754e9a96653a2a89ca93150a27d453e9513151539be1d88c5518ba1b2c36986b90cfe19dc11084c5074a0b34a468e6f0b7e00bc1a48c029cdf39bc1d383a50b9203f42d78353893e00f21a4c35306920a02a92c5f521c539068138a1913c6289c4fd8a13143a285c4e481dd0b9e3902a80d52514b94b362cf870709e21e228e9c53b23a5088611083aa9d6f333450b4221aa023adc33b94b3076239bca5782210d921adc36895730752283c966956aaa372eb49dc4e6f8b3e20143834221aa023adc1d894af044216ec62e86b90da6559a110c3b12a0252bc75b8677296639bc20485410a76546ca9e838307524ba4883814b01ca0884073553daa023adc33b94b30706007c883833725d203a2a8dc3b12a0252bc75b86772ae539be73795011d6e19dc1d88c5d23a611e435c86d30d9655cca5985b107060f8419b83a925d2052c075903b11d2546c50a89e7148e3bec4ff551ba07623a4a4c953d0faa288caba89f49cdf540475b867729660ec43e794af21c614ec9c4856502aa0164737800ca95f002425094aea1c731748e990e2aa0354041d555178b7e00baa80ceb72a02100c1fe83d300160024ab181590762172c33f8677098a17d42f28803100a17e43e78bc7007a53cc17786b327e21724096812f0632546ca8b553d934a268c5b28ac119fa4752a80c3ab076254f429d85410b863adc20485bb2ac6056433b85f5100620142fc9501178e53cc359958d0da21fa400f815921be55a2ac6c8032b1a515aac7c96b2b0556360ac93f10751562e525851f14b555fe5258cfd14b5558e1d895632afd5626525925114b5561e096812f062d561650b809f13915286a508a0aab072a1c51c8a5b14fe38d454655818556201aabfc3b11d6e19dca9e867f2712170caae83a900760a8c14e89b9050216bc1bd8d71020d54f675b867f0cee0ec462e86b90da61b2ca9e55759df62832ab6c19b0019553650a8a4d20ea27faa9ec4c51f0e523275bceb7076255342cf953d02b20ea2aa6d54d075539be121803d0cca39baaa6c3b11d6e551caa683fb0a8211e423a956d2ae955ee3bc803caaeb55d436d86c32af60aac40083a925d21fa40a5815101ca0cd42d78e9d0dfe55f66b8800caaf74e2479788070fbe00344d99579944a283cabbc3672ad555d62dd8383103e201c15583a925d2052c0a880e50b5e1bfc88395739ae255c674e800ca20f28945348a91141e27741b39106aadf0174006556d87623adcaa38763161e1b6435f956787063f7e5128a7f15223f7c4fb503b919e2ea43ea8a2313ea40ec53e5547898a551a9f8c2ab27e1551e8199547081d3ade75b83aaaab3158c97185ae9d6f)) (q (ReplayFast.packedGroup 6 0x2dcab12c2bd13d9588e16d88f0ac2b00f475e800cabe7028c86755f18a3e3892ac6c33b136142fe2f395ec906f041c9d884f10b550d2641b94b90692179cadc85a908ea11c485f4349869220dcaf896232b1a2a442e59614abaf57bc24c83530e1208fcaeb55ef8e0e0a94386558dab1a20dcb1185e3069252e4af795f30dce11d4202803d0cba1ddc1a98709047e575c2a35623906e52e42d3945106f957e65588a1aabe352e42f295b90b4e16a423a847106fa18dc0a39450906f56341a495f12be657e42e58837152258563e989a32c2a2d5454a9621ac3e1d147528a20ac3f3a9450e561593462d543fa8a94ab9f3154209837d005600b42d68af925c63aa400385671d4218049d1c70b0076093a41bd58d2be257cc1a486dd08c657e42fd84711cca08849d18a91106e1f34ae793892bfa00f2ae7c3492b1a57c4af986dd08ea57e423184711cca08849d18a91080a17ec2a395cf2c2920de1a4958d2be257cc36e82212bf2118c2388e65274617ec41b961da712586e2cf803d2c2f1dec767483786925634af895f30dba11d423184711cca57e42fd82212746101441b85472c2b017cb0a802f2c2e2dc2b0cc1e70335585e1108bb9007a1dec160823f055a083414092ef06ca0be4507561580fe584e01e877b2c230d4c0064837ab9e150441b9388ab9f151c0408089005e00f43bd95cea74717ec1be803d0ef61c2c40f93a2ac1f296c5258a0f114e2772afcc3492b1a57c4af995f92c1b2a44b05ca8d14fe2a54acf8b5cac1306d40cd560796aa58165128ab11529580e0ba91c4ac0300dc3c495deabff00dc3c4483783820c5c18a8365065a2894534883713b957f63bd823f0e1157ee080800cabf30d2411093e0abef066c0e98a9114ea57d6a168a7eabe71b1c733865d2bde40cc20795b90e0e4d243bb8153007957c6ac6834904421b9c36f84632be657c470f55f38dbe1974a9495bd2af957c632e8e67233e17ec3ff8fa50e120a8401e55ef8cba399c62a841306fa00b43868af927624d1aaf6c5ab0c6e051c08355eb8efe07ac35955e9901e576c2d355e792b6528aaf2c1c10621578e2f08560abc3206431d814702e556f61738b009cdf39bca1195bd0a8d576e27589b8abb309c418b55d38bce178c01e558d8692534a81dce6f2846151c2fd94de9f8b207c4044c69873640ec4de46ff80a200321a9c66527621c221a4cfc506920f8463484c518aa15049c494b9081e56a423886bf06a6574c39e95d90dfe55ccac655d9abb6003408085af0b96055caec82e900b9576e33282430e19574e1a9881b2bbe1efc136827504ee1c243e695a3062e025481395d314450d4e40d939d0f7e09b416183530e1531a67e283492bb656a436c802b005a12e420895b90b5a572c57c8ea9000e4e74385824f0a8e00ec16294fd18d1577e07b81012b9e00baaeec1dd2859576e1a48d1b0d7e3f7aaecd02714462edc513558da04e288c50d95052b1a2872aebc02f2bab01fc00655cb8b4e56f42d64d1ba0661b8c3b08d1a9f8b0d247e284c50442572cad48fdeaba74bbc3ea89a51346256c5608cb1143654145a48a1cab9f3cbc0064fc584420d247e286d92b963f7aae6d4df062d3f1611083492b961d8c1f09033081e1044adc86e30e0e1c2c2d68ee90b9617942fa86410f9a08bc07794df0a8e166ca6094f525de573c5118a3714ce29f452c8421070a57346e388db0a4a233c4848fc51ac1573e3e989a511b2573aae8ca5b14fe31c451c55cfa5de2894ae6c385068d4bbe16992eeab971afc32e919f20663a62ae4ca5514c655a45e755bd82a6537a1a4c3492b7a57162e595c51529571e54887d513462d5479255c5ab3e52428a1c0ed1366450c07445518aa223c2561cac315c9570e23a84710c693c965128a7f1e4a2a1aae0ca1b143e54143228670ab7f15ac5da55bdab721afcaddc6d91fbd56e6819840f098a169aadbcc1914b5567e1c58a24aad30e2c50f555786760c4a352c1ad141d0d2635286d904420d22a5cc5bb18a90d261a48fdf944a0e147ef4e6f8b4e514401c89b899ab199c0cc803d032a1dc440487b505591a9611083492066103c208802b098a4d247748cd7020d0ec653a8a3914fe2a4452d84211bd50d2635f87692066103c2088809101e00ac01693490f6a17ec2fc81071b2e001c01e8253055a1a943e74221876213141108e6f19aa0f541eb93a12ab60d2433f86b70da2555ca5c9569075d5516aa287450e8229e2aa2ca7b0e9e2a0aa5cc383005e03f42d78a950b961fe4879c9bd1a3e54d21a4c22119aa4e84aad83d707a60f540058e6f076213141f095450b76150429d938907f60d24aab90f3007a5674a3994f10f9e13c4adb50f385560a9c359881d0dc243cc10c87e8a1e70e0c9f795b129720d342e585ae869308847378cd507ae0ec4aa293892742556c1e983d521e60ebc36b829d0f9e56941a450f3874a43ccad68b0f09ca00f2aa2c22119aa4e84aad83d707aa39bc1d884c507c2105436a86db0d86555caa255938bc613caaa2ca95194653544b3953499ab39bc11083b1098a56d466a95450cee19fc35b86d11f0e4e24aba953caa8b33541d884c51cde56d411083e120da104c207938908e21b6c36182452b2654f43e686652a8a168c1b0920726a9551638582ab2a8a13c45fbcbf70019564e1d283a72b25) (ReplayFast.packedGroup 6 0x2672b10d4c100561c0c01687cf2b960c5c0c791baac170364367867718ba54c433f8f8700561c0c3e74ee99dd224b288ec31706220cc404647038b5a2be46cb43499026447206cc0d906921c0c33b86b50d765064a9440d986921c0c35a80d90d7231742dd8221103e202cb02c8092bc317ecb244703869258a438155ab944a2a5452d8a690b9e3bb2381ca910e06582aab4c73d2c091c0e3818a909bcb07746f24703869258a438151d394fe296c603ca39180e2a1a7f1c2e92c811c0e11080d923a60d243818fe3081254941f09482aa4b53a470484ef088935ce53f8a5b151a29a46b98a38aa272894871ca5b13ba32ce16d8cb29fc70f84a928ac3952216c4ac4470381b216ec2f290e3152216ec2d883e12b11036656183490e06036435a8fe18d9a2a547f095129e4b54d46908f249fc329fc54a8fe10e9e3f8aa9bc09f1df1544e5118a8513ea29f43a78f111b4131a6a898a1d18d2587aa89cf1d1fc3287c7f089f0a9ff05045524b518e9e2d4460252b58716284a41bc58324251e963fc95690e9e58d206cc8370e062b0c1a480d90f4a4ad2a73c4ed08891e9633f86770f4a1aeca72ca95134f523caa289a68f4b2a4454a952928220cec3ed89a316aa305c2e587a5062a14fc9ac52b5a56a2a54a7285cb29a353442cc54e5aa62169a9cdc5e10b4d1e9617394e48b333a943d28a1e81b34ad433f80d90d76539cb10953681b303642058a9127362a546aa8a9507c2578427a851909be53fc2c195ab0fa50366a98840d005612fc5489677152a20646aa95290c6a18ec2d5859901b203846cb8314a56b1ae436992b52cea288c1cd9512aceb1ae436992b52a8a3f8e3e989ab134625ac5aa8ab11fc54ad65478a9315122a0495a89f8acdf288483a8a0aaccb287c83a8a08932724344c955ab9356268c4858b552b5659943a0966dab3e1fdab32ca3513e63d644ec5657a04e2862b1ac38b143920de3818836ac4355143e989ab134625ac5aa8ab1143e284c50e965714414e6eaeb947528d64e6c3e9546ba8d62a4a9cdc9a316aa4e6c54a55d7952a534460b55c9829e15a2a9bca2307365462a73d53715253e0e7c18a4ca73757243a08eb6989758843fa4837807226e457c47a599ea2882381c703069219dc6259181158620dc33f95d729e64e6a381c3490cee312c8c0840b158620dc33f952b29e61b3435a803703e654ac57c86cb103658f439e87a50e06539c2d485cb0bee58d2a73c10129ce00341bd82e703354e6e9cd881b2c79575e8c0939b23020d4c384803d001a575c14c823f0a8e53f476080fb0b5158f6a108708ac6b58d475b89bd126e347c5d487d3146e29f48238a58ac6b2a4c3e9966d13453ade5588eb7143154ae2f385a92bbe051c3d094818f4618ea625c349106e1b2c33b953129021c1c386876515f24ec241bcac3069219fc33b9665106e1ae435d8e67189654a48f393a6a9cf577c07b87032a55312ea988af92c6920de5619665069219fc33b83e12c7a1b9441b840b2302312a956d4e71379312e9569675088a59ec30087cf23ce59f402a8059007a59bc6258176acfb0bbc01e819703260d4c14f82812ca200bc2b880850a8d59ee22292ad2cea16a4a6f85472cee59e62b8909d0ad159deb348a90aceb597428c95e10f9e479cb3a8055007a151c30f966eaceb0bbc01e819703260d4c14f82812ca259ce017965f810a4f62af0c8192bc2160c31a52adacbe5984b3492aca303127c8c05671a76255b28bfc49f22fd4ab651b8a6714fa2a4c5458a590a021d149565601ac02537ab37d5ef0b4a04c4017823f05820a02af0c8190b5218ec08e95e0acdb2edc5408a5d147610848224837aa621034a4087070e1a57bc0158007106e00e43c4566b8242365ab34c7db13462d54b33ca692b6e2a52b32c37b0692598e33b9418ac0f1f4cb0389a2ac7b58f41a45661807258042fb85a8acbf59742f396010b51597624f965b8bc6169aab6c709217255b2b2ccd970f9d595e71a8a16acab16a42d685f91371594e59b84570646010420f841b15e5594600e83390445590e5298cf113a958e650c8a611542298ab17c79704c61e4ab09c0f7005d520e3e989ab1dd32a345348a7f14b628e44858d729587584c2fd85a9020203dc77484b904420d24b16962f029e051c70f80390cee1f3c405957305a2520c20484450a322d2c40f86370b0628945488a5b13ba1f5c1c28ac2a9070f84a989483012211d423c80e52c7158be2fd8039254d58b62fd80391dd216a425c89b90ec6577ab09c3490cee0884b17840b2c5a17942d49643156a584cb27c03d01f65936afe802eac871794af4562dac5a590c110881f2c97202c404877b26f1590e1a4962f08120884b2195e90bea207c40494572c9317e4b23c77f0079590e1a4962f0812508ca6f85470cee0884af485f52c86166ab22c33701c5590e366801f29be1f3c6cb805b023a50e40719641a79a0cda8eaca17070a4752b1fd49b150d58c65318ad114c158be1a486772c5e58c455a96352c7b1b4c7ef563b81f60032b1cca911496296c50789dd0a3e01b462056378ef600f2b1ad5312c6757bc01e5631869258b4b17948328ae1b4ca46562f8cee1ae4a98840d0f9e16b40158d96ac5b0d24b15c6b52c531b347ef54838bea169ca419530a7cf2d3c336871f27ce06c2b13cc410232))) (q (q (ReplayFast.packedGroup 6 0x32b48c4ed09e21acab47c66125555a361758661297e07b401e568581b219dcb429422ad1709040cd5685820a599699a87ceaa3b2a044fc8a3b14ba434c4ef4d35ab0634d4b0754919ae62fecac1420d841a0ab2352c6a513ed4ae616988f09cc306b45bd4cdb94ea27dc5078cdb150d38865468741152935f604f92b899ef05ac4ea4b61849a0d8a127c0d904420b941278b61098a15049c492071c424fba5b0c24f01b20b945b0966519ee11d429f87e320660c543e79229031e003267bc0d9049e0b942a380811e3a093c2a3808124260364b3282212d1a40cc20795b9269235f467b800c9afb17cc222909d0acd33de5b083e101b2093cb328cf7242608842a3968d2b72172c819949121525a1436b8a95295a4bdc73089f71afa29fa730ca3314f2275c4f88e612a3952b61c894acad0b1b8419794c8a923172c57c85470102484c17295250bf21f3c00690a919aa361267bc0d9049e2d84172858120d2020467b8f1d9602003267bc24f16c2160483480810112088441b80d92cca5a14819840f2b724e6c25f85cb001a42a431f88171b092d8606c824f16c211d429f94912066103cadc9229097e33dc78e82e50dc65a2c0db800cad171b8c2e58315252a087c2cd85f52a122a54b3dc73d2a332edc5484cf7849e2d8423a80d90a7e5244adc85e5152a17942e58cf6a92319fc760c40b27dd2d86127854701b22d840408f1c99ef0e44a484b61849e151c040800d01b2093c11092130a8e02240408b6119ee12e42d385cb080a00743718af92cf65a3c8548ab30be62a5468c951899ef0b9467b4b61acf60b9433b867f08163b049038b60acf70b94b3d968aad1f0b940db803d048e079c162835b0616088ab46c08101125a161729684ad171b74b42c40519ed59ee172840b19ef481c0178b6196c20d6a127c0d90442093c2628c5518ba481c5cf810519ed3c76b42800c96a32a4454a8a7f14b62a1c51c87d30c962d42127c0d90442093c91483e12cf6104478e86d50db61b0c00690a92d13328ca5a8a750cda256c4c589f714fe2a34543873f19fd58b63228a869e3b59ec2088f1d0d7e58b4a69568585ca2c02b16c0d90442093c91496609e3b0364110824f24520034854962d0b4e172c54a8a8715223c7453f548b94e6522c5db562dacf6088406c824f24525a1400690a9156658b466a8db2ad0f29d45a78a90ad0b59ec06c8221049e48a41f0800d2152536297bca5313d24bdc52a56839486279c97b8a44ad03040c2f385aaac432a54aa29621185152fea5f803cacff322c543567b81b2599617294daaa330e44a8c54898bca5222b31c76328815986854800cac9355143fa9621937a347cac154838e0e57bc3c453a3a9062a4267bc67f05ca101c90393ef06b62e7c54b8b6184820032127c2e509720df4903867f06b62e7c9f78105152e0904a8340d9819a1a8406c8b6119ee093c36293a3294d580681396652cde286c4f189fb0e8250129d1c6c32066103c01584c50e061b14b05853f0fc62c044d8424f99ee03645b080cd0d424e8c36a95b5206600ac01684c52c1615bc2d385ad15f23aa4300800719ae00ec3b2824e9d3f00ec74f53a399ee03645b080cd0d425804819840f005600b4262960b0ade169c2d68af91d423aa430080072746335a127c24f0e15582eae58546ac031a8406c86db019a57b654a95cf94fe29d454689f70e8a25a267bc0d916c20334a5c858120d233dc36195ce99ef03645b0858120d20334a5c8cf70daa573a67bc0d916c2160483480cd297233dcae7d0332b9533de35080d90db633dc85fcd25152933de06c8b610b0241a404080cd297255c47204b61819a1a8406c84110db62d84a538b6101b2033420886c30db61b541be8c550d423d1c9778a951a9e55349cd86412a02169c28f85cb10c226f460b4b6181b2033420886c30daa11d4209802b19ee0df462a86a116c2169c2d695cf19ae3aa25b0c0d9019a104436186db0daa11d4209802d00560df4a618c550d420884a6090bf16c2063c0e550bf98aa0df4209802d005653041678b610396062c0c480070e1a42fcaf687810bc6548e156803c928f289c5408a8f128e27e2a87d5231499033606c86770d42582c06694192a1d34969778a2514fe2a344fb959f03ba1d146928ab0aa1f1b242dd86d1141e543c83a8a249677278c50e81dd07222cea066d6632c16102c06c86cf0da21adc36486770d4203347a3cf2515293906ae59423137200e4a6f40cda3021114720856f1baa5984af185670f9e207463280cd0fd139067a385890b0239027a3d2ef2302151cb0085a90b9629fc4fb8f471529353eaf791811a9d536e33b87cea79b29fc54689f7150e296ca6d8a4a96c31c0cae583168d4303641108b610d6e1b0c819840f082200ac26287032b961f3c2a386a12c912d8611080d92c424f345b09033081e56e401584c5269217ec2fc95cb1d5200f42a38cd70ef659263ee880896c34f3411080d92cf659241f086db16c22892b3ec18d0f9d59ee40891772ceb20242fd85f90ee200f2b24d6492066103c370802b098a530419787032b960c4ab24c3490db6289453a8a6914fe2a34b20c9f71bca0e1446788e911414f3606c86770d921b443e795791ae24f32b10c0d907c2582c62a841308220df436d8a252c422d8653f8a7513ee283c32181ad16c2) (ReplayFast.packedGroup 6 0x100c1fd94f90806160473754e38b960f84ae996012d9e5b54a7156cf8be617dc01e56cb8bee5672b00c4f10f0d53e62d68af92b9639bc75491c1286e1f8c01496cf152a3a3cb0054878bce00f2879d48727320f542d680fd15f21e942e583d723020fe411083e121be43cc2fc85f5007a5b4ca7c86db2d9553e6b6c83d707c253e43619688a9f31b8400f93ad0fba1f7c3e7921705a20b94a7c96db9472292c4fb8a7514d22fc44ee56d987c20ff435b9490ada70f5c1e983e108060fec1ff802f2d0e5b2e3629490a1e74e641ea87a50b960f5c8c083f907c243ccb6596d2adaf1b0caf650f38d6e1b4454a90f3182d5b4e1eb83e12da55b5636896cca8fb2a1c51c8a4b14ea51f453456cf8d8a51cab66c3d707a6002ca7896b3952a543e87996b2a8672a0ca4b943314e1521e9cc83d515f2178c01e83d7230208841fc83490bc216b407e87a50b960f84b6696cf0db61b4436294b51946543ca4396b2ad9f0d242f085cb07ae0f84b6796d38b961f3c172962bac565b4660b8a94ac5752d44de895d14ea58ac7538a08ad9f0ff435b9649ac92543ab66c3d707a60f8420183fb07fe00bcb4396cb8d8a59c2b43c23d0dc21f3c1a795a505020a7c14d86b2ac573a9c7a689f0ab8328cc4f88a55141229148d189d68f4b4e641ea83d7230258acb4383f90daa1b5c35e86c90b96002c00483e12d961054015802d29821c0c75481cb2caa2a5488e87a5204e26f44ae95c0ad9708849cc83d507f20f5c8c0962b0d7a1b5cb6587dd2cea3d1ab65c3f927320f541eb91812c561b24737500980564022b63c34f2b4a0a02b43d39907f258ac1ea85e70daa1b24b4396a39cfe16b2b43c5812c1558ae9cc83f90d7a1b5c36483d707c21f3cae6c2e526a90fe69cc83d507f2169aad5d5ab152156268e095cca7574eac31b54d385024f1c3db863a87f34e641eb83d504422be48c096a30bf217d42f2803d07f2207c9d694d307c20ff4a4843f9ad4617942fc939907aa2be401e85f500160f5c8c083f9001216b4754802904a604241e983c304420f84b1596c707f61afc36c8ca32d0e29d45128a91149627dc5348a5b2b1206ac0d085b31092208c1718ce4ad8f1dc4b6386c1058a5b2615681d307615b1e37186b303a62a443e989a315821f3c16891e2ad8b0e1450d56a387f25712634ca9518d22a423d2c7a50fe951f63228741244d4e8eb518a3287f34e641ea83d7230216b407e8af928fa17e42fa85e5007a4e8c1fc94d2ad8757ac37343f9a7320f542d680fd07ae4604a3e85f50bca2be42fc803d27460f4c004822107c21dc486f83f90d7e1b0435981d3054250e4b6187cf0b26007c172809101ca2a44a2e8a86ad871b045c683d50b5a03f41eb83ff005e5b0caa7545d8fa6268c560945d14a2274c50296bf813e49e2aa7d6bf278d0fe69d185cb07ae0f84651954f2d0e0674b6283f91522296c52587d30a3e268c60795d0ad8b00bc11e82c32d860a02aa7d3a30ee20f5c1fd83ff0dc600bc160954f2d870d3c3e753a387ae0f4c1f0867f07fa1004017823d2d864e8c3e7877f0d760d3ca05829b05015b0e11e867f05860a041a794daad83481c1ad56bfab4a0d6ab5ed45d150d5aee0f882ac957b28cc55e96a3948a29e452a96338a3e31c2aa7c23d041a0a02a84c5e32a1151f62e595d6a74b138c27887bea3032be48c09632a7334e6406c824f07c2553c9d296a30b4e16a4a9c96ab160a26e41a88b0104f600eca3e95532b7151f633b947cad7338f460256a381b24e94aa78f490b5a0d3c07e9399049e5a8c58094db07c2554c739840ead6320446ee567199462a54a63d545298e1fd29d2d54f01b20884b3895392d560bac9d25671ad460bac680835a97cb328c5f2554f81b2553cb588ae90b4e16a49e28b05020609ec24f800d0cca59c2b58c22101b25afcb4c822101b25afc6cc96a0aa9f03641108e132a92088406c8e132d7136c66d8870ca733553c06c822127325afcb5d96bd2d615afe85485a516c15af6b4c8d998f9a16946cc56bbaa9e036411096bb1c270bac70956bba732036411096b8ad635ac425c96a7ad6216945b0969b06c60914125802f02560034b53953ead6f5adca4156b9ad325ade2d2969b06b95ac62d683510e192d861758b60ad4f055c02e556d8bf60bb408291472a7d4e66aa780d904422ba42d385a9278a127c12296a7048a040c5748b0504f64e64ab656af8ec6203ab53d33506b55a560f382acad0b406c57b554f81b2553c7a48af92d5e5a54b5896a705d60884b4286d92d6e0d6c123803d0be62d42b5bd6af2d0a56a4016824f01b2553c7a496ad0b595a16b42824f2d2a328c1f096870d4a29d2aa7d6af2d2a5a1412783e12a9e56e2a45c7d5134a256c651948b2d6b1a9433856b3aa8a1fd2b58d6af01b25a9c12782212d62595407e82eb26f21dc4123835b07020b0c15681950f9d5ac611095e8ad5f5a14a6956ad81fa0e02b55c5a70b5212e407e802ead5355146145519aa8a5462b53c0d92a725a8e7a49698ad2b036411096951cce4684b5182eb049a5a9601e810306c5346e35f86c11a355a8eb4a80d90cba5a86006969f85da1f3ab4ecc032d370bb40065699a4520032b4bc6c107c22a1cb4b8a90a1132a942939088ad2f29d4a2ec6a528b939865428a6f141239844f8569581b2508c0829693ad1e)) (q (ReplayFast.packedGroup 6 0xb3c9c482210cee100c06c94e51d42558a127c2cf0a760bfc262824f1d0a41b42b0548b952a2a44a19c7d313462d545a8d67f14fd093e16785bb2712093c1fd8b5107ae0f5454f95630e7a50ccb03946a849f0b3c74285bb098a08841f080d9049e56a48798ca3152a2a44a4587d528c226944ad96b4a8ff16bc81d90c105da541a879d389048a43cc3e686652b324302742c4031d0a0362879d3890e1a3a862d190f29d0b100caae4d078d6e1b0c20a483b8d921b5420a42ff85fe0b3c2cf84c507c2341c41d85f50be63a1475086cf0db61b0c91594832d113a86742883b0be617d417f8d07059e167c2e584c5082a19dc35b94831d414e6657a8de49d431b4435b96b29d0b0b3c2d0822127123a141fd93989d0b0b3c29d82ff107617dc2fa85e11a0e167c2e584c507c251fc836840f244a5b2c2b380092bde3a14362881d0fd202c4198962a9d0b2a5465185cb298d35d64f38a45148250144ff495194ae293c51589e91a56140415e8d7512a120ee75085fb0bf20bfc68382cf0b3e13142d883e11d0a524491584150d8600f4af78a75194652d43368961107655faa48c2cf04420bfc75083490bf617e4683859f07c219dc35b86cf007a57bca484e859d42088417f83491a0e0b3c2e584c50a76170c2a0947f1d0a1b0c362840f003e002486f8e9501ca534653a8a69147227dc54691d5914a2772742cd071d4251fc16793890a82170c29d82ff0bf617e411083490b42167c2e591d50d42002400583d707f600f43e786e12c2e0bbc1978e9521be3a146c251d5a18240ec17687cd2ac6554486082ed1d2a172c37090df1b0a0ccc0734ea19a0e0bfc16785cb098a4754a688e9f29b6104c91584150db61b0c75092cd2d99536ea688e9f059e13148ea906d1a0e0bfc9c494f300160f5ca6d95c72c0253c2ae3d4d1059e4e24a7983fb05fe536c362801f07ae150429d91d51a0e172c2d88a9f159a45fc39e82450c02055c0a680e52b8b57145478a6b14ee28ec4fc88a513bd571675b89c112a629a4a8cca391a562a32a6dd4d1059e4e24a7983fb1a0e3a84a6d9472a9e70b3c2d082212731536e167859f153e1c2c12280d8a9a3475468382ff059e167c2e584c507c252e42dd83d72ba61054af786c32ce1475668382ff059e167c2e584c50cee1adc36886cf23aa3a8474f870728fe5b34206547f859e1684110840327124e6687980d8a3ab0bfc36786b70cee341c167859f0b9616ec2f194832c91341e17f82cf098a08841f086c90daa1b5c35e95b5244a105400f8009001614ec2e185410b764e648ea85f71d9a1f3cae682ef0162437c6835399902259d28eac2cf05fe1b2426286d5082a4e2436b86bd0b4208841f091d51e8e573486051d5859e0bfc36484c50daa10542dd93890a8214ec36b801f244a56d435e859f0b9616c41f08a9f159a45fc74c873d048a18040ab814d01ca31a453b8a3b150227e451390c313be00446ae4c699d6e26f44e088cf126e347c4a991d519ee31a45344cf7942627946f28a3098d3411c67b860e87630a9415086b285ff0bfca6d9399059e16842e584c50b6208841f083b10b9204bc63490310bea5b3c1eb83d3152a53441af82a1054a1acca8c4c69859e131417f83b10b9204bca6d85a104420f84ae285f518d2105454a86bf0db2571c5cf935498d30ec4ae285f329e6536c2fa96cf059e131417f85c9025e16842e582210d9a1ad463485f506be0a64152947eab8b0b3c17f85b12a130f848184e6181ca0cea1d8c2cf05fe16c41f085e120610bfea6d939907ae0f4c1f0840307f639841d882cf0a764e641e982ff29d2571217fc2cf07624e6420185bb271215042e1853b07f60f5c00580090b9616c486f87cf05de3a54a8482ff01ce538aa84d5090d82007c07294e2aa131b8c0e08319065a538e548945d94d2343c4ee43b1a732100c1fd94db07ae0f4c1f083b11cc31b7437385cb28b657ac9bc43b1859e14ec9cc83d30b960ec4a7495d68763088416785a1271243041729399080616ec2a085c30a760feca6d800907c23a54a7193790ee20b0c11e90df055a0d7c0e983651cc21b041d84e61803e3984072945d1521538e9cc83fb0806536c1eb83d30016172c54a94e3006e2d4436086e303de59ec35954e3859e16ec9c4860129c609dc40d93a4a9c713c427182cf044216849c490c105ca4e641fd840329b60d7c13696972a11536e9cc82cf0b3e0f5caf7917f007a17ec54f873d0b9650ce5488bb715294e66167822101b213149cc955d08254e662d0938921e740ecb4d90c0a0770bac12083629d534cd4a6d42cfa7320f5416785a68f4b289451c8a7f14b629a452584210b9e0b6c9e54479adb6283a1fcc58127550b3e3d2939907aa0f5c8c083f90016002411083e121e6538cb2a85f90bf617d4ae58ea9238200f4014811d04a65a8c81d847508f20fec36d86c303960b3c65194b514ea19b44ad898b287207c407282ad0e7a5aec18b82d128665b4e67f89f6ad77328ca5a8a750cda258441d960ea0775954754802b0bea0d241f0841520761f749d69490ad470d242fa96d8a9c743cc3d2939907aa0f5c8c083f90442538aa7cc08d136151f6a5a947d1519538ea7c94e307aa5aecb5186db2dad5a8e01b96a2ad77538c1ea800b00121b4435b87810b5a3aa40148253059e5aeaa7cc3d50012) (ReplayFast.packedGroup 6 0x4bc1b0550984f606f4b4d8360a9b304b402e54d78e7a3cbaa6ad4c32789444e3b39112a98716f4a8b54bb8ad202b42ce54ad9cea0d7aa49d2230ad151ae24f87650e0d516e2dd8542a8a7150c2a580870b354bde1728007020a2ba40408ea90b82071c9f752e5a1824e22915c49b001943ce24d803c9d6f00b49724ea98b5e12ec9038d1b973e0d845d4c2a304a12d662b0857701612b0e1ad899387061a8653f89f71522514c507435984f60e0217fc5af020a090411e800d0876093a167c27b06bd08865ac87d481b3032406c86b705fe1b1435e822107c20b3c70f880f0e7a0d621eac9931eb10d66a5a8a8713ee2a3453a82bd07a90b3e06480d90d861b1400f82cf098a341c2e186b720660bfc2d7835925c6150429d840f0012041c0a380e5006e00e4912800b20da427c2dd86bd0b621a8454f873d28f25712350c6bd0cff1e1ca7843598192036416784c51a0e1adc36192250f9e40cc17f85af081e002c9c4906d0d8a1af41f08db12d0e56941a78359296a53c4140873d055e2a1c53a83d58c8a56ba06cc22101920bfc06c8e1f101e576c3be86a7101645dc99982cf0b62093c9ae95090b76207a127c03d020616ba06cc0c905fe0b3c26285b1049e41b433f80d900120f542d7812325c6041c0a38b7f0d422a7c68d873d158616ec1fd8a951d6e26f44e08ba912a61f4c51b8a8b14ce51ac6954ac3a986105496c8475103218f2350c4c520da0f542d7812325c600240838b7f0b621a842dd95aa8d430f8420a86bf297519fe16782ff044219fc9c486a10cfe032417f82cf098a093c836853b0ac216ec9c483e10b5e04145618ea907ae4262754d56329ae1f1c3e28a9528b651d4a309435150d2b0e33f82ff01920b3c262824f20da14ec2b085bb04424e242a094c707c2346c3608ac31529333e4ae894e95872a443e989a316aa5af44a3d461182d19fe12782cf098a41b417f85b107c2105423a85612061093e17f82cf0442093c9c4840301b219fc350c5a328fd19fe127840301b20bfc75485ae849f032435c82ff059e13142d883e12a62103400483d30b5e048c2e4824f25c6041c5bf90308c5b2b6c558424f8b5e040c81880cd8ac215dc6ca40c9849e033417f8221019218b41a492d88c5b18b412782cf098a033420a80c90db620ec209800924560df417f92d90b5e16fc083803929063d1a316c24f059e1314066841501921b6c41d94c324560df483682ff04420f8496c85af0b7e040c01795630f0213cc01e823d0f0252d46518a9529aa5514667896713161a640e982ad055e56bc3ca8a708193093c06682cf098a41b417f85b104420f8496c90f3019109563b8880c81930b3c262824f019a0bfc96c85bf06fa105423a906d0b620f8406495592061032616784c5049e033417f92d90b7e00bc1be922b07c2558c65194d7049e0b3c26280cd082a1b64064922b06fa0bfc96c85bf005e558c2d883e1152a2a44a56968324a24bda064c2cf098a093c066922b06fa104c17f92d90b7e00bcab18ca3082a11d4836822107c2158ca6b85af213a002c36c81f10d421e8462680c929b10336561862d019a0f5412782ff059e131411082550692524a12ac2cf098a0bfc127867f0c5a03341ea8ac310761b4400580090cee16bc0918107005e00e401b948304aa0b3414083651e4a251aadac1230b5d56a62e68af6aaff0e6c861555d803e59125acc74f16b12b0e31680cd07a60f5412782ff059e16c4561935d2a11554e4f48a5314aa0774a4d4ac3a9e658a4316c24f05fe0b3c26282210c5a2b0c36783492a62524aa8eca3f0a0228a2561c62d049e0b3c1f0951d08ea118ca748ac2aa3b18b412782ff059e13142d8822107c254c420683d30b5e048c2e490f39f0e40c2742ce8514a93e1e5d9862729d118b6879867f0cee093c17f82cf098a08841f095530da21b3c7c3953100120f4c2d78123020600bcab18d350c594f367c1951c8c5b048c01785c925fa50e43164d35a40e0b9488e462d8f02002c0f88009012218b4279803d047a0ab413b835b05a24f32316c01f0c4a18b40728d34aaa743cca79ca9129cb2a54a6dca8d1b2229fa879c2ff044245dc12782cf098a1b2ca9882ff0b5e048c33b802f2ac61b3472cca952a6a34845a84be583ba279a350c5af02061a845f28e5900793a16542925114892f9628795928d431edc161944c849f0bfc16784c504420f842dd824f17ca45dc407873d1d0a41b484f90f30d420fec52d8a3914fe29d46b68bfb1ae543ce12782ff059e1314742906d213e2f94110880f0e7a45dc9c4854107c2531caa983e1206648942d78db1296a296c51c8a7f25e229d2634c1c106292f9612782ff059e1314742906d213e16ec63485c317ca036400483d507ae0fec2d781070072520ca394be5849e0bfc16784c51d0a41b484f85bb18d208841f08be5271243cc1228acc9d5304147544c69849e0b3c26286c90dae4e242a0822107c231a47a394d9a6aa531e9f782e504de5b02634c24f0d921b5481982ff0b5e0b3c262906d213e1b5c00f92252b6a16ec9c485410b8614ec2d88a9f2bde558c39e8765007a4b8c0a380e514d2296c54a85cf18d13a863b18a9e849f093c16782ff04423a842dd93e09d43088412782ff22ed093e167822107c2093c75086dd07f6036487994d8a923079cb044ea1849e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c9c24c8511080a170426541dbabba3c8c2e581db0e524e24b3d8a9715fa190c064854a83b727dc5a387d301b2010437195dd1e46172c8f5878d2dbe0e443fb96d50e7a529c2e5852b0dd21134aeb94a90b62076aa54c5a9248648c42a595df2951076e53489dd03f2076ab6fc3912bba3c8c3fb873d0d42172c90382e527562ba4b6f93c4a7574e2412296e90e1547ae2bf85bb16ee47ac9d5965d24861eac3d0811d028e03640b983530a8a5bae03d800c9e473c8c68c44cf899e1a5ab74c5a306c15b9e24c851109955b860298316ad9b481c172926386ba0d6c07e96e083f326b44a989a512b605ac931861509564b820edc5d5135625ac0ed86430ba62a9447a88f9134a256c4d7883d0e42212c9708b2902d20fd41e286970d361fcc0fc83be9e473c8c53f545b8e4e0364b6d4f2393ee1f4c79196d90082516c37156cb8a0a1852a2dc9ab134a256c41c844d149629a4a2d89250356098c87a49978cc6265aa2dc9ab12d6076c32189a516ca173c2e985d52d9a516c42c4f238fa6010437185152db2190caee89a51356256c4b580c91e465b6c0ed96e72d95076e0ed875b24bd5b9e1c1959f05ca481c1ad8e1306ba09140e58a97062d5b2e32189a512b626bc41e8b650b965b54b658a5b0bae292c52d96e50bb2044456956d5935e20f44d2895b2da95b9652583f320625b8e25a866cadc3091401756df848a3cbcb6ecacd00195b6e39384990b7a132a791c6430dd21e345078f2314955b660208a74ada3126426556cb8ae65b42a2dc9012d9534de2bf945a81930f8469b80c89da7212c8998ed2adaf09bc94456d5a46e2492b68c9a3158226ac4b581dd0d360ca420b80950ac55b362ea8fa0ad97000c0eb84290d3546ae79e81690c2945d607e85a89ef7135c8974f23835a1f544d2895b0ce20fac88584b3135625ac41c8f7b135e20f44d18b5517723c8c3ac91ab072a45d28d5c85512f61c84010939105b246aa8bad2370e4225ec4c0885510a245ec1b983ba9e4706b43ea89a512b619c41f589ab12d620e47bd87d5135625ac81b86970d32268c5aa89a5176e1fdc26c8145212e3c8c6279174ad83051cb5ec11d02e557760208a7f14ea27dc74695dcad7716ec8f556b78ad6150ab59c09501895a9e5418a631e1e1e4a09ec2db1a2e32c409e804915e55a8e2f385a88083010454a56978cae1284b1592432d1316bc09190da8083010454855d78b0e2a62852c1c50cae42943444fd98c9a1a5a6c8d24709b2263468f8cd08a53001429447898ad211a42b24041808236443c44f4b908a3f626c8c7d30736268c5aa8f4b0fed0c8621083211c9d1e263c48a1d008236445104fe1acf64e248164041952a5a1c0208fe10e4a195c34481c70f1206fc9a384a12af939de04495d6808301045484aef905a2484b4440418f123f8439286cd2d0e010209dc143027501063ea89a316aa2bbc0208a1c95df195c5778ab080834bbc3ea89a51772268c56089ab12d6195c4f189fb03ba3f4419383a100822bbe39e8e7680832edc34c90370d3a425c326882500822bbc17d413b82760312b44c45908b612ac2834fe18f123f82b43c67d01915a0e89c8848a9e715dc63247898f1253caa45cb552da11e263c48725291559fe041833aacf74e242d45675a2ee1b2c4c9865b0cb21f3436685e50bea172c0068105218259eca299674acf74e24b3ad53f1521264e366899322ee17e432c87cd26fe0414860835d070200ac0979649894648a2b22c659001954fe3e996491579548e8058a5a972f54fc57441539b6603643448b970d9a054cb2253a5aab20d8a0a9c6cd12aa1e2413a827b037a269c0f8922b297a0b3c8bb93a502a61ffca91522ba4562aca9d2c2cf22ee054c9d296079bba00f298cc5f926315426a84835c972f1e2406c8689172e36ccb035649ac9229fcb38ca390842296ab24c9ab12d629fc4fb864b195d581e36696072c8b4aac0e456078d9a255413d81bd2c0e269c40183a5074e00343e7803d06aa126c2d74b9781b21a246d986cd0f1225545cb964503924e2473a82eb06c20d6c07e83a5297a00bc164876f0a121efab22c6cd12aa1e2413a827b037a3adc4d39607074a0e9c006803d0ede126c3df84e11ddd581e16795098b4245da5cbc5e5298609d48bb83a5074e2e5c01e54d992aa1c226d0c1dd1b420b4c57a910ea46b0bac1b182ad2885269e17692348f130364a8489a70cae1e24b2294d88f13195c17590a9049a581c24c849f0e1206f4017878901fa52cc5b054d9ac5653640065645a2fe5914a598159007959168bf9483094216942cf849916c25a9cb5b54d985da0414ad28ae90b5e54f4a598499093e00bca6c803cac5712841ef870709de520ab03d0a9049a066c24f870905521e224d3c9a71529575e9c4854a9d530b940828ea915d1573621883deab8f1bfc2a449a7aa12269aae2c5a90b4e03f424a802eab5f105c3e989ab12d629fcad5ca871a922a32ad2c10515d243041ae85af2712530c09784bb0b91556607e8358a38f4e24555c54b238e150a31ccaab001911ee31d847b0c715426a458657222651ac36680d92a1200f4081815916c236cc0ac95178d120b3e4aa82cf03915426a4586cd01b235e4a8454d982aa5362a84c65728d6444c01e86890206195c4aa8acd0e1a542424c93c512aa54240e4802f05d6) (q (ReplayFast.packedGroup 6 0x190c5948ac70cd93bd628f8ef4908f211c47d57279fce508ab92c245134d5c8e57b8bd09deb3b7477a572181462b1ab8fc42515ed5c762c38542ae371f2429a571989420032b8bc27b04ee088ab8ac64319b15c4e04290689cb703f472d93249cbf1634196808302e2397ab88c97d2b9901060208a94ae1f4d949c4570d8c6e11c469b54db849a066a020c04129b62a426c6c7d313462d546c68a8c9e732a3479c8a249c17382c8f3570b92b62cac0d7825aae131efc7e7870aadfb161c90956fb9092506e79a941b10455bce20b8bd2addb1c9c98b56d98396063c0c59706ad9721244258855123a058cb65404180822a52b45c2eb2d155ade7298694ad3f0bac1b0566d85460d72ad2c2d5132955a646a8328aa5708f41ad54fd92b60322a6bc51508f618d40a3858d02e5516e72987671d9d3cee4ad8bb91e7623c2656cd112d3d096e16a81a704b632b44784c8da17a32329f2c8432e11447e4ad88f1223e19c2943c367077101060208a90a12f3b24b76800d0e52394c250938921993ed657b869a9f5b16ec2a1854b0112394c01794a9058e53f268cc5bb273640cc7d64041808234627d6c5bb2d6d0bce179853697ef144ca2d404180822a4212dc3f112b62d947d641db8a7214cc0378caa827f1ca4b794041808229d409f80411946076c36c8a7f150e28e474687d3134a26ac4d1895b12e625ac5aa8cbf19a2463414984d9212e106c45788f3191a0e6c85e871b04b619ba4bfc37703820b94188497bab8a0032108cae900520b941bb81c128bd04fe0208a75027e394c39487110b9601040ed86d904224e24b3d85a7023e40cc2a542118fa626944ad95a4827f5b6410880d917ee1ba42e581db0db207dc3c6916b14fe28e45258a250c8633b43e989a51346256cad28267027e0bc416a81a712fe265479a84b512f61c8209fca4b147229fc3218ced0fa626944ad95a504ce26ac4b588d916ca0fc451286e90f1a04fc53485d30baa3ed476a96271e593ed63e48523220205f40bf925f0fe61d6c1a38341109e043c7da413f949628e453f864319da099c374878d0c065b6c09f802f096a0424796516ba71259ec2d38499152e152a34ac66528d61a5401e4219825a561c10c83129ee306749434e478016198c9f246958ece0d4a108c04114ea00a412b80d917ee172c02081db0db208447238a7f147229a4a3c86430b9e174c2ea87d3134a26ac4d189af1772242c4b58b55158220f467c916b141e535c006803f144a0b54acf8ab1064621c43ad8c850d2a2bcc55283e51ee2212aa6bcf2f0e7a59b28b5c1c1281a2774a6b800d05d2020418b959f22d533e633184a107be33e475c54d7aad23cba723c02d0b762ddc921952b29be47ba108c02917ee172c0ed86d904223adc3e989a513462d545608a7f149629a4a3c8a250c86173c2e985d50b52169c97192230ac61674acf80b905b62ac48b9887084232fdc2e581db1c8e095c37486d903ee1e3453f8a39149628943218ced0fa626944d1895b16aa5694108897f141e12d416a81a70e42265479a897a8423289492182111562535c00643ab836a090c140421183820b1c2d4965d00a6040401e939d047e1c24a0b821107560ab2723c2570dd2076c36c81f70f1a16c4b7e897f94fe28e45258a0f0c860fc467687d316e6069c4d289ab0a4614844148f3516ca391c485897f108214e4390806d2df55c26009845cadff198c250897cadfb076c0fb86d917ee095c30182f1027f29fc51c8a4b144a190c1f88ced0fa649445b989a513561f2446c896b220205f40bf925f0fe613743ad8347027e176ab70c2e92dc12fde2e5804103b61b645fb87110e525734b7cc7d3134a256cb7aca752b4b29fc51c8a4b07e24b825fbc04117ee29d298bc49921512fde0ed86d917ee4c5c53f85cb2b9a0914b7f85cb2b9a5bcc1638245005a5c14006810505da56944d385af04f6127c40d851727e24c4c03d81f52ca14c5e2e597050b762ddcb2e8ae902065bf40064bf783b6172cb7a87d3135625ac98b93c50b965c14b7c824d04965c242e4849917ed5c2609680fd0b5e127c006931385da5694989803cadf3172cb8297092df21722b84c0fd025e0d8499ac9a726695c1e99284990e195c1633184a128d6444c1275703805e481c0968318a67b4cf4017570181fa16bab7cc4990e161d943b3824ea64b0b94992802ea62f3adc9218ae914fe0914006866505d63cbcb04873d262d5bd653f85cb03b61b64b7a94d50c86172c12282c7159a5be4574800d2dff19940da82eb1e5e066c39e81d328595bf6332911300795be61228acd0b62095c0fb8a391496283c67683f12df21f4c0d38b7306ca26944d587c91e6a2ee4723890b021a41ec42088492df7004c257845cadf30a044d396f7836a0032b7ac0d92dea5b6e28996daadeb5bd410b821f24115bce1bb82c72de55bd617296cd240e5bcc01794c301fa0d841518899075d5bce12281c10501076e0ed8a90ade301ac06056ef85a62182b76cec9001a4fee33193faadd3041417695a517260d8c2fb96df849600f2764c66505d63b22b6ac2ed2b49339e013884b1242339aaeec759084e1a5a673caa50a0a339a308caa50a0a058c30841db8082076c53a55cda7124f12a52c66309425732791d3891cee0224a5241db9a32010437195dd1e4647ac0ed8a7ea3d7) (ReplayFast.packedGroup 6 0x29a4321836705aa31ec67c819d001a4f1c01f822f22ee04cc4d7883d13462b044d288d907060ee41dd833f1c7e05a4079887f057d4e7e3b1803d1cca127ca3583db0e1616bcb9b917ca687086c9c48f23042e1f4c4d28bb906f64d040ce8a2518f6283a9a0c23f278d4cfeaef9289a9be152a931d5bb1e47010410d87631e4617ec401869524c655b45fc800ca4c74e242d082452a113c8e3b195cd2402091438596af093e52c244cc21b00823c8c9c493c52ada2fe42fd8898a3033eb42fc8516843300ac0168218843701043b1821b20c6498c36c87d31346303c52d8a391f5a172c72d4fad8ec6201a10dd2630db201043e989a3181e28e410d91770b9617d452d8e5b94fe58cc5254bf98cc612848c048998d2a003210dc217008220545fc87b301b21d8c4018e5b2da2490c10d93430d29086e0208803042e498c36c8bf9102a1ed472d92430f660364b6883830fa6268c560837b11323eb4006803b054611142d492ef1c6603ec971802f02ea2d2c1408a5b0b26086c0728fe395ca277272dc3830fa6268c56087631d6e4a24a57800d26824cfc24c85a30e1200bc3e6812d00ba0254977832497f3085c0208763273e1d8c40a8e5b2a822fe47f180fd2a12092c9bc93c497f31d8c73a8bf904964de43b18ec92e0a550eb6a800caa8320541d283a710061a54b829541172e0032aa0ce75001a0bb43e78705820a1c144d352898cca1c240cb87cea4c73f7c10b928900821d8c9318fe301fa55042fc9317008255042fd85f90ec6200cb6f95098e121f341b1526380821d8ca618e7524c64e7e98c9317a97a2022931c0410ec6498c0158499262e598c38587cd273e5422931c041005e03f4aa088030b3e498c3e68e98aa8301048bb8b9129794a267918fde9f5b55048bb4f238082396e3b182450e121c2c24f94bd04e336648bb421780821d8c10b82710f56394c39487270b8639dc7918e5b0cf240cc207870f00164cfc4044271842e036494487d304e239de0148e7684e31b6406c804104e200b424c85c11fc65cb2138c763005e04fc7d6827128a617d4a544271858e04fc3b18f2f13462b04aa18271159a2b5c385800d0f9a167c2d1808100ba5abc04a8383198e2892aa1c1c11e5e0a0411f81f52a860c5c17497191d69550e0438081003a003411183031d2d4a2610b86e323d64a249d5cf23005d4a2602082170dc603648f587631e5e4a24ab393ab100e4c64aa155678a9648c4b8c95caa75701043b18f2f01b24eac8be91772a8717ecb0d53ab8dc6575c0208803295e003419d89b2a5133cbc17296cd240e5c949d583a5074e165e915803c842f085c3e989a512b61c442cb86d92de9165e10b85971fbd418e2fa88068b2f1c9c3948e5305ca0de49929289240659fc18b4219adb200ba10bc21700821d8c10c8597005600a472396e10db21f4c4d18c0f2a86003403e963b001a0ba42d4805d0b9617d404a8a5b1e4e156c8318a42aa871a542fd9343abbe16a22cbc219042e03640208597005e1264b6887b32685165e020973b2a86085c3b195670b2e2ad436c81c1058e48ec2ce94e92dba45dc2fd803d047e5b22b6ec383113200f4ad883652abd559e3b18f2f2db9165e371801b00821d8cb9d821901b2198cab3804122ee20247048ead0f66165a44cc5fb1131550e10c821700825b84aa19663005e0dfc3e684992b9653d2aa1c7631e5e0704b73946b0e121c1cafe82712a855b9e19686632e82505ab70c2191fbd5b76a3587090e0e57f4138826f2a87128400696e1007a17ec2d44219842e01043b182e5043200ac01480fd2d9a4c948a383a72a8609345cb97188433085c0208fe3027e08627f1c0d90ec600bc24c96d12a861ecc4044219842e036437196e7005e01043b18f2f048a0ddcb9296dc842f292cb9d8eb700823f8c37182172e7a391cb9f812f2e860b9c10c5743825e00341748218ae7f3adc72387d3134a2d942d887632cc617243e6866509324d048bb8e090b420034758805d00be33a452d573d85ca5cf40978218ae7b3adc3b196630b92199424c870b04965cf41d3939f29db4c6401e42179d6e0cb410b8e4729da04b40978129063206dc10d80ed01c6164cb81c0ab001953b675b8e472cc60dfc3e686652e8253d210bc2e5042e04b409794f4842f0b941968eb70ec6598c2e486650cc61264260870b042e5d0494a4217842e086c3df939f22ee38242fd90df0b26485a7f1d73b1d6e01043b186d91fc653b4b81812d025e5d14384928906760c62b81ceb700821724b9f96d989324d0aa76c6d91d6e0104b6c94ed2e7e00ac19d9702ae7f1ecc36c801b1d6e036402087632cc61724332866309321c2c9cf91771c123ab42cbc59708fd3f8e36c973b00825cfc75b8e470ec65d0c096812f1d1e5d1438492891fc60c5aba2c7cd0cca072cac357439d6e391cb31837f0f9a19940e583172e8301e4006573f80825cec36c8eb72db25cfca76c2e52b0e3adc3b185c90a223774a76573f8db25cec75b96d905ca01043b195872cc6172433284990e16092c9cf973da2fa4ddc8bb539f90064e7c2d7573b808220543b197398bca201ab9bd5df06ae0ea2b9ac08525015cce38e9733109132166428848ae6746a417d8f350cd614dab98cc9110a95cbe0338ac6ae5b572c2a5431b863623c2477c8ef23195cae3e4810cae53))) (q (q (ReplayFast.packedGroup 6 0x439a117c0090945084602087a1102a00c41068ca3042208bc8b787d329ae2a1c53a8041102a26b44a989ab12d620e44d2895b0db229fc5258a6914b65b944fb942503ba1a6c8c9842519ca45cc16e8f8f219e21342e88c66a9af2bac70483a5007a10d49b0800729032ba49cfceb71d5145be17286d90f421eac06c88150fa6575c4d6833b10f626cc8b79343a836152c4d8831503764e228b7caeb01621e22117c041041a00c43d082110db2088c5758e09297a10d4656936084471f544d18ac1135625ac4d28a7514fe283c52d89f705a639f2108c04100621e843d580d90f6a20541068ca30dc645bc11782230fa608444d289ab1346256c4b58c0f26862a1c10bca5b042e29a218fc69b063e26529a1caeb1c1216a42d383a506ae00f42489324844701041119452845f45bc371804100621e843da820d19462a1c96f822395d22bac70485a90b4e0e941aa9223045e00f43e78561016248ac06a80d3031e065411152df94ea283c3ea89a3158226ac4b589a514fe4e7c51c516f8dc607dc02087a1041a328c2d893430fa626944d192df05e22a1c8b78a752767292c51c83f1206145be560895b1c120e0c53a8a4b14725bd459583f10e362dcc3e4916f22014b7e6518a75150e256c5258a392dea283c38d92dea6871b8c3d580d90f6a1e840208815006208349c485c126861f4c4d6887b276651460e0897f27de0cb4a0dc05f27a729a452d861113b93e867d08a54a767328c5438a7513462b044d5896b134a29fc51c8a0f273f296c6b6842105a632443a8869b11e214942938af2a68717049c486e300822bac7048383074a4d0ca0681c127de14f49ac53438dc61f544d18ac10082283c169832523ba02540e9822f0aca4f4c2d78571020a5bdcb285341945228ac4fe933f8a3e5692944c00900160f746c1507fa1e6128a018d5bb006124762f2847b0b520474a6b4031808200c4944907f267e17941068ca30fa626944d589a312d62b046078a7f14ea28945258a3914b6147c59f8d6d0e7a247283fcbb320fe418a99fc0412512179401885bb16ee5aec2d390330a96537c0a8814729022032944c20d0062328c02092890fa626944d589a312b625ac6078a69150e498c52d95bb042d41fe98c907ea51356ec1068ca314ea29a4020803124c6296c3e989a512b603244d7883d13462b044d5896b150e289453f86e314721084602869b0e7a1d443a99089141e514c2d893890b820b1c48e85cb0bf2517428b832d010e4d943df491d901a0e0c48e508997720b541b38be111e2060c84452638bea418c98c917720ff1dc401e89458bea05540a8822f0b5d00c602080310bea083465187d3134a26ac4d1896b15822a1cadd8a25070a2512018c20d194641fc3e989a3144a292c0188ccb94b6147c665421794fe292c28f8b3f14ea329c51c96f52ba2108460283f10e36174434d82952c4e2b4a018c20d0082205483f87d3134a256c0188217194616a42d39177045e054402b94df238256ec5258a750dc628e49118b2b0ac206742ce832d063141fe018821700821eac06c88151cee16a42d3854b0a864b8c043822f2b76166a7d0ca6313ae18460b591a680630834020881519461e342d880310fa626944d589a3135a256c5b2896b181e254c53f8a75144a29a45438a4b194e41fc52d90310a3e0fc41f58995167e28e417082e30db2506c41289f71236509413586110ba23e8283fc20d008216c401888150fa62694543895b135625ac46c8b65042e328c8bb83832b76292c5128a7514fe0bc43718a392dea07dc1f88b2b0e3614e4299819d00be1f24880817d046e1a6c1a0841706ca15a42b0831901aa1672018c20d008216c410b87d3134a2a1c40a8a69144a29d453f89a3158226ac4b5938904ae1eac06c8ca30f1a1fc48bb83830062251452d8a8714d2289453a89ad12a626ac4b5878d089a1b64aeb89f713ba5174aaf94250b9a0dac0fc96ca928b296c5128a7f147230143a8891d85b641fc6b04031935e20f44d6895310f6153ca0689dd1a1e05ac0fc83bb077e18541b584d11062212c4a288bb123a177c2828031210304ec00882be842f01043d580d90f6a20541068ca30fa626944ad8bb9042e33e453a8a25141e29a45438a4b133a329cb8589f70db228e267cca25141e2b261b382d5210108be3c49492842f23645dc895b06f616c453a8a25141e2a1c1b3899d18f60b543c189f7033a1b6451c92df14964e24140822f27650836020820d0f56085c6ee876326f2201a44cc3a51d92003210bc217041a1c4444c421799f20834729810900821d8c3d590630e22085c93185cb2b761f4c4d289a312b62ee46078a7f14ea289451c8a0f2ba2296c3218cd925c20b549c885250a4e069c1f78ac8a4c716a407b8f23a8a2086a67cc20d1ca61c442e18899ab765be210dd2890b51083644c8041041a086c2fd85e50bf208643b195bb0dc6145c3df887f858a00f210dc0411f5a083610d80d9042e01043b187b31e460dec93186e310fe17e42fd88030d2a33e45fc96d1007a0034106802f00fe152a106c7b5268208fc1064cf98bf617e4b0e487f9e461ecc10d80d900821d8c43f92430b525b4499f487f9e46498c10b8041102a1f4c4d5896b134a2ee437181f706f61ecc10d80d90ec61e342e193890b82095c7979343273e29fc53a8a25141e) (ReplayFast.packedGroup 6 0x29404f80a3121625ac6078d7308b6396c1f180130b9a2bcc420869b0c9e208aa9fc3532c9e0032755cdc50081331e3258eaa8dbb170c9c490db1eb609bc384447b893e25f2027c03100821b74663804f08f629fc53a86432a7e4f9c900553fab6a29d2900c7d31996268a23dc5bb16ee570c23d81472401013e663803100822a3453f8a75144a29a4321953f14961f4c4d589a3135e263c4b58c0f2b6a1cf47a9925f0d2e0b6c70c81e327ce296c28f8427084a2bdc79385d1009e2a929f3d3e7101556d63e989a30c86418c665553f944a00c436e80412a7e1cf43e98a7f14ea190c4d589a312d62b0434b84172b6a296caddc427084a4d12adac56d29d154fe53f8a750c86289466380310dba0104831880d14b60e0c3e982db134a268c4ad8ac101922b944ee85872bae1524507805f06ce2cdaa31c4272e3d4f9e1558945163a4d7c01e4cc78fa629fc53a86430082518ca9f8a4b144a00c454686030dbe07dc36e89a51356268c4d7895b16ca2ee44b58ac1181e20f46638a5b2dca147c59f82db070a4f9c9a2c2db26894f9e088800307d649449f393912289331e4d18ac1135625ac53f857329d2159420b80950d2e1cf44078383198d55b60a5815501d5013e027871f19b2097c3ca5541a92e588aa9fc0310dba518c2dd8b770afe54fc0a3970caa7f16ec7914d0b8032342a665ca251996292aa31c031103d4d0ea318a8c87330e6457952018b762ddc2bf8c5ba9be15124c9ca4b14b631e450741538c96054a018c031152109c621081539bca2bd4657403180621b3436580412686264c2e585f90bf617d40a9953f04e200f20a9c0410bf617e436586cd2d0e316c0a996070081054e02096870f56200cb3a8152932700c49a180412402264caa0956d02a61e6c403556daa82010432c865b1bba55b2aa0c0412d0e1eac0a986590cb659d4ab39481874a00f24c9c04100624d0c90093192a8201043d5881502a6196432d899329020032900c6570ec61c9490097050e124604126956d807a559e1d39542aabf2bac01e5541aa9e55040a9554f8e621cd407e967aaa830104aa086590cb6264c97b800caa83195c3b187250e120914ae651818cae51aa10cc6570ec61c9410c91812c79316e2f285f50cae1d8c3928709136a514c62d54ff828e00f2a6bc14729bd534e0e3938928a5085e53f8a25150e27dc3e98a5b0c96085aa28c491005d509625d85aea76728545f28ed0a69f1d8c39292dea68758a4018532998f60db45f0875d033e3dd2972c5a90a960544a6f52df8cae52cc38491bf0d1109c613887ab1bb909c61258771074a444c138870aa12f4de43b883a5212e55b48c9c2ed22dd413e24f86e32b6a2ad27dac49f2e213a161c28e7b85b64b4248ec5bb04351e862e88af28dc7394ca35403180622a422a9c5b10b51088e4f6821793462b044d5896b134a077416d8e7a84231d4434d82db11e214942938af715e617446f94031806229d2106c425269d00c602080310bca08442a99263041a328c10b86e3123a16c4a6182570fa626944d589a3135e256c5b2896b158220f453f8a4b14b627dcb729031198a0fac39e880d1cfa0e0c7c781111099085e8c980410062180c108855324c6083465186d91d0900c602082110aa6498c1068ca30fa626944d589a3135a256c4b58c0f12a6085c36c9193006229d42e58a5b14fe292c53489f72dca147c7938c67284a335459f80a515a500c68c982170db2154c108822305e200c41068ca314ea0104931833d0fa626bc41e89a3181e26ac4b589a516ca256c52d8a7f149629a44fb96e50a3e509466a8cc5167e1cf4406838302223b4a10bc20d0082084493185530fa626ac48589a3181e1e844b589a512b6328c10b45538446084401880410aa617942dd8b772d7620dc2d3810301fa1b8c0b9863b0f5a1e8c25b880d240e00bc1ab81c129a5154e02082110062088c1729263041a328c8c992e50b963ed436c87d3134a26ac4d1896b1582303c9948a6d13da29440ee94250d36154c827855705ba0b7c9a14fb58dc61f4c4d289ab134626b44ad896b181e21ec96f8fb514d94b968c98041042200c411182e524c6083465192e50db21f4c99489a51356268c53689ed14a225ac560942503ba331434d873d0aa62034827838305ba0b7c1949343814a433a994c7d3134a26b44ad887b0192575c19d9342a5cb1b8c3e989a5135a256c43d8a7525bf0324a2993890b8251428c9c20d150d3a1651c87d3134a4ecc4ad8a4b2dea296cb7283f10a3e1c6c55ed62722891e865378a7914c629145198a55274610841f893290c0a3a12111c7a10db20104108926304451e86020821124c60834265cca325be2a1a108c031067a08346518041102a08442e585f50f420bc426587d3134a26ac4d189ad135e256c4b58c0f12a620f455e86d9150e29fc53a8a4b14d2296cb7289f718ce147c7939425167e335442594ff1da5335638d8924957b1f4c4d18c0f135625ac4d2895b1946085c55e44cb85ca010440185f50bf617e43d580d90f6620543e78cd507ba00f48b7945309961b649d59207047a553a8b7c5a125c91e8602082110bea172c10687d30f421b6411147a199461e845434fb5945e29446028421203637cc3a88fb48f43268c6078ac1135625ac53f8a39141e296cae890470842324480d85270ea2)) (q (ReplayFast.packedGroup 6 0xcbc36d83f92db20ffe81995b901b2169c1ff873b0a824d92b6cc04f0db65b9c1978e77299a55c4634d23105d202046349388a99b265c9cd84489b7f081402783f90dc21614b9b83271b7e1ccc06c8e770f12575c2a1854900361704040956b06ca5b6400694cd2dc75b8c40556d9a736146c23f923907b21f3c2d78aff1b2e52ec4074dbf9d3a36fc06c840507f61cec13f827d2d2f350c0064dbf9d3a16142a185490102003474b94af132e0b4440784170e7a289453a89f7070a190c6df47898b7616042a14205809e0fe43c486cf0da25a5c5128a8d040a5cfcb6c4e8f8246365a102c6d113ee1b3c51c96870cae0af40ee8de511a2263c41c8201040a0674008868913ba1c4486d8cc11d1d5cfe02796f50fba5b2ab9ecaf70d395a5e02787890da25a5c7a350d5a1aa1a5ab6cca5b150e192c13844b78c6a137c25b8518ad2f1e24b4383f922093a3e7478a68a20b195cb4b94189d1f0cc42c7808302e250ba5a6c0b500b92c4632b86892c5606fcabe47899d1e292c3c4804f0db628e40fb8a750c860fe45468327152a1d1451282f12dee29a416d91048f1329d41fc8a8d1d1e0c9c54a8745144a013c37089f70af21e242b08095082e2f5c4b788d516990c9e02783f9064e1b6c4a2d6f50fba202cb658807128a4b245884327809e0fe437085790f121584705935b086a10c490787cf0fbe5b64332832729995b6637f89b0a7330fc451d4e8f87f2013c7478603144a2a3453a8a4b14b6190cb6c8813100e1cf49788a390db627dc9cc8cc4adb329d41fc8a8d0c06013c54a874525e228e436d9736a5e3147c1f88d6d25e2259c38f871d2db15cde1fc95ecadc7201ca4f92c4ac834f044de529d893216f42d34e8f87f2013c53a8a4b16ce1b6c7474b6794d2296c28f8643151a28e41f884210a02407c6b98b670b9a1744483890512b62cb4595866d1ada099c94e4e8f94d229d41fc8a8d144a590402743f994fe013cb718c1d152a013c36b86c90daa289451c973707f25b9c52d842114d229d43218e8f13ed5cde02786c914ea190c36a86d72e6e5bdcb9dc27114b55cde02786c914ea190c36a8a252dc6307436b90270f4a5bd43f1837eae3f2eb46f25143810e0cc42c49142ae23348c1945569992a027cab4893cae1b27a450082d51a3935761f88d5c97c70fc4189831100be06745f1570b8312003260ac42118293a3e6178d21195d32f665e89e8969b0774986437f9d3a3a3c91185af0b4e048c75b8e5306fe072c5a69346adeb5bd42b24e8f9d3a4b642b49533132e4d6c2d486ff09323adc2e4812f1d1d5b9e59396e7213d5b8e02796e30dae3d1a6aec01107363572b6ccb652db233f2a6bc00901610fe62dd8b770b020fe4a6b8546adf30e6c50a56d9adb214dab7bc575176a5bd62b096e7a4464d6ab72c4e726b55b8e02786d70d921b5440892632dc329fc52d8ca304e15b764678d1f2db909c65128a3904e227dab6fc2db14495b766028cf6ad97201cb65880a9cd739ac40656d982324512027c04f15215b2e1cb92c4a6b7169c9ad85aead930b5477d883d0f955abe1c28f84ad1301bcb97567f912e06c2b3ad49f1c11598e4b88988a18b028c03390c49b3729eca4b8a831b36282ab27cc7b141158f627584a2ac7729ec6f289f2ac53298c0b589d69b07002c32c8d82ac3b4bbc478561ba58a202ab03c287211157ce50d923f144157361c28ca8ab87294c39f8a56ab6b286450b8611139152360f09100a73700e4004849b020e16ba93aca0523ae49d45054b3184f604840174285815e00f209ac3b907760a1409a8b309f0f105c4cb491d89625b8a37cca050c86281a372c3671415013e01886e5009e5232193d4c10945013e020804f2d0e0c9c01886e5273652ec48e873d0da62a3453f8a2514722a1c52591cd0c961f4c52d89a51356268c1cb8973131e25ac9628ff71a92105c20d856926ba3e1c24485a9198e1be49718717046e0424b7d54f389de13ac1ef800ca97700e401b8784a737013c36986e5064e00c40208a8d14fe2a1c39f864b1472201c8e687d314b626ac4b58697082e15a4a7486270aee42742d452df84fe0c5a755ca1d1442284c50b91cd143d39ae2dd92e48dcb1b947ef4e5ba1b61bec2df8eaa88f711eca6185a69a071de473546e5809e1b4c01883270dca195cb4380412b6a530c921965d088a396c5468a7f1472292c52d87d30842147c4d589a31a06263c5608c0f2ba2050c96f877b007a4d7ea6180f10b4d4b7e51286030fe2203c1c192df0e223b440f192470bb93aae07b85aa9cb7530c9cd856929d203c4a7987ce8dcb5a1c824916b0dc9366e32595a4872f13bc9af405780ae366c2d784bb0b510c9e0188397064e52321cbc3271d5600c40208397258a4f821cbceab09de0104275935d009e1b4c193803129950c9e755873d14fe013c72d86d313ee1f4c4d5896b206e268c56080410ef21dec01e8133144a5a1ca5d8a5b05b607747e883270d3a0e5caf95525a4863adc72354bb8cae52943c487cf007a053c057800d0b5e063437d86889cb70104027968700621b948b581f71d561dec3bc95b51cb6010401e89451c8e1114a5d95249c8f128492196891c8d45ae8b595b583863d6a7e3c64d0c9e20948678fc70aa93aae0188eaa9cb728e453f8a5b08422a34534850114961f4c68189ab1346) (ReplayFast.packedGroup 6 0x163c69789dcae3f15d42b292fd1026483a934c62b24d2121aa5cc5a70b520df4a1c858b003238a43198486a5ab013c3f250d1829205ca626c8170a2a313431a80df21a249a624283d32971488640b85150c7a18d409494c302e600e401b92691f571f0c3e087290f1534be1a4838305b6147c321922099f73eac67d437f86fe289453f8a4b14d22a346979023141e0cbc19889f713ba0e14b8f93b8a04729a451283672d5e2774199956a9a5f29d45258a2506fe013c3f5973713ba524c811837f009e1fac5258a752e6e2774a498a6902d629fc54686431a5e4b5451c85b11d6e14041f893670c2a2f144a7805f12ba0c640ce8b2aa0470e1416d8a7f14d205ac5468a5b16ce147c572809f089a233446988cf16ca21ec4748ed5018a22841dd8111002e0da4811573794fe15f42c88b66a92728945078a692d5e292a1bfc37f1022202c98c8b0f0ee2013c6dd948d070630746518a2514fe292c53a8a5b0a3e0b6c42e87cb12d6235467d8ae51bca4b02a46c579007a05440aa94930b5d3bd624485ae86ff0dfc77a8a69144a292c54a959f291a54a4b9f8a0ea91b0cbcae74ef586fe207402787e69cf72a5452d94791de90dfe53f8a691cf652341bf8a25149629d454a959f2e6e283ca53973f9f0a0ccc4ee57378c86289419789f71bca0774468896b0b521a6c20b9532adbb0b6c47888cd248957c628f95779d4a3b744dd548d94fe0dfc96a95769663047c189831529822cc2988c27b005d4b5602787eb0af257fa8ddc51f1abb3b647524cfb8a3e190c42e8ae707e235b4a18866d0e7a4c4208fc053023e02321bfca7f06fe29a23d2c3330fd50dfe027837f0fd657c43d2804f06fe1fac2b08eb726ce47f4b7a8e0b0862315486884c10b9204b4ac38cfb23750dfe51287a50afa0dfcb6e8a0e86ff2a5453a8d5d0f4a15e42be8a4b05e216c43218a3913ba0fc416d820506fe07dc42f895d119e19b4595910f04ce523242fc16b073623a44a789bd20560efc42f8615073e2ac41b4836b051613ec569437f8af21f841bf8f248f4b1e945128a4b25aa2a523d2c7a5144a5cdc1988333204d5cde02787ea8f4b28942d887a4abe328945259027066657c454a56dd944a292ca8fca952b3e547a41aca5b28f220d44ee4ae195c228e26aec04f14fe1f9c73d8bb10fca15f45128a691aba0cbc52595f12db3430c4ef8f85142157c61cd95209abb292c54a8a7513ee28e46ae89dc8f4b292c54a87a50b224b5652d94792be227723d2ca4b14fe0b6c3d28a771f0628ec32192d48f4b29fc53a86430f4939ee5128e7b14fd55de5128e7b949629d454a8a5b28f2190cacf8e7aa933132426087c2a6e751e4ae852f1942e28f45278f85139d4b561f88204a0e7294450089e9280a29527edca050e262822791ccd71c7939b63f480e30b2938f6004963d0b5d2e161b380ba95b7291c9b994989397284451d89f917e2277a4a2ca1b140a29dc5208a5f1fb6274a49dcadb1b250fe67c289ca840b41cc29941538e2639b2027ca7f07f2013c0a982050da255e2476c93b23b919ae96a8a8688e32a3415e8a6913ba3a8c4768c9c840b054c1fc804f0cd62514027820502a62e1436d8471294d2e1602782052dce19ae027815307f24bc433544718b7634dc23890ed16ee051c791466b840a054c1fc804f170a28945468a751472296c5078a690a020d9c71e8d6d12ce25b468f8bb9121a26346a38d730cd61e4a71ec153141e013c1fc82051c7a289416a8367070a28e452d8b8514ea2a3439e8747100e203c3ee96d92a8e152402f82f9118a22fc4858ac12aee35cab6cd32d1e4555de1f28d60827b0e1409e4e3d809e08141fc8a8d14ea28e454a8a5b0c8610845ec89671c7a256c53480c90f112e162dd87891e4640cc57c420582a60fe40278205170a25164a292f18db655e2677d577144925164a2804e970b054c977804f19de1b6c5128a7513ee283c0ee8b8523c533be102804f07f22a3453a8a4b1472296c5b38603102633bc978566f87e2429aaffc5a90b4e488ca995553acde2a3a634ca8d14ea28e452d94cd25e10c9ea3e8a94840b0fe402782050db60c9c30196f718d153365468745152951c6538874514ed509e2c780e70c5e1fa29b2c0392bfd0c9e02786db02a60fe419396f50afa42fe5128a4b152a29a44ee8a0f1b7f567c7c24c69951a29d45258a39152a296c3a292f09327264c4ee43ff89921cea193ca7516ce292a102c3f9217e054e0278205064e5a1c1ff8c6907fe0c9cb438205009e0fe49c481c71eb6054c3ef96e282a708149c483272d0e013c0e38f5b0d9e5b9c74d8e770da20fe46df8081001a19649cd868908921c44777848902a62a1c3258cc70e7e25d468f96dd2aa5054e5108a57150627cca38815287ff0fe419382052d0e39dc02783ff0da23d1a74dc65b1d3536fe0e3941726ca1a221ffd68721b62c42193c205009e0fe46df86db065e5b641ff832718d3150c97287dd10150c9e1fc82051b7e5b6402786db065e0ffca6694b518d239dc19393892dc61f7454c801d1d2200349cd84492e6e1f341ef8489151a2a1cac19427198d5cde74887cf2bca0f74b8b85af03ea00dc0834e9185ce3a443e781952e2d53360278e9d065e0c9c36d8e7718d2533400656d9809e36fc36d820507f25b6439980d90f125b9ca3956d9809e)))) (q (q (q (ReplayFast.packedGroup 6 0x212c4248aa503be208a8ccc0a51e4d407680e83f6a3031f5c4d7883d135625ac4d2836714862914a4a8d4915a2109cb034f8180de16d47c050038ba2058c30741df8e92077c34c485380ce147c76a9391034e5cbc4294f8987261d6c3fd4f658ea6078ca4d4f478b9e385279fc7252301096e3a28643244e1c7c28087f704b626fc4e089c7131e254c0b587970c2a184c7de82b51e7a4cba12dc7450c86489c38e871f0fee26f44dd895d04b62caa1fcd2b5145a0fe44fe4e27949a289cb6c8a6a99e729b45218a6114f629e465b8a3097e30e2c5588f3f1a2d27ce2b293010ad127665388a0b13b228d45f889f29397272c53b4cb78e26489a5d6c7c31cd2145a5c2d2f114012cee7ff8bad24e10dfe7138a3c84e3013c1bf8271196e4bf42ba971f082e1f943f58565102e02545c2832f1676195cb7b8e0b0f9d2cee54a954516763d1c5584b8584e232dc2ba804f0fca205c3f5971f170a0ccca944b85944a29fc5078a952b3e27745c28f3895eb2bd434e4cb7996e09c41bf804f200647f467987e10aca15847c492dd2dea4d6c7b28e0b086a300c4dc4f89996e33cc3f0900323fa09c41bf804f10223e24a928fb09e8f348c77c4cf3996e400c1978271009e1f942bc9199240a3d1c1388cf306fd481640396cb10164b243bd948ca33309c41bf804f0fca15e465b9003065e5d548828f46a00732dc80190239496408c5075003996e400c02782710fca15f485f9105900e202c98c87712919431615e88eca00720445128a4b14d2283c54a94a72b3e5cfa7d8c5650cae1c943e7868500b206340064cf3aa4a57fc62e9104996f33cc65b827106fe013c3f387eb0afa372c00e881d2eaa3e265128a951d1a2ac44de88cf14fe3dc46d6cde513ed23be0b588ee99e732dc138837f009e1fac2be87e7102236b4ba24cb7949609c402787eb0afa28945348a0f2d5e27725edc527196d2b7e0df920490431314341464dac1e12c48a2429180da2b7a138c37f009e19345128a7f1496296c28f827119e62a5414894cd156226f4467866b996637944ee89f70b1e2d8a148ca5b14fe205c3358ee9147200744ee8f7121a627da138ca5b0c9a09c45128a0f06ce0b54525851f14fe0dfc5ed8385218a2a5479c8291137a270c4618861107a370464c882084e3193440b8a0f14b6292c53f837f009e19ac13888c5aea62e0a138ca2506ce147c54388c50c96277413886918b1e1a427b8c1c5065e48141168229058a07d2774c58f06621fba679c3491026201c1558bdb1b060ea2643c63b2d7a16aa5edc04f10261f942c58349100e0aacb7183a90cae396c34186852a625d2a5c1c6570e4a1a0c34295312005231e6f78b82918b0b5463688bf132a192c543469186661fba335c817233119365128a7f1496296c28f864d152a51e4acf8ea5137a233c49b8555084a109c16d8d608c9b013c1bf864d0d22231c5468a7f118a16c451c8a5b0842292c28f8a2505b619ac32b924317b62c7c4fb819d057a37940ee8fb111a1231e5468a6914b6289446388db870a05ac04f8cb311a6233c43d88e9018a4ee41df800f13ee0abc64348c594fe0dfc3268691151a013c52d88c514721084525851f144a0b6c33588db06622f6c4fb956b057a37940ee8365119a23445b2883919d23dc41004bdb8cae5d3246dca391496296c28f89dd0b2a434c5b189f6918b296c5348a4b144a4b7446288c7ae922772462c51f02d6027c65988cd11a62d9443d88b719fa03142ac83e1001e33ca348cb0f0ee21dbc6c1803c8c9b292c52d851f14fe29a4512837f0cd2283c16a8691152a51e4acf8ea5137a26ec227893710c223642da8f970c9a193c68b80491f110e261b382d50a3e05ac0368f8518da3e041c48387117e231c5dc8c0f12a6239c6f683c1154a0aec79e469186fe013c5258a0f14fe29a4ba890230fd62a3451282d514b6147c1c292c313ba164451c84210cd6195c34843ed870a0d9c16a8f811a2a01bc2e685d1118a23a41dc82bb056a2a9442583ed1dd233f2462c92b119e33f41f18d608d23296c525851f144a283c16a8a39084219ac280838506ce236c2d89243163e06746a388c5117e30f45608ccb0d22477246dc38505aa0d9c862851f1f02345403785cd0ba24f0446d88e91a2e2f6c1dc5751983a2c3c40887710ede202cba8803caeab195c39286830d0a54c40e381bf268d5d4e32b87250d061a14a9881c303724d1aba8c1511a5d5d3e0df8b1eae9b071485d8b1f0e5a391aba5d1bf0e193c1e51f8a3d149a27fc4e6838b20023c1c5e7574986622612ba3d49f101d5d1674d804f2e865d1c59887cd05d2365c015802902461cdcba285a6ae8f16a42d78eb7097617249b38737025a0c4c3e682e92e8b541c3415743807252ec40781512ab616a42d78eb709761cdc25186590d054886098814b02ed3c463e7818d0d093b6619989849b5b195ca9295729b072044405804f0fce2c3c3b78c1d02a2556c2d485af0976128c32c8dac9a5f16a42d784bb094638f46c14c4d975a32ca1bfc37f189a5c7c97e84170aea29d453f8a25009e2cd467dca95151a53347888bd8989b292c52d851f14fe29d43218a2506fe013c6978a95189a3b6479c4c4d94b629d453f8817189a28e416d851f0c8633ea626c8170b161fbc62692209a5f29fc53a8a4b144a0dfc02788130fca) (ReplayFast.packedGroup 6 0x42dc69e4d7d884a2d9e16983911ac12b3e1c78ec692eb05ac8018ec700d635f467447a1813e147c4ae8879126e347c33691a719e246cc92f83eb00c61e82379c92b10f2230c7c84027941e4b440138a6914b629fc52594cd14ea2a3454a94790a3e190c5fa8d872072109c21289371a3e5c8c7cb4027a5a21f4437c833d14b629a453f8a4b14ea2a3428f864316ce5d7c54394b5228e1cfc4ba898d1ea61e543c982bb056a13e456785d117ea361c4288027084a22d448c848b0de608e485e80010d32302cb944acf89f21cfc321851f154a3b1c45788f300de2fd4b7b8acf094e249c3798b2d217a2b42bafcab32ebb2264badc03d2eb30e9cbab51479a3e230c43c892b12ba113453a8a7f151a190c5348a87296e35ac6a483e113ee3e4420b86db13ba5cdc847489991320bb40829146aeaf040c5b09755806e17ecba89566aea716443d2c6db0f495d46250824e91331dec12588990cc612843874ab38bf245f424f8779156616bc75b83ff06ae1c2a8edc6430d2e46dc213973111ed46de3218c050d2e3d4c21283f4a073190c28f8d87084e253c4c689bd23b63e248db885520722122b80ceb707fd4b46507970125a15d3624f87651d2e2c64006571f85da395486092d300b94b4653a8a7f0c864b4454a4e238daa388ab80c7d10df252c6b58881126324ddc40896b12962202ab77c49f2e021b8a968ca5b14fe292ca3c839105a64b42af8c037020616a42d784bb1cea3adc2e48361025a4c4c85284a300160942852c4a1049a0032335ca25141e429453f82712be2292c52d85cb1d4a26f449b88cf2c6619ac36786d119ed5abea989482a377292c8dd8a5aac831b4485d55f184e2179454a50a594fe296cb778a4b0a3e09c42f285cb1aba2a52742c1c515be379237cc6f9152137961168229053607d2623c16b196632948d348b38cae22ca37cca7f144a3a1462386f91bca296c95a87c70f8a2a54af88f389bcb1be450782710bf2172c52d96ef14d2192c3e28a8d150e344c4ee83312e92574451c8449127224f421085011216235422b8de507c227dc852899723cd1be613885cb0df2296c3e387c5256a2a5475295f19f4e590237cc64b04e2172c2fc85fb0df2192c32096ef2be25abc52a55f190221b2461187c50c8200f4af88d1313ad1be632086f914125abeaf8803c9d0b29fc5128e85149538de1978e36a643344c4e94f0595ee2b42689ccf11a2632ca742c2710b963a1452d4e31a416329c2454c4795220e26b5783891e0a311c5124ce199c2277a623ca7f0b9617945258c47152a3a944de893714b658cc51c4c478b96179452587c70bc6179c2c58c47152a3a9483a89bd118638c4311836718da277419993209c6338c4ba64c478c965bbc6238725150d311e623803caddf190c53a4f059e0a2892a8fd6ef13793c1e19a87ee9e0b5abc1c485e50b96547c5254c47902e1b5428a8c46930b0b14b8f4389ad5e26141c48a7e918b1f1454a8f0515190e26512838914b50fb68df870887130fb446282f1204e1f1478385cb0712351495a975114ca29ac6b48a2caea31f1454a94dd982a28e2462c3ed0c96190c3e282f11e0e409c36b94dd1a8a29d44628a869e0f285451e8a3f149a409c783838b1a8a305451443edaea2292c2e58a2514b60e2432183ed14e95d4652585fb0bf2172c51288110c865d3401e877122360a7453a86c91ed2379e3e08de70f755d3652d974d13b957c6af8911a930b261453f556b99e2277a88dc8110ee220224c2c9851449060e0c1911a9a8b164400c86db1d9618040ab814d1c512616b578d451496172cba8898514b5380639f8cb6930b38041f6c3670a3e0b541788a69151a408c4c28a392ba20fb449a89391772242c17c85311ae538061b382f11c01407e64c91509c0329a4546902314ea55ac80f97371c0228e2ba8d6af1496172c178975105aa0e149685751870a2e12ba6c36719c10e265348a5b151a0e244ee57458666380ab9fc73f0e261e4c82289889a8b351451257398cae57c639294b29a8b5abc52585cb1a8a547e52d95f115295376a8f8a689a8b5abc52582d50b963514b9a94dcae1b28ac1b3970ca9bb296ca6e8a389a8b20442fd85f905aa29a44ee803d06ce3d7c3b88d44ae6b1b542c88dbaae67002400582eeae5f130c28d571f8dae1eea4bbc97710b95c4e2df90daa237212488d8822adef01bc2da8534adb33b54b5e884b1e7a01bc29a56bd8e3e06bc59456af84e22a427e3c7c51f8d56b624d95acac070064b0154778fe251da148c2d30521568e33195a2acd71dcc83156078ee6204cb9c55b38e3e5cca318d4df0c6139be7378542a627041498955ad874e56caabfc02929a93e9e2138fa6a4d3189c93440cd887e033268dc2e51a3549ee330927aa85f2614a174bf58b6a2fd2728c2e51ca1396e2f38e5a8dbb195c36e504f8bf2413aa63c02d298d39062a08e40a97f0baca5f5415801650529a9c00b26a54d762fa935ca7171afc9c5552585a632c2a67c5832e2552be2e19734a8b700a4a2d48998ef62262a46c56b2bc54edea579242a6730564ad6532f85ce4eda993c655264d4c7e2648736a603196c99c52f18ae24c7a75dc6651d754ad619e957e9ef71784b8f44a7894e3dea902c4ed299d127601d849ca25f129c89750858caa42121a7c34f2cd547c613f91f083bf)) (q (ReplayFast.packedGroup 6 0x101c756868b098647ea54fc10505ca51ec1978e0306ee3aa42fc85fb100600f41b182990542089249cc9810cb61f4437c8027097235e49bf81c70fa21be417281051d52346c2e585fb061e017404a80b51e4e5d24ac7893893031f4437c8db3004d1a3e015868e918f29fc453ca8d14723544543469f8d0a1a1c2638d350d1f00a439b44b98fa21be401382e5114e1a3c36484b9118e1a7c32d937f020a24bc8608731038e3adc1bb932d2b622e5a497c2e51d5204147588d1b0616017234fc2e5120e1a7c00581bf164200acac3837901fa4c945cf8247075e00e425194aa8d3f241c34f88c8920f00a40e38b209193481c01780fd1a35231e25c8027114e1a3c36487d10df22b7c463802d0d3e19643f58595120e101c28881c523f63ab4754800c918f0b9490392090626071c08f8d1a8d3f1cbc46444b9804e229c34786c90fa21be4198869d15be1cbc4638a43147e29345228c19137a347c25c868b038a5d245f28a2908421a7a463ca950a3e1a3c3e886f9004e1a7439786c906622b7c45388c92e9224bc5308a631f2a231a497ca7f0a3e0e44a6e48c98d0612e625c88c8920f4824482c72f080e375a347c0270d1e292a463ca2d0c960e4421088c6914f1f4437c802705ca195c45386c91e7e301c39291130d0a06fc0e389052d9a481c01793a1075e3954006807d2625241624c88c988021314b4c48a7804e1f4437c82e50cae1fb444b96cd07061a74453868f148e29344f389cd0b9e412c9dc48a794d64dbc4e8916528ed1a76198869c912f195c39584992bde520c6a792cd091e16bc08296608fdb1b4419793748d3b0b9490392090626071c041802e8d1f147c40e8a7f299a51e442189bd126e33c49b989dd0d9e0cc43f645598e564c92254c68901b21a12013c02714b50f2e11c84a881c3192c6ce402794fe29a43e886f9004e038452583cb0e7a156454696b110222c3c327d31926ed1566507873d0a3e1cfc3a4874705a6193c467893719224f04430868f1f8e028c2ac464f941e2a1c32b869d13ba2264474894f131a229c8018859108a193c4fb82bd112e172c4078383074e0efc01e86091b72340a44bd0031a2a2fd430688970e470dc4763464f8d3a0b4c28f81f70c9e1c8c00984210a02172c22d880f120e24141c188f115824efa453c8e9141e1a744ee82d30b6616d4453872313ee0af40ee8c89154a3cf478981a91f651c8e4a781f70c9e140439148a78b961744303880f23a2362a391c4212c66184c49c816312163d2c42c469d813e4b0c724903887971f4437c802701c21cf4525851f141e533454a94790d923a3472b8657180e1c9479f91130d0a2a7c3838709007a10344aa90a505da57c46a282d31aca2772070c0e114d106ce860825081c3283c3e886f9004e229c0d983cb131a292c39182d30842147c4fb90d303ba3cdc4ee869d151a25b44b786c91b765ac440888b711aa4c643f39633064600f406a80e10b960e0c7024723804e229c0d983cb149619a44fb8a390d9e1c8c54688112e6a230619a87e68e470b4c4c688e90a3e33fc15e8c890f2e2304391892f112d1c8e27f82d306e20dcc42889811a521c8a44bc4f909fe0af464482d31f020ee41c68855112e3b1a460c5b50c16499443b8ec6914f0f2c4de8842912f3c4c4608b82836706cc5074877871a0ad41df41b3804e1b4452583cb137a26340d9844d112e16544648dbb0da249e443b489788421b4446497451022229c4938b2d181e41146be88970d39229e210851f2dee21dc4b6896f121a22dc46a90552c6632442e68847151921de2108d7d180a1a744538641127221dc54648478a02211a464cccd1529229eb198897ab5237fa43bc501187906ce3e886f9004e292c1e5894f131a26f432781b2908f47443cb4843952a51e469c464f9db228e20d9c1f71fb2469c036816b0366249c4988b2d10fa23246be9189018e026400b88411046193c16b869902fa34b20d9d1a702d601b40fb8669036624e449e896b10fa35f472741b383ee19a48d3806d02d631e445385b307c24b440d9896d10f6031c00b88471086209c79e86052c5e51d20d9c16b00da07dc3348d7d108e0fdc06388fb10ee225c5dc81b2a5a3301c54a8f47150d06ce1698e1918da34b41b881b2a34f33344ef4fd99fb2469c49e4fd99fb224c48d3c87d234d3f667ec927992da21ec8d34fd9a962147c3348d7d13ba05ac4538a8d234e37b480e887505a6027c47b8ac12165393e63c88a7018e16cc4234d7d884a3f625c1c841109200540d48206908f005c42383f68797283c0138b830f1a292c46783cb13ee5d8c0ee80a324f10f2e5348d1f126e242443c851f234e3b6451c95d11ae6108472785cd2e7a10941e586969707283c5258b831af9301e36488b297071f4437c9761004e5b6468f92d1151a1b24b9a8b83180d5d8e68f9037119e0774648869d23ba0e3486752d1a5a2292ab6cca0f2db2292c6bec937119e147c54a94791af95b6652580270fa21be4b6c9761a962282ab94c03d2e4717ec1d3880aadb34b44ba2881115194b4643c91a6a3570b4c63651a793ba01b49e94d818f2a36041e05147929e26343cb82b5217a17542e98aa52356474285ec9bd131a253c30987fb076a1e5a85bc95b16ca5b6283bc09f2073462483b8f2699cf05ac7f48ce69afb15542138d7c9f2f) (ReplayFast.packedGroup 6 0x447c467883d23ba2f841438aa4826b4bbc3a28be31d4a26f44dd89bf1382270c46188cf1212347c46c898f12a620f409a89fd140a0fc42808f1b08ba58bc702d1510c2504d61c5874506ce2fc41a08c7f2a4a351c70c81690092326c09a4be38e8a284c4fd8a1b0c862f8a54fd02714263cdc4f14a33ac6a27545038f85143903860138a9f146615e454a832701c227cc1728e9b0f9e4dfc5d485cb182e26f468f953515292ea6013939f2bfd27ce5438a0f14fe36844fb40e1953e009c5198579064e15f440e8e03065e27cc2e58a6914962a5460b89c112a626fc4c789bd119e55147148c671c0a0e442d98a7f151a28e450789dd191e038404d884693e720740138a9f146615e41938e03065e15f4aff8eb71cea27cc00396d51752269a4f9d5ff0da2386c4f985af01fa00bc26484c50d161a0c0dc96449c3742749bf80b10f9e00dc0aa8e1a9def09441af4e29952a305c4e089532a3128ce54f8a331c5212e2727d09d1c9316bc97685a89c532a7c5198327103a3042519ca9f103a1f943688a951466172ca874a33804e1f94b4386cf0ac2159469492231d6e16bc07e8105213a00bc9bf8c2509921f3c1758ad893af2a1c5078a8d280a27da1eaca831466275c4f88f0f07e20f5479b4e17ad6615a2679cca319e5381653196291e1e184a6ffc3911b7135d66ba8a469bf3120c1eb92be9b73542c6684d9983861a2a049c12b012523be1c888ee9b17139c2d74d81931e23426a8c5610aca0f645cbd09d0b5d2a7e0138b9705ca3a7460187cf1d2e0034b74810509862e4c2fb803d2292092c4d3920706ee126454f870a972f2e5c5254d4f84fa0742694c5612446169a62ac29f04552fce13f838097cb09fc54f4b97972e57b45cb802717ca29a440e8a7514fe283c54a8a8d13ba190ca66806d02d62fcc51c857918231b6c3f24bf387e214049138bc50e3a1c7c2da91471256230c5f995b297cb07dc05c8333103a29d453f8a0f152a2a3470b8643299a28e45348be387e21404913871d0e3e451c4ae892b12122cac22e81a70026495c0ed4b9794962074013865718060bb41758897001a29fc5348a95151a1284a668ae10b62172407e85af1726172c5cb9483182e5d1438889bf232227da5cbca0f227a27742bc806d02d628e42808bc507c215741ef4ae18cae353c4c085ac959f5b5c1ad498181fa436a4b2c0fd0b910836baa803c804f296c01387d10df252c410644b9952a3a344b4420d841a292a187c8111bc1083653f830f097229a46518a75041a147c54a9479150e30647468fa71dee26f44dd892b126e25cc76a85550dde10942458f8f1229083653a851f152a51e45438c191dee1c6c38c89bd1376270449b89530aaa319c1064027804e2a323d0ca7f151a52d4651864e804f009c18784b9296a328c53f864f950e1cfc4b289f6804f009c52587a10c9e4cba3d0c51f004e0cbc18784b90fa21be465182e50c9e51ec18981c11192346c01581032872047c0ba8e2914ea2f8c51c464f94d2009c18784b9194652d41b28a750c9e2a3453f88a7174616443d0873f150d25d6574897a8f4327740b58d810f420ad415d894f12ea1852327ca7f151a2a1c39f92f314722e8c2c8864f14d1210e16f88288c9f16d44ee816b1b021e8415a82bb11d226341dd8acf0f25138eb698a8c861f1f4437c802717ca0dfc18788991022193c60e437f85ca19941268d15287e1d9401e810306c25bb4903430f804e1f4437c82e51302340c2618e9f17ca1f4437c802705ca12e44c0830f1a061e34421939d0986172c08283af007a2e5c860835d09c616c48f882c90f7a292c36a837e9087130c2e5810505ca04cc0548e5502b23fc49038d9900be129491485b11496210c28f8c1119d210844938c0f2c85130e0828705160e16ba187c02717ca1f4437c82e5027e340c082830f1d3e092c2d7849926490c3e3e886f9004e0b9425c8be51302340c082832f0dae1fac331878d061e4e741d7803d172e5b34b6a835d0b6231548f884a50a12172c75687bd14962b846f294170986007402f844d19d2210c4938c0f23312b8610a848106ff29fc5708a74861f1f4437c802705ca2f946818105065e1b5c3f5813f0f1a00e409980a9061e34a42ca8de52412017c226851108ee003c252872709325b442d785b10b96210c526837f139a0e445cc88750185210e28f8843182233a426d892716ca303c4a6956b2c861d6c42a891b0a0a46d45344c118a3e30424b4ca7f14ea2a544b489f6908733a44938b5510850d2e08283af007a2e5c1ae91f128d50c3e08282e5007202a4694830f134e39541a54d29820a01747589312815301e4054805c9a2b1d9c125943e9a073a5c0064be589721f4437c975f0972009c40e8be52bd931e6b6b81cb04f6269a5f2ca4b065e38dc3f485952e6e29d2583c499240d2a7e39d83ff160d0d2e08282e5278a5b542d7834b09324cf2261c07901a6017225cc7d10df2009c25c84c32d62204498c8db30cb2196c01e892f8bf6559a274c72f1bf1130e25c87d10df2009c6bc89810cb2196c49784c30d9e4dfc274937f0cb60b94a0b831100f20ddc75489398b963612497c9391495130e32d86590fa21be4013937f153e130c274c331125e00b475b922915d213a425144c38cb619643e886f905ca505c18892090fd601e41bb85951d52))) (q (q (ReplayFast.packedGroup 6 0xe4baa974297c70aa43874ad9a8aa1f3c17281c90d0a5a1c56c4bc9941e0b4c5078d2d13b901de53a8a8d1472190c913404d80ee09c42e5804d14fe1c1654a8c17137a233c1a5cdad14490136026834b05e2009c03b82710b9607dc36b8b6306120cbc2bc801d1d0a2a5460b8bc9137a328c4ae8d1f1472292c53f8a251d1a23bc3828d5d06d2440a5e4ca4b003a3a1460b8a39137a257474e8de5033a1c1653f8f9d14e90d2e0138077009a42fca5383098dae04d203bc04d0e0a1b54013857906961fac03b82e523fa0cc43e783091bf210d421883f309712416172911d01fa2b6a1f9c2e50f9e33dc0068105098617dc9b8803d00ba0c2c56d430986620b942bc86571d361964588800d0be617dc082803d15b6481c184890480ef1c1402680270af21b543f5834b066a0fcc25c86d50af227cc2f985f700ee5154006865907fa3c6203bc2ed020a02ac01e805d00ee1cd456d8e7506b248a44dc8dd695b759b41b049f994fe283c95789f693e715942b080ab08621d3e9bf966487e7009c3828579009a1b543f5834b066a1e3456d8cf70e9e27cc00682ed020a02ac3e7856700ba190420b805f07e62a044fc8a111b5229da1f9c6e907e527ce33184a12d9e1d9c8a5474fa5b21594a52970287e7292c53f8a0f13ee4d5453a82d303ba0fcc88788cd12b62ee469e810d1e263cb2382ca950e9e0d2c38282e50f9e19044f94ba98f861ee414f82c896db0f741ed8d24960f196c5d4937e93e729fc4fb8e8d150e33144a2c3912a151d3e013834b0e0a0b94026894519ee3a5c60585f30bee1d3a4b4cb070e151d3e4b4800d007a1cf412589a7240e1c9c24c870a8e0b2a541a5870513e511e652589dd08f2283c53a89f714721f245b64705809a009c4a2834b07f3292c53a8a3907e24d521a5ca9506960fe4013804d0dae1d3c2bc8b63026a32b45888a690b9617cc2fb86f305d600f40f387cf058a063c113800f17c6305a1a5c3f9004e013436b874f0af22d8c22681f7026a33dc1a58a688de700340588e1086971e345258a7f13ba283c53a82d307221bcc7af894f137a0d941b883730696172c7c487fb0eb2339a1a5c5651aa2003405796e905da1c141a582a3134d1d3e54a804d0dae0fe4013874f05ca0cbc09a8bc9195a37a40e081b7119200ac046831306ca23ba692d5330b5d23be53f8a6913ba23bc5434bc9803a0b943e78e9d1d2e2f22605c2e51d2e3a743e784c300192f2600696e9020a130c5c985f7178e00f449dc2c504551d3e1fc804d0dae009c605813514fe292c00e804d0dae009c49d85b1150e57fc3a785cb0be617dc5e487f4927727745078a7514723a34036839112761fda605ca7f1496009c36b81351816172c2f985f7003a2f2460b4c0b94d21ba43c680272bfe16c46054cf785d63fd2605c9dd141e29d451c806d05a6190c1f8816b0722364c5e28f5f125a13ec1b8837315ce3cb43364bf194ea28e45438b2b181632fa1fcca95004e013436b813507f215e45d18adb1622172c2f985f7182e29a436b8bc9001e2f8e4de887914962774507816b00da031a5e4c9bd0722292c46788c313ba283c01e82d323ba0b1469681d3033a089a588c5610aca354421a8e4e95b7301c60183fd266d0fe653f8027009a1b5c09a801d1ee2251456d89bd137627044a988cf07f229a256dc04d004e25145a84a358ac215949118b96928b195c60387252a62444c6d896cf0b5d0fe651c8a8714960e44325917313ba283c0b582d323ba3ef47b1913515e503860b589dc809b0134af68a95009a009c07082710b96312c4de88cf128a0fe42bc86cf153d28ce20b8db88a53121424184bf0a350fe607082710b96312c4de88cf009a33dc0138529137e263c1fc89c3107a28d43a28a33153e5a1c56d871116223c92519c0e1009a14a413885cb1896270c41e8a350e8a26f44678cf7004e26fc4c783f90be6157456d87111e4a3a7432b96af14652b6e3c9850114d12a7e40e87e4946b2984b1a89ef27722752519c657132e55f21fcd5532cae0fe419a8a331b961d1454f4945ac762882372c81d1ed114a654a80270afa14a440e8c248a5303840268d2487f3290cb7c93b2809b038413885cb004e01342bc8ba325de096c56d8e27189626f44e188c3119e347c41e85290dca0fe44a246e5804e01342bc8ba304b6207489e43f9a5de0fe45198bd9082e159c04a936c8a53286451f89d114060d9c63643f9adf227344ff8fff1429096e36d813586664042026ca95004e038413885cb009a00741fc8327149629a440e81f7182e26f44ae8d1f1472096c09a8e9d065e1fa43f3855d14fe190c59580c9033a265c00682e906220c54a60812b005e5c5c8078a8c87f320741e690231c05013640e81f70a9e02e42be9745184a29a419386e9009a2a5212dca6d28e229c412d89d2879b1b441978e8484b728bcafc816b0a022f2209ac94515b628cc09a83f90716096a143ca5f14ca28b482b8a62826b1d145098a1b07e214043218d39217a489c4e089090e3a1c7c4a98e0508b9013609a8a432df2290452389ff142a190c93687452aee07845f88d7f079a01342944135a5de04d4536961f2c6a29ec5188a07137a27044e183f10a02230c4848953107a184c22e8f1b203d04d69778135144229c41c286e5146a282c752864307e236744de89bb1386) (ReplayFast.packedGroup 6 0x3643d180390f8611243c5814b06fe2fdc4cb90ed240e0034b9294c2930b009c33583cd0c520fe4ae98765130a144c287803d240e0b940818c6906c216fca6196d7048a356488e498585ca205c5408b0b075e5b544c28c450f7e16f42df94c31b0f09f469a4b0b85ca205c01c8b0b029643b431e85bd0b7e530c2c787e31ab234d40dd94f89617040c1728985173e43041b187bf06f2530c585968095030dfc5fb8a81240e1efcb8282c92e4a0032622cd9d0b1e18d2540d57f1ca51d9631483cd0cd6009c40b83f90eca0ebc01c810315021e2c106837f08224cb400696db2986481cb924a8185ca4fa4289920706c24c241398a808ecb009c335881707f23ba41728629079a5b544c28c450f8600f42878e690eca367486b94c3011a531a622c2e51c861eec90396cd0e72435c13e911c960b296c5258a751472283c4fb91a313b92c0e52d8a4b14fe29d49798a3887f318a41e683f8930b0b24136827706b51f0e01c864f0f1518a63358027102e1b5c348801d0c52178c2f3803d058a1f0c19787ef0456186c15487c08f8719ac01388170dae1a4431485e30bce00f4162801d079a1f0c8a4897b8f82186c3f247c3858a179c2f186d7102e1f9430d87c10f8642e4622822705d609f40e74629804e19ac40b86d70d2200743148037058a2614197822b045a50ec0f381c12daa25ea51dd4c32b8926163358629058a00dc01388170dae1a4400e83cd14764524a1d89851c86089c13e8a81a9864f1439c4a3b8cd618a416280370076009c40b86d70d2200741e687e5160603f4b608b051ca62fcc51d90b9233a089c13e94c294771f0427a86251bf20d6c15682d103a6292c6518d871502297451d8a7707e250c26c3cca314b6147c47888cd221d2c1616280370076009c40b86d70d2200744c287672172311411382d1033a328c52d8a4b0a3e265445f8bc896072c142d494c323e22c0a582c2c50dae205c4c287c3054a31143128b0506bd311601b803b054a42e41b1835b2ab2089a314c0270cd6205c36b86910c520b9419787ef188a0ebcb6a8de9038206dc4bdd4c312f5311601c81030b52530c31282c71f5518a6013866b102e1b5c348801d0c520ebc01e850f1b3a16fca6182c71cd209cc13e8bf3044e4a2c1ad46298cd61b5c01388170072040c314814b188a1e2c6c38da90c761ee43e08279298536a631296a29b0f1b5c59a4c8784e62fcc1b04c45804e19ac622872926bd3116013866b102e1b5c3f28c45058e4d7a622c0270206205c3e186250b512f7652d8a4b141e230614889dc8c53040c40b86d70d225b54059815b0fca18a4b5143cd804e19ac40b86c91182178c2f383cd190e00f46d88c4522920a741518bdd0f761cc49924c459b0e03f408f8735298e00bc2898c4517b9361e1728b9f06c6481c14c8bdc99c30a743e04c87804e36b4335490580163c621e6c0271182179c2f1866b0d92205c348801d079a00f41628bdd190e16fc07e890506ca2b6c17687e5011e187c09849058cd6009c46085e70bc6205c3648691003a0f3401e89050b961ff45268a5d19c228423fec3910ff9241639286572225230633586c9004e205c6c389050076143c1d796d51b9636b46ce85bd0b7e530c6d488c09b97143c36488170d2236742df94c30e6a0b1c7344d9d8c763176b6085a8920b009c3358d8718ba36746d68dcb007a24142de85bf298635646d44905902e2ba46eb8905037e071c4bd4df995d2091c11e897a9baf481c1bc85132361372e6d68db18d92205c4604dad8d92205c2c787e49b3b009c36488170d22007401e82c517ba321c2df9174990f0b143648735005e26140e190b9044d317640b8c070e4a54c4b828c5d081a144c31a858f190d361e3648027102e00e401b87e51b0e458c3c585bf0c4a1cd43dc4d87980e0834327953118ba52aa605ca5b149629fc51c8a871d1a00f44fb89dd0a3e108432582830022334486a8d8712da13442ec890d15dd19ae01387d118160e261c4866a99e7436c3844c0b804e180c60580271b5a530c67985bf0b3e3674386c657048a436c3864dad9b5a009c3018c0a9b5b36746018cf715c20bb4b8c4ad599ce2b543414981a4862ba4b3089810b5536a60e38d349b3b296c53f8a95147236745434cf3804e180c6058cf32c4136762108dfe99e7009c32b8cf30b7e530c86d95632a7a515425095429aa345ec1dd4cf3a4862ba43a74ce78d0e09f43414c0b9816292a634c1032d45302e6348a7e8c9f083408196d516c20032106c03700725d4203bc3331265009e013804d0bea09c403b857929d2159421a8431241e2044583803d074a2264b6a800d28aa52d465180b104b629fc3278a8c80ef009c02685f500ee204493191050fc901de1068027009a17d41388077156629d46518a4b14fe29a45468a391c022a1a03bc027009a17d41388b07041a00f41d288991c1252d439e8cf314d201dc5254b0780722bac1d3975729752b6601c95f0841b009c02685f504e25154aff8eb71816339c56c8d5104192b66013804d0bea09c4aff8eb719ce4c7c1288ad926fe2c1c6bfce75134d3546601917d06aa2e4a673c5f5074a2264b6a931f26fe2b62605c027009a17d413894550da204d451a801d1816339c01d81f505961f8483184eb09de3492673c5f5007a0e94704880b21720a7c9164c0ba8aa)) (q (ReplayFast.packedGroup 6 0x1cf4a5e8779296a2c0a3c0c0270332179413883491026201ca5e84eb0c9b16bc082835526fe1f3a1c4c6db0666477a17fc8170dae1a4212dc4e708f907c601685bd2789066601380930bc209c42ba856525fa07c40cc82e50f9e0f6c12d8435174657b43e78c0300ae4dfa12dc0270bc209c417292fd0aea34a491185bd0b7e530c2d79207020a44740dd800c83e317842ba856525fa205c9b587e50fd234a491186c90dae530c2d782ff146a034431e850f0f5a1edc91d96c70f9d066601380930bc209c42ba856525fa07c45258a0f071210d4218864d0f0232b400682eb0f9e06640ca943d0e1a0e0c058825b0c651c36175923506b60d8c13b96ac8c9b025467b800d0dfe5ba4176810501564c4c169838315b60c941b288cd177246ac4ee43898126009c2f0827125fa105c0f8864d296a292c54a8e8d0711193601380930bc209c497e92230b5e04142ba8d2929860bfc0f88a4b082e33dc0068b6d159a1c3c388873d071328e453f92fb14e907c62f092fd0aea51540f889f308625a7458841f1a8aa178497e85751a52488c2df94c30e1a16bc082800d26fe0f4c67386d10f35024e01387d10712009c0f8858b01261b5459a4351a29233841d74093812619343c583510f35130e13989a686a3009c3df83510986481c39d80292e4a361a261c5bd09325a049149149075e2c64151800d0cc61c3a1a8c2e506a21994331800d020a130c2f185e7007a4524151896915b51efe32b889706a21cb4a61932504961bf4b4083ae8f171934af6864d01261e2c3cdca7f152a2a344fb8a872d523484a75478b912e5b320a9ca9514ea2a344fb8153150d1936049802703e2162c5d14351a96654f41d794c30bce4f12049c1f1004e024c1c1864d06a218ca326c0930706009c30183cc8c6729fc54a8a0f13ee533416981dd194118a699a8ada879b296c54a8a0f13ba18a4938837306e223345b2864d13250d462c58019066655b41d7803b06a107ce53f8a75151a283c7cb89f68127024c5258a9514b6147c0f98ca3141e547cb5441f3879a292c54a8a5b0a3e07cc2e58c17137a24dc67889dc83e70f34b6a81f30496296c31483651c260d6c00682d1248616c44ee89931ac649121e6c1f3006e00ec04981f1004e57b41a8c58b0db600643488333242218cc90b41f3812607c40f986db2bd907ce01381f103e6162c1a887810f8600f42f1850b2daa0f3400682eb0f160d741ad96c10482530c31b478b86ca2a54314c39117b90f36285842f21e6564a1a8c02703e618a401e85e3093e5b541a8800d1c262d843c590a886a3127c01385e303e2024c21786632486265c2d894c307c2558c3888a7f14ea264c321895e83e7024c0f895ed004e1b6c00c869124d2574ca5c4093804e07c42c586cf06a2024c00d8f0703e600ec908862b0c422ba43cd41f381260d4401381f10d9e1efc0f9883b007a178cb6a83cc8f7f1efc013409386a2009c0f886cf150200dc05a8ae10ffa0bb4082805d01262b6a3fed37f006e00ec3fe800d03ce06e4a5f47fd87fa339ca6195c50b961ff454a4ae184962c2c5708beb959e0032570c65709420ff4b15971315c12c2e17593011d912a060f8802706a21b3c3df883b007a178cb6a937f13022c2c0dc868f15021a1c71684072d1600ba585cddf13012a063478bf29303555431c483b8d9e1f0e2c585e702065b54059815b0fca18bcb5147bf8c5200f4335c5e30f7d18a62f3864e86a3009c0f886cf0c5219ac3e1803b10761e6c00482ed020a2b6c8608363070200aca6184a306a11e6e9bf8a8105d6091c1ad83630f3603f45f98684907700ec32b824b10760aa44c08a81159f0bb45f549819302384a540d5551e3120ee125865717d20bb441d498185d61e6ca5f483b8496195c764870f2a0e3c623e1c1f30d9e19ac01e85e32daa0f343dfc49f130216fc38694c2879b4dfc3e1883b079a0ff420386810f7e00321e6c6871e3225541e6483b8d061a141fe8955266e0d6a3e1c7c30d0e1a0c34783588f870ff42039337001a1e6c34287bfad161cda3cdc95527491d963a28ca08cd7179c08196d518d24dfca61947f19cd18a636780270b16006434883330c5200dc90b86232daa02dca4e4629859607d40dc8e2d238608b20f8c0270fa207c41c4435186a216b21fcd5c114dd0f36175835a83e319ac0138817079a1d941fc82e503e21d9c15282ab19460d6c90385130b7a31142e587c283e3009c3358817079a18a41fc876503e20a74151879b0f7e20ec28987ad240e4c94ad8819d1946292c53f8a9513ee07745f8483b8cd6009c3b283f9079a18a440b81f105460a743cd87bf27e21c4441d49858b1e5b0241dca951d1a2c0a3dfcd1506fe2fdc33192070f47269c006479b9c861eec9039325134e00a46c341f18076112401387bf240e144c0f885cb0f461e6c65187c394b6292c53f8a9514723a3478047a3804e1efc9038513102e3ba43d147bf85ca2e7c1ad80fd020a5b5c88e47a3a79a00ec2248037004e205c3c686030f821ee414c87a318151e6e1258bf70f4620eca8481050f351e8e3938e53082a03f4a14879a83e3205c62294c3047a0b0c3df82ad23e238b40f8479b9d92265c006478b81fa2fca3b2c629079a19ac01388172ba61d941fc82e5130a1e8c3c583af2daa31142de85bf240e2b3c69a478b8f36) (ReplayFast.packedGroup 6 0x744006417981be0244330865f007200ec00683af2da902460bc80df012207c435e88170ed6143c3c087c10f7209e4a61863b0c6a26142d549d794a249c44e9496993ae29d20f8c7fd03e111ee22092fc83e3037c048817908f607c435b873301b22764a3241f182f2037c0488db3007600e431e87810b4e16bc0828e3303e207bc30180b712d118962c58485041e1faa23dc49f0eea11ea048c17901be024435e8a810c4a002c6308ad9807a28ee0818e488c4b05e406f80910d7a2a040e8800d147609c4312824f07b22b62312c8170d7a0b0c3128c5295b3037c04886bd02f22a040e881f11b66180c35586af0eda1f3c94882ff0799189631287e495031d84a6a869f848a1ca438440918ffa02420f8d3f925f9024606f81f1012219fe35b86c5069f19fc54a409183e205e406f82a91b6607449fc800d04e20f4c1ec85bf2986093c2d780910d3e339c0bc873301be1ab414f94c3047a36cc301834f05020734a1c896992d20f3654a8391079925a61999426869f00dc1a7469f847a00dc6d9829b03d63c6439981cd05020d3e1a787ce8cff0e440a941f18ffa037c34f86b702f207c4a6a867f12d22ba4b92803d23e246824b4c96912bf00342508e788d3f05e406f81f129aa19fc5f896d51502003439684a1007a1ddc73c467f841a5a820bcc0df02f2198432e909b020a2ba40e885af1d6e00ec248895e83a3041433f8ae882f3037c0e886bd02f21a7c630946701be074435e869f05d62b640bc4c0b8846208a5eece750b51251e0158e728f7f1efc52f469f81be074435e869f0ed61e0435585af087a566234fc1d102f2037c35e8bf102aa040c5ee83831b661a7caad85af0b520b4417685b1001a0f6435593530d5e2dfc39e8a4b18162a543fb8a5b128e26f428f962d10c1302e35e8c510d0608243ce87e697bb037c35e96ef01be2f745f84bf79d6e257e2e48251025e269a3fec2eb1602037a0e8c17928d2037c0e8865d0ffa257c082867fa84a35620e8c0df17ee1adc362867f18160bac00580df1b661a7cb4681d1005a3adc66f4c0b81be2fdc35b86c50cfe0bac06f8db30d3e00f4b468d4f23412fde0bc867f05d6037c56ccbf10d3f36ccaf8467f82f253bc06f817915b22fdc55485af0b5212ec25183d90d3e19fa5fbc0df0d6e05e45fb810506ae0034921970115992fde06f86b702f216bc2d484bb09425c042e494b3025a4c4c0064ad982f2037c5f88bdd0552040c6d98ad90b5e0f6499b4bdd82062f725f8c7b7178e2c743564bdd9b6616a42d78e75097612842e4800d025a0bb45b6cadb26252aa615587868d3f0a9c359417981be1a7c35e96d502f2426c61f968f155105e634f96d501be1af484d81790ed61aac21e9664961751e45348a5b22be15520bcd6d501be1af4554800b05d6318401e810321820d741b1818b03221abc2218179160704bc2d4417987022c0c19880b3816605e40ad4b039c4637a2554d6d501be1af4581800d04e22aa41ec824f0b5e1db407e86ad0b920a6c26484c10f7909c62d385a9020609c43db4b03adaa2a04729800d01fa2de2554ceb701be1af435786ab0eda42e412881031b6652b24ecc43d15511ff684d80de8d3f037c34f87fd13b25b54b8092d921362c2c7338b029617037c3fe96d521361a7c96c89d92e022a04581d2ab1d6e00349fc83df097617248e783b104a1276657485a921361f3c17593f92a651ff606f87fd0cbe1984aa149479482294452f9461140a113c4a347fd8ffa037cb6a89d9087a5a4a570d3371601276634f803b0072519487992d907bd1ff606f96d521361a7c06f87fd2e022b843618a8113b12b8634f87fd2e020c9c06f8a818c9e26068d0803c8ffb037c4c087fd0d862766154843328c90aa635786ab05521e1a3fec7fd2536110a3fec69f1302207406f94652b8a1f3c2d4802905a20b948728103287238cc01e89cb003e4d4c3fe92a31cd9272e36281eb0d5d2606b6a80df0c9e490c0068ec912d31ddc01e495f81be2ba484d489788664d4a41dc6ad03da0644b5247fd8ffa0fe441d8a470e82293241dc83b1ff229aa41dc9cb0e8227623fecd7507f21ff45328a4f140627aca708a5e8ffb0fe44e589d920e6147c60c87fd20e226f23dfca5114ee173c3df47fd94a229dca308d6513a51f0e3f5846b04551efe6098ccc8f6f1abc85c86aa8f17110c58a800c8d3f037c32a86b70d3e51543e782ed001a4fe435786ab1a4a4d4c0f584eb09421e1a34fc0df0d6e195440e96d50fce1e2c01c803b0c7a1e043db84371ed2260460d8b1503121dd434f83348f6f037c35b87e7168a16542d383312e8a39d490f478b81be1adc40e87e72daa19540cc8f690f1636cc19a478b903a037cb6a81990d6e195471b878b1d6e39d43db931f0d0a1a0c0dc95548f6f5b54709800d0f5b10cc1fe89968f175b5406f86b70caa16a4081803d03d651542d386af04e30f64006419981be1adc3f38b450caa165419897450332002c78c87cf080209c20ccc6550886066458f478189d6139c355463d8d5a13bc3574271881a53ec9a94199ae161aba06fc199004e17941388349074e204c4038b1d0f02162c3f287e90d9e1b54a5e850b0ef218d431e87330b7e03640b980df08fd1e0601381990bca09c44098349074e0e94a76802703321794138878110260d247bd85e5100e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29845298c4714392faeb9d8a7e927319e406c42ab8b761e242f292a683e707cc403880920c60e94155858921f23094abc42ab85561f3c49c85850fca1fa46ac86db06060cd2155c5cb074a0aac9bf8733127216143f287e91ab21b6c737833506160c34ad8938885570aac3e780551ab216146c242ab9a222d046c241f38e7a0aac40585f517d616246ac808500f61fa406d8c250fca43e46b187cf1aca3da4a5a81f29acb112437096870a86167c777800d05d655e26b1d23926fe1ccc37080d9238e11fc016851a9ab31f942a48d591a892fae15282ab1aca2fac3e78d630b0a2d043f287e90e6603649ff83030a9130468ec835e97d70aac1528d65101617d45f58c111ac70aac6b14beba472006c9bf87331272161429480d908fe2fac2a14d65901617d42e58acf1aca35c4abc8d85182316146084d75acaa152a6b2cd111682358e40585f5127135663f296870a91353e2fc8bcc96831b3c5a04d458e6603625c8c5f9172134d621081dd013e44b46574d25879a1e042d748df8eee237a690c4430f6d103658f8f19039200b420646258c7a10dc28586249a2b1e041ec87b68333037c0cc80d89a0f12849734cd38fce18743f54bdd8eee1c3a5d5c5af0b4e048c9cd47fd81be0d443fe85fb074e387c1a4968f12f7040c1d385fb006e06cc17285a917ba3adc77b47fd86a21ff440896b129d91ff61a880df12f61ff42e585f50bf22eac36286b70d86337c669800905da041401e8c7915b60e9444c93ad0fbe254418a807929a1338653a89f7147247545344cdf801600f4221877f1d79334e1a887fd0bea02dc06f8bab0d861b1400f86b70bf200f41d2800d275a197c3ee87df1b6652745824c458e26415c85a8db697570d443fe85f90bea172c4bd80df1076311400482ed020a00f456d877f074a22641b28acf05320a844a886b1082e110c3e18bab193b0cc44cf4bab951a296c4fb8a6913ba0af464e8bab1d851f0e19787c290771984175803d297a1dfc41d4ccd83d63c62622c97b06a21ff42fa8cdf016e17e406f803d0efe0e940068e931012197c1ec86ad0d2236cc0f5801f19a633346224cd3a95a16b2666c0fd1c66333486f8cd299bf0d443fe85f901be00f45fbc77f001a10cc74947fd92f6037c5fb87fd2d1e037c35b897b17ee4e044bd8bf701be0d446098cdf007932de3228cb699bf037c00692d913b12fde06f83511826001c0828ae9007a16bc24f849117ed304e1d293328ffb1ff4609447193ee11c451c4cd38fc2038a666c0fd1c6605d40724c458b2a369a609c35101be426c5f24beb8982146a5f2c00d153e2fc4999803c953f1df421e86aa92f70d4406f88130bca0d245e6948086a3037c04881790cbe198432e8351020605643df4835a3e21ef21a8c351106a037c35e81790cba198432f87cd0122426c0828a8100761db474f8adb12a22a7c3588bc712f52a7e2af855d00ba0c2c3f54951928e39d4b24435181be024441a86bd0c36205c2f1835112a200f4567829918a5254606f909b02f120d606f88350d8a037c0bc86550cba0d3a41ac091106a254427686010aba2a7a554c7132161254606f81790cba198432f87cd0122254401d800d020a2a061d781b2906b037c0bc865d0cc2197c04885e10bc620d4221895192a22f1c55486b092a3254401e86b1001a25ee1508ace92a358041528bea906b037c04881790c36185c2f1865d0cc2197c3e6858b0fd6003401e810524522b6c7a484a3090e47f44a347bf806e2a0233fcc61007913c6262841482f3024406f81790d7a0f34278800b05d6318401e85e70206056472a8b611b6639d44a38cd289e3037c04881790d7a172c6d984f10ec21ab40e98a950cfe305a278c0df02f236cc04884f1006e179c0818c13001a1efc1ec8af91d6e39d412891088f7f037c04881790d7a36cc2e586ab0d5e1cf40e98a950fea19fe4de88cf0c6b4a4c50744f18d7a0f345f884f1001a00f43488ace89e31af41e68009007a1efc3b68985102e25ea1e6c4ed09e21aaa0ccc4c71a0d05e606f968f01be36cc0bc809103321adc33f83cd0c6a00f40818c13001a128457c97010e0e036435389968cff037c0cc86b702f202441e694870c6b46843bb824b0e1e16942508be50c510f3606f867f033305e404880df079a207431a87cf05da00343df85f7033210cc1fe899705511efe30093f90f6d18d61e681790122037c31a87bf0c021edc5f896e927f11efe31a83cd1b6602440818159182600342508af92e0239d4383835d0e7a037c40e87e50fce128457c85b10bee172c5258835082e10cc2ca833312a2147c2aa87bf126a24dc5b289bd0a661fd49cc483581be20d49a94c1382ae0564b8f48358bee12844cb8af90b62131452584151a8a29a441a8a0e8c6b0f340bc809101be0aa431a80371d3e1a445f88acf27f118d606f8179012200f40818159152a18d4540d337036706cc1b14635886651f21e6c0df1b6605e404886030bc2179c3db8bf1290e2a043488635159e00341e98f19079a163c03b4a818eee092c3878acf2e3118d631a834e930b0a7c14d86ac8c37186c31087e48d230a8415286ac8c6b02442f086031b6618d434883cc8c6b1784301861d0fd60ccc1e646178c2e18643f241798122037c01d969109da13c435586c5251d024606f80910cba198432f817903e3) (q (ReplayFast.packedGroup 6 0x1df4ba34c55807a1dfc9998807054e1f743588bf11803197c22149b390223b8a238c075133217e42fd8be50b964614a6842ab82d23b1a138c2ef001a197c3e741cd80ea5a3c0e686550d6e02f43e78db319ce1f9c2c482ed1e324e247f087ff281248ac2fd81eb0079073613885f90bf60aac4cc8271180201d42fc85fb17ca5a3c8c281cd1b6626cc9c041cd9d6217ec2fc81cd05da041401e805d15b60e9403f90c10701073603a968f039a17ec9bc877f074a4eb400687dd0cbe34547498691130a105c2388fef0a9511c6399938905020d942384c018fd2150c401916f05da0b949ff4be58d8a45043f387ff007a07ac03289f38d62197c902427180ea09c4453c769161d09c64cc801d13e609c403a8c0100ea5a3c7f08c1d114d26668c280750b1226648a08e890bf6007c86f9216914f1ccc0e688a7270255d2165cd4f2e5109c603a8c13230a1b143f38811059607a460e800d17ca197c54f85c304e1307600482ed020a559c05a8ae90a7a01725f2c00d0cbe2f94059c3a7020602ca4f9c999230a01d4821914113e630066d989b3213527ce9ff96d507062a3453489f7150e29d44ee8a0f277251646b54999a30a01d42c4886b2086450400f88332ada229e407873d12d120ce46d92168f4327dc53a8a25259e283a0f9d0cb0a5104662a18549136a01ec331800c80eb07cc408881300ea29a445081190bea15bc84f841710662c443d289f30f4120ce5468a7f150e1cfc51c8a350a02352468f898d0f263cdca5a807713ed04660f980751142204440981190b0a20cc2c28a5b151a29fc543873f0c9652d46568a750f4208643d28a0f27fe27741f094b71b9225644b08425084e2cb4560887b24be32449e9806115e5228644c81f599ee22840fa411983e6204c5348811151a28e42808a7f14b61084ac188a7150e25b44b78d1f296a1c5438b864b0e7e21ec4a988d5131a266486a8f37141e45444fb8c910c2a44fc54c93d30232211a5c8c3d32b7120ce3678409267620cc2fc937f020a16bc96d825a9533162403b499980ea5154172886b0f9e1964497937f016a30024a1c5f90ef2127c7da85af0cc656620fac1f5007a198c2fc87791f69236e0ba81252709228601c975483eb2264497800d007a04145c8407583e6204403a804f03ea162443587eb066655e20fac075009e07cc408881303ea15bc593909f2dce025420b8b110582289453f8a8d14d2277453a82db070a05ac19288d1119e25ac4748bd3277231fc1df81d313ee283c15787c28583195c99d41f580ea013c0f988111026289453f8a8d14d2277452d838502d632cc04f8b3b11a6233c46d887b11d229d406288a1001e27dc16081f48893195c6b88e9b293e11244cc800c83eb203c027832f128600dca5d82cb1d3a07d24a1c80f009e250c8be84eb0b5e335c9734943807a42e462a42c1809e0cbc109803702a20b2cb3d8e9103e9084ea4f83a9178e496a03ac1f31022204c2fa85f90bf6200c3ff807510d616242e58a0f14fe2a345348a5b007a33bc19980770f4a1fac53a8a390a021084b9f8a871352582c2e1938921be0b041099216858308fc16082ac90ff01ec2a4486b8b12484c04383312e1e16241988a9901b21faa03ac1f31026172c2fa852b144a29a44ee8a5b070a05ac6598b3b1a26311c46982f10a4e254c3078fe9203216e403a886b128520ce2c2900708124cec2e092390a3611f223fca25070a2cea10cc585174507ce10c81f311325c8ca9d957b100d086610c8d59106621fc23f880b009e0e0c3f28581167511fe0f985f90bf611fc10c8d590706179443f88331677289453489dd141e2cec52d4beb944a29a44ee8c4714b521fe419821903e638dc1978ceb0fd2380c02785f90bf6112443f847fac6e202210cc1f304325c8c44c8beb03e6086499c847f100d2fae8be803c88ff1de4a5e4219843216042f292d4843311fc10c957888ff20cc0f9964b08fe2fac8fe8edf003520ce79585f527ce201a23fc1f31d3a0864a4f8beb0b0a1f9402785fb100a0ea4151847f0a86151c741950288ff4e242e0859f136a146c38587cd247211fc8f8827d10652faea4f81f31d3a11245f58657133255f25f5c21903e61b843f2887f100e4edc3bd95b907524ba4972957302a214f4ad1487f9d3a17ec40283a9054621fc46390330cf21c2a463c9972462003243fd3890b3e26d429e870b0f9a09f496f421983e64c649de8763183a17ec2f282190dae21fc6f3421983e630742fd931904320aaeb58803c843307cc60e85e5277a08643b188091b0a4c6415582a3053a5c2439493890cf2150c2a5805f0b1234446b1864317d519e681986790e1d07ce0f98039007617e498c880b100e2c74275959d0b4e16bc9c485bb1aca1934a5a87a112fe231c6acc58921f1231e7f38d590b0a29a44638a5a92ff0cbc4bf4d6583e617e498c96e283e707cc6b28785100e20242fd94bd075135960f997291b0a35942c48dbb0d92328c87c93bd17d536169318f2a9acb07ccb948d649a6b34d43e490d29acb07cc1558d65061e36146c1c3a9100a05442d792891c9135960f982ab1aca1b243f383351b0636169bb880a9b070ea44028d829acb4ef4b7042ab961e20242fd83a883e70aac0f993bd1bba1dc488d9063053a379c36486d72dc1358e52f89d31436311c5284d1193aa) (ReplayFast.packedGroup 6 0x266256cc7cf05ca0bb403a95390b52152c2a180fd06aa022c4058583103d165e1658d45059601d437380db18262b642dd8b770b4e2ba408190f32132165c66f81e90efa44da56cc07501b6304c6c08dc50efa2b626d8cdc51b4f1df401e4d8181b6304c03a865f13b2266241dc3a50987207c9d642cb85963134819883b0bf217ec261867f29f61da43db8e93244a00340829348989b195420194552d4120ee60995b92066369a261c2cb0bf217ec7a4883b29f61edc32f86551b025a62165c2cb182631343b4880f074e00f454f84c31b5b169c5748d9c898700f49c4968f001a04142d784df09ce1ac40f782c70f7a09fc2614a9f8cbe2a7a626c2cb189a304c2dd8b770b4e2ba40818d9d007936a632a94550d06339c3e7931f2b8a5a6a6cec7810cc248aa626c2cb134301d46e2877d1826266640f9728859701d42fc85fb0bca20ec0f880db0ed2266401e880305961ffa41ac5170f791ffea29854b0a86017c2cd807b001a197c3e7897905a21f8e5488a750faa26945dc8a0f0d4a0bea165d3890b82168411e82c30a2e20d41af41f18bca17ec2fc80750caa339c34387b729a607249bc8b1b039b07aca0440db80ea17e42fd85e5103e1f8a03ac075039a036c2fa8da481b707342c280750d861f9440981f101b619743b98add0d561ab421984370326003402a8d7100b215242a38465136a387c1c18bc70296039459d40db83e201d41658cef0596073403a85850d861f949de81f11026268406d83fb1c82392418087ff020200f446d877f26660e0c5e386b108ca03945468b9104322fae5348a5b13ee289462689dc97230e0c59d47ff8b0a1b0c4d080db1c820fec724830113722e4497386611602064c0a382e70d5e1194072847e8597073403a85850d861f949de81f1102626842fc85fb0ffe036c1fd82cb001a198458081930d590b2e2c286c31342036c72085470b42236c2c294070d86268416587cd00ba3ac464e87a5151a28941c287a0859700f43e787b70d5a35c402c846503d6471419a40db8b0a150c2a485c100be146c24380db17d507c60e6858500ea1b0c3f28813277a2684b4782cb03e2304c6ce80390efa10dc9c68c1b1d2607bc3e69549001a1e941078105016a120c2a0805c9b3b07445c8d5510a861704006851b0cf310cc23e41f1859601d4b4781cd0b0a1b0c3f285f90bf6200c01e8bf705da04148b794230a85073603a81cd0bea2c9c84f8441087e483c40881f1060219743b98add1c3e479c1c183ad178e2fc403286b70f422a32180d35b0946392401592e283e301d42fa909f087e1104b4782cb03e1073603a81cd0cba1dcc16589f30bf217ec180803d29f60ec477886790e1127ce3b9865d1c3e33bc9db84431f4a1aac93d82a729e10c060e682cb00ea2b743b9865d0bf217ec4da8cdf0a96572c02a9718859701d4104cadd19ee22641768943001a4de4ba841cd80ea073416586550d6e1f3c1048301080625346778e4929f6348402d86af006e1e2c948494d8bf217ec690430199ce1a1c9c48301031a152c435c05505dd082603a86550f9e1adcb478db305da00342018ce70d0e1a0c78c938904122a642a591530d1e022a165c07513e621ac4f982cb039a01d46a2894d172256e4004800b0cbe1f3c9a9832f05dd25360e682cb1a8a27cc81980750bf217eca7d8d812c161f8401e877f129927ce03a89f322ce0b2c81980751a8a367460995b91b4f197c54f824e9b3b0b2c6a280752d1e40cc2fc85fb29f6360491493810f6d36062e092250e6603643db49f380ea07343f08d4f2e461f8eb238998859701d416587e310d7204435e8769129a36ea3f1c2cb039a01d43f185430a921ccc9c489f310d60ccc03d837b04e22c040cb818d05020b3401d803719bd27ce3f185490596073403a89f319de36049ff8fe7001239226c0c30317cb02043e78b01270127ce3f18789039a01d42e585f90bf65344362832f0fca4ffc3ff8009007a110c8ad47e385961e240e680750b121f843f194b5151a36044a6cd4f100e20242fd83a9054e27cc5f842cb80ea0b2c40893190ed24c5a165c789039a253416594b517ca21ac1998a8d14d228e44fb8a8714ea283c35285011b6e19141698d3f13152f963c4894d0596152402f81cd00ea2f9419793ff2daa0e0c52d89dd141e49c465293d29ab305a41dd4be5ad1e0cd46d9808127010b2e03a8c13039a1f84165494d80ea1e240e68be50a8635644358333129a4ce4b02494d8b62172c401916f05a229a45468a39150e29d450786a51a56191469f894c9ab3150c2d093890a9201d46ac86c5065e1f949ff88032325356619a830306ee315656d937897cb17ec2fc80750fc257844cccddb007911c617293ef06ee09bc1b041cd80ea073423886550d6e02f420187cf0a76508c02d800d032618f4a7d86ae88e3073403a89b3230a40cc23885890a762be42d385f913662f942e594d088e335143f541cd80ea26cc0e684710caa1adc67386832712152c39b84bd2b9511c60e68075136646144cc847119de3564362914118aa52d45468d871b031cf45348a5b147228944ee8501196636043c94d87901e054472485af1b0b0f647494d65806e203c0a88e490b5e002c32f83d929e135660e68075136626648c28a8d14d2296c4fb8a2513ba0e14626cc4d2771315603a8c5519df))) (q (q (ReplayFast.packedGroup 6 0x351402d821b27f257224ccc1f11331038e06d85f501c61da47048aeb006e362c3608dd695d7036c2fa8aeb01c61da47048e292a8e17049c481f100ea38dc01e8bc70a2e38b4719829d0cbe426c3de8e4900a609f413f91551a8659447084e378bea33ba719c5c11c5a197c35184a326b938b67048bc70b8617d4359843f2cb23922714c0e315d6036c3b48e090bea169c81992e495d7038c06d87691c120e0c03a85f518262bac01e84410ad2158404a8571213a4d5c2d4967b0b8211c454887d513462b046478a0e9c2729d4507910b13ed380e0808e489637036c0f8820881c7036c0f880e2841317d454e41f18bea56fc5bb948d029e110421f8b1b060252f470440e380ea036c2fa94b51c06371206dc20901b616ec2f28b77156a490c70f815108862f1c7d240db84121dcc32e80e303e2036c2e186dd12be1b8ca7d8e1281b7082406d81f11c3e4edc3b9865d156a4b942218e138cfa1aaa0f8c20915ba1dcc32e85f90bf626d40f88e8b0886585433e80550a95038e10487730cba036c0718e1f100e4edc4af904f08863e943558bc7054e1b043d581510e1259ec12181ee92bf1dcc54e40e384121dcc32e80db00ea17e42fd9379136a257c4bc8d7501c625326bac7730cba35d425084431f4a2f1c150919f0f561c226bac65d17ba3a64151919e92bf17e42fd8cdf041219743b989b526f2036c03a825308860024250900912bd094eb6187b68413036c12982091aea384c71485bb1c36169a709c7691c2538a66ba86550f9e082412980db00ea360470d85a70b5e170c9c4805b1b2e339c01c840329f60b2c94886ae9c3719543c089b90d061a3c56a4d7584a6036c03a8e1b0b76169c244903325ca202c40788151ae9388e4058769103d386e70d873d0ed201d4a5a8dfe9c37082412980db1c27362c6f4c80f19de37a432f8bf09c232a44702c6a916e137a640783a919de0a9c22186b09b1700e46c34a9d900e01d440f42cba1362a74006420984a6036c03a82cb0caa1ad435d87cf0cfa08242e185bb1b161df42dd93890f9e37a4388868929a606f4697805b05dd37a6548873d0b7637a26c5c0751b02203c6eb9291007a365c6c5940a84130b2c33e86550f9e1aec35a825301b601d42d385a900b64b9410d854b0a86203c07b873d1a8a003424a802f0412160c04581c70d121c4454887d31356263c2714d4580160634b1e84bd0d1119f633e80d88597094c06d807505961da48bb86c1100e1eac06c92e50b624e2412b8d450752375e01c81511c9216bc005865f07b244ea6a2c769100e20548bb83831a8a2a443e989a513462b0452d8a8714ea289432282db0aa20c92165c075059616eca5a8dd71c071cf46ffca911bd31f4c4d5898f151a29a46edccc31471375e03a8253059616ec6e24d818efe3712165c07504a6036c2d3848920660b2c6bac73d0ffe2694a4747ff92e62a34543920b14e90b2e972880e84a70b2c12986b503e1094e03a85e50bf617e42e5803d04a616c49c482571a89094e16585fb0bf21da4129803d00ea17946008cdf01b6038c22186b105361ffc20791cb097e1ef2071c01f0012197c68a8e932b9616b41e98545020e50e4a2983370b360474071425380ea17942fc85fb0b96094c2d8938904ae00f46a2c283291e1ed64d68953147229a452d860f0c1a400c0b484fb1e051aa65dc94c514e9094e2fc85fb007a094c35491cb01b11aa62fc85fb19be094c00680750bca036c9198e6e84a701d42fd80db00121aa41298a908d530364a1190d7020d094e03a85e505961f4c4d18ac10cbe002436087690bf217ec66f80db28a6094c4048e95054e1acc1ec95cb0b5a1514083859b023a5572129c65f0ed217ec3da880304a61acc97781d323c5094e00483d90d5216b415681070052094a165c0750bca172c3f182ca98031dfc0f586ad18021ac20f8c5f90bf6337c32a81f108062532165c2cb00ea17942fc85fb1a8a197c22193790efe1ac45e38fc49a8b0b2c2fd85f901b625343db8d1507a65cb2165c0750b96179416587e38b622a443d9ca8d14d22f0c51c42cb85964de22cbc7131c890b2e2fc85fb19be179406d80750596197c32a89391cde48cc00642cb8efe17e42fd8cdf0bca036c03a85970f9e082422182cb2c29165e06d80750bf21b9c39995eb01b2110c1ec972c8597015402d8d7484130024201945305dd036e10480750596036c3b486b50d82165c6099177100e0e0c1d388150f5603643f193890b82095c5c68d450c8219843d985a3094600342668dcb1b022a426e5c08108e136063e989a3158226944ad8a6914b628e453a8a0f13ee4774352867122b232440ec83ef15a52dee53a8a0f0d4a2dea3d9c6a30f6651326a2c0db0ed2165c1659177074e304c360803d1a8a139cab04d4581b6165c165944f22ed2e3632f89d900791f8e2d385a915d203f41a6835721e600f400684e709224fdc017970b278d165e16580db0bf217ec66f85972712167c3f1803d15b30e948c9800c8fc71da432f933926f22e3411e82c30f560ab406c86a907bd165e2fd85f919be179416580db0b2e00f403a8ddd001a1eac17681052452036456d84a328a6251a2cbc0db0bca0b2c36086b500ea4ce45c687ab01b2514c32f87cf0a960b4402f87e281b701d406d8c130b2e1954a2a8ad90b7637143be899980ea) (ReplayFast.packedGroup 6 0x17d42e58a7f1472038c52d45df8e22144e53f87d3134a256c265d2e114e9095602385f90bca09543b180db00ea00c426585f50bf6514c1ac8cf88997170c9c485c10b3e394c28b84498e1609b43de425580ea2a442f285cb076617942fa807504aa514c26585f90bf601d42fa85e5103e00f402380db0ef63a0c4048449054640cc8e5870a899717ec2fc8359008d09562f285cb04aa132c1d9c5b10f6509562fa85e501b6011c1d98a7f1472172c1f082548997011c67c83b38bf617e41acc899007909563e989ab121626bc41e89a315824bbc0718a4f14ae285c50095250a022f841c283672ca5038e3e989a3181e26ac4b5890b084237cc80d8c7108ae411402580a50f8a134c873404781c6036c02385bb0b4e488ca4680751522038c02385bb0b4e036c12a94cb102a0ecc28789b906b239aa12ac0e3008e036c12a94ca88a70e3c579425596ee040c2dd85a7102a0ecc289850f094643cc1d28254876720545bb85bb291218ec2c196c0808f01d40238a9084230ea4af440478422036c07180472dea15c43da938904ae16c403a80690f1a29fc5348a39150e28944ee864b0fb605ac68789ab135a26bc4b5887b12a620f430a84d109f60ecc34b873d0ea638241c183bb077e0dac42588bb21022a921d9c41708a6385a034c81f2d95011e108804705ca1f3c3da85c1240e4e2407180db00ea132c01883b3244a503451a853d27de0c4c0e0833a808f1ed4108854f2712095c2d880e301b61fc402396f50ae229a451c8a0f144a27741b382d50fae05ac6878b37135a26bc0348953107a18545f084d109f649242ef43b3aa9e5154721800d0cb2100c673404781c61ed49c480db0422132c03a8a7f150e283c3ec89a51356268c5dc883912d62b043a78047033a29d46a381c30d4227dc1d990f4808f283c51c80db14fe1f644d18ac1135625ac4d28bb912b6192c2a782570a560b4c3a7819d05f6462c66c939311e2011c42d474f81b6283c03a80310e9e0e0c35091dd191e0b1c0e9809524b259423a7c0db14fe192c03a8e0910161cf43d486972936331420b81d313ee15a42b0965101aa0892265c075103e3714583880b258a2c74acb84eb0ad215c45cb426f858e0704116421181b609bc53f8a39150e192c52d8421144a29a43e989a5135625ac1088c0484df1ed42e093890b8601d4137853b0a82132c1729207298e11c49f78313074e50e40e08175003e3982265c7b504de01d49c480e301b61d3c0188d2f0706132c3eb954f0806268c6eb8ac11c65390e08281d11c7a16bc26f87bd04da09dc4d34e3394b6283c0069271191e0bb408289dd012a4aea697c0db00ea00c407196d50996553c2018c5b9bae00321acc73d18b61f5a137c0750f6a17049c485c301c6036c3a7803104de481c1ac954f29a61a2a1acc2e50fae328c4d5896b14fe296c51c8a75084232bc6f589f703a60b1caf281c1044e0cb400e426f81b601d401880e30996553c673868b0cb20d6413789a726f9316e4d5896b23a51ed607180db0b4e16a49118c5b0f6a038c2d38d2f1372527caf44e2d940e345c50e4e29aa22283a6ffca0f144a0e145d2cba52a2134be03a945319f21ed606d80751a5e00c407185a90b4e03f43da90332a725aac39a8dd78cb606f434247b580ea34bca2980e30b4e1ed42d4810301fa2ba406d80311bfe375c1c18355007a1244915802f0d420b1c0da854b0a861f3c7f3819501ba089a6ffc76f0079375e071880e9a5f036c07185a7244616a43a78c5bacf234a23dac7b501c6169c01d89b9006e086c4ccc771074a203a3dac03b01c6036c03a881f2c36201a3a7c0db299504860b191d081c701d454885e501c64e2412b85b10bea172c9bc82830f6a1f4a071c0751522038c06d807500621d3c2fa85e5133234bc72094230806102c2fd85f9007a17942fc85170bea172c6eb87350d0203ec0068c5b02420b9c18b4c5b8506316a6ebc7710f7a0b0c01780fb26fe3c440064c5b94fe29a452d8a39150e289450784210c961f5c4d289ab134626bc4b59045107a316c34d4d2f8a96150cae5859b010a01ec9bf8ad498b71d44844474f80ea2a4462d8f4924522664201874e98b7038c06d8075006217942fa899928aa152c2a1859b010a01ec39a96450d05315607e812b18a926662fa80db0b962662575c2c7045a09f43de4ab985d600f412394bd06b5266653f8a5b14722a1c53a87d3084237cc4d190451bd6303c3a896848d4f0cb49ba41f1a08a2ae2071c07501b617d4a2b40db81b617d40718e1f03e24edc3538aeb13321ad49a7853b1f612bae06d80e32cd61a9c32e904f102a17d470f81f1276e0e0c3b980752b722bac2e193890b82394c28b87091e5e52cc136800d007a1ef46b8814b0d820cdc9789106963729a45128fff141d2bae9728e1e8d4f036c07181f10bea1a9c4cc85bb12bd266670f865d156a16a497281510cfa2fc2353c0e301b617d470f81f1276e56e44af85bb2b7e2ddc2b5815518b507c63b9865d0bea304c7da955e81c7036c2fa80e30caa07c43b486b51c1230fc6c58bf083e3038c32a80db0bea2c6c3be877f13322bac9c481f11c36339c9ad853b0ac907c606d80e316361df43bf89990bea2bac03a81f127121cf432a867d0d4e4d742d18d2f038e1a243888dfe9a8b598c3c94aeb8caa1f3c2d385a92bb6)) (q (ReplayFast.packedGroup 6 0x59a402c7d7135a21ec4d28bb90da60894115819d001e0bec5008cb5138d059e35c8655264e33349d441618c1a183c0b381611d8d0fb603a8a90844701d454885fb0bf2088c01e43c7878e2c8c89742239286088a152d2071571088e15282230efe0a0c023873d0bea172c29595d70fa626944d589ad131e25ac4a983ed0b6229fcaf38305151a29a452d8a7513ba46dc30784271e3d0fb615285f5008e575c40642a584461dfc1528047100a1cf42fa844d0a560fb460883fb106a317e2d0938920762b62608cca3089a14ac41a859f0b424e24567916f20761f3400687d507be26ac20b896b0d2e29fa1f6c223054a1dfc02388050bea113429583ed159e20d21f6c94304461dfc02385f5089a14ac1f68834960f135489743ed84460a9402388050a86152c2c38fe71821088e4a1822307da16c42e58047108b575ca2e43ed844617e42fd85f50b96011c1f68007001200f456c844d0a5620d401f94b5089a14ac9778cdb0d8e07ac3568641160d0fb62fd85f9007a17d402383ed10892f5684d8c5e908b52d4226852b106a32e466d4835944a283c16a8bd4860f426c5d54305935625acad5429b874a3f12111c5fb0bf200f44228223128648c2111c83500ea52d42fa8047108a17ec14d83e107f63904a11800d0a8e47041738461062e2e5c93d819d036e33643eb94f714da088c528429ba96a1ccc2fa8047108a5bf441a85430a96017cae5848905361f4c4d289ad12e621ec5468a7f198e3e8214dc04700ea32e484d87cf1d020b9c182830705360a840068bf7050212549d54d0f87b23ab2255c4b10956183265cc6c703d62fdc33086ac98b72a1c3228a74960f1f4c4d6895328962c1c25884ab187b18345344bd599461f4c4d288f1150e2a345348a5b0f66149c27f8b06975710cc1ef4b978c821f3a4ebd6c513ad2c1e3e9944b134a23c41e483f511ee261e9a18a752802283a422c84512870f84a254845906a33e236fc6df23f120d62fd85f907da00f2406c54b00be1d7a3d9ca8d14fe29d439f85968ebf1f4c4d6875390f64f4a2a2c07b0b0e15121f6c3a500ea3f1212aca03140218444e342098d8e0892071c73f15a21e5412f931c81b7207c406404780ea2a4407180470412036c3b18815100d036e12a804701c608242dd924316ee036c1f6804f0ea64d7c080872d18b51d4e10480e307da2ddca6f90690b0647a45128a5b13ba1f4c4d18ac119650fb60718209008e16ec55a8b771132510a12ac047041216ec071924316ee036c68c825526be040400682430cca1f4c4d5896b07da0b9c0dd819b14fe074c51c8a5b17aa29d21f6c0e30412011c2dd8ab50b4e126428c8b7704aa051c31b8583248656e4817425581c608242dd82550f66011a104c0e3008e036c03a82090ec600c41f6875f0ea6195c3928f3f1166241c72b8ea12a7e59ea3afc03910b6170c9c485c11ca63cbc28b87bd04da09dc13a8acd2d2d1d4e1f682090ea6011c3b180e30f66170c9c48e53106a1c2e797803b093e2eac006870b1d6a02048df95d887db08243a980db00ea00c4023876301c621141f68e09276e250c222875f02aa2d2a4a1c763156a127c2e1938926ba394c27084488ebf011c07187631c121d7c01e485ba486169c2d4849901ee394caef48458cae1c9479f8f150d0a1c243de91bf058a255241ac2090ea6036c03a8031007a011c3b180e30ebe203a3d9d2432b72086a3afd3b7053a56e497285c30b82394c41a43ed80ea011c104875301b600c43b18a7f1472296c21087d3135625ac3af80370f66195c39283ed0d091ece10480db14fe01d40188a7517a6211401c804701c6036c53f87630f6607744fb48458412011c07187630f6b054440747b38b5e59ec7e78729058e1ef23afc075008e082406d8a7f0fa626b44a989a3158226ac4b5890b134a2ee43a98a2514d200c43b1875f14ea195c3928f3f1e2a1a14384803d27a225523afca3908421e3437487f11ada2f4c0e982950f6600f42668ab50ebe16c44c3900300691ece51c8a0f18f6067435282c5044e003c65c8fc926891d4e02380e30e9f1d8c3d494bd101d1d260e38f5a84ab2284023420984121d3c12a87d3135a254c02380e301b65bd42b889dd14d228e454685010e9200e43a985b11b111d260238075007a207c9644447813e425486443b38cae339a12ac075008e038c12a874f01b6013c1d9820914fe00f45348a3914b62a34099850108421f4c4d589ad121625ac22389531ae6116c39e87470e920f8442c885528a621142d893890dba185412b8a750c8613f4657884902ce004a3d4c779093e2c644a14753a48616a4222814f1695147691d8bef0d05111e4b58a691472296c5468421180a35b42808641187a29d21d9c0e3008e036c55a849f17561704223851d1cc909563a780e3008e036c03a881f04aa1de43a983b310164edc0aa844516fd0ece51c80db01c61d3c03a804704aa29fc3e989a3181e26ac4b5873d141e296c51282d5208e0e141d947538412011cabd82548e9f082402382550ef25d6a12ac0e31539082603a820901b6011c01b80e31132207c53f87d31356242c3bd880d070628e45128d7305b60f841d982548413011c3bd820887671f4c4d5890b13462b045348a5b1ae63f7c2e683e122d635841f28a7484ab0ecc10d40e380ea2a4412a83e101b6) (ReplayFast.packedGroup 6 0x250c55d807512be24bc9c48257007a04cc564873d16472a4457fc7d3134a26ac4d18bb9131e2b046078a7f088f4bbc5468a6914ea289452d89dd141e111c7a98c84959301d40b081191286035c55d895f0b82146c0279389008e5bfc225800d0dbe3cbc0da82790a16074c5488aab8fa6268c5608a5b13ba5afc507494381ae046449781f4819704640b0892f01ae257c2e09389008e01d42c38943009e0b0455d851b15564b5c0654abb8072127c9734aab809e146c23e8417089648e4250897d0e7a271e54889a18fa626ac4b5898794fe2f5c53a494383ea035a497c0d7106b01d43a4c77b1b89142e19c82248197013c02385870a9211f4243807b0196341c2b2844a82c3046406b804700ea2ad492185a70b52126496d81612dfa39dc91890150a9600bc02f846d28864b940068e1f0cca0b9c0dd8243009e112c7ad946f033612040e9820f240652a439e8d632bea05ca236c0371132041a0b0c2cd023317e42fd846d02c2170428d8119007a011caeb80d70b3e142c9c485f90bea1decb0b89b523e209f432e86632472350c41a450ba712170c32b86dd21b63d6c3bd974a8233058408c807508da17d406b93790ef62e447e2411981ae011c2c393790ef626d4332811882c311b42fa80d7008e142c0b096fd1cee48c42a595cb0942126496d8d0f005e1d2441ac5fb0bf2035c02380750dbe00f4006823f0cca0b9ca484833805600a473c873b0942584231cc6d3277505862fa846d0a96017c02385430b0e01d40b0450b81ae011c31c850b246255c2285d37908da17ec285463980121284183450b81ae1dcc32e804700ea150c2a58add02ce572c02a84a1001a32e40c98e8088db17ec2fc835901ad095602f816182c205ce5338a2314b2311c4ed41618fa626b443d95b51592095206bc04702c216ec2f2857f16ee41242d3873308da26e406c80390a16139c31b8485023a05cc06b906888db05841cccd37008d09c600c81ee82c301d40b08a90842f017c6234161808e0e64138821702c211b40238639009e3a6c4199389038e339c345865923e25a5a419c5a9043e086a31cc8350caa3a6c5d5957c89ff268c560951288db18e423685c1042e058454e873d29763c8c973848909fd11b603a821702c2086c972846c901b2a1c5468cc714fd18e603a81611b022a743be803d0e7a207c3eb880b134a054477a87fe88d31914377427180ea2a441388047073310244a1427180ea09c45484305974a283a138c161008e09c410e9389042e0f6c0278ce70cb6196400687cd00ea0c142d787b51c924b6c23e80392646161c29e8b4c860b00fc673864107b6014c2a485870ada371439e92ef0fae26944d589a311e225ac5608a7f141e28944ee8a5b060a1a649388525084e0e621edc6b90caa339a138c07515220f6c10b8161008e09c4027863925b6168c3da846908f91ed627383d91c9118e61388161008e16bc31c805308d2152231cc21702c216bc03a827107b64b9c57f846da976036a234c44d0a56161c234427182c211b42d7807507b6170431c82711c7a371231cc00b094658f4273927a84e3085c13844ff8ffe2dc2236c07502c2360423681011b6111b61ed8161042e01d457f93e087b70584166c21d008d087ea5d87b4843b5c74817421782c2085c10e92f709fe087c172938906ee088c422846d0079087e0b0821d042e011c20484ff25ee0b942d385a90a96040c10f802d06ee2114236907e843f2a5c25e8975037e47da10ec0751522085c0b08047043a0fec202821f27121504acd421f808e10141fd8075125e169a10ec21705ca011caeb873310664e242e08223043a0f6c0828dca843b0b941bb8845048206ec01e828124124fbc166821d0a7a087c95e43db842e0b94419938906ee211411185c100ea058440680472bae00f49918639001a0f6c3e98dc5135a139443d86df0382506c9f74845874a54aa419c07502c2085c17285a70b52040c419802d06ee2114879892fac7a3712422cdf922b920ce2d485a70a9601d454b8491297a4f82406c2e500ea304c3e786610cbe37144978da6842f01d410b8a908f47011c2b68587000e3072236c03b008e10249bf863919ce06f412082eb28d9085e0238161042e102423684ff2712011c2048a87151a29fc325873f0f46320c4fb47a383861b4c673868b0cb619648f882730f4513fe02384090d7236a210bc075042e2a42236c5a915d203f45554223874e040c86042179286085c1118047089a14ac234d4b5150e2a345348a75141e277453f873f0fae50b472291c91356268c4d681e309f213fc4b58c0f10f656ac1e283f511ee23f44c388550852149c03091ae844705844d0421782c226840238587151a29fc543873f296a085c27a8e44842f2aec65194b51c2629fc68595aa82c301d45488047044610242e5880d0b622114406938904ae16c42fd85f90b96085c01e82830fa626b44a98a8d14d205844ee421788d2011c11184090bea161ca03854900f64dfc99d86d3042d11a64069389008e088c20485fb0bf211b401e83a5047a2b3c9ff859f2712011c20483a526fe317c67384691ddd11b640682230bf617e401e80470812161c2a4807b0b3e17ec2fa8075074a4dfc62f933b1dde1b4c2368d411065203611185f5008e3ee42c38409101920d635c8e1a82cf1ae462893270312)))) (q (q (q (ReplayFast.packedGroup 6 0x27d20b9c0a90bf217ec075803d008e0464202942301f600bc161805b02e601d42048f490ee2582c5cb846f08ea3b143e0871104e6200c1568cd703d6384c54841f383e61ef208cc0eb0bea011c08c82e924620204aeb85a1044b3ac402e411981d604642d885cb008e01d44a194e2823317e407585fb007a05cc03a85f5008e03ac2a2854b00be04620b9c009020a48a417683a506ba251c25140eb8bf617e401e804702e610141fd80eb0bf617e42fa85cb015201d43b8800d05ce0a9472082250b62170c9c482c303ea03643de90df1d2a11cc8e294e2844b17e42fd8047080a0fec00682a51c820b9c03a94232dfa47041ac958882e703ac02395d700ea172c0b985b129c507ce27a948f135a254c61e417381d6152c02395d70bea01d406541198ebe05ca065c05f019503ae2fd85f9007a011c07583fb081201d405485f5001a04642e193890b42150412390df047a0ce411286a9119a26943eb8a2303e62962112c2c30db2079c0da8224848f0e9481d411981d6508c077804707f6003403a8119048e0d4e6ff8a90848f508c7f380a90ee2011c2fd85f9157203f45f983810586090e7628546823303aca11804707f600347a485870232582a11ec5871d2a072607391c500320cda08cc0470b0e02a43b885fb0bf217d403a83a5157203f41238bf30702437c38680d90586079c3de833708e6485a075c5fb0bf200f42fc80a9008e03ac365937f26762f7c34384e919ce161c39a93890a963f9c8ec85ad0946002c0e493890a9601d408c8cf91521046605482c51fce017c03a85f5008e0e9462a835f06720b441508805152103ae02380a901d6167c08c8075006217d49c485f9047a2a4408c82c30ee2381412183391556074c5c88160860f580c19b80e68487161c7ef801909063ab491c8dce8233426c08c423d815203ac9c482c30b3e1dc40238075074a08f48b78c5f055a1f3418383df03a6105c53a8a911bd629fa0f9ccb313b505861128c97055904665d58c4903da0032075c5f50a96017c02385430b0e035e03a80cb8ebe2a42054c0a90bca011c5bb857f0196014c83440cb81ae02a42f285bb248655c406b80a90bca2ddc02390490b762ad492180cb0afe04641f0803d001a4cb40a38e1f0c6e11cc05485e501ae16ec55a9759008e15fc5bb814706f618dc27a807520922a440a7935f0b4e126492191ef1fce03ac3ea8337134a26ac4ad898f14fe132c39e86fb07560abc3cb8a8c82330e6405440cb806e1dec236800d0cca20ca054c0d7008e01d40658409080a07cc08c816105d20204450824306a6111c08080a900ba02bc1424447807a54b43bc870b27110d4e06b81191069090e27f873a82c301d402380cb081204640b081f3080a0fec06b85130e7a0d4c00685df0cca0b9c12181bb2bed0d4e06581f302320d4c06b84470079144e08c8a9c86a7035c02383fb080a111c204803711321dec006835305ce1cec13f827d2b120c5c2a085a886b30c4c0db833a823307cc02380cb080a035c2fa85f90bf604641748081007a1dec1ac93971d6201742d280fb005e3b3c27fc27f04fa350a1acd3890b3e07d476741f38a260d6406b804700ea07cc991856d0aca02bc28d41f38dbe01d4065851302c20f84023840901ae0d644508a91009e10143d4873d0ef200f409981010bbe16a412b853b03e613fc00c8afe8f53144c54e46df80ea144c3a480d68a27035c2fc85fb007a22642fa847f00ea011c06b85f906b217ec01e877b11324e5c2d089b50f9a4aec548809525de207c40487d5070632a21acc0d702320d64223c7a915750d6603a80470196102408c816107f6035c1ac9759001a2a4428984470ada15846e284170e7a2682289c0d7008e032c1ac97590232058403a858725ae144a223c4050bbe095c099840907c21f4c4d289ab1346256c5dc898f1582303c53f84cb0e7a111a2efd6132cf5144e027840907c2161c0f98019152213fe53f8a750faa26944ad86432d69132e797871109950d6608c80470a260d642b680b10ac90d662898075008e032c204811902c20fec1f080d706b20034332803d27621dec384871109fe2a4228dc7490079144e02380cb080a52bc0178075081204640b083fb07c2035c0068665007a2a442ef95fc89ff1f4c4d289a312b62b0423192e114a627545038a1d013e5492231c9d7140905864af80d6823301d406b80cb07c2011c20483fb01b617ec2fc93790ef600341a987110a262a4206dc5fb0bf21dccb0a9379001a118c5ea40cb81ae011c03a81190196575c06d80810a9215b40b0828589fe523a0fad1f126f5058644c87a92625036e06580d7008e036ca52957081b7011c06595d701ae04640b0895f0b824e2403a80db009e2aec1d9851b03ea1cf436f847d0a7a0a1236fc417138d0a161d9899709021b7c00681c10cca0b9c1218315041e066a0fad3890b865bfc006844b0cca0b9c0dd824308fa2b5c63e40db9142035a065c11902c224bc06b895f2712011c06581f5009e0ecc06d93230ada0a142b240db81b601d406b811902c2257c02380cb128624bc0fa938904ae1cf43bc803d02662c8a06dc07501ae046402380cb128624bc0fa8a9115920e0c06d4ac9a5de1f4c4d18ac11fc6296a4a1c58710fd032e06b811902c2257c9c48943009e0ecc0b080d70232032c9ff80470ada) (ReplayFast.packedGroup 6 0x3ac040805d023202d2083c56d0ac2159422f95c681d703ac95d8095291e4bbc65440eb952202d43eb805d135a017c3a940d7819602a40598763113200dc02391eb248616a4a6f80d70436151c07580fb2ae1035e0598899006e032c2d494df008e0fb406b856d0a8d035e02380d700ea02a406585a90166490c3b1824701b6226420483e1006e537c8f581610a8e1f5c07589a5134603ec4ad8ac1001a118c34a871125c229fa06dc0370076387c32e8bf081af02cc44c80370436032e2fd85f9007a02cc05480d70196011cb7e80750bea02cc054824723d61d8c74e80db07f6003417480810a8e03ac07d822481d7394c01782c31d89036e74e88990bea011c2a59231118e572c5fb8d0e819702cc05493790196035e9c4859f28b5032e054804700ea091c05991eb0ec6041c0f994af015202cc3b1804723d601d4123810703e6032c1bd80d707f610242fd85f90bea05dc19c80eb01b6003434a866527621c4438785a50262017c6b18d110c8608446ec82c503ce11cc11542119c2608f20f9ce53005e0b0c3dd41739ca659320a3c7b105321c22083c8030152032c1bd804701ae0fec20485fb0bf217d4059876300ea051c0b08177020e299c5118a5902e603ac00680db0d2a4ec4b4a8711047905ce02380a907f6058403a89db0ec6394c76282170a8d041e2fd8047015202cc06b83fb02c205dc065837b028e200c20485f500ea091c3b1817301d6036c0068665020d05ce2fa8047015202cc2fd80d707f60584065837b08120f848f587631ca600bc762823f2bfa151c140864100be06745a78d6282c34e5ca5796b70019051e8f587b105861a54017800d295e05dc07540d78bf617e405480b301ae4e242cf945b0079041e19c837b0fa626b443d93d300be04c42d2870f054205847ef40eb81f63f5206bc0d7019617d403a82550a95035eb8e8046819702a484b80b381d602cc06b93890b82011c06583fb0a82566c03a828501d602cc06b93890b82011c06583fb0a82566c03a80a9020e1da4aed87710ede16bca7f8119a4fe3f7a083c0eb0166035c9c485c1008e032c1fd85412b365d1c07580b301ae4e242e0804701960fec2a0959b00ea02a412381072ab6203a083c3fb060239242a093890b8605d46cb803d238a07d416184730f79032e03a80cb008e02ccaeb81188197011c05995d701ae17049c480eb00ea02a412382e5240e088c4228307007a1dbc1729207108a00f428680cb27de07d413a87bc81af03ac2d380d7137200e401d821100ea02cc02396fd01d6169c06b89b92646101417295392d56481c0dd80cb062d035e059854b00be011c80a96fd01ad02ce083817303e602cc29d85c3020e390402383fb081203ac03a80a9048e384400c81470072143416696e50909051e7248301059a051c8e24241860a2a420f9c07501d616a40778353020f02cc07580a9020e576c3b8876f049d041e02380b3080a01d405480eb048e041c2e193890a820eac0f982cd060e565440741f38152011c0e883a5007a4c8ca1c80b705da321c72141d1adaa382405b410781d6011c059840907c201d405482470b4e16a457489b909ce36742869323020e3f9caca96ab2a72090417580a9008e0d6c13f82770485041e2c3848500324d52059c107016605ce03a811981d60a12083c1192712170c03a80470152091c08387351bae339c4a19644820f011c2c380b3020e03ac03a80a9048e05cc3b78e110032121c3d38d83101505ce02380b3020e03ac03a80a9048e05cc01c8d8b1c2207cc0e88151043b1ed42d741d180ea02cc0758e0908960f642d780ef06a505ce0238587015200f40b9894325cd02ce07580b300ea02a402382472a9e08743458bdf271217040de86591c860032059c10701d601d402380a9048e096c08c85c3060e07441cc876f016600f21ccc075008e02a412380eb0232074412d810707560e620e8c0a9008e1e8c0e8439986724e242e18247007a1434217839927fd10be00d8481086e10bc00682eb04822a445bd836515850e6628682c715d61ef42358bf304e613cc2d190f32d3e003212dc0eb00ea011c05482470b0e074412d8103074e0eac2d7880b0f6a1e9c23e41d183a204140b985ae84b703ac054804700ea091c083858704b6170c1cc43ab874e203a1ccc58702ea00f4286848708fa006420b843707324c8c19b805f016e039a1cccca314ea283c53f86a5165e27da12dc5a70b52040c01e81738a1a096a083c07501d6011c01d80370232170c0b981070012015c72494df059a0a161428307808e15b458842cd82ea161c183410782e604642e085c3006e00ec0758075008e02a412392e709460f7456a8075008e02a41238119006e03ac0b992e70b86041c3da8e1103e602c45a5828483e7161c8474173815203ac4cc4119859a03ae03a8047015203ac2fc85fb007a04643b88f4902e60e642d885cb03e6538a1ccc405284648a4b0580fb005e0b0c27f8ec483e703ac0b9808105d201d405480470bf217ec01e87710b96091cb7e85b127120b0c0fa81f282e701d40b985b10b96538c0b985c321be02a407580070bf217ec01e800915b24e2408c85410a76011c204877100ea091c1cc866715da0c1a1ccce11058607ac1c086b104fa117c3de438183d60d6600c8226848f1afc018423d941a288c5398a7d1b9a)) (q (ReplayFast.packedGroup 6 0x2a0c5058a7b0fae26941698166819705048678aa50462032a0b3c5f50c96011ca4b88f08283109c5b28bf51922028c8678aa5030e068c065cf3d1096045430640af8bea296c05780d7008e17d4065851f2c72172c3e989a51356268c5b288d912d6303c8058f27028228248eb8a071afa526c2138af682832b047fe814114f256ec50f41418b96303c79381670a3e28741b382d52b4a2cdc1e7865300ce20a44418fcb070a38b2065ca3f147a27fc8c08a14815f011c2fa80d70b961f4c4d589a312d6303c05789ff1412475c5038a011afa4114a4d8427226102be02385cb0bea1f4c4d18c0f1582269406b8283015e29145318a5514f2402c79380cb0f8e1a4c1918c9101463f1a065c5f514aa011c52282d3230502be2fa8a5b008e17d406b85cb015e113406581730fa6268c60789ab12d6402c79381c902e61f4c4d18c0f0b963c9c80589ab12d6059c3e989a516ca3ff44d18c0f0b963c9c805851f135a254c4d7883d1356263c5dc844d05a605040f384f90e8637b4211860d0f2e58bc1db85b30305079e3e989a51346303c793851f135e20f44d68953158226ac4c78bb916ca0b4c0a084f90e8637b43cb83b50645050604a900b0a3e0a0ca2a82d3028210ac1e18827001a14dc08282ed1545050647f8903105a400c0a08c991e79072653094632c6105ce0238a4a81d72bdc2ab40cb85061f4c4d180cb01d6366c51040eb8fa626b44a989ab12d6263c4d2895b1346328c07589ff1412280c8eb8fdb13f6281c5028a0124ea1a647a98d7d18ce0aec93b96fa81d71f4c4d689a3181e26ac4b589a517722d944ad8ca301d629145318a5514de29e450f964f1ffa0d9c16a8853166d03ae3e989a3158226ac4b5898f194603ac0b98a51267e286a0b9c7d3134a2ee45b2895b134648fc64f8173142e5a2416a8f2082e7303c28f8f272c725bdcb9040cb8fa6268c6078ac1135625ac4d28b6512b6328c14180cb148e2994a4b8a571506282c5388a7b1ffa3b5459f87832e622122065c7d3135a254c4d18c0f135625ac4c789a512b6328c06589ff1412280c8eb8fdb140e281450092750d323d4c6be904518ce109c79382bb23a249dc42480a11045032e3e989a3181e26945b2895b019629145318a5514de29e47fe851f20163c9cb5e84271daa10944248ad30142428441140cb8fa6268c6078ac1135625ac4c78ca301d6032c5288a6d20163c9c0b3d46315a1032e3e989ad12a626ac4b589a512b6327c3c18ca707d6032c5298a4f2b8635242cb8c6709f2212447e8428819748fc0d387d3134a256c3898ca70f06327c19e89a3181e26ac4b5897316ca402c793968902ce3ff45638849014222b44888f7704721d0c06541678a3e327c1f58ca714c22c2459f8e310b2e2adc28140eb947e28f45208a4323921cfc8ed40d7815e011c2fa85cb0efe20ec06b8a85151628345118a4905aa0d9c0758a73264e074c0f589f5070a4312075ca590a3e1dfc322905d1b8e27d420b816081af20ec3bf80af008e17d42fd85f90b96035c35c93270caa074c0f581ed0f6e4bbc19b87d517ee268c5608c0f02ce1f3c232846100aa016419180e9070a545206bc7d31346035ca4b8a83141629c451086452b49035e2e587d3134a1dfc07580d702e6282450293050c8a58720b9c7d3135e20f44d18c0f134a2ee45b2828302e629545378a1f2c9e147c7fe900b06ce0b540d381af1daa21244258be1166e2a940338c0a82e71f4c4d18c0f134a256c14181730d8e07ac35686b10c82105c8058a1705aa56941b393c90a5e2cda0b9c9af107a26ac4c789a5177205cc5288a1b13da2fd45f0836d26523b1c0bbc7431b6905ce4d2895b1346191491f8d6b25d632f4ad240eb8fa626bc41e89ad12a626944ad8283147e29144ff8a41142a03ac3c18be10c1e0aac30641618d8e456a06bc9a3181e26944ad8a4f01ae147c36381eb0aaa105c35840eb8fa6268c60789a512b61dfc2268a3d148a27fc5208645239235ac48e923f034e209c4f383f519724be447b40d794c6297c5018d6b13d502be02385f50b96164c06b80eb0df23aac3e989ab134626b4485896b181e366c4a994a1274602a41b382d5015e058459b907b1786140402f85310a5a184c22e8aa102ba003c52989d5249e3c9a0b0ca310c964d02075c5cb0fc603aa08cd51d148d041e51b8a851516299c5398a491a56333c82b40eb8bf217d42fd877f01ae011c40f880907060a9c07586550d66110c1ec85ad01de0902075d2ef01d62e5c52d8a9119ca292a075ccdf0f9a0bbc12980090885035e2fa829b0efe515a065c6f5160e3a9a059c3d7082102be51e8a47145238d452140a994c228fc5169633149d01ee4e6951d190101d61438a3e808f011c05480750bca2054b5d407581d64e2405480b30ec6170c7298f2f2dfe032c02391eb00ea046400695df05d2020402e8155101d01d60759389015202cc3b185c31ca63cbcb7f80d7019601d4023810702320034548807b0ada02bc2b2407b901e0e0c0a592e91592161c03d81c8823302cc03a80470152091c06b80eb0ec64e242e18e53007a143424f8448820f1d3c05440eb81662ad406b80cb01521d8c42d803c81af032c03a80470152091c05991eb0ec600dc44c80db01ae170c9c48e5302ea05ccb7f945b05861a543e685a30f7a00344078383020e) (ReplayFast.packedGroup 6 0x11c06f85f50bf21ff40b9818305e2172c0578c9d01ae077c52d851f26421dfc14187130c8a147c1c282db1a26069442e89c513a223a44c6826b057a322489381a283bf521450c8a171436278ca8a89c90c8a1c4c15e8935127a24dc0b58d0912b620f44a783c11fd216d4337814184ca44ca06bc5f5000a011c06f8c9d1d621b0c3bf87fd17460cbc65c81eb02c211ac11482e9033a52d45988b9700ba017c6b1866f19962562057c2830142035c0a08a4f14a228ac05789e88283050453a41a58a3e233c49b88610646402c3208c3682831c4c322851f05b605043e5886110ba28b44f2883d129e263413582bd1912319c0d1cec71b6d035e06b8a1283071dfc2e581830d86068c0d292ef070a077c5008a5113d20d9c55441df870a147c0e486410c8a1ab4502962503a60d9c47641c9870a371c3e5841711aa30c435841a58b961dfc0f580652ea64bbc3208161082e0e149e58b8483471b0c3bf85cb1432285c4fd8a1b0c8a1c4c0d192eb13c619bc15e895912c6303c455820103a6403435841a3942e172c83b97531391060e05081831402294450b8f6b2e19061e15e89f68307147c977818313fa28bc82e89e48307035c0c18645140a297c4f6962506ce1404812899b11d61bac376905a83074bbc28f80d7028228144f683852d91050628f87132cdd035e50c8a1b13c602be2808c448153011c06f877f0ffa17ec2fc85f50d6e19540a08ef1129a53ec68a868319ce1f3c347931f0e0502863628c00800b2a442fa8a5b015e035c334800505e2011c14185cb014229143e98a6314f2147c4d189ad181e254c2ab900b18e2319c21380a88143035c33485f5000a02bc17880470506172c0508a4714ca525c53d87d30c9626ac4d189ad12d6303c4a98b3f0aae402c6388c67015310943e989ad12a6268c6078cf1014a028c552886511f201c462084ab07ed028606b85f5000a02bc14185cb0306147c3e989ab134626b44c78c0f12a6155c80580a90c9629840528187014102a62fa80050306011c2e587d31346303c4d68953135625ac4c780d7015e0a0c05487d31346303c805851f0aae26ac4b5807b030f11343e989ad12a6268c60789ab131e147c1788a612c86319c0c384f90e8636d43cb89ef055e0714369832d2419061e28f87d31346303c2ab80a3014a33c48058aa510b2219448080710856209c62040a98a3e402c2ab80a9014a01ec050cc6714623c6c20e80a10e2e2b4a0c1c005008e172c521873f03e2109c21287d31356268c4b58ac1181e2b44075c0eb020f149c3e484531ac1035e2fa8005008e172c65187d3134a26ac4d6895b131e25ac4a980d714a628f45278a5514ae570c52893c91c02319c6a485971ea61c4c1f584f90f2a10a415d93f481af011c2e580050fa626b44a989a3181e26ac4b589a516ca328c05782f10506035c28f900b1e4e041c5418a6314f229bc6338b3f1daa109405280a303be433c38f8121834a3362083ca8d000a011c3e989a3181e172c05782f101ae3c9c805851f135625ac651810714da01ee59f807a820f001402387d31346303c2e580af05e2035c79389a50a3e26ac4b5895b193e0fac0028ca314fe2cfc78240d78fa626ac4b5898f134a256c51f8a45148e290c5208713247e327c39f8ad1236e33fc3ca927711f60aecb3f407b884a3c12002c0af107600145118a8b00f6011c52485f514b2147c53385fb0bf2172c32a81410b2628dc28087cf070a344c4ed810713ea007c15e80d702ba184c4ab83be820f1aec60040d785d202dc0728303242d01ee02380050bea20ec5118a85151629cc389864514922964533877f0b9601ec51b851f05b622344ca8dc7214e22dc4a98959082e12ac1f58f2718ce19bc0b080a3235a27d203dca85151629cc3898a4914b2147c533844d20ae041c4ac896112b616cc2da8c0f12a6262c0508554800b2a1c02385f510761f4c4d18c0f158226943bf85cb000a291c52b8a212016105c1c2954105b630ec1914005815e20ec3bf80470bea17ec2fc85cb0fa6268c4d68ac112a6001403d8a4f142e319c09086550282164c66f8a2b178614043e785b10c260b44174815d02d60e1400680b7139e035c19141218fa626bc41e89a3158226944ad82f114a23dac9e48713247e329c1f5895b05b60e148b988f10646326c8d69277220101ee057883b000a1f4c4d18c0f0b961dfc80584170bf617e403d86550d662f1c26140a18a02107466081210c2501ee3e989a3181e3c9c80584170a3e26944d68953158226ac4c7895b0efe060c63380a100f60b6cb628ce50646074cab2407b8fa601ec4d240a18506286caf9871320ae327c6538a1307d605844f191ad1b6e06ac0508ec68307297c50c807b8c8a588a002c0470b9617d43e989ad12a6268c56085fb0bf228fc51e8a15000a290432a8141145201ec3e7816780b23a520a0c6550d721edc219941880f719540238a15147e1dfc2fa85fb0bf2172c2268bc30a02164c66f807b0b62184c0ae87cf070a0b441748323001a035e0e986b328120f6400f95cb01c900163e989ad12a6268c6078ac11356263c4d2895b0d1a1c4c64f84ab104e035c1fa88f711f6001447e89a3181e26944b985570ab62f6c21582370e86135437a400585b60e14051832324ee001206bcbc31ff633042dc82bb1f8102be54880d7015e))) (q (q (ReplayFast.packedGroup 6 0x537c01d877f26660a9c054880719be02846f4800d003e1f7c02d8631030726c423c4069952201a40f9877b0306296c70497390fa6001410880690ef607cc0c18a5b1c12201c11e8a7f144a268c56089a512b61dec7048807047a013c9db829d054e0e0c01d8a751fbe0b6c3218325012a2d2c2b2844508d6119c11393d1033a466a11ec65d01b61eaca5941f3800a1d24034c7d300d20844002823d0ee2060c52d8e09053a0e0c51282a70482268c560804f006e00ec7ef82db064a02545a5856503e61114235857b0456089c0e2833884831f4c0238005007628946518a4b14fe00dc4d289ab134625ac5608a8705b623c48f18325012a2d2c2b2841703e611142bd869713ba1d4404d9394847b011c00281830422296c03487711c120a9c1c1803b006e05d41808e49169603bc20b84390462292c51287d3134a26ac4d189af11b2242c560883d147229d4a888c5b07e20b6c0e48ced11e211648f1817d03f64402118c655265501a610880051b02060c0348a5a83e7002405741a58fb626ac4d1896b1582352419284172505060e54881f3008e08445258a7f0a3e153c1418a69144a0b6c1c287d7134a268c4d78b6511b22b04607883d1966378c19282010222078405190cf0306173442a884f034a2214424822f9f960722112ca870c964802108c005074a08443b8880e844726e456a415d8fa626944ad8a75194e2d944d689530a3e2dcc67483f100be28e4282861502ba05a40b5884913ba33544fb832d1c5d086e65387831ffa212a10bc7d3134a2d94892884904d2099466c4211800a0e949f042099642070c01742018ba244aa0f9c0470a9e00dc01d800526663604609877f054e05d4054812726660a9c01b803b0cba036c6248d7482ef268c56089ab131e26941c282db1bc60c9447880a3014a1944329882511362a940f284f902ed07c62e8882d154a23ec80e92510c0a58bc79e41e79fee211a0efc7db1356268c4b58ac11afa4d12075c425084e03aa0e4c3690772096419f41a5909e21a43eb89a517722d9401285b318de0f9c038817d18f5068e1b4884a82eb002432f86b3015f0f6497340a98caa4eba002c5f90bf600f40b980050152011c06f80cb015e467c88d865d0ef622642fa85cb151a296c51289f705b60e1415e8beb02ea105c805893d11aa20f419183251df60efc0e98095141e05743568c9d06621f749ea4175815e446c02380df151a032c32e877b113217ec2fc8ef10f6e1e840cc8d71132e5852065c65d0d8a237a057c04701be19743bd85fb0bf217d415382a317e23e9438786c325e902a602385cb0bea001444c80a90df2292c52d8a2514fe060c21384250fa6268c5609344815302a45488005015e105c2fa85cb030605ca057c65d0ef617ec2fc85f51e863acc6ba40a9800a011c2fa85cb103e467c1538fa5082e02ba03dc07b14fd00162fc8047000a1dc405480df2236204435e82a7053a2f043588de708ce314a054c0a90bea011c06586f902431f4c4d18a7f150e192c66540cb952217d452d8047000a068c05480310b96032c0ba87d3149626944d189ad12b6303c4a9900b1e4e328c1418a8714fe29a453a8c67194e109c05180a5154a433c425871b024105d60ba85fb0bf24dfc2748907054a2322065c7d70152001402385cb0f1a292c4d28b651346303c80589ad12a629a47938ac1034611341418a87141e29fc3258bf5084e10940d280a3014a2bdc06541a5884a109c16c82d7219e208c8018163123616cc90a41a3952217d452d87d7008e172c2fa80a90346268c60785f50b96147cae841a3949228f45229495148628a421087d71356268c4b58ac1181e411434d8c7120361d4408340a98bea001405486b50caa011c2fc85fb0f6e105c2e580af94960694a4740a9808e17d400285cb015202bc1238c6117ee05d45258a910ee2068a0d2c9a3181e548a0d1c183082e3acc32092008307307c52d41758ee20e940828acf173e0a6490385110f7a47c425e9228815f011c2fa80af024f2a4406bc7d30167268c62d8cca815f29d42fa8a5b008e17d405485f9000a0e9452585fb19be1dc406b80af29f602cc3db40d7808e17d405485f9000a0e945258ddd0bf6337c3b887ab01b202be548851f05ca172c3e989a3181e3c9c8058095082e02bc082805d00be31041f88a38815f426c00686b307be0a842d28362815300142fc85f50b96011c054824718c22fdc057812701ae1dc4977817514ea068c0c18a8514123b9c4f841838c8a060a0d1ca5914023b9c4f441838a3e07220bad2ef01ae288c50f8a171436059e3228ce4824f318416281eb024e0e0419c8208824f1dc464b81cf055a09f440187ba815f0024023810505da254456d40a9808e17d400285fb0bf202a4057804701ae049c2fa85cb25de0cdc0b383f902ea29cc502950d13a505d632281752e1a28020bac51f19ca24a44ed4167803e17d402385930bf617e490b8175023a0494015812927ae16b41178e94824f288c50f8a1b142654143228cec81af292450a8a4113fe3b9c4f340af874a0cdc582801f0b26485c0ba811d024a049c9eb816706b902a63608c00800b001405480af151902a602380df0efe17e42fa86b70caa3bc405486ad03d607b478c94fb08ca11843e78bf7080e02f402c805b00aa0cd4b2a80e502521722057ca87000a) (ReplayFast.packedGroup 6 0x294451789ed19d23d8479b411981ae14d4493892d12e2263c23496a681af1f1428f9497244e28aa034ca4f14c6297c034851f0c8a081206aca45148e290408c8d452415034e4f6951b15c9003e0078a9080eb1cc43de403391b238a2007c0050066003c059800f000a01d406987791e7e3712069c033000a01d400780d31c12202c3b7881e81a7001432694550936035a067c6550d6a1aaa03ac00f0066011c03a8779093e2e4c8be8ab3163203f40828357001a394c5664075806600140f881b1001e00e40238cad26c2033c39e876f00e9033e019800503e215845a5800f007206c465680b1019e03540698e091b8a201c1c1803103e60bac3e7818f032a08a418a86a083e7011c006922b093656b42d7850912c907c60d88047001e1334019805b000a105c27784e7087613847048dc50b4e16bc1c180311d6e03f40828355069a035c2e484a509921ef415782c919461f3c0c7945f0fae26944d589af14fe256c5dc896b107a2d4c34d83bf224e0a545348163154a29d4507884b05a64e420d8c0470066001496c800f0072016c220877d171a49ec06bc05b000a011c0068ae91d6e09447548d7e81670e5cb3a404f8e7a261a007c033000a016c01e800f03620554bac93b701662d2c222804f008e1f5c0a885a913ba16bc24c85c9025a26bc41e815102aa568c9db83832ae62c6a059c00f000a016c019803d2eb2011c70f87730cba0e0c9db8155029605446e28f9f0aca16bc2d4859d093217240969573042e55740e99152809f02b4891400f8066001402d803d03a2382440580b30f0a1e9c06b804f008e07c49ae8b7f0ac2576c04a80ad0b3a1f5c24089ad001e21ec4ee80c502d629a20f8c0050066016c01e81d110163824059878501ae1e74027873d082e07c40f98431060239242b2810108c2003434581b91fbd07ce20b851d03e329fc6518b52816700cc002805b007a07440594075951a52d43e989a51356256c4c78ddb00e907460aa8151043a2d2a019ca9103e200cc0e8949f22f907c602381d114b6292c0f98a7f14d2289428f87d7134a268c4d78b6511b22b04607883d03e2080416d83851bc6044419281e303c22a940518881045e3e320f9c1d10066016c0028e1f0ee619744038383276e207c0f986ad03a62bec5124217a5de2b120f9c65d0ee61afc36087ab08861c247d28191832207ba0f3c2db064a028c4158173110a03cc0e441d1806600140e88779093e371482785af0f9a0414ba641d183a20e9c02d803c83a3001401981b1901e455c405417b947232dc53a4173909a2124414823d014642520aecc5b19c500ce0198a908167388c4074033808e02cc0908a5b006602cc546803102e605745468a8714fe06c432587d71346303c28f8a69040207c44d28b65135e20f44d5896b12e60cf40028f65154a22bc47981d10706079c6748c410b623cf48978ae9245648dc0bd86f7164a09741dc41e78fae26945b289af107a04444d18c0f03e2147c10089ab12d63d9455288650c961f5c4d289a3181e147c672917305ba0b4c867944483a31dbc40741b180b60014023803d12f6040c1d382eb0cb60d8c1ae85a9031604bc590415d8fae268c60789a516ca26bc41e89ab12d6256c53f8ca30a3e0cf4546800514d22a1c53a81f10402329c7b28aa510aa086c10b8a0f01ae1dbc0ae838302220ee4769825f0e3633620aec03912362a1c0e8815d0b623cf42d485a704ae038e07e945081af016c0028047007a25ec081800b1c9102ce019804701ae2a343b48a2505b61f5c4d180b3158230cc11840d794b6090c54380470fa6268c5608173000a1da440783a70706016c06b86b5275208c401e8a9f01c505de32a8db281c7074c32a88cb23ba277450793370d4e5d3c0f740d7800a1da440783a7067a016c53487d3134a2d944d7883d1346303c560895b0a3e0e0c62d8a75007a080465384cd0222035c5b98b4f1d4e31041338f3d10622a9447080e31c7e0ee417a837481c7214444a82dd05a607cc0d840d7807a0e0c3b483e107e228e4123938b271e10dc28688cb0cc2120413889dc8067296c0238033149629fc54380e314d100ce3c6881f008e016c002868d100e202c39e83830486292c1d48133150e296c3e989a516ca26ac4c78a69135e20f44d18ac101ae19a428f8a25199605dc16d86510ca600cc15a88770222393484a87970c16079c38a80a31db640c2121c81f000a2f3402d97288423449c98141f1884e0842071c7d31356263c39f851f0c96268c607896b167e35f456891cd134a08040f18af7154a3c9c44881f10e2648fc85b80e284830aec38b8794847b215441180a32365084e1b38c7b1df60a341a042118b9a402a0f9ced322660ac41dc41838cc207a431e40db87e23102050c2d319c901a651f8aad14bd016e002804700d2037c3fe93330efe0a8c587880700b6028432e80db29661c3c35b87dd2e0212f439d85650b5200a497140a180d2001402d804701be3f9401b877f0ffa4ccc1538175100e00ec1808e490aca537c3ee857d0fc22fc400e87cd0caa1984109818280b7001401b804700d2037c3bf87fd26660a9c0ba803b00b6036c8748fa480b700ec023806901be1dfc0029333054e00dc3fe817501522c3c14e83830602392402d86c30d622a3436180a116761f0c5f540a1871232743d0405b806e)) (q (ReplayFast.packedGroup 6 0x28e416d87d3134a26ac4d189af12b623644858ac1107a478c65881d3012a3e945da85770c4e27742d4809701de43840e494b30e22105c51283431c520dac06b8a7518ea13f48774031808e0014301800f2eba179470f8383276e00c202dc6bb217500c632e877314b6292c512851f05b61f5c4d289ab134626bc5b2898f1582303c41e8cb323c632c408881d3014a3e9435684170886155436389f7024e3ea42688db4801f2a4402d80050bca01a40078bb3100e074401e8b1d09d6565c5a585af0aee4272007c05b00d2011c007812100b601a400780050bca01e40189723007a143c3b787c10f7209e4a6185a701c616a203cc079001f011c52d8a4b000a17946a78807101600f43b483a7001d01a602d80050bca20540348079019a087c01e80b3000a179410f810500f501e65468a8714fe1cfc3258a5b16a6109c03c81df144901e65468a8714fe1cfc32580470fa626ac4b5898f0482269452d8a4b16a60cf43258699084a109c28f897311e23e3c4588915191901a60028815151a2a1c0238a4b00b617940348a2500f203345578e3701de28e401e87d3029e04044d28b4b12b623649fc905714ea3a6c1c28e2880f3001440a80471496179452d800f8a3e28943468a8d150e33bc00782db070a00f43eb866919ca04cc4d289a3135e19443298b65177223645608c0f107a32cc65891e30222028c10981e71046218c0388f9280d3016c03c80cd0206041401e844100d101e602380051496296c28f8815151a2a1c02d87d7134a26ac4ad898f00f21cf4400877d007a040c0a08175296a33fc1208a7512b6528c1f58c5b296a05748b9892305ba4c6a0bac0050bca20540b9ce1b0b5d05060238005149620540a094b518b605cc2714141800a179401e81032daa426c40a86bb0cfa16a427194c30e2240ec6d99516824f0af40ec81199ea20efa03cc05b000a179440783a7007a0e0c0238a4b14b61f5c4d18ac1134a256c28f8815151a2a1c08c88cb13ba049c1698a0f00f2198460d81771472415c53a4079953e00142f2800d1b5a041403c8ea90b7a11c2093c8f1184e0c8a08cc05b000a179440783a7007a13340238a4b14b61f5c4d28b65135e20f41c1811113462b044ad851f067a20545468a870232283c09387c702e627dc77e817714ea4d0c653814082e71aec36394b514ea31d451c4127950e23c40ae83250646194432986bb014a028c55389f682331f5c4d28b65135e20f408889a3181e2b044d5890b1772147c54382d323ba324464c88f102ba074c0c286410ca24c9c0b986b31472105c82a40d3ab022eca02dc0050bca016c075804701a62a4453f81190ee2418c112411994fe00142f280472d960892075c77f100d034e02d80050bca0e94405405b80b62a42066c0050bca16a410e86270ac1016e02d8005102a034c5438a25151a0b6c1c280cd034a29fa066ca25070a2a1c0238a4b006e00ec00285e5155e033451c8e490fa603bc4d2895b11b2415c7148a7501af1954a0c40d380b6001440a80370bca0e9460996d500f756bc034c0050bca2d645a5405b9522016c023812114b600142f283a52daa180c40a804700b601a439e8a4b00f64dfc14187f1150e29fc3e9864b16a626ac4d184271b6625ac5608c0f141e58fc64885dd01d501ee3e989a51346303c56089ab12d6256c651851f150e29fc5468a750f66261c82b8d7d167e329c03d85031236247c7c790b280d300141d285e5101d016e0238005006e00ec2f28c130efe4ccc15381750152049a007ca2505b60572002c047000a016c00780df0ffa01a470f865d07064edc97480d3283215942be8a4b14d2548451240d3801e035c02380df0d6e01a43b9865d0d5a016c069929115b9034e023800f01be01a43b980d71de21ff40028e1f276e034c221865d0d6e1ab41c1975303d200346b88b3a81af003c002804701be01a43b988070cba387c45387fd00b6438497480d70b52159408c87dd0d59035e023800f0ffa016c00280df00d2387c3b988a721c2197406b86c30d5a16a408cceb72e023e2c38440d7808e003c00280df00d21ff44f94069800a003c02380df114e1ff403486b70caa386c3e785a70b5e3a3c023800f01be01a435b8e1b0caa00142d385af1d6e4c7c07b8821005d034e02387fd19de037a034c047001e037c00280d700d204643b48fe50e7a05ec5254069801e011c06f80d30d86035c00280691016201c3b481510072556c96e8e49043a120432f93630d5e083c3f340d381ae0014034880b02a2154c023800f0ffa035c0028069101605442d48eb726ce16bc24480391c92002c06f88070ed252d439e8a2505b60e0c02d8d8301a6072c3628cea80d3003c4088005008e4b7496c819500d2035c01c87fd01be06c47248101001a2c04173873d08fe5d4c4b441b18e7a1b0c40884330cbe0f7c23e84890b221ffc466951282f705ec53440d587b2110a034c1950e7a003c40894b501ae011c03485b115f21224534817b01a901a6023800f1022065439e87fd14962894034817b951a05ec5434195801e035c00281198072011c06f8d651b0d035e06b800f008e1ff402d83a881af003c02380df00b600146d3880e80d30b6c03440d381aa01a408c85950fca1b1406b8a7114a2034c4e940d781ae0f5432289770ddd04661988c2306321b1402f811914e2) (ReplayFast.packedGroup 6 0xc3c54a89dd0426285c2e782551831084e52d8c191a4632ca0fec0c5061e2a542e58c1713ba26f449b88cf0b96090c52d40c5800a16c4109810b0d7a08f48218331043e27744fb8253152a05ac1c8947914b62e6404f8bcf11ca21d44de83bf018a233c0fe425787221fe412ac9bd119e24dc12142258cbe0892129c91723ce3754127c0811e3908f608582130b1215bc2c2823c848f00440b58879119e242406281d508b63d642168097078a3b5a121ce39248908f64ee89f714d22a54a3c8a5b14720e440b58011013e2e64703422587a63162109c0050203087c35e809104264a9448b87fd020208bc11289bd13ba2a545128c170b96217c7f28a38844b233c48489dd13ee292c54a8a2518b6075416d88611df2089489a8c4f012a07645998aa5147202bc27b8f58845f1974ab94229809221c2080c6bd0ffa087c10992a5144a040443c88cf1212087c35e809104264a944ee89f714962a540b58ef9012a2ccc51c80af0022116422e80c7082e1814296821b9e86316c6ae410183e223a44de8a4b152a27744fb81010436392c1b48ba11fb9084e3fe958b0425087e0858a688427042c04886bd152a296c53481f10b9e2f3c4de89370aaa105c7a18c5b1aba28920f7cb3d201505e60028f8282171af440b87e50b022dd4ac586bd102e1f942c08ceb02f2002c32f8c59082e3ba45ba80910b1628e44ee89f71496296c0578011192a042c22c41798d7a205c6758b750fca162c0bc81ee83e70d841ad8151229105e622193db007605e20f7c6bd102e1f942c087fd0d7a205c0f78769161e202435885f1054e0ea20f7c6bd102e33acade8c590c821f942c08b751dd228945258a9514b6147c0f882db0f96218446a89bd03de074c6d186b083e30e4486141ef9da2561419440af94720fc453a40918d7a1954048800b037e3d5c05780cf0f3a1f940f7858b0b022c7a0f7c0af019e1da435e809115be195400581bf1eae1e740f8873d0e5e0cc417381f3152a07bc02f839128f24f4c5cc887483e33cac5d88b1e83df0c5c9f78c2906ca270c41e821a815f105c05786550d7a02440df868705ce1fb4630800b0fca118458f8f2b27b6110c0bcc76b27d102be04881bf1eae1af456f83310caa2c84173958710221f843ce823103a602bc63b80891ba902beac380af0112151a057c655152a05e410f4091842607c421f821303e20f4c5b4823d0caa1af4341879d046207bc0e98811082e090c40b80af20860cc474f8091045e087e1148a5a83e3195435e80cf03e2087a057c23d102e1af410982470486165440880090caa2da4341821f0e5e1e7434e823103de00dc74f80ae848f0ff42198b69043d090e10986550d7a241c84284031cee00ba11ec2130caa1af467587e7043e0f4c6d58c50845f29747c189df218655a2114c9dd1496567c28f9568844b4ad4768421f8caa315c067421b93ba40ac512421780760b22109c6552af9083e2f685750ac907ce52780cf0ed229ac35e865503e21abc0e9876d0e7a0e440f78adf0662274404f97110fed07c66f0879d2175079e40b8a6883bf1b5c5b141d1832a2fbc01c9356834b0b4c0d241cf982e0e44956408b952a29a44ee8a0f144a072480040518ade01442a38549098a103c00483d31d9a02c40ab856080a315bc0e785cb213e2c9c02893ff01160f4c015840e839f073ca4588be839f017c0e78a95141e007453489dd02d60b4c1c882fb077e0674157822703a6349a0e7ca95107e23920e4c8e516aa23a44678c171e664db20d8c02b005a022c00381ce834b0d9c7ae8c7e832b15bc8438b26832715249ff805100122c9ca738566830b162443f417b8e3a49720bbd271194a18420baccff02e726dc558415d87b2053e3c084a282833e2c5f1413988660ff424041378f9a0f7a090c0050c010106002804082030ac41c3903c81db102474440eb81120cc42c4938701d9038e071914101bd038e1a890c3065e2844526833313be289c1b3829114ba284416989df149a0d44513836718da22fc5609525012a2ed471340a98caa1adc31e80a881af064c3e6863d0d5a1ddc37d80d395f200f2066c65721b61a240e381bf268e12ec01740b3800a17cc2ae82a8814b04e409b40798ca223c2023c16317fe3222007ca4d273229da002c005001e0d242f28813008e037c07587fd21c2201c39e9607114e3dec5258a5b144a147c16d803102e6289416d8a5b1496147c5468a87296a316c53a8ccb0f9625644c488d520ae33fc65992c08063292c35b86c3296a316c53a966f1471003e548800f000a179401892c700f101ee3948e870f7501e600285e5001e00c403c8fad151901e60078031000a17946d78079000a17945d980d3007a05540a8807a80f35d7400285e51b5e011c03c407b976a2d2c2d78573244500c60078031007601ec01c83a922f901ee24f8779000a179458c94d50b5e5bfcacc4069822a01a47224031800a20540078031151a011c002975d00f201ec04a8a250faa0b6cae6407b800a17945da8b4b0ae6189c921844480f3180c3f88a7f14b6292c512851f0fa60e1416d89a51356268c4d78b6511b2263c4b58ac1181e20f408891e3064a078c0f080a50146433c80585dd1f52491c6be81e700d312cc25a92508063001440a8a8d001e00c4bae80050bca2abc70f93b7070619740238a4b144a))))) (q (q (q (ReplayFast.packedGroup 6 0x1582176d03f27bd0bae3428683038e2e52166c0890b8e151a0e5c27d03950b061e687b6856b197401d877524810abe9fc86ab29e60aa2156c5690aca10e42ce42ab82b2374a152c0f70b590a8e03681ad05a634b45af9064853b163c8b0429b9726127c2f985a702461dd432e8e6712fa1b8c1ff42978cba422a146c65d1d710a1e1ac850a818b163400c80c4850b209462783c50a6d0a0e7c5870e85030cb400c86d3038a1a9c56f8e8518a20ba4aaa4271a7125cb2133c7f5052e1fe2131c8391216343472e8458848f1b3c4c88409168247f4243862b200d090e2b285792475079e2b784390d8636940f0cecb0a51077e3e487c5198a1fcc7e8418f8d761954357417784da089a062c5150db21212045c58320d101e6292807881030cbc062405180a2037c1a890bf23fe01441a890bf01be29a44ee8a4b04c62a544fb8101151a20747b68b45147229d4057824280a329a413180510102022c35e904302ee099c2a3408b8d1a27dc2a789dd152a0e445348a8d103a4ee47b68b4511d228e467085010ba6091a028c051065e077ca64405180a229a413189dd02d62a541c88a0f011644f4169833d103a1e3436487eb066a07dc0f38a7f031e233c31a8c8f03c2078c04a8b270b9609c45438e8d11de305c3258b8106e20dcc4e18973107a0efc15f88b9117622b41e5884a84e31b2460382c10329063e53f89dd072223a44de8dbd231a0d945438283050101460288a7f22821b1419987e503ce2072028c05101e70ccc87c87eb0dae2072028ca750c861a3450782d314d22a541c889dd04c605ac045805103a60a1454388ef195a46345c0836527fe270c4ad80f307a6032441e8271001a11141df82eb08ca0abc3e7818f044d0a1667b8a750c861a3450782d307220a0c1408365128e4e0c1dd88e912ba230c46782f9191e017c04a8549286e159c0ca80c908ca00bc13b822685070eb42fb864e850303cc1388cf7007a092c4d393ff0de602c40ca427189da10d451a405194d2098c04589dd14ea2a541c8863511a2233c4b588e9137a2f446de918d151a0d9454386d719ee01440798431001a269cb74824b075a0eba079c5610ace17dc2f9909d007a319456d408194fe29a4131856f13ba2a541c889f703ba0204507833513f218cc3f588d10daa1b2441c8a3914ea0044101408194d2098c2b780811cb2195c60191e7019a100c744408194fe15bc53a84b904e20b9467b8e9701e600340408549098a3752138c9f703ba1c141a585cb11a2427c4b596f281e7481c67b80f3001905de53482630ade1fac4ee85b1152a079c0bb801b066a245c2a48091098a103c6d28d310b9613d46998eae83cf1af41978a0f03ce15bc5ba81771b76152454a808b04e23134028427190ae369404a85cb039d079e0f3858104d729a4002826283cf1af40f341778d7a099c19781770ade2dd46dd808b0ade1f3ca328055068a4ffc20180508117283c169808a82ef099c1978a0f00be197c33086550dfe05dc2b78b7510ae36ec028417782ee079e6dd8bc104c6079a0bbca5b13ba16043f08a6904c645a40bb426784ce020419a4267a1360cd418187ce84c7180c115425fadbe478a12dc0ad015619fc00642578abe055c3db4255879a1edc0ab856680d701ac29a42538ade0cc4075808721fd090e28088a51eb2243c484883d131a4ee43f98f36846f10e46988bcb09ca0aa211ac6551de208ce9a886ae845f3dfc7cf80ad27d5087e3e482f88437100c2a591f10d1103366b88e9b1b66003420180cd1f6d084e2b791f30a8e06540e893570bee15820fec74503fa173c3e28d68840b19f43c441fda45e30120d1c58120d103ce0038c791a8503164d98a9504a607f435e80c5045e0244121810b2086087c53492a50af2007452585cb0f1a17542e98a7513ba28e40578c5b150e28940d18213040a18b4512959f1b2614cc55880f30f9226ec55288d9046a0d02102cb31144a28e41b28205154a08d4189805f0a72249c4b88ef51619084e35e810b136608bc1218a6902d62894acf82d10202086c5584205944a0da41b589dd02d6212c27d80f31789068e4ee816b144a567c51c85d30baa1d5c89c8aa5117203cc5e2853909f624b44988ae710fa20f410981f7040a0ef41b581a2840b0afc131825f0ce503ce44089dd02d62894acf806300d603cc11982db040908ce47987c90a42313c11b834711ba254c30a84fb1096122c1b4823283fb1af40fe42539366042ca3c821e848708bc3fe421f843e08bc35e89b3018a042c5348a9514b64a944ee816b0c1e090c4a5421f812208bc4d980c5043e32745258a95015e33f4493824396aa3a9411ec7fd1449087e4d9810b0a9e087a117d0430ade49ac4d9810b0457296c10fc21f13b9084e4ee89f714d2332451c41fd9e8610fc11740c58216031419786bd16c607f42b787fd144a0b6c18781f1026a15e400e826f0b6227745348a4b152a05ac2d985b504361fdc725873d0456074c7c58323119e084c543822f09422c4a115c6bd0456019435882c5213611048fa803c843726f44e188cf107a478c70683be842723a44de902b0fee0da4b4141fd818a1af45b1830f021602440fe85890ffa289454a958b161651e420b821a83fb1af406281fd04261ff4197821912fe007497f85b112e9087e54a947904ad084e08580c514d2) (q (ReplayFast.packedGroup 6 0x1cb4aa58105001a47c40968b6c8247436c07e872d069a1bf42d790db01fa1cac90382e515b63954091803c869b195c2ac97068247195c002917f0e5651a4b664105aa96127c2d78123020a00bc247800c84a7147c5ce418587fa19e2075c0850b86151a05bc0870662162400f80eb1a9a0d340a4818504a602dc8a182e908164364988831484a7094c69d4185869a0cc42c48d4d02920614a0680b6870b0b4c3218f2886b32d14ba286b70caa3da42c48c23070a3c241aa40ab8156426a129c3310afa484c129862f1a990d4684d86a30156159a1a4c34928ca10fc17a4235801610fc11a429b8afa01dc06f83a901c60a6c065803c8557021c87540e381de003c39980e301b21e2415542ff9c2a0bfc66840e3801e0d44199832f01c600141a88333001e0c9c11542ab94d252d465182aa86a30014077800f06a20c9c1d587ef0b0a0d621d5c00506a220721acc00528e50d4600785810fd50cae2dd85810bc204d45b19004864f207479542ab94ea001454a852b05560caca3c42ab951a29fc7468a8720c2417c4de89bb137e347c4b9898f05560c9a195ca8d14fe001454a8e8d150e14ac2e58d91213e105c5ec8dc912ce347c4b9898d064f20343c98501078d0bfe2e582cb882e427a157d3eb0d6103be077800f011a00142b781838b0208aa08fc11f0b5e541c9ff40ef801e47fc046800500a2038e0d187890b765c9a046c58900670ccc8a0400f81be003c199899f001e037c07180330d8a00ec0f580650d62197c1ac844280670b2c00780df0d8a00141a8803d011a0abc04092ef0066172c1e685f30c822a5460b89bd2b162182019c00506a2037c362800f059600f404682af01024bbc0c181f101c64b645c6800d05fe1f341ac803301de16bc2d4821d09221ac42e481d3025a599c02e89bd012a233c19542ff800a30fc69280ef00650236199808c8597003c19980df011a001406f800f07521b141a882af01022a5416585cb18b646ec5124033952a07c401989bb28f2305a165c039023e426c6e882ca81c7003c06f800506a21cf407182ff01024fac19383a98afa02b48ca40e3801e0ccc06f82af011b163c8a0400f800a0d4406f808d01c6003c3628b75217d038e002835107562a5202bc58b22c1003e0028351001e015c1d583a90b16038a1d5c9dd18b62894ac596dd14b5015e007808d296a29d462d8a4b13ba562c50780af18e5003e007808d01be0aa42ba85e1176a11ec02b42a9800a0d4485f411f801200e4701400f800a0d4406f82a907561b1408f8e930866003c84d806503a602349778a87151a567c3a08ca0823f001406f82a907560f3c1a8808d21361cf41eb89cb0866047c00743d781be1b141f4909b000a0d44ae987870072276431284f11cfe16aa1d5c00b21361b149fc83d513960eaa1e7c00506a20ea2193cc5b1496289473d8a0e8553037c84d808d0d8a00141a8800d030607a458a86ad0f0e00dc15482af08720ea2157c005064d0aa6154857501622ed2154c0df0d8a426c00681e90d5a1cf40c1800506a21e2c2c580e3023f07c43fb80b3937a233cac8408d81be1b14002808123fe0cbc1f3909b07da02341e680b305521654235843325fe0032046c3e7011a047c2d7408d81be02043628005079e0fa4015808d07ad047e1f380df01021b1408f83d707d2001406f83e7023e0f5c00583ed213647fc04086c525b22eac157859487af479c1eb800c87db0cbc06f91ff0d8a33ac040861d0b16189c00e92ff001a169c1f4c005092a0f3a1f3c32f01be47fc3628ceb000a0d4417483e70c3a189c59885a887cf001406f808107bf1b1440e8cea87532a54a3c8599137a24dca8a8c5b13ba562c4948a5a82f30b9c1d4400f9512289c0bc82db151e29dc007943487af0cbc54d43cf879e361484c814e87ab10fc74943cf89d61e1cb1e8037213634521e5c5cb0ace02540e743bd85a60e445df43ad8da20eb21dacf3914fd0ebea4989dc875b196ca0943ab87561e1c01c8d94875717fcb0043a985d24fe4116420391a225ac41c88cd12b6190c0ee8caf035a080c2288b48874b08e445a8913094d08ce36584e8845b08cc355405b8caa0cbc0e2805b045a09e41d243a781063f321d2c1c521f507860f08560873b002c32d974e8733100401743978caa357a1c4cc6317510e1e22f944886af17bc1ab43858caa3c643f383351ece08d4206843d29f50dd6198858f01790da632b87251dfd05ce0b98f3686b31b1409a43578be200f20cbc62915b6065cb4d43558c7a1abc77994fb12090c460788af885571d1c2678792848720941f4884a82a30b941b0405385ca014c56e815080a70b9456d909d00a60c4c121856f0ff9090e01d82e50f9e159c33183f280a70b9456d80531d2e33dc006415185ca090c18883132dae0d6c1b0815106aa00f2121c2e506b25b5c12683170f9e198c00686ff00a60d741ab803d02b2090c155435780720d5c1d7435986b60d841a28151213a00f41abc5fd25921f842b24355823e15bc2f9935886a7547c60b430ba40e0c2c2a384c50a910d362c48331010e03a21a4c441079a427a1a2c36106b605441d743438b020bb42a38fb72ba90cfe126969e864b1d6c1ce87f6861f102431c4177836a05dcb04430788660fec23e43058cc207b475f86ac8607197c21f83018ac217a417ac56704ae) (ReplayFast.packedGroup 6 0xa3616c806705f50a0e3e287c91e7509c644f81e484873e64337866d034e090a108c2bd1912449c108885502f636da124c65f0cc21bfa112c6a3247507f686d82ea83df15b499d41cd82ae4fb20cbc5830a8e3edcb75417d8a3213842f4856082b729a42808a8c820f149408341478fe22c2a02ec05d152905062e792a082530014b1541238016089208ec00b0759040614f814681ff02c43df40a985ce02a207cc76105190206040810081270014049400d81f20032058c0ff0019015602a800c80b30164006403f807e0032003c007016104164fb93dd147103eea6680f781a61fda078d4cd0e7a387440485eb103d03a604285c7186903865078a4b01a62f2416988d681af18cc069c3911529032e02f809501d102d60708a688167171c1a140a9837e066a047cd711a0501f631b87e10c75019654a8a2514b638944ee404d952a29fc1a58d23076900263968005008e002403280a900fa02d4026407d8e5a011c03280a9016a195c6b886b700fa00143928009103a0d643f285950f5a023a054c00500ca1c9400480470e5a2a545488a252b3e01fc53f8eed00fa51e203fca95299a2d6a03ec65701521284723843f2d9e0ec45ee4065800a1c9402380d300ca03c454840658cae034c032872d008e01f49c48009000a436c35b90070f9e050406b82ef01f601fcb3d8547286e048c3004065820a2a443928005008e54a40238009000a1c94069811d0cae1cb435b814121b6032c01e80f702c602cc2ca94150f9e17dc1688e470b5e16a458f800d0df604a40ce805900ca056c0e9838314962e1c5e440b38e4a001400480d302c6011c08e85790165058e40e8b4481672a54a3c959f01661fe2096c81d1ecd047608e8725008e04b20a0c49f0eea0a0c31e412d800a54a208ec10501a600143928009008e1cb439586570cd247845078a9514d22a445128a4b05360ccc16a9753282a1faca3c8a5b01961f3c08e803d2b3e5ccc09187f90b62113a091d0db01ee0a942d486fb240a3bc208ec49f05690416002872501a6011c078d529144a2a54acf87d713462d5456087f71da21cf40e9940881a71c9402380d30fa20014b0640d38e4a2a34004872d21b6034c07880052712021407592810b1215c451b8a9314fa299c0fe8a5881a7034c078c0df1521034e39280090e5a4e245489007042629fc0028a95200e001402ec74514d251e402e4069952a29a4a3c8a7f299a017652d8a39118a5ae2004c00915221cb4034872521b6011c02e807d151a0014069800d01f62ddc2e58a7f1a962a52069c72d298601a4b2e80f1007a034c39290db008e002402e9049299e01040028c03031a0074a948339188503c6a61831081a71cb40238069016b01f4054c6571ae2023e74d800c80d3023c5258a5b0e221c94002800900ba02a4546860315222a5453f87d71346147c5ce89a516ca303c4d5896b131e1d145ae8d4b00d21e4c0a2829310aa246c190850281531c9454680a900ba29fa054c005008e00245128a952b3e0b6c19188d5135e1f543b28a92811f002439694c3000a436c39587250bc259742d4811d10324cc2045c1b92c3101763928005008e0174045849f0df6023c01e8e9b039a54a2047c08b0e5a03c2045c05d0e4a0014004872d2986011c86d86570116023c3878f8b01a6178c2d5811d0d66138440c863a811f1dd472d803c811709245ee405d8e5a530c02390db0cae0174824965d00fa003407d807f0b5a152c86e80f10cfa348203ec4a1080609c202ec0090e5a530c023865700ba003492184a12ba6172c2f081410eee01f44cb867d0d6101f60238005082e023c5498a23149229640f78ea480bb1cb4a61965d21b603ec2d480090b5a1bec39280470e56195c04591e11522001407d952905d201f4054805c811703eca6185a90bce17842e5808a8153179c2f085cb02c5023e52d8c1f1495022e01e80050f9e1edc0e682e9082e54bcaa68c1f2a01002639694c3008e436c32b808b000e002407d85a92cba0d0c2f085e701be1adc6b88d210f9e3b8402a862306f604c2045c72d2986195c045800d24861284ae9834301be1adc3488bdc8117023c04582e71805023e39694c30e56195c54b81a301be1adc06b87ce81171cb4a6190db0b5a16a4b2e80f10df6172c2f0803d011e037ca67808b0345023e00581ed0151022e39694c32cba011c0028725011e401c3c494fb1de22a5462581f10165011e023812d0ff9011e08285cb0246436c07e80050e5a195c02385e12986179c2f1803d049616b425086fb266e065c5f4944706ca2f1c0be8a931422297419f800d00ba025405a8d050116293219fd2a9297d05f608280470bce178c86d80fd0e5a530c01e85ad09424cdc12586570df62fa45e3819706ca511c2f081230e4a172c5468a0f1522058c02e800d297e06740dc81870779058e52d8095016a34140458a4a825b436c07e872d0259011e0918725020a436c07e872d151a29a45488047149604b69c485ad0942042699b8c02808f001454a8a0f0b96042409687d7134626b44d78b551582254c41e921b02c60e441b88d390e963cf40238aa482c70b4c307860d014a1c8a096c5cb000a2a5408487d7135e20f44d18ac116aa26945dc839105a6351c90d91dd0e960eec64c817d02c63dd2082d0db01fa0414581833e820b436c07e8b79266e))) (q (q (ReplayFast.packedGroup 6 0x4f6214cc3fb0a8507c639281f080f71c243dd807b05320b22214c3fb0a91073632e843f0d6615840e68566884f2a54746898683af40dc0eb8bd309b610a2211c65d221910868b6860e883f09141b043ffa7120ffa0dcc02f207e2eba059c6830d0a102c0dc81c3016600ba1efc08107bd0d2e2b9834a883b1cd4398965e88372b8c0ee8af483e319740f843c987923de2207d5391e9216b2203cda510ae055c00343ff95f204842d342e18cae002425442a58c920b844ca412f825e04ac15284a12add044e2dd8c68818f044c08b80c6862b5bac2a4427b84f6428a11fc7670e1208fca2041e181be1b0c1858a9503c22b7418a41e181be32740f08a95048f27740698a5b0fee26f44678cb3047908de11b8a95141e41d411e4237848e006c54a83ff062a037c3fe8237144a2ac44de88cf21c508de3678655046d0ffe36780df0616300a1fac6cf17110d6e02f854c8617225c8f340538616014a153c6bd052d06f60de802e832b021c0ca40ad8ade427c2b38157015907ce1ad81f3068a0a9c35643ed805a13245d443cb902e46921dac58b0685091e123852b0b22037c3fe8c9d0f4a54a2123c59107960ed4525824713220ccca0380d6876b0ed451f43cb8c061b921dcc32f12650ed640e8b4086bf026446843518b0a501a19fd7412add0c565468741150d02766f88b3d01390c1632f86612a050bb62c488db2dd6039213cc0051c422a1a127c1750cee152211ac005152908a62c083f50fd50896a668a7e84371adc11a420f8d6e3baa0ccc65d0f9e479c0bc84a1087e066409b41f18ec21c220e8c3eb0ce106c63a0920a832b05dc0e390910a920c4c20191e682ef0c540bb831883273c64343868303121e746bb4187a66e48720bbc7cd0436479a0bac65b067d034690e86b5122e4cda061d027047901360de865b003a001c01c8bef0d6e02f4342833504f24f3c0f481768057013c2ba804d018600ac30c85c50b8e2c9c84f908320d61522015c04d009e007400291f321ba017c7f380d107a6103c015802d0362251c94f86ff164e065410785cb27c605d436281eb044e45e4471835f144a4bbc54a8c17137a230c7908a0e82eb47cc06883d321ba013c026840f00564a7c37f8195164e47cc1e98005066a334c35194652a51034602790dd0aea4bf42b385ed26ad030e027857501864bf42b385ed027a4d5c1f640c39e56030c2ba906e81873cac026804f01a20f4c83681d100561a8c0614153951a2c5c54340d18aea3cac026804f03263a24351843f01874a7c02ac0550f9d01360278575009a3cac3f480c3065e1714370813d0d46034209ec57525fa159c2f680ada6ae535c2078548809b15d4027804d25fa159c2f6861926ae4372026c575009e00140568b63027a054c2e2804d02ea481c0294175800a15d45b1834e82a747cc0e890dc827b15d4056830323ce04f412790dc827b15d418191e70b8a103c1278548815b02b43c440d1887e5062056c04f20da0f4c2e284bf23ce02b42f482250f9d02b62ba82cd164e4344876404f8aea013c6128331254a02b4909940d010e18bc30c85c5285e41b484f40ad8ffa037c0028a95009e4a942ba8c2506621b1400f86c5144a2a342ba8005030e07c405c854f0c0602b41b580d1119e23a44de83bf174241648bd8f5081a33be404a83fe815b0ee447488e711ca233c46c8b5505b63be46fa83a315622e84114404f800a2a54068815302ea1b1409e8391141e2a342ba82ed25fa159420b9223012a02b464788d1119e25ac4de9051150e33dcb818663087600f4125804f0e1d0bb60028a8d0aea172c60b89bd1a3e233c53a8a7f17b2105c2b380950393034c647413d81a200140a981750d8a283c5468a25152a29d451c8a7f076a33ec4de89bb083e106c4678d1f11b204f45e84175800a54a4002857501a2054c3708351152a283ca32843f079615820a9c0d10aea001409a9529152a034cae7815306065682068ca8d0aea001403b84070fca107432a8301060611041fe842101a2186481f8565015a5c0c01e81bd060a5a3416881c9141d034600285750fd619541818301088201dc6ea80d1010a5bac2f682ed007a375c0de81ed0e220c14b468d7705a2289439e81c913c205d450841c983e2289454a89f703923bea210c4070aea01dc20e865506061034b3e8b1e81a315d42b280d100f910762ba85e11a5216ec06f44078aea01dc203441184e60d7a203c6b7000a035a1ffcc390ac90ff6631851887f33c2c1aa42ab865a0aaa1fbc3951aa10fd606c878887e75664ab743f18bd217b401e43ed8b8a3752055c5670ac202b405582c084b710fc220825a87d34fac3de43e78bb249521ebc84902f606bc33a43cf97ce1d648a74243804a12d425682431e9a4f921e6c3f10f8a2d3c63a81ad035e069c79a8841109212d4257853908ba01b400943b18d7601021d6c2d307450eae2c0916086f7327405b42eb8d0a0bac0e381bf0165098e1c7815f077d05f674e9502818716048f982cd0c7e12fc0be40998022195441c82631e1a3032031c09900c614dc95b80c2869b175c5cd434b8872578a1a1c6c916690cfe32c9502864316243f54311834e0a0c85042ef923a499a174c4dd0516215215ac71f03563dba0f0c5791746006c7b68d310d8610e40f0862125f90a7e02f956e85371c7c1b881af215d) (ReplayFast.packedGroup 6 0x13601f8005009a15f40b1404d951a030c51c89f7007e29a40ad89dd002201344c7890b1d46117420b83e11de2083c39e93b4809b001c4df87fd144a001454a8ab12a52066413c403f800a001c5258a8d018628e454a804f0aea277402686b70caa0c0c58f819d00aa27dc00882bd0132303446888eb137e22a44868059073a034c116803f03aa098c5d0841712922a9422c83e31049016606185750d6e19541818b1f033a015419a80bc80ab001454a83b901c1013606f80078ade2a340618a39000a2a540038a69103a1f945a286d114fe08944fb81731e6e289410b8a870cae042400480d90251001e2b780c3000a013c00386b70da2084c06b879b0b8e093c066400780aa030c0278237171615bc00280d300b22c9c84f8095000e105c01c814905420ff403e903f19ce375c026854123fe05e40fa40599e562e2c00e86190bd217b4109803d0d2226140f680a9066a4f3c04540558186013c11b8f2b0ade016430c8dd51f6e015202cd09f082e2c9c04a8a8d0186013c11b856f000a2a5406982a106064c5437f805927c6437421786910b8e0b2c4de88cf191e283c0fa82ea859741443fb8a870e7a33ca150c005152a29fc1128def1ab61fda11bc0c3000a2a5432b8655150e29fc10980d30c2e0b2c6dc40c3800a1b3c11b83f50af2030c40e82a108124cec2a493fd0cb2196c37f8b268543001411b83f501862074133c34b01bd030e11b86cf16ea15e40aa80c30812099c99d40c3ae925d4c0614237846e0ed4150823701220c6419b80c3800a030a19bc0051db208aa11bc00506320a8411b8ed906672774525800514b6034c02d8a0f065f0a443fe92ca86330d4415042e78ffa36fc51242a1800a0a842c897532e92035c1e5802701d61cd417f42a1800a2a54115858b06860894824824683230a840c840dd85ce493202dc1c50d8a2d8c02d8c51029611dc06e431580ce2b2a138c82f04e10b066d284390bee0b0217fc40904ce50aa168c6d90a22121a155c019065a0e9c15542cf886e1434242427f8cca0c5213ac1ad16dd095e5aa8c0f0ff638ac805425186660c82090d34b0fed047615989b720b10376368811d065e07141dc8121003a037494a94170632479cb20868704fe10040048736826f074c39e823082430714368832f00b6379201dc137266d00de01d8037024103960b7930b01c908767cf8da510ae1afc3b58256842f26344c48d1f16aa0bfa0cac58906620652106c32d281d0726a818546838f00ec01b8d2083674c2cab741938cbe2eaa0bbc8f3154905665d48bad042e145a073c40b01cd055e2c0834282ab1f9440b8dbb00a101d6014807504ea2c820a6c6550325052e0e291ff065e2da429f8176825f28e452d9671180a2fec7f9412b8d963eea08fc15718c9044e52d856b14d103fe32c865b2e81039e397868a808f481c56d4041800a00dc0818113008e002c08f804105ca06cc0ac81550b5259ec10e85c108e214f404385630455010608f8047001601040898103006e001407f812b025e05640a6815703660b440a580e7081e150a073c22b01e60fec2a080e501ce0ccc00f414b823e040c01b800501fe04ac0898589045504be01b8103023e03fc09580050226010402380390b5e26e41ee87cf05a203ce54a9479141e08ac0698a750ff216244de85491186017c17d80f30d4904aeb67821d213d03fe08f8103006e03fcb67821d000a2dfc04a8a910fae268c56081c9141d047e023820d0942198c57c9389048a558c13f910881ff00140899676808f040c07f85a902264cdcb3d90c1000a011c0aa8cf72ade14f4b758565045503fe023933702b2055c8b7812b15f1011e99b80391476056408183631a0203fa020c11f0082011c167412b82060d74860849916c204bc01740478256011c5668bf9048a4e22095c4030cb2002c08f8041020600dc0d982e5029604acb3d414b99ce0ec40a5412b801600dc9c482510a964b4c884411f820600dca2a811f271259ec57c8159038e152c1678495094200bc128812b22110b3ea2a810901fd071e20181092845047e081811f08064cdc084955b2181047ea2a8103023e43043e682e519ce1b440a5c2cf0d1209fc208411f800a040c0ac85a907661adc36486d126ca1b743cd404182060564b3d811f088e0ecc0208159020659ec08f844707660ec42a485a9038e05540a58113066e0f6caae8444888f040c0ac967b02aa19f4aad8403008e4cdc6eb956e888b14ec1ed859a866f2dfc90e843f266d047e08181590b5259ec0e3853d0a820ecc02086b9023e0ec400f83372ad9047e08185a90a7a170c94f926f0212047a1d9c03919ce0ecc32c8a3a838f170423881c7241235042a0817507621a1a221d3152add1106b818564870b0e14466443d86e6356221dce8d083727dc53f96710835024e2dd8092886b29d45258c5b015e19c2217d03f21b90d1e32f8661262908be2bd822f0872245c2b386612e05012646c82db15623a941cd8ef9222e0e8c26e8871006a012c02488b511e237d41a3825d1f5d10b652d8c2b1495043e1a08347021e3f2a214d1e70b0e021c214431d8d8e10e42bd80aa84cf196c32c8314849b0b7442140f5981e3c9c0518b5504a61fe4133831d20cd02c61268245016203d424b802e828f562c0a340ed8ada03b2215c00d005d0b2604392970382)) (q (ReplayFast.packedGroup 6 0xd9c4ce8d1d23da22fc62d88e915823efc9588a8d03a60a9a00fc1f7005600ec0138007000a2a54507833101021fac3fe959f003e562c0cc804f28f9007e01387fd144a0b6c0028081151a0cc40fb801f01722a540038a4b015e28e453a80310332296c6b380510c060af4020805311d226f41df91271be23d42029c92b119e14dc065923c80a3296c5468a9514d2056ca3c8c2f023a26f44e0895d125624dc4a982b51daa08047fd8ad28077009c06f803b141e47fc01f40418e9a0764650403f93ba28e44fb8011000a2a54003802701020d3c5468a4b015e29d43fe8199144a296cac582472dba359c04e80630e9a3e64552403b800a2774028860301a62a5451c80271496001c53a82a300da27dc36287fd144a05541b38a8d052202ec4a481a502be4442015c0df004f00ac013803b0b0a1b540aa402b804e00ec51c803f0ade055436b8007147200fc01d856f000a009c015821300a2171409e8417102e1fa4069815514fe29d43218a9513ee0774020805905b628940298caf1d1a25bc9a688d50b963cc41944041805629fc0ee803b147200fc109856f000e29d43218005152a014488785c511a204f44b58d56807f001c53a802b14fe190c01d89dd14b600fc69a89f6807f009c01d80050dae060c0aa402b804e0eac35e803b000a05542b7822a804f00ec0038005007e009c2b780410d8a0c9c79583030056101c6d288570dfe18642a34041804e15bc01f803b000e001400d804100560142020c1e71b4a34c4361861a804f016c0208581000a296c01f803b000e0d3c32e80270d8642ac6d9805c804f00ec2c08a5b0fd60cd4013805d800a2a5401d89dd144a32cc46789bd182e16ec2e581a3248656f4a81405b8082160452d803f0076277400380050d8a47fc50780d305a649c44668bb90b76038c71d8027259501563628007000a2a54512959f185e05044de8417119e038c986865d2431010601d826a807f0104002803f1472161401d80508083001454a8007007e28e411295cf034600ec0028a9504321b6c7f380d306562ddcac885cb119e37ea01fc00714ea29fc3218005044a00ec4ee844d007e29a401587892ce20f8409789f71b921e242c08711296a03645b190aa807f00142268a7f0c0600fc2b7803b151a14040038a75152a084c2d885c1015a105c5ec896d12a618342e58a348077001c2c480412ea6094436b803b01c63a5c3e7893904fd00ee02082510dae5d4c51c808d000e01540ad800514fe00fc53487cd14ea190c1128a8d0b122a5407183a900b62f5c20b85612b3a26a4af787111aa6330c512898d00762574064405b94fe190c546896712d6347c4ad89bf131a03245588cc3144a1c44094946480ab001c53a8041011a29fc321800504a21b5c11297531472013c52d8d6d0f1253f44b3404180aa01040038005152a016405b86d52b9d01664fb8a7f03ba001454a800714ea283c06b92930daa080c51c405586f6283c16989f700821af4546800714ea1a940028a950b1202e4069834f057a549c32e83bd28ca0dc41b9805511462334473898b137643dc1df81d303b202940e68a5b225208440934055800e29d44ad8bb905f6017c2a483e11e9a1c4406c404193ee16240038a75000a2a5419080d30662283c35282d30082296c02a8a7f17022ee469f899d0c820d24512405585a60152020c3210662283c16980070b12001406989f714ea010453f8055870a2b8a020c321066216240028a95000e1f940208a8d102e409c5128a0f05a6153ca3c968f01e6073c0918095266e5bac1f94041800e0014069878d0f4220741a780d7004f19743c485bb00825974a3283d30f6d001e0618007004e015435b865500b2016c1ba8a9906aa3c5c20181c7251d016e02a802700b2055c54680c31472277435b805d13ee02644df8581017a19540028a9501a60cd4828805b05d501760038055004e01640ab8a8d0caa1adc0028a950166052c0699591119e26f4828805b80122a1a02cc05b13ba1ff45128059151a030c51c800714b6015435b833319660d7c4fb405b8ffa016402a8027000a0dd42c780772a51016600280d300aa009c14e89dd0216283c5258007065e296a02ac00514fe034c02a80df0012195c0028007004e055c04981a3040a2fe41708229061a1f3c05993372a51015654380c3000e59c40028db91529009e003800504560014013800728f229a454a8a5b018628e41c88059141e01544fb82512b16305c0a38c1506a626f420b8a7f0c82233c92986ae80b300140138a69000e296c0618a39152a308c0ca881d2b16024460a8a7e80ab07dc01380070186001402a8a7f0caa0d641aa881d029a048c0e383f9251a16240758b2080ab283c16981f7000a2a541c8800701861a3401f841b08761cf432b800929b20da201fc05d1519009e00380c3000a1b2435b80691519001e0038027012200fc4ee8a0f0d922dd4534804d0ade0552026c005152a0b9c525403f800e009c061803f043615f43648655187e024400f8b7507520bd433f825b05da1032013c03f13ee001c3648b75000a2a5453f804d0afa4a945078da1150e195c3928f3f004e03ac1d4823f0079013600386c9009900fe00386c9061200fc026c1550ade037a01fc0070d922dd4184809102aa15bc1544007800e00fc06f86b7009a04d43fe805b075d) (ReplayFast.packedGroup 6 0x2bf433a41c9860a0872052c2e527de02940e541c78936596a040c081005d064e1fd8192837f09542b041b98dee1bc43aa848a836b03f49fd8ebb2b3104861d0875b03c604820d2c6611af506662bb83f1033211020d1cebb033e198c220419f8e0e1a7c9e1419d96aa094c6f88aa4815702ac12d8564833315dc1814195aa622b520c7c0fd073256620c6c26d05860d120c5c3d91fd906261898317038a03aa0a7c5af0b5212ec0a7412ba66e00f433f8691025502ce2e585f70c1a4fac27a80b282531aec32a876d03d60b1435887bd02521a0a0c3c6cd030b196c6ef40a98d9a02a20c1c011084102a60e28c0901521a2a095d59906c504167258ba1154901ae2da806a806f00dc2d440e982d2461a028c10513b900ee893817b198100ce01980e90e6a0142019c03b00661cc4095405d978e01720abc6bf02ad015606284370032145418382c700aa09f40da87bd2dd603949f5417983d60aba0b8c1710b7e18da0bac5bb0b4d03262b680c8811702ec045400b8cbe002c21f822c82e712c412140038006075a0b1c669086901fe03f80d882bb2cb418f40c9885203220abc31d045d055621680d8820b041406c414da68603620a5ce1301b105262bf81b8828f1b34104414189820fb2016c02d08e104f635f82ce8273197c9f940e98b0e03a209ac6b9030904be35c8138825b197446f4077865a01da094c3d3070d02ce06f87b8800f001c0594123800e563208fc007055903c600380f0823b001c143410b800e1a82079c0071fbd03be00393a681d7001c19d40e3800e2062070c0070671037e003881a81b3001c54840d7800e1b9a06ac0071522289453a8ee713ed009e01386aa8197032ca0840cf8db200642c6921081171c24045870680d3001c8cf80691c3d03360038a9114b651e455f40cba81a13140529297240e4da2064d1e71c1610c408f8b3881874cdc38094648183067c41240bd8e4a195c384942b0e0e4c3ca1040bb8cca4a12047d0cf05b2023a05bc4b31e59012e0258870816702e48c48095055901c60598863008a01c408b8d58808b01147cd40b390da21548098295065102b63e480ac816331bcb8d80ad8a4621c2024c38b23ca0edc440884b04b23f4a000cba105b601240008870815305d433d8ec0814b021ca7a40a385b220a204ed1391561026e0af809b018102663228cba80571b4c015409785320722049c1d3252502463dd86210f79023e29388f0811b3be489a809715e5022e1258245016200f4249849d085502065c781c880fb161c15596fc80ef0714026828080d30d5c40f4065a4ee0b741914063a4ee079202dc36705aa23a447388c311b20be41a088671a2d016603286b90caa2f7c02d806300b2436a032c6b90caa2f7c031872508122eac37d807680b30164aea85c32565018e031818700d1018e35c840900b60194628843300c6082c0c7407780b61ae42048c510866018c10586b080d3016c2048b6900b21ae432a8bdf07b6019498f92b310d64872032c6b90caa1024842941d03de0f6c032843702ba0ffa032c05b0d721024628865517be033c0c7879f1cc5016e35c86552676161ca0e840918a22f7c02d90850e6a01940df818b0312063462494a700d2152c8f890c680d33f9c13d836080cb1ae432a8bdf00b61cd499d85870b0a102478c830b00c901769f5823080b71ae432a933b0b0e16142048bdf00b60c2c02e81fd00cb02242a591f12aad018ea0e84090d7219545ef81391756137cb97405d8d72102462881bf07b619545ef931f0d1e152c56a8bab2a05016e35c86550812314478c818d2439016632d830e80af1d843de40558032089c1c081e9007a5bac0724053a3ce023a028c58705fd013e0ee8b7c809b03fca0b404387222d1c5d38c168083046c8a2403f85a6425201dc6cb081215fc28a8033090e070c00d40338afe40fc7dc4031a46e326cb8a402b83863eea013c78101a9007e7728070801f0aec4914007800e003c0158057000e007c4ee9753000a2a5400780270056020450780430479007e0028a69001e009c0158081009a283a007c007004e0014007801f01be20747b6401f800e003c0138266801f003c01387fd000a296c003801f03c254a200fc0270ffa001454a959f000e162c5128a4b17465d4c50783671181003e01387fd01be0014ac5800728f204b40324007800e009c5258a39000a29d454a801f001e27dc018858f0afa296cac580df0ffa28940198081151a359c0284033804e1ff4512801f0062163c0078005204d00c60138a4b13ba003c4fb801f006215d4ac580071472296c8698a7f14ea0a8c01f8a0e8063001c53a8a39004e292c00789f713ba0a8c507801f000a2a542ca80df03320204a3e400f804e00c4007802b000a1ff41ef83ae801f00ac018801f000e009c0028a950aea003c3fe865d144a1f3c16d89dd14b6027cac58a4b015e48f48dc88cd11a6172c5b288b7253a583c64a84151f0e479a018c02701be007c2c780050afa51e4013958b14b629a405c8007149602bc51c8a75152a1b140188a8d28fa19743fe8a252b3e01546ae825701462564493894b21fa14dc76a8ffb10c60f5c03840318d8a009c0028a9500623d0c20b81468063001c077401f807600ac00f803313ed007e01387fd003e00ac512800714ea06b41698a39000a2a540138a4b015e)))) (q (q (q (ReplayFast.packedGroup 6 0x3d63e989a316aa392c4d7883d158226944b9895b03ee009419e8a870f0603d4096810187263d1207ac1f70e32034c60b91150341035608d966880ab283c059801300aa1f544d289a316aa2b0468c868d14b603546f880d30c8a4454635405580aa046c11f404981a65642012ca252b3e0b541b38b4715623a945d0805b250e0fdc1dd828b05d222e415f8021004a32647e1804881ab05e452d40b394ea2a3406a90270026283c4fb86a5144a1f544d2895b17720404059814b1e9a1f1c62d83e105f603d409840b38faa26bc41e89ad12a6268c5608b55134a2ee44ad80d5204e289453486a513ee004c5078711016628e48c58131150e1c640698bed222a0114082843d1b8504c632e87612342067c2e18230816702cc5344101acd2035600980d506963462036c65d0ec21c2435f851500da1ef4080930681ab004c2dd8a0f13ee1a9452d87d501aa26940cc814b24fa072c3e38c5b06ca0f8413a817300be394c2a680fd0262187c2d441998faa268c5aa8ac1141e03544d280130b761c440b98c5b02f3034c1698c170aa2323a0b9c7611cce4fec8d080bb290e5522096cc5b150e19bc3368783047a069c1f283ef154a22bc47982390371046e360821d1b4a10e442b834702f25b3a07ac05f1ca6170c2a540b38d7e15b41608da510ae092481480b280e700840d482b71e260bf41e082d902da222403940558afe1454360801900aa121c202967280cb01940f240c787360e8c10040a78faa26ac41c898f134a256c13282b90cea1e6410384551bed01b628a86bf0f71004e06c8a4b14ea004c053800500d9029e0028a0f0d1a004c5468a950faa26944d1895b17720c445aa8ac10536252406982d325260eb45d0810d10aa00d4424889f209a0792036c7d5134a268c5aa89ab12d6089454a8a7f285a1fdc4c387f50c86084a009c0d9149629d4009806d141e1f5c4d5890b134a2ee45b2895b147202bc534820b06220f3406d8ed503da1f1c3239119062901be534806f152901b65258a75000a004c507806d0fae268c5aa89a517722d9454a8a7f14d2492c725820b03a101b600987d7135a21ec4d28bb916ca283c2268a6905a601b405381f7063a3e444ee40a794d22a543eb89a300df51e407a8a5a80db1f5c4d28bb9135620e45b28a6913ee1a94188827505ee3cec6968283051a01bc3238ed521fa2e0c13083148027004c06c406799a232fc8c68293219d004e5258005002501062d4803f81fa394c0da4013802629d200acc5d0c6d004e00a8a0f007e180c3c68a39015e29fc32187d319da26944d581ad034e06bc4ad8b6503da242c3e483cd1e6a008c420891b03b645c408d907b002500fe00a8a0f0082019c54a8a7f0c86153c05c87d5134a26ac4d1831112d62d5456083cf05a623c42918c4f075a00fa033c01514fe190cac580a7141d01065078015089a277453f806d0c861f5c16989a5135a338c79d895b16ca2ee4188917310f6148410f8f35035a06bc4148841002e031c4268ac7123a14e200ac0d9000a292c5078203008200540ab812d0fb226945dc8b6512b629d451c80af0622019a096c7610d8204b40d2819880cf27dc35290651e9a2cac7be918b215a12d41348314802b283c02080b914b629d4ac582d3002a28e405787d724a226944d5895b16ca2ee485088f1121614dc323806f00ce05cc18a81af215a09a433a40158406283c54a87610cba010405c844d0d7e163428a801500320314243843306fa37f4209401585a629d44fb86a50fb226944d18bb911e20a3487e8f99108200545a181d90339080e0208a0f0486080c543424784b62ed2101ca750aee080c51285e103c1090e5078a5b18b60282020c00501b2292c53a82430082283c211876113ba02bc51c806d05461f5c4fb89a50d8204b40d28b651e860f541f8853927c657ec2a9404194ea283c1218603150e277403685e1155e28e402087d68487036411fca0f14b6277404f80d31b3e1f5a101c6450fb226944ad8bb90622080c76e423d8ba61d545db4041934a256c5b28bb9194e1e0c6c98041235508de201902c8317062c8664231ad9e08c207ac51f16aa392c07a42319ce2510c2d4422f8d8e308208fc54f13462d547768ab10736172c08f422d8b4e16a491195a684531b1c32e82c08427051426c8212814f0b4c671403f90de2a94053803e8423427437f802d1a3505ae3eb89af107a174c2ea939502d5074632187d713462d544d5896b134a256c1e78311042221647ba80a3035e0742113c16906d60eea108c6430fae268c5aa89a525320c446718c4f154905ae2e985d5109e00d443988bd03fa05ac303901318dd06862e985d50421000e00181a119d904de3eb81371345086e35f84390d61086638d8c930cdd085e8998851280506ae322871b035619ba109d3950635084601a80e9117a07f208fc9a513462d545608ef90002025405c811e841f1c6c64d866e84175cacb7b42099e7a1852102c2d506ce41f463d4203994e1e0c3ae8caa8403445c635413796aa2b046148137064507f61df9261077507d60868b6b022107be1f58af083cf246c0f341ed92b62d9447882f31655079e0bd850323a21e620f1c24d10b1028e16b80a2832712840c941e18ac2159421f8ae12e05075e24c85ad036b06d4081939c839f152c81985ac839b178481a85a68397) (ReplayFast.packedGroup 6 0x160c20e85471eae065c04281bc802f001c00680230d6a195400b89dd144a0d9c16a907b166e292c02f91e8802f15dc00b403393462b04a9b4017848e0c02006c0d9152a283c53f800d237a2a1a006ca7f000e008c39280330cd6195c889803d0266012c00686030f1a292c52d958b0fae3e9c4d289ab134626b45b2890b16aa2b0443d924b109e20b442a89411242210400b8a392ce24154283845707c62d9a00bc007004619ac01d844d1496180c0fb8051002e27744c9960f1f4612c42db40518a2a033a025c03f0cae17842d485bd0b7e051c01d4033952a03643c68a0f004a07dc01d400d81b22a540038023001a1f544d18b550b76305ca2a85cb032e16a411b9548801b001c01180330c061e3400687d5141e26bc41e89a316aa26ac48589a5177229fc51c8a5b144a567c0129671064a37c4943918f18f607fc577400d800e16ec01180330ad643742f0800d0096061c079404b8e6a04943d7400d8b7615ac2f081970459001e06c8a69000e008c0069027144a0344b344007952a59a4006804b141e1e340fb80250fae268c5aa8e4b149626b443d8ac100461ad432a854f187e25e401e96cf020616a406985b117421fdc1698f73000e21c2025ca95004600348428655028e170c0fb878d141e009407e8d550b5101060f889551ea90036006803b81a6042a006c0d9152a29a40068a4b14fe1e343eb89a316aa56dc0fb87d713462d549258a0f1582153c06987f905a60c8c0b58c8e801b036454a800d204e289401187d501be268c5aa8b51017a1cf43fa87f70b960e0c01f8b79018500ae2e1802e801b59a4507802301be1b3454a8a6914fe1f4c4d289a3177223645aa92992496392c01a88b500ca034c6458041150e1c94015840b080600343668bad058e00ec017400da66e1b3432b87250126051c0c2939d001a5754221402b8d9a10242b6901701da1cd40158fbb005e0b4410a9498808322cc1108a86807703f42e1942280470364009ca75000a00ec53f80130faa268c5aa80fb1529004e01d8a7f0082004c54a8a0f0faa268c5aa89ab12d649cc32183cf181e26945dc895b0f1a29a47258aa50046012c52d80511e8e149429380731049008e3ea89a316aa26ac4b592730c860f3c725885511722a9447a8859135e20f44d28bb912b60084011837302d20a240d68d3d16920bdc39080a3078a3342025c7d513462d544d5896b24e6190c1e78e4b154a21944d7883d134a2ee44ad852b00960dc40d79391232e49f416c902124c9012e3ea89a316aa26ac4b592730c860f3c7258aa5134a256c425891d03f2153c3ea89a316aa26ac4b58643079e2b044d292b90f920e443fb804b191d0196acf918d01a901862e0872703ad014632188f121420b6454a8a5b019a0f9c8674041800a00ec53f8643152a283c02881f70c06004c3ea89ab134625ac5aa927300c2363437487d5134a2ee44ad8a0f0f1a01cc0328a5b0b761784020802480cb190c3ea89a316aa26ac4b583cf24e637c403240738c860b5c0d391a922320bdc5948671022e02da032c7d513462b044d28643011e37ac169810711e1018653f8a950faa268c5aa89ab12d60f3c4d28e8d084e2edc3fb81450bb6386404740558f920b8c1f390cf105a2a9448c8825091a0f42028c03b14fe190c54a89f7141e180c00987d5029626944d589a3135e256c5dc883912d62d5441e805500a2089464140518dd229fc4fb86a5169212cc32183cf24e61c4450786030a561e340288a2500c237c452d85bb0bc206d42d44061905a260c3908371056e49948cb8073017e081a028c05106da3cb202aca7f0c862a541e792731d1a109c5db87f7206e051404785da8077001401d405186de3d3a01dca9500260154507868d14ea1f544d289ab134626bc4ad8973131e2d54560883d014e0184534912100a207dc0328a391292392c01a8855113e034c169910f00761fdc3c7806280cb29a41148a5b01a62f3a028c05514ea1f544d18b5500c229a489089a512b625cc053865d135e20f44d689531356242c4c78bb90f1a004c507852b13ee1a940328a3901ae056c15980f514b601442b881bf082e13f415e829b1c9603a41e0837315a5014651c89f700a2397475140f5a242173c7fd91b517fa45ec4278855128205ec7f585b880cb01543c695270faa26944ad897313462d54053801303265682030c0550faa268c5aa8a0f00260184032844d020a0d3407a41058b76180c52d8113039903d60fb85bb14ea1f544d2895b12e6268c5aa80a70dd22b0446c8bb90d1a25246f88035113e22d406a8c6901661c440319292814f29d43c68a872946054c0d88cf520a20a3c26b84a7028a05da032c06103ee004c2dd805514ea1f544d18ac116aa26944b988d91772256c507868d0a5628e41a58a5b069a029c37489491be200d444f88b501aa31a405980d30e22019494940d5944a567c10240a794ea1e3454394a3078e06c2030c0130b76180c02a8a750faa26944ad89a30f1a283c29589f70d4a549c6b58c69150e02cc388814b1e9a49f406a87c50f8e044c2c1857f04ea2e744ee8a39022e01841f780a721dd03564fb8a750026052c7a687c707c20d6c13a4055952a29d402a8a8c8167399c4c040938f724c3c38340158b76005202ac0b30d82283c009805514d2035451c87d313462b0407a8093052d)) (q (ReplayFast.packedGroup 6 0x5034a08857103c240cc2e185c12a6a2c640d19207014900d601a80008077001c2dd8836802f001c172803f002d00d600380870b0e5bf42a485c30b820fecacd802e8033001c00082e514ea2a5401d86030592009c5258a8718b6006451c80af0fa626944d1895b16aa329c336871b01a6463453f80352b162af46b74019952a006406280d3146629fa01dc007001a2a5405c800105ca0cf4534803b14721f4c4d289a3135e256c5b28b55158220f472580d316ae2f3c3fb8ba128f201c40118a4b21e202c425a92370b6a44cc021403b800e00345348a95000202e403e8a4b01a61f5c4d289a3135e2d945aa8ac100de20f460b8e4b179e1fdc5d0831d0b9601c474680b1007e154a01ac6c10bc215dc0554027800e0b9409f803f2986005e2d680170932011a012c37f000d006600386c11cbe009c72980188047032c00340218d96383a000c00500022a3454a8a250faa26944d188d916aa2b0482c959f05b63d049588ef907462e844278035110a22d416d810f030208ec12e80211fad00065128001152a008c16d959f026d008e0008a25152a29d40128a4b0076180c3ea89a315822d543c6868d05b601240b380228083004409d9041222100ee54a87d513462d547528a6928f2392c08f4025944a2a5401d8a390faa268c5aa89af107a26944ad959f000201040038603144a1f544d185bb106e0092020ca951d4a29d453494791c96089c0208a8718b6083c04c804a80772a5453a878d144a0004346803b00a60d2cac587d713462d5456082db20a60122029ca95144a00043eb89a316aa2b045588ea50e7a51e410d81d304bd00ee51280010076007400a403b952a00eca3c8eec807700ec0034025804a2772028c0df07120562012c0250045012e04e884880930b6c0634041800e1d8432e8e9d00a604e41ea84a10d820644589403d800e19544834019800e14542c68077065a00641378487098e1ce2013c0070a2a1afc2c6832d0032031497f813d086600f4ba080e4802b001c28a86bf0afe0c1c8f385bb059a009c41b8543029206ec0758015080a03bc90185e704ee0fa201ed3eb111e00f200ec0070a2a1afc2bf830723ce0b242dd80150a8e0b3401385e7060a00740a481e927d6066c1638273012100ee02c81c902ae0324203811b0245000600280008073507c003400194fe2a54acf800b000e2a5400080f3177650ca019c7090e0e01eca1086cb261d00060008a7f144a2a5453a8a5b0c861f544d289ab1346256c5aa8c0f1d4a2ac42e594791d1a00e4525958b0066339201cc0070b7605d4250849902fa47ba019c2a50c8625acaee82e307ce0bbc192806703de0152013c0070afe025a011c39b05b62d545608ea5222e2e840114001800229fc54a8a750c862894301854f0faa26ac4d1896b16aa2b0419283cf05b63a94011c3a30bb5007600381c1036e40fc04040018a9e29fc5128a9514ea29a4acf864305b604843ea89a5134623645aa8ac10fee2e848c6839f25623be401a884f0002023445a88850792043c83c8b4e80271704846400d85e2001e06c8a0f0026292c003801d14b61f5c4d7883d13462b045aa89a517722a3416980a11922043411a834d0722491460c9293024e3244006868d069a2524949914d10b1004e009800d00b21f544d18b551582007411a80070fe2305c07180490b9651e40ba85bb0b0612da00ec235001a001c54680130faa268c5608b550fe20e4494987f720a2074c39e8a87027250240849528801b001406c8a95000e034c006401b8bc2535200bcc692cba00f2006ca7f00172d745464007800a0364011800d0d6a195400380170066002c2f38103003631a42d785bb00e5006e08185e70072008c28a8c690b7a16fca6187350b5e007400d806d025e128a00ec6b5058e070c02b89b90d15002e01986b527d600ec00585bb0b7e530c39a806500f200f2005c03b003a4fac00586b50caa012c01e80e100a2010401385a90b4e03f4111405183d624ea025c6b50caa143c2f180510b52421407e8075005d00ee9f586b50caa145402e851527d61ad432a803b003604bc119804100ea00bc07e90cd009616a201dc05927d600ec01e812902c21c9439a872f031500ee9c785e3038e07a4aa440338d6a195401d80330bce040c02d8c690b5e01ce2df819480b705bc08185e700721ad428a858d026a05c431b93370e6a16f4a61805b00ae3372019c03b0d6a4fac0198065007a01cc2df94c30e6a01e616187bb0c561ef2039d3eb0caa1ad401e800b00a2009e0398027219901ce35a86550e6a261404840658d6a195428785e300a2017603a94c280b709dc0c640518caa16a42d380fd032900ce9f5803b0d6a195428a858d026a00cc11980750082530c0178171219a012e2f184a28067163428a86b5018a006421b8487007a07ac09482c50d020472005c6b50caa178461f80330016012c0818c69029e16fc3b08725033d012e35a865500ba04aa019c6b50066195461f85e1069625e401e810318d216bc2df94c32a621cd46cc40338b7615ac6268542802f2a5400b8a0e804b00cc3ed4017801a1a3400380230f1a005c52d8a252b3e00941b38b471d4a2ac46f882d51742016c94383bb05620ba48f28c6b110e012c4ee87d7134a2ee403c8dc121260302025ca5b0c0602e401d816d03ea292a01dd0850b76) (ReplayFast.packedGroup 6 0x3442a88b9109205940fe400d82be050cb78800c80371f644d18b5500062d4454a4013952a001c525800b13ba1f644d18b5500062a1c0808a75134a256c6538c5b135e20f44d6895310f629a405a8e4b047a086400989f710aa2a9448d88491e7a060c7d14013952a07dc06987f70ff21d5c0d040038002002c4ee8a75000e292c3ec89a51356263c4d18b550006008c00e8603152a2a344a489af107a2d9400989f7057a006c52d958b04a637c442a893f004a05ec6db81150b6e35bc0f3402582ca44941e0401b8cba00cc1a5801b01ae00a412281f2802719740008a9501a6004c3fb87f90e7a172caa594c3005209144be85a3008d008e53f802181a601fa00eca95000e292c00587d913462d540018a8d135e20f44d6895314d202d406989492242392c55287f7077e0aec3c88208800700040018015804a00a400a40038f1a0004374800b0fb226bc41e89a316aa2a5453480b51c9600fc0018a7f003a0e0c01b80390042126407c401d8fee30b46354003952a001c525800b13ba1f644d6895313462d5453480b5177a392c4d7883d135625ac4d28b6512b629d432192732b6e21544168aa50a9e22e4481801d13ee000c627806b1daa21249328924803b07dc06981fc803305fc1d24015806600fc20f8024800f00140038a8d0faa268c5aa8a95002a2a1c0699050802b00540118000802b001c00294e4801f034c5ae40078032003c543800b13ba00140038a9514b61f4c4d18b551582303c6f8801d13ee009c06980151b1e027c0ea9245174228e43ab82df08322bc2013c0052cd1007600589dd0032003c0038a5b0fa6268c6078ac1000a2a543468a8703ee034c1158d8f013e4914194801d0eae0b7416f8a39083209c200cc00f000a50cc54a40138cba00cc00c81e929b5001e000800b004e014402d88570026197c01c80068047197402d400f8002003c01140278066016c02c80510cbe566401640238066018401f8039008e5b5c01e40178066018401f803915b6011c11882450055003e000800b0066009c0228061007e00e4017835d006a170c910400b801e000401980050016487453f400b81a62a5400b800a801f005c54680b90faa26ac4d189af131e2d5441e800f13ee0af401184e31b6e134c0188a5b000a2a5406989491be2306489381188063005c54682bd0a9e001454a80d31292305c1df917b0c12176a011c00f13ee005c3ea89af107a268c56089ab12d6269453a8a8d00021c44a5a871d0e3e008c1c180d3071a0e3c01d8a7f0c8607740188cc517a6296c3a3842503c639f201dd1a100d100c632180f11989008e00b8a8d057a000419e8efd224e00ea007c1f7002e1f544d7883d13462b045aa89a512e62d944ad8a75151a02e40008033000a2a540698949182e029c5ae87f7174229fc39e80490046296ca3c8df11832012c42c884f1496224c44e888b0222018c0b6910f001e0efa011c001002e1f544d28973151a268c5aa895b000a2a5405380d316ba29fc3fb873d009226bc41e8b6514ea00cc1178023147200c4525801b21e200a402640498cba00cc388805d27f602ec045930b009255ba026c05f009900b60169389039d017638880b32969016e01987ce801b003410b40078422001a02ccbe5000d015e054800680ab062400340539776001a028d5bd000d0136106800680970b240034049ae82001a023c151000d00b60168006808b04fc0034043a7de001a01ec0ef000d00ee00691328073481c0034037973e001a01ac089000d00ce172800680530ddc003402186f2001a00fc1c5000d00660db8006802f001400380210032000401d80290caa1ad400f8907002d00a600080190faa26ac4b58007152a0b9401480352a690086003800105ca00640148021006e00cc32a86b5007a0142019c00700020b9400c80290fb6268c5aa89ab12d600dc06f8a9501a654d43fb86570e7a00ca00bc39d006e530c1cb8017031e508a01bc0070e4a1cd41bc80fd0106037472840359af2001a014c007065a07140268038803f1b2c32a803d003e0096a6180168043001c06f807705ca00a43928657004a00fc01080332e8206cc9ce4029800e037c365807705ca007c32c865b01fe5664016956f1a364c2cb8192071502050401b401f800e1b2c1198907240e00bc07e808301ba346a00cc01914ea2a543ea89a3135e20f401a8a4b003e02bc01880d3149628e44fb87d5134a256c02289f70faa268c5aa87f90b961fdc39e8a39158226ac4b5890b134a256c0008577005215842b28417087e0254b818459065200940fd816280530004a9a80430052006a022d58b1ade589c0234031801a292c51c8ac116aa2a5405c8a691c96034c5e78ba10fee01c405680da803f00d453a8019152a00c4069800d13ee1f544d18b550ff2172c3fb873d1582075428a858d149626bc41e89ab12d626945b2895b017205c4021815714b60444023815519fa01141f5801e808f180c00085b1002e2a1c65381ab2289010e00389f700020b9453f9535009e0094729803f27f6025419f4031801a00d45258a750faa26bc41e89a315822d544d28b65152a02e4000833d14d2392c0698bcf17421fdc03780710162055c2da80430b6629fc0189132806b00ec0038035010e00643ea89a316aa26ac4b58a95000229a40698bcf0fee1fe452d873d0b96))) (q (q (ReplayFast.packedGroup 3 0x419e8a950fb226944d589a312b625cc4c78b5500062a1c0808007151a053471094a302a606c467a82410031001e53a800714961f644d2895b00062a1c653878d001a27dc0d5801300222122009c78d003a2a543ec89a316aa000c543913901ed0046005878d001a27dc009801b000e292c4ee87d9135e20f44d6887b134a2d947d1801114720d2c52d80d30221007600689f70026180c00d800b13ba1f644d6887b13462d544d58839152a0e546f887f70ff2296c020834b1471003654a80071496002c4ee87d913462d540018a87020229d44d2895b194e316c4d7883d135a21ec000833d03ee034c5d087f9041e) (ReplayFast.packedGroup 2 0x2ec4fb81d51fa2013c0ef87c705be093404a815d050a0f0c14f40078006004454a8a7f000e003c54640078002000c0038a7f152a004c54389452a69004e0058001002e00541154011800200cc90e400d80160004019815f071e026c1dd836500be0152003c01f0d9a015c0738735006a010a001c00514ea)) (q (ReplayFast.packedGroup 1 0x1f644d7883d135a21ec4d18ac116aa26ac4b589a516ca29fc54a8003000200cc069924b1916305c00687f7174221645528a870e7a195c00480530116) (ReplayFast.packedGroup 0 0xd9000a000c0088a7f0042002c4ee80071496)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438096 : (runProg 6 (evenMask 217) (s2438096,get4 s2438096 0) p2438096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h27 h28 h32 h44 h45 h52 h58 h59 h61 h62 h64 h91 h105 h122 h123 h125 h126
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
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
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3935 u62 62) u126 126)
  have u66 := (R (R Z3936 u62 62) u126 126)
  have u3 := (R (R Z3975 u62 62) u126 126)
  have u67 := (R (R Z3976 u62 62) u126 126)
  have u8 := (R (R Z4011 u62 62) u126 126)
  have u72 := (R (R Z4012 u62 62) u126 126)
  have u109 := (R (R (R Z4138 u45 45) u62 62) u126 126)
  have good : Claims4 f s2438096 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3246,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z973 u28 28) u52 52),Z4053,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1725,Z2433⟩,⟨⟨Z457,Z3443,Z457,Z457⟩,⟨Z1105,Z4157,Z1105,Z1105⟩,Z1848,Z2586⟩,⟨⟨(R u109 Z619 109),Z3645,(R u109 Z619 109),(R u109 Z619 109)⟩,Z1297,Z2028,Z2739⟩,⟨⟨(R u1 Z804 1),Z3816,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1533 u96 96) u126 126),Z2261,Z2853⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3317,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z997,Z4086,Z997,Z997⟩,Z1754,Z2469⟩,⟨⟨Z487,Z3508,Z487,Z487⟩,(R u71 Z1148 71),(R u109 Z1895 109),Z2621⟩,⟨⟨(R u70 Z667 70),Z3696,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u27 Z1339 27),(R u57 Z2072 57),(R Z2777 u62 62)⟩,⟨⟨Z849,Z3854,Z849,Z849⟩,(R u27 Z1552 27),(R u109 Z2306 109),Z2890⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3351,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1035,Z4116,Z1035,Z1035⟩,Z1789,Z2488⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3564,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1190,(R u70 Z1946 70),Z2680⟩,⟨⟨(R u7 Z703 7),Z3746,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1450 u61 61),Z2161,Z2808⟩,⟨⟨Z882,Z3885,Z882,Z882⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u109 Z2360 109),Z2910⟩⟩,⟨⟨⟨Z424,Z3410,Z424,Z424⟩,⟨(R u6 Z1071 6),Z4141,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1827,(R u121 Z2529 121)⟩,⟨⟨Z572,Z3602,Z572,Z572⟩,(R u57 Z1234 57),(R u71 Z1991 71),Z2696⟩,⟨⟨Z746,Z3782,Z746,Z746⟩,(R Z1479 u125 125),(R (R Z2217 u105 105) u123 123),Z2833⟩,⟨⟨(R u27 Z913 27),Z4032,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1693,(R u109 Z2409 109),Z3097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3259 u123 123) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z979,Z4058,Z979,Z979⟩,Z1733,Z2444⟩,⟨⟨Z466,Z3470,Z466,Z466⟩,⟨(R u7 Z1118 7),Z4161,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1852,(R Z2592 u122 122)⟩,⟨⟨Z633,Z3654,Z633,Z633⟩,Z1306,Z2040,(R Z2748 u125 125)⟩,⟨⟨(R u65 Z821 65),Z3826,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1537 32),Z2265,Z2857⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3321,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1001,Z4102,Z1001,Z1001⟩,(R Z1768 u3 3),Z2474⟩,⟨⟨Z501,Z3514,Z501,Z501⟩,(R u71 Z1155 71),(R u6 Z1915 6),Z2630⟩,⟨⟨(R u70 Z674 70),Z3708,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R Z2086 u45 45),Z2783⟩,⟨⟨Z856,Z3861,Z856,Z856⟩,(R (R Z1581 u91 91) u96 96),(R (R u109 (R Z2325 u105 105) 109) u125 125),Z2894⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3372,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1043,Z4120,Z1043,Z1043⟩,(R Z1797 u67 67),(R u57 Z2497 57)⟩,⟨⟨Z554,Z3570,Z554,Z554⟩,(R (R Z1210 u72 72) u96 96),(R u70 Z1951 70),Z2684⟩,⟨⟨(R u71 Z717 71),Z3757,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1455,(R (R Z2167 u105 105) u122 122),Z2813⟩,⟨⟨(R Z892 u66 66),Z4018,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u1 Z1649 1),(R Z2381 u126 126),(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z433,Z3417,Z433,Z433⟩,⟨(R u6 Z1077 6),(R (R Z4145 u62 62) u126 126),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1833,Z2541⟩,⟨⟨Z577,Z3616,Z577,Z577⟩,(R u121 Z1252 121),(R u71 Z1999 71),Z2700⟩,⟨⟨(R u32 Z755 32),Z3787,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1483 32),(R (R Z2222 u105 105) u123 123),Z2837⟩,⟨⟨Z928,Z4038,Z928,Z928⟩,Z1699,Z2413,(R (R Z3101 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨Z161,Z3295,Z161,Z161⟩,⟨Z986,Z4062,Z986,Z986⟩,(R Z1743 u66 66),(R Z2459 u64 64)⟩,⟨⟨(R Z472 u66 66),Z3489,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u7 Z1126 7),(R (R Z4165 u62 62) u126 126),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u109 Z1880 109),Z2607⟩,⟨⟨(R u6 Z644 6),Z3661,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1317 u122 122),Z2049,Z2753⟩,⟨⟨(R u65 Z830 65),Z3830,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 (R u27 Z1541 27) 32),Z2269,Z2869⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3327,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1011,Z4107,Z1011,Z1011⟩,Z1774,Z2480⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3521,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R u32 Z1168 32),(R u6 Z1923 6),(R Z2645 u123 123)⟩,⟨⟨Z682,Z3715,Z682,Z682⟩,Z1417,Z2135,Z2792⟩,⟨⟨(R Z866 u2 2),Z3866,(R Z866 u2 2),(R Z866 u2 2)⟩,(R Z1586 u91 91),Z2329,Z2900⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3378,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1053 u69 69),Z4125,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1803,(R u57 Z2505 57)⟩,⟨⟨Z559,Z3577,Z559,Z559⟩,Z1216,(R u7 Z1967 7),Z2688⟩,⟨⟨(R u71 Z726 71),Z3761,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1462,Z2183,Z2818⟩,⟨⟨(R Z897 u66 66),Z4024,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1661,Z2389,Z3052⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3425,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u70 Z1091 70),Z4149,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1837,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z586,Z3620,Z586,Z586⟩,Z1269,(R u71 Z2004 71),(R Z2722 u61 61)⟩,⟨⟨Z778,Z3801,Z778,Z778⟩,(R u32 Z1492 32),Z2253,Z2841⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z4043,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1707,Z2418,Z3211⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R Z3312 u96 96) u126 126),Z187,Z187⟩,⟨Z992,Z4082,Z992,Z992⟩,Z1748,Z2464⟩,⟨⟨Z478,Z3498,Z478,Z478⟩,(R u71 Z1139 71),(R u109 Z1886 109),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u6 Z651 6),Z3670,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1321 u122 122),(R Z2060 u72 72),Z2759⟩,⟨⟨(R u65 Z837 65),Z3837,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u27 Z1546 27),Z2273,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3335,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1025 u5 5),(R (R Z4111 u62 62) u126 126),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1780,Z2484⟩,⟨⟨Z527,Z3545,Z527,Z527⟩,Z1176,(R u70 Z1938 70),Z2676⟩,⟨⟨(R u7 Z694 7),Z3721,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1424 u91 91) u96 96),(R (R Z2143 u44 44) u58 58),(R Z2804 u126 126)⟩,⟨⟨Z875,Z3881,Z875,Z875⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R (R Z2354 u45 45) u62 62),Z2906⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3385,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1060 6),Z4129,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R Z1823 u44 44) u52 52),(R u121 Z2522 121)⟩,⟨⟨Z566,Z3591,Z566,Z566⟩,(R u57 Z1226 57),(R u7 Z1976 7),Z2692⟩,⟨⟨(R u71 Z732 71),Z3775,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1471,(R (R Z2194 u44 44) u59 59),Z2823⟩,⟨⟨(R u27 Z903 27),Z4028,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u65 Z1679 65),Z2401,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨Z450,Z3434,Z450,Z450⟩,⟨(R u70 Z1099 70),Z4153,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1841,Z2573⟩,⟨⟨Z612,Z3633,Z612,Z612⟩,(R (R Z1292 u28 28) u58 58),Z2019,(R Z2726 u61 61)⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z3809,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,Z1513,Z2257,Z2846⟩,⟨⟨Z952,Z4047,Z952,Z952⟩,Z1720,(R u109 Z2422 109),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3247,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z975 u28 28) u52 52),Z4055,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1727,Z2435⟩,⟨⟨Z459,Z3445,Z459,Z459⟩,⟨Z1110,Z4158,Z1110,Z1110⟩,Z1849,(R Z2588 u122 122)⟩,⟨⟨(R u109 Z622 109),Z3651,(R u109 Z622 109),(R u109 Z622 109)⟩,Z1298,(R Z2033 u8 8),Z2742⟩,⟨⟨(R u1 Z806 1),Z3817,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1534,Z2262,Z2854⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3318,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z998,Z4087,Z998,Z998⟩,Z1757,Z2471⟩,⟨⟨(R u27 Z490 27),Z3509,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u71 Z1150 71),(R Z1901 u69 69),Z2623⟩,⟨⟨(R u70 Z668 70),Z3701,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u57 Z2074 57),(R Z2778 u62 62)⟩,⟨⟨Z850,Z3858,Z850,Z850⟩,(R u27 Z1553 27),(R u109 Z2311 109),Z2891⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3352,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1037,Z4117,Z1037,Z1037⟩,(R Z1794 u67 67),(R u57 Z2490 57)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3566,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1193,(R u70 Z1947 70),Z2681⟩,⟨⟨(R u7 Z704 7),Z3749,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1451 u61 61),(R (R Z2164 u105 105) u122 122),Z2809⟩,⟨⟨Z884,Z3886,Z884,Z884⟩,Z1640,(R u109 Z2362 109),Z2911⟩⟩,⟨⟨⟨Z425,Z3412,Z425,Z425⟩,⟨(R u6 Z1073 6),Z4142,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1828,(R u121 Z2531 121)⟩,⟨⟨Z574,Z3613,Z574,Z574⟩,(R u57 Z1235 57),(R u71 Z1993 71),Z2697⟩,⟨⟨(R u32 Z749 32),Z3783,(R u32 Z749 32),(R u32 Z749 32)⟩,(R Z1480 u125 125),(R Z2218 u105 105),Z2834⟩,⟨⟨(R u27 Z916 27),Z4034,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1695,(R u109 Z2410 109),Z3098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3260 u123 123) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z980,Z4059,Z980,Z980⟩,Z1736,Z2450⟩,⟨⟨(R Z468 u66 66),Z3472,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u7 Z1120 7),Z4162,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1874 u5 5) u45 45),(R Z2593 u122 122)⟩,⟨⟨(R u6 Z635 6),Z3656,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1307,Z2042,(R Z2750 u125 125)⟩,⟨⟨(R u65 Z824 65),Z3827,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1538 32),Z2266,Z2858⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3323,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1002,Z4103,Z1002,Z1002⟩,(R Z1769 u3 3),Z2475⟩,⟨⟨Z504,Z3515,Z504,Z504⟩,(R u71 Z1156 71),(R u6 Z1918 6),(R Z2641 u123 123)⟩,⟨⟨(R u70 Z676 70),Z3710,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R u27 Z1348 27) u59 59),Z2117,Z2785⟩,⟨⟨Z858,Z3862,Z858,Z858⟩,(R (R Z1582 u91 91) u96 96),(R (R u109 Z2326 109) u125 125),Z2896⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3373,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1045,(R (R Z4121 u62 62) u126 126),Z1045,Z1045⟩,(R Z1798 u67 67),(R u57 Z2499 57)⟩,⟨⟨Z555,Z3572,Z555,Z555⟩,(R (R Z1213 u72 72) u96 96),Z1952,Z2685⟩,⟨⟨(R u71 Z720 71),Z3758,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1456,(R (R Z2168 u105 105) u122 122),Z2814⟩,⟨⟨(R Z894 u66 66),Z4020,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u1 Z1650 1),Z2382,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z434,Z3420,Z434,Z434⟩,⟨Z1079,Z4146,Z1079,Z1079⟩,Z1834,Z2560⟩,⟨⟨Z578,Z3617,Z578,Z578⟩,(R u121 Z1260 121),(R u71 Z2000 71),Z2707⟩,⟨⟨(R u32 Z758 32),Z3789,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1484 32),Z2250,Z2838⟩,⟨⟨Z931,Z4040,Z931,Z931⟩,Z1701,Z2414,(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3296,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z987,Z4078,Z987,Z987⟩,(R Z1744 u66 66),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z473 u66 66),Z3491,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u7 Z1127 7),Z4166,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1881,Z2610⟩,⟨⟨(R u6 Z647 6),Z3663,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1318 u122 122),Z2051,Z2754⟩,⟨⟨(R u65 Z832 65),Z3831,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1543 32),Z2270,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3328,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1013,Z4108,Z1013,Z1013⟩,Z1775,Z2481⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3522,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,Z1170,(R u6 Z1924 6),(R Z2646 u123 123)⟩,⟨⟨Z686,Z3716,Z686,Z686⟩,Z1421,(R (R Z2138 u44 44) u58 58),(R Z2800 u126 126)⟩,⟨⟨(R Z868 u2 2),Z3868,(R Z868 u2 2),(R Z868 u2 2)⟩,(R u32 Z1589 32),Z2340,Z2902⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3380,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1055 u69 69),Z4126,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1806,(R u57 Z2506 57)⟩,⟨⟨Z562,Z3578,Z562,Z562⟩,(R u57 (R u27 Z1220 27) 57),(R u7 Z1968 7),Z2689⟩,⟨⟨(R u71 Z727 71),Z3762,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1465,Z2185,Z2819⟩,⟨⟨Z898,Z4025,Z898,Z898⟩,(R u65 Z1670 65),Z2390,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3427,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u70 Z1093 70),Z4150,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1838,(R Z2566 u58 58)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3627,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1277,Z2005,Z2723⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z3803,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,(R u32 Z1493 32),Z2254,Z2843⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4044,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1710,(R u109 Z2419 109),Z3231⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z3313 u96 96) u126 126),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z993,Z4083,Z993,Z993⟩,Z1749,Z2466⟩,⟨⟨(R u27 Z480 27),Z3500,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u71 Z1142 71),(R u109 Z1889 109),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u6 Z653 6),Z3689,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u27 Z1333 27),(R Z2061 u72 72),Z2760⟩,⟨⟨Z840,Z3839,Z840,Z840⟩,(R u27 Z1547 27),Z2274,Z2886⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3337,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1027 u5 5),Z4112,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1783,Z2485⟩,⟨⟨Z528,Z3546,Z528,Z528⟩,(R u32 Z1178 32),(R u70 Z1940 70),Z2677⟩,⟨⟨(R u7 Z695 7),Z3722,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1426 u91 91) u96 96),Z2154,(R Z2805 u126 126)⟩,⟨⟨Z876,Z3882,Z876,Z876⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u109 Z2356 109),Z2907⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3386,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1063 6),(R (R Z4130 u62 62) u126 126),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1824 u44 44) u52 52),(R u121 Z2523 121)⟩,⟨⟨Z567,Z3593,Z567,Z567⟩,(R u57 (R u27 Z1229 27) 57),(R u7 Z1977 7),Z2693⟩,⟨⟨Z735,Z3776,Z735,Z735⟩,(R Z1476 u125 125),(R (R Z2195 u44 44) u59 59),Z2824⟩,⟨⟨Z905,Z4029,Z905,Z905⟩,(R u65 Z1682 65),(R Z2404 u45 45),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨Z451,Z3437,Z451,Z451⟩,⟨(R u70 Z1100 70),Z4154,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1842,Z2577⟩,⟨⟨(R u109 Z613 109),Z3641,(R u109 Z613 109),(R u109 Z613 109)⟩,(R (R Z1293 u28 28) u58 58),Z2022,Z2729⟩,⟨⟨Z792,Z3810,Z792,Z792⟩,(R (R Z1529 u96 96) u126 126),Z2258,Z2847⟩,⟨⟨Z954,Z4049,Z954,Z954⟩,Z1721,(R u109 Z2424 109),(R (R Z3236 u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3257,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R (R Z976 u28 28) u52 52),Z4056,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1730,Z2437⟩,⟨⟨Z460,Z3446,Z460,Z460⟩,⟨(R u7 Z1113 7),Z4159,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1850,(R Z2589 u122 122)⟩,⟨⟨(R u109 Z625 109),Z3652,(R u109 Z625 109),(R u109 Z625 109)⟩,Z1301,(R Z2034 u8 8),Z2745⟩,⟨⟨(R u1 Z808 1),Z3823,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 (R u27 Z1535 27) 32),Z2263,Z2855⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3319,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z999,(R (R Z4088 u62 62) u126 126),Z999,Z999⟩,Z1760,Z2472⟩,⟨⟨(R u27 Z493 27),Z3510,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u71 Z1152 71),Z1905,Z2624⟩,⟨⟨(R u70 Z670 70),Z3706,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u57 Z2078 57),Z2780⟩,⟨⟨Z852,Z3859,Z852,Z852⟩,Z1575,(R u109 Z2317 109),Z2892⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3353,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1039,Z4118,Z1039,Z1039⟩,(R Z1795 u67 67),(R u57 Z2493 57)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3568,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1196,(R u70 Z1949 70),Z2682⟩,⟨⟨(R u7 Z706 7),Z3754,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1452 u61 61),(R Z2165 u105 105),Z2811⟩,⟨⟨Z886,Z4015,Z886,Z886⟩,(R u1 Z1644 1),Z2366,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z428,Z3413,Z428,Z428⟩,⟨(R u6 Z1074 6),Z4143,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1829,(R u121 Z2532 121)⟩,⟨⟨Z575,Z3614,Z575,Z575⟩,(R u121 Z1249 121),(R u71 Z1994 71),Z2698⟩,⟨⟨(R u32 Z751 32),Z3784,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1481,(R (R Z2219 u105 105) u123 123),Z2835⟩,⟨⟨(R Z921 u3 3),Z4036,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1696,(R u109 Z2411 109),(R (R Z3099 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z3261 u125 125),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z981,Z4060,Z981,Z981⟩,(R Z1741 u66 66),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R Z469 u66 66),Z3479,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1122 7),(R (R Z4163 u62 62) u126 126),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R Z1876 u5 5) u45 45),Z2594⟩,⟨⟨(R u6 Z638 6),Z3658,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1309,Z2043,(R Z2751 u125 125)⟩,⟨⟨(R u65 Z826 65),Z3828,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 (R u27 Z1539 27) 32),Z2267,Z2859⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3324,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1003,Z4105,Z1003,Z1003⟩,(R Z1772 u3 3),Z2476⟩,⟨⟨Z507,Z3517,Z507,Z507⟩,Z1158,(R u6 Z1920 6),(R Z2642 u123 123)⟩,⟨⟨(R u70 Z677 70),Z3712,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1415,Z2124,Z2786⟩,⟨⟨Z860,Z3863,Z860,Z860⟩,(R (R Z1583 u91 91) u96 96),(R (R u109 (R Z2327 u105 105) 109) u125 125),Z2897⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3375,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1048,Z4122,Z1048,Z1048⟩,Z1799,(R u57 Z2502 57)⟩,⟨⟨Z556,Z3574,Z556,Z556⟩,(R (R Z1214 u72 72) u96 96),Z1958,Z2686⟩,⟨⟨(R u71 Z721 71),Z3759,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1457,(R Z2169 u122 122),Z2815⟩,⟨⟨(R Z895 u66 66),Z4021,(R Z895 u66 66),(R Z895 u66 66)⟩,(R u1 Z1655 1),Z2387,(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z437,Z3422,Z437,Z437⟩,⟨(R u70 Z1086 70),Z4147,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1835,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z579,Z3618,Z579,Z579⟩,(R u121 Z1261 121),(R u71 Z2002 71),Z2713⟩,⟨⟨(R Z761 u8 8),Z3791,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1486,Z2251,Z2839⟩,⟨⟨Z937,Z4041,Z937,Z937⟩,Z1704,Z2415,(R Z3103 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3298,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z989,Z4079,Z989,Z989⟩,(R Z1745 u66 66),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z474,Z3495,Z474,Z474⟩,⟨(R u7 Z1129 7),(R (R Z4167 u62 62) u126 126),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u109 Z1883 109),Z2613⟩,⟨⟨(R u6 Z648 6),Z3665,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1319 u122 122),Z2054,Z2756⟩,⟨⟨(R u65 Z834 65),Z3833,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1544 32),Z2271,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3331,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1019,Z4109,Z1019,Z1019⟩,Z1777,Z2482⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3524,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,(R u32 Z1172 32),(R u6 Z1925 6),Z2674⟩,⟨⟨(R u7 Z688 7),Z3718,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1422 u91 91) u96 96),(R (R Z2140 u44 44) u58 58),(R Z2801 u126 126)⟩,⟨⟨Z872,Z3875,Z872,Z872⟩,(R u32 Z1595 32),Z2342,Z2903⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3382,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1056 u69 69),Z4127,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1812,(R u121 Z2516 121)⟩,⟨⟨Z563,Z3579,Z563,Z563⟩,(R u57 Z1223 57),(R u7 Z1971 7),Z2690⟩,⟨⟨(R u71 Z729 71),Z3763,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1466,(R (R Z2191 u44 44) u59 59),Z2820⟩,⟨⟨(R u27 Z900 27),Z4026,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u65 Z1673 65),Z2392,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3432,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u70 Z1095 70),(R (R Z4151 u62 62) u126 126),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1839,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z609,Z3629,Z609,Z609⟩,Z1286,Z2011,(R Z2724 u61 61)⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z3805,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,(R Z1506 u62 62),Z2255,Z2844⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4045,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,(R Z1715 u2 2),(R u109 Z2420 109),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z3314 u96 96) u126 126),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z994,Z4084,Z994,Z994⟩,Z1751,Z2467⟩,⟨⟨Z481,Z3501,Z481,Z481⟩,(R u71 Z1144 71),Z1890,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u70 Z661 70),Z3690,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u27 Z1334 27),(R Z2063 u72 72),Z2765⟩,⟨⟨Z845,Z3840,Z845,Z845⟩,Z1549,Z2275,Z2887⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3339,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1032,Z4113,Z1032,Z1032⟩,Z1784,Z2486⟩,⟨⟨Z529,Z3550,Z529,Z529⟩,(R u32 Z1181 32),(R u70 Z1941 70),Z2678⟩,⟨⟨(R u7 Z697 7),Z3724,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1428,Z2156,Z2806⟩,⟨⟨Z878,Z3883,Z878,Z878⟩,(R (R u32 Z1611 32) u64 64),(R u109 Z2357 109),Z2908⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3388,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u6 Z1065 6),Z4131,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R (R Z1825 u44 44) u52 52),(R u121 Z2525 121)⟩,⟨⟨Z568,Z3595,Z568,Z568⟩,(R u57 (R u27 Z1231 27) 57),(R u7 Z1978 7),Z2694⟩,⟨⟨Z739,Z3778,Z739,Z739⟩,(R Z1477 u125 125),Z2201,Z2829⟩,⟨⟨(R u27 Z907 27),(R (R Z4030 u62 62) u126 126),(R u27 Z907 27),(R u27 Z907 27)⟩,(R u65 Z1685 65),(R Z2406 u45 45),Z3095⟩⟩,⟨⟨⟨Z453,Z3439,Z453,Z453⟩,⟨(R u70 Z1102 70),Z4155,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1846,Z2579⟩,⟨⟨(R u109 Z616 109),Z3642,(R u109 Z616 109),(R u109 Z616 109)⟩,(R (R Z1295 u28 28) u58 58),Z2023,Z2736⟩,⟨⟨(R u1 Z795 1),Z3811,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1530 u96 96) u126 126),Z2259,Z2849⟩,⟨⟨Z957,Z4051,Z957,Z957⟩,Z1722,Z2425,(R (R Z3237 u59 59) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3258 u123 123) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z977 u28 28) u52 52),Z4057,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1731,Z2439⟩,⟨⟨Z463,Z3469,Z463,Z463⟩,⟨(R u7 Z1116 7),(R (R Z4160 u62 62) u126 126),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1851,(R Z2591 u122 122)⟩,⟨⟨(R Z627 u69 69),Z3653,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1303,(R Z2035 u8 8),(R Z2747 u125 125)⟩,⟨⟨Z814,Z3824,Z814,Z814⟩,(R u32 Z1536 32),Z2264,Z2856⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3320,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1000,Z4089,Z1000,Z1000⟩,Z1763,Z2473⟩,⟨⟨(R Z496 u3 3),Z3512,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u71 Z1153 71),(R u6 Z1912 6),Z2626⟩,⟨⟨(R u70 Z673 70),Z3707,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R u57 Z2080 57),Z2782⟩,⟨⟨Z854,Z3860,Z854,Z854⟩,Z1576,(R (R u109 (R Z2323 u105 105) 109) u125 125),Z2893⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3359,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1041,Z4119,Z1041,Z1041⟩,(R Z1796 u67 67),(R u57 Z2496 57)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3569,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1202,(R u70 Z1950 70),Z2683⟩,⟨⟨(R u71 Z714 71),Z3756,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1454 u61 61),(R (R Z2166 u105 105) u122 122),Z2812⟩,⟨⟨Z889,Z4016,Z889,Z889⟩,(R u1 Z1647 1),Z2368,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z431,Z3415,Z431,Z431⟩,⟨(R u6 Z1076 6),Z4144,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1830,Z2537⟩,⟨⟨Z576,Z3615,Z576,Z576⟩,(R u121 Z1251 121),(R u71 Z1997 71),Z2699⟩,⟨⟨Z752,Z3786,Z752,Z752⟩,(R u32 Z1482 32),(R (R Z2220 u105 105) u123 123),Z2836⟩,⟨⟨Z925,Z4037,Z925,Z925⟩,Z1698,(R u109 Z2412 109),(R (R Z3100 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z3263 u123 123) u125 125),Z141,Z141⟩,⟨Z985,(R (R Z4061 u62 62) u126 126),Z985,Z985⟩,(R Z1742 u66 66),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R Z471 u66 66),Z3488,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u7 Z1124 7),Z4164,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1879,Z2606⟩,⟨⟨(R u6 Z641 6),Z3660,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1312,Z2045,(R Z2752 u125 125)⟩,⟨⟨(R u65 Z828 65),Z3829,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 (R u27 Z1540 27) 32),Z2268,Z2863⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3325,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1004,Z4106,Z1004,Z1004⟩,Z1773,Z2477⟩,⟨⟨Z513,Z3519,Z513,Z513⟩,Z1163,(R u6 Z1921 6),(R Z2644 u123 123)⟩,⟨⟨(R u70 Z679 70),Z3713,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1416,Z2126,Z2791⟩,⟨⟨Z863,Z3864,Z863,Z863⟩,(R (R Z1585 u91 91) u96 96),(R (R u109 (R Z2328 u105 105) 109) u125 125),Z2899⟩⟩,⟨⟨⟨Z391,Z3376,Z391,Z391⟩,⟨(R Z1051 u69 69),Z4124,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1800,(R u57 Z2503 57)⟩,⟨⟨Z557,Z3575,Z557,Z557⟩,(R (R Z1215 u72 72) u96 96),(R u7 Z1965 7),Z2687⟩,⟨⟨(R u71 Z723 71),Z3760,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1460,Z2170,Z2817⟩,⟨⟨(R Z896 u66 66),Z4022,(R Z896 u66 66),(R Z896 u66 66)⟩,(R u1 Z1656 1),Z2388,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨Z440,Z3424,Z440,Z440⟩,⟨(R u70 Z1089 70),Z4148,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1836,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z580,Z3619,Z580,Z580⟩,(R Z1263 u91 91),(R u71 Z2003 71),(R Z2721 u61 61)⟩,⟨⟨Z772,Z3792,Z772,Z772⟩,Z1487,Z2252,Z2840⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4042,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1705,Z2416,(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3307,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z990,Z4080,Z990,Z990⟩,Z1746,Z2462⟩,⟨⟨(R u27 Z477 27),Z3496,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u7 Z1130 7),Z1884,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u6 Z650 6),Z3668,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1320 u122 122),(R Z2059 u72 72),Z2757⟩,⟨⟨(R u65 Z835 65),Z3835,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u27 Z1545 27),Z2272,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3333,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1022,Z4110,Z1022,Z1022⟩,Z1778,Z2483⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3531,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,(R u32 Z1174 32),(R u70 Z1935 70),Z2675⟩,⟨⟨(R u7 Z691 7),Z3719,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1423 u91 91) u96 96),(R (R Z2141 u44 44) u58 58),(R Z2803 u126 126)⟩,⟨⟨Z873,Z3880,Z873,Z873⟩,(R u32 Z1601 32),(R (R Z2353 u45 45) u62 62),Z2904⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3384,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1057,Z4128,Z1057,Z1057⟩,(R (R Z1820 u44 44) u52 52),(R u121 Z2519 121)⟩,⟨⟨Z564,Z3589,Z564,Z564⟩,(R u57 Z1225 57),(R u7 Z1973 7),Z2691⟩,⟨⟨(R u71 Z730 71),Z3764,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1468,(R (R Z2193 u44 44) u59 59),Z2821⟩,⟨⟨Z902,Z4027,Z902,Z902⟩,(R u65 Z1676 65),Z2399,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z448,Z3433,Z448,Z448⟩,⟨(R u70 Z1097 70),Z4152,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1840,Z2570⟩,⟨⟨(R u109 Z610 109),Z3632,(R u109 Z610 109),(R u109 Z610 109)⟩,(R (R Z1291 u28 28) u58 58),Z2016,(R Z2725 u61 61)⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z3806,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,Z1512,Z2256,Z2845⟩,⟨⟨Z951,(R (R Z4046 u62 62) u126 126),Z951,Z951⟩,(R Z1716 u2 2),(R u109 Z2421 109),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z3316 u96 96) u126 126),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z995,Z4085,Z995,Z995⟩,Z1752,Z2468⟩,⟨⟨(R u27 Z484 27),Z3505,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u71 Z1146 71),(R u109 Z1892 109),(R Z2620 u59 59)⟩,⟨⟨(R u70 Z664 70),Z3691,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u27 Z1336 27),(R u57 Z2067 57),Z2766⟩,⟨⟨Z847,Z3841,Z847,Z847⟩,Z1550,(R u109 Z2304 109),Z2888⟩⟩,⟨⟨⟨Z368,Z3341,Z368,Z368⟩,⟨Z1034,Z4115,Z1034,Z1034⟩,Z1786,Z2487⟩,⟨⟨Z538,Z3563,Z538,Z538⟩,(R Z1186 u8 8),(R u70 Z1944 70),Z2679⟩,⟨⟨(R u7 Z701 7),Z3742,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1449,Z2158,Z2807⟩,⟨⟨Z880,Z3884,Z880,Z880⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u109 Z2359 109),Z2909⟩⟩,⟨⟨⟨Z421,Z3390,Z421,Z421⟩,⟨(R u6 Z1069 6),Z4140,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1826,(R u121 Z2528 121)⟩,⟨⟨Z570,Z3596,Z570,Z570⟩,(R u57 (R u27 Z1232 27) 57),(R u71 Z1988 71),Z2695⟩,⟨⟨(R u32 Z745 32),Z3780,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1478 u125 125),Z2214,Z2830⟩,⟨⟨Z911,Z4031,Z911,Z911⟩,(R Z1687 u105 105),(R Z2408 u45 45),Z3096⟩⟩,⟨⟨⟨Z454,Z3441,Z454,Z454⟩,⟨(R u70 Z1103 70),(R (R Z4156 u62 62) u126 126),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1847,Z2583⟩,⟨⟨Z618,Z3644,Z618,Z618⟩,Z1296,Z2025,Z2738⟩,⟨⟨(R u1 Z798 1),Z3813,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1531 u96 96) u126 126),Z2260,Z2850⟩,⟨⟨Z963,Z4052,Z963,Z963⟩,Z1724,Z2427,Z3245⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438096 ok2438096)
