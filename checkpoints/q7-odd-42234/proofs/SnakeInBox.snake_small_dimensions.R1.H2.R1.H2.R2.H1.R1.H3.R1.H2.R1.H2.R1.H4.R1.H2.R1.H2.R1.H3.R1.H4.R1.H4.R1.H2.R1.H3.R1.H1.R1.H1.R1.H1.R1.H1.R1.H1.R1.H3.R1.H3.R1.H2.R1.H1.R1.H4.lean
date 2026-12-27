import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s2465783 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 12483436602) (lf 155655) (lf 155655)) (lf 3288703013) (lf 132505178579145) (lf 1153061708313116862)) (node (node (lf 1695919) (lf 131953878499386) (lf 1695919) (lf 1695919)) (lf 1387141674136010772) (lf 122060556427466) (lf 3162407)) (node (lf 1261025489527685128) (lf 1040447) (lf 141302345490649) (lf 3539287)) (node (lf 53328528793625) (lf 8560262138234951729288) (lf 61030076833871) (lf 10201636888))) (node (node (node (lf 1613957) (lf 16107315312) (lf 1613957) (lf 1613957)) (lf 8707709976289488486564) (lf 1531270608053633044) (lf 3326211)) (node (node (lf 1812127763) (lf 14227947604) (lf 1812127763) (lf 1812127763)) (lf 170428463366166) (lf 123709890977949) (lf 3473717)) (node (lf 102815008776339) (lf 175926021685296) (lf 1908901) (lf 3457383)) (node (lf 29139809902627) (lf 6241755205) (lf 1657386792661942320) (lf 15033475168))) (node (node (node (lf 7379382255801213173892) (lf 136349643374616) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12819226795) (lf 1540282755446358038) (lf 3326221)) (node (node (lf 83418980840616371454885892) (lf 17047437438) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 104466222637210) (lf 12913153249393488019486) (lf 3473729)) (node (lf 10537361557) (lf 117111747322053) (lf 16712016041) (lf 3391859)) (node (lf 56628003266595) (lf 5436465223) (lf 3080313) (lf 11274616839))) (node (node (node (lf 253969) (lf 116560312827956) (lf 253969) (lf 253969)) (lf 797232803100295312) (lf 136903762043081) (lf 3408153)) (node (lf 5838675991) (lf 499741) (lf 140202699579551) (lf 3342667)) (node (lf 4228112407) (lf 113263121064070) (lf 7315742765) (lf 3359103)) (node (lf 8560081976655523119240) (lf 16040714439) (lf 884796) (lf 1106022)))) (node (node (node (node (lf 9518817198302440767492) (lf 14228267092) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315234853) (lf 8855378520966094717072) (lf 141304358904033)) (node (node (lf 270353) (lf 117661166649416) (lf 270353) (lf 270353)) (lf 103366442524836) (lf 122060489179290) (lf 3457321)) (node (lf 101715631349909) (lf 4228341791) (lf 141302345474265) (lf 3277151)) (node (lf 6509830169) (lf 58829174300739) (lf 69826438291535) (lf 12080685108))) (node (node (node (lf 319495) (lf 17046839422) (lf 319495) (lf 319495)) (lf 4228259887) (lf 121510599237781) (lf 3482023)) (node (node (lf 10403094675) (lf 14631485526) (lf 10403094675) (lf 10403094675)) (lf 136901614182553) (lf 123709890928797) (lf 3424567)) (node (lf 837756402579759250) (lf 175925887369248) (lf 15637979301) (lf 3441003)) (node (lf 10773132750418941878276) (lf 13758980293) (lf 132507192074417) (lf 1089642))) (node (node (node (lf 630801) (lf 109962437656616) (lf 630801) (lf 630801)) (lf 16040583343) (lf 122060287959238) (lf 3260687)) (node (node (lf 117110136283283) (lf 136354475212896) (lf 117110136283283) (lf 117110136283283)) (lf 1548349) (lf 123710025195727) (lf 3391811)) (node (lf 14832378013) (lf 954875284611965060) (lf 132506789159081) (lf 3539315)) (node (lf 11678310534) (lf 6375989323) (lf 3080313) (lf 12482723847))) (node (node (node (lf 385055) (lf 12080431156) (lf 385055) (lf 385055)) (lf 3557187619) (lf 136904298930389) (lf 3522841)) (node (lf 87421443301523) (lf 103916399665309) (lf 9371950412022486253726) (lf 3162451)) (node (lf 10805829783) (lf 40136939708425) (lf 16175177933) (lf 3473791)) (node (lf 1400875) (lf 62127843434569) (lf 2089087) (lf 16107233392)))) (node (node (node (node (lf 1089541) (lf 1786001) (lf 1089541) (lf 1089541)) (lf 12684992683) (lf 5704933395) (lf 141304291786976)) (node (node (lf 1319057) (lf 13422641224) (lf 1319057) (lf 1319057)) (lf 4228276263) (lf 53332555767837) (lf 3244331)) (node (lf 7969822186296669536392) (lf 8523341871) (lf 9445746397716005191888) (lf 3408225)) (node (lf 725166411895472272) (lf 13826097355) (lf 140203907735727) (lf 13422862408))) (node (node (node (lf 1368199) (lf 109961363914776) (lf 1368199) (lf 1368199)) (lf 4228243495) (lf 118761551593620) (lf 3178761)) (node (node (lf 29138736029715) (lf 131955757547606) (lf 29138736029715) (lf 29138736029715)) (lf 1531963) (lf 1826911) (lf 3359035)) (node (lf 6241361947) (lf 5570617411) (lf 196819964190758) (lf 3285391)) (node (lf 12148121765) (lf 14832771277) (lf 9445818464107210014896) (lf 16644087928))) (node (node (node (lf 1679505) (lf 123156577386536) (lf 1679505) (lf 1679505)) (lf 7583703087) (lf 122060220711062) (lf 3195157)) (node (node (lf 117110136348821) (lf 16643981414) (lf 117110136348821) (lf 117110136348821)) (lf 33539064504349) (lf 140202833862863) (lf 3227975)) (node (lf 1302559) (lf 47834058006599) (lf 1630363545496281162) (lf 3424633)) (node (lf 10920688686960707141640) (lf 14027448523) (lf 136904835801273) (lf 14228185172))) (node (node (node (lf 1302673) (lf 139650057355316) (lf 1302673) (lf 1302673)) (lf 417811) (lf 136903762026649) (lf 3277083)) (node (lf 963853893275631750) (lf 103915929829532) (lf 53332555735073) (lf 3424597)) (node (lf 12819095707) (lf 1477224663142154248) (lf 62129856929895) (lf 1105925)) (node (lf 10994736874783114616866) (lf 62128917192781) (lf 210015244501054) (lf 17046757502)))) (node (node (node (node (lf 565253) (lf 1187942) (lf 565253) (lf 565253)) (lf 15906250925) (lf 1744981) (lf 3195139)) (node (node (lf 1543675923) (lf 117661971955796) (lf 1543675923) (lf 1543675923)) (lf 1396149972701069334) (lf 6241820701) (lf 3309873)) (node (lf 32437673631771) (lf 105015844126878) (lf 9445746397715736690848) (lf 3514795)) (node (lf 2886000675) (lf 7315497035) (lf 62129856946257) (lf 14362386518))) (node (node (node (lf 79791760533807327459983364) (lf 123155503644696) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879702695) (lf 52232641470487) (lf 3195149)) (node (node (lf 46732801155093) (lf 1785958) (lf 46732801155093) (lf 46732801155093)) (lf 11584834534455803985946) (lf 69825498701903) (lf 3350935)) (node (lf 4093878293) (lf 46734412128323) (lf 16712081641) (lf 3457393)) (node (lf 56627600613411) (lf 15906611405) (lf 9445818463007429755056) (lf 1105937))) (node (node (node (lf 1417373) (lf 136350717116456) (lf 1417373) (lf 1417373)) (lf 91882494582086001678942224) (lf 119311441764505) (lf 3211543)) (node (node (lf 7822230220957885309060) (lf 17046683754) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 4094074925) (lf 122610245099679) (lf 3490121)) (node (lf 6375612447) (lf 56630687883331) (lf 7584194667) (lf 3539321)) (node (lf 97318121808009) (lf 13893198023) (lf 136904768684216) (lf 1785991))) (node (node (node (lf 1433735) (lf 14631256122) (lf 1433735) (lf 1433735)) (lf 1387141674136125476) (lf 136903761928345) (lf 3457315)) (node (lf 18143619768341) (lf 4228341791) (lf 1585320401323032608) (lf 3408215)) (node (lf 14966841503) (lf 119311039013061) (lf 62129856897103) (lf 1187845)) (node (lf 1417261) (lf 101553901350691461298487312) (lf 140203773386943) (lf 11275477032))))) (node (node (node (node (node (lf 286727) (lf 13422362641) (lf 286727) (lf 286727)) (lf 4094042157) (lf 132506252353741) (lf 140203706269886)) (node (node (lf 927837191354318982) (lf 136351925076026) (lf 927837191354318982) (lf 927837191354318982)) (lf 103916265447589) (lf 999920078253801626) (lf 3375401)) (node (lf 1261025489527668744) (lf 8523341871) (lf 141302345490641) (lf 3277149)) (node (lf 6509830175) (lf 8560262142083443769480) (lf 61030076833839) (lf 11274616837))) (node (node (node (lf 1105927) (lf 16643981329) (lf 1105927) (lf 1105927)) (lf 1433647) (lf 12544200348022960848916) (lf 3350935)) (node (node (lf 3422740499) (lf 131955623329876) (lf 3422740499) (lf 3422740499)) (lf 101716973658265) (lf 121510733455565) (lf 3506485)) (node (lf 120407194820755) (lf 175926021685280) (lf 1941701) (lf 3506535)) (node (lf 29140078338083) (lf 7315497029) (lf 1657386792527724592) (lf 835589))) (node (node (node (lf 7379454313395251101828) (lf 139648178307096) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040452267) (lf 1540278906820018198) (lf 3162383)) (node (node (lf 99516071190675) (lf 15033221216) (lf 99516071190675) (lf 99516071190675)) (lf 855787295844155546) (lf 12913288357932668928030) (lf 3506497)) (node (lf 12684861595) (lf 13758963909) (lf 15638012073) (lf 3424627)) (node (lf 6912532515) (lf 6376005711) (lf 3080313) (lf 11275395112))) (node (node (node (lf 385041) (lf 117659824472116) (lf 385041) (lf 385041)) (lf 1080961229026328720) (lf 119311441666201) (lf 3424537)) (node (lf 5838659603) (lf 4094074925) (lf 8265145767599913156766) (lf 3178833)) (node (lf 6375596055) (lf 117661570228358) (lf 7584194637) (lf 3383707)) (node (lf 8560118005452542083208) (lf 16040845519) (lf 753724) (lf 868359)))) (node (node (node (node (lf 1204357) (lf 14362001425) (lf 1204357) (lf 1204357)) (lf 7315365933) (lf 8855446076609906966672) (lf 141303956250849)) (node (node (lf 401425) (lf 14631370824) (lf 401425) (lf 401425)) (lf 103366442524820) (lf 1810525) (lf 3506473)) (node (lf 6789122479188201341064) (lf 8523341883) (lf 141302345474257) (lf 3318163)) (node (lf 87046200935750735069642768) (lf 1486230763086635074) (lf 69826438291503) (lf 12482723845))) (node (node (node (lf 581639) (lf 92369177608216) (lf 581639) (lf 581639)) (lf 7449485359) (lf 121510330671253) (lf 3514795)) (node (node (lf 10403111059) (lf 123159664394326) (lf 10403111059) (lf 10403111059)) (lf 101716906541208) (lf 1008927827197264028) (lf 3473719)) (node (lf 981871590655615122) (lf 4765294659) (lf 129757942939812) (lf 3457387)) (node (lf 99517413531813) (lf 14832738507) (lf 141303419347177) (lf 16107044869))) (node (node (node (lf 9887797121271134814212) (lf 116559507521576) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8781505959783715651750) (lf 999917878962077846) (lf 3293455)) (node (node (lf 99516339658901) (lf 139653010145376) (lf 99516339658901) (lf 99516339658901)) (lf 4094124085) (lf 140202833862875) (lf 3178821)) (node (lf 12684861589) (lf 1630279) (lf 136904835670185) (lf 3252619)) (node (lf 1384489) (lf 6375989319) (lf 141303956185305) (lf 12483354682))) (node (node (node (lf 647199) (lf 12080463924) (lf 647199) (lf 647199)) (lf 3557187603) (lf 123709622493337) (lf 3162395)) (node (lf 118207768879251) (lf 103916332548268) (lf 1843297) (lf 3227987)) (node (lf 12819112095) (lf 1477224663142154308) (lf 16175177901) (lf 3506559)) (node (lf 58827831894059) (lf 62128917192783) (lf 69826438225983) (lf 16643981319)))) (node (node (node (node (lf 73733) (lf 15033171985) (lf 73733) (lf 73733)) (lf 15906218155) (lf 5839151171) (lf 141303889133792)) (node (node (lf 1450129) (lf 131954818023496) (lf 1450129) (lf 1450129)) (lf 4228276247) (lf 6510321741) (lf 3260715)) (node (lf 7969822190145161576584) (lf 8523341855) (lf 8302034753247350751392) (lf 3440993)) (node (lf 1008894837821505680) (lf 1679437) (lf 131957436039342) (lf 14227767301))) (node (node (node (lf 1630343) (lf 116558433779736) (lf 1630343) (lf 1630343)) (lf 7449468967) (lf 120960574849172) (lf 3211529)) (node (node (lf 46730922074131) (lf 136353804124246) (lf 46730922074131) (lf 46730922074131)) (lf 34638710399019) (lf 53332690001999) (lf 3391803)) (node (lf 2214830101) (lf 11880072519325024026691) (lf 196819494158374) (lf 3342703)) (node (lf 810742502202318980) (lf 15906513101) (lf 8892402629997261095088) (lf 17046683653))) (node (node (node (lf 1286277) (lf 11275124776) (lf 1286277) (lf 1286277)) (lf 3288703017) (lf 123709622509781) (lf 3227925)) (node (node (lf 6641530511650192507012) (lf 17046683750) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4094124085) (lf 140202833862815) (lf 3408201)) (node (lf 2214846491) (lf 56630151028807) (lf 1630363545496281130) (lf 3449251)) (node (lf 1333088032240467976) (lf 14027448519) (lf 140754200363224) (lf 14362001415))) (node (node (node (lf 1433745) (lf 109963645616186) (lf 1433745) (lf 1433745)) (lf 3959840803) (lf 136904298930377) (lf 3211553)) (node (lf 963857191877664902) (lf 1564735) (lf 1585320401457348688) (lf 3473749)) (node (lf 14966579355) (lf 1477224663142137864) (lf 69826572574827) (lf 1089543)) (node (lf 102816082665643) (lf 62128917192777) (lf 1720444884026638398) (lf 10200743953)))) (node (node (node (node (lf 1122437) (lf 868369) (lf 1122437) (lf 1122437)) (lf 12684992677) (lf 51132995624981) (lf 3219847)) (node (node (lf 1812111379) (lf 14631469140) (lf 1812111379) (lf 1812111379)) (lf 170428463464486) (lf 12839366271999003951132) (lf 3375413)) (node (lf 1270031589472165906) (lf 139650795946142) (lf 9445746396616225063072) (lf 3359079)) (node (lf 3422871587) (lf 5436448837) (lf 62129856946225) (lf 1785861))) (node (node (node (lf 79791760605864921497911300) (lf 10201382936) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12819243183) (lf 47834326425623) (lf 3244301)) (node (node (lf 46732801187861) (lf 1785962) (lf 46732801187861) (lf 46732801187861)) (lf 11584825526706189451290) (lf 69825498701855) (lf 3375425)) (node (lf 6241361941) (lf 46734412161093) (lf 16175145161) (lf 3482023)) (node (lf 3154452519) (lf 8707854109071898132676) (lf 679987) (lf 1187975))) (node (node (node (lf 1679517) (lf 139649252048936) (lf 1679517) (lf 1679517)) (lf 132503030849709) (lf 123709622509769) (lf 3227927)) (node (node (lf 1237015) (lf 136355548954736) (lf 1237015) (lf 1237015)) (lf 4094074909) (lf 140202699612367) (lf 3539273)) (node (lf 2080595991) (lf 56630687948871) (lf 62129722712141) (lf 3187075)) (node (lf 101716168319113) (lf 14966972619) (lf 1153058409375531192) (lf 15033171975))) (node (node (node (lf 1695879) (lf 123157785346106) (lf 1695879) (lf 1695879)) (lf 1387141674136125460) (lf 8265118743802991411352) (lf 3178789)) (node (lf 10330320810210796666888) (lf 8523341883) (lf 123710025212121) (lf 3424599)) (node (lf 8191210140627843104918) (lf 8560262142083443769540) (lf 62129856897071) (lf 1089553)) (node (lf 3288703019) (lf 132505178595529) (lf 140754603065566) (lf 12080021521))))) (node (node (node (node (node (lf 286739) (lf 13422960712) (lf 286739) (lf 286739)) (lf 7315267629) (lf 132506252353737) (lf 141304358969585)) (node (node (lf 1187857) (lf 139650460008506) (lf 1187857) (lf 1187857)) (lf 103916265447573) (lf 122060556427418) (lf 3408169)) (node (lf 101715094462613) (lf 8523341855) (lf 141302345490593) (lf 3342685)) (node (lf 2214830105) (lf 8560262142083443753096) (lf 69826438324303) (lf 11275378728))) (node (node (node (lf 73735) (lf 16644186232) (lf 73735) (lf 73735)) (lf 3288719403) (lf 1531274456545656852) (lf 3416479)) (node (node (lf 5570224147) (lf 136353669906516) (lf 5570224147) (lf 5570224147)) (lf 136901614280873) (lf 121510733455517) (lf 3359031)) (node (lf 120409073901723) (lf 1441185969645944864) (lf 1941669) (lf 3539303)) (node (lf 29140078370853) (lf 7315628109) (lf 141303419363565) (lf 1089638))) (node (node (node (lf 237585) (lf 98967321215016) (lf 237585) (lf 237585)) (lf 12819226791) (lf 1540282755446259734) (lf 3211535)) (node (node (lf 117108257235091) (lf 15033253984) (lf 117108257235091) (lf 117108257235091)) (lf 103366643761306) (lf 12913288357382309134366) (lf 3522881)) (node (lf 14832345243) (lf 14295834821) (lf 136905372803273) (lf 3473779)) (node (lf 6912598055) (lf 7449747535) (lf 3080313) (lf 12080021511))) (node (node (node (lf 647185) (lf 14631206964) (lf 647185) (lf 647185)) (lf 434227) (lf 136903762043033) (lf 3473689)) (node (lf 5838725143) (lf 4094074909) (lf 9371954918371161129118) (lf 3211601)) (node (lf 6375858207) (lf 1646665) (lf 7584194605) (lf 3408255)) (node (lf 8560118009301034123400) (lf 1712209) (lf 7248511036) (lf 1106026)))) (node (node (node (node (lf 1204359) (lf 14362484822) (lf 1204359) (lf 1204359)) (lf 11879686315) (lf 5839167571) (lf 141304291852528)) (node (node (lf 663569) (lf 123158724870216) (lf 663569) (lf 663569)) (lf 101167217803412) (lf 53332555767885) (lf 3522857)) (node (lf 7969714099905612644488) (lf 69823216705583) (lf 141302345474209) (lf 3342687)) (node (lf 123705863954585) (lf 1486246156383649867) (lf 110621361578709332567638062) (lf 12483338298))) (node (node (node (lf 1122439) (lf 98966247473176) (lf 1122439) (lf 1122439)) (lf 3154468903) (lf 120960776315076) (lf 3547567)) (node (node (lf 84672462880915) (lf 14362132566) (lf 84672462880915) (lf 84672462880915)) (lf 136351858458792) (lf 995415378645057692) (lf 3506487)) (node (lf 1286173) (lf 5033730115) (lf 61029808136231) (lf 3309933)) (node (lf 11611218085) (lf 15906480331) (lf 141303419314353) (lf 16107217008))) (node (node (node (lf 1286289) (lf 117659019165736) (lf 1286289) (lf 1286289)) (lf 1450033) (lf 122060287959190) (lf 3326223)) (node (node (lf 117108525703317) (lf 868454) (lf 117108525703317) (lf 117108525703317)) (lf 499771) (lf 123710025195679) (lf 3195205)) (node (lf 14832345237) (lf 47833655337027) (lf 1117024664621220008) (lf 3375481)) (node (lf 26940786663461) (lf 7449731143) (lf 141303956185273) (lf 13422878792))) (node (node (node (lf 647215) (lf 131953475846196) (lf 647215) (lf 647215)) (lf 483379) (lf 136903762026697) (lf 3195163)) (node (lf 118208171548823) (lf 103916332548252) (lf 53332690051153) (lf 3375445)) (node (lf 14966595743) (lf 12101424440460528091144) (lf 131957301805228) (lf 3539327)) (node (lf 58827831861283) (lf 53331750395977) (lf 210015244632158) (lf 16644104312)))) (node (node (node (node (lf 172037) (lf 15033573472) (lf 172037) (lf 172037)) (lf 11879686309) (lf 5839151123) (lf 3162371)) (node (node (lf 1712273) (lf 136352864600136) (lf 1712273) (lf 1712273)) (lf 3422871575) (lf 6510321693) (lf 3309867)) (node (lf 7969822190145161560200) (lf 140200551866543) (lf 9445746397716005191840) (lf 3473761)) (node (lf 2617548835) (lf 5167996997) (lf 139654017433774) (lf 14228168788))) (node (node (node (lf 40134926082057) (lf 117657945423896) (lf 40134926082057) (lf 40134926082057)) (lf 7449600047) (lf 990910679573102740) (lf 3227913)) (node (node (lf 46732801122323) (lf 139652339056726) (lf 46732801122323) (lf 46732801122323)) (lf 11584834534455804051498) (lf 69825498701911) (lf 3440955)) (node (lf 4093911069) (lf 1613893) (lf 1612349146650951718) (lf 3375473)) (node (lf 1368103) (lf 14832738501) (lf 9445818464107209818288) (lf 17046741118))) (node (node (node (lf 1417349) (lf 11275157544) (lf 1417349) (lf 1417349)) (lf 7583703085) (lf 119311441764553) (lf 3277077)) (node (node (lf 7822122132367603810436) (lf 16107044970) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4094124077) (lf 122610245099727) (lf 3424585)) (node (lf 2214846487) (lf 56630687899719) (lf 1630363545428901930) (lf 3473785)) (node (lf 1333091880732508168) (lf 14966989007) (lf 140754200363192) (lf 14362402902))) (node (node (node (lf 1695889) (lf 116560715481146) (lf 1695889) (lf 1695889)) (lf 3959840787) (lf 123709622395033) (lf 3244321)) (node (lf 963857191810515078) (lf 516155) (lf 1585320401457348640) (lf 3490133)) (node (lf 12819095703) (lf 128106595147973) (lf 62129856929871) (lf 1106053)) (node (lf 11678351531) (lf 101553310987325458780586000) (lf 141304358887647) (lf 10201735192)))) (node (node (node (node (lf 1220741) (lf 1187946) (lf 1220741) (lf 1220741)) (lf 15906218149) (lf 1531274456545771588) (lf 3227907)) (node (node (lf 3422724115) (lf 123159530176596) (lf 3422724115) (lf 3422724115)) (lf 170428463464470) (lf 123709890978005) (lf 3391797)) (node (lf 120407060603027) (lf 4228259873) (lf 1941737) (lf 3408231)) (node (lf 10699336765825203077155) (lf 6241787981) (lf 1657386792662171728) (lf 1785989))) (node (node (node (lf 110512261243017) (lf 10201415704) (lf 110512261243017) (lf 110512261243017)) (lf 16040468655) (lf 52232641372183) (lf 3260685)) (node (node (lf 83417800140907063963435012) (lf 16107913328) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 103916399583387) (lf 69825364418639) (lf 3408193)) (node (lf 6241624093) (lf 11953832472922519257092) (lf 16175145129) (lf 3506545)) (node (lf 56628003282983) (lf 1695823) (lf 24830951474) (lf 10200743943))) (node (node (node (lf 1679533) (lf 102266661453876) (lf 1679533) (lf 1679533)) (lf 132503030849705) (lf 136904298930391) (lf 3277079)) (node (node (lf 2080579607) (lf 139654083887216) (lf 2080579607) (lf 2080579607)) (lf 499765) (lf 140202699612319) (lf 3162443)) (node (lf 4228112411) (lf 98531217785703672605851654) (lf 62129722712109) (lf 3219847)) (node (lf 128105521160357) (lf 16040714443) (lf 7315628093) (lf 15033491552))) (node (node (node (lf 1433759) (lf 12483084346) (lf 1433759) (lf 1433759)) (lf 1387137825643986964) (lf 9150593986187843141784) (lf 3227941)) (node (lf 1261025489527685140) (lf 516143) (lf 141302345490653) (lf 3473751)) (node (lf 1318945) (lf 7969930299079227113608) (lf 69826572574767) (lf 1187973)) (node (lf 3020251173) (lf 132506252353743) (lf 140754603065534) (lf 12080783412))))) (node (node (node (node (node (lf 548899) (lf 14227767313) (lf 548899) (lf 548899)) (lf 4094009381) (lf 8265082710607389065360) (lf 141304358969569)) (node (node (lf 139273) (lf 116561655005256) (lf 139273) (lf 139273)) (lf 103915996881045) (lf 120960977551514) (lf 3424553)) (node (lf 101715631349911) (lf 4228341807) (lf 123709890961617) (lf 3162463)) (node (lf 6509830173) (lf 1663051) (lf 69826438324271) (lf 12080021509))) (node (node (node (lf 188423) (lf 17046683665) (lf 188423) (lf 188423)) (lf 3288719399) (lf 121510599237829) (lf 3449251)) (node (node (lf 10134659219) (lf 139652204838996) (lf 10134659219) (lf 10134659219)) (lf 136901614280857) (lf 123709890928845) (lf 3408183)) (node (lf 120409073868947) (lf 175926021586976) (lf 1613989) (lf 3391851)) (node (lf 10773096719422698307588) (lf 14027432139) (lf 141303419363561) (lf 868357))) (node (node (node (lf 368657) (lf 102265856147496) (lf 368657) (lf 368657)) (lf 16040452263) (lf 122610110881991) (lf 3244303)) (node (node (lf 117108525670547) (lf 131956428636256) (lf 117108525670547) (lf 117108525670547)) (lf 104466155389082) (lf 123710025195735) (lf 3547567)) (node (lf 10805813397) (lf 14295867589) (lf 136905372803241) (lf 3506547)) (node (lf 88859811084653856798556166) (lf 5302214727) (lf 3080313) (lf 12080701492))) (node (node (node (lf 647175) (lf 123157382692916) (lf 647175) (lf 647175)) (lf 3959857203) (lf 123709622493385) (lf 3490073)) (node (lf 84023517438318590189256710) (lf 103916399665325) (lf 9371954918370892693662) (lf 3342673)) (node (lf 10805829787) (lf 44535120453701) (lf 13429734148749316948012) (lf 3441023)) (node (lf 8560118009301034107016) (lf 53331750412361) (lf 7248511036) (lf 16107044871)))) (node (node (node (node (lf 9798992004) (lf 1785873) (lf 9798992004) (lf 9798992004)) (lf 11611234469) (lf 5704933443) (lf 141304291852512)) (node (node (lf 1187977) (lf 13422608456) (lf 1187977) (lf 1187977)) (lf 103366241058964) (lf 6510321749) (lf 3162411)) (node (lf 7969822190145161576596) (lf 69823216705567) (lf 141302345375905) (lf 3375457)) (node (lf 123705863938201) (lf 120410416455883) (lf 140203907735759) (lf 13422362629))) (node (node (node (lf 1237127) (lf 102264782405656) (lf 1237127) (lf 1237127)) (lf 7449468971) (lf 120960776315028) (lf 3383707)) (node (node (lf 1220629) (lf 14362165334) (lf 1220629) (lf 1220629)) (lf 136351858360472) (lf 1008927826794610844) (lf 3522871)) (node (lf 2214830107) (lf 5570601027) (lf 196819964190790) (lf 3342701)) (node (lf 12148088997) (lf 14027432133) (lf 9445818464107210014928) (lf 16643981317))) (node (node (node (lf 1417361) (lf 14631108648) (lf 1417361) (lf 1417361)) (lf 3288719401) (lf 118761685827734) (lf 3178773)) (node (node (lf 117110136316053) (lf 16107044966) (lf 117110136316053) (lf 117110136316053)) (lf 33539064504365) (lf 140202833862871) (lf 3342661)) (node (lf 14832607389) (lf 56629748359235) (lf 61030211084331) (lf 3408249)) (node (lf 26940786663433) (lf 7449862223) (lf 141303956054201) (lf 14227767303))) (node (node (node (lf 9961593105864873607174) (lf 136351522422836) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 417827) (lf 119311307448473) (lf 3244315)) (node (lf 711652314142883974) (lf 103916332482716) (lf 53332690051105) (lf 3391829)) (node (lf 10671579287) (lf 1477220814650114056) (lf 1957999) (lf 57349)) (node (lf 10994520702001000833058) (lf 62127843418185) (lf 210015244632126) (lf 17046683655)))) (node (node (node (node (lf 303109) (lf 835601) (lf 303109) (lf 303109)) (lf 12685025453) (lf 12470386349580669698066) (lf 3187075)) (node (node (lf 1204243) (lf 139651399532616) (lf 1204243) (lf 1204243)) (lf 4228177943) (lf 6241820749) (lf 3211569)) (node (lf 1269787) (lf 140200551866527) (lf 9445746397716005126304) (lf 3490145)) (node (lf 2885984291) (lf 6241755211) (lf 1974385) (lf 14362001413))) (node (node (node (lf 79790579942186610048679940) (lf 14630977560) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11879702699) (lf 1761367) (lf 3178765)) (node (node (lf 29139004497941) (lf 15034171488) (lf 29139004497941) (lf 29139004497941)) (lf 11584834534455804051482) (lf 53332690001951) (lf 3522875)) (node (lf 6241394717) (lf 46734143692867) (lf 1612349146650951718) (lf 3441009)) (node (lf 2751782947) (lf 15906480325) (lf 9445818464106941382832) (lf 1187847))) (node (node (node (lf 1679493) (lf 131952670539816) (lf 1679493) (lf 1679493)) (lf 7583703081) (lf 136903762043093) (lf 3162391)) (node (node (lf 7822230220957683957892) (lf 16643981418) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4094124061) (lf 140202699612375) (lf 3457353)) (node (lf 4228128799) (lf 56630151012419) (lf 1941613) (lf 3506553)) (node (lf 1333091880732491784) (lf 16040730831) (lf 140754200232120) (lf 1785863))) (node (node (node (lf 1302663) (lf 117660227125306) (lf 1302663) (lf 1302663)) (lf 1482805) (lf 136904298930329) (lf 3277089)) (node (lf 1253401) (lf 4228341807) (lf 1585320401457250336) (lf 3359063)) (node (lf 14966579351) (lf 128107668906183) (lf 69826572574823) (lf 139269)) (node (lf 12483674283) (lf 101553901283135817486237712) (lf 141304358756543) (lf 11274616849)))) (node (node (node (node (lf 1351813) (lf 16107044881) (lf 1351813) (lf 1351813)) (lf 15906349229) (lf 1531274456545771540) (lf 3285391)) (node (node (lf 5570207763) (lf 14227914836) (lf 5570207763) (lf 5570207763)) (lf 170427658059798) (lf 123709890977997) (lf 3424565)) (node (lf 120409073885339) (lf 4094042145) (lf 1908933) (lf 3424615)) (node (lf 1351717) (lf 7315529805) (lf 1657386792662171696) (lf 15033171973))) (node (node (node (lf 6198790635083801870468) (lf 131951596797976) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11745452199) (lf 1540282755446358086) (lf 3293453)) (node (node (lf 83418980732527781374738436) (lf 16644784248) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 104466222637226) (lf 69825364418591) (lf 3440961)) (node (lf 10805813403) (lf 11953868503918561476612) (lf 16712016073) (lf 3359091)) (node (lf 6912548903) (lf 5436465227) (lf 2039929) (lf 10201653272))) (node (node (node (lf 918828892453732484) (lf 109963242962996) (lf 918828892453732484) (lf 918828892453732484)) (lf 132503030833321) (lf 123709622509721) (lf 3375385)) (node (node (lf 47830836387863) (lf 139654620758136) (lf 47830836387863) (lf 47830836387863)) (lf 499757) (lf 140202699579599) (lf 3244363)) (node (lf 6375596059) (lf 118211393167559) (lf 7315742797) (lf 3416479)) (node (lf 8560118009301034123428) (lf 14966972615) (lf 884828) (lf 835591))) (node (node (node (lf 1695903) (lf 12483117114) (lf 1695903) (lf 1695903)) (lf 11363464594523139899412) (lf 122610379350171) (lf 3309861)) (node (lf 1261021641035644936) (lf 516127) (lf 123710025179345) (lf 3490135)) (node (lf 2214846489) (lf 8560226109437932765320) (lf 69826438324327) (lf 10200743941)) (node (lf 7315234859) (lf 123709085556937) (lf 140754602934462) (lf 12482723857))))))
set_option maxRecDepth 524288 in
private def p2465783 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa9c06d87790ee2005c00980110a821e0c12b81d70d0a189437789930f26033c088853f008525a60878969087925f629c8610887b18a43bf82a70032004c4be87b3125e18143cf87ab0bb211c423c87930f1e264c24783f30dde1894369871106da10f4279497d8c521dfc15383010bb223f623884770f261e7c4c988fd13b525de4d081d2821f1e5c314877f054e11942ec85d701b61de400b801312ee1ecc4978605021e1e7c3d587930eee1bbc31286850a821e0c12b81d692ef1e5c314877f054e11942eb89690bb1043e153892f08ca033c496810f085e13840a4819292d30c042f48017002615043c185390f56184412b81d70d0618bc3b089868c530384314495f86aa14ba3b7c0c9024e02b2383c017002a09944b44689859a0ada333c3c3139918a606d86890f5e03743b786288c9b1d6c38346298f2e006400a80130b8a1d3c3aa87570c4a18a431586ef0dae199c081817d03121e7c32687b3099e25f44af879308b610943c7848b08a2145c1a583e506d9193600980150b8a1d5c3158667020606243cf874d0c5e1d843528797060225dc2dd864c8eef006400a898a8edf1a2406d87af0f2e006400a80130b8a1d543ab86290c561b5c333810303121e7c4d7845b0a021e3c4e184508c9b1ddc3b783010bde17c414d83cf098208cc386862380de188c32649af802600543d785c50eae18ac3338103135e1e5a30fc6490c3e1c2426049af831227a2344c0e10d1126b616982b6933b0fcc27b494593a61b52344c7970d12115c3c9845d1289263636986850032005c00989af03a60dcc3c183f313391a2606d8797135a1a224a2c9450f3d1a26344879313d2251600c8015002627aa344c015002624b422784b10d1218a4332810303121e7c4be87b306022512344c5d3089e0d2c00c80130d121b5c1b7878f136226324a2c34b0032004c4a285d30a961e8c3c181bf137126b63cb80db0032005400989ad0f66181c3cf81890206198431286ef133e24b44c58792935b0c043cb8019002a004c4d6845d08ae1e7c3c989eb8312040c33086250dde262a4d6c019002a004c4d687b30c0e18143cf87ab0312040c33186650c4e18a435f86d7064e0c8c12b82dd0f061e1c4d3878f07e60dca4d6c79701b626b44f4c95f0f3d26b600a80130312040c4d6865e93cf049c16349e58ad2017a346c62d0d19278e2c485ec8d0f1d4c34349e18aae17824efc5690b7127764c9879293b712d42f849d992aa1c3a4ebc9cb0cc12756122808293a7189c38948fd91fa1d824e8c9cb0d79273e333862b0eae17124e6c3c50bd9263600b80130a9626324e5c75f0d3927264a685ec935f006400989af06e6271e1f987aa938b131c22649c386960dba4d8c461136127063ab89bf8e32199a4a2c5f10f1e25143b54939927217ba4dec9310e1d26e62eb85d30a8a26e43d587a30aee17ba4ddc4cf0bfd26e600b80130ec21d9c31786270d061aa40e9829b0f0609941528786930f261c3d149b78afe14da4dac6a50ec61aea4d8c9b10ba526ce31387508cd71d6c33549af8a8e26bc3d149b18f46152c4d7c1bf0f0526b6317876112fe17c24d5c6bf1353189c3a885c2934f152c4b049a582f20c6a4d1c5f1079e17ba336c75d0cd926860df87a2933f135c3cd499d8a8e1eaa4cdc43f079a17b24ccc62f0ec217c24cbc017002a0b74140869b132e1a724c9c019002a264a4cbc62f0c4a1d8435e85ef0642166c2f04995868e017a4c9c40d0841264616685e2931f18a4344498d83a61e0a4c5c48f0849262622b85d892f711744bd49878c1617bc2bb87aa930b11842e9498391e21a6a4c0c6250e3925fe258844c92fb114c4bdc4cf0899250e4a181d292f313642284977803200543a6874f0c5e18943b086ef08421e4c229844d0962133c2f887b292eb23b43524973924209e24b8c49d090925be22e893492db1bbc312896b8e9e17124b4c5c70e9e1d7c34e827c92cf18ac37a49658e321a8a4b1c75f0ddd258615285d892bf1134263879a92bb15dc4adc5c912b317bc4abc74d12ab1d8c3b049538b9214bc498874c92a3135c228494f86a614ba4a6c8ed0ec1252e15a86b18c5e1ac24a1c9430d1125261338947802e005413e494586de1b6631586d8928718a43aa85c89283185c335811a927f11b42e9493d86b610fc1e7852e92771bec49cc7530ecd1b463a586d0926f0d541b749218b8e248434e49358c16174a349c6710e621a4a499c26705a609e2498c7630e3524be30384770bad24b622b844c81f309943b087670c5e189c34d86bb0d5209ec19180f9053924ae11281ee92530cb41ca838b067a1b743ad86ca924f0f841248082924b18142fd49238ae2230a490c75f0e9d247e2e188c8923b0394071891492370a6c29889198d56245e39d8720922b070c0e288e791ce0022489c0af083d244618b84e10c05243e0a782c0921b0b040bc84849217049c242490981c20a72483c1bf0535241641c84791119240e220841f120323f437b48ff8c4a1a7413d48fd8c5e1bb247dc6450c37012c30d863891f315c429846158c2a002247bc009009618543ad863691eb171c14d88f38e9a23c63b186a48dc71b8c32148ef8dee23b6317874d0b811b8e3ad86e291d70c2c2f748e985ba1782473c06f0c321d7432248e58c8a01ba471c73f0ec61d32470c0cf0861) (ReplayFast.packedGroup 6 0x1cec39c46f58dea259413d496d92da1072545c57706aa24042f64a89853a247414d46478c8e01ba543c35508851c5e38c871694f7204424587bb0efa178c1648a7b058a049c0074a85824e28fa540c2dd0bcd29ee039804f03e91fe6145828f035e0aba317c1f5057d189e24585e289d30b4c2f1404d809a208424585df0ab22072026c4e90c4e122c03a8071009a13f42fb84e308fe29ea026c48b009a189c40684b1012a024c3fc8825150215bc40c8a850b821d34317871b0a5e0d545364a85812a024c4deca7d0b711fe640c89bd0ff2151c2e9847108da11a43fa8805102a03840c4835509ea1114541c43d0e1d26f60df85390ba611c423684690fea201440a818906aa13d44de8532950316d453ec5570bbd29b629d880489d3189c026807500e2139c24e84e88c4f29f44f98829009a12c453684570ba614e42a0882110321fe42bb81bf0bda1d9c313871f0a6129f64f9848b00ea01c427e84e508fe29f253fc59d0ec31d8439ac7630e6929f60398071063629ee2f182c9059a0b044004a79819e045253bc5710a5d29d6132827894e703241474a71855a033c1574a6f88ca1a122f9c3010be529b6532882494bb29743874a6b88c21762534c5c3104909f605c827c94cf0fcc279498193021d02525c7670d531d4c35449678ece13ee3a9871e895b259c2e3404d89f6014402684af098e12b227dc07500e2292c27d84e694cb1714531c74d14bb18bc3b089689497014402684af099612b24e9c35507e610fc37b862f0e1e13ca47ec6ff0e321ab2471c8e314251cfe317873f0b7918ae37c875f0e8113ee27d8809101a23f4412862b081a12c424589d30fea1714525874c93a70244047810d015e1e3e2e2878f1485240e0c485c509ea274c3a848fd80a2013447e84fd095d23f62eb862b101a2024258848b0122023c52e84fd12061fd408680af0ba62024406840d0a7e201440c835511fa290a481ca6312061ff2531c40d054e0a943fa87f901c2110437b862f0d06174c29f8805006a14e440c8821037e298612b81d494bb014402684ae94b303840c484410dee18bc38784f49207103405c8a59148523be0c484f48c57036c404880d081a12c431588ef104918ae404848b096229743fe80db101a103431587f50172240a315c7fd01b62024406840d0122023c03887bb01ea0994053811505521fe453086ad0c561bfc2204a61853e06fc40c4a5d8122023c03887bb14ba298441280f3054e0452530c0db101a297e20688ef91de110252ec0db101a02bc206890294b710f43a64a5994961bb2527ca4f04f5295e12b859e94ab132c28b4a53881a1072528c9830539293e21e869a949b15cc2f64a4b8c5e1bdc524c0e10881291e2b785fa948b0a942ea4a43881a107a31bc04b07160bb431b4a41881a16f4471c8e30b8d28fe1c88488947b029c2284a3b92420a02362c76d064618b631686c4947315fc2974a378ae628d625a85ec946706244e34a31837e14c2517c3f30b3928b61f985a294570d542994a298afe14c2513c56f0a612896209861494470384510c2f50539287e16485e4943b123c2ef4a1b89160cd42194a19837e14ca50bc5c90ea2189c17a86bf06451a9635287630cbd285616485e0942709b42de4a11853624e43544a0f86020a82506c44306d203fa0c2c185016e03f230cc75d0c31282e0c483289413061c47dc8fb00dd08061008320940f03842214207840e08041944a0581c20a7a501c2ff01ca2806132829c873315542a98399071527fe2bf86d293fb060c17f832693f702dc13d49f98a6223b6476871a93ef0b2c19149f5901a27ce26b881093e318dc02549ef8962145a30bc40d0172107a30ac6170c2927b61aa843e92cf1d5c4b3841e93d70b742f149e9817209ea36ec5590bbd0bb63ad86dc85d70bb402c82ea93bf18bc3b088ea93bb100c4ef49cd876a0d224e3c0350205270e45a8457114d26e622c844e936316e44cbc23d0b5d25de4bb8792931725b421046d78e761b5a4c3c30b13b524de00c8013126d25de2e289930f1f258c3a746ef8592178a369c3010bdd1a761a284308d0b0a9c2eb4625854e175221cc62f0dee10fa0e8c4650bb1043e3d781d10c521dfc08787870d0a1e5c21c8019002617542eb847908ee1a743c7879f0dde1894369898b06e51a7623889dc8d0b18a43bf84650bae18a43bf810f0f0e10e600b801505521e0c132827d0d3a18943428017002625da0e8c7af021e1e1c4c381d10f3e182c30387ab0f660c044cb42978c4a1a7449941d1821e1e1c314877f03a211c44cf879283a30a5c0878787002e0054132827d0d361a7431786250ec21a1435e89a10f6607442ec85410f050a5e08787870c521dfc00b801505521e0c132827d0d361a7431786250e7e1d8434286bd03a21ecc4b484390b79074600b80130c0a1eac12b81d1052e26be16e8320934312d44b449878f5e261c3cb499f85ba263624785e2931714e44e349878c521dfc232810f0f0e036c00b801504ca09f434d862f0ec211342588969133e1eca4b4c3010be124ee25a89db120324ec21f46fb8ea61bea47ec901087d10f63b186f6821f043c314877f054e10f42ea88fd0f6624bc3cf85d708e211e43c9878f13261bbc312898c91fb18a43bf8301054e23f42eb443d821e10f42e589690f6618143d586290efe)) (q (ReplayFast.packedGroup 6 0x15fc4754b3b837a06e4473418183021b2e32186ca96731d9c4d98b378b8222fa1f6c3ed09e50b3e1678b35834a09e2599c9170ed223aa598c8d507e6224221cc4390e992cbe316876c965b0d54547466f84ae0c82097c27b056e2abc191812f0136054c08d80bf0ca619ba595c30b05392ca61aa888a964f225c12b8a2c964b17143a689550f852c8e1368b149643194c31d4b1f811a022427b4b1d88f2175a55fc811157d2c6e165875f84ae1d7a004c33d00121b3a58cc2670d8d2c5e32d8646962b1b1c3b249238eca1f0a3f8c8c1116e12d445447ed84da0a6a1eac3d507be0e0a3f4c2f5059a0c823f2c44101c220f23f0c0e108891f760b9812a8fb300cc017844e8fab20fc41d8acf10611f460bb80f28f9b0f7c1b147cb91b2237446987c78ae215423e1c30b0be11efe03d807709cd1eee0bb80f48f73248c4624043811e010a3d4c0e1106d1e76218814d085910ee363853308760a7a3c6c2f506411dd623687718a7e17623afc26d05ea06fc14d875d936a0c82007c7ad001d1d6e3cc875a8ea71e543a9474b8f421d2a3a4c7b10e911d1e3da87468e8b1ea43a247438f221d0a3a0c7890e811cee3c0873a8e631e9439847198f0a1c62385c78d0e151bfe3ce86fe81071df404146eb8efa1baa374c77b0dd100b600d802c80471dcc01146b980221ae2021c01b008500fe00d803e8083006c0204039810e00e201bc087006d00ee043803a8073009401c4037804a00da01dc0250075020e3ba8082801b0034041400f8fd2003a3adc7d5001d1d4e3e8800e8e971f7400747498fda003a3a3c7f1001d1d163f2800e8e871f3400747418f8e003a39dc7bf001d1cc63f0800e8e331f0c007470b8f96003a37fc7d9001d1bae3dd800e8dd31ee4007407980f2003a03bc077001d00ce019800e806300c4007402d805a003a011c023001d1ae63b8800e80f701ec007402f805e003a025c6b90095002635c800880df1c2c037463d8e6218f2310c7310c4119063a586408c3b1d2c30e467d8e9619f232dc74b0cb5194e3a586528c6b1d2c31a46518eba194220bc75b082d1a3e3ad868e8d031d6c34046578eb6195a325c7530c951b1e3af874086671d7c19946b38ebe1aca35bc6c70d6d19a636386688d931c6437f419d8e7606722dec7490b7919e63a385bc8c971d0c2de46498e8a16f220bc6e9082d1906375841686671b24199419d8cf20672037c64b00dd18f6324806e80971904025463b8c76012a310c63d0095002631080088c3b1874004491d804e247248ac02912292c4e2b8895e95cf0aa457340e7804e039a12cc08b04b1062e044818a817f005405f40c1802a03020d4c0170351069e00b81a6838f00a40e3435d80560d7219ec019067924a600c892887eb02341fa4039802600e201bc013006d0fe604683f887ef02341fb403b802600ea05ec015017929ae29f8a6a9597025456549cd804227321b1c03306c50d860198360808700b40214407812a101a205c0950815102604a840881a7007406940d5803a035206bc01d01ad09860498260832302440c8403f805a00fa020c02d008124ae0fd892a924f00cc49340ef805e03ba079c02f01e503c601780f081eb00bc07a434980420d2206cc01d01b1098e0498262832702440c941c9806207220d9c01f03652c461d48390961f15042ec4b0d829e12bc585c05d05e12c26179895a8ec31d842f74b078b620f5c2dc472b8e761caa582c45b08912bfe18885ee8e4f09e434fc7530d3d19163af87268c732c042c2806f0c8a1d7431c8aff0ac2157c0254b0382e60b02321c64300dd0cfe1b8837306560cfa580c49505ca178a57fc5e10bbe0b94171849300952bf611a823305352bee18984bb0be102de05b82e504f52be609d827a8c3f187c037463f80961c2c31f4af793521cda57ac5590bc123f613280e1053e23f42224af38926177a30cc61900112bc6114822705352bbe2bb8a3495db02bc13d4aeb8b762922366c75d0d992ba63b0859e95cf00f423c811295cb11e42ec4ae3896a2722570c1c30a612b7e2bf85ec8dc71b8c0374add8ab2228256dc4d70c052b662a085d48e6b167438dc7350e352b5e2a58a6a93cb15ac4f24ad582ea05e44964ad386aa170452d844495a31c4c24a8aa19542178a53fc313097e17c249cca7f11d51c7e39085ee83bb14d449c871e83b707740ed8384959f0fcc2b885590b392b36166887e95970ecc2034ac984da0bd414d4ac78a8e29123a0c7410b790d9e1b384f2958b06fc48d49d580622752561c591062a17f2560c01d004210c255fc7d901052af629c852a9577115c2174a138fda020a315ca130c5629224c0c3550b7a260429746438eb6190a55cc8bf08da222a55bc5bd0c5610fa55ac01d004210ca559c6130bf52ac61338278955f06241914aad8c0a174a555c2570b452aa624589908ec7095c2d046f78ec61bdc22146f18ea61bc252ec18914ba13d2553c99110012a9624586dc8cc71d4c33147218e421da2551c48b13d51b563a986d4954304d427a4a9f8afe28c254ec97505412a6e354829c8d5f1b1c3574a99815628fa53dc48b132229ea54bc2dd04f529ee53d88008e431cec390852e952b15dc549c5c10ea31d443a987670da52a461f9818909f12a3e21f852f151b245c37e495792ae17b2360c7390d8125964b385ec8e73) (ReplayFast.packedGroup 6 0x7fc15a46898616125424987fb0f0e27c4335826d053a056c344437583fa21c45e488611796219c5e787c3091612c425a84ef09da218c22b892d16822aec22485d7085a036c057834b020a0cd41ba882d10be03f45a4836a965709b45954bd585f62f4a5e7c7c3179e23aa5e5c1fd17961d9c4d985c110dd2f2e0fe886f10e2219c5e587c2979b0e7c47d4bcb8b8a1d3c35987fb0f8a1e1c25d84b9179a124c24a830b0bde2f2c472866d0c360b542f081ff05730ad415c827502352f3625c84bb0ff61f143c385e30bbe0b5416b830b179a17ba47ac1bf11e92f3e2f185df05aa0b5c5e74bd3859a2aba5e8c33b06e51ff63fe800d0e812f3e43384b909761fec3e28787179b2f2c472861b0abe21aa5e5c58b10d12f264338bc7891e26425e2c48f11352c6e30d8bc49243227c2bb88a283fb2c6c0fe885b104e1ecc465826705a60bd458089210d3623c435882b7056a13a42f081ff09262efe3108671053a056e0ad80a102352486453892111be0b4c133827b015e2c0441387ef0f6613a42458493157610bc21988b508e211b419a8843112e02c401a8b9508260d345df8267056e2e3c0af8ab69243248427482d304ce09ec05782cf114e2c0441387b30916124c4d484330c761ad41a28653056e171444b8b8f01361d5c0ad8153017e26fc01a8100978b23941f3835106e12f0e0b0815702012f060b284b311c92efe35a86d50df60db4276843e977b05745c7433189d22c04245849312420b4c4538267104e1fbc3d982cf04f618ec057865308660cd41a285c5112e1d3c3aa86d7177a02fc5ca803506de0cc43634bbd813e1b1a0fecb1b03fa21441858bbb90261e7c5dcc26705a613a42f083a512961c0c098813b056e09ec34f86b48e07126c3108702976f0b4c409879f04ce13a42f08a51175b04ec5c3c92104f529461d2849b0e0a2e1c02541fd96360c2c528884b0f061fdc13382d316022eb42f887670eca1a7c3598ab109d20ad40fe819709262ed631d867d034d2ec603481f0975b12d442684b9097612c458087c10f061fdc13382d309d21784245849309da08bc2e2885908ae2aec5a0842d089202bc19a834b06ea09ec42486a10dae0daa117c2670e9e1d344e586b312aa2ac415a85ef041208ba528cbb316022e6c000cb0104ce0b4c27485e10926252c00085f10ece1d943b586630d3e1acc38b8947156209ec15b82b50342026c58f861b0c7618fc5da400189d2122c2df826705a612d408780011016115c55d8b6d015e23fa087c10f14a2251a000c4bb05a617844a584e909262c041338bb10c4200040138671053a046c35386b3056d2e6e13382d309d21784245849312962e6c5d68bb6976b2e3c37286530d2a2ed25d6cbad0e0e1eba5dbc5f10ece1d943b586630d3e1acc38b8947156209ec15b82b50c3627c431081a101362e3c372868f0caa2ed6034806b02b6054c05f81f10ab213dc080803507ed2eb65d68bb10b8a1faa5d9cb01100e1e4c13382d3176617c43b387650d3e1aa4359829d09d20adc0ad8493171d2ece3e788070f262ec625c84bb04ce0b4c27485e10926252c30d863f11ca1cb45d885ef0ece1d9434f86b3171e0ada5d8c5870afa159a4a5c26712952ebe4038793114a170c5d6c26705a61d3c3a689cb0d6625542748b01056e17c424984bb171d2eae38b84f487db124c1f64ba9813210542204ba78afe23425d2c0af085d2e8e1f384f6974302bc55d4b9f88ae11c441a4629802a004c31480fe973b0d142954b9b84ce0b4c4118807010e02342e2874f0eaa272c36b827b015e10cc19a834517330dcc4014b97868a10b25cacab1059e2e4e0d088f6972310540508440971f099c167827b0c42026c338811a971b2bb42174b8792420b3a58dcb1b16f6232a5c1c15709e92c6e1858b7b10a22e1c5c1826705a62e342f887670eca1a7c37d86b304f613a415b80b90836056c41c8441163622aa5c6c26705a6057c25f82b711561ad434f827b01722c6c41c4b8390a22e34409879f04ce0b4c5c78b830bdd2e3e2c388c4971b21443ed879f10262e2e13382d31712268c5c1c7670eca1a7c3598b59059e13a415b8497170619ac4f84b8984ce0b4c32184e90bc2125c24c89f112970b3c0ff894b0d352e1e48f874d12aa2e165b985ee9707099c5ac827b016a046a5c0c411016a107a5bfc9170c912df62eb853f08f5266e25e899a920312f448089e296f7123c2744b7984ce0b4c3a7874d139613a413d841b0e7d199e25c866696ef21ac2b9886c96eb026414e4b7391862dc62bf88c496df190c47286470c3a27c4246833896db1a9c3b2829d0be225fe06d897e96d711e45b24b69881a22d2117c22f11f50ce6207833908392c5e14e8afd162e039a333c66709e52d9e08b84848d27046c34981f096cb14fc2e94b6388c20e125b0c40f0c952d7e4e8827a96bb10342204aa181c220aa248c49115412d6e206864a96b3099c1688b57817609ea5aac00d00612d4e01a81d496a300d41b9412f8eda18b43b286b30ece1a7c13382fb059604ba5a7c0bf0ca6191a5a6c3db16211ade35b82b69697161c2f74b1b88ca174c29c88c31636231a35bc6b70ed91236248848d0c350b3e13382ce96931b5c3324b47881e104430a4b45891a0fb25a1c4b101b624b25a0c4570ba52cfe40b87df11f5277e4ef874c967b))) (q (q (ReplayFast.packedGroup 6 0x17043a449ab93560c8a609c5910b1e020a608c115022203b40c94c0f8552175a606c55711d1293e20680b9149e29224e9c40d13a5302e2ab85e6981327ac3a04c0787b6121a602c48502e20c62601c453085d3006067828a97ff0b241474bfd951a14ca18ec1bf01c20d5401a8a070dfa1c044c786690d5e0754080831d0541239e1ac835b11cd2f8e20680b90dea10825efc40507052ee625987e0976315bc2d84b998e3a14c247fc8ff0d4d2e5617a8884971f099454b4211858208441634b8b90b62e26166875e95ef2bdc2ce422d845a06640f743f58bc2177c17082df073a0fd25bcc815001a1d2a528c02b14a12d8622b844894a3186c3b049958e36167a4a5c16f01dd1d861e5816511c91c26209834d08851ac6058826b04f507c62178431029e26520afc01d004210d2097c44f021f0f7c1b0409b811a021c5cc406d815e2e1a035c00310ae0b4c2f0855910a9019e05c8b8680070334097809b12960c2c3b08a51021e000c34d8066800713a424c82d5092e18fc34a82d30bc2156413386b112aa2e2415a8783000607c2033ca5109d2126416a810f092e188438482d300ce099c275827b0836057c5c78bb109820adc01580270d6a1bec221406780d6019c0368b8a94a3043c3b08a50821f16fc133810e8ec3205c2bb8761164929462758bb892970c2c40f87ab0fce294416984e90bc2125c24c894b0c7e1cb42b3826715361a7c5b0827b016a2e5254dc6b50ece2de2528c4eb103e1eac5dc42cf8cd21c0204dc2cf013507f6275870281370b4c13384eb0fce1eac40f830b0be21d9c3b286b309d217845a482b702620e9431d869f05a6099c499827b0342026c30e8b610e0504be06681fd0616294409788230fd61ebc169826709d613a42f08bb90ac612645c4869b1762057e0af8163056e2a6c35a4bb185a6099c5c58b8f0d6e1e0a5c4c2d304ce1ac44aa82b70f06268c5c4412f85a6099c2e1874f0eaa1d344e586b30e72255427485e105aa2f8c13c878305a2158c2ac81a1025e0ad45ef85ee825f0b4413382d317c617ac592812e94a313ac46d87ab103e29442e14b79856a153c2f74a518e9e13a416985e113960b445bc8a5083fb0b4c13381fd061617c43b387650d3e26cc35984e90bc20b5415a82b70ac61564098826705a62f8c49985c30342208c5d844398b86103421c4bfb893a10ba5f0c40d14910ace15985ee964b02345f04783861a15f42f7451b8f06024404a804d0a351e0e04880950a3119be015802708850fd61fa848380961b9a167c2fb0cde2cbc2f841fd964a236a0e7c467093a2e5a066c2b1059e21c443381fd039e12c425a886510c62fec4c8848b091e218422b8abb125a1124053878301da0334094848306e70f641b041cf85f60b3443388450be21d9c3b686a90daa18b44c8848b091e21845fd885f17aa20b4238842d066a0c8c19087ed09e2073c1b94bfb9322123c4308bf989162e6a5fbc2d517ea27c424985630bbd2fd624a82d70bc52fce3898ad107da27c216ac2d5163715942f041fd8c1e07f2519c2d50bc1282e2b085e093f706241934331837e1fb217bcbcb08650b3e000885b0662237c46582cf0d421a8c4e586d7137e1af42748b011196123c45382f7108611c45f880c50e8d0bde24588cb091e229c5cd889709260b4c42d88270fde1ecc01a89fb13862f4c50582f705f2094c58d49fb8916232c24788a71736225c5f880af14650b3e46582cf16f6229a167cbf510b60cc446f82d304ce106441387ef0f66232c5f984711386210c25b84b3016e0b3c24984e8859f0b3c5c788e505ee27ea5f9c2d304ce2fcc13d4bf590b60cc446f82d304ce09ec0578bef112e106441387ef0f66232c5f984711386210c05b80b109d2124c5ca8413069a2ada5f9c0af09d22fc6245842e97df11b434e433191962dec1984bc18c362f025f6c35506d51e3612b878c87e30fc41d1859c97d70d345f24be9830e04ec27a4bbb868a2e1622a842c96b302640734001800221445dd889d05f61e7c4098b8505a6099c3b387650eda1a7c359862d16b213a415b8323092e054c5c74bbb85f62eea5c4c15f17112f9e2ac88c4977710645dd4bbd8d3e09ea5dbc1310e0508be23c8770825f18fc34a82d304ce2eda000c001025e2dec425412f80020b4c1178267061604bc2f889db0962213449680db053a27ac47884ef0d760c8a5d9c3f310910006000830b16f62eca5d8c63f171e1a545d84bb792662ef45db4001845e1064185800097cb104c21f4be3802a005c13f4be1811616825efc57d03e21a5440d863e976f0aec0d081f0825f10640974baf881a10fa1bac3f30b410b3e1ba82cf0c3519be165866e973711b45cb478395762f2c242422f845e1e0a48fc653017d1e0e464878316f622923c1c8c917362162117c22f10a21e0c44e8b79123d1e0e20c8bb6845f25345d787c10f061fdc18585f1134612ec2e18b0105a613a42f08493045d2ebe5bd8b9b06162eba5cdcb0108320c2c5cd415b82b60ada5eec15505392f6e34781f097b30bec5ebc2cb155d156e1f7855b0b392f3e27b839d09e92f2e0a080a901a527ee13382cb155e0adc35986bc91e70c2c0df85c311e61fb2168c26705a22be2344c3a50c350dd613382d113f507f60fe887110ce0dd43b387650d521acc4c8826d06161a245a4c2d50bc2) (ReplayFast.packedGroup 6 0x103418e405780161cc40108789003a007c14682a50e3206fc153873b01c20a84354805681db05f44f740578d7e0a3c1648aae80a71174076401b80421e2400e801f0f02002c0108789003a007c14782c90036003c3ee85e0803700843c4801d003e0a3c16485e300421e2400e801f051e0b2414680570f6a0c04005801b09161bfc0af87b1054a0a9c30587190e761cc40df80530962131c4b48799138b1d9c07086a90541014e005826d0e16014c28a819105230494242415f8916057c3ca84970932015c3da83010ef61dcc00885c30e9a1d644aa862d0bc217bc4d185f106460c841158159040a23ea02bc00b00421e2400d826d0e16014c4e2848b02be1e5424787a10dfe132c50682c915821d242e187550eb2245c316805705e60a443dd87ad0c12180451387309583181c34285ff0a2a0c5c0c840578996015c191817d0a2612041e88390941b00843c4801d003e0a3a4fbc0e1054127160108789003a007c618401b80421e2400e801f00361e0614782c901d9006e00d83010f6a002c3c08609001e1eee00587bb0fbb15643a247bb80421e2400e801f142a0a3a3c0c01b0602020c3da477d86021ed43038082803700843c4801d0016007c00d86a90d5e1afc3ac85c30f620a3414782a5054e0b2438c873b06460c8412b81890f5a1e8437ac60b0a72174a00dc00b00361afc4d98c15053a036c0108789003a002c00f828d051e0a9c164873b01c21d6c60f80ec80370a7406d80210f12007400d800b003e0a3c164832302fa043439d80e103121e840058c1f0eb519d65ff83228c2f1d9c4d0434d81b627da16cc2d91669080616c820104f1081e22c84308043008430b40ed956a178a033c3cb0a5d008602a805304ee0bc410387b50016019c3ad84cf0042015400582f305ea1c2c37a82be8043002c033875b040e1ed426780210f02117c132877d0dfe271422480db01da0a743578759069a17ec49389ba869b002c3038c14840f002c16e80210f02019c3ad845f04ca1dec3b9801d00360c04103829d01b604340be83230d7e1aec34f895504f617bc4d1831301322c5a103c2dd0ef61dcc00886a70d52272c35f876711d227ac13c89af064617c42f789a304120e9409b822b02b223ea05ac2490635020e029800b05e60bd42ff85fd0e16134426984cb0105019e05a80670f6a181c13b805500a60bc4103805300160bcc17a870b0bfe0b0426587dc840f0b7405a80670f6a181c00580210f0210dc23b82070f2a1034132801d00360d34191817d021a1eec4f5848b0a290d3632586be80cf00843c080b508ee081c3ca840d04ca0c040d180670535068e36386a680cf002c0108781086e019c1548719037e1e92095c2dd060209943b3876d0d3e1aa43168279053607344d740b5840e1e5427580210f0209940058749025611d43c885c70e9e1d343ac89cb11e218b41a68a0303460bf45788327031619cc33a86350169068e13282070f2a002c3a480210f0204ac23a85c70e9e272c1a6874d087a1d5436b8791081a1dec3b981a30c6623941a8843f08860f0c071836b06e20cec19b8037141a0b7413c4a0d8ef61dcc00881a51725068e13282070f2a002c3a480210f0204ac23a85c70e9e272c1a6874d087a1d5436b8791081a1dec3b98011016a18c431a864306a210fc22183c301c60dac19d83370c76186416c81a304f10d3616d8b56816b171c3a7896305ba171c3a7875513961b5c13d8279016a1dec3b98011069a18640d081a3006e28321a6c77b00220cdc1a68a5306d60dbc1ce8c43006d283630d8c2b17a127de0be810c8257002c0958748831b0bd44fb412b8b8a1d64316874d11e200843c0827700aa014c00e801b05e20b740c6812b0219063621b82650016036c07a816f053a05d417a82c10e1504ae010878100aa014c005817d031a0c8c17982f506021c2c3da82c1057e04ac26586f58c06090c0fa420780421e04005846b182e057a033c01d0036002c088811502d203d2010c00b04ca00843a482070f2a0b740334207840e30743d04207801600843a485c50eb218b43ab87170e9e272c0c484eb04ca0b7405b8279155e081c17e82ff156a06243bd87730022240c2f384f907862f32010c0210c2f2ad44f5443589662e8a041c7dd0106090c163402195821e64070826505ba008423484730f2a1e4405c840d17c609ec34d86a3087a26fc506402180160b74560879904ca0074010848b086a311c3a9443581721bd430b402185ba2b043cc80e104ca008400e84350f2a02e4527827b09621a6c35188f1137e0a7407e830102fa1ed43038514958311745608795017203dc132827705ba09ec4e58c490c0e1ed41808b6c9893175c2e985410555311e5fd86fe988b03fc352829e973306fc5cc4c43834a186a620c5850c850c4e189829d02c617c261fc2e31635296e2e28a5b08852ad655a87a0987b008400f853d0a5530ee48e8b5c9873125c2ef432d865a0e2a61bc6af053d30d625b8b82986703942204c318dde0a3a617c73f0e9927e60df89f8985b0c9c09a832098570e6c1ce8a529853309c19181370266290a613c13d0272290a612c4cb0bfd308e16685e098430b4c2f04c1f938a1bfa60ec00b0042007460b843295fb0c4457e85ee956b002c245848f156a1d4a60dc9691346187a60cc3010535305e24e86fe982b)) (q (ReplayFast.packedGroup 6 0x190a410c6110d09207637d8616903304dc19148158e0604ec408c1370f2920362f881610881202617088058932178a400c497067610723dbc12b12d11de60c5832684a309445134721881a25b2375c35512a518be4b18645083a15441e489288beb1ff42d2c0b905ba099447f80848afb15f457f451b8c461c34261444785be2c6a1e1c5650bc2080c2cf4095887a25544cd40938606162c2f7409185be0c82047c3c3079e1672042c301121101d612b832880e709b45104051840a0c82027c26504f50136375804f009a20440288075150a2aa44004071824e0b12027c04f00e601c403a80510722307a027c04f105212c4531809114d1013e0428819009e024c4028095011e14ec291837f070a111c3e6404f809e01442b640938a36021404a80930a3a16dc2b78091104a17043aa891712be27d228dc0850aae01cc02785f70bc20b24166862f1001021604288210a3616942fb89911002178c039804f059218ba2d2c095012601cc02785b50bf2178c164862f154d146e28d85a5096201cc038807513e617d4404842d086630f40488825101a17043a6843d0e9e272c057836500e601c403a847d019e1ff440c89ed0b762a5a28dc085104229b428d448389060fda2fac07300e201d424785f4810b01cc038807500a227cc1c880850dd517d661e88148b4b01cc038807513de01cc03880750a3e2c44375851b1042021661e8097103a2064406807100ea2054271808518a5146e04a80930b6617d42dc4085812220943db80850ef215c42ac85c10e9e1d343228c0717ee154c1ac81ed0c29024604a808f00ea29ec28d881d012220145cd846108e614fc4048363102a0dfc2918c57188e2082048c05100ea0e4453d807300e202442588c1e812316944108091102a206440e851b07e62b3c39b873d09f61c5c58984f3101a123c22b88088123206440e85a5104215c402880750722146c53d807300e211a440480910a02307a2d2ca7b012a024c039807100ea14e42d288150c1616dc4b985948b4b14e462b85570a3616944068457143a20222d2c4eb0a72207440c809501260d542d285b70c0a20a42bf87211469169621b853918ae148c2ab83650dd6146c53d807300e201d42d28c550c4a11ec62cc0c90865315e04a809300e601d42d985b90c0a1652048ca7b012a024422e8517101a12c42068b2c94ab173c0f2451b94f6146c404842f00e601c403a805107221bac0548a5498ab23a43fe451b8a360254049807300ea315441086050a72182c2ca85b3102a155c50e4c558dd6014403a8391103a29ec03980710ab217841668abf18a72004628c127090d313e0e481e0989b095c1f985a10e6e312e27d8a308a3729ec2e9851b102a14e428f881d104210b44048c47891e1b72621c6c70d4e242261ec4cb157d06de13781b7183130c647282df0c3530ae0898115014e03d260fc481157d3076067842e982f0d8c1c14c15910a2a7c43f4c1385120ba617382e900bd301e498852e97cb0a94153803e97c711ec01f837e97a3115c2164bcd8772053c02f43e7880a119c288413587da13cc27a83e7026a23ea5d5c5e309df13bc4d54ba38bde268c010822b11c92d5e02b826f0c391cbe025872f0acd2d5660384848feb1fd4006873a966b099414d4b178296034a578c57110d52b06198829b053a06fc070883a956b2114434886d0ebe2172198c8ad066221da52ac487157d289e12a88fa83e30cac5f2400b801607c2506c00b16a901e600580788f7f002c3df4077801601da017c00b005d01ee005807a8063002c01847d980161f62019c00b0065279600589e480bf002c02f49ef89ae2afa4b9cabf012a024452a48ed91da2c4a3eec46f01a51eee237810c8f6b002c22b87d88f6309944b947ad929a27fa3d2c4b509e503b622080ed01f91e860be85168f3329fc321479581c203f23c8c5450f1311cc2e9478586c21142361c0350d8512f625e89e28f0315fc2f7477d87ca09342d9477b849a0c823b9c18901f91b0e1a7836e844f0c1447d4159891e294a041c40d0d8d014e20684428043055c0ac85f0803f180c2d385fe803b0cdc21040118462004200dc19b032a09e2008c2270641002e00e801f00421e243dd87ad051e0b24005878513c230f2005c00b0e6200843c4801d003e0a3c164805300361d243bd8773002217243aa874d0eb2245c478862d06420c8c129824f037e0a84299853102aa178c2f083cd026e0e9447d405784e21044363405589f20f0c1fb405380421e2400e801f17fe014c3d683010f6a178c55a86090105014e2f0800b0fb9006e00d80210f120074005801f051a0a3c15282a70b9e0b2438c873b00a6003c12b805705e60c043be87b50f4206242ff8329156a12c45d586c280a701543da800b00421e2400e801f051e0b2400d80530f02002c0108789003a007c14682a70e760a9438c801b096a1e8423484730f2a1e44206831d0f491e06180800b00421e2400e801f051a0a9c39d828f0592006c4b487670eda1bec316832303121e8422e84690f322f843ca40558036007400f80210f120a342e780550016015c17982f50e1617f456185ff182607d40b982c680af002c0108789003a007c14782c90036015c029c0530eb5015e005873100421e2400e801f051a0a9c39d82a50e32006c02b87a108d211cc3ca879102bf) (ReplayFast.packedGroup 6 0x53c1474d6790ee03844174d0b9a1621b26b2c2490bf5358e43a8d0512d93586120823b0dde08826afc991110533461248cd09abb01fc0b88b110911356e174828e9ab3215c095886c9aaf348c6aac9670f01354e691899584ae15c42ac89949aa300341ed8c509a53242c00dcd290901004600d80109a9f153c15a4d4d9a0e103469e4d4b8bc6123c4508af511453526228844908ca252a2d6c40d0b59351e46c88a711ba311c4654d4590fa30544234cd59106235c46d8cd510dd350e44288d911ba33544384331866221326a0c8c71186231469188509a7f21dc03588629a7b15644574a8f91b2225c46e88b511a60d542068571151d34ee46f88d7112a22cc4688d398f020d544b38a388c5318a43bf4d3790fe15644404d3591b2156446e4d339a0a21dc439887d108e0c744174d3191422264443889f106634844514d2f914a220c46b88b311a221bc133840d1a5b2c543c04d2b819a22124a4c9490f1534a603d8b10993332644344d279a2610ba68ecd1d0f85349661188809a4706fc47c4d138152344a177c05b00ba0bba690c0e11519347e30885d69a3b2cbc5ea4d1b8f0234664b38a9e9a2f17c42f78cf90aee33ea68ac85b11a623d446f4d13828204a2515c8b511a628ac44b4d1184ce26b2687cb131a1b1c6c5674d0b90d2218c4358b1310bd3426040807f0631035e0888113028e035a683c8a3081a22c2659ccb310a1341643b840d10e92e9e5d388d69a0718242884d018b8223422dac60f0b6933fe0df8cc099fb0a941444cfb918612d44564cf991ba22c425a88c6946f234c46188ad10a6233441d8a37165e32fa67bc8dd119e2354679857f151d33d646e88cf198223523eac7d5107933ce4678355112533c646d88d7114a311c4644cef916612d44644ced810201fc18d4ceb915622644588c47115d33a6434886310de21b443588ed10bd339e433886d10d6311c430437984ca23d21a4c379075e0d22672c5770e61338e1018702940b06fc5024c9b922a0a6a184c2e9193505be0b780ab01e90c1e183830911c93386322871c821f113c087844c837b06f42c1853096ab2d54588848680db01b42194cdf84ea1cfa66ec4591839336e067820699b315644744cd585a62bd2069c4310f3a034a280c50119a9335e245842c99ab13f42164cd385ba0c8a668c23b0b69333e0bc83e304923336006874699970b3457a4631801a1d6a01dc6310075332630985fe998f264415b8cc589162d9a131c1e503c6085413149c1806a17244e080fe988311ac254842e965b09742d949af881a2ada340c587188116b62bf8b2c839b103452d41c78b5a16ac110401185ba00441908279040207340e38681034d1a2616e86bf0ece26bc19188e913d608145d181370d11330e2368545155933062bf8965145132fe12b89fa997b19dc0c54a71851229c41474051841601425e6c5fd0bfe090c1f1800c809b01345e64be5809a2f92609c04d18252f8e0268be280170134005400d809a00324f2c04d13c900fe026803e808301340204927809a249a02fc04d00bd32ee02684a50946017a65cc0cf196f052421741198c760464323421d843a0a3a509c04d09b613745094cb586022372659c1bf118532c6180829c8813145428c83b1081132be02684cf137617ec18b892708910ba602682e897d3053c177448389e62fa42414cad8b8a0b5617a82d4995706bc1464ca987ba329e2448951090232960a28c849947029c0774b0382f22c0a0c0c33f030213da254c04d094e12a402f4ca1809a003438546598ca21962577c9170ed22bba546c35516262a342224c8582de321264fc55910d532760bc8c969937047c1624c998afe21aa64bc17109091a06340867a992b039452d4bdb866e2d5a12ac2df04aa0c8216ac7590c5a1d34478874f0d660b34136899118460b543f682b7056a0e94098855913e200440cc8bda9927163c2fd4c2f881a09b461740e981d201da648c4090a21323e066885c991b11742244c8b84da2172644c3ab07212ad642e82cd1569321e02c84ae990b02ac0944c6b809a17fc63585fa990720b44f9885c99030134006802e98ff227c63ec869133e230a578c86d15e221a263dcbc5116d31e663b8489090205141d884ae98ef0f441d3840a98eb2dfc53b477381721dca639c14b05e131c62068ab70b7a0d6c1ac86af151131be124859281db099420680e10172242435386ad12c626fc364841f091603b247fc8ff121131b611d81e498d705d44934c69807a079a633c247141b013450640038396000a035c5e900d5293e1328a4e98cb01340a0805e800717a400148e78056239a035c27700d52cee0148b3a967f1e8c59f476180561d824a5c0ab1295318e026800d0e61275602689d498c30cd42954c5f84da1b1a4e7c18901c2273c07e4c5d85ba29d262dc0af084928260c18a0898af178c27a820b18ab008409a4c5384f20a0413580be987b2c442404c378abe23ea60fc57115ed2fde312847a8e6b0fcc2b887351625250e01a81bf12851e36166878c9637150453d4aff8972278a554c2650b8a1d3c4e58a96954f0a8c1464a7b88e229b615485d894d30c0459a4a27815e26fc08149f5986e1c924f9c2f517a527be1ad8bb884530c8c194822904b1266e132829e92e709944844929840a082c1944829874a0e7c27c4825849e)))) (q (q (q (ReplayFast.packedGroup 6 0xba469dc2c1058a09040fa494390b6225c4a188428a0f141c485853b0a7a34ec70087490a7a14ec4ac4a6585be282a4acc30112b2223c466889f115a340420688090e9e1d343ac8a6512c6255404a862d097e20042f78587167e0b7c74ac0510bc125664ac8e81912222bc6fe88549c7b170c3a6895513660c042f78c991c7a1e0440b87df0f461a2271ec81b0fc61e9c3444d3b8a0e1214092853b1bd60dcc485845101df112422f80ee99a3086c178478f8e821cc43a483790e31141e29e853b093e128402f848b0a0e334417481b1051e02bc3c782f31a76170c3a7874d12c625546b58a43116a22b43c088ae8f1f0b040938e011c7a1d6c3c7875299a3122c7408cd10bc61d9c7308e0099a326cc66885c311a20d5444a45078a76141c749c3731d2539861808e609d271224093803299a313ec4d985c31d1e237a283c49f0942017c22484510a12141c22f8e9302ea334418d4e93929608424acc9590b853a464f588709cc339842f74e8f91a228e446b4e8d85ba21ba085c043021525662bf89589d17213451888ac9d1322741f988869c972da47254e1385d2384a743c9170eaa170c6bf4e85837e212a741c9eb10d53a064f588629cc7356c1078e629cff214c4698301158133d642b88cf037e33d24e9c87310f621d44e9887c9cfb21cc4248e0d111d39ee4c8887a9c3f170470f874c821b04341574e7988fe39de1088cba9ceb37f43ad4e7390f6311c43a4e719a9623147028af51c91339e67382dd1a95390e72188c4949f228c4588a4f107d37ce46b8df311a139be1d285e09cdb255421e8def112e22d44698e6b96d227b2734c885114e2f1c4654e6791062294732cbc7119137be6f785ec9cbf397c4484e6385d20afa730c2dd1931397e45088cd115e397620689ec9cb71d9c27d895e95df233446c8891115e231446a8d8f15de257a72cc6051585395e4578a4f107939563a28cd9001d16a62d482209ca7214c2bf88549ca3363c2f64e4f890212141d4811f00bd39366c786d295d3235c57a88da949b29342b98ae8946f234c4678301146d392e469885b112e22d418e88429c9338544514e4799b2233a03ac8d500ea21523ecc3471ab51efe3ec87be9c8b03844e04e43891e2282720ca15057d38c61aa8e309c7f245c54f4e3d860234ea681c4cb1a0538ee3b384fb1a8938e6475876714431aa45104a8f951e229a71bc5771c6b04ac3694e33908e21f40df8e3186020772717ca31108938b60b98b55162201fc6894e2b9102217466c887e9c5321a470688449c4f23343af8854971722144698b8b11b938962458e089a4321cc43e8d211101388e4488d23109138864f5885c9a4321dc4178d2110fd387e4788e0c9c3b385c4634e1b91462e244254e199b4e227a70bcb8910a1385624788c69c270a3c14482a701a930963038c249c23003c36e87449c1f223445586eb118538360df8ac89c17122c7024e098bc6381e16682dd10b9288e1368a229c0b178c2ef8acd0ab226444404b3b967614ca701c0e11655380646f88d310b6225c45a8dfd86aa37f26ffc88311ae2164468857f16662a7a479c87f11e621526fec2ad0b8d37ee1368a9f081a2dfa515c88511a6216c5b4826d037e28ac3244df991862cf443d4df788d630726fac137065137ce44a88a50b5a22ca6f8c8af118a05644504def8be2365c2bf8dd69b6f363c3aa874d0e7225542f7830b10fe21cc6db887a8ea3363c3a84ded9b86237a6f5c4c7090137a62ac859e9bcf02bc1474dc3904e370a6f2c8e910b937163148dc49bc72204035886c99c7156457a86dd0ae6167c2ce813d073a338a6f0c0ab005d377e2f08c9f993e21b26eec6d90e79376e066887a9457245c5154dd990f6123c43a4dd785f621f2677ccef11bd37564428d351845374e44188d71996236a6e8ca3510f5373e441830b1a752da65b488a69b4b36942f64dcd8c82191a6b9c8eb1ae621ea6e5c4591b93252c2284dc799421f0c6664dc585a21c0a6e1c7b3110a32b446e4c4198820aba0aec2bb056a057408d4dc19186257c4464dbf915a292441d47e58fca22ba6dec83f19e6281a6ddc5a1040a16726dcc8771b5613a26dbc87d159e2202156c755122e2862085c2ad021536d61aa8a189b6721dc17a83309b63227c44c89ed110d36be58f88129b5b220c42c88d11712236a6d5c8ab091e22624b6c98b027625b26d4c0a7005d369e24788c29b4b368c2bb87c31101368e3e1887c9b43180c6ce84809b3f131c2244d9d87ba2c420b9c48102e6121a50bc189059a285a6cdcd13051d322e1328c8a9b3322bc4628d9713b505ce0b98d129b2f0bec43f4d95801a04a26c9cacd114226344624d919906219a6c7cd8f0aee15cc4664d8f919e15fc46a4d8d848208ec1104d8b915e12d44624d5d863605e46ae4d878b861d344aa85ef0be2268c2ef85e319320b946c487811b0e12ec4614d89919a0de442a4d878f02157c2c38b3e9a2b21c41328d149b0b252c2254d8393d6342a6c0c4d71afa249c2fd4d7f93d621ba6bec4d7089135ee0ba8c809af3122c6bb4d5791be235c42c88d11aae236a6bbc9eb1ad935d646b88db19b221ba69fcd3f116935ce51a88769ae3220c274886e9adf128402f4d639322358a69bcd6f1a6e177a6b5c8a11ad6229a6b7c4e91adb21b436e886a9ad71e0444f4d69829a) (ReplayFast.packedGroup 6 0x225446d88d716262b3c45984c711911f7647686308dd7122c1c38480865f02946c7832f09e2049c2da82c109620b2472887671366170c57444f189e21d222dac127121608441608489197605840a783ab095d13c639889f90e310cbe6c78b09065d0f3621987dd08590cbe1798d56862300343a44181881a2a1a0b0c49f1add037e1b98450817732043c240a5817614ec44b853d11b2037c28f81611c021064469885b11be1fbc3d98827096210dc26384d509b2232c66682230b821d3c3aa874d0eae263c36b891711e21c5c1f681bf143214c41e6834f0ade029466d8843006a06040ea83e5049a16d20b0c8df11a612c42e0874d087a058473588b482c3234c42d88a711be17043aa8917037a1d5c38b87ef0f66209c25884c71196123c2f185df09ea15840c181348177037c258853b0a7a147c19780bb12b212c40b084f1102e1f7c3d18853111e22b42e0874d0eae255438b831111861bac6b44311893a37dc4e3843282c309dc25883110992133427888170fbe223c466889f115a3404631840d0e9e1d34111809512c6255421e88010bda17c45ae81610d02193c4b280f7141612645328b3e9417290c2f18139013202f24b2c8ad081a36fa05dc32f01be12c429d853d01762566468889511ae22cc2bf896512bd02ee28f84b101761704278874d102e1f7c3d18853111e233443488ad12aa17b42f88235141625644614a0b893a10b4219846b138f02bc722883a89e317043aa874d122e255421e85ed0be2278c2bf881b0f4e2244457885517d60d545698b3b13d902ee6f985c10e9e1d344b18955087a13c42f685f11cbe223c44f8869115a08d42c2840d16ba20040b080bb09322cfc4e0c2e3141502ee52185e301760b8c59f44f192aa10f42f6857f1cbd0cbe06f84b10a7614f428f84c709aa136419789c71382336c20c84c7096217043aa874d0eae26cc36b8955137e1c5c2f685f11b5e08d45c185850afe1f7c3d18853111e230c41d8ad107da00d43758bc3030210cc59f80af0ac2040c27885de9707131c2588daf0fc61e9c44888c50dd610cc0648744938f14f429d80df0962131c4e083118b821d343ab89b312aa1c5c2f685f1062208d42c2857f111e227c4618ad11b4e28745a284f50ac2060c59f432f865e2706468885919fe235a197c32f138e205c3ef87a310a6223c46688691186318c11185c713921d343ab89550e2e18e42f886eb02c210b42198459015e270441d49c7865e10642e087550e9a1d5c4d986d712aa26fc38b85ed0be2278c6d78235193215fc3f187a7112221544628ad107da1bac216843308b202bc41e89c1006a271c0b0818111ca13c430d82e30bc51bae2f885ed046a122c65d85e309ea07e462a432f865e1ebc3f5882311a2229442c889511ae21bc464848f0afe33042f681b90ece1dac37884fb0e2e2e047478a1d16022d141a785078ac223da197c5c10e9a1d5c4aa87170bda17c46d7823519320c442bf87df0f46227c46186391b4e2e0a188c5f10bda08d46d787e30f4e224445088c5091e315c50e40df8a7614f428380df1c02234c42d88d911be17043aa8917037a1d34478874f112e106421b8a1906960d4c1a780a50c823a6a052c8d310b606fc3f7882710e23454132899b0d8e05840528dcc81bf037c283853b0a7a0c4419786410e621d142bf86eb0e9135a62168433019e11f2375c7430dd61d6a197c32f11a2225446b88b3119215fc61ace5b14690cbe2e0874d12aa0cbc40b87df0f4623344348cfb118626642f6858712b30c1431c432f8b821d3421e89550eaa245c4ac8481070e0cbc40d87a7112222bc42a88c513b612d41aa84bd15a627b45f58b3b82c2105459d432f8b821d3c322857f0aa2158419749598b821d5c38b874d12aa26cc2458cbb0bbe07e4197881b0fc61e9c44888af118a276c25a8e9f186a12f45f9858b0c850cbe2e0874d12aa1d5448b857f147228a43c0855f1c1e3a7c2f6823110161e5c4318b0114a10c46283853b06220cbc320c1271216032474b84a307f306c46ad432f9d3a128c65d82e903620a3c2148d88862314ec283843701be106429e83f90fd6208c4688859112a235c43788c904ca06fc54f8cc10e3a1c8c39284b909761b1c36c86af13360a6c05283110c8e196c32080e7065e1b0a1fcc50701be14f41fc8959090a242c71f8d6892b3170c3a6895511862bec4348b01119a1d5c38b848b1976177c33381f90abe25646c34e3f88b23626017844c9ad3170c3a689550a3e2f2c219848b1cc2178a1fcc5c10e9a25546b4878107f20bcc0938e77121535a643583011b110fe63aa891714720d2c74d40df8a0e14ec29e85970a3e13ac24e890b085a10cc2358453015e1d246b488270fde234c46c885b112e22d44218355006a171c3aa87570dae245c4df837106de14bc0de80ff078a0e6c06f86e307f135a629e85c90eaa1cc43a28e3f0e31321e02e8c8692b30c4459f45ad90a22a7c46245078a7614f46b48e010a0e35a429d895911a2229444a88d7116633bc2d649598a7a14ec6b489589d3f28d47074d698a7635a44858e9d89020dcc74dc02f08a13a6645388cb1c7b267c4384e358afe38d26b4c5070a7a38f42908d69095e017474b81271d0f00bc01984509c7b122c748848b1c7a234442c88d71d0e2a7a4a1c8d31286237a74bc4890756)) (q (ReplayFast.packedGroup 6 0x291c43e82cd1dc1291e61781f712be094c5c181810b02058c28d493789163a3c523895e8033071c0528151003116ae1c7805e8b530eac24441f790ea3a143f640199af614ec2e087550dae3b8c3a688f105e614f473a8ecf16ce17043a6843d0eaa245c2ef85e31ac639ec747820b159a00641d1895f0b0616041298b83103212dc47d41c782a2147c77d84a5197602944f2848b0bc60b2471281b11b1a17ec0fb85a882a3029429e8609038e14ec2e0874d11e20bcc2d581510102088c49b8b679bb209b414d8cb3091e3b5a49bc5c10e9e39d43a6843d0eaa245c36b89631cf63a3c2f185df04162b342af8253126d05460a88c04947b14846cd848482a30bcc0e380a50a7a182429d85ab0b821d3c73a874d087a1d5448b86d712c6122c73d8e8f0bc6177c1058acd0abe094c0a88081044624de51e8ecf1dc60d544af8937170614cc2c084b71ac23a1251ec2c90a420d847668a3d051d054629d80a50c12071c2e08755122e094c3a78e750dae258c29e8b671d9e3b8c1aa895f126e14cc2c1858106323a140a88d61984e23ea5b3c0a51db60c622d5c0a50c1217043a78e09091637642d58861091e219a2d5c6b316ce34420e3c51f1df632ec24585ab038e38240d88d60838f147c0e38efb890a10cc0b88d12838f122c65d8e090bc606c416481f7038d31c61368c709df3127476c4ef7882a12dc48a4ef5891635c2617c8a1115e1704617887e88771d344788755122e1d3c0df826d08753bce2c0853304da1b1c2098415123a245425b8ad29d73104c20a8eb89dc7205c75088029af7135c6bd8ee29de30b74132806c9ddf242c776cc8712b13bae29982950e7d3ba62c186429dcf070c14d4d7b9da20ddc3e5801f0b2235ea772c07f0102163c18c8600947f365451f4ee389ae3b443e5801f0b223b6c05d4ee184da0ada76dc4d702ea05c476d84889dbf06243ca4edd8596099c0364edb86ee037a6f2cc231bc93b662428d1308653b5e742889e941701645054e75967639d276ac4f51cf53b4e2ef8c231bb13b4626b85fa9d9f36ac4c888769d9b1c2c73589909d9718ec544cb5715113b2618b8ec7801a1d4a075c0eb005d1b1636287809d8b10bc2168bcb16a93b0e2dd841e9d83102c1be4ebf943a229a75ec3010d113aee4c8882e9d73070c30a4eb7813e02fa75ac411017938062378c1c99bf2d1c66f86148dcb27c430d86430dca060c70042f985760be408d4eb384820b02758c68f04593abe11683989d5b31443a94eab831202f2754c87b04ce219a753c889096a2232752c08d011213e2751c7c310b93a86046808710160d541b84e9f86aa1f8274ec2a310813a6e17381ab05113a5e03d83909d1f264443e4e77932221d273ac99110e539ae3a9848f0e950c26184805e9cc3308c4414e5b8d12089e18182269c8b16241ad852e9c7f1a9c7064e1f8112022c1934e0f801a1c62700c3f709f137fe25c84bb11ca186c6f9c49505c2178a6f6c08b010e06fc0ea48198eb218b417088190bc5094e01580290a65024612980909b9f0e8c2ef480585ca2012113c809044d373624c8c270bc536de0b3813f032136b6219846f1795362e116855487cf12741f34d899842342a6c3c87d0afe21fa62bcc570e9d35be475887491e723ac440472b899a12122adc72b0ed10296479855b014a37b22adc55b11e6236c0528d6f0a86225444188d10aee23ac3b487390eca191446b8dcf159e15644648551070e2a946f54d6f8ab623cc0528dac9aaf11bc47049df90161f4c30f455b814a23cc2ad85431b1e277c68a4d51811e0f2c39b84fb1471345643e89f9108d156e05288f30ab5338e2ab8c228ab7277c2e0887f1102156443e88730ffe1e2c6c787550e9a36dc39c891712aa13ac36e8af50ab6338c2cf8a391ca233fc2be8499040629421bbc45106ee11324efc5c11b1e277a505c0d1141534061698267056923ce052853d11e62214469885b1c3e237a59ec49d1bed23ce052853d1bfe17043aa874d1366245c4aa8d45167a23cc466826d06160b3454d85e091e72a7c4794b3d90a62cf442a451d90d22a7c42240a58a3a029267fcd8f0bdd315e322855098ab1d9c27d88e91a152f0e18088de931b32ec242462791d221c22e3c01f0a760de429e84cb09ae12c42e3812705820b243138d69178623244c688a4978717042f187550e9a36ac48b843d167638645c1c35513da14cc2068e848b8f137426d8b8286f314ec29e8bc305e60de426d85c686f30c5c18a800d06f1171e03d812712161224245837318aa35fc2e389eb0eaa21a44228863122e266447a4c5592a2036c6bf85c713d61d34434884511e206fc1504bc38a7614f400f84db09ba2e0c093821105820bc402d814f072231425c1c079150d2cee443848f11192c261328a4095d335444854a8798c61d2438c8c810e8600cc4a88e749333099442f8db510890de61798315062e318c3a483790e311f2e26d8c9286f30de43fe432f92aa266467d87811b150296052832f11be1d1c4b588d91a6a237432286dd0f96122c1c38c50941732ec2194959824e3a5c485432f814a0cbc2a189591416236c46b8749154a242a505cd8f0fba2c242da47dd805e01ec3988745006601dc03c8743001e11443ee49c78dd615424acc4b11ca21d9c3b484fb13661ce42e0895892cb06b465d495991a2) (ReplayFast.packedGroup 6 0x181c5cc4d1f891613a267bcadd18452dde665886a8ebb1d7459a42b3803e14fc5bb8dfb05652dde2e5801f0a8214fc76d8b8b0ba234fc2bb8b7700d6211c43981bf1c612dde42e887116ee217c17d871f86aa1c7a662c48509020dcc6a445d19bc623722e6c2450391172e00f88f30a3e17442e585d1003e3b6c66285cd173133164798cbb0a3e128c5058cc501923052674c4fb1b2a3a2a66bc8811162215c67983788ba3007c479851f1db633a42e88cd71c0933a6479851f19d2316403b8ed899d3007c4798edb0a3e2bbc65d8cc50852347a662c1b10519172e2168efb0b9617fa60ac07700f601e451f4b999dc217fa5bfc03300f63b02599cd8f0ae22362577c49d08d210b2479c2b3003e14fc76d8acd1dde23ca566cefd003d23ce00f853f1db623ca515c8a11456221a4efce1b10e923ce47989df0ab23c042ac8a2b188e308c43d4a2b913a343c44c49df959a352c46248f39c923812159c2b3003e150429f8edb0f072e2c6c788f3191a0d2c3c189390ab229dc48b84fb0ed21cdc4758ce892730ddc43f48f39b1e1e0c6c98e730ab2363c4798c4716663502479ce8912711e0e46a88571a3223ca159c01f0a8214fc76d89df14560acc6f288888567363c57782b310fe211c60a855909f61cdc66242b39b1e2bbc2758b7f056622bc74589670f050ace159837696ff15641bb4aef973222024efcd4719ee363c57785591dfe37445bf82b3188e22623c1c5ed0bde1e0c6a8830f13bd0ace589871d122e19143b48af50566154a67bc8b11a0e33e467b4f01984621ca77fcb3b0bbd3bf66cc85cb1ac53be610a8217051d3bbe61286071dc317ec6848c6e9733215c2e38b989c7f215c2e38e3e9db714e400f4ed7936a383268ec4b51a393b3652582a09d1f11dc342493b86aa24ea5bfc851115622741aa840d16fd39960668e0b9bb238226ccce0b089935ce6cc857f1ae537ee4968dfb16c1374643b895f122e1da46e84e2990ea0de44254e27861621d2705c4491bf70dcc6524de5909222444438dfb10e5374e45a857f115d36b664c88709b4f22442bf88969b3722842bf88a69b2b1aa427d895f1cf9362644389191095358e2fd8d630bfd2e0e5c1860096ff09b45bf8a18803f006400f8dd29ac72c146374ca5890232942444d619a122b6a5adcb5b116533a643e888110fe15c4662c88114ae211a653c3dd0721325e4678c2f9c1a215a602c8cd1c1a21523c2c8c5031220f2349cc6f0bfd15364568571116113c643a8d05083d10ee1ad8a768287086c0a1805e82a70c84191822502a61a4a00fc4f100321e142a68c05003e170421d8a3d99960dde5668e26803f007c1bb89ad815600ba4d4c2670d6634dc66289ac8f0b00644d487850fbb01fc03e85928f0b00642a180a513521f743c28c5f09e2147c77c8c2f192e35841ee8a3c992f17043a787550b8e245c2ac8d888f0b2c1405587849353150c05286031a1213c417980190fba0d84055845118be26a46538171192e32a6244849f0721329e00c8d61147b0e4424f82ef147926a64d48ce9059a1ad42f18cc51a21317e43e888110e621dc476887e9707127477d4a998c8a2a6469b4b0587c232a2278c0191706329c27885c10e9e191454c8c0508761b7461744f180322c146b18b830a9a15bc1bb80ab09e12a662458e491c32390c240855918bd02ae0558a9909120eac2424ca7960a00646b1859300fa329a6b1c019160a0f7470584809ac3148424484811a26122c2f182c9051e34da653c51f1ac12e0e5828019014a2e0c6378cc89707150c5828019014a0f841ee8ca71ac617043aa89171705358e03f851f003235867058ed89a4b2e5c6d684849a2b38942424c5f870e1f1a21dc43b119d301668a887d110215c443f4b839c0a2d9e7248b3b1b5638645898e42960b029400c8ab2887722c421d8856938f271c2ef45e5902e1e8c4678cad10f9044e0b581750225171e6838c5e8b4f19142f08acd0aa215c4692401f86be2c1200cc0a50a3e00642d3801f14260c542e3401f8b4e2d9c052801f0b4f006446880a50b4e14ec44a84d711660d54441853d06f221622d3c019110614ec44a853d10b2234405285e50b4e00644528883014a18247324a879c1a23422d3c01911a20294441853b112a14f442c85a70bcb35ec54345a780322344441853b112a14f442c8a870032220c05282cd0b4e234428f88d70a7a216456d82f31df6122c1368e0d0d4e1aac35989170bca0ad42a78a30950f22cc48cc35506f3383448c8a188033029400c837909ba136c5c180a50a7614f45618a869707029428f85f70b8d0de600c837916cf029429d853d0a3e171c5238315150f00345434379814a006400fc7cb003e029430483791dde01ea523c3170b6a01da00fc0a50a7614f428f83790b8e007c3208315062e2a1a49bc56b13ca047c4c6401f814a0de4320807a8033029400c84cb0a76135c258853d003e17043aa874d122e10f473a8ecf1706071e44f8da71d1d007e052851f0a7a14ec00c84cb09ae170400f8d6902a2122c2f182c914e1007e3a688f11c123794645848b0bba01b4714885c8033029400c801e82cf059c09f8d9482a306c465d8d68803302940a881c7003213ac6bd82f30a7614f42f485c10e9e1d543a686b30dae245c478843d1cfa0cc47718937090a045c0b883190446))) (q (q (ReplayFast.packedGroup 6 0x20ca0a6c5b9160e101a0a1c01f029a050c646845d1dfa0d2c2e985d9089a182c06d8783054a2e2c6c78e3317aa23aa3c1c14d0286117422680db003e174c3058efd1916350c7158d8f1c71050e0a1814d003e23fc5f287830b9e11342248c2f18f236646528b6306be2c42617c01f029a050c3c185cf0c0a113406d88ff17ca0a9415381c7162a30bc442887f108e0c040df8ecd0f0130be5108bc718e92f565258b2a962b2f5444e478391fe053400f85d308c22c546b18143054a1e0c0e34b15803e23fc0a18be5029a174c06f8a25054a0a9c0e38a211a3a30bc3548b149443232c4218b9510b63b5c5e948ff8286053467b88ff0b9e366247fc8ff029a007c2e984650d6d23fe0a68d63028623fc2e78a2091ff007c0a685d308ca037c35bce9918fe23fc43a889d0d6e20ca06fc5fb0bfe1f2c2c880de99ef053423089ad889a11241af89ac8ebb0b740df82570eb928863028143029a113406d8a2105523992510ce9911fe21d43c988070f9e21847138a2098eb23146fc87670d5230be4618bb114d738344284a2590fe221443e8bb1060238ec3c046b791420b3417d81890d89050e35b814d003e1764232814291ff38c443d8c2f10711dfe4cf88ca8d6f05345358e2519890fb620a8a24866302e447f41a388ee1dfa0a6c14d03460cc435b83ed10fa21d443b8d05110a2fd618088810aee17bc3b288090c8a1d9c27d87c90ffe1e2c702887f092e156457a86c70aa60b7c138826f0c7e27c434a8615045a0d644db43ed829a068c19886b707d92c8e23989a687db0fb45918d4d18452c8e6ea8d8f164623aa35bc331003e182c35b8a6d00822ec46998b7780822ec47258b150d522ddc1368e7e976306bc15281e703c609740e44b77962a1aa4602857f19d12c5617d82cd0d7e1d9c1908c230bde09342ab8bb094db11dc15385da8663309430385fb049234fc78383188347322c19881a30f161ffc3e48d05110a21743d2c3011c91068e0d1833114da1e941594a6d96ee21b24d4cccb119d1e964d48b331baa0bec3d288ea9353237465a88d50f021e964d4876487db33dc4514331834634fc0a641a3829a007c1f6860b03460cc23c4c4770ba50cc6645889910ee1e5c40587d310c622d416682f51bca1a2441a86a908ee0cc43bfc2a90bb5169617d8ee08347182c2e984771916068c43a888510ba169441741a38f120bd4206877f0346288a3bfc82d10861dfc3de87f31c911e263c988070f9e229c43082f51066038451046b78c161e221f6c60b184a24943e58f0a829b071c3d2814d14da1e9435b415b913a22644538887059a0bec25a8d73127639b43b285bb0e1e1acc73b8bf507da2d240ad46b78d6e2f1c455840d04da232c58a8d7283ff0b3444e8899114e218473b82fb092a124c0ad89db184607fc3b286b31a0129b643d88771a0a2214439830112751e963d2814d003e29b463a887b17ee2204623887e97ef2ab43028bf698eb1e940a68f0d178e22ac44688c7081a09b41aa8c75118929b67058f0d1531294e78485fe8f4b053400f88751e06226444383551456228c7148605055217520a6c01f06ca05345368d151bc621ec6ec888509e321dc25a8d050ffe1e2c4b485df0ece1dac37886fb0e2e13c4529843f0bc61e9443f839b06b60b7c2ac84829bc7007c5368e17003e05345368d1517b22f1c45588cb081a378a68acd151c2f11e47774d159e0621d2536ce0b029a007c06683ab08f229b254dcc8b059a17847048ecf091e390c20688cb05ea192c54d46b7913a22644c8848b0d6d0eae1d58bd91c6230be75482cd0f3e1f6c40988671d82232a5eccbc710710eae44e8899114e218441982fb17b22cbc4ed414d9e1a05341d5822f854e08ba1d5c01f18f22e640a185cf17ca0eaa0a6c14d1c152fa643d899f10e92a661668e70829b3c3400f8e1b029a1dc463c83ab17ca34541548a990d4e30bc6028c471c2d0eae1c1836307c23424301414d9e1a386c78784790b9e34540a1c143090a122464383ab095e2fa40a6828a9e2701fc3ee8f050c05345617a8f1319160b3415b81171a293c4e35a86b30d521af46c88e091b72123c51188389c37386c7818f11855208ba781c2f51e053c3e5cc8f0d8c0a17fc492858f1e171644784cf0506313c1e30285ff124a163c782c1711913121464484889e07227444c88331e032f4c77fc9b514453bf622e844d191a181c6354eef854e1762510c26d14413b8616682671bc93b6e30385d29d830bec6f24bb796922edc15b4e7393e620d206fc461017605c40ba80df09112f565ea88749c93192c3444e31891e3822510ca210d11379605c8bbd977a1a226f1c26d0d8e1a9c0424dd1881a0bbe3e18b190ec9050e06a828b051a0bbc0a14db18436017a653c40d16461f0a35bc485022e1ada0adc793100e27c433588a71b5612d43e187650d661d9c37d82fb02b611e4653415b9b562cec6d883550b76056c22246b7891e229c17a826d13420b3435b40d58152050406a4d5188ca29b2489c5bb12260a2a68ecbc717ab229c17a883303ee26d45ea4ca7914e226468e8832959b0ee41d885b891e7329c24445cb9c3213a200fc01f10fa3b6c159c8cf1996233200fc5cb003e147c4798aef1db614fc1598acd0a8234346a88d9599b224e26a8cacd19ad3436436886710be342c686886a9a7f) (ReplayFast.packedGroup 6 0x21aa489c399007602ce71e899f193100ee01d87670166219c2df815b0da6232c4748be713bd185e10881f4816716fc0ad80b30732292c4d88597091e35b2059ca4b00761d9c51a88708077244c1cc8617007613ec717403b89f61bc44338a69091e290c2cb803b1e22343201dc1cb0f0e1f1427d882d031202cc4af84fb0cc62b8407086150076040230bc9130732185c4e9cbe711d1185e378848f1702103437d866f02b21ddc27d86d50c2e29a453683551d42274a536cae1001129a61ac852e944b20fc72c86050f9626bc3fa49d38df6103421f84b30886058c3788b81132613ec48a8536922713ec4898e2f144a274a525c99f073128962df815b136216fc0ad8399133e277e4638e590c0a1f2c3bfc77f16f1244e37d8399081a244c4ef886710e212d44f6848f146a217c3b58f110e2e23bc41649df9226274e1cc840d133e1e7c3ed88130d4a232a489c3990b7e056c48989b190da396430287cb0ffa26be26e8981862e17fa489c4fb12263c4454d860519e614ba489c69f05ba267c41c826513d124167428a68873316fc0ad889f0732241443046c18b3e1b04194490595ba23a230bc56309262a021ccc861113a228c3b988a70c2e228c3b98d9b113a228c3b988a7146a1d944f58493160223a432284fb0d3e12d416e88070f260ac41cc820914e90e6631f804b0d2a1cb43708567198228e4722822d06b20e623b9ce590c0a1f2c3c18ec709ba17fa167c773059e2d723d2c18901621e523c1c3151d911dfe26e82b28ee336ac4f546a584ca1e92241c77f114d0ace0928c888473050c265823910fa21746828875110a0acc5fa88768567050c26584c90c1614e41598a6d00822892159c5450d4908e611c84830ee20aca241c771028612c424187c30ece1aa43c18ca711620b3457a88ae8f071e0c4ef8477100315044b047718286132c264860b0a7229b45bb86a58c1611cc20285db17ca305a241c14309962da445a84b109063752315c4730ee1120e305853914da120a11cc143099621c443184b1194e21820f3c1af03ce078c11c81c889e3062451186a50f29056e0ad8e66890718ac42142ef89f63a2a0b6c3c10905056e0e382ef02b621740b68143096221ec44088771a0a37644e98a59045e20ba0b6c87710ea21ec68281430962376452c882f02da2214180893b09e105b626d84dd0c0a2b2c650415b85de05b40ad451b949625a210fc91d11f105b60a1821f096205b2208c9630d8e1bbc489416d82da3b3c206826d156e0d5473a416d82da38fc55a841117122132208c22f082105b6767816d134e11e4208c40d0c562f6210fc143043e2f24258851b08220a9c2a28ae48823241413684108a372f6454c8904843f05b410f853917ed087e0a1854509b6137430285e90962087c1ea800d05ea1ba401186b918e218c210fc21f06320e3611d833399c616c20b6ce3110cd056e17788610666050c45384b10f861d9c3548f03054e3834425816d02b62c3a199c3331146386c5154333913218145638f0313023622177c1ff0a360ccc2658883114a22cc20684b105de237a199c1ff1a9909fe2828c2a83ff146c0ff84cb096209fc44f88ad10fa3744469427f8a3607fc26584c9099a12c413f88771a0a3284442887504461ffc3c587c9136221cc1aa8e5d135e240437c86fb04d209ac4b18767100217c456f83050c4623943708619071a0cdc19949b184ee26c444085770bda2d8c3b349b1981a26c2208c40d0cf21b1c36487651cba2eda13fc51b03fe132c26484cd0962099c2758ae717d2202c45a87970fa6264417d82cb092e12643e187670eca1a7c32586b30822103c20d8b49056a09fc31d81970c3933564f4884297d3103413386790d8e1b243b28e5d1846371c2ab8bb713620bbc69a49b18c16151420289b0976f1f0c44b43ab84ba0eaa573c267100e1e4c45382cb13220bec61187c3074a1d943598bb6959716441ea823b0a722dac2e5c5b7159616c20ffc1ff0b9621f21eac6050b2217f20ffc1ff0a3505b623c803d0a960f54273817702da2b9a424c41b04f51d7e3af884896f700343a14a9b85522b6254cc40d0c5526062a28479155907fe5f48a9904ee07fc70549059b5626421d5c5470b6107fe13b8905019a0eac1548a9b04ee03340ff8b0e920b12c43028539155a26046dc82cd04ce103439f8b7b156e1a6c1aa89e91209260629c85d511323c0c5b582a91b1119262098359156d146e0a182770a36165c66a451b8286220c45288b31b3e234413b851b11be0bec697451b91b60b2c20682670e7e2644245869b13d2210436386f909d61fac41185e91bc6225472e86c70df20d5422181630c92245c49e89810a6608cc28d4de3880a11d46814d9f8286353646488a516f6220a241c0150905350e16e8de48c73161c31c4d178bd2345a198c265066134fe27580009667165c5994c9b853a03940718c9a89072c7c2414135963e04d21fac08d07e92e8e0458ba296ff00b45bf490186b62402001c277000534ce02e8e629a3b10ac7164d1588323532667c4531b3d0e562638efc865b0e5419649cd8856273210fc5f9199d013610f804c99ef0fc419e4c7f8112022c1944c79896e060c27a41c18af607042984c758af22392617c583038a14c25eac4b515bd2d8e645864a91ff341c458883f19f229223c1c8991446)) (q (ReplayFast.packedGroup 6 0x16b446147e5891e1f9427a81890f0a2a7c41d48498062271474347e594ba20aa2e8c0310a3a043c23282a70a72176228ece990166147412287e501660c044cf8869108a36b443581bf0bde259c514451d81661f9401884650a3a1744433451d8166123c42484b112d21d9c27d8e8313d61472424c03108ca20ce075844c8d6f352424445d184ca0b741808b6d13961b1c42485e28a431b9c1fb40b3821e151c0188d510166229c4658e3d12c22ec42308040816700c408785471aa202cc23089a703ca12c44b482450ed61c5c1808521091e1ada290c83310c208fe16e80f883cb1124226835f0a4102ce018810f0a8e35440208bb1048a0794059876b0eda1c5c31685d1096208fc12245d1998a122c41085cf0ba20c0427c832707ca09344de40b381660912410c449089a0dcc31741e5821e00c42a38d5100822ec40f28245913a1e7c3ed88131072219c18082651a85079608780310a8e35440208bb101661dac3b687170c5a079466284b1047f1adc180848f1066218416e8aae83cb2c3424580410ba20c04193824d03ca072411f8245057d1ade27a85d1831227ac41640b3860235ac05985ee821f1adc0878b8b0d6e043c0a184b11b4a1d9c35485d110410ebe1c18381075e102a2e8c10f0d6e17440a184b11b4a1db431689d90ece1aa427d8b151a8235146238c0493b3230c6eb8853197e20ea410cc97110117462e8861116d5174635b810f0ba22e2a0e8c2a703a1174601884651042043c35b8143096236943b386a91cfa1dac38b85d11bb627642478a6693b3227c71381f68d6f00c435b8461134e27643088c4893bf389c419886117ae21d24ecc54b1aa11ade08789d900821f3435b49d98c222a6a4e9c7170e751f362a082a503cd1dce1808a0110cd1bce500886082972834131410f8062043c23284611a8e1dcc3e686fd138a12c44b487670ed21dac27d87390e2e35046a38cf50faa1bcc0c4889f11423a240a546f399ea123c37949c580623bb466247cd9b1e339c3e647e5913e22844258e3510c11f3665988670602099450847738c222b641528ce70ceb231c4628cd910cd14864a58c88821f184401885d30a7e15046a38773096239443b387690eda13ec39c862d1a820c0467386850faa148408781891b5219d23b9c0310ba614fc224844d06e61224093802e8e7723143c28b3109ed1c6e1808d551471052e27b89d915bd03660a580d88de7299c711888e8c5f252c244452588920dcc240403b847a0792018c5bf02b600c401d8399006233aa01dc031113236ac45a88af115a22ac3e9880b0f2e00ec18087810ece1d9437886a909f6015c50e85e31012157c2b082c90c7627c4292884d037e06dc4db861d168e0cac20e4525835e33f223dc605158d10464858744850f09c430e41e3938a234a018c5bf02b600ec20880310b2e14e43b98e590c0a2fdc3e58625158e0d9451281e30766003414343b389ba291a143c40d0c0a14e43a2874b0e621c6407087d11cd606fc25889250bfe15bc17982a10d4e258c31781590aae31820f1c1b10a4a09844e984010b7100c620885bf02b600ec0f180310a7e150451586fd08f61bf41468289015e030c16482e70bc22564258828717ce231a143c40d091e290c37686f3087a1ce452487d483c700ec0d78287113e228c4508add109615c438d40318b7e056c01d803103c60ecc23dc2a7050a01746438c5112160f6c1c843b38b7e056c14682891826176406182e708f625641a187cd0a560ecc5f141e3824e33f41528ad905ce256426d84dd0bee00341638237047e077a018c02d00621bf415281e2850f00ec20881af050e1bf600787450e32354c3984287836216fc0ad812712b234ec25884dd05920a1c05680db01e62d7411786fd122e2d9c2f1471f80b601642b644118b7e056c01d87e508221c7c39d8127050a08442b581b1190e0b9c64e8d8d15d11cee3a3873b0e9612d43a987d1881a123c52c428592b2049c3e88d3b050a02b24e9c2e900be047c69d471f882200ec3f285390b7e056c38f805d0bb211ec4ef8343080206bc5f187cd12b200ca38fc2e918260a2c0d880d51a75104601d87e50a7216fc0ad89130ad2104444f889d114e22844d0876709f61c7c29581af045e3a144438355136d1c7e1d483b51d5910463f285bf02b600ec48985690a720a9c206871f11a6232c24784110e3a274c29581af045e216c6da889693a70ea41da8c510e8d1c7e01d82a7045e274c4618b730e3d274e2068a371c32274c4d04a37881a0c044d0893b0eca2cec2084a3588020dfa4efcc1311ff15a41a18abc8fcb00ec30889df11fe28dc4e287e5113a228c450884b096a156412b8a4c938b237446c885b1a6a2ccc38dcd230e36295a3f2c61113be23fc3f28301138923fe1528a348fcb10344ef8611096a25a43b386fb09f623fc51a82a5146e29243f28d23105528d65be85d493bf18441538b1d1a8e277c515c89f1456228a4efcd8f13be230c38fc88d06021c7a4efc40d1b1e28d424789d388221d924e2c8cb196620e44e28d1692270a9c065c2e918260a2c0d880cb00bd1dc66ae852a8733396430287cb135e18c201dc03b0ee2218a01dc39918fa16fc0ad803b0ade244c4338b731196274c4638e590c0a24943e584dd16f1244e2df815b00760e6448989df133e26c24efc571133e) (ReplayFast.packedGroup 6 0xe543dc83770ae21534780883a8adb01042a087cd03c21414166819f12661a844e587390d7a19d455787d48993132423883ff018a01e22adcb170585143e6908a3d0729132603e856f0492319c11e8243099201e227fc4b109ae308c69044c993ce17fc26b84b106860104264854103c21f34690819f0a0a24cc27f89cb107e231c35e89f28a0b343443444ff92663084351855913a513261a185ff09ae12c41d543ff8ba6147c21843ab9a420e541afc2cd06bd0e5666b88ce86bf0ddc2ac835f1076214c461825703121b021afc3771c3a33a439b8acf0ebd0d0e29f893e86630d540df80e113ea2862184c04d0b650bc62ad855484c70c6c131429180fa098a142c94514cd09fe4588d07087d098e30b82c6848b22d443889731085057e093815f1215090602d8b0a82bf16a454241438aa2156c2f74113921612046948033005a31dc1bf40ab815600c4303811308e62d92089c0310156132c0a18c250c0e0e540af82450f9614e408984771559057e05580310996050c6128317062a181c2fd839504c601043e6824102bd098e153892e848b00c405584cb0286309430385fb072a091423b824102270c5c18a82f30ffa1e0c31881130fe909162658c250c0e17ec2e9854103fe09061ee82138912049c03d41ff862e0c5417987fd001a318c707875d001d068e1e9851881b3369c44740bb8c16151c0d140b587b20dea055c031016a131c22e844d191a036405d81ff06be269c05586fc83ff00c426381431d26323206cc45d0de902ee01880b5098e11744d684c708ba35e429240b5806216fc0ff8031016a11cc05d8545126902ee05d824101b202d401882450e3e098c174856d0f7e084c0384263806202d4120853f08e6127c1ff834305220dec18d808106c5091629f86fd045e18ac093828505ce06c42d687708483036405d80b5006208bc31586fd024e084414240d9817600c459180b481af27ac43640bb81ae0bcc01880d9048a35dc67f848b0ece356414886a9063602ec12082630bc20b2403886fc84c7327c2ac8d150f4e1f8c40d86a4848b234c46e88710eba216a078c1bf1421036601880b501ae03c46bb848b05220c6c079824100f2049c03880d90159044e16e833081e311cc01e82a902260c6c04080f08473003472a40f188e6152c01e81a30552305c2878c2a81af035c078807d01e601e409380ad01b216b20bdc8691c8e2332078c0b50062035c078827f099216d403d40f18a7e11cc26681250b6a03c40bd85d30a1a1caa06bc031016a035c12280810dfa049c2d68211058e0bc402d8161072208e2122c2630612132412243098ffa3334631800d1c1e38dc0074263899a091206bc53f006211cc01e81a30552098c03e8c2b0a0a16d407a80d684c7072413140b5806216fc05a81fe849707a41254239857a121a05dc89f120a218205ac0310472182c29c80bb099213341d584ff02be1e242fa80b5047609044ee85b10ad60c222fac5f5023e03544f28d3300be100c4cb89dc8beb0b0416382e9046e277227fc0310bea08e21d5c0310176133426482390a72182c0d180410f9a09fc12e89dd0756047c27f85b9859216b227fc239006202ec3058539034601043e684cd099209fc4f0825d0c1614e40d185b909fe3122415c90b00f1057e3188b7b1d8e318c3fa815f1c1d1e2629c860b055617522fac5390c161e221d5c25d0a72279402f83ab035a319c0f0427f8c623b1c66685f50fe908e601885bf04fe07fe0ff82388e8f2a7c415427f817612c413f80411a622a3c6c78e510ece1bec27d87470f9a33d4745840d1b7e2a2c7114747951e34c43a388fb193e17745278af51cad23ee62a8e5084ff00c405d84cd096211dc0598043151e394467a88fb0d0a0a9c13f48fb8ece13ec6858cd902562152424cce10aa11efe0d88e128e8f23ec72640bb8062212424f80bb0f7e0c6c0408a8505e61d1a47dc76709f6360a3dfc5b50f7d1d1e3a287430e621d6c69c87469093242c3dfc7450e861cc43ad87470e370d5438d46b780420c8a148c1250e5502ee05d803081bf06c414740bb824a01fc654829081670aa45874031806202cc26b8143017611846be844d06be31ac30283e119020c542da8e86817700c405984d7017618146bd80df0ba50f863ee8910817702ec01880b309ae050c6628c8707c207d437e88490a3b2c3403843e189ae0c54122c5b50df902ee01880b309ae050c2a08d511042010478980bb0102072413185cf1da20f741f086b68177135c05d831515b617fc633823d14a9079e6cd889e821f1e9c3f1881b11f502ce05981430962043c018824503ce14e40e881c70a3a1ede51088848a3b071c58a89690ece1aa43b587170ba2123c28e8eba8ba329ac43d451d83123b520f3c10f048a00c42a3896105060a94230804103cd091601880b3028612c40878245050634ac0668c8f0f6e211a141c5471aa1091674c824512d21db43168e09091e277a059c10f0166151401884610bb21474153846103ca1efc26a84d9024e00342d682e9050623fa2d6ceb3058902ce059851d0ba216b446988a71196216c44b8843091e062401a8849037e12c427a87130cc61a1c08181d30bc602bc0cf8bfe8b5b174405985ad0a391f962dc85af047a09822d6c849096225a43b3876b09f61c5c2d687e5113e228454f884a8b5b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d3448b88f1166a342a2facdcb0a49173e2c883150c05143e30986930bf50a760c18250847b132c26d850f0946101c65d848b047a00ec26e80190b9e0c442c8825b053a16cc44182cd1815173e11e803b0032132c26d850f0946101c65d81f9094a122c2e7859104b627942d945cf8996137426d84d70962318c318800d16f62de41aa87450d72008c37485c10e9a1d5c4d98c070e2e2fcc2c0858318f2190a14ec4cb09b6164418a829c8a1f143c11e84cb09ba136c26b803b0032173c18888830a462d541a3840719c617d22e7c23d0076006428784d7099615b45aa83470996137426d84d70b9e318c318800d16f632845bc83550e8a1ae437485c10e9e1d543a689171de6301a2e7c4cb09b6101c2fa85cf13c917d62c885b304b6017c2e7c11d00f115b66b48433085a11f4062870b1dba1d02287c4dd0076136c28783110996135c2918b4d18a201e2291c433085a11f406287488a1f135c26584b10a1e2d345aa8c51023e0d1c374805f0e8a1d2c3ad87430d72008c39881f906aa2b4c2e280e50e9a26cc6038bf30b023ba2287c03b0996135c6b48433085a02bc23e80c5072b2aa43a0423d847a122c70284d709b608f426584dd0b9e0b0c00642eb85a621a211ec4d7099615b401d850f16aa173c68e842f08fa0d1c26e84db0c260474006805f0a4e148c11e82eb1b1908f600685fd179a08f411082eb85920bac55383950bc2156449c450f8076135c265850f0a0915b626584d7007614142b68b4d18a2173e3a2800f0e961d6c3a18d0f0e61141646b88db0ab214122b6c03b09ae132c287cd690b8a1d5448b8ef11a15141644a88b311ae232446d873511a113fe0918c8888271204040807d16223b621a6cefb0c050c2606481fe85870c5473c429d9976128c23f81f304b6101c18482c2840f32941c88c8900b632120c3c187064507fe6ad82e7041e0b120c2c59d14ae2eca05bc127148e03cc4858429015902d60a38c2a807700ec26b8457135a00ec26b81ff0c0a115c41085250e3e35e203accd910d100ee01d81ff0c0a181c03a846d0a7e0d1435084db00f6049c2448c77016901d60ff860509fe01d40bd40b1919e2aac429407583fe181430384ff0a0a099403a8b1b016223a45f385590aca158c4578891107a1e141aa80e1040e0a7425984b705fa043c0c289d7016d02c6132881f0fce1eac46388b1112633cc46a883f0312038414e82fd05fe23a42af856101621ab43648b0117821f82058c0e104ca266c0e1834d0cc21be43ca80b105b10d363638b0107da27c216cc0e10e1203845dc81e5922a266a03ac1ff0c0a181c27f850505ba010c16c81e508e223a42ac88af112221541aa81bf1432099438e872513961abc316827b053e01d4057834c83cb23a42ac81e485b3099416e881f0fce1eac46388b119e6215c50c871d13961b1c2f18b0105b209e420a841309262e4a27fc03b03fe181438f80410f9a0ecc37e80f30edd0dde0578bf086bf003401641478326051c65b42078e762a0c3f041e5907a22bc448831d10a900ee27f801f007611c42ec81e5125a37ec0828345040d079601d84ff003e11c42ec82a903fe181438f8ab506be36541ca403b89fe00ec22b81e51bf500ee01d835f88da13fc00f81ff0c0a181c5cd83450d42128c218807f1a12344c47986028077010427f801f03fe18141af850f0c061f7427f81ff003e01041af850f0c060ddc30286070082141401d83dd1546120201dc01f0076319c2c98c890b9e08f468981e112ca10ba287cd091e0a342418c89d50a1e08ec2e781e1035a263465d8d2686bf07fc303860506bd0dde0ff86070c0a01043e6835f8bea15b449c857106be0dda01dc14b18ce00ea287cd090632275463644ff83fe181430384d709b613fc287853f0d411cae06284308a1f1c7c23885050a1e02cc6ca471f88e20a9c47086c18a3e1762287c47101660e5227fc4db09ae12c40ff86050c0e143c2a084ff0d4311b45cd834509460d8c205837a89ff07fc303860509ae17d425884db0d42322c690850509fe156417a883d115e1e14070829c8d43143c342c5f90c2f01043e6450f807e143c236853f1736305c251840a8bf311b44d345f5907e231c45888810b533bfc4f9456d9076214c456887d1dfe1e32264ca971b2110d61528ad88757099414e437790ee211c4398213863a20ba0ffc1ff09b617ec1ee821306ed0e662388c0e86ef07fc26d87cb173107fe1bb83990b2617ec2fe8ed10962137400686310e8a0c641d58471181e1a140ff43ab98c6003400787f501c22a341a1874287330eac1cc84710a722ab21d5cd7b16810e66661859706ee0eac26489af07322894631800d16f22dec07086b90dd206241aa831d1c1e11ec4d88265053a0bcc17f85ff0962111447e8649156e1bec20a8713086a245214ec29d136a334a18ec3310b760c72264c377075613242b6847b191616a42ff84dd0fea2de43188ca105ea24244da8bd28b530c642fc8f048adb0ddc2648cc30b5217fc26e856c8b530c642fc8f068adb318c3fa8b7b0c623284707826d0661132649285fd09ba0c621bbc3ab06ee330c2c883d5047614e42e543ff984621da1d5c49d15de132c61e437780fa13242fd85fd1da20c544ea837708e2303c34283ff156a3474551842c86ef12c4179831504760d0c690856d0756) (ReplayFast.packedGroup 6 0xd1465d84a30362059c6ad4113809e02dc03a83450c82120424284330226017474b4113824a31941c7841100f21cc400781130ae2150c4fc8e0e816f013c03a8345016e10c40a8807b024e03142448c7707b20dec1be8543007d054603a8345016e013c0a884a302be2dfa05bc04f007602dc03d850e816f01d422a846f016d0546242890b023e0f3208ecaa5090902c618b81250421013e01d804f11ae236c058811d091632ec0d885590e92287c539411d80ea0d1401d8c590e9102c601d804f0162220c464886f1a3e01d41a2843300762e5c2378841015e0542058c03b09ae013c45988c911b6284c46b8075068a0c540588d5703ca210421980af11a215642b88edf0cc219142a981e91c8102c601d804f14260c5473c80b0809f01d41a2804f0916047470281e588fe128c65d807503fe0c240b3c42916fd047608e804f091634da08ec04f1976137426d811d062a07cc4f38078823b08e43fe404f809e135c03a8b9708de0d1462c8433015e137426d8079021b2de431889cf0fe9013e03a8345086602bc5cb846f1796121c1c380b1009e21ac76e887e809f013c08e810d10da0b4c440411d85d621f2058c075068a10cc5cb846f1796121c08e80b0809f013c4b5411d8076184c08e40b189ba136c03a800d01620e4208ec075068a0c5408e82430bf904764f3811c82a3220c26b84f111650476216843308de2f2c2ad410b87420e6c27940b180b60d041e6404f9396013c6ef4075847a042c24e848106e6333c11e810b093a12041c3803b00ea225446b88d1116602c40f288da816315c42ac8849162501d611e810b093a12041c380b100ea2cf40a88c5f023a1e9c40d8cad11a9047662f89a90b821d3c3a685a711e215644588a23107d01d6058823d02161274240897100ea182408e83fd16222e0c2c881670a2a11ac17b4075847a042c058849d09020e1c275841907c211ac03a8c5f1036235443585c5088e30843a787571c0a158c4e589bf1b8901d662f80750b821d3c3aa87571c0a272c2d386d7137e327c2af85611dc637121f0c49d17f6347421640b1847a042c24e8481070e0794058888f11262244086c5710ab2315c2e040b1847a042c0f2810d167a02c446687a7103622bc46a883d0b821d543a6891711e210f418cc35501c2281c384895f0b7610542bc853312120b9e17f8914816308f408581e5021a2cf424e8481070e13ac20c831905ce07e42e2874f0eaa1d343ab86450e721b5c48b843d137e18a40588ee307c22bd42f085e3116220fc2af881487c30b841f085dd0e061f1c1d0839d17da22c21f0c2530bbe1b742af88b1107e27c41aa8a071d7214ca058c62903f2205c45688cf1076156436e8af501c204f438183ef0b4602c418f81ab1bce03f218cc23d021607940868b3d12e2047c093849d09d61064727805f08660e4c05785c50eaa1d5c36b89bf0c523b8c18c8af50bc2178c458883f0ac22044381431985be0b843818e1083cb12742408151823a100c1fe8390823b18244b8849d1a06145c2358db6821b042c08688cd0f4e206c457889111aa21ac2e282dd04ca1d3c3aa874d170e272c48b88f1087a02bc5018bfb08d620f44af80e10d6215e438481e4821b04344498cd910bd043611e810b093a25c4093810c80eb01d4467410d88221cc400788ed0eb5042e085803b021a232411e811d1b32007c441845108b201044208151091632ec18c8d70872b06c42b5852a863309b417a89f30d7e1aa4543829b10b206d40d5825f03c105466cc8459090212141b98dc8823b042c01d823d02a2006408e8cbb09460f8208ec481090a14941b98dca821700ec08685050032225446888b306aa23241ca8883021604742528cbb13ca06c42958d1d051a104c35f837913e60c62209c8830d522a1c51183199d3a216208ec23d007612046b48413162201fc18c8da0821700ec08683951dea00ec08683950a0a006411e8481090a148c68e83a916223674217807f07a211f408e8193190a017c4f285b304be042a08ec03b021a08f4242811d0e910e56086803b047a0e542458d7f0c821d221cac10d007608f46948522821b08f4086839502f6109a228c6131ac5109e1ca848b1c12043601d8395021a128c65d823d02a200641f0c93700e23a1a0a8c03b0c262acc1f085ff18de249c6c083dd08a21164317410d82a208f4086839502f7128c65d84a50916178c0d882c902df29cc60a4151872a3894086c395094632ec252803b02a2109c215817b05d234cc0ff8d5b05160c5c0b781ab0326010c086417b872a00ec2518cbb091608f40bd8019126e3024038c12702be23cc24483d10b66083410b807082f710642b682f3062a0c5c0bd456d8076184c2b6415180760e542518cbb094a122c11e85f5003219d41798693126e054429546938076006411e89370a5633440d6820f00e21e3a33ac03b003208f42da8c0905d234cc15f80cf03e6083c1068041189e29c22fac03b047a1064309856d05e60c5418b817b0c822acc03d8c6e82f71a4c2e280290e9e1d543a687591396245c478862d0cea342c70f817b05ba334c1328a010472071413d8aaf0266060c04c83bd169d15b611e85fe872b08f4240848506e617d41ca856d047a12045888d091b4115b601d856d072b08f4694823d121600ec6b48433015e0e52349c5c50eaa)) (q (ReplayFast.packedGroup 6 0x245c36e8d4b0f8e167c2ce8a690926125410183bf0c6d050644085c1005e171c3a7410b881a238a026c4b70c4623943678cf70e4213b46dd848c801300bc05584dd09b601340068b7909ae18c401784b1142639ac0178ec718c6003401986e90d72008c206802d0b8a12b43a787550e9a1d5c4b18917087a1c5c0ac8e5d175e2ea42798c79066a07c40858b7b06b60f941bf8019001e002419e81c10d9502de206890313d61714256874f0e9a1d5c4d98963087a1c5c56881590bc62ea427980bd07360b7c59040a390f61f243ff887d1bb217143a78757016e258c38b835b06aa056463c84f30c46042c2904075913221d416682f50b8a09b440c874f0e9a1d6435988f1087a18b45a482b5056e1fb40cc8b9102a5013601780ab09ae00bc0268ecf09ae00bc026815b096201d42e0874f0e9a1d5c05b843d0e2e071c5ae8daf01462314089cbc710fd028e1ac835b12c6264c015840d04461b1c0518113091e05642f1810b091e124463c8c30822721ec73d8c2304e6202424b850680eb1e4c40387cf113a228444f88750b8a013e166874f0e9a26cc359843d15a2308c2b0855f13e2013c363843f04ea09cc09a404f8cd616ec20a83ed03da0572026c04f00ea00640178113119222944cf804d10dd044e0178075009e006426b81131b5627ac0268862822701d402780190226013602680788227171401784b100ea165c089840d009e0d94111874f0e9a1d5c4b1843d0e2e264c5d78b5d0cde36bc0a0848f02b213cc27a810b07820fdc0aa86e28283103446188c510ce0d6447486c7100a15842af826b04d223da089c793100e1f3c44e88a1113e218416e85c50bc21d3c3a68759136615842af89cb087a18b456886210c7e27c432a869902261cfc21f826b04d204d61ac8614822716ec20a83ed04f209ec0d080bf031208a2027c4d7044612c4089804f0f5e1fac46488b311a222542478e5d0df61c4c2f18c7905be04d2027c02f09ae088c258804f0f2e1f4c45588891b5617043ab87170bc613d416f81830269013e089802f00ea135c2cb84b10b8a1d3c3a6875712c610f438b8e5f009e2ebc24781590bbe13cc521810b06ce15840b64113805e135c25888a50f26201c44c88a1113e221c1aa85c50eaa1d3448b88f1087a301c29989ed17d6160408940b78e9a10f45d78ece809b164418a812713ce0b0411b82e9080216cc02683ad18a101d603a80b1805e02aa03ac02f19e2135c017807519d5020e6d586dc80eb020c13b802f044612c403a88a10b821f8c40d88c5119a1034058407589ae020c13b802f044612c403a88a3103e1f9c4638d07119e1704058c7550e9a1d5c48b843d0e2e24f42208baf13da12441ac85c10eae1c5c3a6843d1492039407188e50ca21b3405e898b02160cf203ac4d700ea00bc25885c10e9a10f43ab87171b5e1d3c4b189930eaa245c39c8083044602c42e0874d087a2ebc20684410e9e258c4c98755122e02dc1b285c10eae1c5c3a6843d0eaa1ce42068277118636fc248814107d615d43b185a110a609340d78543054631a20a0c40d0b821d3421e844101c60394524866f175e239432386510da202f41ae81f1131502c6206866f175e110402780e5016e12444478b4506a202c42ae8b3e80eb00bc258889f0ae2254c1ad83590b82201c3c987550e9a245c478843d11f201d44038793022710542dd82e7193504362e38880816f24f41ac821e81630fcc1a88a2d053a13da041cd75010621b42e2874f04ca135c0178d070d8d020e01784d7096217043aa874d0eae245c21e87171b5e020c430878715e221a44318a69180e14c41ad8c3a810717043a78cd909ae22bc01788a104ca020a03ac91d088101c6126824a809f230c44e888d1cba22aa01dc89d148622aa017c075009e00bc265860907cd00be0868071016e129465d84a3022610ac0bd807500760ba46ad81ff01620a2c0d5812703260abc016802f0f75044e05b8cbb094a01c401d804f003227940b340b780ea0d1403880751c0204342428481009e31642198b85015e05042c8858f016e044c74b4141821a0d340388075170a31640868485090200ec0278019024a01ec03c836306be28d474b407180ea0d140388151021a00ec03a804f003205042528cbb094627942958215182a07942c783fb0b65079627f8a3e82e707942444071821a00ec0278075003224dc692852b1976128c10781ad043601c415f82f30f1d05be18b860282a305042458e09009e04342e7414182a20436086834500e904360a0804f00ea14ec0b78c59019232ec086816682df050426d84dd001a05bc24582c31c1105be02780750a7616440b78433018e05cc4f283910a5601742008b2d036505be0938c51062a0b041208390828301d41a2814109ba136c02780750076282c03c803306be00641bf8401072a017a0b3c1b10a55050603a834509ba136c258804f00ea00ec03c8a1316f200cc1af853b06fe0f9420083910b8a1d5c38b84f30916121c1e6814108650436026821c816f00ec092810d0621013e03a81cf00ea0d140b380b7009e007c50582391976128c0d8852b009a05ba11cc48502523b620b3c075068a059a0f2c3d91911059e0b3848b016e34da0b3c04f02a3349403a41298fba05c4301411380b601dc09440b7809e00ec05b864102a2044c3a4415180ea) (ReplayFast.packedGroup 6 0x49400484cb023904d605b80b1924e0f746c089510912117c4a5404d8a620d641ad840d0c8a1b1c5ab86910dbe3aba00fc009099602c4026802f026a007c45288d71166220c206826d0c961ad466588db0b2218041798166809b35944dd401f805e002426580b1026a007c0a8804d02a613ac05185910c0208ec2d885b70aae10141ff85c1081a1d3c3aa874d0d8e245c21e826d10e60d540aa818082a721f44678591071a18020a8c135005e00242758597014505062ac80090996191436e86eb0f8d04d600484cb01620c542ff40b18012182405888d711b6156473080090162182446d813511ad043600484cb090a05cc2848448816302c40048609021a05040a987a7103605420a0c96b11020bd4359814082a715642f2896b0012169c7028387091637aa0a0c0090996064c440410d8162002403e84cb062a16d456d856f01de0d2c0868953119904360048609099601f405883150b6a03bc1a58adb0ade04d44a988ce81df002426580ef12a102c600486090162235c46d85591cc202c446b80090c1204d446d40b1805e002430484eb0282028e05180b10bca10342e0874f12c6264c086881b11aa0546656887e821b17043a6843d0eaa245c39c874f021a2c4c2ac85710b3a24f41fa41418012132c18a85b500f104d600484cb0dba122c41540b18f26228444f88a30ab2170c476857100a71d5457b891708760fd2004c0b10011013e3648442807715ac2d94009801200ec029812300a6013c004802f00f6242c64381f512b21472091cb051ac1043e2e888c280a700ec004804f016e014c087820712f1043e004803b009e02dc64481230065042e0ba817102e6254205bc00d1d0d014e01d800902be3a1a01dc02f0076229400488c91166014c37c88d102da235c38e871110461fac3d7848f101230bc0bd4053805e22942478963148627ac2f18991015e21bc1648883051e06c44ac8748807700bc01d8d931d9e014c0264083835e14aa029c10b0106123c4c887c8809b21d417a8140807700bc02681510032013c2f4803b0f2e202c3e98899115636ac45788ad0b8a1d3c3a687570eb2015c47887170c5a178c40485df05920b7c2ab855f0c76012c4f8865b0e1a014c31883bd0b1e02dc32184c505fa071448180e7054102de0c189fd0efa13e2029c125062e0b0201dc02f009a05440ad840d0bd217143a7874d0eae258c21e871700a600ec247815902a63a9404188cd02da103425680af0b8a1d3c4b189930eb218b43a688f10eaa245c4f5886b016e0bf40e28c2905420a6c07080e304de02f429981350c9d02de47286470c461b34399858d14d22b845ab861d01c6257c14f833d037e0e4c42a81af1ab5020e2e287570e2e123c752840d095a1d3421e81530e9e258c0ac89930eb218b42f1880913d6177c16f855f016e18ec025861b0966194c37088e5065a0bf4041810e807717143a78963001206ac10181f1001200bc01d85e3015e0b2414781b112b201ea101c04f0efd056e004815b0b1e180c017889f02b60ef445085c50eaa245c61787570e2e22743e788070f260024179881902f607c6245890b00f505ee2f185df18f20b7c61b415b805e013c1d98ec682a3228c40f87e70f56231c45888d5119e38542e080b714821d3c3aa874d096612dc138826f12c6245c4788d4b1012177c16f8b6f0abe18ec0e282fd0b060702087c7590c5a1d3c32280570aaa02f411289fa8107290411582711d560c9a026c02f009a020c457404d805e17043ac862d0eae1c5c3a6843d11e21d5448b87390e9e258c2cb861302a205ec0ad8993009a206c4628e431be205b463c81f105e630a412a82030af6191c08783391511080e53483f11d9507c600485fe809b17043a7896313261d5448b87390ae229dc476804d06b62f9c0f2c3f50b3905460a8889c839b083c0fa41c7835e0a8c14441c18a6e0a6c1ac8b5682db0d6c0b6404d8b821d5439c8571164a10343a6843d122e24f453488f911da1d3c4b18993038a24740268b5c83572c2443340538056009c02987d282db12cc5d7415b8056009c0e687d2809f00bc055804f005e2294464848f0012056c18a8d5e82b717fc30185910c25028e3cb880b10ee32b4458404f8b82028c0b68009003e1644017804f1d9e2b6c11d82f30282088c0e3815b0e9e1acc0c9c26d02cf0b34663415b8eae1c5c3a688f10e9e191443d878b0f921ffc6ec887f1012177c02b85570abe15842d986210c7e27c41f2865d0d2a13e427981830312190c07385810792362c15041418f26201c43a88a1059a1714136874f0e9a20642f086b311e2157c2b08bbf056d028e017816d0012013c2288ece80eb0bd443d404f801200bc21b804f02b60c540b38cf0809f00bc0b6804f00ea042c24789910b2e10dc111878b0f921ffc05184b3096e191c2e2874f12c60564247840d03262f6c363410b821621ea03ac02f02da10dc02781410b821d3c2068d93188e1b1c136887a809f10dc3c988070f9e227444f887505ea17141668bab009e01d20b6c009062a059c0b641938b8a1d5c38b874f12c602dc52084b3096e09c413788e50c32178c404833905be1b920b6c00902d905ee46188cf188e23320b6c3151991059e2c8860282bb296c0aac2950a65054e25b8c3282a3228444f88070f26228c2e085590ae21d3c3aa86450e72))) (q (q (ReplayFast.packedGroup 6 0x33340198b79001a1ba401686b9004632040a3826505ce013405787f5055211dc088414785863334006801b001e383c180812b19ca17ba019c2c3001a006c0078ccd18c615dc666814716f613ac14a80b50c62006c0068033005a10343a9846d0a7e0eba14ac0b50c6212d40a385ed0ece1bec5bd84eb016a18c400d800d006600b429f83af08f229243fa4147816a18c4006801b001e318c1618239199902d600687b50539006e006801b0f6a0c2200dc00d006600b405a8b7b052a2de42a28631026a0a742368cc30702333437f8147003600340168c8108561eec10e87f4861302d45bd8545001a00cc016829519021184055844b155a139205dc2c3199902d6006802d053a1ed418487f508e20c6438c80bb01690c6614e83090fea11c400687b50c62318c1aa82c3199a0c040df837914321c2c39286af166a1ff4470834712250c260068c63053a1ed43188309063a383a184c5470586333414e800d0dd21ae4011821d16f2182c23485db054a1ff417bc265009902d615480b485d70994198429588e60a52173c30104ca0502161c009157d0a760558abe852b15145ef42938bae17642a3861084ff10c41da8aba84f324742994275891e229a139c0091115098622b82a7022a033c608420f90ee083c354876713b5092e0a48190848b203c004882684832aec2188347095508f612b83f3006a062427c87130e2a1a1c36a873914c20dc42968374847315dc61a42378a3e2bba114c46917f5089602c84aa843f1aa441c8a2310f5087625a89a10ece1aa437d8aeb0109086e3b3876b0eda1bc438b862d0eee20242ef84f509f23a94193839f125212e425d89f10fae2094427421996d200240f8421586022e52107c7ed1ace0a82103c7a91151080e75f88ca83e3048c44d41e5810209820e0c54712c1064e097836100fe328a0bdc26502f506361088c73058105d66458193096224b406d8e0909162aec057818302ea260c0c6419388ae064c0578e25085d06ae5c788708327322c0c189690ece1a7c0c6cc8b0991060e35d89550d7e1aa44b48b431961034e0698ca282f70b2c5af818c82eb322c658416f965e2f5a097c457025d034e03f817706c22d82053c43101a6029c097c12f125905b6238872a82b313ec37d86a9063105560d8805e82a30e041c283d308160ec45cd414185ba2ef209fc177026b138c00484e6814b00240524123881a22a208ec3d707c61462068c09d027223da005c0d1023a002c14785270f39002e08e80d100b2002a08ec419138604d408e8123108504d62368129868a1e72091c0f711a6225c02087cd063a216a08ecb1b0086045606882a708e232e408a410d84c208dc11d82be8217229c45a89c30d822f42077c0ab118102de12288430d521afc55740b1815621e2051c00910f101361808085005f1aa4344401f82ae2f72004c02f0156002200cc447027d0026077801f003200243e588da8013007c077807f0012132c02689bb016217ea026c02f00322294459840d11ae156446885710146220c136804c8147006401788a511ae22cc46880a304de09c4017801911ae229415888b311a2208c3f587af016d03be085810d0032235c004860911b6007c03f84cb0246049c077834b11a2050438e8a76821700643d78823005e229446b80090c12236c45988d1014609b413782710fd602de57a815b10120b7c4f8868f0c2a0d642b8855914ee1c7427d86450e6e154c4958de8814715c42068559009b192c3948128803f006400f800909960c4402680a3021626ea051c019003e0c4402689af110609b401788a51166103432586b50012132c17a8166809b006446b80090c12236c2ac8e610032002400f83110c12236c08e88d68033002426580b7003201340518b050bf5028e00c8009099602dc026802f09d63b94051404d803202dc00f80090996294a00cc0b7003e002426589af003226ec09a85fa8033013405b801f135e057400c88d5088e233446a802f114222bc40d87e30f4e04fe2e28755122e05643a7404d803e00bc05b804d001226bc27585e902aa0ef400c88a30b8a1d3c3aa874d122e23c421e815080330024265801907fa163c2d785b70432058428b8481090a04fc2d54151903e1f9c3d588b11a0e233c363816f16ae0d640b68a5b0e1a039414986230b0605420aac02f18c618c4763800d081a1ba435c80230b8a29043a78755122e05540b7c80902be17842ef82df092e18ea0afc55f0ac218ea0a8c40d16ae07041ac829514b504a600484cb138d013601789af009a26bc0af404d8b2e013205bc151003e05bc08680090c12132c0948123016d05be0a8810d024a049c01980ee82bb00343a2415182a200242758609005e028a0a8c151119a00bc45088af0012182446a85c10eaa245c3a7881b0fc61e9c223815982b2056e2b18c3882b32024206863b148205565ab835902b90546004860902a222b445885c102821d3a0a8c0090c1200bc2758151077a0564206815502b505b60b6827e82b701fc00f815a82db3254261415f8dba122c0adcae900f505663c9889f114615642b888ed0b821d5439c81e482ab122c24f8161095a02bc36e85e305ba0fe4436415387ea2aaa0a8c0090c1200bc00f84cb0b2605bc026c2b11d8e18c40068c63001e1ae401187450b8215c43a7875512a6111c48b804c823b) (ReplayFast.packedGroup 6 0x2448c80a304e60cc42b7895f06721c8c36480ec8673265458943178af631d20b5c6011a1205aa139c5fd0bf60c541b1404d88ba00244548009117211cc004888b06aa11742f48469043211dc00482730e021abc02680a308ee00241f5404d8bd21174234821908e611dc004804d0e461b2445488b911160d54139c207088503b66de88b0809b013418b8315001e181c1b185fb0b1e0f5c179847308ee11a422e82731162233c451883f11260c740768857086a342a139c47308ba013418a860706c617ec2b7800904e60ce44444273809a0c5430383630bf600242b78273079a257c46643cd962622e219cc8b912be22a2026c45d08e611dc303833907ce0f342ff84b10012013445e820711762a34445427388e609ca1f3c33908ba11a423b83e6817320dc05c889a87cf17a410c800907ce16f435780a307d7288c41b43e784da028a1e6c6071cb20d8c2ff433988ba0ce212cc58f032306442ff4021804209621e0c3050d6d00363028e5906fe00321cfc00911750e6e2b08adf0f02294451c4381824e02b2175c60915860d8c2fd425984b20c9a141c4d909aa003a11ec5b1160e165211cc0cd0145084e13786c6841f12fc406415989e613d41cf8a0880cf278c2c48066829716244a740b184ca0b9457c85e2814702c40ac887d041e2204051814b042611b43ba83450a7e2f940a8421390f6211c0df887301ea08f4417848b006a0c740c48a6110ee1a2c5138aba8297083c4408159108e028c43e81bf08d2052c43980f5105e00d453086831262348c43f40a390fa0564423820f110221740518e371109083e0ac884710fa14e4107860519862ab45a0821310e611c443b885d05d620ba107c159108e08e442e82130c1621ec10a88850a7221f40df828308da1dd41a28be5054e0e04107887f06960f9c4db428382b2211c11c885d0426182c43d8215110a21f40df80f5041e0f9c6a242138a7221f40ac884716820d0c43b887301ea084a11cc87d02b2211c0df88850f161ffc3e48215005d05662a0823910ee115c0ac8881155a05d4442415982b20a9442e8e07055220bc43e80a3110a08542bb80f90bdd08e60ac82a510ba0aa4417878b0ffe1f2417b83c082b3150456c898910ee0564302860b110a0a0c43d41598a82262443b8ad90eea21cc43e878b0ffe220411c887b0c0e0f34442882f0aee1b4c0ac876684731dd40518437110208e443e4283879a087441741c1896a1d9c1cd417588ae0a0c0e0854712de05d21f3c725122e1abc3b482a1168625a211cc4eb04710f8e23885d8879b21e4154878b0ffe1f2400480ab079e2214238885d05260f3411443cf8e3e02aa115c3cf0456190a1f0c4971b9e1c821eec809006627c411386810bdd0f4e25d802109e90f060518884876711ac062842e80f701ec05541498bd20522068c01501a10a4610e88c0819304841484077819201da090c12100ed031606280768187030c03b4127824e01da054c0a900ed025e04b807682fb05f4289400d852a260400643118aee22e2130c275119508e6442887310f608e443b416d878214d20b4c40d0129037e21580df19750456275831119f1035e1d980d70a3e11c4467871f10da22f41e98009196a237440f87e70f56184401785db037e0aa442b40d788e210b4245871f01ad03d606782a70086045407a8347180236c4146411184c229ba07ac111054e11c453c816902da336c07a402f805e2cd21ecc31111b90f4e18888dd103e1f9c3d58bfb079b02bc1734261854e119460e82610a1a29e21dec68905ba1c9a1dbc9eb05ce122c5d043b3815622f211bc0ab0bb200242eb823712f90d0665d842d085e2d541a08c64875f002444b80ab0e3e010400480ab0e3e210c20c88d30f9a216c0f1831d0a72270c2ec43a191862dc4465439b8f322fca1cac4570381092e46c824b11b90e4e3088b4087230c04438438f8c2229121c6c8cb164e216a125c8970e6a234a0c8c317001d04765b58836805b0c04016405b80b604741eb824a82d7016c0b5840880b7102402d819086ff137c649435f8a8235443e682a506bd0df61aa8bfd13d90cc62dd888b109e20dc19888b882df389c4534149842a21dc455883510c605bc4b440ad815a01da02dc40900b60524648419b8d8e066c299437b90c6219425a800910e10dd60048864847b21ec4178847047a21ca1b1c4d106c50da62ff85fd0fba0d9e1f1813486c7134c007404f809e19e2080c46912690306080810301320302088c471054e033c088410b8916042a1afcad7008105c616282bf02e20c6a1aeca7711750d6e055889a86b30da4212435191962a4446e434d90be3974431430d894a02aa063c0c700ed09f6132827c80f71c7c4a5817280f3162c18685ee80ef01dc03d8079001d0cf61ce8aaa86730024454431990fa288c41d4311801222f2184c009117d0b0e2338b96853b25fc595424b849614420a7c3b5029e12aa14ac4e109be003a0aec0270052266a0a5c53f0eea0d141a18be5070a142c5cd41478b360ca205dc3b7085902d6469804d801222e2019c4970047157c2ef401b837e1d5448b8530801f02ec0ae800f0e9a2554180878118c5003e00685c1062100361618ccd0602003400d800f0046383c6318577005b17bc62587668047008c3fe801b001a00b415285410295008e05a86310586)) (q (ReplayFast.packedGroup 6 0x99c13d829710b606843f785e302760492002c11103960a5c00b809b0d660b4c1338c210bc608241d286210ce204c408d8005032e0be2088c9cb05a60b442f1406d822234fc036411185a6178c4e581cb05a2308416985e3074a0a5c104801701361acc13386210ce20442098c2970d6634040cb811a824b0a5c00b8c2105a6178c1d28209013627c4003826704ee1b1c0668b4703f9044608d8005032e044415a411b852e308410482d30bc60e9404d8017176901b614b8c2104120b4c2f183a5002e026c4e5826704f60b440368b1882230aec187811a813f067c558400796320b4c2f18c21074a001c275809b1396099c499894704f60b44104806d88361c0a003c0090002026c4e582d304ce30842f183a5091631ec45f879b116e2c041cf815f0ac2194c33e89f1126609ec45c86c7000702bc20c806d013e0cd41a2842f017e222c07b85c508fa1d5421b86d7082e001c36181a6800304440048001000613a401888b513960b4c133812508d211c446585a910850496453826108ee3352088c4e90002000c460804d116e31ec22b8471115201662d48836800700044e582d304ce000c2e98c210bc609ec24580af085e02ac45d8c7b0ab2013430588dc800700044e582d304ce15040058059009a09ec2f1837718f50006001859713d61acc17d8d11026223a41d282671692026c4e582d3128e09ec31f872d0ace000420c841b015634b445c400191d2099c35982fb169227ac1d2809b1a2204c44e589470c7e24cc680867f032e069c0e5804b0e0a27ac35982fb1a2204c447483a5000213ac24d400391d227ac1d286b305f6344409882671692026c16989cb1a0209ec00a863f0cfe24cc0cb8003034d026e1228111100e026c411808b01120b4c17d89eb064a122c35d8955024a02bc0bd41259576202c4ed88130452203a04dc9cb05a6099c5768111100e0b4c12285e3091610bc21983350b8a04943aa88130dae119c04d41258b8a1d543ab86d70e2e026c58f8455096a202a088c4e913960b4c133827b01bf106c36340a780121f5a052ccbb1cf208444a5892c807700ec02cc009014a0494005403b80120164005830d0156078c4f28cbb0946127458d81ad04be2af41a2804103c207240408247080e00ea02cc00911be170c3a688f10eaa245c3a780090916234c46c87b30fde09142ef85e30ac2157c164805902c232ec46588a7014e0444442826d05ae1b1c0af89f10c36103c33e8cdf03da070c0ce829b03520c1c2c08a3080b3122c00485e3059229f402e805902aa12bc74881b101be14aa0aac9630916002424e88a702aa06c4295828f066a316a0aac48b00123a42053c009014e232a092c541014904462758127024a321c69d40a7801209d44f5408f811e225c69a80a7068a080a053c8df119617043ab89bf11d221c42ef848b04c22e142198d57116a02bc76f8842811f34d431388df11ba17043aa873906ca0e340d7808f01862a9a047c8df119623742e087550e720d941c681af11820294516824d0eae1c5c3a688f1104e1ecc3f78041108607840c481a3036a029c24a8493011e09440b1816505410416062843080f7157c1cd40438a7e2612005c1e3008614fc03d887101de11b41a2877500162f944f28385157a10040aa407b80860fac12584828087216c03d8843112e010c082410b87ae1a2a082c38f11a501ee07780f510e211c40628aa3085d010e021807b07b2229c0888871086e27ac245810b15760414097407b80f603ba053c8cb133a237203dc45700f610c403b80a680f705dc03d8193157501ee0bb834b10b6115c1f589cd050a14e42ec82ab00160d84097824107be01ea142c48b066a225c421803506de1b5c38a81a282ef115c1f588cb112e210c42d8b61089e12c40bb8ca3157610c4245833507de23741f9828516a10fbe22b844f16c205dc6518431068e2aec1f585390bb2234c15587b700160ba406f824087d703bc1c9c39311ba040629c81008727165c0f1438f863a22d219fc05d07721f92153c60b0f21092e5fc89ea83c7236446e81e319b221c20f1c3d9114e092c234880103c5092e1ec88a711960f9c12582a710b60bbc44b88d911ba1564517873709f628c446942a78a820e3a125c3d9114e0a9c1f388971086236446e85591196209c3d982ef10e230fc58085df0926012c367833f10b615041c9824b11690cfe1f98035145e377419f42a791ba23642ac83eb054e189a1f5c3d9114e11c411b88c087cf18441a143d9883203ba1ebc03503120fcc4df86d90e2e040c5a88a91015e286a1a8ccd911750c4618888bc85df363c17783cd00120d421e6cb3311a50d4645c83318ae222ea177cd8f07b1068e1a888968063115c22e803118f5049609285ad090a121c1ed800e824b0494486416b97960632083c363032103b61c8895a80b72644051404d8c0e013437a8edb0bae14fc02d816b12f6041c076416b8c0e016c02686f501ae3a3c76d853f0a8200240b5839f1172336442f8339108905ae457860700b63a3c431804d0dea336406b40ed899e11240d1840880b7013476d853f0c0e1bd407684cf05de05ac3ee805a85df01343038cae81db002445c804d1db61504004884f009a3b6c2a086f501da22bc458854d04ae37a4177873681db013476d853f0012222c1cf804d1db6150429f86070dea) (ReplayFast.packedGroup 6 0xc045a0845d0062226c45b81890103086c030c7811175016641b879b04a2094c4548b410171012602180071172011441b83010aee17bc3b384fb1462213c21a823f10c9011645c8b6b1536213c021800706021e6c0df802f10ca1894537853900c222f2021c04d0086011429c8081059a01244548b4118f6178a024c0450086020402688b700920162040c0a31cb209642fd4049809a011429c8aad0c4a11c4024404f98f627aa022c8b9062e013445b8045106e062402185ff11720bcc45e82ef040e013c427843507562192027ccbf03ba1aea022c8b9009a22dc54d8b6b109e035c4454043917212c4026811d0a720114021829509be16441ea823b0b95011602688b70a722ab445d879b115202044458355059e213c23d8a9b10ca20dc1038265008a23f416e8189009e192438781c30bc20c3c20a831982aa0baa167c8a9037e0c741be883708e207c208ec8b9009a22dc45e82ef062e0da417982cf109e077462686bb111632fc08e42cf862e22a445e88bb009a22dc2df8541153610d42e98837040e21941678a8d1572226a18bc2ef117a22ec02688b70086222c626884f0a822d04623889a810322a445b834316d6226c3e8883680fb020403e813485b716ec498843d05b5034e069812e861f125427a40d781ae0bbc626422580ba0892186c077085d018e0318862861320e445580e10ee50c1e06782a3195507963f2814d03ca101a171c34705c5076e1a283b90762076c5ce42f98a762e7217bcea310e10b8e2b4852a834b069417187b085671ecc3d1857f0f4d05ce4b4800681930a0c0b98b6080ff03240bc807f05650bae2b0855f010d0b9e1848cee85b73bac2214291852222da16cc8b913da222a16bc31911590b5616d818683bb24c4518406d8236021a030c8a9109e15dc0df8b2903b900360068060808b011403642d1808a1cba15dc00d008a3af203dc04500f50a5e006804518350566006804502b10a1e0068045062d08ae022800d04550706022800d038100be0068045005d0a16022800d077909e6006804507b909d60068045076d0346006804501a1099e022827884a7003402282e682830034022814084a3011400682f682bf01140af4019808a003400c424b801a0fb2123c00d008a1a92122c00d008a0942120c00d008a1692114c00d19bd089e00680451cb50846022800d0c3d080e0068045044d07f6022800d1bfd078e022800d0d11073e00680450d01072e0228cac8233011400681188393011416a41a9801a2d5a0d1c00d174506760228760832f01144734193808a29420bdc00d168d05de022870282c3003430c415d801a18720aac00d0c2904c6006804511c9049600680450c8d046e022800d0c8503fe00680450c4503ee00680450c7901be006804500dd02de022863e8097011402540a7808a18ea044c0450c35021e02289f080cb0114006863880c70874416402b843a20c2014c4a91805009e1368882804b368c469400d8fbe094c39286af0d1a018c3e98065005600a40128027010e1f1421a87c1053e0a8413680a314c20c043f3800d0fdd01963f580890052009c4ba8a0e805700ac032408d88aa1a72045c34500ee10c2044c0a70fdd021e39286af02b900ae04387c10052009401587ef0c0a1f9c53086831262094a015c029004e00ac18082a10d56245c4db87e2810f018c3e9808706be1f12043c0630fa6021c05587d6810f115c0ae826513d61a9c16e848b13962e32031c7d700c601963f58029005617043aa89170a65018e03180ab045202bc24e80651bee1f140ae8983171d01960558229015e00a4012802700561ef462280ff0b761bdc32f406380121fbc3ed881d00121fbc3ed84b5004e00ac222406184de0a1a02ac37b10cd012663d89eb10c9011e070829f054216ec0b28a48808b02dc411880f0156046c02281cf1005011640780b7104602ac08d8aef066a08a4057808b00aa202c0308063008e01940228049167e021c044808d06aa0db436d866901c203ea08dc24501160154405821d1025022e05b88230fe6046c05b8823101e0f3c3fd847105ba022c1bb85e281170b7463f89d1171d015604587f7016e208c02a82a50ff6099415487f305ba049435f869f04f627a4057880715462aea02ac0b71046022c3fb813102aa115c02a829282ab02dc08d8822826302dc411808b0fee1174587412988aa04a2083c60905d62b0c2c78106822301dc21940ef835e0a22045c08b016e208a045c111103e0184031804700ca01140248b3f0116023407787370b4215dc122412585ba31fa08dc0ab101d04460888c7f1c3e0b2416682f30ffe0c04413800d009a18142ff85fd16060d9a088c6bf01df1a1c0308063008e019402280491bda2cfa05bc5c50eb218b470f8301048901562f48244807700144b5400b80aa13d2003c0ef0726078c077800b000e02dc00580071196210c01d82a5072a230445a83af0b520d0474d88848077001c460803b1d8902de1548292800f03bc23880b7000e21c205bc00b01de11b415283af118101b61aa80e111e210f44cd8a070e123a7c4f78ef6800f10644e18457000e225c465827705ba02dc17f8843052200ec2d4888504ee1ecc41388d300da06ac05784330137049c5aa406d86aa1a6c35188f1087a26fc3d282d8800f11b40774005800e01b400289cb05a6)))) (q (q (q (ReplayFast.packedGroup 6 0x13f42fe4013835200b445f879b117a23040178043039221e43a6843d03a222a4258889b17c210e441b834b04e6140c01e884f0026012201ec475007a150c1c1407184da0b3456487e9056a06d403841d1899e070646081a989620c040d44053896200b445f81d100a623044a683110be5014e0e888bd00a60c540e0887883a300bc02981d10bee133c454831510f208ec45c81d511160d541bc884f0a7a0cca0eac4050a7616da0e8c4b111820bcc0d4c02d0351014e0bc8363063500be2b784eb005a22fc3cd81d11182133c1b188a90b2222f445c88bb0ab223b402985c280230b740178265002107462b784b112ae010a0b2c165046208420b3c1af02cd042e46086090215072e17f8130838b125c2ef855f11750706004802d117e1e6c0e541b3884225b405e406d8b8a1d3404a83e100d906a659c85f081171dd4236808b055506462a38a7a817311bc05c418b838a0bf414d41858f36226c24b8088803f1d64316874d11e20bfc00f832282eb156445d41738b360a1c0abc32102ae0ca20a9c7590c5a1d344aa8203010e02242f7822b0ce61de200ec1bf1539004e00e82570b861d6431687550e72054c0098de91175054e1708df48027170c3aa873902e6095c4c7801305fe054a0b9c5630679004e009801703ad054e11a81530236111c04341538af222e200ecbc51136170c3aa87390eb218b412b83210bba295c55583c5073a0b741938c2d04aa1d34478874f12c61e6c0a98089014e19cc329817302fe007c2dd8271035202f400e41738b861d544c78257031605cc1198b5282e716641e285e102d7046c16f808682cf030c146409984ca1d3c4e5827b0eb218b43a688f10402280455780a70132247a0a2c1b3173900fe29d834508ce10140358385035a00fa035c46709522e5a026c7570e2e1d344aa83d28003013408e835b000201ac06b8aa3006101ae08e835b02e61d9c34f89eb091610bc0578b8e80030134003806b01ae00040518aa304ee10bc057816b05e617c43b3869f171d01ae02682dd04ee001c2a585d30c2205d40358ced15aa05141a085e10aae053e0d68b9c828b003c272844d1946252c2178431029e16b2035c16b085e10c405283b50956051448740238926008a000c001000d013602680ef00d62c6c08082dd000e061441f8cb502cd0616026800705ba03bc080806b16363364180883d02cf03e467f406b81de0404026800700d6028c04dc02d093a026c5774151974a094a08ec41901dd045601f8be51955042e561837f052a0642000c001124504160c580fb0ced03be055802c81af00b407780090c22042c2a381050146001c0558a7b022a015400086a70d7a0c2406b8e72822b042c07780090c22151c0558a7b0d09042e08280a304da0024003810b19f6383435386b305f612c40b341058012001c67d8009000e0c0407786110156041403f87810a72045438f80f300ee0e0208ac055022a04ac1f182a9021503be082802d01de042c00480070602346c67d40ef805a002400380ef158e02ac1cc8301022a1e0467d411586021d9c354830901ae0dec11f88348217214406b884c81df03bc082802d0012001c05585d308da3a9c67c810b0ba6035c5cf8573060233642f7837b0ed629141eb884c821700b400480070156174c2368ea71156001c38d8cfa820b231445780d7896a035c00340ef81de035c00384b50a72045469e8115000e12d43f880ab115a15dc08a8007096a0f9c2a08889030a2134474873d06f60f5c38f883481df14e445588c71186035c3f880ab07ce150444688510672231206bc0090059034e617819681730d1408240b38a9210041c240818102230401688bf0b8a1d344788955060a17c40b182a1037e22e2040c02d117e171427588c10e9a25540408211012622e2040c02d117e171453188c0808b0b7c49485e0808700b459b403181a62aea016c0310b7e00b4003804d0c0a011443280b3111614fc1178043007e020455c834502a1010e02288650166010c44540b3808a21941b280810e3e01043e68031005a001c30288bd1172013445b804510ca020438f8837109e00d412b81bf02160752040c031005a001c30288bd009a31ec024c6dd117501160168007006218141a888bc805b00b445e85390092011442788b9017202cc0e8808081730124022884f0e3e0202059c0310bd2012401688bd0c1622dc18088a913b61d9c37d87f118f607c44f582d9045e2192030c301005d00b6022802c809300c402280490c1622f4016c8b90aee00b442740498092018441b408190ca1e6c18081bf005d018645c85e906020a444548457008a213c0df80610d5213ec15080db089e22ec1a589b680c31d9c0304049906e22dc44d8c7b009222e202cc1bd00f50126022818906020202022c04500b2219430b805910ca2004024889b008a222c2a085e90f36354423b88a903e222e445b87f113da24ec4808a1d0df60c0c45d856103810166024889b00b202cc23b899f116d0166024879b0172094a024c0451636010402487cd10c9012641b879b04a209d445440458f363c44021886504a602bc5f780b880870a942fc862b01de31ec37740319172011441b8043000e012445e85390baa016443282a5109e00c44548291063a0a9c4454031809222f429c85d50086001c022805910ca0a942e988b9106e) (ReplayFast.packedGroup 6 0x322c004811d1c0e21843c9800502821a9c35e87650626010a000c0010062035402d861100550006008802f001203bc06a800700b60644645806908ae060c0008c8280d300bc00480310022028c06b806900c5016e01880d5013600be03a802f00fe185a017c0d500fe00bc02d407f80fe17e4077407f811603ba02dc03101ae001c00882150a36016a03ac3cf0005002603f8031001203dc08e889d0142022c0174009814200c400880a30b7e150408e889d08ae258403a8ea910ce00145b6808100122ab41a888c68143035401888ab00fe03dc00880a3000e035c3e1821f0ecd026e008823880ff01fc0188839023a227423882a901aa0a4a03fc031002201fc353810e80ff00c441c811d113a004405180050e3e219a017c11d00620044051802f113a02ac5e28990805f00c406a802e806300c4077405b8022028c1368ac116562a846d94031800611a40088bfb1a3a2bba017c011014600bc07a80cc805f00c4245801100b500ae2a08b40802316fc008801781aa0202008c30101761d9c3b6869f0d5213ec316801701de00ac03f826513d60b740958b35128e31741008011091603e40e18247034e05440178b9e80ff0c04050886910c6327c080886700c62c6c05c88451332241a015c0ef0e3e028403b807e802f04741ad809b060202ec47480bf0ece13ec00b84fb014221a44338a3100c62c6c422401781421c7c03b81150f9a022c7458017043a00ac4af883a817f04742f480a103ce326403b871f00ff000c03f80f3070102ee08e85e9014233fc6b589690202035a054ceb1136d02860778457017636a421780a1014b129400140a1817636a4050805f000602ec0758da9011a010422b842f08620284054851f046e029406481ff0b9a08ec29381e1055502ee0548457125a113c05683df00ee031c062836106861dd41a2853f0a0202ec004834107ce022c2b5804881772e5c11284ab03b602ec0a240a981523784046812e8087218437982d500862abc05f865901cd0356004800281770ee405d40bd824e000a050c45704fd005e6e088aa802b005400b8280813b028c4414081800e237a029c2dd13d617142f0849509261d344d9856112aa078c0448afb0606014a039cad1179e021a027c82915e500e601c864f008602f409c8186808702745ba40398cae046c5ac8233054100b617d81a3063e19b404481fb0571004e17d894d09de1f0a001c02d117e000c43280130f3622e445d809700861d3c3aa874d12c6263c48b88f1009e226c63d88091322178c2ef88790592057c17586350ca600e405780c301aa3b0c25682c102f60bcc7734039805a2194145828f033e06bc42782af037e03dc29981d3017a0d6401c404f9172010c3ac862d0eaa245c0168013116e01dc027883713e621e403884330916178c16487f880e301dc29387d8809f00b445f8307109e06fc299834b009e22a46fe888b08de1a72027c0eb1371000e45d8043002622dc3a789eb0f362c04474856102be19f432982eb1172122c4e5874d009e0b7401688bf002609943d88b8f00061cfa027c013009d014e02984b9026101a6002892280a71d344aa80650bd900f6570817a805f092c33d40218ac228ca009c02100260d444324013802600b445f884f0042170c3aa89171172348c45d4013805a22fc2e18755122e22e4017803d1116116c01780210026041a01ec02102ea008445c8331007a00b445f80210b8601a445c87550e72014c0e281af0eae26fc3cd859f048a17841648289051e0a8c0578037106d01a624c82e10bcd014e1f485790b3900de0bf80dd01f900be01688bf007a00843cd88a9003222e2010c8bd006e0c0401688bf007a17143ac862d0e9a23c44aa841909d61e6c40485ef12d2268c02982df004210dc53f83e1005e054c11989f6804300b445f803d083222f42e2874d12aa1d6431680370602202402982df134625a42f484eb0f3602040e280870112193434b84c100d20082029c3230bc20c842f18051030a068a01bc02d117e00f42e2874d11e21d3c359879b101201c4445805307ca00dc454810b038a21e416682f504da01cc5a482b7003e021c0508940806f00b445f803d0b8a1e6c45c840d0e9a10f43aa89170dae1d3c1aa8181055a066c503836b06e2038c19b803702c218ca029c8c10c1200b445f85c50eb218b4009805280e32304304802d117e17143ac862d00261014029c071059a264417a832309161e8201ec89b00a622f40218755122e1d3c3228013117200f44548453020f11241a5835c80a700b445f85c300a6230403884eb0f360b344c882f5020d048e4d981e280a7226c029804306021e6c4d981e310ca048c164802d00ee0a3c14581af1881048e18084eb0f36178c083c759024618b474a405380a60b34083887880a7014c0fc802d117e0c04275879b0b86048e40c8e6f02ed041e083889a80a7226c02985e3020f0b74432805d036201dc6ad4053932221e2024c543029d00be01688bf11521e6c091880900d9004e0e0802d002622fc1b18053005e17140248071820e21e2024c7590c5a1d34478874f0d660bd4038403d805a22fc275879b1176156460f88ed0f8e0efc1fa40138f3600b445f84b103a222a445e8013111617243a68755122e22e421e8beb06aa301c222857904cd004e0d488c1005e014c0098467172e)) (q (ReplayFast.packedGroup 6 0x1714096c9b30575049619d84248243035c08f83731b090466430840d10c502de04480b7013204c433f829b0376069a08bc7ad1185034e3a786c70eaa245c3a682db00ae084c0694111918a2b7c461410b81ba1e1a080c9930f2d03c605085ee819312fc0728a5e818b003409240bb8d1e021a055c843110a288c45a409b80062d3408f409985fa072a04bc7590c5a0b5404c40838012177a030c53d0105010607c82c2807b0f3446e4031831a02b2013c0bd023d005e07e810100bd002e090810b023d002600b80d50142016c0408027001200ac0058063007a122c07e810105d2017c0d8828f000e000405785e300620b842dd82eb0192284201ec0d50142016c04080090056018c020800700021e043b384fb101200f417540418082016c2ab800b004e158409c80d50142020415880090056018c16482e90806025c04d8061000e34b42f180bd04de1264163811f05d6269404fc68f044607ba04dc3a9017a000a04bc2e90806035404081e9057a01841d4800280c3016c1dd800700020e1c17887808083009c06a80a100b6020402081e9000e00043c087650c8a02f42aa83870005010605e82c48063155c013813901aa028402d8081001200ac0318029036208840f48007000234b43c085e304de09c43b3876505c21bc432282eb08461554176815507120cb2014c20d04b605c2013c09d004e0024015800b01aa0b3402d800705ea02043c085e30ece1d9424580a30d66041c15b8117023d002600b8139017600c40058557000e00a401380d100ea01040d884a91bee002418e802f08a60c32020c0d101360ba42538347022100a602d8007002e155c00581390abe158405d803100c6027c04e82cd05ea02ac29e8307035e0b8c03b80090082018404b80c5036a078412f805f005204b401782eb0496310a062c2f515921a9c35586b3122e0adc15a854f03d614dc1a9834f023102ae17a800700ea02ac0df86a712361acc6a7409f800e034403a81bf01aa001c04080a10002246a030c2f5038607b415a86b50d522b2200bc05b0022027c00b82650ac2018c180806104a60a140f181950d52001c36289070266069c33e815e8177002c01f813880b30a2c14781af0115002e00580168097123c034400b809600ac2f480690aae002c02c80430272123c062825d0dde02ea062c069005617a429e848f008608f412f81f50dde17a40b840bb8a7a08f42d8824904860afa02cc04b005601a424780ba80170004003800b00ea17a405080f0809717a4005806900b6018c2b0855f0096177424a80a70ca601640c48161000d0306181811a80b3106402d806300120304008800713fe1d9c3258eb704a5012e00580590012012c060c5e9060e01d4003800101422b1202cc05b0272106403480630aae06240258277000e031416482e10176030402c807501a314f406840c18062051417c40598ac2157c0538653006a0304332865f122e255402c40c58bd2001c0b380688097027c2f1400b80b6031400480d50102054c03a815d029e05d41808277083201a40c480630abe15642b085e305c2029c043804b0ca6050437387670ed6198c38b80c1006a002a0bac0c500120354034805b0bba001c04081678312058605086c482bb0314015800902a601d406a808100d2062402d8063000e0574362878104161dac3b687170c5a20a4193824f091e07f4477415d81aa02820a2c0bd0289054e06a80810b7601a402d80630aae04e42b0855f0a7a054c015899f091e00440d780070a560cd420e86ed12c62554388866704061e020a9c1390a7a155c013814f01a306bc038852a818b0344015805b0aae009c132826f04e2004418380cf027215842af80b900620354040804302a2336c0624151868e356c29481b103c903160348063005e03144d08df30ece029c37d8beb02b9034606a806900b615842af848f13d601a4247805b0022001c06885e300ea0b240e340d18102028413781bf01a21e020a7c265002103462dd87670de213ec20f841d136e178c19580d082930e1c06b4145858a16b40e6414195f6073c2f7411982ba046203ec07d023d04e602d855900a901ae2c0894e807f02e401f806b0ad60be2097c2df011104ae0c781010a25049e1aa82ac8007121c001411f890a000a08ec4a30005045608f8002821713340014107898e000a080c4a1000503f624f800281f3127400140f588c620ca079c3b1067d03be02e81fe81cf0a8c0b340e392ee018a06ec70700c5035e2408002819b0a0c00140c9838605ea000c001174d031600082e6817f00044a140278002009a047c001011d02ee0008d5e8157000454340a380022d6a050c0011785027e0008e8c81370004538408b80020aba03fc0010c1901d6000885880d30004464406380021eba02dc00111ad015600088da80870004307403180022252017c001116500ae00088a480230004437400980022102003c8d1000316fc00b8011014600043e180070ecd0006000803101ad001e003802f0022322c3548c19036a1a7c00480a305960bd402d800100621f0c0a4876d005618b43bd40098012001c00880a3130e00143b2402b8a82004405182a9013e077a003c02f000200c402a801100b60024015800705ee018c3b38b1b1e221bec430834d10d100ae0178374800303540038011014608540008437005e) (ReplayFast.packedGroup 6 0x11201fc5c30e9a25543aa89170e9e19144b1801309d600b4020803f1bde12f42bf8a290f0212fc6b78a69046203fc0198dcd0dc201ec1c585508083170c3aa874d122e25546f7803f14521e040338164807f365c43f87a70099004e0168e69005a010c009803f042a170c3a6895511e23b4c36987810aae0104001856f0a7a01846c385af06920552020c10f0226019201fc5c50e9a25546b9402d8006020c02080f91bee00fc2e2874d11e202ac001808301f237dc020803f0b8a1d344788955042a0b5c36987811ba6361c016883c8107000c04188d3110a232c10a826d142e23d4421830710b5020e0098079842a170c3a689550bde361c159804c802721f446182cd00262642039c1010f25019644f816f03ed014e2be806c80a3000c03b808c809b25742e189910e9a1d6401289550c5a308c3c08051074a0b42012c2fb1031007e2e2874d10fa0c2c136895511e2009457e89a306260842008c1fd023601ca002c2770007035400180050022015466c805a800b000c002887111a623743d985c505ba09943aa874d0eb2007c2f187b1028a1ce448b88f10c5a30fc474818b0ac60134053808915c219f409881a7037e05b43b1404d828e05cc09b8088800b02640024049892e049201dc0f9058600fa001c0d5000500c674088cc8053085c014402d8b921d344788e028007000c01840158c8a177c2a8848b0291000e0168003114e25ac43889eb139621c40d5826501bd000e0018005993203b2001c02d0006001400a87a3119a227c45682dd07c217142f0874d136615840b48226802b13ac2cb80150b860b743a787550e9a1d644b189cb122e25543168101100a23a44f5809307820e9403d88af05a201240b4804501ee041200ac4eb0f26226445085c505ba1d3c3aa874d1396245c4aa88e913d6270453f83a502ee04ec13d826904d6053a002c0050b8a1e8c096400580060014158802d0076171421b84eb0029012641e82d1041209f200ac74f100a1d64316874d12aa1d5448b8645139626cc4b482dd11d2024c1e08015052e084402485eb07920f2c4e082eb0152155201dc43709d6079c45082dd0076221c2e189c90eaa1d343ac891712aa18b40a580930782084201dc107080a116c18080530bc50016002808110e200ec4424005805a000c275804d0022001c015809d000a1d9435e82d300c6201412082fb11d60f0419189a30b160412026c04d005a000c70380650f0e2184434885d10c6046417d85c5103217843a6875912aa18b403c805102810196275803b1c0e341443e878b10ee21d41f085c51c4224042f0874f0e9a1d644d98499044e082410289cb12aa18b4022827d02ae024c082404d805a165c703804d0f0e2184434885d05f6171440c89910e9a1d642f0849712aa18b4028878105a10136016804d0076381c43e878b10e621d46c3887f1c4217142f08497136615844a98353044d0136001845b080a041c703804d10d2217417d886b1322014e362848b02f901362e1874f1366272c4a482ba805b00c4001841909d600b43d9887105ba178c2e1874f139623a41d288d90ac202c2016c003005a170c3a6895501f225a42588026807f03e42298107024100b6001803f00a6170c3a7874d0eb21acc4aa862d009a1e1c42e88631c0e38242f08a7f05f626ac1d28819005a0c82029c003007e03e4229810707660482026c74f0eaa001448b887d10e621dc6c3895e8007000c02680690056123c041404d80063a6403285970006014c2e287570e2e1d344aa874f12c6165c2478a1d0eee01342f186670416267c4348809012609e408d82d10c9e0e8c414841d084a062475a40538b8a1d64316874d12aa1d3c4e588610f26227c4f588e916022bfc16e805301262bec249811b05a2193c02282090312314a001c0030063030400840038b2e000c01888d311961ecc438885b05ba170c2f187550e9a122c24a8493122e10f44748557013622d446c81bd05d602cc44b835500d614cc08d81b9096e092c4f640b3868a14ec5ce8433033e02bc51d409b8e9e23a43a688f10eaa245c4e588d310b60b742f1848b0f662eec44b826518ba069400f81a105a201ac05b403180620196433879f026500c62e1874d12aa26cc4b4810b00920194018886880cb008c3a689550eaa245c2bf87810a5e0e442988b01138208c40c94049857621aa018cb01119a2704011806480070124001887110ce218c64c8ae2800701242e2874f013200144f588850916009c05e800307b604d409f8179006102662e289b301ba0aea04bc301065d0126024887110d217043a6895513fe21aa024c043009210642cb809b11a6232c3d988970b82099416e87b1028a27ac3aa85e10412124c48b8089012e0b4403580988137010c09180b302c201241a3853d029a097c04d805e816714f42e2874d12aa25a425880b313ca0454052811e816714ac0cf81ad0199012629e834508aa2eec09489e500922e7402f80b303b22b320b0c9e501370454052809a819b02f406680a502c103362198027015e03342dc8a3a82c3047402f40c1801223a2032c08715f601942f685ef09720302058c0b102ed0576138826f032d0556478895506160a742f84123842a1714085812282a70c0c5a5414f947228a43c08231032d05161728bad0bc505062e2874d087a2554107806c8267))) (q (q (ReplayFast.packedGroup 6 0x16c00480010f0200543b2400d800a0024611400b80c6001606a85c30e9a25540028e4d000a170c3aa89170e721d3c322801305621ecc4698d3511b2237401e85df0bc223e42a987c7078604f41168397017500162e187590c5a1d5c4df874f12c6001400784190016040400b88d31086236445a8219001a034a00bc5c30e9e258c08084190e9a10f44aa80170072170c3a7896302021d344788955003222bc180808501c217bc16d852d054100662e1874d12aa054c4048755122e1e0403383050031002e00785c30eb218b43ab89bf0eaa245c3a78645000a002c3d988d3108623644048c2f00ae003400c858112a62b841e383570632154200cc11b02620bac2ef85e1092e04ba006c00502fe0bfc01b80190645002e21b85c30eb218b43ab8717137e1d344aa89b3000a005c314800d02a60c044d1801b02a6287457d81890ac2002a006c0050c52005c46683010126003400dc297078200dc00cc2c9015e016200bc005107627fc41e400f8b861d344aa8017001e170c3a6843d11e21d5448b80050026000c0458019003a006c3d988d31086216c46c81bd037e2814299804702b9006e2e1874d12aa004c4b484b1003612a4013401d915a374c745401b99f6170c3a68955003600143ab89bf0c52004c3ac862d0e2e1d5448b874f0c8a26cc1588093001a22ac08888c5074229fc25e84b1145229a400a806f01fe158434a86e11d5d006e002883b107a20d45ea8838801f170c3a68955001e005a00cc05d003a008a00bc8a7060235aa007c5c30eae26fc002801300760144001808b001e210c42d88cb112e02fc0c48035033e040c057803e801f00142e18757137e18a43ac862d0e2e1d344aa89b312d2005c57d84b9001e20ec1808853119a062404881530015003e00285c30eae26fc31487590c5a1c5c3a689550eaa245c4d9800d001d005e08b88c4801b024c57f818915f601140054003801a14f400182e313ca031c016401180c201040388432801f1d1c41e400b809e0042002c00f002e002c00280d50b8a00843a7896300e601ac00d8019005222d200dc01b114d003e00780650bbe122c1d94019803e006405a4017801e005a00fc5c10e9e056c00785e112c6309c3a6843d12aa10340b4820f0afa05aa007c00b001e007c2e2874f12c601cc06a80210aca01ac01880b5114e006445a403180161d3c4b180730e9a25540028969003600a46e684bf081a014a014ca951159006e44f89210035008600580050b8a1d3c4b180730eb218b43a6895511ba228c42b88cf196a22c4683880914fe024c048806c801f007c00580b9001e1564018400f8016001442b88cf116237f4449400b80260014032800f0bbe122c2f082c908be0354083800b004a047c03f8515075a0454021805f021200740104017942a0132007c013000a01942ab800b81aa01fc00580fd002e0074024802c8017041c22f8025023e002c28a8511022a0e9c1e880290086017c0078109003a07cc019822080e30474052802d003a017a035c84b10a600644264065800a035404787510b85000e068800280b30164001406180e2000a026c1c70005012606180028087032c001404180ee000a01fc28d000500ce77c8002805b356c001402985d2000a011cc13000500861478002803b06c4001400d835e000a002c0d5000a234c006801f005200142e1874d11e21d5448b889710b61ecc0df8127116a117c08388d9037a01ac299834b069e112c06d82a1053e0bfc062400d800a1ecc4698029112e007c2e1885b024e22d40df88cb00861d5c38b874d11e21d5448b803f114e098440485df0bc6082c46c8023037a01ac0af853301120564098834f033a058c0068298800b00a400f80f7000a0074275802d0b821d3c3a6896312aa01cc01880210f0235ac45680c9006500e64568033081a083a010c5c10e9e258c039874d060a0084019c955115a227c466840d012a299413c4021860a0c0c2e0874f12c601cc3ac862d0eaa245c3a68033101200844448dd3115e272403582108067221c44c8d9b12bd007600285c1012e1d32002c0050052007c07b84370b861d3c3a6875912c62554478862d007213ac0168301134617bc0f38e53056603644048091003a23340db803304f2029c04383130ca605ec138800d066e06ca00ec5f10bde268c2c5821102c6007201cc005003e170c3ac862d0e9a23c44aa874f12c610dc014859701ee010c01f8301134617bc0f383a11ca60acc06c8809143a2bec048827905a200e4024403f8006004c00f80cf19b633740a880a513c900a6001803f0172039c0208029116a086446987b310b6229c2e188d901a60bfc072801c8053000c009803f080a11d4073853b0b861d343ac89550c5a00a2010c169009a0082014c30112d217bc258856f025627942d9824d00520c84164810c8083041c07a403f8026000c021853b01ce030c05e80ef015a34ec07480eb05d2098c079807c805b000c07c8df6804b041c06b4021881a050200fc0e70005004e06a80131b86004c03c85e4802700b400987b3110a229c10a88d90b8a09b4166874f0e9a206435986c711e2308c15a840f0fda0bac0cc8228802700b401f887d113e233400988ad152617141f080c90b0a161c0128021167d004e01f801309d610dc00f403f802613ac016803f01c60102026c0fb197a) (ReplayFast.packedGroup 2 0xc0178013001e00ac206805b00120004005c005001600ac1588081014203c42ef8d2d0eca125c24c826f0c8a17842a982c905be07a4043809f02e1003e0088012800700140408009000600ac05085df001e012a001c0050102004c000805b000e000c03a8d1901e1004e002800d0139003e0028007020e)) (q (ReplayFast.packedGroup 1 0x14003805b0ae204e4007802b0102028400680f10bbe050c04e87670916123c1c38069004a002c2dd80a2800700040028054800303540028081000e) (ReplayFast.packedGroup 0 0x6a80010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2465783 : (runProg 6 (evenMask 217) (s2465783,get4 s2465783 0) p2465783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h28 h32 h44 h45 h52 h58 h59 h61 h62 h64 h91 h105 h113 h114 h122 h123 h125 h190
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u190 := negOk (f:=f) (i:=190) (fun eq => h190 ((endpointIff z 61 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u49 := (R u113 Z2488 113)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have u115 := (R u121 (R u114 (R u113 Z2516 113) 114) 121)
  have u117 := (R u121 (R u114 (R u113 Z2519 113) 114) 121)
  have u97 := (R u121 (R u114 (R u113 Z2522 113) 114) 121)
  have u81 := (R u121 (R u114 (R u113 Z2523 113) 114) 121)
  have good : Claims4 f s2465783 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3988,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u6 Z1069 6),Z2049,(R Z3261 u125 125)⟩,⟨⟨(R u71 Z313 71),Z4086,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1295 u28 28) u58 58),(R (R Z2323 u105 105) u125 125),Z3498⟩,⟨(R (R Z552 u28 28) u44 44),(R u32 (R u27 Z1541 27) 32),Z2467,Z3724⟩,⟨Z746,Z1849,Z2818,Z3904⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4008,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1105,(R (R Z2141 u44 44) u58 58),Z3327⟩,⟨⟨(R u1 Z379 1),(R Z4118 u117 117),(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),Z2359,Z3568⟩,⟨Z618,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u114 (R u113 Z2571 113) 114),Z3789⟩,⟨Z847,(R u6 Z1923 6),(R (R Z2884 u52 52) u64 64),Z3924⟩⟩,⟨⟨⟨Z189,Z4029,Z189,Z189⟩,(R u71 Z1150 71),(R (R Z2193 u44 44) u59 59),Z3380⟩,⟨⟨Z446,(R Z4139 u45 45),Z446,Z446⟩,(R (R Z1477 u89 89) u125 125),(R Z2404 u45 45),Z3617⟩,⟨(R u70 Z664 70),Z1730,(R u114 Z2688 114),Z3835⟩,⟨Z911,(R u7 Z1965 7),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3945⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4052,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1210 u96 96),Z2257,Z3433⟩,⟨(R u27 Z484 27),(R u62 (R u32 Z1497 32) 62),Z2427,Z3670⟩,⟨(R u7 Z703 7),(R (R Z1795 u97 97) u115 115),(R u62 Z2762 62),Z3880⟩,⟨Z1000,(R u71 Z2003 71),(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190),(R Z3968 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3994,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1076 6),Z2060,Z3298⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4103,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2328 u105 105) u125 125),Z3512⟩,⟨Z565,(R u27 Z1546 27),Z2473,Z3754⟩,⟨(R u32 Z758 32),Z1864,Z2823,Z3908⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4014,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1118 7),Z2156,Z3335⟩,⟨⟨(R u65 Z399 65),(R Z4123 u45 45),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1421,Z2368,Z3575⟩,⟨(R Z627 u69 69),(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u114 Z2583 114),Z3805⟩,⟨(R Z871 u50 50),(R u70 Z1938 70),Z2892,(R Z3930 u117 117)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4036,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1156 71),(R (R Z2217 u105 105) u123 123),Z3386⟩,⟨⟨Z457,Z4144,Z457,Z457⟩,Z1481,Z2410,Z3623⟩,⟨(R u70 Z674 70),(R Z1741 u97 97),Z2692,Z3841⟩,⟨(R (R (R Z950 u81 81) u91 91) u115 115),(R u7 Z1973 7),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3951⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z4057 u115 115),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 Z1225 57),Z2261,Z3439⟩,⟨Z501,Z1513,Z2434,Z3697⟩,⟨(R u71 Z717 71),Z1803,(R u114 Z2791 114),Z3884⟩,⟨Z1004,Z2017,Z3211,Z3972⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3998 u45 45),Z35,Z35⟩,(R u70 Z1091 70),(R u57 Z2074 57),(R (R Z3314 u96 96) u126 126)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4108 u117 117),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u27 Z1333 27),Z2342,Z3521⟩,⟨Z577,(R u27 Z1552 27),Z2482,Z3759⟩,⟨(R Z786 u96 96),(R (R (R Z1901 u69 69) u97 97) u117 117),Z2841,Z3916⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4020,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1127 7),(R (R Z2167 u105 105) u122 122),Z3351⟩,⟨⟨Z424,Z4128,Z424,Z424⟩,Z1428,Z2382,Z3589⟩,⟨(R u6 Z642 6),(R u1 Z1655 1),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3823⟩,⟨(R u114 Z889 114),(R u70 Z1946 70),Z2907,Z3934⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4040,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u32 Z1172 32),(R (R Z2222 u105 105) u123 123),Z3413⟩,⟨⟨Z466,(R Z4155 u115 115),Z466,Z466⟩,Z1487,Z2416,Z3645⟩,⟨Z686,Z1751,(R (R Z2721 u49 49) u61 61),Z3860⟩,⟨(R Z972 u28 28),(R u71 Z1988 71),Z3098,Z3958⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4062,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u57 (R u27 Z1232 27) 57),Z2265,Z3446⟩,⟨(R Z524 u91 91),(R (R Z1533 u96 96) u126 126),Z2450,Z3710⟩,⟨(R u71 Z726 71),(R (R Z1824 u44 44) u52 52),Z2807,Z3896⟩,⟨(R Z1027 u5 5),Z2025,(R (R (R Z3234 u59 59) u61 61) u64 64),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4004 u115 115),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1099 70),Z2117,Z3319⟩,⟨⟨(R u1 Z370 1),Z4113,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R u27 Z1343 27) u28 28),(R u62 Z2348 62),Z3550⟩,⟨Z583,(R (R Z1581 u91 91) u96 96),Z2486,Z3763⟩,⟨(R u1 Z804 1),(R u6 Z1915 6),Z2862,Z3920⟩⟩,⟨⟨⟨Z163,Z4024,Z163,Z163⟩,(R u71 Z1142 71),Z2183,Z3373⟩,⟨⟨Z437,(R (R Z4134 u45 45) u115 115),Z437,Z437⟩,(R Z1452 u61 61),Z2390,Z3613⟩,⟨(R u6 Z650 6),Z1698,(R u114 Z2684 114),Z3829⟩,⟨Z902,(R u70 Z1951 70),Z2911,Z3941⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4045,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1186,Z2253,Z3424⟩,⟨⟨Z473,(R Z4161 u117 117),Z473,Z473⟩,(R u32 Z1492 32),Z2421,Z3658⟩,⟨(R u7 Z695 7),Z1760,(R u62 Z2755 62),Z3864⟩,⟨Z989,(R u71 Z1997 71),(R (R Z3102 u122 122) u123 123),(R Z3962 u45 45)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4081 u45 45),(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1291 u28 28) u58 58),Z2269,Z3483⟩,⟨Z528,(R u32 Z1537 32),(R (R Z2461 u44 44) u64 64),Z3718⟩,⟨(R u71 Z732 71),Z1836,Z2812,Z3900⟩,⟨Z1057,Z2035,Z3257,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3991,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u6 Z1071 6),Z2051,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4087,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1306,(R Z2324 u105 105),Z3508⟩,⟨(R (R Z553 u28 28) u44 44),(R u32 Z1543 32),Z2469,Z3746⟩,⟨(R u32 Z749 32),Z1850,Z2819,Z3905⟩⟩,⟨⟨⟨Z88,Z4009,Z88,Z88⟩,Z1110,(R Z2142 u58 58),Z3328⟩,⟨⟨(R u1 Z382 1),Z4119,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1415,Z2360,Z3569⟩,⟨Z619,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u114 (R u113 Z2573 113) 114),Z3791⟩,⟨Z850,(R u6 Z1924 6),(R (R Z2885 u52 52) u64 64),(R Z3927 u115 115)⟩⟩,⟨⟨⟨Z190,Z4031,Z190,Z190⟩,(R u71 Z1152 71),(R (R Z2194 u44 44) u59 59),Z3382⟩,⟨⟨Z450,(R Z4141 u115 115),Z450,Z450⟩,(R Z1478 u125 125),(R Z2406 u45 45),Z3618⟩,⟨(R u70 Z667 70),(R u114 Z1731 114),(R u114 Z2689 114),Z3837⟩,⟨(R u27 Z913 27),(R u7 Z1967 7),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3946⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4053,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1213 u96 96),Z2258,Z3434⟩,⟨(R u27 Z490 27),(R u62 Z1499 62),Z2430,Z3689⟩,⟨(R u7 Z704 7),(R (R Z1798 u97 97) u115 115),(R u62 Z2767 62),Z3881⟩,⟨Z1001,(R u71 Z2004 71),(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190),(R Z3969 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3995,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1077 6),Z2061,Z3307⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4104 u45 45),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1318 u89 89) u122 122),Z2329,Z3514⟩,⟨Z574,(R u27 Z1547 27),Z2475,Z3756⟩,⟨Z761,(R (R Z1874 u5 5) u45 45),Z2824,Z3911⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4015,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1120 7),Z2161,Z3337⟩,⟨⟨(R u65 Z405 65),Z4124,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1422 u91 91) u96 96),(R Z2379 u126 126),Z3577⟩,⟨(R Z628 u69 69),(R u1 Z1644 1),(R (R u114 Z2593 114) u122 122),Z3806⟩,⟨Z882,(R u70 Z1940 70),Z2896,Z3931⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4037,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1158,(R Z2218 u105 105),Z3388⟩,⟨⟨Z459,Z4146,Z459,Z459⟩,(R u32 Z1482 32),Z2411,Z3632⟩,⟨(R u70 Z676 70),Z1746,Z2693,Z3854⟩,⟨Z951,(R u7 Z1976 7),Z3095,Z3952⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z4058 u117 117),(R u7 Z296 7),(R u7 Z296 7)⟩,(R u57 Z1226 57),Z2262,Z3441⟩,⟨Z504,(R (R Z1529 u96 96) u126 126),Z2435,Z3701⟩,⟨(R u71 Z720 71),(R (R Z1820 u44 44) u52 52),(R u114 Z2792 114),Z3885⟩,⟨Z1019,Z2019,Z3231,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3999,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1093 70),(R u57 Z2078 57),(R (R Z3316 u96 96) u126 126)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4109,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u27 Z1334 27),(R u62 Z2343 62),Z3522⟩,⟨Z578,(R u27 Z1553 27),Z2483,Z3760⟩,⟨(R Z789 u96 96),Z1905,(R (R Z2855 u115 115) u117 117),Z3917⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4021,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1129 7),(R (R Z2168 u105 105) u122 122),Z3352⟩,⟨⟨Z425,Z4129,Z425,Z425⟩,Z1430,Z2387,Z3591⟩,⟨(R u6 Z644 6),(R Z1661 u49 49),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3825⟩,⟨(R Z892 u81 81),(R u70 Z1947 70),Z2908,Z3937⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4042 u115 115),(R u70 Z274 70),(R u70 Z274 70)⟩,(R u32 Z1174 32),Z2250,Z3415⟩,⟨⟨Z468,(R Z4157 u115 115),Z468,Z468⟩,(R u62 Z1488 62),Z2418,Z3653⟩,⟨(R u7 Z688 7),Z1752,(R (R Z2722 u49 49) u61 61),Z3861⟩,⟨(R (R Z975 u28 28) u52 52),(R u71 Z1991 71),(R (R Z3099 u122 122) u123 123),Z3959⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4078,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u57 Z1234 57),Z2266,Z3470⟩,⟨(R Z525 u91 91),Z1534,(R (R Z2456 u44 44) u64 64),Z3712⟩,⟨(R u71 Z727 71),(R (R Z1825 u44 44) u52 52),Z2808,Z3897⟩,⟨Z1032,Z2028,(R (R Z3236 u59 59) u64 64),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4005 u117 117),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1100 70),Z2124,Z3320⟩,⟨⟨(R u1 Z373 1),(R Z4114 u45 45),(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R Z2351 u45 45),Z3563⟩,⟨(R (R Z602 u5 5) u45 45),(R (R Z1585 u91 91) u96 96),Z2487,Z3784⟩,⟨(R u1 Z806 1),(R u6 Z1918 6),Z2863,(R Z3921 u45 45)⟩⟩,⟨⟨⟨Z164,(R Z4026 u115 115),Z164,Z164⟩,(R u71 Z1144 71),Z2185,Z3375⟩,⟨⟨Z440,(R (R Z4135 u45 45) u117 117),Z440,Z440⟩,(R Z1453 u61 61),Z2392,Z3614⟩,⟨(R u6 Z651 6),Z1704,(R u114 Z2685 114),Z3830⟩,⟨(R u27 Z903 27),Z1952,(R u57 Z2928 57),Z3942⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4047,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1193,Z2254,Z3425⟩,⟨⟨Z474,Z4162,Z474,Z474⟩,(R u32 Z1493 32),Z2422,Z3660⟩,⟨(R u7 Z697 7),Z1763,Z2756,Z3866⟩,⟨Z991,(R u71 Z1999 71),(R Z3104 u122 122),Z3963⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4082,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1292 u28 28) u58 58),Z2271,Z3488⟩,⟨(R Z549 u44 44),(R u32 Z1538 32),Z2462,Z3719⟩,⟨Z735,Z1846,Z2813,Z3901⟩,⟨(R u6 Z1060 6),Z2043,(R (R Z3258 u123 123) u125 125),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3992,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1073 6),Z2054,Z3295⟩,⟨⟨Z315,Z4089,Z315,Z315⟩,Z1307,(R (R Z2325 u105 105) u125 125),Z3509⟩,⟨Z556,(R u32 Z1544 32),Z2471,Z3749⟩,⟨(R u32 Z751 32),Z1851,Z2820,Z3906⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4010,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1113 7),(R (R Z2143 u44 44) u58 58),Z3331⟩,⟨⟨(R u1 Z383 1),Z4120,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1416,Z2362,Z3572⟩,⟨Z622,(R (R u32 Z1611 32) u64 64),(R u114 (R u113 Z2574 113) 114),Z3792⟩,⟨Z856,(R u6 Z1925 6),Z2887,(R Z3928 u115 115)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4032,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1153 71),(R (R Z2195 u44 44) u59 59),Z3384⟩,⟨⟨Z451,(R Z4142 u117 117),Z451,Z451⟩,(R (R Z1479 u89 89) u125 125),(R Z2408 u45 45),Z3619⟩,⟨(R u70 Z668 70),(R u114 Z1733 114),Z2690,Z3839⟩,⟨(R u27 Z916 27),(R u7 Z1968 7),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3947⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4054 u45 45),(R u7 Z287 7),(R u7 Z287 7)⟩,(R u57 (R u27 Z1220 27) 57),Z2259,Z3436⟩,⟨(R u27 Z493 27),(R u62 Z1500 62),Z2432,Z3690⟩,⟨(R u7 Z706 7),Z1799,(R u62 Z2768 62),Z3882⟩,⟨Z1002,Z2011,(R (R (R u62 (R Z3182 u61 61) 62) u64 64) u190 190),(R Z3970 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3996,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1086 70),(R u57 Z2067 57),(R (R Z3312 u96 96) u126 126)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4105,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1319 u89 89) u122 122),Z2340,Z3515⟩,⟨Z575,Z1549,Z2477,Z3757⟩,⟨Z772,(R (R Z1876 u5 5) u45 45),Z2830,Z3912⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4016,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1122 7),(R (R Z2164 u105 105) u122 122),Z3339⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z4126 u115 115),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R Z1423 u91 91) u96 96),(R Z2380 u126 126),Z3578⟩,⟨Z633,(R u1 Z1647 1),Z2613,Z3816⟩,⟨(R u114 Z884 114),(R u70 Z1941 70),Z2903,Z3932⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4038,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1163,(R (R Z2219 u105 105) u123 123),Z3390⟩,⟨⟨Z460,(R (R Z4153 u115 115) u117 117),Z460,Z460⟩,(R u62 (R u32 Z1485 32) 62),Z2412,Z3633⟩,⟨(R u70 Z677 70),Z1748,(R Z2698 u115 115),Z3858⟩,⟨Z952,(R u7 Z1977 7),Z3096,Z3956⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4059,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u57 (R u27 Z1229 27) 57),Z2263,Z3443⟩,⟨Z507,(R (R Z1530 u96 96) u126 126),Z2437,Z3707⟩,⟨(R u71 Z721 71),(R Z1821 u44 44),(R (R Z2803 u117 117) u126 126),Z3886⟩,⟨Z1022,Z2022,(R (R (R Z3232 u59 59) u61 61) u64 64),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4000,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1095 70),(R u57 Z2080 57),Z3317⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4110,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u27 Z1336 27),(R u62 Z2345 62),Z3524⟩,⟨Z579,Z1575,Z2484,Z3761⟩,⟨(R u1 Z795 1),(R u6 Z1912 6),(R (R Z2858 u115 115) u117 117),Z3918⟩⟩,⟨⟨⟨Z161,Z4022,Z161,Z161⟩,(R u7 Z1130 7),(R Z2169 u122 122),Z3353⟩,⟨⟨Z431,Z4131,Z431,Z431⟩,(R Z1450 u61 61),Z2388,Z3593⟩,⟨(R u6 Z647 6),Z1693,(R (R Z2619 u52 52) u59 59),Z3826⟩,⟨Z898,(R u70 Z1949 70),Z2909,Z3938⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z4043 u117 117),(R u70 Z275 70),(R u70 Z275 70)⟩,(R u32 Z1178 32),Z2251,Z3417⟩,⟨⟨Z469,(R Z4158 u117 117),Z469,Z469⟩,(R u62 Z1490 62),Z2419,Z3654⟩,⟨(R u7 Z691 7),Z1754,(R (R Z2726 u49 49) u61 61),Z3862⟩,⟨(R (R Z976 u28 28) u52 52),(R u71 Z1993 71),(R (R Z3100 u122 122) u123 123),Z3960⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4079,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1235 57),Z2267,Z3471⟩,⟨(R Z526 u91 91),(R u32 (R u27 Z1535 27) 32),(R (R Z2458 u44 44) u64 64),Z3713⟩,⟨(R u71 Z729 71),Z1828,Z2809,Z3898⟩,⟨(R (R (R Z1053 u69 69) u81 81) u117 117),Z2033,Z3245,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4006 u117 117),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1102 70),(R (R Z2138 u44 44) u58 58),Z3321⟩,⟨⟨(R u1 Z376 1),Z4115,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),Z2356,Z3564⟩,⟨Z613,(R u32 Z1595 32),(R u114 (R u113 Z2568 113) 114),Z3786⟩,⟨(R Z814 u49 49),(R u6 Z1920 6),(R (R Z2880 u52 52) u64 64),(R Z3922 u45 45)⟩⟩,⟨⟨⟨Z187,(R Z4027 u117 117),Z187,Z187⟩,(R u71 Z1146 71),Z2188,Z3376⟩,⟨⟨Z442,(R Z4136 u45 45),Z442,Z442⟩,Z1462,Z2399,Z3615⟩,⟨(R u6 Z653 6),(R Z1716 u50 50),(R u114 Z2686 114),Z3831⟩,⟨Z905,Z1958,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),Z3943⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4049,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1196,Z2255,Z3427⟩,⟨⟨(R u27 Z480 27),Z4164,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u62 (R u32 Z1494 32) 62),Z2424,Z3661⟩,⟨(R u7 Z700 7),Z1769,Z2757,Z3868⟩,⟨Z992,(R u71 Z2000 71),(R u62 Z3178 62),Z3964⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4084 u115 115),(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1293 u28 28) u58 58),Z2274,Z3491⟩,⟨(R (R Z550 u28 28) u44 44),(R u32 (R u27 Z1539 27) 32),Z2464,Z3721⟩,⟨Z739,Z1847,Z2815,Z3902⟩,⟨(R u6 Z1063 6),Z2045,(R (R Z3259 u123 123) u125 125),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3993,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1074 6),Z2059,Z3296⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4102,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1312,(R (R Z2327 u105 105) u125 125),Z3510⟩,⟨Z559,(R u27 Z1545 27),Z2472,Z3750⟩,⟨(R u32 Z755 32),Z1852,Z2821,Z3907⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4013,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1116 7),Z2154,Z3333⟩,⟨⟨(R u65 Z396 65),Z4122,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1417,Z2366,Z3574⟩,⟨Z625,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u114 (R u113 Z2577 113) 114),Z3803⟩,⟨(R Z868 u50 50),(R u70 Z1935 70),Z2890,(R Z3929 u117 117)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4034,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1155 71),Z2201,Z3385⟩,⟨⟨Z454,Z4143,Z454,Z454⟩,(R (R Z1480 u89 89) u125 125),Z2409,Z3620⟩,⟨(R u70 Z670 70),(R u114 Z1736 114),Z2691,Z3840⟩,⟨Z921,(R u7 Z1971 7),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3948⟩⟩,⟨⟨⟨(R u7 Z294 7),Z4055,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u57 Z1223 57),Z2260,Z3437⟩,⟨Z496,Z1512,Z2433,Z3696⟩,⟨(R u71 Z714 71),Z1800,(R Z2776 u50 50),Z3883⟩,⟨Z1003,Z2016,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),Z3971⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z3997 u45 45),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u70 Z1089 70),(R u57 Z2072 57),(R (R Z3313 u96 96) u126 126)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4107 u115 115),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1320 u89 89) u122 122),(R u62 Z2341 62),Z3517⟩,⟨Z576,Z1550,Z2481,Z3758⟩,⟨Z778,Z1880,Z2840,Z3915⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4018,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1126 7),(R (R Z2166 u105 105) u122 122),Z3341⟩,⟨⟨Z421,(R Z4127 u117 117),Z421,Z421⟩,(R (R Z1426 u91 91) u96 96),(R Z2381 u126 126),Z3579⟩,⟨(R u6 Z635 6),(R u1 Z1649 1),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3817⟩,⟨(R u114 Z886 114),(R u70 Z1944 70),Z2906,Z3933⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4039 u45 45),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u32 Z1168 32),(R (R Z2220 u105 105) u123 123),Z3412⟩,⟨⟨Z463,(R Z4154 u115 115),Z463,Z463⟩,Z1486,Z2414,Z3641⟩,⟨(R u70 Z679 70),Z1749,Z2704,Z3859⟩,⟨Z957,(R u7 Z1978 7),Z3097,Z3957⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4060,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u57 (R u27 Z1231 27) 57),Z2264,Z3445⟩,⟨(R Z521 u91 91),(R (R Z1531 u96 96) u126 126),Z2439,Z3708⟩,⟨(R u71 Z723 71),(R (R Z1823 u44 44) u52 52),Z2806,Z3895⟩,⟨(R Z1025 u5 5),Z2023,(R (R (R Z3233 u59 59) u61 61) u64 64),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4003 u115 115),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1097 70),(R Z2086 u45 45),Z3318⟩,⟨⟨Z368,Z4112,Z368,Z368⟩,(R u27 Z1339 27),(R u62 Z2346 62),Z3546⟩,⟨Z580,Z1576,Z2485,Z3762⟩,⟨(R u1 Z798 1),(R u6 Z1914 6),Z2859,Z3919⟩⟩,⟨⟨⟨Z162,(R Z4023 u45 45),Z162,Z162⟩,(R u71 Z1139 71),Z2170,Z3372⟩,⟨⟨Z433,(R Z4132 u45 45),Z433,Z433⟩,(R Z1451 u61 61),Z2389,Z3596⟩,⟨(R u6 Z648 6),Z1695,(R (R Z2620 u49 49) u59 59),Z3828⟩,⟨(R u27 Z900 27),(R u70 Z1950 70),Z2910,Z3940⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4044,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u32 Z1181 32),Z2252,Z3422⟩,⟨⟨Z472,(R Z4159 u117 117),Z472,Z472⟩,(R u62 Z1491 62),Z2420,Z3656⟩,⟨(R u7 Z694 7),Z1758,Z2753,Z3863⟩,⟨(R (R Z977 u28 28) u52 52),(R u71 Z1994 71),(R (R Z3101 u122 122) u123 123),(R Z3961 u45 45)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4080,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1269,Z2268,Z3472⟩,⟨Z527,(R u32 Z1536 32),(R (R Z2460 u44 44) u64 64),Z3716⟩,⟨(R u71 Z730 71),Z1833,Z2811,Z3899⟩,⟨(R (R (R Z1056 u69 69) u81 81) u117 117),Z2034,Z3247,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4007,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1103 70),(R (R Z2140 u44 44) u58 58),Z3324⟩,⟨⟨(R u1 Z377 1),(R Z4117 u115 115),(R u1 Z377 1),(R u1 Z377 1)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),Z2357,Z3566⟩,⟨Z616,(R u32 Z1601 32),(R u114 (R u113 Z2570 113) 114),Z3787⟩,⟨Z845,(R u6 Z1921 6),(R (R Z2881 u52 52) u64 64),Z3923⟩⟩,⟨⟨⟨Z188,Z4028,Z188,Z188⟩,(R u71 Z1148 71),(R (R Z2191 u44 44) u59 59),Z3378⟩,⟨⟨Z443,(R Z4137 u45 45),Z443,Z443⟩,(R (R Z1476 u89 89) u125 125),Z2401,Z3616⟩,⟨(R u70 Z661 70),(R Z1718 u50 50),(R u114 Z2687 114),Z3833⟩,⟨(R u27 Z907 27),(R u7 Z1962 7),Z3052,Z3944⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4051,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1202,Z2256,Z3432⟩,⟨⟨Z481,Z4166,Z481,Z481⟩,(R u62 (R u32 Z1496 32) 62),Z2425,Z3665⟩,⟨(R u7 Z701 7),Z1777,(R u62 Z2761 62),Z3875⟩,⟨Z999,(R u71 Z2002 71),(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190),(R Z3967 u115 115)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4085 u117 117),(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1294 u58 58),Z2306,Z3495⟩,⟨(R (R Z551 u28 28) u44 44),(R u32 (R u27 Z1540 27) 32),Z2466,Z3722⟩,⟨(R u32 Z745 32),Z1848,Z2817,Z3903⟩,⟨(R u6 Z1067 6),Z2048,(R (R Z3260 u123 123) u125 125),Z3987⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2465783 ok2465783)
