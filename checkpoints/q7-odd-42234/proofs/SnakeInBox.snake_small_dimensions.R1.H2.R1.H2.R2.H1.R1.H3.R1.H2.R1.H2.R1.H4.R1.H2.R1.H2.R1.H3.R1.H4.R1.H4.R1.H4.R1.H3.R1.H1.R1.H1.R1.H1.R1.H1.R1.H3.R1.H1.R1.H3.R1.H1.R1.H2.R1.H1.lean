import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2471399 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3277079) (lf 286739) (lf 286739)) (node (lf 99517145063587) (lf 11274879016) (lf 99517145063587) (lf 99517145063587)) (lf 17248526513) (lf 139103053766813)) (node (node (lf 1187857) (lf 3227975) (lf 1187857) (lf 1187857)) (node (lf 102816082649251) (lf 138553498501216) (lf 102816082649251) (lf 102816082649251)) (lf 50032947060803) (lf 123709890896033)) (node (node (lf 711652314142883974) (lf 3539315) (lf 711652314142883974) (lf 711652314142883974)) (lf 12550840499) (lf 123159329734800) (lf 1024077)) (node (node (lf 12684894365) (lf 12483354682) (lf 12684894365) (lf 12684894365)) (lf 94905178124558541550600218) (lf 119311441764505) (lf 17181941948))) (node (node (node (lf 1122437) (lf 3195173) (lf 1122437) (lf 1122437)) (node (lf 3154436131) (lf 126455917625396) (lf 3154436131) (lf 3154436131)) (lf 5570617411) (lf 53332690034767)) (node (node (lf 5570256915) (lf 3424597) (lf 5570256915) (lf 5570256915)) (lf 368677) (lf 1053955576194228418) (lf 13060772241828601151522)) (node (node (lf 119307817394327) (lf 3506557) (lf 119307817394327) (lf 119307817394327)) (lf 103915996995733) (lf 14698602707) (lf 140203773452495)) (node (node (lf 6375858207) (lf 16644104312) (lf 6375858207) (lf 6375858207)) (lf 1548349) (lf 52233044189211) (lf 17249067261))) (node (node (node (lf 79791760533807327459983364) (lf 3211569) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786663433) (lf 14362001480) (lf 26940786663433) (lf 26940786663433)) (lf 117111747289283) (lf 140202833862815)) (node (node (lf 46732801122323) (lf 3211615) (lf 46732801122323) (lf 46732801122323)) (lf 7449600047) (lf 990906280989769924) (lf 1612349146650951718)) (node (node (lf 50029859659795) (lf 12483338298) (lf 50029859659795) (lf 50029859659795)) (lf 1396146674166186006) (lf 119311307530437) (lf 811059)) (node (node (lf 53328528777241) (lf 14228267092) (lf 53328528777241) (lf 53328528777241)) (lf 139100906021045) (lf 120410684874907) (lf 3326211))) (node (node (node (lf 647185) (lf 3440955) (lf 647185) (lf 647185)) (node (lf 128104984289417) (lf 119861129461846) (lf 128104984289417) (lf 128104984289417)) (lf 118211393151171) (lf 53332690051105)) (node (node (lf 117110136348821) (lf 3506535) (lf 117110136348821) (lf 117110136348821)) (lf 11215841098488869093392) (lf 14966972615) (lf 7181459499)) (node (node (lf 1286173) (lf 16644087928) (lf 1286173) (lf 1286173)) (lf 16711622837) (lf 12617996332616565440534) (lf 140754200232120)) (node (node (lf 3422871587) (lf 2080913) (lf 3422871587) (lf 3422871587)) (lf 12819325087) (lf 68725987057749) (lf 3326221)))) (node (node (node (node (lf 1204359) (lf 3162395) (lf 1204359) (lf 1204359)) (node (lf 12148056227) (lf 123156577386536) (lf 12148056227) (lf 12148056227)) (lf 855787295642878112) (lf 139103322218701)) (node (node (lf 663569) (lf 3424585) (lf 663569) (lf 663569)) (node (lf 837765199746654370) (lf 138553901154406) (lf 837765199746654370) (lf 837765199746654370)) (lf 12175328513094859710530) (lf 141302345441441)) (node (node (lf 1253401) (lf 3424633) (lf 1253401) (lf 1253401)) (lf 12550824083) (lf 5704933443) (lf 7449960551)) (node (node (lf 14832607389) (lf 14228185172) (lf 14832607389) (lf 14832607389)) (lf 103916399648939) (lf 136904298930389) (lf 140754468700348))) (node (node (node (lf 1105927) (lf 3309863) (lf 1105927) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 17047126068) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 13356277955) (lf 52232909938767)) (node (node (lf 12013707411) (lf 3359063) (lf 12013707411) (lf 12013707411)) (lf 12684992683) (lf 5167996997) (lf 15570862244)) (node (node (lf 119309428007061) (lf 1105925) (lf 119309428007061) (lf 119309428007061)) (lf 101716973625493) (lf 14698569875) (lf 1076488969238724782)) (node (node (lf 12819112095) (lf 2080903) (lf 12819112095) (lf 12819112095)) (lf 68723570860077) (lf 104576584825608357357961242) (lf 141304224751841))) (node (node (node (lf 368657) (lf 3424565) (lf 368657) (lf 368657)) (node (lf 10920724715757726105608) (lf 15704342600) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 954875284410613892) (lf 140202699612367)) (node (node (lf 46732801187861) (lf 3375457) (lf 46732801187861) (lf 46732801187861)) (lf 12819243183) (lf 7449747535) (lf 130857454854342)) (node (node (lf 10404368998033204142098) (lf 14228168788) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3825639465) (lf 121510599237829) (lf 1720498)) (node (node (lf 10805829789) (lf 14630920282) (lf 10805829789) (lf 10805829789)) (lf 12685058205) (lf 990912328639266970) (lf 3482023))) (node (node (node (lf 647215) (lf 3211583) (lf 647215) (lf 647215)) (node (lf 8560118009301034123400) (lf 136353804124246) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 963883583311200390) (lf 12986944728738600452128)) (node (node (lf 1237015) (lf 3285391) (lf 1237015) (lf 1237015)) (lf 11879686313) (lf 1712209) (lf 109412288176132714901618730)) (node (node (lf 6241361947) (lf 2080901) (lf 6241361947) (lf 6241361947)) (lf 12416524441) (lf 12617996332616565440534) (lf 8389615707)) (node (node (lf 11208532131) (lf 10201137176) (lf 11208532131) (lf 11208532131)) (lf 140200551866543) (lf 68725718556749) (lf 3260687)))) (node (node (node (node (lf 1597587) (lf 3440927) (lf 1597587) (lf 1597587)) (node (lf 12148121765) (lf 138549740404776) (lf 12148121765) (lf 12148121765)) (lf 1153025970560958624) (lf 9298167940976811344076)) (node (node (lf 1712273) (lf 3162443) (lf 1712273) (lf 1712273)) (node (lf 1053944579064422562) (lf 17047568490) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 120410282221763) (lf 9445746397716005126304)) (node (node (lf 18143619751945) (lf 3539321) (lf 18143619751945) (lf 18143619751945)) (lf 29140480991253) (lf 5839151123) (lf 7449927727)) (node (node (lf 2214846487) (lf 14630838362) (lf 2214846487) (lf 2214846487)) (lf 105015911276699) (lf 1117015867454570708) (lf 140203773386943))) (node (node (node (lf 581639) (lf 3506473) (lf 581639) (lf 581639)) (node (lf 127005338427555) (lf 119859250413626) (lf 127005338427555) (lf 127005338427555)) (lf 14161633475) (lf 123710025195735)) (node (node (lf 14161207443) (lf 3490135) (lf 14161207443) (lf 14161207443)) (lf 846773498580123812) (lf 6241755205) (lf 61029808365639)) (node (node (lf 7969822186296669536392) (lf 1187973) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 828761849185206420) (lf 51132995624981) (lf 909361)) (node (node (lf 14966579355) (lf 11275477032) (lf 14966579355) (lf 14966579355)) (lf 11658617006051033448476) (lf 122610379350227) (lf 1157564759124410592))) (node (node (node (lf 1417361) (lf 3359031) (lf 1417361) (lf 1417361)) (node (lf 101716168335525) (lf 117661971955796) (lf 101716168335525) (lf 101716168335525)) (lf 47834058006599) (lf 9371954918371161194702)) (node (node (lf 99516071190675) (lf 3490145) (lf 99516071190675) (lf 99516071190675)) (lf 16040452267) (lf 7449731143) (lf 130857387475110)) (node (node (lf 120407060603027) (lf 14630821978) (lf 120407060603027) (lf 120407060603027)) (lf 8120639529) (lf 990910679573217476) (lf 25233924152)) (node (node (lf 123705863938201) (lf 15436226662) (lf 123705863938201) (lf 123705863938201)) (lf 139100905971885) (lf 53332555817037) (lf 3178761))) (node (node (node (lf 1695889) (lf 3547567) (lf 1695889) (lf 1695889)) (node (lf 58827831894059) (lf 126458467762266) (lf 58827831894059) (lf 58827831894059)) (lf 44535120453701) (lf 123710025212121)) (node (node (lf 5838675991) (lf 3441009) (lf 5838675991) (lf 5838675991)) (lf 3959857203) (lf 6510223439) (lf 130857655943338)) (node (node (lf 4093878293) (lf 1187975) (lf 4093878293) (lf 4093878293)) (lf 1116994424494424216) (lf 122609976533143) (lf 8255135803)) (node (node (lf 12013854883) (lf 123155503644696) (lf 12013854883) (lf 12013854883)) (lf 17248542909) (lf 123709890978005) (lf 3391763)))) (node (node (node (node (lf 73733) (lf 3391779) (lf 73733) (lf 73733)) (node (lf 56627600613411) (lf 116560312827956) (lf 56627600613411) (lf 56627600613411)) (lf 5033730115) (lf 9298154428528259072156)) (node (node (lf 3422724115) (lf 3342673) (lf 3422724115) (lf 3422724115)) (lf 368683) (lf 129206509461699) (lf 6913024067)) (node (node (lf 10330428900450345598984) (lf 3391869) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11363464594523139899412) (lf 14430150867) (lf 131407411994831)) (node (node (lf 4228112411) (lf 15436144742) (lf 4228112411) (lf 4228112411)) (lf 855787295844221082) (lf 1117015867454570648) (lf 1153061708313116862))) (node (node (node (lf 1630343) (lf 3244331) (lf 1630343) (lf 1630343)) (node (lf 1035923583015338118) (lf 136351925076026) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 46734412128323) (lf 123710025162959)) (node (node (lf 1220629) (lf 3440987) (lf 1220629) (lf 1220629)) (lf 3154468903) (lf 14832738507) (lf 1612349146651181126)) (node (node (lf 32437673631771) (lf 11275378728) (lf 32437673631771) (lf 32437673631771)) (lf 3422871575) (lf 1531270608053633044) (lf 1007715)) (node (node (lf 8191210140627843104918) (lf 12483436602) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12685107357) (lf 121510733373595) (lf 3219847))) (node (node (node (lf 1679533) (lf 3506487) (lf 1679533) (lf 1679533)) (node (lf 128104984289445) (lf 128657088397396) (lf 128104984289445) (lf 128104984289445)) (lf 56630687948871) (lf 9371954918370892693662)) (node (node (lf 117110136283283) (lf 3359079) (lf 117110136283283) (lf 117110136283283)) (lf 8781505959783715651750) (lf 16040730831) (lf 16712016041)) (node (node (lf 120409073901723) (lf 15436128358) (lf 120409073901723) (lf 120409073901723)) (lf 66524279119897) (lf 1761367) (lf 141303956185273)) (node (node (lf 1335331) (lf 16644186232) (lf 1335331) (lf 1335331)) (lf 4228341807) (lf 68725718605909) (lf 3195149))) (node (node (node (lf 1433759) (lf 3227973) (lf 1433759) (lf 1433759)) (node (lf 129204361732267) (lf 17047437402) (lf 129204361732267) (lf 129204361732267)) (lf 1477220814650114056) (lf 123710025179297)) (node (node (lf 87421443301523) (lf 3391859) (lf 87421443301523) (lf 87421443301523)) (lf 417827) (lf 6510223433) (lf 876621)) (node (node (lf 10537361557) (lf 11275395112) (lf 10537361557) (lf 10537361557)) (lf 67624193466427) (lf 999917878962077846) (lf 8389369917)) (node (node (lf 29139809902627) (lf 138548666662936) (lf 29139809902627) (lf 29139809902627)) (lf 17248542897) (lf 121510733455565) (lf 3227925))))) (node (node (node (node (node (lf 548883) (lf 3375385) (lf 548883) (lf 548883)) (node (lf 11342749859) (lf 116559507521576) (lf 11342749859) (lf 11342749859)) (lf 17248526497) (lf 123709890928845)) (node (node (lf 139273) (lf 3342663) (lf 139273) (lf 139273)) (node (lf 129204361715875) (lf 17047486560) (lf 129204361715875) (lf 129204361715875)) (lf 58829979623499) (lf 141302345474209)) (node (node (lf 963853893275631750) (lf 3252619) (lf 963853893275631750) (lf 963853893275631750)) (lf 12148170915) (lf 1728595) (lf 1024045)) (node (node (lf 14832378013) (lf 589831) (lf 14832378013) (lf 14832378013)) (lf 94905178115550791936065562) (lf 136904298930391) (lf 140754468700348))) (node (node (node (lf 1220741) (lf 3227941) (lf 1220741) (lf 1220741)) (node (lf 56628003266595) (lf 128654940913716) (lf 56628003266595) (lf 56628003266595)) (lf 6644359235) (lf 53332690034719)) (node (node (lf 82814444134824463330082835) (lf 3473749) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 499757) (lf 1053962173398221003) (lf 15637979301)) (node (node (lf 119307280507017) (lf 3539325) (lf 119307280507017) (lf 119307280507017)) (lf 99517816152213) (lf 14430134467) (lf 140203773452463)) (node (node (lf 86441664369572614550798358) (lf 16912449543) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 33539064504365) (lf 51133398278171) (lf 141304358969569))) (node (node (node (lf 684626317392527492) (lf 3309873) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26940786647049) (lf 14630469704) (lf 26940786647049) (lf 26940786647049)) (lf 13758931139) (lf 122610245099727)) (node (node (lf 29139004497941) (lf 3277151) (lf 29139004497941) (lf 29139004497941)) (lf 91277957943850287122169894) (lf 1695823) (lf 131407277777095)) (node (node (lf 50031738740763) (lf 589829) (lf 50031738740763) (lf 50031738740763)) (lf 1396149973103722518) (lf 121510330785989) (lf 679987)) (node (node (lf 10625473221738958618640) (lf 14362001425) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 139100906021037) (lf 999920078253867210) (lf 3350935))) (node (node (node (lf 253959) (lf 3506491) (lf 253959) (lf 253959)) (node (lf 6789194545579406164104) (lf 123159664394326) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 127007486173379) (lf 53332689952801)) (node (node (lf 6641530511650192507012) (lf 3539303) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 97318524526761) (lf 16040714439) (lf 7181262891)) (node (node (lf 2214830107) (lf 16912449541) (lf 2214830107) (lf 2214830107)) (lf 101716973658265) (lf 1540282755446358038) (lf 136904768684216)) (node (node (lf 6644097059) (lf 92369177608216) (lf 6644097059) (lf 6644097059)) (lf 17114325179) (lf 53332555767837) (lf 3162383)))) (node (node (node (node (lf 1335431) (lf 3195163) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 126455112319016) (lf 99517413531813) (lf 99517413531813)) (lf 1153025970829459632) (lf 139103322218653)) (node (node (lf 1187977) (lf 3457353) (lf 1187977) (lf 1187977)) (node (lf 1053937981860438178) (lf 17047535718) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 113813212455107) (lf 9445746397716005191888)) (node (node (lf 18143619768341) (lf 3449251) (lf 18143619768341) (lf 18143619768341)) (lf 837768498751226002) (lf 5704933395) (lf 7449960527)) (node (node (lf 8117414157133615939732) (lf 14362001415) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399648923) (lf 123709622493337) (lf 141304358887647))) (node (node (node (lf 73735) (lf 3375401) (lf 73735) (lf 73735)) (node (lf 96218610196643) (lf 12482838586) (lf 96218610196643) (lf 96218610196643)) (lf 13624713411) (lf 52232909938719)) (node (node (lf 14161191059) (lf 3408215) (lf 14161191059) (lf 14161191059)) (lf 11879686309) (lf 5436448837) (lf 1605796)) (node (node (lf 6789122479188201341064) (lf 1089543) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103915996881045) (lf 8043744303020015894674) (lf 1144045712696787118)) (node (node (lf 14966595743) (lf 10200743953) (lf 14966595743) (lf 14966595743)) (lf 68723570860061) (lf 104576584825608357357895706) (lf 17249050873))) (node (node (node (lf 630801) (lf 3473717) (lf 630801) (lf 630801)) (node (lf 10920724719606218145800) (lf 16643981384) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1630279) (lf 140202699612319)) (node (node (lf 83417800140907063963435012) (lf 3408225) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16040468655) (lf 5302214727) (lf 130857454854310)) (node (node (lf 102815008792731) (lf 14362001413) (lf 102815008792731) (lf 102815008792731)) (lf 3825639449) (lf 121510599237781) (lf 2039929)) (node (node (lf 10805829785) (lf 15033171985) (lf 10805829785) (lf 10805829785)) (lf 16980091061) (lf 999919527894007962) (lf 3514795))) (node (node (node (lf 9961593105864873607174) (lf 3277119) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034107016) (lf 138552827412566) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1035941177349128326) (lf 1585320401457348640)) (node (node (lf 1677910035) (lf 3342703) (lf 1677910035) (lf 1677910035)) (lf 797232803100295312) (lf 53331750412365) (lf 131407411765419)) (node (node (lf 2214830101) (lf 139271) (lf 2214830101) (lf 2214830101)) (lf 16711622825) (lf 122610110882003) (lf 8389615675)) (node (node (lf 11476967587) (lf 116558433779736) (lf 11476967587) (lf 11476967587)) (lf 140200551866527) (lf 68725718556701) (lf 3293455)))) (node (node (node (node (lf 1597603) (lf 3178785) (lf 1597603) (lf 1597603)) (node (lf 6641602578041397330052) (lf 17047027752) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1153024871049330848) (lf 8265136760400524181660)) (node (node (lf 1204243) (lf 3195211) (lf 1204243) (lf 1204243)) (node (lf 1417261) (lf 138555109113976) (lf 1417261) (lf 1417261)) (lf 129206375243971) (lf 9445746397715736690848)) (node (node (lf 31338296188937) (lf 3187075) (lf 31338296188937) (lf 31338296188937)) (lf 11363464596172608782372) (lf 6107586627) (lf 61030076833839)) (node (node (lf 4228128799) (lf 15033171975) (lf 4228128799) (lf 4228128799)) (lf 105015911211163) (lf 1008925627905638552) (lf 140754603065566))) (node (node (node (lf 1122439) (lf 3522857) (lf 1122439) (lf 1122439)) (node (lf 783718705347707014) (lf 123157785346106) (lf 783718705347707014) (lf 783718705347707014)) (lf 945866985711370435) (lf 123710025195727)) (node (node (lf 12013756563) (lf 3539287) (lf 12013756563) (lf 12013756563)) (lf 1433647) (lf 630853) (lf 61029808365607)) (node (node (lf 7969822190145161576584) (lf 10200743941) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 846776247694688404) (lf 46734814781461) (lf 7449747505)) (node (node (lf 12819095703) (lf 12080021521) (lf 12819095703) (lf 12819095703)) (lf 11658900734477227884572) (lf 122610379350219) (lf 3162371))) (node (node (node (lf 1679505) (lf 3408183) (lf 1679505) (lf 1679505)) (node (lf 128104447402149) (lf 119860995244116) (lf 128104447402149) (lf 128104447402149)) (lf 56630151028807) (lf 8265145767599913156766)) (node (node (lf 117108257235091) (lf 3514795) (lf 117108257235091) (lf 117108257235091)) (lf 12819226791) (lf 7449862223) (lf 16712016103)) (node (node (lf 120409073885339) (lf 15033171973) (lf 120409073885339) (lf 120409073885339)) (lf 8120639513) (lf 990910679573217428) (lf 25233924152)) (node (node (lf 15100813469) (lf 15704342545) (lf 15100813469) (lf 15100813469)) (lf 139100905971869) (lf 68725987057755) (lf 3211529))) (node (node (node (lf 1302663) (lf 3490115) (lf 1302663) (lf 1302663)) (node (lf 58827831861283) (lf 128657491050586) (lf 58827831861283) (lf 58827831861283)) (lf 44535120453641) (lf 141302345490653)) (node (node (lf 5838659603) (lf 3457393) (lf 5838659603) (lf 5838659603)) (lf 3557187619) (lf 53331750395977) (lf 15772237994)) (node (node (lf 6241361941) (lf 10200743943) (lf 6241361941) (lf 6241361941)) (lf 1531963) (lf 999917878962176198) (lf 2072701)) (node (node (lf 12013887651) (lf 126454038577176) (lf 12013887651) (lf 12013887651)) (lf 12819308721) (lf 123709890977997) (lf 3490067)))) (node (node (node (node (lf 172037) (lf 3457315) (lf 172037) (lf 172037)) (node (lf 3154452519) (lf 117659824472116) (lf 3154452519) (lf 3154452519)) (lf 5570601027) (lf 9298167940976408625308)) (node (node (lf 5570207763) (lf 3162451) (lf 5570207763) (lf 5570207763)) (lf 3288703013) (lf 129207314800843) (lf 6913024035)) (node (node (lf 10330428900450345582600) (lf 3416479) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 11363464596172608667668) (lf 14698586323) (lf 131407411994799)) (node (node (lf 6375596059) (lf 15704342535) (lf 6375596059) (lf 6375596059)) (lf 855787295844155546) (lf 1117015867454554264) (lf 140203706269886))) (node (node (node (lf 1122313) (lf 3309867) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 138550948364346) (lf 1384489) (lf 1384489)) (lf 46734412161093) (lf 140202833862871)) (node (node (lf 29138736029715) (lf 3277149) (lf 29138736029715) (lf 29138736029715)) (lf 4228243499) (lf 14027432133) (lf 1612349146651181094)) (node (node (lf 32437539397651) (lf 12080021509) (lf 32437539397651) (lf 32437539397651)) (lf 4228177943) (lf 12544200348022960848916) (lf 1007699)) (node (node (lf 1318945) (lf 589841) (lf 1318945) (lf 1318945)) (lf 16980091067) (lf 122610245066955) (lf 3227907))) (node (node (node (lf 918828892453732484) (lf 3522871) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521160357) (lf 136353669906516) (lf 128105521160357) (lf 128105521160357)) (lf 98530627489893313900199942) (lf 9371950412022486253726)) (node (node (lf 99516339658901) (lf 3408231) (lf 99516339658901) (lf 99516339658901)) (lf 1450033) (lf 13893198023) (lf 136355080093864)) (node (node (lf 120409073868947) (lf 15704342533) (lf 120409073868947) (lf 120409073868947)) (lf 66524279021593) (lf 47834326425623) (lf 136904835801273)) (node (node (lf 2617548835) (lf 16912449553) (lf 2617548835) (lf 2617548835)) (lf 4228341791) (lf 51133398294557) (lf 3244301))) (node (node (node (lf 1695903) (lf 3342661) (lf 1695903) (lf 1695903)) (node (lf 102815948431523) (lf 126458870415456) (lf 102815948431523) (lf 102815948431523)) (lf 1477224663142154248) (lf 123709890961617)) (node (node (lf 118207768879251) (lf 3424627) (lf 118207768879251) (lf 118207768879251)) (lf 417811) (lf 101553310987325458780586000) (lf 876589)) (node (node (lf 12684861595) (lf 12080021511) (lf 12684861595) (lf 12684861595)) (lf 33539064422427) (lf 999917328870719638) (lf 1711436586065559612)) (node (node (lf 29140078370853) (lf 17046896664) (lf 29140078370853) (lf 29140078370853)) (lf 17248542881) (lf 139103053766869) (lf 3277077))))) (node (node (node (node (node (lf 548899) (lf 3490073) (lf 548899) (lf 548899)) (node (lf 99517413499043) (lf 117659019165736) (lf 99517413499043) (lf 99517413499043)) (lf 12416589985) (lf 139103322218709)) (node (node (lf 270353) (lf 3375433) (lf 270353) (lf 270353)) (node (lf 129205167055019) (lf 128658296356966) (lf 129205167055019) (lf 129205167055019)) (lf 58829979639883) (lf 141302345441489)) (node (node (lf 963857191877664902) (lf 3375481) (lf 963857191877664902) (lf 963857191877664902)) (lf 12148170899) (lf 5839167571) (lf 1639378441197944876)) (node (node (lf 12684861589) (lf 1105992) (lf 12684861589) (lf 12684861589)) (lf 94905178124557991190806554) (lf 123709622509721) (lf 140754468700348))) (node (node (node (lf 1351813) (lf 3309861) (lf 1351813) (lf 1351813)) (node (lf 6912532515) (lf 136351522422836) (lf 6912532515) (lf 6912532515)) (lf 6644392003) (lf 53332690001999)) (node (node (lf 10134659219) (lf 3490133) (lf 10134659219) (lf 10134659219)) (lf 11879686315) (lf 1679437) (lf 1900740)) (node (node (lf 119309428007063) (lf 3383707) (lf 119309428007063) (lf 119309428007063)) (lf 103916265447589) (lf 14430134419) (lf 1144045712696983758)) (node (node (lf 10805829787) (lf 16912539772) (lf 10805829787) (lf 10805829787)) (lf 33539064504349) (lf 104576584825608357357961290) (lf 17249067257))) (node (node (node (lf 756683911430455428) (lf 3375413) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 10920724719606218145828) (lf 15033172040) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 14295802051) (lf 140202699612375)) (node (node (lf 46731190542357) (lf 3318163) (lf 46731190542357) (lf 46731190542357)) (lf 11879702699) (lf 5436465223) (lf 131407277777063)) (node (node (lf 50031738707987) (lf 1089608) (lf 50031738707987) (lf 50031738707987)) (lf 1396149972701069334) (lf 121510330785941) (lf 1666398938913718322)) (node (node (lf 10625756950164884652048) (lf 14362484822) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 139100906021021) (lf 999920078253867162) (lf 3416479))) (node (node (node (lf 385055) (lf 3522875) (lf 385055) (lf 385055)) (node (lf 8560118009301034123428) (lf 126458199326806) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 127008023044291) (lf 53332555735073)) (node (node (lf 7822122132367603810436) (lf 3391851) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11879702701) (lf 16040845519) (lf 61030076801099)) (node (node (lf 1946378261) (lf 16912523388) (lf 1946378261) (lf 1946378261)) (lf 136901614280873) (lf 1540278906820018198) (lf 1153058409375531192)) (node (node (lf 6644129827) (lf 98966247473176) (lf 6644129827) (lf 6644129827)) (lf 17114325167) (lf 68725987057741) (lf 3211535)))) (node (node (node (node (lf 1597575) (lf 3244315) (lf 1597575) (lf 1597575)) (node (lf 11611218085) (lf 128654135607336) (lf 11611218085) (lf 11611218085)) (lf 1153025970829459616) (lf 139103053717709)) (node (node (lf 1319057) (lf 3490121) (lf 1319057) (lf 1319057)) (node (lf 1053944579064430763) (lf 136355146301546) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 120410416455883) (lf 8302034753247350751392)) (node (node (lf 13745439023113) (lf 3473785) (lf 13745439023113) (lf 13745439023113)) (lf 1482805) (lf 6107619411) (lf 7449960495)) (node (node (lf 1302559) (lf 14362402902) (lf 1302559) (lf 1302559)) (lf 103916399583387) (lf 136903762026649) (lf 141304358887615))) (node (node (node (lf 188423) (lf 3424553) (lf 188423) (lf 188423)) (node (lf 127004935774371) (lf 116560715481146) (lf 127004935774371) (lf 127004935774371)) (lf 14161584323) (lf 12913153249393756454942)) (node (node (lf 10403111059) (lf 3424599) (lf 10403111059) (lf 10403111059)) (lf 12685025453) (lf 6241787981) (lf 15570862244)) (node (node (lf 7969714099905612644488) (lf 1187845) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846777897163571364) (lf 1744981) (lf 1144045712428351662)) (node (node (lf 10671579287) (lf 10201735192) (lf 10671579287) (lf 10671579287)) (lf 68723570810925) (lf 104576584816600607743361050) (lf 17249050849))) (node (node (node (lf 9887797121271134814212) (lf 3506485) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10920724719606218129416) (lf 16912449608) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 47833655337027) (lf 140202699579599)) (node (node (lf 83418980732527781374738436) (lf 3440993) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11745452199) (lf 6375989323) (lf 127558852591782)) (node (node (lf 120407194837147) (lf 14362386518) (lf 120407194837147) (lf 120407194837147)) (lf 8120639541) (lf 119311307415701) (lf 3080313)) (node (node (lf 15100813471) (lf 15033573472) (lf 15100813471) (lf 15100813471)) (lf 16980091053) (lf 1810525) (lf 3547567))) (node (node (node (lf 1302673) (lf 3309887) (lf 1302673) (lf 1302673)) (node (lf 1400875) (lf 17047404630) (lf 1400875) (lf 1400875)) (lf 1035945575395639430) (lf 1585320401457250336)) (node (node (lf 2080579607) (lf 3375473) (lf 2080579607) (lf 2080579607)) (lf 1466419) (lf 53331750412361) (lf 15973834954)) (node (node (lf 4093911069) (lf 1187847) (lf 4093911069) (lf 4093911069)) (lf 16711622809) (lf 119311441748167) (lf 8255266907)) (node (node (lf 12013838499) (lf 117657945423896) (lf 12013838499) (lf 12013838499)) (lf 1144019321196232862) (lf 105180088500219139439820828) (lf 3326223)))) (node (node (node (node (lf 873787397950718084) (lf 3211553) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 102266661453876) (lf 1368103) (lf 1368103)) (lf 1597507) (lf 9298167940976811344028)) (node (node (lf 1543675923) (lf 3244363) (lf 1543675923) (lf 1543675923)) (node (lf 3020251173) (lf 17047683192) (lf 3020251173) (lf 3020251173)) (lf 129207314784459) (lf 9445746396616225063072)) (node (node (lf 10330428900450345598996) (lf 3219847) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11363464596172608782356) (lf 6107586579) (lf 13503516619794991923246)) (node (node (lf 6375612447) (lf 15033491552) (lf 6375612447) (lf 6375612447)) (lf 102816351084699) (lf 9150593986187843240088) (lf 140754603065534))) (node (node (node (lf 1237127) (lf 3162411) (lf 1237127) (lf 1237127)) (node (lf 1035920284480454790) (lf 126456320278586) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1613893) (lf 140202833862875)) (node (node (lf 14161240211) (lf 3359067) (lf 14161240211) (lf 14161240211)) (lf 3288719399) (lf 761933) (lf 56631493189671)) (node (node (lf 7969822190145161560200) (lf 10201636888) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 846777897163456660) (lf 1531274456545771588) (lf 663601)) (node (node (lf 14966579351) (lf 12080783412) (lf 14966579351) (lf 14966579351)) (lf 12685107381) (lf 122610379350171) (lf 3187075))) (node (node (node (lf 1417373) (lf 3424567) (lf 1417373) (lf 1417373)) (node (lf 97318121824393) (lf 123159530176596) (lf 97318121824393) (lf 97318121824393)) (lf 56630687899719) (lf 9371954918371161194654)) (node (node (lf 99516339626131) (lf 3228003) (lf 99516339626131) (lf 99516339626131)) (lf 16040452263) (lf 14027448519) (lf 15638257833)) (node (node (lf 102815008776339) (lf 15033475168) (lf 102815008776339) (lf 102815008776339)) (lf 31339638497305) (lf 972894631594852500) (lf 25233924152)) (node (node (lf 15100813465) (lf 15704662122) (lf 15100813465) (lf 15100813465)) (lf 9298010295745849426076) (lf 53332555816989) (lf 3227913))) (node (node (node (lf 1433735) (lf 3178821) (lf 1433735) (lf 1433735)) (node (lf 10994736874783114616866) (lf 136354072559706) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1477224663142154308) (lf 123710025212065)) (node (node (lf 5838725143) (lf 3482023) (lf 5838725143) (lf 5838725143)) (lf 3557187603) (lf 5436448841) (lf 130857655943338)) (node (node (lf 6241624093) (lf 10201653272) (lf 6241624093) (lf 6241624093)) (lf 34638710399019) (lf 999917878962176150) (lf 8389615709)) (node (node (lf 801734203301724323) (lf 128653061865496) (lf 801734203301724323) (lf 801734203301724323)) (lf 12819308705) (lf 139103322218715) (lf 3522835)))) (node (node (node (node (lf 303109) (lf 3522851) (lf 303109) (lf 303109)) (node (lf 56628003282983) (lf 119858847760436) (lf 56628003282983) (lf 56628003282983)) (lf 6644342851) (lf 1826911)) (node (node (lf 1812127763) (lf 3375445) (lf 1812127763) (lf 1812127763)) (lf 401453) (lf 129207314768067) (lf 7181459523)) (node (node (lf 101715094462613) (lf 3441021) (lf 101715094462613) (lf 101715094462613)) (lf 101716973740197) (lf 14295916739) (lf 140203773485263)) (node (node (lf 4228112407) (lf 15704580202) (lf 4228112407) (lf 4228112407)) (lf 846779546229620890) (lf 1794139) (lf 141304359002361))) (node (node (node (lf 40134926082057) (lf 3359023) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663461) (lf 17047175226) (lf 26940786663461) (lf 26940786663461)) (lf 11953832472922519257092) (lf 123710025162911)) (node (node (lf 46730922074131) (lf 3342685) (lf 46730922074131) (lf 46730922074131)) (lf 4228243495) (lf 14832771277) (lf 13208364209366475784230)) (node (node (lf 50031738724379) (lf 12080685108) (lf 50031738724379) (lf 50031738724379)) (lf 1396149973103820838) (lf 1531274456545656852) (lf 1007667)) (node (node (lf 53328528793629) (lf 1187912) (lf 53328528793629) (lf 53328528793629)) (lf 103916399665325) (lf 122610245066907) (lf 3260675))) (node (node (node (lf 253969) (lf 3359035) (lf 253969) (lf 253969)) (node (lf 128104447385737) (lf 138552693194836) (lf 128104447385737) (lf 128104447385737)) (lf 98531217785703672605851654) (lf 1843297)) (node (node (lf 117108525703317) (lf 3424615) (lf 117108525703317) (lf 117108525703317)) (lf 3288719401) (lf 14966972619) (lf 1925227)) (node (node (lf 837756402579759250) (lf 15704563818) (lf 837756402579759250) (lf 837756402579759250)) (lf 12416622761) (lf 52232641372183) (lf 140754200363224)) (node (node (lf 2885984291) (lf 16912621692) (lf 2885984291) (lf 2885984291)) (lf 1432179320012783646) (lf 68725718605853) (lf 3260685))) (node (node (node (lf 1695919) (lf 3162439) (lf 1695919) (lf 1695919)) (node (lf 129204227498147) (lf 128657893703776) (lf 129204227498147) (lf 129204227498147)) (lf 1477224663142137864) (lf 141302345474265)) (node (node (lf 118208171548823) (lf 3473779) (lf 118208171548823) (lf 118208171548823)) (lf 3959840803) (lf 114912791199888) (lf 8389484621)) (node (node (lf 14832345243) (lf 12080701492) (lf 14832345243) (lf 14832345243)) (lf 94905178124558541550665770) (lf 123709622509781) (lf 141304224522429)) (node (node (lf 10773096719422698307588) (lf 98967321215016) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 12685090977) (lf 121510733455517) (lf 3162391))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3522841) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11611185315) (lf 119858042454056) (lf 11611185315) (lf 11611185315)) (lf 17248493745) (lf 123709890928797)) (node (node (lf 401425) (lf 3408201) (lf 401425) (lf 401425)) (node (lf 129205167022243) (lf 136354877866086) (lf 129205167022243) (lf 129205167022243)) (lf 58829979607107) (lf 123709622460577)) (node (node (lf 963857191810515078) (lf 3408249) (lf 963857191810515078) (lf 963857191810515078)) (lf 12550824099) (lf 6107603027) (lf 1957999)) (node (node (lf 14832345237) (lf 14227767303) (lf 14832345237) (lf 14832345237)) (lf 105016045559987) (lf 136903762043033) (lf 16980345020))) (node (node (node (lf 1613957) (lf 3227943) (lf 1613957) (lf 1613957)) (node (lf 6912598055) (lf 138550545711156) (lf 6912598055) (lf 6912598055)) (lf 97322144410151951708749891) (lf 53332690001951)) (node (node (lf 10403094675) (lf 3539285) (lf 10403094675) (lf 10403094675)) (lf 11611234469) (lf 5436448843) (lf 1900708)) (node (node (lf 119307817394325) (lf 57349) (lf 119307817394325) (lf 119307817394325)) (lf 103916265447573) (lf 14698569923) (lf 1144045712696983726)) (node (node (lf 10805829783) (lf 2080775) (lf 10805829783) (lf 10805829783)) (lf 68723570860085) (lf 104575551798932480008470554) (lf 17249067233))) (node (node (node (lf 237585) (lf 3391797) (lf 237585) (lf 237585)) (node (lf 10920688686960707141640) (lf 15435874376) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 14295867589) (lf 122610245099679)) (node (node (lf 46732801155093) (lf 3342687) (lf 46732801155093) (lf 46732801155093)) (lf 11879702695) (lf 6376005711) (lf 128108608413863)) (node (node (lf 10404224882845128286226) (lf 14227767301) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1515577) (lf 117112149942421) (lf 1728691)) (node (node (lf 88521357631641) (lf 14630469649) (lf 88521357631641) (lf 88521357631641)) (lf 12685058221) (lf 999920078253801626) (lf 3449251))) (node (node (node (lf 647199) (lf 3277117) (lf 647199) (lf 647199)) (node (lf 8560118005452542083208) (lf 128657222615126) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 127008023109831) (lf 1585320401457348688)) (node (node (lf 7822230220957683957892) (lf 3309933) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11879702697) (lf 8781650092566125297862) (lf 58830516477995)) (node (node (lf 4093878299) (lf 2080773) (lf 4093878299) (lf 4093878299)) (lf 136901614280857) (lf 1540282755446259734) (lf 8389615723)) (node (node (lf 87650737709102135901454371) (lf 102264782405656) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 17114325151) (lf 68725987057693) (lf 3244303)))) (node (node (node (node (lf 1335443) (lf 3277083) (lf 1335443) (lf 1335443)) (node (lf 12148088997) (lf 136350717116456) (lf 12148088997) (lf 12148088997)) (lf 1153025970829394080) (lf 139103053717661)) (node (node (lf 1450129) (lf 3539273) (lf 1450129) (lf 1450129)) (node (lf 1053944578930204834) (lf 138554169589866) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 129206509478091) (lf 9445746397716005191840)) (node (node (lf 18143619768329) (lf 3506553) (lf 18143619768329) (lf 18143619768329)) (lf 33538661834773) (lf 5839151171) (lf 7449927759)) (node (node (lf 2214846491) (lf 14630469639) (lf 2214846491) (lf 2214846491)) (lf 105015911276715) (lf 136904298930329) (lf 141304358756543))) (node (node (node (lf 319495) (lf 3457321) (lf 319495) (lf 319495)) (node (lf 127005338443943) (lf 117660227125306) (lf 127005338443943) (lf 127005338443943)) (lf 13624729795) (lf 12913148743045081579550)) (node (node (lf 12013723795) (lf 3473751) (lf 12013723795) (lf 12013723795)) (lf 12684992677) (lf 663629) (lf 1892455)) (node (node (lf 7969822190145161576596) (lf 1089553) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 846777897163571348) (lf 51132995625029) (lf 909393)) (node (node (lf 12819095707) (lf 11274616849) (lf 12819095707) (lf 12819095707)) (lf 68723570810909) (lf 104576584825607806998102042) (lf 17249018081))) (node (node (node (lf 1286289) (lf 3522869) (lf 1286289) (lf 1286289)) (node (lf 97318121824421) (lf 2080840) (lf 97318121824421) (lf 97318121824421)) (lf 56629748359235) (lf 140202699579551)) (node (node (lf 86321931657363) (lf 3473761) (lf 86321931657363) (lf 86321931657363)) (lf 12819226795) (lf 6375989319) (lf 1071984270166769830)) (node (node (lf 102814874558611) (lf 14630469637) (lf 102814874558611) (lf 102814874558611)) (lf 3825541145) (lf 121510330671253) (lf 25233924152)) (node (node (lf 10805813401) (lf 15435874321) (lf 10805813401) (lf 10805813401)) (lf 16980091037) (lf 53332555817045) (lf 3383707))) (node (node (node (lf 1433745) (lf 3350935) (lf 1433745) (lf 1433745)) (node (lf 58827831877675) (lf 123159932829786) (lf 58827831877675) (lf 58827831877675)) (lf 1035945575865442438) (lf 1585320401323032608)) (node (node (lf 47830836387863) (lf 3408241) (lf 47830836387863) (lf 47830836387863)) (lf 434227) (lf 5436465225) (lf 15973834922)) (node (node (lf 6241394717) (lf 1105937) (lf 6241394717) (lf 6241394717)) (lf 136901614182553) (lf 122610110881991) (lf 8255266875)) (node (node (lf 11476983971) (lf 119856968712216) (lf 11476983971) (lf 11476983971)) (lf 12819341497) (lf 105181121517887267174711324) (lf 3358995)))) (node (node (node (node (lf 1089541) (lf 3277089) (lf 1089541) (lf 1089541)) (node (lf 2751782947) (lf 12080185396) (lf 2751782947) (lf 2751782947)) (lf 4765294659) (lf 9298167940976811278492)) (node (node (lf 1812111379) (lf 3342667) (lf 1812111379) (lf 1812111379)) (node (lf 4094009387) (lf 17047715964) (lf 4094009387) (lf 4094009387)) (lf 120410416439491) (lf 7181492323)) (node (node (lf 10330428896601853558792) (lf 3375485) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11363446580124630417428) (lf 102157552558725185994768402) (lf 140203773485287)) (node (node (lf 2080595991) (lf 15435874311) (lf 2080595991) (lf 2080595991)) (lf 855787295844221098) (lf 1117012018962530456) (lf 140754602934462))) (node (node (node (lf 1368199) (lf 3195179) (lf 1368199) (lf 1368199)) (node (lf 1035923583082487942) (lf 128655343566906) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 46734143692867) (lf 123710025195679)) (node (node (lf 7748434236364146507923) (lf 3391835) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228259887) (lf 13758980293) (lf 61029808136231)) (node (node (lf 1269787) (lf 11274616837) (lf 1269787) (lf 1269787)) (lf 4228325415) (lf 1531274456545771540) (lf 202317522141232)) (node (node (lf 14966841503) (lf 12482723857) (lf 14966841503) (lf 14966841503)) (lf 12685107373) (lf 121510733439131) (lf 3195139))) (node (node (node (lf 1679517) (lf 3473719) (lf 1679517) (lf 1679517)) (node (lf 128105521160359) (lf 126458065109076) (lf 128105521160359) (lf 128105521160359)) (lf 56630687883331) (lf 9371954918371161129118)) (node (node (lf 117108525670547) (lf 3342691) (lf 117108525670547) (lf 117108525670547)) (lf 16040583343) (lf 14966989007) (lf 136904835915945)) (node (node (lf 120407194820755) (lf 15435874309) (lf 120407194820755) (lf 120407194820755)) (lf 66524279119913) (lf 990909030104334484) (lf 141303956185305)) (node (node (lf 8264866511433774596240) (lf 16643981329) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1564735) (lf 51133398294605) (lf 3178765))) (node (node (node (lf 1695879) (lf 3195205) (lf 1695879) (lf 1695879)) (node (lf 102816082665643) (lf 138553095848026) (lf 102816082665643) (lf 102816082665643)) (lf 12101424440460528091144) (lf 141302345490649)) (node (node (lf 84023517438318590189256710) (lf 3359091) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 483379) (lf 6510223437) (lf 1024107)) (node (node (lf 10805813403) (lf 11274616839) (lf 10805813403) (lf 10805813403)) (lf 34638710399003) (lf 972895731106496662) (lf 8389615677)) (node (node (lf 1351717) (lf 136349643374616) (lf 1351717) (lf 1351717)) (lf 17248542905) (lf 123709890977949) (lf 3178773)))) (node (node (node (node (lf 565253) (lf 3178789) (lf 565253) (lf 565253)) (node (lf 6912548903) (lf 123157382692916) (lf 6912548903) (lf 6912548903)) (lf 5033746499) (lf 53332690034775)) (node (node (lf 5570224147) (lf 3391829) (lf 5570224147) (lf 5570224147)) (lf 4094009381) (lf 981897982156300482) (lf 7181459491)) (node (node (lf 119307280507029) (lf 3473789) (lf 119307280507029) (lf 119307280507029)) (lf 103915996995749) (lf 14295916691) (lf 140203773485231)) (node (node (lf 6375596055) (lf 16643981319) (lf 6375596055) (lf 6375596055)) (lf 855786745484361882) (lf 52233044189267) (lf 141304359002337))) (node (node (node (lf 79790579942186610048679940) (lf 3178801) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 22542605918217) (lf 14227767368) (lf 22542605918217) (lf 22542605918217)) (lf 11953868503918561476612) (lf 140202833862863)) (node (node (lf 46731190509587) (lf 3162463) (lf 46731190509587) (lf 46731190509587)) (lf 7449468967) (lf 14832738501) (lf 1612345298024710182)) (node (node (lf 32437673615379) (lf 12482723845) (lf 32437673615379) (lf 32437673615379)) (lf 1396149973103820822) (lf 121510599237843) (lf 811091)) (node (node (lf 53328528793625) (lf 14227767313) (lf 53328528793625) (lf 53328528793625)) (lf 103916399665309) (lf 122610245001371) (lf 3293443))) (node (node (node (lf 385041) (lf 3391803) (lf 385041) (lf 385041)) (node (lf 128105521225897) (lf 17047388244) (lf 128105521225897) (lf 128105521225897)) (lf 98531217821735768159698950) (lf 53332690051153)) (node (node (lf 117110136316053) (lf 3457383) (lf 117110136316053) (lf 117110136316053)) (lf 3288703017) (lf 16040714443) (lf 7449960547)) (node (node (lf 981871590655615122) (lf 16643981317) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416622745) (lf 1540282755446358086) (lf 140754200363192)) (node (node (lf 6644080675) (lf 2080785) (lf 6644080675) (lf 6644080675)) (lf 12819325103) (lf 53332555767885) (lf 3293453))) (node (node (node (lf 927837191354318982) (lf 3211591) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167038635) (lf 136354475212896) (lf 129205167038635) (lf 129205167038635)) (lf 1663051) (lf 141302345474257)) (node (node (lf 118208171532435) (lf 3506547) (lf 118208171532435) (lf 118208171532435)) (lf 3959840787) (lf 123159329751184) (lf 8389484589)) (node (node (lf 10805813397) (lf 12482723847) (lf 10805813397) (lf 10805813397)) (lf 94905178124558541550665754) (lf 136903762043093) (lf 17181941980)) (node (node (lf 95119098552483) (lf 102265856147496) (lf 95119098552483) (lf 95119098552483)) (lf 17248526521) (lf 139103053766861) (lf 3211543))))))
set_option maxRecDepth 524288 in
private def p2471399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbbc59c87c910962d2a59cc5190aee112c00f801916712ffe214846a97fb0bbc18b4bfb87821e1a5fcc15b073d20ce12487cd8f9a20ca416c90b10592fde558877a97eb016c5f9c4470d552ac6558884897e32f444a34bef8c9a2fb6390879297d70b4c03f4be78f8e2332402c8050f962f9a5f4c3610ec12f9e487875097cb246c4234be3803e00645b14be18c6215d25a5c01d00362d2c3b0478987961e225efcabf10552f764878bdb91a620125ecc7c712112026489880897af17343c1c3a10f052f561808398901724544054bd386561aaa5e8c01f00362f2a5e7c90d15fe1aea5e6c44700b52f2e28285389793212c124882f8f9220ba5e3c79f0efd2f163218bc38936172a5e0c3bb0f012efe2f0853c977b1e945ddc6d706d61d7a5dcc36b176f1b643af4bb58c1a1dfa5d9c75317631dec5d7c907175b246c48c4bab8b062ea63d7875c974f15fc3b14ba58afe1d8259bc01f00362cda5d1c57f0eb92e863698762973f1e945cec3610ebd2e6e28c857697330f8c55c4b978f8a236a5cac5190afa18ec2ba4b4f969e09225abcb57105d2e4e323857a9723083c1964b8f87821e025aac33d16aa21425c6c20f0d4d2e1628d8b8497172ccc1894b89893a172a5c3c7ab0f012e162f885c4909f1f344274b83878a1e1a5c0c89f0f8a2dfe483875096fb0f3402d4b7b8ea6241c5bcc91b108e0c5a5bbc7cb11492dd63d5876096e7112c2bb4b718f4a259a5b7c31716db22945b5c8d310992da64438b679236227a5b2c3650ec509961ae820f04c92d8e27c847c96c31ae45afcb2712092d76322857a96b7174c3bd4b5991162d5e47a890c96ab1f3c4828750904f240c413485d8f9e21725a9c2f116a3007400d8316969f2cd44174b4d968e20c25a5c361062e24ea5a4c6d30eb92d1e3e5888c968b18143bf4b4388b2157c26986b8968301ac22f87e71103240c4404b3f8d2e1d1259ec45508f12cee286862908b2157a59cc88b08f2250a59bc5070a712cd63e4890d0ea52cce3a98b05960a211a598c3cb08252cbe3d08b2d87961e02595c2f1074e0c4a594c6990a1e1d12593c92511b12c9625f805a9647062430b84b90de52c863d18b1f8b1e1d8258ec7010e06013258dc4b90efd2c6628c857f0ae92c5e448891310e92b6e2718ada962b1c8c271807e96270a1c37a4adb85ae01fa569cad314fa1d9c5408a8315b62c463d0877e961b1c2453d4b0b8e8e0e2c2e24adb95a629f4541876715021db453789cd132a25542ff860100b60f0c56d8b0d16222c2c3cb4b1195ce16d4587c27707352c361f583e900fd2c2e5698a7d0ece2a043d08a8295b72b6c184899512aa0c1c00a874715a629f43b68a6f0ece2a045418649092e172c1c88b098f421e5a56dcad314fa1d9c540876d14de17fc4e689550c02016c1e18adb160e0e6257ec535089610d42194adb95fa2b4c53e876715021db453785ff139a2554300805b07862a0c4ca83e915ce2b6c1ce8b078b6e1d22582c91b120d2c0e07a80f3156d2c0642b8aff91ea237a56dc27b07262b6c2e54afd95a629f43b38a810eda29bc2ff89cd12aa180402d83c3150616e457dc3e307312b4e5698a8295f302bc3a44af587d6193c3cd4ae981720c5a569c3e315a62ba457a8a810dd61e843ca4af595d22b4c142828704fe27344ca89550ed22a0c537849d0936125456d801500fe016c57a815b06120fac0c4839895ef0e640db85c495eb2ba45698285050e27344ca89550ed22a0c537849d15ce0054579c15b0b892bc6078833e95df087c19e4aeb8ac614dc570cae111512ba64aa899515a60a1c5758adb14de1da45408a8315d22bb2575cad315d60e543a44aeb95d22bac2e58a6f15061da45408aed8f421e02575cae915a60a145758a6f0ed22a0c54086ed0f161e02575c9cd132a2b9c5414ae995a60a1414389cd132a25541c68a8307762a043b48a6f15b6172c573c64b0c9201fa572c7c5108e0c52571c0c10a6d2b863e7889c95bf1aac35286d904252b763e788a90abd2b6e294852700292b662ff805a95a726544e68a8315a62b443774ad395062b4c4ca895507d60e6c1cf83070612005437989cd12aa12742498a6f0ed22a041e283c300b52b56183830900292b4e4e6899515a605643778ad115052b4e56a8ad306120e5c1f18a8295a726544aa8ad3158e00541838ad895a72b4c0af817d14de1da43c38a8095a72a0c5698a7f12aa265439c83eb036206b41cb86f30dde1d1c18383010e0e1c5c00a8a1f14f610bc1a6857b0e9e298c48287cf11b21ae422a8a4495a725544ca8ad9060e0e4400a8ac714de2b6c3b481b115062b4c5404ad9872e2b643774adb94de057c3b4817d15062a043ce878295b306bc4e6899505ae01fc56bc4df0de52b56537876907762a02569c79d0f2d2b4638f871d00fd1f963f28acf809a1ee63dc87d8959b1c2435d4acb8f6a0304564c7b3000d2b1e24e86f2958b0324561c007009a1ecc48987d69583241455fc92510a12af61e187869577126c32485c295730c041da8398956f08941138ab5800e01ac3db89150fc92ace3f2806a95631f1c48e4aaf91ee24944824aad88561bb2555c5230a4a0052554c22d0d992a9e1898aa583ee1aaa551c4450d552a8610483050646005454fc4450aa92a763a3851d0a3e037c00a8a9b84020cc254cc0df0aa9) (q (ReplayFast.packedGroup 6 0x2144492880298ef25b44968081017a03145614c75878226e4639c76f05ee1d12638c79d0efd31be2fd877e8f6f24543db47e58fca01aa636c0f10ac931ae606847498d30bbc19f4c6791b231963e789050e99318e06183149797031c5e54c6192da24b404080eb01da2ada3ebc7d70099317e5d7875098bb0f8c2074c598a0a3156063853698a70d643a84ac98f6a2b22627c4550abd31263a680c7188f243c5bb8536987f031c18a4bc58a422f12243c26f04e616a42d2813d028a121c2418ac29123244c4484c3b8a3617125dac781176a2df261bc0af02012df61e78b7c986b30d4304877e986b1dfc3c0860b16f930c658d849e982b1e4c3cb83e715b5301e25f844897e3023404889c5139a160c3494b4b8efe1e041e68936966b0d5401e811a95b329b42bf8a5e953b069c0d9840e926f180456c47c996962a7449b835116962ccc3e48c5b12751f265a58b35100a24cc5a587c912962a744a18c47128e03a400b8929125a01141af80df0262162c61d89528f932a7449b8b4b17e22d2c4a1874d182a201449980e9003e006c00c8907121a1f143e4889f111611e42258b9b128e14e429e8b370a06253c2bd8631180e254a5f8c93b06ae31525cdc58117352a765f88b4b189e250c61b894b16962014499874d18a6241c484890d0aba1f143e387c9113e23344458bd1128e30d454e4bf1969630c44a18b4b186e252c4028933188e251c3a9890d0f92222c5f88c358b1631225f8cb4b003e00643aa8907121224343e287c70f92227c466888b08f215745f88a9d900a24cc1b180e91252005c06f8a9d025e154c0dd81d50b9a30d261bcb4b187e313c4028933186e16144a98581128e30545a5801f00361d3448387c5113e301c29e4c3f900a24cc61f8c37969630dc49d834d18b230de5a580e9003e006c62e8c37128d317662e8805126603a44968929002e037c54e812f0aa615540c184bf00b6082c1e3833498bb2d2c4028933068e0d8c6184c5b803a006c5fe4c59927631566098b4a987b080c3534c15969630544a38c3d129631545e84c3d969620144998c590b0a250c4a98c3d0e9931665a58c15128e03a400f801b186f30dc2bb850318af14e462ac89f0f8a3136483874c986f250c2258c52982b30545a58c3716961d344028933189a250c2c58c3d12a5314e00f80191895314647a888a989b2d2c60a8c4d189f0d3449d4c4d868e201449980e9125a24a400b80df153a04bc2aa8553030612fc02d820b08060cd2625c47911161f24486874c986f0d4449b4c1596963054618cc13127530565a588051266007c00d8c370e7630c43a88907121a1f143e4889f111614e460a4c31986e1cec5a58805126603a44968929003e006c00b8751120e24343e287c9113e222c29c894701be30c4098812f1286011454e85530d0631265f18952988f2e045e84c458c3e19aa621c4450d49310610486a6986f30dc5a58805126631043a88907121a1f143e4889f11162f4460ac9470b16305259ec01f00322cf2620c8051266252c61fc5851286254c5a58751187b24343e48c3b91162f8a61ccb67120d30de6188b4b100a24cc074892d1252005c3a8890712121f143e3889f1232233461b8bd1128e037c098812f008a2a742aa85530b9a12fc0c1805b04160cd41d083d10ef6258a61bc0e9003e006c4a58c37128e14e459b8503129e15d43228966986f201449980e901be146409785530aea06ec2e686750c3a30d6335895298670abc02d4c31900a0d7c4994c2d86da1d82604c3670ec12dc61b3875e9697257c5a58b71100a24cc602801f003216342c78587128e250c4a9894b18122f425bcc5870ec52dc65b8895e9697257c5a58b7898030e843c04b79900a24cc5bc894b06da007c00c87610b1e30044a18c0912a530062c68bf096f320144998587185a1d825a5c95f16f2300449d8b4b128530be3e2884716552de63d789529697007400d82ef16f22d2a616c80506da24ca613c90b115930066138b7117d22014499858d0b1e251c4a18c0112a52b86570855e985724944544c2997ce199a600cc0117a1309e4a5880512660d9c2c38b710ec130960dd8132900b03c44024c238fd223a44354c2187a21e0260fc697183b115435c4c1b86021d2260bc5fb0f0d304e00e801b05de2dea59cc5030af520160748b3912be305c4b383531296006c00c8805023606ec60989530ea22e544a3863b003e006c00c8907121a1f143e4889f1116306a609c3530ea224343e4888b182522fe48988be983714e429e89430a0617342bd8691089613a423b4c1995561d2260bcb3912be0d4c3a8890d0f92222c4b387a7182b254c609cbe312852efe00f801b177d2e4618083b506591fb61ae8b908f8701ac3e187ec967303c459c4c11874e0dfa607c4f90cd9303646c89251109302e286861f0b512f862908be09673252c59c8b71068e1d7c605893b06aa1b6449b4c0b980a250c2bf89470b06254c00f801b0032301c29e8c09913e1f144438b62980f17342f0878912c530161a3876098072f9c4444b3992962dc459c85830afe254c4a389431802007c00d853d0b9a17843bf89629803227c3e28b4b910e2f8a59ccb71129603a459c89668ccb199423e4b3997d224ec177801f003a006c59c8947062e21343e588a5166e14e44a785030c8a15d259ccbe91276) (ReplayFast.packedGroup 6 0x41632d8cc113b21e9467a89dd0f962714082861d0b9a1f1c1eb83e313721dac17b87c519fa1dec4da83a106c2334a3e2c91712321f3c3e28851119633cc3b08589137a33144e64cf3868e0db4647cc8f067d1f1e3e589c50cb633044ec87a519ea023c0468051009e1044207834706c20dac1b683a107aa26d44d889ad05de03c46798917123a1f3c3e3885110920d04189821f03ee274467fc6d30d4d33ce1d0810519ea27742e6877b0ece1da44ea89c90b6633e41c486f299831f2c4e28cf513ba33044d68cbf120a1f3c454885112121f1c48e865b0c3a1734047808d19360d4c078873b0e8614343bd833f13920e8437b83d70b6633fa669c08f011a10243c7841299833304082861d0b9a023404580df06be33cc09a4cc1936a334c32d85cd19ea277457e89070f8a246467e89b907c60414047808d0be219cc4e4840f0ed23302669c5cd0c3a334a67fc9d5081e1e2c3764cfd8ed60e9c3bd4cfb869a26d267cc51b0e9133de61588c8991b32344dc4cf58f960414038806d0bf61814329465b8f960414038806d0cb217c432d4cf38ce2334e66989cc99e31d0435d4cef80da25c408e80a5020133b649288ec99d71cb437647cb8f962782674c08d01160d1c1a68353136a26b42c08ce781be04d2671c6f713a933565d688ca8f97013c029863b0c8a185c4e681050c3a17343e58cd499c327545b9c7090d2e1ae2415c72f0ccd1f2e3ce857f0eba1f2c36c89b08f971e742bf8761068e18ec4e68519009e24c467189d117d226f44da84f906da26b410f82ef007a1f2c12481f710561f3c4428ce0905701c44b88851068203a42bb8bff0d551f2e41588310f9e1f2c428888d068211ec0748b7299cb0bbc1894ce38f3a15fc5a44ce188fa11ec21a844b0aaa15dc05280e299b7232c46687c50f8e211c444831708fa02e466d4cdf8e0e1e5266ec0d90665336e21a8554820b014c027810513c218ec32286129813161c6044cd98da61cb266bcb27113933564ec8cd3937a33466628be70e99333e06383169993087c35d4cc589f2199a5cbc21f0e8a1aec5cb88f898e7242c42a48dd9216237257ec34d0ea11ed60638595988e1d4a192c08f011a0d1c598410580e201b40828cc50cb10416029804f020a186c31a8618820b01b40388cc50ca616cc4e089c5139a0414192861d0b9a25c44988cc9199e27642ca8cd10f6a0c1400a810715fa1d44047808d01160d1c09583210f42104a3dac9b50212276430e85cd12e224c41a6875115fa2b543da4afd8a0a241448387cf0f8a22a444f8afd0abd1ed64ec89b5069a141430e85cd00de01444dc82890ea224143da87cf11ee31cc37989d498e71a7c6394cd1998a04142ca8109138227644e289cd0c3a17340ec8303136a0d343a887b5936a14144b6892d0102241448389090f9e1f143e388a9113e23342b1855f0a6a325404a80f5082e032400387b30f6a204c0e1866a999f27044e6808d011601b44b8804f12621e746678cd1001e0c0c07381070256164a668c79d0ebe271428289c500e225c402889310da6274423789bd08aa13e42af88a90f9e221423a8435086600541828ade999f1d6c2c98b7106de1a9c666c051126207b41094ccb9162234c42c4cc9864a1d22663c8ab123623e2662c6710209330e64d89ac997f0d4c3a841059382271465f89d9020a141430e85cd198626b4658c3530ea232c44824cc3811a022c099812d068e02e45c08c9497cf2f9c4844cbf80e201b4029804f197e19cc32c879d0c3532fe65f876099830e843bd4cbf938a270430e85cd197e0db44d64ae195c2325265fc36115d626d265dc8a90f9e23243354c8998020c52575c5051965041607489c1138a141430e85cd011a022c08289b515d627642b18cbb115202e406387cf135a24146444aeb9382173430e8105136a03a44e28505197e26b40638aea997f0234045806d12e2041c0528cbd86da04d2082c08d011601b44b88cbd197e27640828367026932fe07489c50a0a0234045806d12e2158c45487cf120a0414644cc89026932f607489c5017232ee2828aea864b01c40368053009e16c430c865b0c261e7c1928780995730ac48243278172031c19789b4864b16c4029804f0c2619c430c806d00e2196c3cf89c1138a18742e6808f011a32ac19389ad082232d445487cf113a0c9462c89b4864b141419288a90f9e227465cc535196f10d43554cb58a0a326a657c06d009e02d40af432793820234045806d12e20c9c6568cb4864f2714046808b00da25c465a8505011a022c05c8326995727044e285050c3a02340458cab135a32dc05c8cad064f3254193889d02661f3c0748cae996f0234045806d12e232d609680b1020d32b602789310156039a655ccad19562762659c0c7192a2274658c0f10f9e32be4548562995b0e841e589b506a603c417780c70ac6327e64f831499570fbc3b04ca98b9a1a42653c6350d2132962828534994713e4650c61f0ccd327e6158844993b14a40ae4c9b81e2158a64cc3a10f0d325e1b2875e992b141429b4aaf8e8a2abc3a94c9380a6013c2a58612992312842e54c8f81e226b2646c2f7067d322e22a86be99130d1c3a84c878a1e2b22642c6f713b931d60948c750665320e2e687869903087c35f4c7f8a12142c5614c7d8ea62b06560833e98f70c0c182801498f3))) (q (ReplayFast.packedGroup 6 0x1c5c3c94d418a7e1484082806d009e173437b89d51a8226d46a38301060a35240ae8b889a8f14fc6a1c5210e9135061a9874d120e246c4238919011e023417780c719fa0c544dc83a1081e0f8c4f04c8d991a277429f81051a86351c4e8874d0a4215cc2328905124a21446a0834d1a9226d26a0c6f713aa03a46a089e09a9324c44b88c7b0e91350638b879b07ae35026a3cd4301d232344ee853f0a4204142b989e11a921d3c4828d47124a1c1c428879b0f260f5c19f82f719ea26e26a4c10501220234027805319d2186c3d386929a8f112c357852100da25c448688f511be1bdc36089d5042a087c4d88d030a42023c045897100e203ec1b48263041e080c235874919a60c2a6a2c3690811350e29f8521020a15d2646cc8d13c135066a0833e991b041429f85210e9a241449288510aea03a46464d4185da1d22646c7a10f2e0c946464d3f88aa34f62af86b91a772bfc4574d3986161d22679ccf30ae92ba65ec87548a7f14fc0828091011a013c0298ae90c2e34c43494d3792e201c42354d3591ea222c23c4d338f5e1a4a698c7a713c134be3a48d2d83da1aaa574cae91a571e844f04ae995d204146934d2988fe1bb2693c79313c1349647a88f29a471d7468fc79d13c1347621a89bd17e3115427c847495d314fc082806f00a2013c498897100e2014c57489d91a3a347c39686d30d4a1a9c3ae8bf10f52184c2228543093e1d243798d2195aa0a2268fc79d0f021d841f787969a3b01bc038872b0e521e745a44ae995d22782685c74d187214d2574cae913a214fc4e4810501220234045804f00a634744e686130f421e043cb83a107960fbc1dd8325136a26e41788751120e246c4238313062a07dc05c86ab0d4e04d42a186c3135a15cc68589c495d314fc0828091011a01bc027807100a61abc3968ae90c2634763cf869295d301c4357853f139204144b885cd0c0a27344de8ae917fe150c2b989c519ef143430f8c7d88aa331467b855e95d326f43a586a50d561b6c0fb820f136a1d3466889070c3e246c4e288470a3233a43a4855505da2ba260cc3050e912fc60388053002607ac24f86f28c3314642b9453f93920414027805318fa197433e853f138a2fc42be85851382306430c4d1b841e1b543544b6b914a2dac18a4c19935a141c4ec85cd06a61d4c483891b113e14d421a87b5136a24c44b887810d560c7c1048c189927332c19f453f93c231f429f89d90b1e26b4029804f0b1218644e0867d020a17343cb83d7166226d463ac34b18e92cc6047808d06c22cc2295c00f002614aa63ac0f1018e0bbc64a833f0fcf2afc44e453f98fa19f4082804f00a61734649853f138218644e489e10c5618a428683250ea2241c4868905123623d4492889f11f2237c42888a9192a14d468d89d10f261e5c38b83d70fce0cfc17782f7136a2e3c4dc47e7939227543b68435017214344b6808d0116020449680e901e202544d6812b137a10dc63a8745067a1a7c00387bb12061f9c035821b136232be36a86a498eb2754037805105da1d0417782f70e9226d44dc8caf18ea0f041ce82090515346e1928d1b07ae1e643838d1d0aba0cee19d86c09a3b159422a89bc9a3725b4040892d1a3615941a1833f08ae0bec55b4d1b92da0204496855d137a10dc58186bf0e820cf268cc33f16060cf2594c7e700d514fe4e48c9313c218a463e850d0cfa041429f858b0c0a26b44ee876916521e4a630c4550ac92ca64de86f713aa1d34483891b120a2494454890d11ea237c47c87070e2e1d244e882ed08aa2ca43608c610ac9345e22a8c6c9a2b2d843a64d0d975e1d32649c9e118fa013c0298c931a1a18642c583531359343633e8325869a0c944da4c9398fa2724286867d020a023404585cd0ea2241c482891b124a227c454856301d2324c30289c1192a02e4686812b0f2e0fbc3c04d0d920a24944548cc2992727242868905124a22a463e804f00a618642c58cc298fb2724046808b009e014c2e689cd0c26185c6498c7d1a1a04ac2c0858d068e27144de89d90c3e2f9e5f38cc49a1b273463e85cd135a34344ec857f137a34444e24d138eb61042688c61f0a1a1f12456c8cd121622b464d4d0f81e22712686c9e1135a14fc4e681050b9a32fc4868909120a342c47a890b124a271444588cd10a226f42bd8ce909f2112c3d0866f08f61e5c0878c8d87ae0f8c6464d0b920a24944548d098a1a187c64d4c7d98fa2782683c06b0fd223a440b81c29a0730dc3a44c7d820a173468189b91a0e15fc4ec8ce901d21e843cb82f707ae31f25f3cbe70ea9341e4e2861f0a1a03a42b1865b13793416047808d07ae1042681c10507c62c1e583879691a3234c4684d0180da25c406f80d9020133d61f18b06998300440ad8c909853127c3764b07985233041cc8b07195e1d22660c7a7020a1e6c61487a1198133ce074833e99a71d1c6694cc192e224c456a8747020a014c027861b0c2e3304669c49d0b960e545634cc1860e25c44988ad50e8e01c403780510e520a2c1cd85b9088a1a94361843298530414038806f12e2014c028804f12621df4614874715aa0c1c180838b0f361e9c30b85cb093a10ac39486ab0d4a1b541094c298efa014c02787a70c3633e430b47cf811a022c1b3858d19cd1f2e2868c9a8f8f140c3a447c59936196e27c8c291159) (q (ReplayFast.packedGroup 6 0xb8448a88409b5724144928851121a23d446f83410d8236a6074844b0af1208638188209b4f0b641428cec90571c1c3d087a70f36297452a861d0c8a294c2e9882a8f730b8402687b9108121e648188789b4b06b42e54da3856e0ad419e4da1850a0e5a43bc91510ed367e52e83bb0c161e126cec1bb0811366e48a87d9163936660f881ef072d365e07889ea9b2b0a9c1cb4d938e0e1e6a6c8c2150681363e112869b0d7536363878711184701ac61183dc9b172f0452e4d8984fe0e6a555c7471556361e14383969b0b0c041cb48218fb2208458e81fd01860c5a6c1c3a11b0307dc1894d7f841e2e426bec6450f3535ee0d2817703ad35c66b886b899db1bdc52c48d999da23626bcc4990dd935de24c84329aeb23d438388df0d8135ce2868a529ae31cfc2b24d6f868e0d3450c8d6d876a1022445ca5f140608bc52b8755120a249445488511212242c466890d11ea237c44582cd05aa0acc10a89bf128e261c6b7870f1ada294422a86bf08f61cfc3a0856518da0cf40ce803f00d61f8c3e84d6d85aa0b4c6b6879a9adf237c35d86970dde29626b6c63b14aa1c1c4c489c10c9e193403f82d30f2a1914529861d198a174c3d08a5c9ad70b34377487d922621f26b4c4550e9a32ac2b34cf5923a23342f38cf50ef5359e168828a9acb1cf45c54d638c1e183402d460b8c12182c02d4d618c4a19b4262855e9abf0cc4196818501c9357647c87449ab72da423c4beb806e2faa6abc023004e15526aac5210b8934ce28c857f0aa5349e32787969a3f268403f4d1d836615ea681c0131a71331e2e285c7086212823f1c9130fc531d621584a098cb1d14663855e95430f8c3cd491998ca22a2452c2f106250c963d08324913f34ec2af488990aa14fc44485fb138222944e881050b9a27843ce87971a060f5c59883e3136a26e41788c75135a0db44de875f08aa1b644d8821f06921b04580833c911b1e743c94889820a22246aa8d02911322944e888550b9a227c29f85f1139a246428d893112e2222435286d90e921aac5508ccc911325b4040892d1a3a26f4446888911161154469890b11ea238446688af0d721b04662873f0d32189458185649a03087c360491993ba227c42a88a513a20414047808d0b9a15244de84551a021cec39f8d571a061ae446d891b1232349a680c8a513a2227c4de885508aa14fc2f889cd09f216344d6854913ba04142e68d1f123624646808d331aaf1d5c3524d558f4a2782699c4551a0634cc35c4d0191b2237c49288f5119222144578d009a67023c04687391a4f1dec1d086a51a471d6c2094d1f910e22ac4658d0188f61594087866e913f277442a88a513a20414048808d009e014c2e689c10c3614143d786930b1e26b44de84551a02340c35c86990d36227c48d88ab18d9227e44f85350a6e10ec3818c769a071c1c6934d018a0a237c47a88af18d9339614386f298f724c44b88c7a914b229408289e1191b1c5c642c7a50f25228648588a0960f127437648a58da627544528d23190922964528ad5990a2752452cd1f0da61d7c452836710aa156429f85f50bf6164a452c6d30ebe26d43c0834710aa14fc2fd89c10a0a17341d086a50d4e10d40fb8535114a234c4268ce490ab14fc082806d12e227142908c8d13b22b542c388551a0615ea42ac53f138a1484082874910aa172c6a78391160e2782674caa5062d215629f89c50a4221542fd806f00a224c44b8807100a610bc250844919d225c4038842f08d61b0c3524ad5820a14fc4e28c8d13b22154290857500da25c43d5876106da340a42ac855191a27644e2804f00a615fc2c1861a90ab27744e28c8d13b214fc29081050b9a15d40748d331a0226d46aa8ad5137233f448e890b10aa27846ab83d71ab31e943cb4d5785de0cfc1a38cef8f4a1d8256ac53f020a271429085750ae6023c046893112e22b5421784290b9615541c5839119de10226aac53f1a862712680c53f1a6632344ec8105138a14842ba806d12e21f3c6808c370aaa0d843b18d538d460cc2699c105191a2764048808d009e014c699861a9a571d0c29b4d219216222267ac16d0cd5323664689c495830bbc1a68ac090b721c442d4ce98e921bb4377849d03e63482670c011015a3242646c53f19c217ec4ee8ce313c233a44e8853f191a33842fd89dd0b021484082806d12e217346a38cf51372352c3a689071236352448c8cfd136933a629f8ce1191a17ec4ee85490a4217343a68907120a246c492891910a2278469583d707c626e467482f719fa0cf44da821f1362350610786aa9a57023c04685cd160e26e467e876b136a1dec1d086ab08120c743a44ce18a7e14846708749020a14fc290857b01d23504646808f011a01b44b882ed186e04943a68905124a21446958301136a0d3419f83d707761022583c105160d34ae290857b01d202bc4b8806d186e0494695801305da023c045830b1a0a0cfc1a28351042a26c46a8c20f04c534ae176893112e2005418189b5069a0cfc682cd2b1a09338629f85211262014c670846508921d246a486a50d561b546664d4f80da013c69bc0b302b93386225853f0a420414036804f13a21d3448688f511be1d2469b8011085e172c0ae8cd319c135365ac84749a832704646804f00a6277430d867d0b0a35044d64d4b80221194080857a9a8f) (ReplayFast.packedGroup 6 0x20c01f40418056010201fc02b007d0036006807e8017002c03f4009801201fa00ac98d002924064c4801491ff269400a48fd932a005247dc9a1002923de4d4801491eb267400a48e9930a005246bc97d002923564ba801491a7266400a48c592f2005245bc981002922d64c88014916325c400a489b92de005203ac075002901ce0398014807300e400a4037806e0052019c033002900a6014801490df24a400a407780ee005201ac03500290136437804c800f21bc003406b918a01aa3dfc8c50f7d1f7647487dc8f8323a43e047bd91d21ef23f9c9030fe51eee48187ba9047240c41147f992061fe23eac9030fa9224e48a8892906f245441b45179226145a41ac91310691ff648987fc9033242c40c4873923635723f8c91b0fe1028e48d80a290e3246c45b485f9236217a408c92510210b0e49282c28fc324943f04865924a22d23f7c8710fdd1fae43887ea907b21c4432480790e2201a213c8d3084d1fa646987e8903b234c45841e791ea079a3a2c9010e89206e47f8744903323ec3a2481191ee1d123fac8fd0e891a8646b86a08fe7235435045179136145a213c873084d0b0e41e82c283cf206c0f347f19032079a3f7c81d03cd068e40881a281471fc405147eb8fea028a3f4c7f301451f863f780a280d71fac03547dd8fd201aa026c7e100991f6e3ed804c8f831f7402640078f82001a3dfc7bf000d1ef63de80068f771eec00344878ede121a581c02d16052ade0178ab699c314a46704d4b801a352a660c5291981305601c8c148f6700743d94c1f8e12307a609c34d18252c5601c8b1481ef00b407b41c3810a070a0e2c0850389033600d80cc85c3021c17041fd803a07f2114c02f0451116e018845a88bf00c422f445d8062117221ec01f087910fe00f843e89f7022427d40418032010201fc019007d032e00d80ca9b9f1eac5e04d7f86c22e4261bc35d1afd2cc63d58b3097ff00e45ff4c07804e301a280c035186d13fe04884fe88d300e4234446d807211b2237c03908dd11ae01c846a808b00cc02244fd81221402071c09109f9008e01180e281cb008c07240e78046039a175c08f05d5010e019804283af02340eb4adb80722b6a080c0350201040e01a8102846f00dc11b4233806e08ca083c035020d11260138448846b00dc11a4239806e08e2109c025042535ee0468d7a98eb12dc63a47b38d321a6c00381fd0f66244c40f4dcd8936170a6dfc49b0de52cfe23386d091f3246c47c8b3e9b63126c3764d9f89361c6437647d98fb20f8c52f4d918936139a6c5c34b15e1337e106826a9093242c4244b1d841a1a9a472c91b11c92b9e0bb840c95a31bb446fc4b70d4922a60d8839890a31434528482184fe0e5a3f1c7e300d51f6652f88211b62296c46f836906ba27ac50c8c53120a249445487d914aa242452888510a1a294c479c6350f2d214664d88478c3a1e5a3eccdb114b628fc52f88df06d227ac1ae8a1918a624144928851121a23d447989071236211c1a3882119be08ec3ec4aab88aa35c23ecc2ef13d626fc4a384f90e6e0a746d182e1108224543ec8d8b10562c7246fc8211b62296c6bf8a19069a1d3c483890d120a246c47a8925108e23cc42888df14aa24245288aab05b60b9c17482ef1382252466f873709d2367c4c489c112921bdc52c8ae7039a01fc568863f0f312b9e20683a107720c4c02d81f71b7e2b443208691097e1aaa555c2ef131227044a4840b08220e840ea831313d6010c0fb80f11b22098a484c63b0f2d237e51f8db114b6208448483bb14ba35fc50c82ef069a1d3c483891b108e0e8418981f7076e27044a483b900b6197448289251152243447a88df15561bdc5288a5915ce36fe37684b70d552426205840d05b606ec27c874d121a242447a890b11e6233439b866d0e0e18743cc4dab88f611f420b843e9847179c445c3af0ef50afe16082bf067920ae06183af062920866d88a5b147e222c1b489eb06ba28646298905124a22a4428890912162334177834706e626fc4c38a5f0f4e295427c882114a203c419f8341057a20ac3138625184520ae3368567037e11446114821947e1e9c52a84f911160da46d8859b0f42297452d89eb06ba286462989091216233448688f511be23cc483891b108e0bbc1a3823b137e251c4158dbf0e6e1e6c14e86f714b21c5c52b8dab1b1e089c410488b9116297a6e5c1730629372664d87430681371e0f583969b8b10d43524da7990633423efc04d118a1f7a6b7c50d0abd222e6d88a5b147e1e843d38a5d14aa1d34486890511ea249446f88a9155629444458ae7937e251c4c387070dee296438b8a5708aa1b0435c8d710e7e1a642af86251605222e6d88a5b147e1d34484890b119a13e411d898913821e6c30e8cd10cda174c0dd8a5315ce0b9c6b7888b1b4d2aae6d88a5b147e29543a689091216233448688f511be23cc483891b108e13e411d8989137e251c4e08dbf0f361c1c39b86f70e061c0416d8a590e2e2b446bf8a571432363c177834d15560e84189831503fa209446287df009a179c6e1c16b0cdd2aae4c48949155610240e581a71b83166c2ba4dbf8c3a19146688dbd8ba6294a6ddc6a51b7310d423a4db7885e1bb26d8c36b1b622eda6dac44b0ae536ce36c87629b631e9452f4daf94b236b637b8a5c8f6f1edc00348219042)))) (q (q (ReplayFast.packedGroup 6 0x1f8c5598b290f761f5c71f84389cbf07bc14441e79cbe079a731c50514d939865b58c949cbf27844b48b4a9cbb197c23a4e5b8106021c1264e59826e171272ac751120e2d9c72a4e57883a21ca72ac7e316522acc3eb8e3f08721eec729c50b0182165221cc509087214d2728ca671c8227d2727c197067d009e01386aa9c9b09f43774e4b8a0a158a724c5051031391e17883a501920c52722c1ab081d37960068009006d36a618a816506fd322601e847c8bdf013445e85ee894f137463a41e79452079c2538a811412322453f8357166637945378a5514120d5c2838da89bdf1a6c55a4da985e21d444838b670a6a10d43c08d839b061aaa644c1e7094e2954537850714122a046f78da91c8227c40638c89109a2ddc6f285369c871b4c3524c8985e232226d4c34706aa1d842c389f0894f079c6f78de914262a5c52f8a790a0e173c2538a9506ae1d444838b6717ca14d46ab8663886a2a92253ca5f0b9e141c50989df134e259c1788e4113f60d540638b6f18aa129c0fb889d1146229c30e88111a4a3144403884f062a0e846d48a4f007a2cd40dd86630d4e1d6c369847b08262a2c35882db0e6d36a64fd8a13149e00f44b88da9022d129e2e7850705e22dbc62a81f903f622745b388651022232c2d485a50cce04f40a28425094e2b0a720c587185938fe2f185df159d38f61ab8e0d85e2383271dc4f70cdd38e6279847c98ff07e40fd8c7e9c6f206443886e50b4938d61bb831496df031c5b78c549c6707ac3554e318da61aa2717c5090a162b22716c5df1c45355e60088a48f0714543dd445f882e117a11ec9cf132e1f920f3ca830f0608f46f78de912d22a544f08a9714f228a466d86210c462a441788a1306ae277c4d389670ea2241c4868be51a4a31440f38e291426293c4ef89a712ce14b42ac84f91aae1c343f187c310ea220c22f8e2b88ea1be421f4e298d3a389e28988729c3f070c3374d5785e20d5c39b82df05ba1be43f188750fae36ac1d282430625079e57f82f10d2e21cc28a85131aae1aec3898b290f7609cc0fc81e69aaf087410c8ab48f0708f46f78a95152e28a44b489e119b629e45418a1315220bc41ab89df12ce1464296874f149e241c486890f19a213e45f28c5111a217342ea85d10f0616044fd803d1c3e355a712c5d11c4713cc3334e2198a236ea3c1c7830aa5387e43d86fb009938361d181fb0625355e33385d11b5521f643e8874847b37bc54b857f0eba1b4c3b085191aae08f430e8619089627845458cdb15221a5c38486b911c22d1c1b6897099b738346b1877e847b15fc28c8d57047a26d45da423d85e215fc3b083470eba1b4c28c8d57150627845098a8b149e13e43bf85cd1ac6199c70688cd119e2a4446e8d250d2e1c2435d8737047a090466d4e1d89f22922706c781055e0aa435586ef0de6111426f8c309beb13e4704478381721e0c18a4def9bea2a5c6eb8de91c1a2a545418967134e284c5368a5f14f237bc5144add95ba2412706cdd7150629b452f85051c1a3862243c8611172121c1be4e1b87461f5a70cc77f0f021a9425f81890c25385e1198e1583d21a9a709c0c71c23173c29b4e0f83ee1a9a706c6d31516293c22a855f185623246f28cc49c171a5c69f4e098da6291a3b2c36d0ec9381e27184689c0b1b4c3644df59bea2a5a701c51d088a10ca700c2dd0e6d37fe1ab87509bfb042c3354dfb828a2b0a6fcc58d185937de27c847a9beb25a44f08bb49be70224042866c9be32df43c049c993920034004800b10dd37be1ab82f10a0a173c3a88907120a243c5b38873185623442af8de70ccd37b621e800710f5379e21184c50a6e14d406084710956379a6f5c85b0679058e0c8809d02c6051a6f4c77114f1379e21e887510fa2b2434d845c9bcb17343bf4de3838637863e088169bbf2954529861f14a1377628685629bb71d446ecc351069a27f26ebca8314da187c53c4dd585ee0cf26e9c2790de1374621485769abb29fc2e98a749a971934327800c986b13dc27887e4985303841e4832e961b03c42b349a986a60d444f149a586b600f412649a19506174c53c499d8356075a4ccc2d105aa07d24cac2310da1264614386ee931b137437649898ed61d9c51b4985807200d42bb498189ae13fa4bec7690ece29ca4bcca7d0ba629ca4bac1b102b925c64fd8a831426293c4b7c4f9007a11ea4b2c65109ca195c03c81b50e5a1b0c2bb496189ca1cb432ac0790cb1194632a807b0ca1257603b80730cb125663b58a3c92ab14743a4495199960d024a6cb0d14f925261818748808b022c0224945801e0b3414480510011250607889ee927b004c0f9849f0de924e649a86170aa124d62aa81870aa124c6182851f0e9124be3b4876b146124ae17582a50ddd24a643785d311e9249601c80370da1156e43986bf0ab60d02481c1eb1205246e2d986ec922b06443f149138a361114485c49d0865240e153821292032ab42238c2891ff1eb461a48fd8a46352a00ac94d002923ee4a4890091ef259447f48f592aa23f2474c96111f5235e4b488f691ab257447a48d3928a23a2462c93d11ad22de49a88d4916b256446948b19272231244dc941116d21be4a888b480ff24c44584033925e226a010c021006500a64958028802f005c437404580420112021c021008501060418040807f) (q (ReplayFast.packedGroup 6 0x1aac35281f70db6269435782dd16813bde2c085528dcf2a0c3738ef09d0f0adc12546e794260d5c3a7890717ca0bc477b831303f20c5471e8905121a3144438885f0a5a277c4b38a831d4a3be474387710ba21f6c3ef87f91076033428a809710220e0c2d782bb0dce09d277ccbe514260d5c75282f1062a38f44ef89a712ce2a0c08480bb1df21dc42e88e810a26204421189709df314b44ef89670bde12c42568c89149d3bde5418ebd1de13bd628d85fb0aa53bce1ed8ab29de333445274ebd8742320c54b4e878a5a277c4b38ebc83cb07947434eef88921aaa558cab119f930fe1aa8c3e9ddb2ac418a4eeb88a61b02774c5190a36375a773c50f0abd3b9621284889dc7331466a8cfc9dc333f466a8666986b022461a4edf9be6341c3364edd8a0a157a76dc1f719fd3b661aa8c631c1a2b3a76bc1bf0fc93b566628a4c9d6f3adc2e14ed385521bba768c5e10dc53b3e3558ecd92061bca765c5e301923252612c4f9008a1644612866c9d9331fc29784f70ccd3b1e0c8833e9d8b14f429c85df18fd3b0e27c8c8891cf1f7c382c8e70e093aee2ea8eba9ce719ac33381911ce53b0601e84f91c4a1f6c43c8daa9d7f13e4662816f0cd93af625a85ee9d7704f42d44eb9807a11e275bc1b10b913ab675685569d6b05e405380229d4f3a9c3a84eb382f2155a758c4f90e6e0a741704eaf807a117e23d845f08f937de018802b1bee260a756c0b919320c52752c2f11d493aa62ca853d096631fa753c90f11a237ca752c3a51b953a4e225847a9cf707e418b4c6385e20e946314e7984821b0273bcaff0d8139ce0e1881509ee2b3a727c3570ea22c147234e3986ae39e270fc7e3186a204c70f41e783ce28a26fec4ed08a211ea5aac0e90ae91fde10f8b54890326d4004800d00162312210cab30e022b3a0f3c1e70842284c1a48a13074e268467e891710ba0dcc4ac82f11ce629e41bf813d028a38e452f892111a2219448e8bd91a4231cc4248a83114a383418a81f90ea22a5472784811bfa0cfa240c9df134e259c4fd80cd1c821fdc3fd8a6d15921f0428684810b4939ce5098349142638e452f89a119fa2484468891d17b234844248a8305e20dcc4ac8e0d0ea22a547278df913f63a4c1ec83db13be269c4b38c350ccd393e30e8dd70a3239042bf8573089625c271cce73150536f65d68cfc9b5317846de496b8a321552279c489112e01344b580068843284c1a48e7714be146c50989df12ce2a0c2ce82f103ce0e9c1b98959084236a42798845109e2afc42e892306fe0df467e82990bca1f04407833f18bf065c04e814889e7297c3328a9506e625646d489df12ce0bc41d388a5062a2ba448e891718e6348442e837f18be13cc7278e7a98bf025c06687f710120cfc0cb814895d30e9c178831501720dcc4ac8da913be269c4b38cfd0b9a179469985530aae29b42c6843513f6293c05d803d1d02143c2268ea51c1a1f7c41d88a503f20bc41bf837d1cf601940cd8e8718c9199659986650dc7317c67e4665874e0bc418a8e0d06e625646d489df12ce179457487db10c21fe41bf8751149e39ec04b890f032e063c0668bdb08ef00f408c44219cee297c28d8a131506167417881e7074e0dcc4ac8ea3152a11dc48e89171092348442e88a5062a37e44fd84f31d260bc4424831513f602ec50988a503f2383469089df134e259c37187df1d020e0c41d82bb04ea1a7440c842112e113ce05c81f714be199456c8a4f007a13cc718843508f938c623d84551c622a2a332c555086a293c01e8e3888ef297c509851b1d462a542ce83a706e6256467e8c230bca109c4258845109a31446158bdb0e06173452f89df134e259c56787db10f23a9c4fd866515b2293c01e8eab07b23aa4559845108ee157c20d843e9d5706740c9811888ef13b422884769d5306843128ab28ccb17342a98551017210d4527803d0cca2cd2753c9df134e16342a88435149e0f6c7208a6d07b22acc22884ed08e9109e2e689df134e259c17888a51c1a0c540fc87df017220ec69985530aae29b42c6843513f6293c05d803d1d02143c22684270dc60e0c752c8611a42309c23b865f0abd1b8e0cc8e7a884f0aec13a8e870dc6109c40d4ea398be0dcc4ac8cfd184617342f28b33074e297c1788ae910c2277c4d3896706e625644528e0d062a07e43ed87df01721fe441d8557086a1d445278907121a314475180cd1d0200f423c8423084221ca751c09701360e0c43982bb1d0d22ee2f687c111753a860b98e9f96660c5274ec34b13c53a6e00588b09d33208c0fe4e97801623a26d4c2f1074e36a274ac751133d36a6611891d122e212442e8da89d27308c558882a9d232484468866a9c4717947114e8f812a14442b14e8d8afe16344f64e8b8bca378c3364e89902e070a743c6e104e9201600d8019100a045a742c51b0aa53a0e23e89ba9d0322947068e7f83f22b0a73ec4450aa139ee1788e0d062a1f0404b880f029139e65998e3c9cef079c5418a131ce70d247394e75832619aa739c5e119fa24745ec88491142277c4d3896705e20e9c1b989590ea222947238e0d062a2a540fc80c1018e27ec7208a6d0a0a329440c841d1ce32b243eb8e6f8876293a736c0c906312b8e2858ae29cd72bfc3fa4e698b261d82733c4d10abd079e0f38a969ccb142428587b68873) (ReplayFast.packedGroup 6 0x2c160638c53160a0c52780c7af0ec10a560ee829504e93bfe0ef81fc9dfb14142b18efb99561d42778cc270ac93b5e3d78b489d93383c5954ec5818e045a760c7af1bf13af637b8a8c9d5b2ddc40d4ea983aa1a3a751c50514053a4628d85f10aa53a162178e7189b611a226bc68f0d2a135c0714e6f93f2297465a8a6a9cdb031c59a4e5d8112021c39b4e4f811a024442a86909c7b06440e248ff804a23fa718ce31011a024408286949c7314642a940278bea1dfa012c025004d1fa628382f1018205143f44e31811a02443494e1f806200b42b240418fa201026dac2f1074a39b2565c2f11c1a391c18b8acb0fad001e00386a0997b205c0e24c8385b61022612c45516831ae439f855e95d31c0c4b887010fad25c62f383ab0ef525a627c8cc51c4619b42f38ed68dc710fc43c87da8ccb233467a8e230fad079e0f38a28884f36d423d42c1843e375210cc69b04321aea0f3c1e70582284c1a484268cc31bdc54844279426199454a837312b22a0c213884b108a21344278c5110ba2f6c468892319fa308c2e68a830bc2297c4d0851b149e0e9c50989e112d20bc433089fb0b1a1b8c2a880d301ba10d4222844711ae016c10386a70da62a2c27c8b4108ea187422584550c3229b2330ca830bc20e9c50982f115d22b645418a4f142600f40848b410cc204642ae897095d3173454185e114be268428d8ae89683268454185e114be146c2f285cd06e625644ef89670e061bdc3e087df102e20ec5a089fb0b1a1b8c2a880d3088a293c46b84f903b219b40e18065032609d41be4b4195d21d5c75e86a495d33af42a844279506109c52f85e119fa2484468891d05e20e9c5098c3f1c8e2cac1b9895913be269c4b38ae9184a228417883150182391c4ef89a712ce14d440c841d1cde3a02574ca130bc233f448e8e471c1a0e9c178892111a231cc61f8c82884f2d0450980451dd2199454a8b2b03ee0e9c17883150172293c2968a8309f232f42c68ad913f6187c01e842719fa24746908ebd1c61109e178882b074e0c5405c837312b217342f285571d7a221c5d6842715d132f654186e30aaa33f448e89211a42234475e866f13f606ec65e4b419682284a679ce9119f92d063328a95074e0bc418a80b9149e2a0c27c852d13be269c4b38ee10b9a26842f285e70dc6146c2c68ad90aae27ec75e80bb110a3a0461586e68dc7173474289a08ccb0d5c3718a8306ae3b4452f89a10ba6146c75186648583079c54b87ab0581239e22a84748a67199c0ca866e85832a5c1608b411506284c54a8dff121e2344482890d18a2241c5f28b6714be393c71c89df12ce0bc467985cd0a661cec3b788e68a672b8c509835713be269c4b38e3d1cba14cc70f4e5d86ae277c4d389671d520c5a71ec9df12ce38f429988e78a6a12cc4734533818e141428385331cba13e45274e5d8cde06540e18813117e18bc2678475149d30960fc8c7f1c5e13dc4098c249c7b0c5c331853c99e7284c7278e39152e27844ef896712d233cc3b7878716fa12944734cf39426393c6794e1f902214d434f869d1ce133ce1ab89e113be269c4b3896905e21e1c1d08b7d06260c5425281f7018231fc74086ab1022108c21a85351cba293a612c66f032a070a5a0cb4103cd305e283853496832a0c5098a9514be37fc482890716ce2f9448788d116822afc42f8e4f1c720d5c4f0896905e20dcc60b8c830b9a173c3c38a7907420f345be852106260c540fc80c1184a1dbc54884950de61bb42e185c905a206c4321800b051130964ef89a712ce309454884950de6172413681370705320e4ef89671ce619ac33384f70f82205c0e18193067d3096612866709ee1f5c7178ac90d3a2042612c5df0a621f6c408869d0f75305e5418a13152a297c6ff8905120e2d9c5f2890f11a22d044fd8c2b1c9e38e44ef896714da392c0748e730b9a1e1c1ff8c25149d2d06727835713be269c4b382f1018e30fc18b83a11d8a3b246418c488dcf113477342c1952e0b043738ee90c3a2a5450983570e9e241455f82f1168227ec60b8dd70b0233ca5a0ca951506079c70f85fb0efa29e43118b409c3f2a0c50983570e9e24346288ebd1dd2241c5f282f11d591b9e1608a95152e1b9c5418e1f0b9a3bc270fca13182e0d5c3a7890717ca38f448788d1121a3144438890514f237a44fd8abf14262a0c1788e1f14da14642c085530aa202e421a8a4f062e13e423e823f0679387e61589df134e259c178850d1d7620442b1855f084639cc2e8878707420c547478e809b0703cc3dd4c1786ae1d3c4838be513c225a417885fb0f0e17ec28d83a116fa0c5422380b90aad1b9e5418a9514260d5c3a7890d18a2241c5f282f11d7a360c5418a13152a0d5c3a7890717ca38f4373896713be14b44868c51121e23444838be518c63b0452746e7952e305c53c42c1952a284c1ab874f120a2afc4868c511a4a241c5f289df134e2a0c17886e70342387c189831503ee1aac21a8a4f09f211f423a8ebd048608fc267873705821f7440083410aba3be604a80f69d7b10d47618a4e9c3f2a5437381a114260d5c3a7890717ca38f448788d1152e277c4d3896715060e841d28ebd1682305c53c862107b2387a5a0ca83152a042450983570e9e2434628882f13be269c60b8dd714f215643108a4f12e213e46448435082e))) (q (ReplayFast.packedGroup 6 0x31dc35286d30eb6274419384550d360bb46324cc39a6202440468cc30c3a1a444448d31207a38c42ac852d0b2d330e4828c2b207a1414661504386c24106369875e9ccf149c3a448c78f86231c31644d389a6399a579c52915e540fe1048332a07b34c481e4d499a9227226a7c5c50e920c046a7503d9c9e278281dc1f7049135264e2852110aa1bdc4ea85c3093a352281ccb0b0e9140d63d69034a06f12742e15035a06a1dfa218c431093e14a403f50358bea14fa819c5cf139140c61e58786a05f17ec29f4c6798ce307a816c15b073940ae0698598a05301bc03680710bc217644e686351391409e2838d0aa04b141469f502382b61722810c0b902353176047808d18b9393e4e2863b1c9d0f5620883e307a92be66cc8232816302c457c4e7b85e639ea80fcdc50a6940760998135014a041a80dc0df0aa540663a083169adb023c0468d6ca02f110c37684e3086540561278408a0271ce46405011830e301c807c01101c94036180832d077f0ef41df805a91d71f0c4754b658dae2d92805c77b0e020eac3eb4b41964e30ac5a0500985ae0fb403d872aa00f14642bf85508f07144c3c1500582ee057a801c77f0c1640061e187809fff141c5574ffd845e1b2a7fdce230cce19ac276816d0fc93fe61f387969fef1e847fac72307ca1e527f9c9710bca1c0c3dc4ff1836a04027f7c5f11c713fb624986f29f433e8417c87ba9e83146c7a08c3a9fd726b4005800d001222da7edca171436115469e8f3f8e12288a79ac2c1067a0cfc10f80f113e50b0653282c1145d02ae19880ab19c53b9e20b8ee6964b1c5c3644025804a2c92786c0251e6937960128f0c976b00945da4c33804a30ca5e6c0251799358e0128de497eb00945fa4cdb804a336a03ac02500e92576012895c80e700940394035804a00d203bc02500ed00de0128036930b00944c24039804a00e2492c0251249357e0128d628c1700943054ce3804a357a5a5c02516952df60128b7c926f009449b4adf804a2b7a02dc02500b5329e048808d194d0416217865d020a01b4038874708ca194c2e48d4f07160e54671878713b9338e3798ce29be3287c5c58a7e90df06240be839a8c0b00943a3803500723cfc2e6860511ea37c4474874d121e234443780150af618747ed486f9be223a479f860511ea1d3448788d10bf621bc2e6861f1fb53f9601287471fc937c679f807f0c1a00943d58df09e7f3cfc3c34fe9812a2b227f3c4b7093d3d861548f609fcb15fc4c24fe382f605727f0c29105613f7e22385569fbb2cb43d088d69fb733144694fd9854e0a227ebc17f081d3f560c181d697170d341778b8a9aa30d746a84fd38e2e1b427e8c565099e158a7e7c0ef0ac6065408a4c39987214e2558cab116553f3638d8f589f971c5c3ca4fc988aa3f1e286861f0abd3f16235857a9f8703bc3158e4a9f7700f47dd4d6b85aa35aa7e0c5d91a153efe3d8840c9f7b1cec3ba8d0a9f77113c23c4fb98b121e8c3b04fb78c8a30ea7dac50d0c3e158a7d9c5e119493ec63d5875e9f5f14142b24fad8d321a6c3dd4fab8b863ea627286ec9f4f1c74324879a91b3236439b4fa58ece1dea7d1c1cd0d193e8617d850b10e53e7e21b8ac29f3b1d9c47c4f9b8bb21da43bd4f998a0e176429b4f9789f21cda7cac0c10fd525ae2c0896a9f27209c1144f91850a0fa41cf4f8f8f52009a73fc1fb1cfd206e3b6869710352dae0638b6b18b131e608b8c7906813e3611986d09f1717343bd4f89812e051a7c3c751195732ac2b24f858a36155a7c1c3b30f82219a7c0c33107de0cca768c34d1da13dfe42d83409e43141c7904b2186da2c8273ac6271ce93df607a856287631f0443383b09ef7192c2e14f798d721b0434c8b029eef0f9c3d386410f2d2ba63b58ae89e43031c7904f75902224125e7c21f06a22f3c3a74f7387c60eec1cb4f71960237527b7c3e30f2d3db61da83969ed716040804f69868e098a5cbc7090d2e2e5a7b3c2cb05d53d963d08c149ec7368c39b44ad895612b4652417582ea05c464a4f5b8e8e3d6a7b0c38905113d7e1f18f5d8f4e23ca7adc5850ae93d6614286ee9eaf085c6ea4f55838219ba7a9c1d508213d460db81b107353d3e1eb833e9e9b160c791c7af17d121363a3863b1e4513a622a803d018e14144258845109a31446158b7717b611ec6278537166a13a430e85cd03761a443ab868c993f14140638c9f19353d2e2828c7c9e9322ac64d4f4788d21b426acc3e31ab13d1640889169e871eac3bf4f4189ba172279fc3cb07760c2a71cc57d1c71360e10f86991b060d0279ec0df065d3cee2b28d3b0d7d3ce6606847a9e6f115c22c8ab49e6b0f441e9805a964b1e043bf83d107a62c92619c7810efe1a9c0c48c328e8b216c3a24f338a0e384a798c505018e2dac29c4f2f8c4a2c32572cae510a53cb61cc82a9073d3cae3a083129e532b4c3b88a329e4f1dac5698a329e4b2734005800911e93c8e60a85729e430e9c2ec8b6d862a2db429b4b9186be2e4278fc64d1e3b1c843cd4f1b8f4a390278cc7a712113c5e0d681009e2b133c0d08ab2857b0cfc15e83409e27143c22685649e2302ec17a8314979b154c2aa818917992b3634b8acc9e1f1a8c2604f0d8016003401a4f0b8aee3c262708bfe9d0702240418e829e0f141c2d44f05814a008a781c1d50819) (q (ReplayFast.packedGroup 6 0x35220cfc9e1033e276203fc9d900fe27744f0819f811610d41928b110b9a215481787511382241c040cb67194901fe4ec89e101222734045843500e2014c27c86f713aa1d344868c5108ea112c04087070dde1bb45568449093e146c698807f13a211544e288551f6d01fe03780510e921b4436481f31ec2397c36a807e810302444e684f9011610d437b89d50e9a2434628847508fa2bfc692890717ca2f643818701010224b40cf8cd10ef2179c3ba85e10cca1f7c3e08acf0e6e209442187fb0fa610c417083571912090c189831b05ea03320cfc6f713aa1c0c3808091139a13e43a68907121a24144878bad17ca34946288aff157e234439b819f075e308c2f3873d0cde05ac1a68314833f02444e684f9011610d423a84cf08fa25b4040892d0fbe1f5c567882510861f4c21887e31e2a0b840cf835704820d0a218c44b05ba0ad44d8803f06b210c44e886d5164910c64b6892d089e1aec3a0869b03fa2b24047c0bb062d02360fb8b8a81171a9447589c5011e276444486d90da626c44e8845501161aac104808d0862157c28185051382155c19187488863222404684550122273427c806f00da014403888af184e30ac6288aff119a11ec2188cc5007a0a244d683010e921f3c81e9032811b02444e6806f00da01c430e861f139240f46a7408b811e276447589c50d561b644d886d313a21154481808b164e307c4ea86ef0e0e3402045c091139a1b4c4e884550db226c4038806f00da33343e380510426003c48184f9011a022c027888508f600f44d6843111c220742af85650c3e03a44e487490a36039c095875b025910c604889cd08aa13e4442847b11da307c4ea86ef0e0e39e439b408f91d6023c36a86ab0a7e27544f0806f00a201c402987170dde1bb448181eb05120c0421887488a7f07dc4d8806f00da01c429f848106ae37fc4838be513c21bdc4ee905f0f42355c4dc453f812227344e2808d011601bc036807104121bdc4ee874d120a243c55f88d113c214fc30f89c9207a1d241a882ed060a0c8c18e810702563414647453f8122273466285cd0f11023e355874b0db6083c67d8091139a23ac4e289d108aa13e43a586db041e1d344868c5108f6096c0fb89e100e201bc03684810e9a243c468890717ca1d2c047808d17160bbc1d083170a7e277459589b907c6102229fc091139a1e1c2e6853f0bf619bc6618111135923ae2ac885500de01b4038904f13b21b643699007136223ac46688f1166212041a489d1043e01c4037806d09020bbc038806f00da12044e0805115be1aac00781f7179226b41b69052979300f45e48cce966327444d88091139a156442a9007138213e44b68081125a087c65689ad069e00f459889dd0e021c0c2f08cc50cde1aac0ca81c103ee2b3c1248831168e11ec2298ab30e223802656c08d01160d9c2c381350d560824191906091d7413c4ec86d9136223ac1a789ad1e362782475d04f13b21b64369855910aa401c4758c73105a1b4c4e886d91362087c65689ad007a2a941244cad8db226c436989d1043e023404583670b0e04cc074834106860bdc1eb8d6d137123ae63989d113620234045806f00da013c038848106920bbc10f88eb068226b40748587025a32b40738577002211aa827d06513ba1bdc4ea9065011e023403780510d56278483486ef03d60a241f1904f0e920e24180840904b6240a834c6ab03ee1d2c047808d00de01b403887170db634a4107848107aa1e34204906787422e2a832c55910aa2c444f0506380220572830d04f0e91330e04886a50d56096c2c88cc2a0bf1e841dd8c5ca0bb393c21b8e80a0b7031c1a58314a0a7013c073808d011601b466190530255416606f836306612aa62348aa895f30d74196410583e208ca03fc091139a01bc1f18309060e2be43cd807f020a3f4a82bcf7f11c523ae10f82ef0122273427c803d105a31cc690824b04920d04644847b05ba07e420b845311d541563d28df8a0a7161c0834b5d8a422d721eac08f011a014402783d508253cbe22c8f2ea0a30f8c3ca47898f421e22827c5250a4601fa826c2ef068140ce81989c091d725b4040892d01da03ac55a471591d61c52825c3bb0f0d2f7e1a08bdf0491362e1778d8aa09337e45f48022a08f004401150459c82040271dc4b51c75326664c8b8aa07b14a4293807e9c6309ac0f482689a6301b40278d31001e0a1c0ae4d3180de014403f815b051132c6217846a812334c404843278e5a1bba048c091011a40f434883270c6a2782193c327138238c42be89c50b1227642c589ad0122023481e86910c3a01bc036807113921434658503d864e27042f8853ea06b06742b14327864e2782814c5051a153d262f5877a9c9f17a421d853499870234045804f026a04cc05280e6864f1e9c1934c77956e1afa193c327206a2774046808b1c62393c2c7850513b226f463b86f71a161d344ea8435120e24145b38871185614dc05c8cc313a211542b280e9025634a635286ab04b61b6a661d03513ba01bc03680710e2e1e4c30e863513921da4653cd290b4931de81a89dd012202342e690290d210c9e4d68cc3064e32fc4ec432793c234c4718903d0a0a26b481a89dd01220234037806d00e222243488ca7137a187481489c91e921da42828b67175a14dc29a8f9b086a10ec21b83a10546) (ReplayFast.packedGroup 6 0x426e15582eaa13341dc53550978b163c542a9509584120cc2849c0450b2204c2848c2110d55352e6a585230af51a26022813102561a242c847eb8c6e1faa847c305211b0c0c46b508b87ce1e52655c50519561d32844c5d90b59421e1e483c700b5421628385cf0b29420684085c4a107146c61d90818b86054c24a805a9a3331cc40c86991a3141fe2938529116941f62bf861890430f0c410507b8ede1db45184381870a0e0417e82ff07560ea4561507984020cb25a2c7a91689381e3d58bb497071b2c70386cc9537082435545438a3229b42a1891d17b22a6c3a745438a862a6e1a385190a3e147400a8747069a0d4c1a88a1b13da281406f8a9a8a87146428d8a61170628bc3b8851f0a3a0054281907907ca0f9c00582f70a86298c3d3906f0e421c74532854514cd150e28c854314d6146c5308b83145e147c28e80150e8e41ea83cc5190a8629ac28d8a61170628bc3b8851f0a3a00543a3850305ee2abc83c8a6320f7174c5ad8cfd0742286c10486ab0a8e0cca83cc7a720de1e5c272864100161c7c5fa8a670d2e299283ac283001541be3c98795036e18fc1f2800a9ee71e845da4b338f0e0fc43bf45438a322e0c517851f0a3a00542a182091436080c502835703ee081c6af878707422ccc45245458d2e2aba2a1c5450a850a360f78f730519150e3c385430d553dce03e89991e8d2fd639187948a8b0f3c1e68bf487a715141e883d317e915163a383330a8a1e1a5c1c7470a36147c28c851d002a41bc5c18a6b1ee61aac223907520ef1bdc5335075850e1bbc672871d093d419e1dc83b700b53dce0fb81eb0412286c1f19067072d2e0e837874717063dca839c3c520e30f0c02d4b838a32147c28e801503d609ec6af8b82a0df14645364b8397062fd2241c4830fc941b647f8a6aa0d71e041e18d5ea0d31c843cd84e10da13c7631f8f1ca01b09ec1cb4b5b8b3a24bc5ad404f809e4032801c04f20053d960278f64804b013c0124f0d809e3c325dac04f17692136027884c9867013c6194bcd809e2f325fac04f17e9336e0278cda8017013c0054009809e0022006c04f0019352e0278d4a9abf013c6af460b809e182a5a5c04f169523fe02788fe982b013c60a4b7d809e2df249bc04f126d2c560278b148087013c0214adb809e2b6a02dc04f00b5419615183b0a0c31414557505f8f422f02367c04f064a0024006800b00721b3a829c04f0bfa17e402d504f81be06040c18f3d0e8e154a824c17b02bd3a5e027800d1d2d40f605d83149a3f013c324864b1a3d40ce5938abf19021d041a0502f843e29ea25ec68f0d2612f4071501796e62c0419f43bf809e0efa7eccd9f08613a6e027800d1d353ede30e8cc49f43137c7c4c5210b962d742e18f6182fa31fa79fc0a5020122a60db88a89e6f114c276847a9e431b343648f1785aa08ca78ac04f0c06181c02d49bd8e7a26f275dc5f90b9139e673985290a4e235a739ca970ed229e272fc6f30dda0b441444e29809e002c004800d1135382e16782889bff013c3d58b4a9bcf0dac6d94de588aa307c69d85669b53136c217849e9adb004c24c828a8fd7013c24a805b0bee05342e2413b959e1edc05f813b0fd5358e10189989aaf0c2418388c49aa71c8c3cd4c7f835a31fa6a4c1b71a91353e0bb86909a9306bc2e24d3183360e12687c1d50d25341e37b8a229a0b16b42d2819b1f1134061f383e5090133ee07f807281f303e40394ccd83ce2852661c5830ae532c617b8a14995b12e42504c9f8b96170c0be815c991f015430d4c7f815a057263dc04f0012379262ecf3f14412fae6d48a550bb229ba598cd2108e92c963b68b059cd62dca572c2cf0ddd2b5632689e18e3a1e4a4eec71f0f29276616b872893ab2b9457849d1809e002c006800911ed273616a8325809e0c924e2c73f1bcd25c61ac8b048e4f0bbc4b84725809e05e402d46158e4a01f439346118c22015c30a49c19be639ca4dec7411f4126e60188f36936b007463f49b18e12382a245c48b202d26b61788f2092e30d2c64f496d810a341a11ec957047924b63b5897092031dc475d48ed8eda38a2475c4e513190a660188f1483cb0a640f24889859a397a42ac4db19611f3e0f98f608f8f07ac7ec4665815a3c5a2a0c6f7150914fe027800b0012003445a4431809e0024006800b12490f560278bea864b002c6b1419f8bc21d544838b67175a067a120c2130d55067e3bd873b0a6902461dd878481171a5c5e7404f809e26f203fc2f7068101c617b8f9c80df17846e28ca480db003c1048ce280a70c1c3a44051983e1154635404f93c201fc045804f002610b421587490f4a01444448b110de62b52028c06f00a20a247b08c5c809f01fc3d28bb91112022c02780530892067c0368747199a1a9c58883d50eb6154c054904880db022c029844900fe1e94036875d0a821d22036c07f00e201bc036808b00a611240cf848105de1e945dc89b120aa26b41a78091139a10d436989d109f2087c6448885157e0d0418d8d0e833f1e941b08be918f61d7c2a68d5280ff022c21a8091139a01c44ec807f136a27840cf89dd0482111463d84f90dee27543a6890d18a211d418d89c508aa274438b87490a36240218dc5190e9109060cf89dd012227344e085e113b201fc4da808b086a01bc03680711a16334428285070c3a))))) (q (q (q (ReplayFast.packedGroup 6 0x464c2e151b980121374811c529204545b6282912896672ccc8b651b78b1245928daca9523221d3a8d9ca91149e2a2c6338a6ca363421c66ec30519b946be3bd85e119d945ae50d8a15144628644fe916b144146b62bd85730b0e19928b6d16d235146ae19a91410b9146a63308a96a3471cac21851a1896e10ac22451958e9a2a528b6c6c72342146c22390ff22da45041f286a30d8e46543a486490f2202cc218830b210e0cd488283610db546861f2916f22da468c8d042c1858228128d3ca7b14fa463450451a5a10e0cca8d1d16f0a06149c2949189232623dc46a889b11f60bdc8d186d30db214fc5cb8e9aa34710d474b913f0c6a44a4792513fa27e171a8d0d16d086a46543a486490f2218d432282ed001a00244e884311e4a42b446a88b511f6178428286971d5a32928cfca39144a0bc41bf519d9522293c5368a8b08aa141434b87091a7924ce4028932a33729645288a3f14ae460c4f55199a16223da8cbc8f711f623d489488e8a2db01ec63a916c96a72d4c49f51958e9217142e180b3232731d42158076a3230d34514518f885211a28c6c21f1599462e32485c32313149c2948076a30f06dc1f651859fc61e1a8bdc17b18fd45e651e876f152145060539140a2df262451d876f151d45ae17b91218a0a2e5a691c5270a5201d2363c6c722de45f40058d230d4645e2102c2050561348e363916f22fa002c16482cf05ae146c35186ef22f631d487f85c322d604dc0bd81770f0e44843ab8d22a30329345478a8914d6460c4fc512187aa002c16781f505ae0c0c17686ef07ae44848c0518381e237928c0d171152e3af43a6890710be28f46088a28a25f15bc234512185ae004c1eb864508d226548979120a2ff319c535517d836e06bc61d517b8a36003c2a9914121fd45be363801322de1a8c8bc800b02b206dc2e38c75092a11228bcc30705a645de14081f4a2eb0fa41f5800aa26344c454b516f8d8e45ba8b9ca39145a25c44f34ae585ae2b928b8c959152d45be00984490d46015c25b916ba2d645b60db81af0b8d45ae007800b07aa057416785c90e8e07d28b4c07b22cf01f41f6514182f20572363c07b0d8e01f48a083eca2cb1b648adc1e71479322e5368a8b1916293a8a0d1410a361b1c03d800f0c922aec2e18f4109b6137c09b815d02f205ec3c3915aa2c70bc4608515b8a3610d42a9915b22ba458c3ab8792a2c70f5c3a482ed06061e4c3d3912f22c329345358a8f15022a24028c4f900a144be8978989120e243442f8aff22be30445158a2f146a307c51b515f9442286c5118c1f142d312e22a8c4aa2bb1b440f88748a2b72d7418d85810a0145060099141091a11228acca8d22af1bdc5495155826204cc0bf80e6a2a71a5c35d515194b21a5c52b514f95262a3c5088a89229b1c24045514b8dee29f2817d02f141145262908572a2831b1c03e807b22820fb28a3c6f70a0a299a89ad13514d945165be8786a28728bc2828a2ca2831b1c03d8013001e44ec89fc15d227b015c224513b8c92171a899c35f1e7944b654a8a9714be44a45414cf98e9a2a1a4d8c33317220392363c30719f244b41f1807d00261a8c36986d908921b1c25b864319ca44cc2818dcf136144e622a8a669363187436989b0a26b2a0c5278a5f151617847a549b1a26a29345358a8f13622a2289ad13520ed44de37b89f4a26b293c54889b1151544ce18385c9072608dc0fa512ba25629b2898c767152144b61838cf907c610d4363864309ba18cc672904b225944be3a68ebca25b2a5c83b8ebd0e9a241c5b3912b95063ecc52f51298bc2342a893cce50c2a139a363d1270d460f8c183801308921b1c25b8ce50b8e18541c986c503e9449e1838d42a24b0ba41585123865a0ccc1b180e4a2432a4c88fca6b149a2a246338a8ea23b0bbc22a87671609446e6838a26a2330bbc3fb46c78d460c1c0098449096e12ec2e384e7072611b436381f4a22f214c483874d13ee362c53443c5878a016a88ac4bb0891444e03b807505162354154878722231bdc4e8510f956e0cf2886c4950dd9442e0d981ad073d44260d680ad020d441e09a8db3008940de29390369de70f647795105841e0d7419a510386060c1c51483a71479440631e86392173002c85c4b058d2e2c1287fc51b1e8231d42e450fda11e0cca87dc55701723a7a87ccca50a6a141c53050f784fa1bca5afcb5f0ea50bfe17f8810a1eb1c5c3cd50f38e920c0c1828038a1e308b486450ef8d921b4436a823281ff149407f857aa1db1b5461e50eb886a346a874c30506064332873c20f21cb1b5435350e38ae615d423380fd18f5438641f82e0a1bf05ac4b650dd81be25aa86dc6d50d9537ee09e8dfaa1b327e44b78a80a1af1bdc51b50d583ae1042869c555126a008a868c6f7144d433e00684611a9543362328038a17742dc85d50cb939a1b32864c6d50d99431e01e8daaa18b1bdc54b50c388ca1b42860c6950c72038a85fc47f0b4942f6338877ea17706dc27282d72173002400688d6a16f13940db82d7001542d641187daa167127472f50b18dee2352857c46508ce002401c50ad801a00240058014a1571bdc5354e598b9a3962854c5411511429e38f8540a14b1c743cd50a380b6111c2a850a180ae05fc071868c97bb0d6c01e875517ba045a84fc35b007a2d3a84ec6f71491) (q (ReplayFast.packedGroup 6 0x18c430c521385ce102a908c4df18e9483e51e8a9714522564904c3a70705481e83a86ee9c9b05340ab8e4d00b5472e02d828901ae01d28e1c5c307de1722726ce4d00e5461e8a08332a2fb29ac5448c4f149932c61778cb087df06c48a04387801205720cbc197097e0fbc1c391870a4e10ac8e5917d0d461114904920f00aa481c0068dcf2386186a907c937235148361b0832ea40b18cc2735187832e12fc1f786a31dde146c1f1874906120c1c46b4d398a3641f49028576870f0fbc0cb8d390a4e1a8c1c389370786461c3c043879a72111435183ef0a4e472c8be842b032e12fc90685f700b61d241c883870b96483c319800ca38718cc8e1520f859e0b2415852098a4e48248e1520d8a4e186c0a985cb241246a2905c5cb02fa186a8e5c42b0a4e1bcc5728aad0726172c0db91caa4130fa4324800ca387470c2e551ff84fe1bca8eaca5f170229b269cc3ef032e475428d905323fe1a8c1748d38a40f0b2469c51ff832e47542fd91ff07de0f7c1f086db2352367c85c52058c8631ea8bec1b722f9480e3a48309060e2612900c6650af147fe1f183eea3fb19148a48adb0f2547ee5358a271b1627e26c8c6490e3a36428a4c645229137361808dcca3f32b9413f86ef0de6126c396518787f234e669c8748a003400449b5117a05223ea69cc38f070e0ac21f7c197097e1a8c1f78ae51a72461c88b86d91dde146c2f883ed23ef0fcc8ad5187852e23ac0db800ca22f065c88b851b180d445e0cb8d3907de2b948ea85f1230e445a8f9c5b30dda139439651698a92301a88bcd3907de2b940cb85cd07ae301c2a485fb20a645a41f681b303520fcc8ad86d505d211ac39687b10af21bbc51482a908260da488b8bad147a36fe67e8a969a730fbc57286a3032e12fc8f982971a723bbc28d85fd0a92414c3a491f507ce36fc8e351f58f4a2fa28f9c5b30f221bb28f8c5f1180d47ae51c8cfd144934e60cb83ef052e2b948ea851b0bfa414c69c83e71b7e471c3a44bb197621d328e3c30b1a6e2f0c00451c59b3e1b543a48717231e04143684d39832e0fbc14b91d50a9e146c57284bf1a72477436d4d398daa1c5c4a490f31f190a5e2938296990b2e0447d47f786a21fda1f9c74912920c1403942978022127414b43ef8d46065c25f8c8507de11141f991c7238a34e42fa91a89a7306dc69c51c5836e18c48e291eaa3df284c5148c3f13f547b651f8cc514a947ae36c861b030e06248ad91e786c20cd28e3c3f3238e479c8f4d1b31529479e1f98c85032e18742e6863123cb2a545278cd11505471e1f983ef088a10a40cb8c850d4612fc2e684350daa471c8f291a90bea474a8f2c1b722d20fb48438659059e0b2415891d78bee016a8e3c1b70c860f5400682d70da10fce1f78c85036e19241f2800c87df0fbc0cb91d50bf646a21f7c19723aa414c2fd85490a9e32140db86a3097e1734322878f0f2219248c783d50da247943b083e507de0fcc0058fe0a11b423486b51c5926e0fb45a58b7d07f20b3c158516d80ea45b2642c197190a004429391c6a11b33f46834f8194ba40a45354c858d46065c8ea85f10a9e32147c0908d22c9459e51b90098dee28ea7c0c5fb0a9217f428d8f8122b245a4235916723653e062f8854f0d4612fc36a900922b646c47c08303124932160cb91d50a9217f428d917d238a475c8a491e70e9234dc2e58c7509be32128f3d1c5032e17ec2a784bf0b9a479636d91dd22b2478e3a68907121a2eb457f91df22be33f486b51e1945e03c44f351df951e29345358c1f151147768439104a3b703c480b51c58a36065c82986a30e920f948e28bed07f20fc415881f30521476616b8792a3af146c2368855063634dc2e551d5980e065a8e9ca9503ce28b48a18d0aa39b0fd41fb8692a11b3e048e6908ca3a31e845a54b8197023292687c7a71a1d473e17b8b96a39b0c147c051cb89ca00326dfc27d1b7e002a8e4d0870669459e8e4857918ea06cc8b351c98af231fc2e551c788560a5a8e2d17d18ea002414b517d80f606bc63a85ca9a73459c32c4b338f563902363cf0d1a710a5e14b85ca88432974535902915250a5e0be81af02b9065e3638b33032e2b9414b844522fa42ec21091b911ad42ee28d84210f22471437744218a36470c61d4297852e2ccc21091a121761bb214bcb33032e468414b51c5871e1d226e6c3bf066510861f18196852f171c1c986f2832f47142239145238a1114363917d16662b9421a8447052e23ac00488f707da47148be8b3315ca1b1c21a8445088e0a5c4758e290ed600244698039005200cc00b83d50c3a146c1eb87910c8a18d47e986ef002a1d24792853f04da0a2422a82ed052613e423a8887110a314442f8c2b1682233c1c285670e1e1c447118ebf032e1f9214bc51b15ca30ec6e6813702ba226c0b0805502f605dc70587870dde23dc1f6876b0e0e37344698035006e00e40148033002e170c24d83d716ba1e347e980150a7e038c3a484550d220bb479284f908ea221c442885f164e2d041c2837f0d82189431382b9052e10828e2cb3315ca1b1c8e281b711d600348de516d80123a5c00688fb0c8a18d400a916d1e49471659986c7206e46f26e6c5291b9a00228ded1a10892016472f4b339666412c8de51c387221d228e0c00d237f42c44e851bd96660f8c8d451bb95e6) (ReplayFast.packedGroup 6 0x1e492b92250e5a1ec461d86ef0e9206ac0f9828905d2103a922c5810cca15ea919c0a90012154c33c86769f57126c7d5517b84f23ea617282b090c702cc3a4468989363ea233bd22d0b7e062c02d827905c60ac2061c1ff01861b546cf86770d12111c843915a8d1310d48d0923f1d6e140c89646779b3e10d433b852d088e421c6589195152e2a54483890d1bb22eb45f28c5124aa25641d0877b196219742ce8e8324ca05cc92d4677874210d48d08449247e1bcc02b84bb0c6e3adc0e68fa304da171c28185210d22165c09b8c7f07fe1a2405c867714722a4c52d876b05ee0e0c29c8b7710c519de3a68c57120e28b452e885f0ed648ca061c1ff0d46065c21a86db20ea111c33b917b152a421c28d83a10b3a1d34483890d175a2f9442f8c511d0649842a980c30dde09b4154805b02c2491281eccb1207949168c88cb124aa40f692d8a3d152e483c04b9244818732c436e859d12c2139492c85810e5a273402182b305ce098c1a3925524b628f454b8a83145227ec57480c3165640f441a82952489498665883a10172464492dce9f145145ee28d85c30b8a126c91292508cef421c28d852d0cba494c92b846b22f61d2492d8c3b0c3a498c05480090aa60b9c33c867708220d1c54a8cb1074216743a68907121a24145d68be518a2495474192610e0e1bbc154805b02c22a5c932c9590ef612d438188baa4c7496c61d851b24a60c2c9038707152a18743a6890524c32a2c5368a4f08aa2d0292fc34d1d3d497675288baa2f718c42be917aa0eb468422491bd0dda1bcc9168057001e41d403d872ca4b705ec69b517b8a4217148bd8578a4b3148403d92250c8e171292bd2530c6e48942e25253893618cc2e14fa38c6e3e8a928c17b227d44e65428a491c3a44e423a52198b8a17243248c74a4130e0c7bdc37d033205227aec44f156d353e5158a3317e228d2635ca17143e2fc451041ffa3a207fa5b4ca65193627ca4a2c9f513e62e5c4f1429d8f3648442e3428d8d323a02130c29d0e6d07fe0cb82610c960a3487a81ff0a061d1c28d85210a521e5c03987a712892d8e1c1837f057609d24a2c6a3086a112436d91a100ae1bcc2e38c7f04da04dc0d28b6315262a045448a6b128a29325b1c59116c6292c53f8a8714d2296c27c84551f662da423a4b638e9a241c4868b67175a217c6288b631962353c6358df114663ecc5164df18ed64822635ca2f248233f25b1c35d245e01b405c813318ae00ec51f8b6314a9312e63586c083ff098432585c502ae01cc0a68f7b096e016c0cb828d1c9a1bac38381ad026e43d436e818d00f61a8c21a87490f2e0fcc36d846b16ba1e9c11d82ed03b20a4c0ff82e900760ac41d08c4b1be2257c4cf89d71472292c53f8a8714d21dac27c845508fa221c4428bad10be2d04574919f0c4a0f643f14df18e9a241c4868bad10be34946288e5d24ae1dac1c1837f057609d441c8835104607f46f88b8b12762ba26a7ca1b14323ecc50f428d8c9601e403d86a318ea170c3a3851b0a4214a43cd80730e521b1422481f500b20a32130c1971eba146c22382610c6a30ec90c8abb01c6493c0ae87a71a9d493e00481512442016a90cc6352431353647a801511d2234c45a89458e9a13e422a8d4c84c33d7428d82611576111c3518197086a16743a482ed249e4944322878b231e481c37686ef243a16fc13686db24a6024c0548305001225142a99221058a166402d836902c2073c131818b00760e8492c8c4b95262a245358c4b1499496692c895f13ae28e45258a7f09f211f44438bad10be491292cc74d120e24345d6885f18a23a0c92b9245182624ea92bca2b16c628ca92acb511275494e01b807500420c2c14482e91aa1494628d8abb18761e6c87a914101661c7c36d800b23ba0c2a927cfcb0f2e1e5430e86450e0e1c7c0048d1f001642b429f88d30e9a11545a0890484c33d7428d819721fe4504130855295cf05ec5734261a2821d2490c8d3701661914324805502f605dc2cc918f2212493c36d836902560984204524f8daa48e47b3913d8f16103a7aec1971eba44f2926c7a70f2d44fe69b8748a27b065c21a913d0a0614a489f8fa722521c7c9038d22a2533a5c0058f2513a244a447d513f8a4214a43a385030d4610d489f861d0c92463c8b6800b133226548ac874d121e234492189051856243457f890716ce0acc0ec91df249a41dc62b8bd10ac6157c7d98e8f01ea26e453d524d94ae29446278a3ea27f14a43cd9211227d492e3a389991a453f5e0c28fd6a49301540a88075051144f689e8abb247d491e0e7812ca48b1dac1c1837d0ef606640a484b5101e1c0c3e052439be6272a920ca630bc2294291fd1a1237a48b4005513d832e1d2490c864918ea172489e8d36a2db19248b688f6a47b31d490886490f3148ee8b98a149eeb3dd43a6523988622654492523781e626e291ac0a5006948ce17b8382a463178453d522f86ba0cc283ac15d20ea13942e351cba45a125490386ef04f2472a916c6ed05a21bca915c71f1ba548a611581f4a44f29ac52e8a27179627e2912c0790e5a3932911c0790e59488638f82790ddd487e0ab807283ff0ba40f981ff03e20ac41ff8262a38f002c8e3521da1ea367c7e5864b0f163f4c37782cd0861486e391822f0da148663cd92110b85485e105832ca42b))) (q (ReplayFast.packedGroup 6 0x23a446988b523ef00548f8cc6711a94726005822b22ed470e2f08a58853b0564325829ca36f16f41cf51b182b218dc2e3513b871a0a0414e913b236133ae35180c3032e33ac811844900ae26c28bbd177001546c6325800a9e3b408c31a8f1d0b8e43d46a98159001646fa4d8c301076a26c28cec74d120e2d9c37b9194a307339403b8f42a28f451c6764f438dda48b43964df5a2b21d34483890d16ce31448ca86f7079d33ae18084b7077e1a8c1cb8bd51b9a056c392827f04f6464a32ac07d0ca91a5628d91c30aa5030e061869519d617ec7a14ceb8d2a030c6038f428feb467452f469581861b643518ae70fea111c34a854f0be2456c1b091c88d2b1fd4223851b01861b643698ae719d61a548db90750aa51a566fa851b0aa6146c7d5846b0d2a48548ad50f7999227f234ad15b0a363eac05c80e30f5e1a540ea8cb114da2a2c5098a4f145227ec10f803d069203c463c50758a36470c87f8c7500f645026fac58922b533ae3fa844701861a8c5738361210e423c19648f3a45a3eac67547f581861b4c3518ae71dde301c83a80572342301c47987490da645bc36c85210fe92b9e0618df50da62b9a6fac0c30f3a31bc3bf8781097e24dc1578eee95cf030c8d8851b032e1a8c22387490f4a41543cb87950c3a192c3228649241e2b9c91290530b6643dc8c08df5145647dc51a4ae78f4a45a43ad91f111e62b9c2e44df58d46111c3d2920f032e1e543cb86490c8a192c30e90550a361d2436c81ff244a173482985b321ee460c53d8a211bea3b8287bd22d21ee00241855183a30633f448e892111ba23448d39233998a48c6524918d1401460e50b8a1b13ca460c51152258a36154c8e180a9247a0c2c38f800aa41f2fa41b090870a9a0cd28fbca2f13ce460c51b51f18eae1e5c3ca923d0c96192438f91b38012002c18551b18186065c3518eef180e468402b88f30e921e943cb87950c961924925923f0e5145ce6df8a56a1fb49045354dbfa4622a226d2cf67082131ae199832d06ce0392479c7470b923adc69b41ff8f4623ca061c0c303fe17ec60343ff8e221f8a0ffc3ff03fe030c60385f10a9e1b5425f86a322b6421c87e43ff83fe030c0cb8c6b22b2065c061916903fe301c635851b0be2153c36a84bf0b9a1a8c1ff874d120e24344878bad18a223448468045086a28445408a4d198a13e430e8c890cde1e6c6a989f903761c8490889d11b4a04b2635d0f50e2e246a1ffc51b236243cc4a4921d2331097e4ac877a83ff07fc54a81ff018645a425f85cd032e10d460386db0bfa153c82985f10f620ffc174825f07422a5c54ec9591761097e12f840b06d2075c4ce807b153a11ac2bc43ff8e9a241c48691dd175a31441e789590ef631ac5178dbf143507fe0cb80c322d207fc6038d4f0a9e12fc2e6843507fe29a45438a4b08aa29fc54986db09f211d44438bad23ba47aa1ffc197018645a40ff8c071a9e153c25f843507fe1b6a6a7d1491afa138c23543ff8b9a47743a68907121a2eb46288aff079e0ffc6358a2f19fa286a635cc6b074e353a1ffc2890ef61cbc3b58a2b146a239c51743cf951229ac5408bf114990a263bd87390ed628ac51a8c1d145d07fe8f880c383fe030c3c382890daa0f3c1e5915a851307fc54a81ff0512030c3c391cb234246cc29085c91d6e49421e7d20f01850a268fb8d9f0daa07fc061877f0f0e0e84907914507960f341e783ff096e111c72f86f3247e079c00781f319620a2450a80e71a86424c8b9520f8f5a1dfa8fbc1ff01861e1c83a91cb888e2df23faca3d15222a2c50981f105ee087c34b8c8b0fe946f62c5901aa32b2a3c5338a7d1f6629628a6c575225f1384235512d8e9a440e5ac8c8895f3421c57c503d952a2a44545914d14253fce499925c9f7f02b401a4c8b95fe322a5c9c52117253e8e51d8a330bc228b2731c1f12259030e06181ff23510a260da828899e706b42bd4289835a171a0f8ce6314bd030e0ff86a3032e030c0f886d51b3e0a242238cf31b3e146c7df86ef240e10c41668fa323961b4461d912f0aa53efe38d90b89f47492402d917b070d33ce0ff80c303e21b546cf81970512146c21a91f70a3614b42ce865d0c6e30ec0ab80730e920fcc8ca8a97152a241c4868dd9175a2f946288e8305da495451e8a29244a3a9467e4289a34211248de923f0dda1bcc87b84bb1ece09b414487b1081e06ac0d285c685133adc2908fa30c6e07342cb85c7081204dc1af8cb1232a241c42f920e83e307fc06186a3032e10d436d90750476146c2238fab08d60a240f887b104be06ec3a482ed0cee30ec30e86591f7e0c14057800917360acc17381d7081605841a38a950b3a1d346798907121a1c1c5d68be510be314437792551d0609b451e8a9714520e9c81e4fbf8c3a1ec411d908f0616481c005870705960acc2058347152a33ce3a789df12ce28f454b8a831452293c483890d0ed633cc27c8bad1a4a3fcc39b467782ee34da12fcfbf04be103a0f8c51b1f560a240f88c3b0e9248cc28d87491f56423c185920700160b2c8bd805b03a619dc20480b9068e2a54176925b22062a5a0f8c65d0a363eac296859d228247742a9858b0e92010c0598d37061605840f8920700160b2c1318347152a32c43a68907121a2eb45f28c5124aa3a0c912ca9722064992144c51b1f56) (q (ReplayFast.packedGroup 6 0x2b1c0cb90530bf60aa415287b1081d0a7612b85b50b6217340cb8435018645a414e8975126e17ec3a4838b061223ec4748985242925d625f84490b6a414c1c58f2d061246621c5c30704f60e7a14ec257032e030c8b48ceb0b6616c42e684351b0e0a741848d570de623a44c2834d04fe00548298c84853b16c43a44257853a0044293842b0716095c2e1438b8f0e172475b874907163f8a12bc29d0856366412b918712ea48128d5c7a5081e3d9c3ca49758c96149c90c801112ea015c21580130d461d241858361210e46aa928c6430c8e003269cc6470afe34e2926c4e50e55470e31986370019461e14e842b0a4e17240a98eb7240a19247d4800ca30b470c53e516d86020ed41b0913d872e0b142054fa98d46110c737d0671f52016a12bc29d0856149c12b85c29beb3f8c8c3428f8b0a040212bc29d0856149c0088df504ae172475b918484af37d414e842b032e3664902852708563adc324800d0c6a191400980110b9225d402a828f02ee3f8c30e82570852004c0088435088a1b6c8ac874d120e24145b38c2b1cde465212bc25705ce44f2737c7230da21d24163830b08120d7c37b8e6e84af0b9c204825705b137d614e842b0a4e17240a9916d1be941c63c3844120e145b6221916c9beb0a742158d990a4e17240a98eb7240a192432286351bea0032924c0f1209937d621484350d461114221805b04ee37d43a4872307161b4491fc2c70561489e37b9160a41f0e841585205853a10ac6cc91a8a3930efc1cb4fa984ee3ea281cc505189d36662938eb71f56315e916800c853b0a740618d992072030c14e8d9918ae129c8d8c5c9201b0e2c3a44d9998ae0a7406181970f0e36648dd91b1060e40326ccc053094e408c8cc4c57853a030c6cc8c57207144764c2895c98af065c0618d870c3a366462b911d032e030c6c38c57053a1b4c7d592250e91366662b829d0186065c6a68d9915e6420403a807704fe1bbc6ac8cd89b3318740cb80c31a9a315c6cc911d83fe447432291f722ef23d445a9177002947161ca86f2a2ef10d436c88b111a613e422a821f08ea22145938c2b238936660cb80c31a9a315c14e86d30db23eac47991a1096e16fc1cc839b06123f9413f828500e6196402d82eb0b123a443d78fd69b0f33942df8d949a9b0c1c6c34c57a39245dc62b829d0186065c21a86a31f56366490784b7241e16fc6ca8d4d2373483c2df8d951f5648941cf827f050a016c0c288d7240a46e2912c30907120c9e03a83269b33366490e8d4d8c8a18d48fb8d4ca43b3d0c2df91270731366618382871b3207d2907c5c9071b0e343794d95860e3652902c1b5016d47de325830902b63e448dc51c9a2ee030c14e908104fe1a8c8e49125076e42028e4cc570db508ae11582d8a38b313c39f86bea2ef030c14e805322ed46c62e185c5096e054c02d5197860e48fa8bbc0c3053a46ec253902311ae0a7406191bb18ae4864322815b241d45b655e805aa27705641cf512986121d2288ecd9f032e487438b8d7d08d1315e14e80c300a60a7462b80c31f9a44743a491278612235a88ec1970e2e35f48e2511589c213943684c57853a030c62b90ff02b61d241c583070f0e466262bc0c3053a10d48d090230b923adc2e18c571e3b1d245e5c3071795315e3a4838b060e1e1c8b6429d8a360a7436985290a42030c0cb84350db2468462b8ce50dda460c469907f002a22c438381ff08aa23d427c8c4b843e312a62bc29d0186373c14e86d319d6065c62b8f1d2351335e8ef8cd7244d444e509906985de2e5a78ec6a30e8e1e9478e4f79981a477a78ec7970f2a19244cc872898af14a42908503118a234c47b907f002a447446a47678a52140c47488c511ee41fc17788d5069a1d9c2a24bcb80ea01dc03991a2853b14a4290851b0186065c5e591a10b22315c924829d1e3a235a14ec29d18af030c28d8bcb234214842c891150d4614a42818ceb086a315c83488e9118a234c00b803311ee41fc00a834d08aa1d4c483890d120a0bbc6288aff18563e7423a8c4f18c2235426386ed0e0e3de2834c0c30d462f2c28d9115234214842c891b10a364684061852108da065c36d91c90c6649348934c578a4211b48d88529178e47da5e5c5290a36140c675843517961b54022844900ae039c924906911d223ec462803500ea01dc0398c57244a44a2834cbcb053b492428d91a10d46030c0cb8ce5053a46a22dec6f715010a763a3829d0b7a366483491768b7b1d1c89d839f03ea16f4362879a97971a8c29485210a3633ac21a844900ae039c8cb920511d2008447d88c5006a00541a68753120e2d9c5e59112a40b146c8d080c32362112425d852108da1b6c8e486330d161e9c8935197a49214a428d8503086a465c290851b2492468428180c3086a33948ac874d120e24345b38c51232a0f3c83b920514ae319c51f52058e9a241c5b38d0b1f6636fc6338a44a3ef1b6c8c18615240a472447488d323ee41fa8e4c7472391492682580c2a483016c91fc3b7201948960639113916e07540964d95850e0e7a675c0c3032e0c046759113097e153c82983bf1b2a3732889c0c319d6444c2a69224a47b0c041da9132a44b1a8c2238dcca227065c0618ceb0a36154c06c80e10602111c1df805b072e2f5413f827b02b2444a675cc0719d548568148014a41f) (ReplayFast.packedGroup 6 0x2b946d04fe18be6475a7d4c57b1f0303f42cd4d8790aa15ea675c00d18f63f1266bc5f10aa1323e1d6877a98d715442ab80df0b312b9e79690528d8f125c03b467b892e00322dbc059191d139e5ea839d059e0a2a14ec34905de087c5e442918e921aac293820911d1095e46288b511d222c41a89118832f0abc1cd40c384f61b4c148829d032e1e5c3d0819704f60a7414890f50f36484439086c30f2e354c12b85cd086a139c0618f89088a1e9c7c044e7897e330416d8c070a36172c3a48159060e46fa16dc527001a05642e5429184ae0a442fd85f504f60b6c06184290c02149c14e842b0b9631fc008815d1726069403c807b002624dc25f85cd032e10d436a91d31e1a43bc3958d87158d0b6e0cb8257052224dc2db83c30bf617d4300827b053a12fc35186d509fa468422485cb002210a47d489b102b2003427387070e920e5415882db152a376c4868d250843293c7cb8a8285230a7412b81970522146c8298445018610842dc8ae704fe1b1a210c257052209ec22280c30a36414c14e85cb23fe056c78e429184f60a7412b84bf0b9a065c21a91a10892004400985270852172c0be805b0c360a4463f815d00f601e40d28b9308422b1c15482a519d5108639590ee8523016c29385cb23fe056414884210dee31aa148c5730b0a23f213dc27b1bfe0a4213dc257097e0a7413d867b0186149c21582910022065c2e5817d02ba016c30d807b034a1ebc25e875b081a0ab4208429199ae47441484cd78cf6030c0088257052218042158527053a172c0ae807900f624dc00986a3097e2df436d8f4305d23f82148c67b018610ac293801104f60a7412b84bf032e172c0be815d00b6186c03d8079034a0a4466b8ac705520a943d3840e99af1ca43d38798953b28145328a67043e454a148c67b018610ac293829d0b96004412b817d02ba01e403d84bf00b609ec21480130d46173421a86db1e860a4466b915908420ba415883a11539335e0be8c7f0af519ee351827b053a095c25f81970cf6335c77781ff0f2e4684293879d241516de3a385b71e59445e03a872899af335c8e8867a9a73295427c8a3e99af19ec351827b053a095c25f85cd032e10d48d084490db6004429384290b9605f402d861b23fe19fc66b83bf0602448a66bc7a720ce1f64174840f081607541a38cd722b22e0483b4c6b9a72299a33fc9090cfa452233dc6a304f60a7412b84bf086a19fc36c8eef2342004429384290b9605f40ac805b23fe31ac6ff867a8d032954504912114f919ee0be801101ce1854022861b19864424737800d09ce19ec340812d0cc2335a635c3bf060231aa33fc6a304f60a7412b84bf0cfe24dc30085f51cde468422484fd23fe149c21486150b96139c0ac800c8cff09ec14e8257097e17340cb84350cfe016c0a9818910de0e643a383070612172c8c9849d09360a148b4898500e63a5c0059117215919fe0cb8257053a09ec25f80550c36468422486db23fe18542938ae702b210a402a84bf20ce3ea4174800d09ce19fc340840e9f4b087c5014d39951a40a452c4c4ba2a61b0422a8a4884f70a7469c819704f61e6c38382570be2152428d84350db211143a48d4f01860c1c184801511a622d447a88b109f211546254dcd9b9a0c0415391c884f734e412b85f10bf6414c2a4851b053a12fc2e68197086a11146a780c3224e4584573915902b61d34483890d175a3144858830704f60e5c1d0877b1f4a44e45695127a0a609fc731d1ff0b7225d269cc2570be217ec82985490a360a740cb8435088a030c69c919715ce056c46a8c85244d34e68ff827f0b72126c1c58f2d244a0e6a642c039006a15e2573c5cb07163cb418491928d8f414c37985b90716449c79645b185521bca14ec5b10d8e191c32186450c620a7412b84bf032e1124351800d1bfe186c0c3818915ce479c8b24ae78312060c43782c5190916c62d886c692eb419c1cd45b184ae414c321829d0b6a16c40cb86d30e9211145ff80c31a720e2c18480748d8f0a7412b85b1097e25d473189370f3a1e041e18ae70022004c3635177949229f45428f4b14b13f8e5158a33145a3d2c51a4e6384ae12fc0cb829d12ea07fc731861b0312060c02a86d92355398e4ba825720a6065c14e81ff0b6a16c430e86d30e921114061838b061245da4bac9751bfe0a72642c40f0eb210224bac29d04ae16cc369897512c21bb48d44975853a1b6436982570b6612fc0cb85f10bee18cc31b86730cea112402d8f43001a004c30a82e5081e08d415482d8853b0a7432282571cc617d430e85cd23c90a7612b8e630bea24dc6428975053a10a430e85cd032e10d43518fe30c92192c00691870e462fd4368877d059a48fa8c3d18714fe296c5348a87233b3d2c5255187a30e40a45318cd11481461e52c8a3f14aa29440288a569fc725d412b8e630bea19549268197097e0a740098429190a3f8c14886a3126e2df415882e921de1b6a7f1c9370b6a1874587924d21de1fd2587c3c3161d398e642897504ae173421a8e631f0219148d44f81a2b246747c04e638c6a25d48d44c85888a0a724bac29d0026095c2d985cd032e10d45638689245a470c928800d0c9606ac4ba8c851cbe0aa46c3c2a5086a33ae204834723aa2a52642c64b04fe24dc7314975853a095c2d9922d0d12003432581ab2386)))) (q (q (ReplayFast.packedGroup 6 0x1dea7b5c13904f64ae42fc85fd0a361d2469b85cb10aa12846c3914900223daa8bfc3cf0a1209ec09c84e309be3e24973874d120e24345d68aff21c3477c90a92f69f5340dc6a7c5b721652d2e1538ac6918b2d2c67585b70b8617140d68d86879f04e413d86db0fa208ec284871f0e3a45945a583cf04f604e438e871f0db61f448b28b4b08de242c3a6890d15fe241c5d68707118a1aac10180730a52055c2e285cd02720f9c13d86db22ca0a241d08d290d56080c12c8e5f081212540e4805a918b35044624b4b8272148467592c5216611ac7d48d4e8fa3146c8b292848a134bac54487d1151e1c2434b916f14760bdc54089a312c61b6c526823b09f22d2c52e874d120e243448288731a4a2bfc28482610e6e2b346c782ff056a43825a5d2eb149a1b6c3e88a8f151245fc13d81391afa4b4c8b290528fa31b6c975827b047636c427f92ef08de2d2c1e7ca4d151229ac22a8a8109f2276c4d1896314ba1d34655890d120a03d407880f318a22bfc61583cf08f64adc21b803f0c4a2adc3e886bf18771a6c5644b4ba5da30ec5a592b88117022c51a8709146d4bee13d92f0a42b485487e9173183e4612975d2f525d61d3497c8907175a1b6c13d92f6a5f31bdc8c252f78d56083c84652f584f64bc409c524fa40e493c03a52f38db60b9c13d910d0c36060c0c48d2908112316005800924fa2312978d2d10f354bbe09c852125d14bae973813904f64bac3cd52eda0a61aac15386eea5d7146c96983e707ca17f42fc92d119212d2e4898b4b1c994ba66be92c507ca33aa973c27b00f64ae482991650db54b9638e8db0a5c70f941f389d0a5c30ba420452c1947629749608a6aa5bf24d47c280dd0b314b761f5807324ef14a493b43878b8a1a440d28177070d4b6e108905318d54b6625c85caa5af0b041a88a04a5ab12041d38e28a47f1dac91f52d398763e140d79140a5a32b94967c6ef0f8e1aaa573c30915cd4b3664d819112d94b2e2888627156d4b2630e8666a5331dbc94c455b920a2afc4868aff120e0d4410f82f70ab54a86287851125414a364e7928d13754b1e07a89b895cf16d457343398d7e0ce44085185a30a2a3a648c387001a3242962c645258706cc0d78d870b954b0628282f710214afe31a85f703a61a4295ec36908214aee4c88074a573146c2e291410aad4ade544903914b9366624e8d98a32701548c952b586c604d412e8334a5670f9c32587989217149c48552b181f600d2957c9c11c9514ce388872f0a662aca956c27f255a2b1c46b40278f5a009a956c27f20594aae16681ef04714aa62ff877ea54f3e1c22b8ab7068131a61a68c68a54b0a1c0fa52a382fe060419752a1844a2b2294fc35313f54a763eb82ff9c5e0bfc564529b860e0e72722c1b71c890b3e1678398a5330bc44084c9d8b8632742e3529790b60d0a792c00d1e494a5683383df081d4a4e51982f1143d4a4604480850cdd4a3e39f8b030d7d4a3604480831386115423d528b88aa2c32944d06724e14a1e28d85509aab288c1d38a368b2f01dc25041d19fc21a2c34881d102ee35542cb5285a0a648742e184950e4a3e12859c01321654a0e5198cfd143d4a061b481d50825231644d8cfd118949fe24a8ce4a4fb23ec2f088f4a27314840ad830922722f141cf8647050a002293dcce51a9a49e624a9066a4ef0c2489c5083a0a6420a102c27d040920860048e9a878b49c441083c4a4eb3c343c35273877e0c04938c399072e054c931526d843e092a931c27f00b540f6018802f0d7d3d2649b90809697125426045bb875e3d220dec5eb02ea1dea09cd26304f62d2c3d681390b761aac934927122b504e613d81391a8240f209cd26315162a443848b4b0f5a2a0c54a89a712ce277c51485bb147a45e48ad82f10476293c27c874d120e2434487885f1a4a2bfc46886f9084209845b98acd08a60ad4170883f10821f8c56783a5027206f41bf81a10cd949a69369268a4e3080c1068e5f126e49be24a9144a4db0abc1048f0d24d7125472f5269842224dc3c35267a12224da932c35313c9498e54b85bb147a09ec36d8d41152a28a48c891b51556241a2f4c5eb0bd21f5a930c0db0669497634c86b89533146c54c408b946a27fc0458a36a49b080c3554aab97ca493219dc45506762aaa92dc34d1431496683f8c191169464e28d80e12325495e3de88c2a49b2a94595523f874e0bc41be52279652360e34d8d829fe712d47f94e87843a3a1a912c35113fd48768298c3aa42b2934905ca3f0bc22912363c6c723154816526845514d5479e1c884970b954006800877e8b7716ec06186ab0db6083449b904aa3af0c242948748a05b0c24816512397f6084449b45bb818646a48eb91e511ae14a489186890b762b940db90b8a3cb149c8ea51d7860e46e667282872392125424d86ef040e016c396815315ca36522ddc6891e8612742df85bb0b6612546ca91b92439448e184815b22722bcc2e591f915ca125424d805b224600228eac49d08661bb48e9c4e31e854726672828703ea126c37782d50e59464e8298556a30f149c2e285c302a6124402d516996e62a3a8b2c20d0d5544e60ad8af31e5a0e642e590531fc2062425c861a832f1aac48181970425448e0d991229d2f002474b51278a4e14a40395123830e02da890c50518c14466437861a9b43) (q (ReplayFast.packedGroup 6 0x2a945e444e983a21b6413d850909d21ba48ad44e9952e14240e886d9008a456c97b8cb1145228f452f84e914d94bde3d7858f03aa0db425e807b20394bbe34b8e6a89d30e9c8f78a4f142613a44fd4e6b9cd6307280bc7a520aa4bbc3cb89e7146e0f5c078834b202d4bce3db884105c14b1629092c503a146b629085c50b8621548d6522380f6488a967c2e505b11426284827b0a364b3c7c2874906461aaa967c50904f642448294d518e122a42374c51b0be216242a8450983a209ec9678d5125e21e948ab87970f264b8c26f86ab04121ba48c585090b953a6e0be8d369aa34b3c0e8827b1d36354462581ff0f461e4c4ec84d9250a4afc918d09100b535460e892b30eae0a42625c1d10f4a074436c87930e0e1e5c4ec90771aa2236c625821f2462307c5064e9ba59e074436c827b25e62f843d187930e3e1c74237890b03fe0f5c59090e1001600248568e9b1fd623ec46984550a0a4bd610f9296a5e74b3c0e892f30a424acc7d487490b0e43cc1f9850116b94bce96781d104f61b647f4c7a525de30543cb87930ed6242c1f383e50e0e1c740058009215a3a6c019927d11f6234c00b802908aa0bdc10f85050d82236c470870316ce2eb4439881d2016325434c869b1fd2159279ccf390d714b3e8d48c1984f630628eac521256647541f987490b0e43cc280857a9a7728bc8a189ff13ce115410f8c6d1a761b02691c36100db0c0c0364c198d56479410882091cbe126c9678d23183201d2967c72d259d4b1695987570f2e0a443c992c515aa0b5c67552f18f4a1e5c3c9871d25c54bbe3d287970f260f941f3871d1c514bae64d92aea5d315fc9594c3f89d230fa94bcc6d01e20d3c94b88b2826707542c78133203a06cc20652e783d200da1e7ca0914c6295422a8505079d3a8e7518a04a56714849598574a56f00440804be18b0614845f092b38ae62154778528580f6015c2f9848d1939495e38e911685231e4c1488796a2af457c959514988aa2c127b0c34914490f3e17b8e6b19010a4667089d883a307441488a8d079e455a778c5c31ec2172a48fc0f1118b0d3c1a042b1841a0ac2148c13923a209ec0e88139152623143a3851b0a4214a452d8ef1141e4bd4383871d0e3e3a5c8708a7f0bc20a4448f4ef183a22314293852911d209ec92648c583a209ec09c88c5206e2aec2e285c3092a3bc438f8e9702ae05349424ef1827223142e184950b8a2aec81b81d12291231646286da9c930d24558491f94d228e43b58a8713ae267c4af8a2523d60bc448e88a111ba39246528ae3192a086434c870309662b12462c13903a23bc438e871f1d2e0f9c0c687070b9a28e4549876b04f62a1c4cf895f0b3a1f445258a5b118a29a428284551a8228948f5891f05e2247448b84ef09f2228440c8b410c5a2b8c34d869924ad247e2828a390ed6275c4cf895f144a47ac178891d123e228440c8d25192a393c571869b0d32098456248c5827209ec3e88f1911893bc677886daa53b0f943cd4ef183a209ec9768a5b221a17345498a870272292c94e8a690a0a11546d892b71d2e0f9c95987a70c3635040c1817d23d606e448e80e91de14ade13d92ed02720f943cc87a725e54a766d892e8a50b23a47b4805aa4971a643dd520fa06e487c2e251499c9a493c74b511787ca0f9c74b4e499c9229a27b4c2070d5539665058a0d0d2e280c5028a0d13fa141494c4df589be12825e9cbd30f0d23965338af113e91d9e2fd92b88dd314a42939189222d19fe3848a6482bb01ec008849702ba172a33ec7870b8a0abc0bd805a83a307441e7d1d1027107460e886da851f0bc45d6885f211a396460841d1827209ec1e781d10cfa457c8a4870722de0a3c4b189a313b62a2451d8a4d151e297463386970e9a29ac483890d120a148467088e515fe276437c8b730896113c2bd8f890cfe11fc2e286e918fe1bec139816125390a3e0e8867d22be0f3c13d828f0e8e14a43b3820f241e37d492585c709be1ca23b3c527249a1d9a147c27b03a20a3c7b4521589c6137c2198076851f04e40e8867d22be1d241e78ce113b20a3c484515f80f601e43944f69a27e35043a68907121a2bfc7b4915ea41f42447f051498be24ae233ec1390f260f3c3d38138851f0a3c2fb867d1a6e45248bfc8550b950a3e2e185c510aa361c059828f229144fe51a8a2b145e319c51b50e18f4e3fe20e8c1d10db53e863818f6b8e022b0a0e8c3cf04f604e48b28fe1206e3dac0e892f10e3e27443f58529249a23da3f5cfe10fd6170a0e8c139079e09ec8b28fe1206e3dac0e8852925ea1c7c7d0924d00e53e86714874d120e3da46a084809ed30d3455541d182720f3c13d91651fc23da47b585c3092a038c02d87a703a13dae13d807d0e3a4b3a7b4c27b0fa21b6a670c4e31f410f3e1e786da815b02b467085cb097217126a8cbad09be01ec13d8d5123124be43558209211935462e585c30a1305f489f43cf879e142413d813922fe1ca416a82cb1ed21d34483890d175a2bfc870874d121a2bfc29087491ed62a245478b73089645242bd859b024602bc3558d5104060c2a7b5c907175a4be497b4f698a120f3c8bf872905960b54168807922de09ec95c85cd20a608347b5920f15122a045268a6b23be13e422a88e115fe2d1c486847b0eaa00ec7b4520f841a1d344838bad241e) (ReplayFast.packedGroup 6 0x47de64d89faa3b7002400691da97af0024006800b11a51c9e3938bd715d5476e00588faa3ab1c2452c51c78022004c18551738a1e115c632516d89b21e4a8b5c6b50ac92b162e68fe10a6e2b8c1498ac498bf317c01384e918be456454a87a725ca445c3cb4c5f89d22a1c0d4916b0d2e382454644ed94fe267c4eb895f152617841d3869b0d321ce4282877b123a245c49088a1184e21744688fb322c62b8c56487bb0f6e204c43a880d1b2e12ac4e2843d0aca13b462f8ef320dd45ae274910f94b6443c51c51638192178c29b510f94fe29a42828de11526474454a5089819214da805c70320152f2e1848bca99b7141c844450b85ea142a610cc6f19b5182e610860b0efd3fee38b87a30f2618fc3ca81b715ca10c2732c33f01ea03cc8874df39be63fea09dce650275121e3b6848687031dac1c0500b8ed6402a89ec51b25b52c9634b8b24938b00c44e24bc986aa2f2266cc4df19b144ae1ef913c89cf0c0427350a1830e4282819c21f2065088e34d8222a2030f7c8b64dcd80b2373283ac54f20e942263b490889f2b004c7904ca18b9e32827c4c6451f11142e2858f949c33336c70c50e18e3e4aea84ad1f715e537c61788df0852f0a5c81b506f8ed6458a82ec7a720dd3aee28d8eba9cf70d5c73d484d8f4e213280bc5fb250d404631d9100a00b0c0c84a4d6d80fa35b233bc54f202106960d286769aaf0c046ab4fe7834a40127e2c42b1fcd3dc656787d71566088c5644de185e217843b58f4519f9365e2828c550cce19bc31381c29a7712cc21e42238e22088c35d4d038e1e2aca389c713044e454a666c09716c5321e68186a697c3084435344e997c21eac2744be189d21dfc27481a90bfe30ca462d2a9186514266cb8a5089d313a45f088c509d214241b5836122b514263d2879305221e5c56a871f0a11231666684e9190e23147d491ad180e4752666cc87235132a6620820f04cf09ac13382e70471321e0d486e8918b06a437491a909d206a42908fa90e921a9c0f6830b0a4202cc0578bc51f8913a60d484e9118a1ebc5ce48c5835213a41b086e9152e06a427483610dd223145364b6b8a22321a462c1a909d20d843748959151628f454181f114be231417b8a5f150617844ef89a712ce2a2c89a8a4f0c4a189c27c84551bc1231617b89df134e259c0788b6b10a62e34509821f11892dae2f08b67175a21cc64a8ae916431a6434d80bd1591275625f86a489d332c47b8901703521d9465884e914a228bc50d89ed074e031c1a58315108a2afc53687af03fe2ee41eb82c089d313a451e81a90eca371459044e983521d943d78cb103fe43843c9875f17720f5c1f283f5068e13a438e8d010016002496a800d1fd6275447d44e98e0e2dac3b583d7196227648b584d9195213a25b5cd3b146913a61d38ccd16d627cc4fa869709d133366668a5693ab031c1a589d49ee332c47b89017951229745358505152e1e949788bb922de2a3c5cb8a109ee33dc451e8f7103523de65418a5f1452178467e891d114237148954f7183521e943ae8f318ebe0db42c94b2194be28a459089fa9d4731d43524e6ba3421a926f0ce61119a2474337892d0e06070c3808de09cc314144508c2711ba206464a85650d321a6c04a8b030f6e1b043888ab29c131a9c6fac6a51a07468464ed22d0f8e1bca625c183037130fe3a481ed0d4d30462e285cb097212840e88d028ecb1ebc2c7876496430bdc1d3834b1e612186078821f1e751dbe22a92f48dd31e943af45098a424b0c6754179855e016a072c0a702f20392274c2f10a0a2dac4f489f50ede39aa0e8c0110a5237d42e541a9835237fc0e842899d5a14d20d4c1d103522a24284828904f613a459085408a1306a45448a3503a20a242748a210db238249628a0b14ca0d2428481ff0f461e4c16b85410e3a438429f450994ae141454483a705e2273c4cb895722e633f4730891d01820324450884920ba3292274c1a9151215040d48289258a09ec97d871d08de242c355820924b10a2654581a983a209ec36c84e9258a06a43748289149a2844535845520aa4bc47bc90d885131424658827b035213a461f916f1a0e074428d92c50f4a455c3cb879325720f5c38389d90b9a137c2e58137051228bc5158455202d0a261d38c1110c220f446e8923051130fe0e884e90a1209ec0d48b218a361d2428d87a50f2e1e4c96983e507ce1c742fe91c68353074427492c50db2142462581ff0f460f5c3c98707035228ec5268a1114d6289c22a8349043e3dc436041a983a213a496285090db2312c65881ff0f461e4c16b870707ae06a48b7872922be3a8c59084df09b24afc64e85cd22d60d247f48c3f074e34ee69d8a2a9fd32a7458082c0987f0d246668b6b187e27a2666ca3f13d6296422a91da8353074496281ff0f461e4c16b87070db209ec38e846f121633345158e291a7606a42c784bc999b1b640ff87a30f261c746808cb105ae0e9c8708b21215a002c0048ccd1fd53a8e7518a01140a4bbc5064c3f8a0a30fc22a8b0513e9333647d88d3187e22c2625c50903a213a49628cb1189629745268a6b0a0a11549788ccc9897074427492c50db209ec62592c51fd20742666d16f160a2a3a274c1d109d24ba427481d117c2142465881d109d21b6413d81e7199a297c4ff8a2b25660d2410f858713ce))) (q (q (ReplayFast.packedGroup 6 0x17128dcc787098241ca8d5c20d0d5945de26d85caa26b124483950a7963a24da812c4290d493dae33285ca9ddb14842b988550b8536861578da09cd315c40964d19a4ae47fa340c74b079e1a0468c83e31b9e29ac92c90769a331a0453649519dda1dea392c2ef12a11a0634083610e960f3c18083b5065e35fc1088c370e4a1e948fa83e32356049c73447259bfe1d2c1e786811afe0824108836106020ed419791a9076a0c0473c927100b61c941f083df030e42e44b0c49b23121722340cdff12c236bc4b08dff21521d2c1e78d1912c21e948ab83e30f2e19245dc8f6b143e2b4c17786809ed737fc4b08d190f4a1d2c1e783e30f2e18743ca870722ee2a3c34b9025149934666ff89612351322e8a58a8092c337fc3a583cf12c21e941f18c5f246e429c7d3879725b6476c4e8800d00123c9430e927d1e96234a4b0ca5f15161d2c1e78e7920ce322c9388d4d12c1322e89a8c8b25ea14143a583cf07ae0f841ef8a291506259c4d389df142642e42f082ef0692087c261833d1a32214c48e8b6710e616ec3818ae30d321a6c7b54e79a4fe39e289ac74b079e4bf497a874b079e37fc8e48e7920ce49c41f083df226a42e430e849b23124be273cc49523e646247a14c8ba5ea1d2c1e792fb1426087c97e91b91452284c1a4873d0e7237fc73c91f320ce49c41eb833d1916215a97dc74b079e4bec97ec30712c30c244b088d6a5f71d2c1e792fb2393080c8e452fb8e960f3c6ff8e7923e6419c93883e107be42e424d91350c3a4be62e185cb02a6186a97acdff152d258624e8cd312c21bb2978d2db1f5242b2678ccf106794ba617d87baa5bb03d47254ae18a0a2b8296dcc5f001645d480444e786020824952404f86020efc027832f0422039427352c3a046235a8bbc5e10dee45da8f9c495245a3d0c47991f30916172c0ad9182a5530c041df804f065e084406d805aa247448c92ec6ab01861a9a92ccc5f1f4e402485652578b720e6a91bcc5f23de0fac972853ea3df317c7d390090a7d46768708a80a2fb3cb4145510f88ae49724b7c45512dd438637b8a7d18be4b947c88f24a14f192c1f58796a07307043354f9187d6402262fcc5f0612056c7c8500982b236547d4c0790c964b74730c49d05b5317e38f828521c2127437a46bd81ea48da276c4e90c6a28a21e7c3cf152a0f3c2768a2514d228e48e88a870d7a1a5c546869b0d321d045498a5b0a0a29fc4cf89d712be317c30e862703522e34507821f1cc201bc42988ab068a1594620895f13ae28e41ec89b901263ea4474406f96ce01ba730c6270c4a17843b5855d01e63984564891d15d13e3e429834098bf17848ce49dd8f2e495c3c946bd94b629fc51c91d1152617843b58505150e267c4eb895f05ee21cc40888ab1196236c44e89170a6e02e43bd8703125a1c041d08acf220a283c5a1853319910f3e2748c5f09da3e3c1e78dff13ba2a5c27683cf1f1e277435e4951942627ec8fb821f069e03c44a849dd8d2e37fc3a0873909d2192432587a524b240249718a8f13ba2742804c4e90c92192c1b087a5257e18745db90090d031a0495d8f24a01317847a5917725762f5a7f1d2d10f293e3e6ff84e90c3a288450d8a19143e289c2f08f4b142d0f3e27483cf18bf37fc5448a8b0c92192c3d2853f07ca429c3ca43cf879e317a6dfc7c70de10f3e6ff83cf152e0f3c35ec4e90c3a44d21e7cdff09d21874324864b0f4a0f3c80492c2879f0d843d28dbf079e42ac95f43cf8f4a14145db86bd0ed63e3c1e78a448d7b4b8c508917d149a1e5410f88af08aa1c1c57f86bc9f1f14143b585e11e9628045eb82f7172e0f944ee91769b7f1e948ed8a5d07ca1e5438f8cec98bf28a427486490c961e9468084810f2a1c7c5118dff21a12b165818acc8cab0b543ca44ed98be11c42768635152913b62388a39150e29a452d8c5f0b3a2b1434b8a8d1b7e195427686891e8647cc9374dbf94fe141451c895f0c3a0c348e88a930bc247ac7708fe312392b16887847198be11c431a8dbf147a18d431986370c3a2b145454e6b9cd63d0a562cdff14be1a6c34c86970e7e29b44d3896713be2a5c85c8a91074e293c81c88ab16ce2f947278ac50e820c349168d99092a468477786a503ee1b64795804523de0d1c0ea858f203936fe62f84710c6a2a2c62f84710c6a28f42388f8f18be11c431a8dbf152d3de607889e89b7f1dac31a861d14be29b4178850518ca11545274d3d808a4072238cc5f1a7a37fc7bc8a6514ae29ec51a873f0c3a36fc5448ee119fa247452388a1184e3ecc238855e9ef34aa46ff8a3d25520c340f386d91ef22a5a954c6970c3a192432587a5257e37fc95452c3946e4aec71452bf94ce4aec85652a98f4a496434b92a907ca1e5438f918514fa3d2c52452a980120034792800b13a249f47a58bd6a4b3454495d91da9fc7228461389c50abd34f669e8a6514ae28d453d92591bfe2a2269ecc5f1a7a29b430e92a91bfe3e8c7f152a9a55234f46ff8a9724b22a0a954ca5f1a7b192c3248d3d1c521e941f287950e3e37fc8b34d3d8c92192c95487a50c3a34f485683e50f2a1c7c6ff90989a7b37fc3d28d3d15023c941f287950e3e452a69ec5050f4a496497187950e0e34f422a8a4ca5770f944ee52a98f4a476c1f287950e3e37fc6d7528798b227ea92cc5051bc1) (ReplayFast.packedGroup 6 0xb1c0db81590c8e01e40278bcb22261d1c2b74bcb80f6004c2348d188adf013c3698925058e013c03c81b702b2444c5e5830900f640242178dc71d6d0b1e492804f058e15bc29385290a4241fc4ae91190cb115be0278925058e37fc83f86d322760f54731865908ca15bc89c8f6b130941fe02786d30c660f547318f6b0c66440483f42c7809e1b4c492804f2276468c1ea8f1d058e1d1c8db42c780a60b1a33cc4ff09810b1e027892522760f548d18f1d09d20b1c7318039225210bc3d79147081e19e43ae5147a0ce17cc8d8513b89c2139436451298cb243347315113a2fa0e7a880c71b050a1bd4274849d007141fe31b91c3001200da163c2cb058e1b2a78ec2cd05a21b2a691ca6d1452362c4fd4925809e1b4c492804f1c2a348a492cf1d124a013c691918900fa331c71985c31fc22c741194e6194be4a1c5364d19860e004c007807907c21cac68c4d23809e1b4c83f804f0a42348c0098e61222541fe0298d23809e1b4c730804f1a46402466092369cc3013c3698e612202014c730c04f0da62494479804f20fe013c6918e61225201ca83fc3d520fd33060ad8cc115e542062db861b051606248164925a102013c49286d3009e385670a8cc6a233126c38c8b12924b2494840918923ae1d248f3807699834b64660511388d24022880c04f0a42004c0078bf8a103249402783e107aa3c76369804e9a47149c294803687ab398c1ea8adb0d9500de01b80390d9924960278dcf24ee24942908d2300f6119c2b9857b0b0e0402691c04f124a14846e792770da6014c8668f1d201124960278dcf24ee348c840807d0b6e1b4c66389250d4e1a940f484bf05164462492c719132238142318924a10342040278dcf24ee348c6e3c6d30d4e1a948048429097e2f2c01c90671b8d42060278f1d9b9e1b4c83f4d239e3a013c3698cc71c66348a78ec04f1e3a149c57986d317f139e601c86d31cf13c76579804f0b86420478e842f0da64022840caf3009e40dc84083b71a9a00dc01c86d30d9902463d58090a19700340058e6aa0ff49dc8d68fcd001a002c01c8e78a0131b3436482d50e553dae4c8871b001539e686592388d9f1b2c11881ef22761b3a68cc6d1247207bc89d43c58bfe41cc49b827f1a310e3673c8747078a12543c3838d0b8d39e63a48b0b0f0d398e36689cd0d912fe62348bf90d4d38ce26f84db0d91348e57985c30a4e4b9c3534cc78d96138c3664bf9a5ce1b32495c5c711be331a027c681009e18d480447f589aa1a4a027c681009e18c42c186158f5e39047b544ed801242c2274c30917f111c6579828104ee461c03a404f809e1a043a5847109da0d843d784e90c6e18cc30e8615008601b465487f510c224ac572840b05960b14377492b87da1cb4495840a90c3421c1e3926a82670b9494a404f809e187409987f48e4b0dac90946158eca0db40ea858f203a1b6402241338d021ebc73c906702660c046bf8361186e4404108909b065e016c0bf8412826739e48338681009e1ebc30e8bb9008a2a2c53681f1145204cc392432783a6062a099c7af06da04ca027c3270d021ebc4798bb9008a18542f992f710c20d84036804e90c32a5c8a3907e8c2b1a043d78bb9008a0c9c4798af30c2a0f841ef92f71c66140c4308d2320fd38ce57980530b8619ec46b46158d021ebc5dc83270c2a23cc731868115e6011497b85030e8e218471980e520fe0d84802507fa262416e54588b79522444c51448618a4e140c83f88d511a6005445888b70d2e11544304e6395e6014c3a485c50b8646ec11a830102b2054c1ca8e6300b6165c967867a9cc7016456f476f85de416a193c6811cc6460c24d8e790f5e2ee402292f7064e140c3a3928907ae0f841ef90ad17ae14fc410876f1fd5460e81b8af32305398e73c8fe104fe47e473151c9a3fe3f82719c5c7073e46847194327a06e2bcc92985c500a61d241ca8326a36738cc1cf51ad9cc2056493b8d9500e5398603c807b1cc14006108833291e71ea480046818d0223cc32290099ab213a26b5c07b15ea0fac804915e91e723cc60ccdff235123ce34085210e9223cc6b5915b18321a0447984e90a421d246b5915b060a252432191ad239201d28d6c643235935ae47984e90d020dac6d986d90b0e010c65491b305ce35ac13451b38c8e190c8d951ad8e5a2b4492848f39b9e23cc8d4511d92b6266c4e987e49cd700e401a857a91e71a046e7852100a639e43a48309235a23cc735827b0eb647944c248f38d02373c29080531cf21d2418491ad0c8e190c47983df217123ce3408dcf0a42014c73c8749061246b4323864320ce4964735911d050a01d41cd849d0b6a23ca88ec72d001a24ac88e8757081539ae3218e6aa35b1a042909257235949666ff925925f246a297dc34b199d4be6340852100a60dac6d986d90b0e39e4021906704ce083402d815324a20f7c142839aa4a3494422486a4a4b34964340836b235a37fc2908bb91b661b64029858700864be41ef83f9047209a297cc6810a42014c2db927705b6040491b857a85b701ec03c815900e60b6c14584b912e94966340852100a637fc3a48309235a39e492bc61b02a6172c6c3849d00690b3e167839c9ed714842b9857510aa3daa91bd02500710dbe1b78b7899531b641b28ca8a3e70dbc6d951c9893a3d0a656c5cb195a)) (q (ReplayFast.packedGroup 6 0x408c0a9805b23320c2e10386a681673e1432281d10c6a146c2a8859901a6008c02980b30616347a059c51b00a619140e886350046192423783e901650c2e32586490c8a385429f830b215902ce7c2851b0aa2166406980b300e9014631a89810c8a008c0e8851b18de1e3c02984a1086a129c222902311aa23d400a88d300a222d2250c51b1f0a15442cc80d3201246e481280750b7e444a218c7a118dd0c2e8f88bd68167146c21985bf092225d413b92df00b5008e01180b30c8a0c2a059c0230c8a146c21887210e46128405984e915521a9477885490ae913a601184310e421c8c25086450166414c28d80c30d863e242dc9091182102ce28d87490b8617149088d2d01664ae48668cf28943146c3a4864500a60c2473584450d4a1b5436344318a361d2401186451afa128421885fd0bf2324478e86d521b608b41f390af0d9110c66be851b0c8a170c2e28fd725a606bc21880c31c6512863228aa08047008c18580230a361d2438b86490c96246c2748b0708d248e406180a91f090c2e38b90f51b623c740ffc3e70861008e28d8749004607fc2508f1d1552170c2e585fd016634dc352807b088a463c18581050d992aa67198ea286172aa4039402383fe12840e8851b0daa1d2406180230bfa17e464887210be2414c28d87490d5644f41038c1101660c2a648cf1d0a361e6c7c68105192234dc8bb86d08047030c28d874903fe12840e885c30b8a02cc95c8f850aa2053469680730922016c7fc858b2122008a7ebc51b0b8601f403c8c7525713e3603d81af195a172c009842f1f193c761f28d529dc74b4c3cd4ed58f3e31ba0ffc1ff09d115be3918ffc89d31a942228f1c83ff074431a86490c9613a430e84a103fe17342fd8fd70ade074430e863503fe17342fd84a10daa192432584e90a361d247eb8075060a3b545258a7f152628e47718a249dab376c483890f175a23448468ed515013f5e222915917861d344838bad211a44f43554bc39502334452641ff8c92192c27481ff1c2a002446a8fd70c92192c3c58bc283ff1c8c324864b09d218d425081d10a361d24815846903fe48e2815c51b1ff107fe05480b303fd3fe6008844518d60c2a250c4a10e2e317c7eb8db121ea0fac2184fd78c92192c2184ae787d22b9c03a44a19fae146c7fc84ed00a61b543a48309094217ec550872123321b1e28d87490602014c222800d07d605640cb44a18a361d24180830909da46ec2e185c51f0a15443638b0b02b2054c1c88023001a12842188129024e01647b38408a04b0c1c3024ff98a36192432584e90e920c247fc8e150c0a46fa7fcc51b0e920c0418481d11fae1b5431a864b0c9213a41f480751ff211147c285510b3204a4093824105cb0edc1728408a0131e1c89a91b89ff740ac2a84ff9a0a617e42da827712e93f5e28d86a5006f11140298749061200da6a2c1cb1a8908be11790da9fab419c1cb4fa9951a29f46688a489ed73bc42508cad00ae31fa78ec6490c96249270ac6490c9600326f5c58d23e5371e6e38c5f25ca12026e3c07b1f510b8e00880130616255216cc27905c60b626acc0d30aa92a662c683671532030c3b14d138a921a925e1cc6f222107fe28d92191f0907463d2899503a23fd4392800d00120c9400581ff00723f4a392c64917d907fe3d281d11fea07fc4ca8009001647020ffc7a518dd07464ca87a50a361d240e8800f060e07fc00586490f26137c64f41ff8f4a26540e8851b0e9207b4181800f20aa0f940ff879505961c9468986a68e4b3f5c01141d18a361d244ca87a50e4a02cc5e18d590c923d043c985f903a1356628d87a5132a1c943a480b3178602a40089055001232b41f286350f2a0b2c689875d0d4a152487f4d138a36030c2ab85551faa344a5e1d2bb001219245e14725932a146c392864900ee125c6ac8c9e8e4b146c3a489950f4a1c9495d800d0a7e371c5dc88b09b8f41547f5800d1fca005407882ed069e087c1a08859103a2f5c68ccc0308aa1cfc6364725932a41543d28d1906d633bc7dc857f030200347f5853f0e5242b45eb88d50f2603c430e8de483030dac3d283e50e4a0b9c3cb84110302267268cc51b0e920bb44ca90550f4a34641f2807503fe1e5c3ca8645059611bc621851b1c0609ec2d985570aa23f5c3ad90d49a3320840068feb0a7e1ca446a918d0f2a087c1a788e307ae37aa601c455043e0d3c0789057190126563d2864b1ff1257638d8ffc924b11a473148f38d4e1a94109805908911b3e3d4875c82fb1c6c37a415d8b96170c0be815c858f0954163864b1ab115be00491be858f013c36982c689d3004c00584690e462652163c255058e192402786cf0ade00241f48f1d09d11b3e183800b22ea1c8c367456f84aa0b1c324804f006e4094731446387d22fd2163c2c704aa013c276856f0da6118a2b7c04f04aa13b4007852902b62bcc00485cb0e42126c246888d210113b61f48d5288c7013c2318e150015118e12a804f006e118c1ea8d530019118e39084630d910b1e12a804f1ff61e8c31a81ff17da23cc1f4917513a200342764255924a0b1c0ac81b70ade3654893804f0da6249416381b702b215bc6ca81ab036a191c31b804f0e920c244ae849d1d6e40946e786cd1f2a10cc1b584431b66419c30d85930812061c12a812a9797300c662456f924a) (ReplayFast.packedGroup 6 0x36ea27eca81149a29ac22a84f91c411286011809f002a06940d484a088db06a429f8bd71e4a42b422a874d09f23884486415d813e0144011851b1576126c0ae85f908da13f46c844a1944228d4250867d9c1e2e2a33dc30b00e50696011809f0352014428d85fb0b8a170c0d28495029a483c185805a802b11c404f80510046146c84185b307c60edc8d692771a9a4b946e3853f1e4a00345eb834d154233ac0198015002e1d443838455121a24145a08aff1856189488786c1160635c22d9c5fb1579144631387e2894f014438f83e51af911c604f805108631c7c94e42e5a442414a0d2c51b0bf61d9c223867d0d4d027e0e8809f149618d453f84f900462a1c0288d1f18be28e43228a6908aa0acc7b98a9313ae267c4af861d0a3614b41728475034a10d4512843118d50b96443888518a22eb46158b41119e2ba42b3870f122a19b20d2c76b05e2049c27c8ee10bce179422a84750e061b8a093c69922e5027e32280230c96192430e84710e9a24344828c5115fe30ac946809f1c2a00245eb800b215a309400b84551ad2313c3738126813f0b94028809f034a10c682985b324550696322805118be1c7c0e886350c96192428d8c6b155a481c469830501b2154c2cc88612265027e30e86450c6a074423882b300a2317c218871f05ca1d344868c510046146c25381a509921d344868c51251a243c4688905157e241c5d68435013e252c4c58a631c4624b427c87030cda11d423e8acf08a61f4c5598969032600fc11d92d6894f28cc517845509f2334423a85cd086a31aa172c6450c6a11c43a6890f11a22414615890d15fe241c5d6864b0c92187402884a708620b9470a8f251c5200245eb800b215a2744711892d0066005c0148d69189e1b9c2888c2485cb014438f82b30c8a18d423884a70862192c324861d004616743a68907121a2eb442f8c51251a13241728943148a285c5158ae9125a0e9c1788cfd0ed620242e68d99240e234c04986ef0b7f09b490442e58c3a191431a847100a2129c21882b300461c7c2df92ed05c916fe3a6890d18a24a3426485bf121e2344483885f175a10d404f894b1316298c50d8e23125a13e4381866d08ea2b3c2298ab30326063c83742e580a2008c322864908de242c31a81d10e3e192c90382e48b7f1d3448788d1120a30ac4868aff146624fc4bf8a2f1c4611546b48b41189e1b9c75f851189f21c3c39f85110cda1c0c0c88f7089931d3448788d1120a30ac4868aff18a2268c5408a4d14d6309422a8d691d7e13e4387847b0cda0644087896c894f18d432586490c8a187462f8e151e4a00245eb800b215a1204014834d08aa35a43a980f109f203d4482890f1682234438787111d7e3b7a238c1d10c8a18d4011864b0c921874028851b0a5a291c5328a7b0a7e334427c82b318be1c7c2e6874d086228d4483890d120a243c5ec8a890ed6217c6288c2b11a233d42f287030dce19b42388c6b086a11d4228823d032606440c785630ef21d0c1bf447192ae273c3ed887915121dac51084a105e210fc23a86ef08a209b411e819306f90b9603a851b1ff63e120d2cc6b20a616cc6e941278e1e4a3a04fc74d121a31449468b3d0e9a2414615890d15fe314422a8d690dce313c23a8b41013e03d439f84c918ed02ce2c58ea880a302cc02887a70a3617c42e1802322ae3d7c95c92110f2502ce05981d108624562059c051004602cc09381a5256606a4689422b85d2337a0d2c1d1016617ec09385f920a617f402880230a360f8c6be92771ad6014c7358445242a1a9467586db041a39ba093c1a50046014409381a901662f8482941a5816617ec01181270b9a478a093c1d1016617e4829802307c60edc09383011b9a0e5c2a782a715f21b6c356412783a2008c02880b320a617ec1f192770b9a0edc1b9911f1a0e049c3528445232e4662093c34d0ea2243c4688905157e0bbc36d82e9024e1bdc53e8e1d11ca19bc1b48d9c824f0d343a8890d18a24a3448788d1120a30ac57f86f7150a266c5338a4914fa39d46c6833a8167008c28d80510b8621542e284a7024e146c02885c5026e170c01181d1086208ac172843520ea12dc2a991090b3202cc84391dd22660d7c02281a5025502ce8b780b285cb008c028851b0b861714093843104564ae48af8ee284570f8c579815302b219ec8cc830700161234920412983521a92093c0230a3601442e188550b8a129c028851b0b8601f463a80792572146c02885c300fa31d40e88c6b08620f942e28023198211c47c285510d4a3ad436d8129024e0b9c1728409230e2c2c8cc8d630455129e9228eec84f7037c19a405183a2191431a80230c9211bc30e80510b9a414c2fc85fb0b66380c8ac827b094e2f0a274d0872001129e8ac851b07162524843821119ba46621c5cd07211a24745ec8afc84f701442da90530c9209ec8ba838a84f7008c322864908de01442d98e030bf6192c8cc8ae7001102ce89f82f7094e42a4274874d129a1c244868a671492387462888e680a3146c02890ff088a008c13d91d110c602ca274d0a90e9a4584483890d120a217c57f8c2b0dee0dfc533833b1491129e8b083a71a0d128651083a7151102ce61f919880a3146c6978f850c8a074431a851b0aa21664069805123a246647fc874880a3008c02880b304f6129c222844721fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d344838bad15d2159c3128510894f00548e886bd18be1d9c159874d120e2d9c5d690a9233a129c8c28a8f0bfa1ce43bd84b10e021c0c0ba86270f0b189488e45fd98be00543a6890716ce274c28289051856387c5e8890d15fe34940c782b316861e14383910f183a192c2fe478587d21e6a253d0a90a0a1d344828c2b121a2bfc34b8b430e12319c5b9910f0a0a1d344828c2b1c3e241c5b38bd1121a2bfc6928e5d0c96129c2b14767a3a2317c371c0151b5d1b1e3138f7c8d7b063c78e467d8c96392a33dc3e91611197e580918c8c97189c3e18ab310f634ec814865f04c238fa324cf4708e300443688527085e327a0c7c64b0c92063c0058e15001200e42388015009e19163698e6288e3192c324818f001638540048f250c8a42b400a861d1a3e11c48e889d124fa14fc00a91db0016002400b8029098b14143a68cd1120e2434482890f1a162d9c57f8c2b11a23b9c04f8c951c963b7464d8e8f0cd603d422c816b12da088c6f64471831e1924325800b1c2a002401c83251fa647448df41918012002c858418f88e2317c32280150cf60f3c8e8871f056618740c88a63145e43f453582f70ed6262c4a5874d120e243c5ec885f11a233d438186670cd630d437783db031e09b41c241918cfa11c462f8645002a19ec1e791d10c3a1af415984c90bc206443b5874d096317842828907120a243c5ec8b671856234467a8c951dba392c70f86670cd6131425841918a0a25fc51a874d120e24144878b671856234464a8edd1c96326c0c8866a8993132454446bd8cfa11c462f8645002a19ec1e791d10566187453d895313962a047938a3305ee1d34356c505120e24144398c2b0d363b7435e8e4a8cfb11c462f8645002a19ec1e791d1056618744a389bf130e29545288a5714ba28b42b3c2f70ed61d344838905121e2f645d68abf1856234467a870315d2159c22c87e301ea0f6c2b192a1068919ee2388c5f0c8a1c7c32486ef24420b3485984691fa518163b585e10a0a24144878bd91856234467a870325d5159e2b38b0d01ea270461a8e8a8a9710d44854471802a11c402787a51fe911c632280150a9618141e7847122b11816322860514ce474485546058a960054159861d0b6647442fec5bd133629f454291850e9a241c482890f16ce30ac4688c951c963b74335810b032311640c890de8b7b1d34483890d120a243c57f8c2b11a2392c76e9243094f2d9c5e885050dee2a2434b84a7151111c63d083e5077611c43c245b3802a29648e88dac8a9719147fb90991fee45642a58ff7002a18743a685b30b6b46147d445b38b7a1bdc4828c2b1dba141470f8e4b121e23441598a4d1d7e13e422892cd0cd9152e00a8ff71b5d12c60c8810b12d912ae9608904894f2d0c22b8ac48943463c3524471926e16d4587446d94a228fc60f8a5683a307442e543f38e3e1bba1f8ca6b13f2289c1ac9248870f01ec24d8c9e85cb0d349324257815218120e8c4db085e32b20d2c6ab03ee2dea0b9cbcf142105765c58a26813f12c4255866680a32a3c51d9299144d008e1f2871f0f3100560e8801502ba28e4011809f0352014428d8173034a173482985fb15261a9c0fb8211041a28947248a0e834b40dc2e185c5092a05340ab805b061623a20b9c05125ca01440e8801500463a5c253846f12260b94011809f02ba06a402881d1002a3a5c38f8ad10a36493c2e2415d802a027c02881d12106317c97285b301c73e4474b401580a2027c00a85f1206e2e14011851b02ba05cc0d481a50be205cc28d8051013e170c24a903715762e14071871f249d038e28d80510be22aec04f85c3092a038c3d3838682e7014428d809f0b86125485d927282bb014404f80150be240dc5c280230a3605740d48173034b1fac0ab867a82e7008c04f815d0352014428d80150be22aec76a8b8522823a442c581730e3e274471484811fd61a9c629835903ee30bc4834173802a146c04f85f10b8605745c291411d22162c7f780231daa014455d8495206e1974296859d02e61d34483890d121e2eb45f28c5117b64a349278e2909023fac3818cfd06b23fca0b9d24f13a105760e8809f002a3b5402885f1206e146c55d8b850046420c62f909502b24b6c13f8c7b0a7e2f5c2408033002e0d343778b950e9e1c1c856890d120a11546288aff18562d046b886c1221e0cec5818257098e36e43e84015813e0144011851b08e200540b981a902ba4acc0d2807b1a2613f21dec3e71af90696028809f0046146c9598ceb15aa2aec5e28fa70bfa152c69b83f107ee0cba0aec01500a2027c0b9802308e20574236846f0a36244c1f94173802a014404f9083077a016418083e324e10056238809f00a2008c28d8015035205cc0d2871d094233aa27ed0370b8a11ac0d68b5c89431a94353831b17fe11140f680ff00e506960b98023002a027c959847100a2146c6be83e719d62aec2a492d082e700540d28023013e06a4238815d08da12843a6890d09fa05cc50b8a2b074e19f20b9c74d121a31440c681a90a5a1674356874d121a3144946890717ca2eb40b9874d120e2eb4496890f11a224346288be50e062f8c5748701117e2b3c40a84f91c421a9c22a845303ee286c3178b2b0cda0d640e1417392a64a4c50f92830ef21c0438186a7117607dc0b983188d5b28cc517845509f2) (q (ReplayFast.packedGroup 6 0x126c58991892316172c2db8153221a016a2b3c71d154112b61f184ac898b443430d44ada0be063c93b8051235a005405684c523de3e9c3cd91db13a200340058f250e0e005c014927d0e9a40a4483890d086a2d9c57f8c95221e363c05c84ad1aae12041da85119a520cba256c34d09590f1638e8510871b0f141c6451189362c4c8c48f4904fe1bc2262d0f50e2e0fac7ec405180a210e68e8915884df454c5474051a3a24264028818f04de06a48e880151b5e0e2c37b8a850e9a159c483438b89562a22137d1d1213200548e88051031e36bc13783e324ee02b48ce838b076a0c0455c839702a626c4104821105150e2e2f085050e9a241c4868905121e0e2c5b38aff157e30ac46887390e7a2efc64a90a91a0e129c165929101920304262834d0d8e4a9c2ae86b90d7e1c44112870308710e2e2f08505120e24144878b67175a30ac4688bbf192a42a468385bb0e06129c94880c1069a0bbc3808aaf1f5a1f6a137c9a315022a3c3138a8880a3474484c801523a216cc028826f0716452c8b7851106a21bdc8738a0c8a2314142f086af0ea216544838905121e006c5b38bad00de2afc61588d11f661bdc8d786d5094e4a4451b87010e060eac5068fa914920bdc567804d0c4a10dc83086a11de63d5a1c5d14b0bc20e2a137c0510b66063c8e880ad15421c8413783b5060219240c8426fa0ee063c1f19277015a005487086f7144606441a681590ea219ec48385b716ce0b6c33e8fb2832300340c840bf869a1442028c5b323a229ac5478a81015a0144137916f147602fc2ef85e30d7a1c844e88785031a0bdc28289a312c6276c3a89061120a1a7434f8abf18561bec3b346bd802a47440c785b314d601441378a3b0f361e4c1eb83e707ee0fec2c8874d120a2afc3c282f714d63754578821513f2436c69e40bf802a47440c785b314d60144137916f14760bdc5478a81015a1af439089d1031a02fc3c2c35121ce284205fc2f70a0a268c4b189db0ea241842ca8907120a243c34e869f16ce217c55f8c2b11a2329437d84b30ece05d40b280bf02d60dfc3db8d611de51d9e3ed87d70f760b6407982bc8d7b29ac282879b0f260f5c1f383f707f616443a68d0b120a10d455f8d1b142201141a8901d15e227e2137c18f015a2a841da83010e4219244e840518a0a2a3c54089a312c6276c2ce8a27069a0bbc3a88907120a2d9c5f2885f157e30ac76586c70d7a45bc51d80510d3a1a7c25685df04de03cc06080a31c6a31a2137cac90f761f5c406826f074605241c144ad8ea2241c5b38ecb121e23447298ca51592204c6cb84ad09f237b235ec015144e0d343a8890716ce063c05683e3154249dc39089d102b219ec2e685b7194a0b6c33ec435060e46ca33dc5c512561d1c06191b3222519260ac83eb07311166107836306590b2e22c82ca8c4f1d344868d250e1239742828697120a30ac57f8b43221e2b34633890716ce2f441138b030cf914461779060898f1c3470044a7806200b47d7898a88e302e4218ccb70a790b663f18ac901e63f42165c6251db904a621d87e482431df435582a7073502b60c78015015a013c6a98ae5015a063c0908521002a013c03c8723058e354c16984710f2601f47b585750eae0f52090c07d002a02b40278723031e354c1698079058e1922056c18f015a04841f2879b0e3e4562090c18f07ca2c22056c18f0862005409091d1031e3c748b382d921324a7403e87070a4236bc854874d120e24345b38bad1a4a2bfc72e8c8b0252024c0568b5d089645a436086b9177e2ba40178699187504a68e8818f00fa048416c90991e3a01e42908c9f18ea063c0944121894e063c1f4801505b2317c26390991afa0b2c03e8079139a1c1c29084ed0a221d34483890d120a2d9c5d68d2515fe2afc72e8121151e306c68385b59b1e2a3c00a91851336256c1a682ef15c616d439c86990b763e822dac95b002a1ae435d844b16ba03a42da8a49067e133c2dec1a11eb904863a6890d15fe148493b86f716e6453c2258c3716ba15cc080812306d20484131840903ee0e840ae4511a2a21f645e78a02898f063c25384ed18be42a2258c937230d129e0c7867a85b300542ac91d10d7a0b641e78c5f22b10b662ce8015031e474435e84a7096206a428885bd0e3e2b4416c82b30e9a241c03785050e9a24146158e1f120e2d9c5e88abf121a2bfc69289cb1e4e28cc38182f70d5a21cc34c869b098e189c1a8834d14122e3450f44c79c3e1c3c26384591fa21cdc36080f3043e4bca313c2f71cca0f6c46342d98e3e14142ac82b313b6258c4d18a8114761d3448689051a4a2bfc55f8c2b0d8e13241f28625156617f49608e0f06f20b648878c1d0c950de61a8834d14222e3451342d98c4a0bdc4d1896313b60acc302855d0d7e404c10a8a1105b22e3402d8a2702ba05841bc460599561adc1a0437986f20e8c6ea82251ca917f631286990d361edc079912119561ac432545bd802a063c8e886bd094e06a4258851105664a7438385bd0e9a241c5b38bd1120a30ac5d685050ab21bdc53e9195146e24b436384b30e061e1430245bd951e276c4b189a31502319c3a6890d0b7a349457f8625221e192a2b3c50500de28cc0388a7c895745bc547869709561d32288ca7b151201bc4838cf88963295452e8a2d14ae261c4df89470566) (ReplayFast.packedGroup 6 0x484028863501fe278409080ff002a014431a8d470352055c0a686dd0f261e5c95d82431eee1c1c1eb8297047214147148009001614fc3a6876b0066005c01482f7120e24344828811175a217c57f8abf18561a6434d870306f21c0441a84ad1592019409f827507010536028863523a205320abc0510c6a14844848157059606cc0d7917f16b9048621c80510c6a03fc0d48121031e33843c9418f835203fc09087250986063c3b9916f002a07fc52c8a67146e2a1417b850513a6266c4ad874d120e24144888bad10e62afc1bc87030e021a6434d8ac901e632ac09d86b51de60d12090c12100a207fc7bb81ee84873ddc85642399eee476a0ffc6f7031d07be0068009001623520c7c12100a218d407f818f0a4224243c9837505962b6c26f91fd16ba172c2c28664831f03fc8e88015031e0e2c0d4c0ff00a218d47b7418f80a218d4392814da5c61e5a090c0510c6a03fc0ab814d02423af20abd1d9121104860a6812113120054028863501fe048c15983e50f321c1c0ab8a5912b6266c4e98a3714ce2a1417b85050e9a241c48689050d5a2eb442f887315fe2afc615870306f21a6c41a84ad04ea0f6c69841578dee0536028863501fe048c09091d115262a240288635002a0a4425541238e461e4a090c0ff00a218d41f4879681ff1e9c02840ad83964af2028c051031e00540278c8d0159038e0f786ee815b063c0288015009e0b1c3698aa9015a14843a485c30b96038c74d40ad80a2048400a8051009e1b4c05680ff01c6149c2948bf881c70054028804f01c61b4c554818f0b86172c2db814d13aa016a090c015009e1e9439240ff801a249207dc42f08d1038e00a8051009e1e7436988c480a302b40c7801500a2148407d8a7f14b6038c51c91d115261dac2f0812125ca3a5c0918b5d1f1203fc07e849d11d227dc17b894902ad048e07d80e3015a3a5c091812123a201440c7824282af28941d3834b018e2542091c12101f601440c790f508ce445a090c0fb0871038e07d80ad031e417c090856701c5048682f915901f7063c090805102ae33848e88521002a03ec5e28abb070e054426240fba3a2063c028812102ae33843c9823922ce06a40ff8f89092e1234290857316ba35f41fc83f707ae0b6409180fb023e165c802911b1c6245bc8a78ddb051e241a11cc051031e14840ff8b5d01d2055c8e8812119c235f41eb80ad21de2524878911b1582376a0ffc15723a245bc0c78051024233843c98d7d07f20fec1fb83d700f61484056844b09b6119c962916705b2327c2e58ef1001e450411c812b008a099488d874d120e24341478aff22d242a20abc121031e159c0ab80510a4204840c791d107c635f400a8f1f09be170c2e68daf18361d344838bad21522d7407485cb026e446c488850b120a2afc4868aff1a4a2d9c38384c31cba46740ff86f70b6907fe4b18a4d22d209bc63485bd19a1055e090818f09c62a82090c18f00a2048405685210596055c7c881ff0487090c16cc0150b364aca121cf910a42005407e8b5d09fa353c23541ff8242063c05680510a420b2c38b83bc82af063c0568051024207fc0ab81a9002a38220abc18f015a014409081ff0a420b2c00a90f50e2e0a5c6a485ff08924b42090c051031e02b429082cb06ea35f439480510a42063c00a80ad05960b64090818f00a202b429082cb06ea0b6c3718d7d0e0e112c23290f3195a32c488d8157219a07648b38c8b04863b4454742438dee276c4b189a3149a0d343a684f9120e24344828be51a4a314455f86f90df6391c39b847508f6368c21b87b904862b2a1bac521036606bc0e88b5c85b7063c58442d997263e042b942cb8012432a0ffc5211e9209fc1e1902d158e0b2c6a68e6a8243014429080ad031e33041658d7d02421ca4028818f015a148466082cb1afa00540ff8159195a171400985b705b50b2e1f59175001a39aa090c18f015a01446be872903fe05643cb85210b8a172c9088cad024212c20ffcc7b162a2d72028c01500a20e3416583cf1b3e01441c6818f002a0b2c1e780ad03fd0b2e02892e500a200548e8838d015a063c0ff81a907fe0b2c4a589c31316298c87e8a6b145e29943b582f71da2286c3a68907120a2d9c5d68abf0ef62ba43528b8d0d4e10d450292d703ee14d410f83750e7e1fc471742cb802a01441c691d10596063c05681ff03520ffc30d85b30a0a254c4c989cb1e4e28cc79282f7031a1d34483890d120a2eb44398aff157e30ac34c869b06f212b438882d886f31c0c2f4900a8597063c05681ff035200541ff861b13a24b8c1bc82cb0e0e2b4426442cb95021d344828c2b05962afc4868aff14760bdc4b189db221e189c73244c98352186c540874d120a30ac1658abf121a2bfc692818d14760bdc4d1896313b61c4430284c9156603a4078855d0bfa27e435f81cb160606e420a8e4c8c4f1d344868aff221e2a044828c2b0596349451d89a312c6276c1ec833b0c96132230dca7b151216ce0378c4c87ff251c4df898714aa294452e8a2d23b6295c0c6874d120e24344828bad15fe2afc6158ae9095a1c3c1ff44ad85ee363c8878b6b05b22b2411383d901e60d120ffd0f50e2e07fa1e2c1ef04650e3602880ad031e0054256838d0b66038a1c6c3c51d2e0fac1c644ad80a202b40c7801520be12b497885b38e3a))) (q (ReplayFast.packedGroup 6 0x48ba371c905185600544e486451e4a3f24856890f11a2003400580090a320b2c30e8cc50b9a24a458888f68d7b314c0638c388c8b1914192c3250a7d19161ff8e970c8a42b4006800b001200cc00b802918f642e480880150f4e1af45ca8c8513923dbc47d85850a0e226c7f582f706a623fc3a989d1120e17645578bad0b2a2c848054645864a191429f4325801600340048039064a432235ec0151392003400580090dc5191685c864509020ffc74b834d001600240068753120e0bbc00a89c90a1a1af443986e38ed21b8a35ec3ff1d2e0d343a989051856243457f800d00160024019801700521a645eb86a196761434627845518c218ac3484645801600240068015139214341ff8e970066005c0148fdd13a21da43a6890d120a2bfc61586450a7e2cec5eb8c4f08aa318431586910d320ce2322c00b001200340c8c039064a3f4c0c844f3913e1b021ffc3ff215a1a842798f250016002400680391e463c04240836b06da20847f58bd70d86191429f46a1a1720ffc856800b001a00242798f250b1223ec2828bd70b1e3fac0198017005200544e487330a7e115463688ab16ce23fc4e887690bb23e647278ca5017a10dc35044f397ae42e40058009001a1ccc29f84f907fe197485680151392187c7e48c27119a199c2e6892918e223da1ffc00b0012003401c86450eb6002c004800d07fe1b6445843ff8de2160c792800b001a002435e88fb009e27242e785070a7e161c7f58bd70066005c014803d069e087c27988f71fba120417780c71e662dbc63c889d114607e45938abf105e314419e824b1d0e0ffa279c53f043e1bc42c38feb069e2f5c01e85831e4a002c00680090d7a23ec02789c90b9e005c3948cc509e62334416873104951ca600686f10016002435e88fb0a7e2f5c02789c92172161c7f5834f043e00f43ad87570e5200e463d861d108e3dbc2bd83d711361d1c4d68dd50902215c671882f207513ce3b485cf0e061c0437b803d0a0e331446688cb1142348446e88711f3214d479b82191e0e16940b280bd086e13ca3adc7290dd242e2399c0090016003473c47298de21d6c004800b001a1af41b5836111e51c964278c010edd1bc600680090016261429089c90d7a23ec01c8c7b0af242e431d8f250b9e18743d28e4117d23fac2408f3316ce232c6628bd68dc723fc47b46c3843e0d2417780f11a32332c82646bd8afe14644c245a7921e2344333866b120e21c455984f71016224c0b184890b4d143e287869d10e51ab62aa84bf1a651a460798b030d211a865d68b670a0a1dec38181750fb626f43dd869b10e51a4636086bf0e2237ba33ec4bb097e1a4233dca5f0bc22a5a2b8c571036a398a32cc0c50a6d18163d586048ca7381478b86cc8c9702e406f853714bd192653c8ef520ea405a2d8c1890b6118d60c486ab0b6312fc21585b100b5189e6cc92c28c37271c00a89de80071da4001809719b63c1c305c4cd091105be28c893112921d2460d8985088a03fc0b7460988d225ba302c5190b1a09d454c90dd203612fc30b42519c0a11943698cff03d2094447945fd80aa185a2f7c27106f9020604088aa8bd3268454b45bd94c629ac2e98a608b6f201c08c45b394c6141452a41f183e200541c0c5b3070229422dac94114c116ce1c08d728b2f279c51789ff22864a5a2b3c4db17fe01ec79f44d189a209822aec21f08a61c3c360450b8db215fc28c850b088e11142ae8d330d4e0834101805b01ae26122aecb1d1abd142e36c90072356357a27ed21700b513be5198cc51455136e2bf85191e162c62264c07b036a2ffc83e40a58a32155486980a5002212c658c912f0aed12ae2c6851f1ab11236545821f209911a64428c2b1f9110e6184902487ff03b407583ff08f61086227845315690ffe39984ef0d76492c59443f98baa40e21fbcbeb14ee2a042e78a5c879f1a7c43943bd836a0e1a1c6ca5f03e214e21c5c74708650e1e32980150cb104e600a813885b70e0416d85368703141c2828a6086eb421c970805a85b72fac2e78a7685b30044083408f86b20bd4047429789b2139434942918a3a147c46b428f851e27ec52780e100aa14b41b08c290e8e423c22291930aae24d453c85cd1e2a15fc56c850d1506375c3e2428f9bd6011413ac0e106ce1634827813484df19745368dd71e9509962838a7884870f2c5c342398f52182a0ffc6091e1906ce2ba80fd059506a670481a909c61b0c3968855245906a637686ef085e21548d086d50d5607ac48190cd0a4a43ca0c7c1f30ddd05be3a38e7c82af0054518413f8f161e340dc40358ae615dc326864f015e00d463d871f127903fe35582110412397c25c805a80a32d2c8594027804e005454a4027802a01440138a9680a3005454b80ff0c3a04fc028414d83e21b1c536413f802a04fc1e58da7150504fe3a6890f11a2490c4828abf121a34944838be512ce269c5488a8314be46445148cd109f238b417785cd0bc619b409f842104c2368c3dc904b0476456a09fc2ef02420afc385896d0fc625c4667829f0fad04860c98ec681ff005454b801502422a0c54889df12ce14b430e859d236a243c4688a4f19a213e4336816f01fd04862fd903081ff1be437d85ee80a3293c00ac0ff00a218d43d18015009e1c944ca8c150c8903fe09f80ff00a218d44ee8120827f) (q (ReplayFast.packedGroup 6 0x10ac4494ae78db230f256dcf330a0e3ab256bc6d906de010c6544acb93e629c453d8e131441121618290cd1e41120e2428482958b29c42838a569583290c2838a3e957b281c2838a02957727ac28389ee956b1d0c39f850d1486281c4f78c0314e12aa6536850d14f102de05b8072954f0f9c2074a99947a0bc451449e1a0f628dc3b88a7284cb099452f43c187821dfa4eec7a520a127467fa8bef13a2227a4eac79713a30f9c00441e18d3621cc0f086be92530c0c494491b86c64982320c6411235272630f8f4a937b119487949b18db2325a4d0cb0115dd2656181830500e500965c7877f0f0200940c480fe81ab0354039460f8c7e183a4c4c215094126163ce89818f2e1e548af896989ca0e1a4a0cadb0af124f63d58bb89257332c684492986020c1472f842b00e50bae0bf840d08260b24175491b8f021dfc0c4805b055e18d47774893993a41cc44987868c831dfc58d84bf1d9d183e320800889b3184426084ff00fa13646df4309861201ca148c0131705035e51e80d70eba0c343d781e681af0a4451e852d0d4a1a9c223844503ee0834101805b00e6035c2a985cd0c1e2a5c55888c7069627ea148c291187a146c18689158d4a1a9c64e89031f8a137c377491391f6146c1488909850e1a944748fc519c923ee02987490d4a0c2422280728943331c25086cc8d8b004c00792e70d8a1a9a47cc8f911fe2a0a47cca4f170e0eec51e83cb14520bc46ff8de914f2187c2e7865d0ab2141c29687ab177223dc5458fc911562d9c43880330a6a1694548843508fe3b3a47bc6d31e622d2247ac8d70e911d1617b87451ba923a656b86ee91cf1c6459f48d78a4a148c03948d58abe159430f894091a716341b380df0261231e52f88c58b1a0db43b1426f809e09bc45fc5cf14f1196e32d8fc8916b287c5318cb313e122c61f1889f97de1e5c5fa889b8c9e002240dc9ef13e627d4177881a91270b1c6e7861090c716243e885531cfa035c039486185de4bea0ebd2a303ad20862838f990a6a393c06280bd1f3d20362938b8890170a1c94d47eb8d32389a00bc3e707ca005a2b8c4650ae618e42bb85710ae51f4678a90a28f8b1a9c3528211088e016a3cfc0e10c0e154a119c00904664452055c74701551e3e1f083968f1b1c6438d80088f170f84004478584b2104a294c5290a4e01ca27ec1b71a3901d63d58b9c80e701cc03a407786ba30a484384fc80eb01dc03a80088eb71dc4536801514c11cce3d38ff4854b0a9417547318066241a394c0e91f1d1b8e00a86ef0dda382c02c8da88d9f193c32680168b4f00b4017904c8ab71b64374453f9eee1e8c95d80090c7e2782266c7a30eb912063bf86a5078312fc61942558b061b3a109c36116e900862fd8254801b0f045c3400b8f4a4aec56a83ff07ce349a004c00b001a00240c888f7217200847ee87a10efe1e045be83cd097e09020c8c0170a7e003485c8009001606420ffc317062605c41518f8283df027c29a4017802e42e2014c79f178e07fc3c04017801a002c004801711ee3f74005800d0012156c47d80151392141c01083ff1d2e00a479285cf1a1610d43a6890709020bbc01981ef1d9e1aac24f8059042500ce3b688f8805300a4005800d0012005c47b879f200500a600a89c9001a0024005889b0ee2005c47b83ff1d2e156c47d874d120e141c17b88730f421a5c61881ef0f020f3472f401787fe3a5c010882100160034004855b11f61d344828abf120e21c45d68b67002a27242838033002e00a43b485d91f323e6c6858171054612cc56785a711360d4410f8dd506ee3bcc66d84cd0b51169e005800d0012156c47d801513920ffc74b802110421d344838bad1f362d9c7cc81710ed2176415180170066141c68584b30fae224440487db10f2243457f887100520dcc6828419137a10f47ce855d0911156e00a89c90d5e008441083ff1d2e003400580090066005c0148f7313a21d34486890515fe30ac2ad83730e521e9c7928929231a1b8c7e38fb50a1a2cec02080f50c3e115c38885a68ab70034004800b11360ffc74b874d121e23444828abf120e2eb400a89c90ed21abc01088210066005c0148c7b06a2087c6ea83db07b2156c8568543172a33ac792892917ae18745ad83a91be5156e1a88905157e087c6ea83d907b60bdc6158b3b244e156a394c3ff1d2e3dcc4e8874d120a2afc4868aff002a27243b4802110421abc006800b001200cc00b802906a2087c371850d00821c1c388879507ae1fdc1a1874105f20bec96383388dc70ffc74b874d121e234400a800b001a002463d90ad0a862e546758f2512523edc5eb4041920a2afc10f8351121a2bfc35d874106820cf40ce86990d820864615882f067603c407989b91592010474346458a1a18ac7be432596ce32e2010c02121710b2e36a81388073173c2838b6e80430ffc74b874d064a2f5c4828c2b120e2f945b380151392191479283ff1d2e002c00680090072008463d8fc9215a1b8c7f58b9b06d223ec2e785070a6e14d405c843502563f9c39482cb0c3a3342394c3ff1d2e1ca424082ef069a2a9c006800b00120e8439892d515da23da398c74715f51ca63a386f08dc724146158015139219147928fc9215a241c5b383ff001a002c00481090dc623ec2cd85cf1e66141c4c2853709021d1c05c86f1841e) (ReplayFast.packedGroup 6 0x28ba5a5c6d90d4d1ad63a086b5068127865a589e096ef28ec8b88015125d2dd62fd914496df013c6ff8a3b0dee1b4c51b8df524b92dae28387690b521694001814700ce12221e9c3d3041203625aec5eb018b03142ca4b4b802a45e2414c8290451066e0cd81a1233d17be17b87bb0f6e2ca477985ee8ceb3b9c21e46558b16154c301c0e701a504ce3018f150ce619d409942d385a6195411b4b438f3a1e525a0c0d90e912cfe27c8a80931b006c4c6469181ea1a4201ac01500690b6e29682da967b1d046c14b078ab22c1a313c0150c4d2c8600a92ac962b00548f2486381b2218a587c0151e852c0e1818b028ae3148c2b84abd99a60c2228fc7170dd9039e28e8e7c81b31474073407381b201ca0a7c14f00e505560aa8072819f033c03940d381a601ca068c0d100e5056e0ad8072815302a403940b5816a01ca057c0af00e5039e28f8072814f029c0394093812601ca008c01101cd057e008815e801f003c0af4abb957a2b046448aba8d1f27e45088bdd1499175e28385d70876342a303c6071c7205fc3474b0b8c564b72584ca5d0ed2294a489c3090e91035e48980d682071e9495d87930f2e1c741f383fe816302c40814b0796d2158c6278f78960708240fa4b018f461e5c3ca871f0c1d24c6498895500e52b2e2098acb081919ee33d8a8295fb178462a4afb842a436a57ccc5313e505460a8807295bb141456e875081af035c5144af39b2a42dc5894309860e0c22565c2c921352b0e17781fb062d12ae1a8890d120a010457f8abf185640cc64080f50e7e1d046c184d3057e2ca2182c7af1c8109d6074904c82f31434977410781be0d9c2c6804504ea339c46981a7095618140838305088e3cf40bc83308c0b14643028c088957234c1b3858d19ce069c25590dd020d274630b84b90dda474c12b498d8b5216940b2841915851a0e1f1840c8c0b0d9c2c3901b0c0a1a0c673497d97ee0c4a45cc01308ca194a1eac1b707a91d8e6ff8015235112161b5876281230c0c242402191720054898917900420242472ca6713ea24ac47248b9917222fa091c79717da048c1f58008915b22b433649658f3a25063698480917f25f445f8a8e9173373c4f047258f3a1496835877e85a70b4c11b428191ae2b9c0808f1b06da148459981810a32161c29288d70e8e01148aa80fd0e4a0a0400488b92351242637b8a7291730a1c47447258cba456a0c0c1010b0e1464290852511ae1d1c28181811c822ccc1b68f1b0f5e39cc50f8ae7008a079c3f39155146603f414082870adb23a40044181820239041b687af16f21b4c53d4101820215b40c08a828d2727ec5dd872487fb0ff4353456d8302146452f88d70a4228a453c89fb1e662d9c4658a4f09f21d5c333866f0c42188c2b686928e4b1b4c50986a706aa0ff60fb83fc8d27070452f8f33114631446928a4f09f2277c4d389671f2e09840948ae7142504a616e8129191115b60c089fb0a4214643ab8a5f145229e47998b671196293c27c866f0382199c311862113be269c4b387070ada2a2c6a88711156603fc6cd8a968adb06043498a910dee2a5c3d58b490ada3812349c5190302297c46b8521145229e44fd8f330eae228448e80ff152e33f451e86d3121113564388ca687fb2a0c52f8a79112627ea080c8ff0b061ebc14e876106d62eac0c086d302010a7603d81cd0c7a12f2080c5211ce60d1c28c85250a461d1c2818101053a15e442a846b09aa4734349868b07fa3f9c2e68c07073232c43558c9d03ee10e454b908d13f6259448e429d8a4239cc28c852511ae1d1c281861d0c7200241408cb112821c944cc81f7053a2a5c52f89fb0bb222e42d2847f193922e645c89659092333c51449419ce6416a140c28107be0e7c8248396922b33547cd48bf8eda29da3f3ca0920d229f2392d20711ad1b3e38e871f001115ae87688d683031e944e886cf0f4a146429088d70e8e140c0c087250c3a15ac327864d19de00241a3836b25760f943ca870705a226640fb829d0fce29644fa8a2311270bbc01c429d93de29c45298a43143a0a7450347e78eda1f9c51089fd172e1bdc6588dcf144d1f9e3b687e705de10e23f3c76d0b9e1f9c56586970eb30bbc3ac47e7913a229c5bb8865109e206c7838ccf026e0e7c65847258f4a1e5c1f383e500122b543c98f6f07ae1c1c28c86cf0302148428187e713e629c452b8a21159628d41a589ad114e1c9454447e793c232c43d28bb908721d6434b8a0d13ea29cc51183551e661f9c577475990e6204446d889d199243dc4f18f33140d1b3e3d2852511ae3ddc78c85830c764174822894083031e94290850314f627c45378a1f1e520bbc3ac86cf2576060453e8b9714111d66177834b0a4229bc794851914aa1e9428187971ede005c5198ad5135a29f45408b97127a28223abc8bf14bd1a3e860868e8873280c52c8b9714ad06a651089fd172e288a07fc93d01fe06a43d5864084af15cc2bb81b512ca263432b41a981fe095c00680250f3a1d643ab81a900da235c3a485730aee0c147f840ff84ae1b4c2bf851918421d243ce8439200e029449a800d01fd10e6369844509b602bc7f281f302021bcc377807919b1095e49e82550d4e224c579857f0a321d8c3a4831d03da095c21c8ef512292bce35286a71c1246840068ecc91271a9435384450886)))) (q (q (ReplayFast.packedGroup 6 0x4666444d889a1074789810d08f118fe314862b1651158e10a8e0f04910f4e1e983d19abe0f442b143d387a618fc5e943d387a6155c31fc44724e9158e6af82110ac60ccc30acaa31329158e6af82110a9e1aaa29fc5d3191d13ae31085d109d6199a120c05904811336180874911ae08241438991133223a439644638bb233b2160c58300e239cc318861480e31e8c160807118590fd6533867f1fd10fa631d85730fea12f2160c2c10a7e1e8c038876116921e4c3cb89d907ea0a5a160c0711e4614fc47f87a3099a1b645a4861d0c7618fc8c08f770a821bdc5248a0d13ea4afc3618a2284731c44681412380b63c5434584bb0aa102d63ca879307d2183a038c071016a160c3d186d307ca2eec5df40718246055c2c185890b1e00540388a6114a227b411c8a1b069626b483642398b0601c4091858f13da1624528801514c2290405a83d703e21e8c11c81570eb629944c5894b138626c4502803d069e087c160874510a6215c34d8b67105e27244104071824602d41eb85830b1207c42c787a308c6214c4558b070c3a23fc5dc81f100e228044f18d17141501c60ab82f703e2005479a834f020627cc4f789e913f2008403844638b06048c0ab80b507ae16240f8858f0f46005417b8463148e29c452b89f30ee221cc29f8a850a1e1a7c2b18bb91415158e078801514e2255c4cb82f70cba00f41a78af110b22f6c40e8119022e3f0c0b580bd0f6e20540e244638246055c05a83d70b0616240f8858f0f4614fc2314025804a1902231c2f7004221cc34b8aa713ea22cc078885b067e0d3c5dc8a0c82470f8c05ac5830b12163c3d18015160225fc23181230f2a1e5c8af860f0ce20b442b18301073e0e5c0bd815f001e02d43a4456383e21e5c30e8b07115e2bfc2b1877f23bd158e0f88b0711562d9c40e919b002a15045b7881b18b217642da8a731bca290a231c97f1602160c2c4858f0f46158c5c2846302ae00840f8801519622e1c5cd8bd700e2288452b89ad13e501c60388b25154d2f5e538914914e52e1e658815703e200541a38bcb176e282c5c38a0714022c9622a8b2497970d241a789e4977f385c2504baf8dee2e1a5cdca43142e28fc4d689e8970f29cc52c89f5144628341aa89ac970b2e142b18b010f461bdc8218a84970b158c0ab897f160200842c1858903e2163c00a80710dee2a9e5248d1713e920862ec882080e322ac03888af15fe22ac5b3899b13a6256c5398a4914b227d42ec845503c21c0c410456382ae2c042c1858903e200542318aa70ac6477c5478a7711b60bdc01945638f46158a5b7ca230d2e3f6a553c4630f46158c544497f8b062c0483b85830f4629ac2b1d0bd0f2d118e3d18bf50c1e1e5a11cc23914d5048e3d1812308c6183a077c50d0c5603bc2b1489b8bce2eca326c64d1135222e2ee888a8c8f1434557447781e211da164c2c90011190e3238643001123ce1b686e8879f0be41e748078c1e1e62372c5a50dca21ca366c6cd035a003a366cfbf035a057a233c57d08ce15ca0e6c1cd154d197e50a8157147232c492f46538e9a2ebc2dd423f85de0d341d78dcb1765055e0ab86d3047e2e145ce423f970e28b45cd89e70ca628bc8f091430cbe055c35789b712fe285465880c70696316444e88a7157e30ac403884f209a0af47e881171f9e21840ed8b29047e3e4a329c157175628cc51584f90ca628ec03a893d11721b32329c65317362eac51989e7170e28b435381f7041e2854658834b00722dbc51846538ee62ddc5d58a3302ae2e6c51584f913ce197c49f89b713fe22e401e86cd061a3104329844b08f6221c6288bad119e1c043bd866f03824192366c157170e1a9c0fb8b9b13ce28ac4ff803d145a2854479886103d2212c3668ba998a23a4a5cdc36d0dd228f25c3c1570da62e1c2c48ba8970f28ac0ab86d3170e279c32f8a33147a00543d28a31174634445174b8995960cd25c2c7a514792b9e5e58c888cbf2b9c3d781570cbe28b4573858916912c7e2c6904695cf28f451985cd002a28c42e98c711475272616f824a8cbf14b432f865d0b9e2e147d149898da6382232fca330f5e055c821865e8eb31b4c6e2465f82ae1b4c519865f175628ba32fc65f0b1e1ebc50a89e7018e156465880f1142a0d2c5158157177627fc01e898918f1197e76b81568b2f173c4e441578b2e28cc5c481568b2f1ebc0ab826786da2c7a0abca351456197c517845502ae28b40278a310a0e279c0218c6d0b2e22ac36c8ae706d632a45f28267142a07dc43045979456279c4ff803d145e11544db897f043e0d3c8f0903318da165c40188af1d56363473b465f946a28ac0ab8a2d0cbe28cc3d78f4d0b062ee47208a15030227fc4f38355018e32c401e821f179231e40fb80e90aee15d478486aa8cbf28d40ab8a2d009e28c42838b89147a1e9400589e1146e1a5c37b870914762ee412187591429055e32f836102ae3ee451e415794562efc4f38b9b13fe28d45198bd70afe28bc51e860902ad2f5e32f91f51479197e32f8a3c977f2e247608a328cbf41545158b9b13fe28541a48a35043e279c3618a2f0afe029426d800b01d228dc32f904c97370dac2ad8a3c9727174c30f8cbb1f912e3e21a80a4971328d45c38a2d009e28c42e78a3d1e3628bc4e48a2a970f415451e4b859bfe28c25bdca2b1f92) (q (ReplayFast.packedGroup 6 0x47fc56f40d79666024606b80910f560094006409181ae02440be82ef14be27ec0638a13069e19ec54b810104cf055c8b882668203035c048830d02fa0bbc080867b1506293c4fd82c7122629e445c897f086a0b02048c0d71452024453c836102fa19ec5418a4f13f625fc21a806d11ae306c0ab82f71c860b06509834f007a05f45418a8b043e1aac16081f7089609245ef883101d223447db857a84cf0e9c4a84091809e024400640ff99fa28a206bc9fb149e284c1a782670896035c545821f01fe0b06509803d02fa2a0c27c847b0d56223c0fb883281ff035c13380ff0ace34ca06bc57f174200341b080d681ff099c2258a130cee173422284350a3215fc52789fb007a003448980ff08f2055c54b8887175a33f451483610d15099e28c857f02fa2a0c52789fb142641f42bb861d036a3cfc69985550b9a10d427c8ae684a30944545417d8f5e05f20c0cc871c85035e36980d682fb05f42c48b49151606045368a1304ce293a128ca6d04a21cfc3a18c0284cf16246fc8f2313f61b0c514418182fa16245a48a8b001a1a4454b8a13060a14641608761068e087c7a6829d14520294177844509b6244c0748f3f02ae0d0471c83a70eb6214a0bec17d0b062d240278a790ec20d1c0068a8b149e297c13389fb142600f43488a970cba087c7a68a2903020bbc06389ad179231e40ab81f701d2244c6e886aa82fb07c4527826713f60034509825115161b4c2508bbf0d4a0b348d0817c84a329b40788455043e31b479d88b30e82216c12846918f52308401241af835e003a26fc6ef0de6137c24f450b8fce29ea276c7af177100362768a5f001a2d148d4400d89da2a448628a5f152201d46ff869115161a5c349800d0a16284a006ca8b1bfe2ccc554823b00191a4e548869115161a5c6ff8a5f00ea142c50986b115b2084c34946b180ea37fc548869713f6142c5098a7915061824527450b8a16293c5368aa91bae34fa349c9fb14520d543d58a8b14be29b45d1918d11c6216c246874501d2136a348ca5f0da637fc3d588c517762e745d189fb142628a45368aa91bae0bbc8fb88b310b6128410a825089db2a44276869118321a4c862400d952200840068a128d271a4c545852d04ca24f401087ab173a22da349c52d149e1ac459987ab173a1a4c51446b1950614b43ab8a7914da328c46688a10eb243e2006c00d116d1a4629680210da61b64545804f04ca22dc369804f04ca1b6450991a915162a44010800d801a473c0ab44ed8cc211b454b852d04ca13b45d588f914d913b647c86d30db229b454580211e9a22da243c07d00f20e1c276446d802a4bd2040c0811db90a264848a76824f29b45548dd7115901d6144812700ea2ef41b58fb1235101d6093828900ea1c1c3658e050d4a463c03e8e1684a3247c53640758e0e049c144807504a22e8c3d291a884a31c1c093828900ea1b2c12886e9235109461b0825080eb1b2c3d58fb100ea2e8c12842898e0e272414489e3111a2d0c5b7848708da1c244e487070512278c5a183d7024e1e743af8071129a005403a836b11c9121e23689c90512049c4f1879d0eba01c44a680150b0e163458b8aa688db2724383828913c6223430e81270f3a1d74038894d002a00845428a7108da2dc42c68c5d164a2b1455382ef0b9e33144668e37119511b64e48289024e278c3ce87070ebe01c44a689f3002a29c41a38b4307ae223403a89dd07ca0dac658864d141629944958f34851315044e4812711e61c244fa89c9002a29cc038894d0512049c383802113ba1e945cf81571aaa31746588cfd0696254448e80c7184e2c946848ba314cd0a264a689790ba61c2453841278da62e140938a650d6237fc538850d160201c453d8a850e0e1e74845888d070e130c5a183d70c3a00846e7824302ae31746588289115622bc459887115fe216c6c589f31bf211b42e786e4851337fc538850d150a1c344cb89cf12ae008468489f31bf22a9c5928fb50d8e1b9c2e780f30fc62acc3db869f25322064144889d090e10ec8b18e1a824f2e1435887071602223430e81270e122164533881d1bfe29cc2868c4f1491049e58086b10da6373c0ab870905ee2e145338dff14e614344e9895b133601c44a687070f3a422c446838709862d0c1eb861d00422a9c22a8fc918ca049c45786b315fe1a441a24b858d621c1c5808b43111a2dbe1f2864c964b475452b412d81a604b2472ca23141a29cc1a482ef11c92c5e38491d514e6165c5334b018da62722358c6d30d612bde2c48f228d63272400a86b09393354454546b193c6150436c8aa70e0e008438487110e1e35444cd895b13a62834539807113ba1e944a6897902ae13e44e48a590a0e165c728803d05ee1ac4466891d198a402c31187e28d63348440c86b108f527266a88071129a1c1c4ee81570e122834553905513ea1824533857f23ea31740528cfd086a247469089c8954f291c3848a4893c72a243848a8e8c7b160c2918cc30aee18f495b48b98da622e24e4ca0d1c3a292464489f492ff297c2838535114631444fd8ec31425206e58b84888123350c4ca8091093a1194061838a859f206c16785c50b921374004481b82b22bda3fac3ad05423caa3d1c919189d1d6e5d68f8a8e8b15fc36980a48d1719c41088bcd0aaa0cbc22289948ce318541984641819a) (ReplayFast.packedGroup 6 0x271c5ad89df00e2272a20dc34706920d2c4d789ab0b1a36ca1cec34d155610d43a7890d18a23a0a185cbad19fa176430d42af8836395a140c7ad176903fe20e85a51dba12a426580c3887a21f422e4027802a009c11580ff01862a5a115c0150272192c04840ff804e03fc115804f0d26414a115c0150ee61ac207fc0150ee6173404881131fc21bdc548925d061607dc10882af16420a02061c0c30d49009e00a8027045603fc87380908457030c93340ff802a044c7f0821124b9009e00a80ff13f628a41778563004e17ec829811301221b641b580430455009e00a8a2905de03fc4fd8563073a173452f80c704ce24dc06183cd1bfe3da4352802705962c848ad4267802a2a5c08982c704cd158e1ce85cd002a3f842fa85f1152e158c54a80910f5e2eea2b1c01514be031c4b8859507420e9c2818a3d0dee014c5908a90840f3f3400440ff802a28a4348809102120bbc1ce85cd12ce167430d91b5120e243c5d68be511a203fc541811322b617ec49b80c3079a3da452f829324ba2c8452781f71522331427c83170cde032437c856281ff00542e68fe10bea2a5c07f86f7076e2a44103925c8d231b543488b1d20a51a4600a86d5214e1a44358c1131fc21a4e106925c8d231b5400a876506de01ba1cec015073a1a2e514863523220d2c54a89fb0db21d941b788c70a5a01ba325c6d9027118d60488a1306ae2a521cec01524ba083c0488a1306a22a520ffc3511425030e0618937061600542fa925d214e2f8415782a70122284c5148a9522b62c8417781ff073a0e6c1eb83090fee10a47ca8a8a83ff056c2228015058e2a5492e81530886016c1088a29041a284c1ab8a5f0ea6241c5f28b671522259c2ce861b055e10d40fb83730cc21be454b87870b9a14d43a181fe89e30c3c695426589e2188433341d18e8e40fc46b402783a2297c0638a2902260f2c54a83530ea2241c5b381090ee6009c1328535086a499c3c342658a0607c43a48dc118362654778842f0b3615ca0e8ca9506a61d444828abf120e2d9c084811314be1dcc64a8d2b0a6e29b42818265004e1d246e080e90cca14041a081d100f601e410a872b0da1064e0c98c688c0b0f7c91684952511161e5b38bad0b761cec8b145638f8206547444113952a2a0c527874d121a314427c87b1152e19842b1843508fa11d448788d115fe241c4388be516ce1c0c37b870113be259c4d385870ef21ddc668866f0c3a133c0ca816d0fae1f6c3e088910fc6208c40b81c3007a044c0888a130a7a297c22284470c0a29e431a86a70daa2a2c111844f03fa1e0c5648489011e16b40a283b08c6b2f940fb820f17fa28a2302c25724b9161e3d88a970cc2158c21a8a950e9a241c5d6828f24ba161c52f867b1f7a1dea2c3c1f7152e19845418a95149e1d344838bad051e1ec42b180c3121a314427c843508fa11142c381f7007a284c5c686048b0f2a544fd85870c0b2e2c514458786be26543e283c91e79158e5418a95149e1d344868c5109f22a5c381870113be259c2b185cd0ef217a433d85e10bce1f6c35286ab1f0a21e416581f71b56284c01e8b8b13f6037c514456395062a54527874d121e23444868c51105e241c5d68b6709f22a5c4ef896719a219bc0dd81950ac61dec1d0816d0fb61f0443c88170386181452f89df12ce269c35286ab03ee161c509803d134a11ec26781288c0b259c2968dab0d4a1aac01e8a130b0f096c3c245638c3a2a5c39d89591ce62af42b18a5f0acf420c92e82af040f081c5904563832a277c4b389a70a6e02e40b587c1102e070c0638111145211ec1da91050666133c50981f70252269217ec2fd1021147641281fc89b31e04355877f0c6a301a266c1f721c90b063e087db101e1eec20c8d04851f39cc2f4877b152d046e0b6817102350a065098091147a28a454a8357156103fe07f8a3c84df004c26f42578406083402d8151243909462838a11144e41a4547418194e6176452c4101916a2952048c17d14260244080818114520d844fd8a4f04a21b4c5d08593051e1f120c0ca13020227ec1aa8a4f007a02440c0888f0f9a094436985630941060608089fb02fa2a0c527809114da284c27c896f19121d6454541318a3a154c2a880dd20e104060988107001a381c0be8a2914260d24048915b06da293c177858d150629b45d08a8b043e11540808913088a155435580b903ee240c18b86ef1aea212a098c09102fa01be52f8a6d149e2a0c00688f9152e19ec09886d300de232c6628dd7058e0602098ca5f04de2a2a080c5030a363ba42f48c7c81af037c34540918122035c5998a9681af011404880d714be18140be915b0202024406b8a5f0a32161c45c9202820305f4022809101ae297c302915b0ee6297c28c8587118e0034489844501ce24d458a89d081af05f404880d7152e14b42c38a4f008a284c4ef8967134e0db45d08a8b009e003453c82651ce6040412b815702620bdc44e82c1102104c62968a970cf60db42c38ba1009e0994140800d0a6a192c21a91070262424435581cf2562016c24984d885831a6c34c86f7113a22845938865123a157438183790e0237ec448848919b50a061818209200a0cb432583a11142247412f42578b0e0db45d084cc820302442c3836d174214b4006817d009e2de4140915b1226014c12b88550852))) (q (q (ReplayFast.packedGroup 6 0x7ac0ccc05b01aa05441934169800e0d5c5bf406f80de0c1c93d8ce50c0a0f8424d90b880df1dcc0068113033214a40b48fe10612056c0379279059d06661db8b2082d312748e48d988123044c006c00d0f5e02445db836b0121049e048800d0be24974101820d10c501be6728626801b01bc0068485012101be36c8090801b049c006806f01221b5c2bf8e430d4e11141278b82824f0034037809106d61b5c7d88a97149e163402189fb0a5a2b64135826903ee07a410a80f101b2049c51482ef06960d04429885917ca001c4688317147a066405c8027006e3e12093c20f01210036037858d008602440068ca9145101be048893d01222a5c36c806f171a28a2006ca8b13f62a0c4b389df0a5a15fc56c8a4f02d22324422888508aa27ec1a582ef15060c34006812709f2381c23a8a97086a0c541d083a7147a0664013851b1f0a3ad42e482cf093a0c220ccca8314f217a4651412781722a0c27c847508f610d40888127004e3e120b4c45501e20d2c55f8c2b209a31b4789928b1e5e4b2a0a4c0371c8501be03782ef0ee619ec52f86d906de27ec063834b04ce0ff2050c6b518d9001e05980070616217c5f28bad0ed60e9c178877b0dee1c0c25a81490a5a02842ee8169114a0c6400d87c10fbe1fec41d864106b22a520b4c0a110be2eb41d3800701661bdc3b587030ef612d418585dd003a1f7c41d828d028a168c41287c10ff605242968be505e221cc77f823b152a269c31a8e81062a1d3c21182af0c8224346288eb9149d02860a4852d175a1dac1d380b30ef612d4381830b17ca0c340b4837f003a028411d835703ce3a9432e88ba814305a41bf8bad0ed60e9c3bd87030dee217c0504169800e05a20a4c007029205a60598a9482930a54059814914bd028605081691be20a340ee8e991071028600e8bad0ed60e9c3bd84b50e061bdc185885f05e21f043ef81f5101e209441d887303fa0a34050819882930dfc00e8bad0ed60e9c3bd84b50e061bdc185885f17ca0bc42dd83790fbe202441a8825051a052418a835703fa00040ccc1dd1ef505265d6876b0b760e9c3bd885f05e214c40608873029206640f2437f874e02cc5f2830d232222920f2d23f20de0e740f24295975a0e9c0598f9b14bd0a363b583a705e20dfc6f882bb052906463d392bb0321008e31d87a700461072059c6f7016506063d3871707a902ce00380b3151a0a343d392bb03220a32059c28d0f4e1bdc1a683830c1e02cc6a3841d030106463d383d51eee1c740c8441d8f4e2b547bb800883032f941788b510ed62eb4381830b074e1dec25a8ea5009a22f418a8b2b051a197400a8181131e17b45308a71018202fc34c8e7f03e906061d38be50ed62eb4381877b1d4a217c1788b51096a0c2c3e087fb062a1f7c41d8f9b0c823c4408487db16561d444828abf1856169c20e887303be1eec5b186990b422da2059c28d0706183c5f283a705e21dac5d686f7069a0c5405c8b2b16a21e9c00a830b10be29cc4cd877b0e0612d42e68ea5030202cc3ed8f11083a38e4524887314ce1d440ef890d120a1eec6288c2b08990e0e5f283a705e21dac5d686f7069a0c545958b51002a0c2c42f82b309da29cc4cd877b0e063e6c25a8ea50f821f7c3ed87fb1076107452482950c8221cc1c181df03ea1d446fd803d121a108c1578d3489db0a343d392ba816717340c080b313e90f563ca83e50c1e1e4a146c6f70519026e05c852d0a0643ec04d84350aa60334521810918a61664486855918a2145c0028fbb03f90a365d6876b002a0a345378c23000e0e9c3bd8d5d0ee60fdc53983d5069a253c5d6876b074e1dec25a830b10be2f941788b2b062a2aac150809b088e11143eb84df101216fa1eac015175a1dac1d3877b051a29bc611894f000e35743b983f70a5a12d4185885f17ca0bc4439834d16560c5455587f503ea10d43ef87db148620ec3fc874f09f2440c320428d802a001c5d6876b074e1dec6ae877307ee0d341d38373175a2d6c4a989930ed61dec2ee852d096a0c2c42f8be505e22cac18a82a10fbe1f6c41d87f9083a21cc0fa81df155610d4522874f121a3144146864116c600f41ea8dfa851b217c47686e1051910762d1878303ba37c21eac42308f10df627c8daa851b37ec1c141f5854242d477f4007800e00540fa8dbd01221b645f28773051a16344fd834b1d910a3604884ed0cf5001e5d68cfd000e253c4c783a70ed607d4146807114de0c2c5f2877305e20fdc2f385e50afe163452185bd13de0d2c78887a51772281c74086c30a1e29c453986d305a73f2c081828fa2760f52003c3a703ea0a340388be50ee636f41fb85d30afe16344c9895314c627c4522834b165607dc0038a7b0d862d2c50440078a1a1dac178887317ca0d2c59581df03ee0e9c78880f103ea15fc185885f0d5e1b4c3548445170608548268859103a3f440778f130bde001a146cbad16ce1dcc53c828f0b12160c2c78a5f0bb239820facbe5074e0bc46f3809119de0d1c18a80b9165607dc5a887a5169201c400a830b10be2eb43b5877306e61dec15085cd096a0fdc75287df0f82154c412880f0a061d1c06c887305a63bfc0fa826d06fa0e0c0cc809702922d6c4c9828d14f5106e1868bcb1d390e76032814886170c2c4df839d13ae2f945d683a706e6106c59581f724ba) (ReplayFast.packedGroup 6 0x25dc0fb834f049102266fb8992810f021c4c58089005e00c413386971336093c3608707048e269a133d03d049f238c42d87cd049e0224017802b005a099c4bd89b112ee09a412481f706820bdc6bf815684d30224043898b049e30244b989b1069e25da133c8e310b6093c04485a7068e0d245db8976849f267c4d3874d011200bc0168031121a241457f8abf0d7e1b043a087070f2a0f5c1a242478f261e54572864c84271d345ac8df683cb0ed41808f6f22561932044c0890f4e269a044c04703ca00bc01689270062264c0448907121a24145d6887115fe2afc81e86c116e6269c39c873f0e821c1c4cd80150f42263c4d185d30ef61c04376847f0b5a059c83283770689082e105874e811302243a6899e83cb02244cf834d03ca082e4828203957e169a0f2ce9501131e944d34087820e263c286802f005a00c4043899f0112268c0be8569115622bc4388aff0d7e1b0434b87071336269c3b4807113261bb42e990be82fb187c006807113250226043899f01121e744d3408981121202043c087020f00544d34089805e00c404489931bee22145938c2b0d7e1cfc70f40898112267c36c807102f90226357874b0272021e4c7850d1232387a042c2f925d1020e2c28d0e80df24bc3b88a7680c31ce43b486b914e1017e6848a4080bb0a1c13f81550296124c02d404b912e1222024c64d21c50066023801900561f92023c04713ae01bc4d7836b0ab6277a023c083020e021402389d30e9e24346928e5d0e0e4aac377404780ba017c0248061008e012c042823d0106085404380890e1223645664085820e01bc4d7874f121a314436a8dc51d05020e04289bb020e01bc4d7808301121d444868ba9219107763d383e8810b017402f804900c2011c025823d020e1d544868d2503ba270c04289cb1cba1c244ef802313a507764dd8107010602243a8890d18a211ec03789af0896115486489ce810b07744dd8107010602243a8890d18a23a4c0f2861d020e1d444868c51121e2f6c044808511a219bc2e6874b00de26bc8648e83086a080c4df85cf138e04e435242039386041c04180850c32150c2c08557204226aa0f5c00716fd053e0a7805a83d30da478141dd83ba07960838ea683bb187c30d415183ba0542083c10713b607ac3d089de820f07a403789af03ca272c107874b00de26bc08389c705961a9a0f5c781079607a61a689b2820f174c083874c83cb277c47f89db0e9a1bdc48689d318a20604011928c83bb416410080d882a3037c82c820b212d041e48788d1252101be08389d70e9a041c4eb8351121a20bc02e805f00920184023804b00de054411e410783ba276c3d58107137e01bc02789c70a0e017402f804900c2011c025823d0476373c4db8771004a473c88e410783ba276c0838b451395041e0ee89db020e37fc4e341079376017402f804900c2011c025806f047a07744ed823b03ca041c4d58609138615fc10941e5936607a44d5835503c907a64dd805d00be01240308047009601bc11e81e9138611a494641e983ba2ccc4ed41e59376017402f804900c2011c025806f047a020c04289ab0c12270c2bf80a503d2136c44780e90b6d07760ee89c300ba017c0248061008e012c037823d010a26ec0f289cb1726186a0f2c07113bd07760f289b31e9a272c04380890c36174c94888cf1a4a1cdc0f58d21105a017402f804900c2011c025806f047a021c041808913763a0c23d84350d6e077435541eb810e0224478873700ea002c4ef41e5810e02244dd81e5119a23c439b807513be186c03889cb0ba6328c00589c283d33a0c5c7928c83cb20b402e805f00920184023804b00de08f40438083069249b20eec1f7048d0546043808324d901be03789d703ca1d3c0ee890d03ee0542037c04900c2012c02f804700ba01bc88e81e90dee25044ed41e586a2275c02480610096017c023805d00de44740f281e98f561bdc4ed41e586a2275c1a3904083331d342e78507188d05466288cb71d0501be037819903ca275c04380830e9a2434692882f02a21b2c10a8351049507965cf89de8333066403786a6833308ec481819900de1a920ccc19913b6079400a802683cb1bbc37987191f89066603786a7090207dc35284350f56275c0cc89b306ae07763a78b571cb506661e581990f0e271c2e683d1204e26fa0e9c6a717c21a9464e84b72342357c93a4199a24649a20a8c7071cb901be36989bb00de275c04180890ea624344178c511cb6044e331847c80df1b4c1a889d6804f009c006806f147a28a400389072369009e0cc80271b3201bc006877303ba07941058c9d092a421c02d80d502a2062c0e9811283cb009c0ee85291f5606641ae8d990ee6003408981e9217248b424a9087066a45ec06a805a83bb0664100925c8333009c0378a3d0ee6003454a8a13022605a451481e5027207740068a9500de28f450981691452079401387730226488c0f58b0f092a421c39682d1139a04e46cc8b0317c206620f5cd99132a126c31985c7250a450464e91a483cb009c6cc800d152a01bc51e8a1302d228a44ca81e503d61d240068a9502d228a429486c5160507ae0f2871b00de1f1c92e41e5801a2a540378a3d142605a4514802703c907a690f86370b8907963778d99132a1d2429481eb24b907763768495210e1bbc6cc86a717c2)) (q (ReplayFast.packedGroup 6 0x1bb426e838689e7187402280710e0e1c7427983bd156a234c1c04759801a040c264ca7305a61b0c50e82430ead0b4e00686d3173e28742648a7705a62422147c6d3051e1b4c5dc8ff5113e2efa361c4c9148600340388bb9140e29c410f87590206002c30e8a610d8611544f7905514a60fdc1c0808109e610d438389dd1fc51d6653984c90eaf1bdc53b44c9801a2ee43a58965099114be2308f42899329c45038a43061a29d40388dcf14de0a6c0ab84f9004229cc1788349239e463436688e107ae2d1c46887971302187459984c91576294c2978cc48537308414d472b87160c22343c3011ed901f603e8079070d1a163428687159501de6a0844700ed1c6e43888aa8e2b2df4892455b86d6156a248c4190952206c2484605842e086c30247059d5e22041a246e9809a21ea372cce50cf51b8656f83678b1a0d9c04346d185b21c12366c9a1231914067a88656899315fc28c80a50e92136c26485008d4301c44c2879d0d42276484546c581b2155a2fec5191ded035e02c85fc810f037c04380d68d6701f403c89248d63160402446a1870e00248ec87968ce31194701436381be0d8c107867086cb08b406c42918aea428478240439bd6010c1b28ca8845b08b41484365841e2d941b28d1b0a9a19c2349c37f0b7d1a4607092308d072a6c06c467b993a1aaa320c1b50a011246254843e83f707ec1d68b8a824b2a341a68a22823b049408e8554859709fc4ba41978a36244c0cb8ac71b3209fc8294197888a004c24883e102b201e488983010d4a0b2c0cb449182b201e428d80530c82414c90e8eb70cf6155c4898491093a016c14581851ea119ee28d864a8c83146c320864b888a244a320c51b00a605641f08f2d06021a9436c81968c7f14a40ad85c88c6b084c408462794fe29a454a861f002a29d230dc5af0b5613d42ea82d0899737647b08a0e883f08245c843398e82241455f83510082129c15f834482cf2414615890d15fe0ce42b2404b90e22eb41fb86f70ef616a42d287030e02059c20f84cb009a012a302c37f068917d61ce880e8537386436c80248497087c01e834f114220b446e82490496363c14d85a28bdf1c042f6c377058917a650189eb14a207d451f4343864e0b120fac455043e03c41a78c6d1e7622cc3a08f7e810b03c41a78342805700ac0424047808e07d22e3c0471bc50b060158047058116fe01580470c7d08e601580470471120e023802b090504a6023802b025116de0158047131912ae01580470955169e023802b1cfd108601580470841168e015804710410106015804700811686023802b0d41163e023802b0e2912b601580470959160e01580470ecd0de602383788adf011c732456b805637b22b4c0470f710bfe01582fe8a6700ac02385328763011c1d84563808e00ac77945618056011c6fd413b8056011c09d4531808e419227ac02b0f0513b6023900a896b00ac6f944a780562cf214cc047053112160238ae888f3011c4dc4469805638ba211c0471db1107601580471369104e015896c87fb00ac61a43e980561efa1cec02b0f790e0e01587b686ff00ac3dd437780562b221b7c02b008e2aca1a2c02b008e2ca2193c04700561f8a190c02b008e1f0a18cc02b008e1f72035c02b008e01aa185c0470f810b6602387de809b011c02642d1808e1f6a164c047159d0b1602387d6854b00ac3d942958056011c6c6428d808e2ada135c45515c109a61da878e84cf339425c826e84ab3c5471c424f836225a2123cb2d00dd084e17b8a388417015c26f406f80de2dda0bac99502e904be0e580fd025d080e366857682fb086c1138a0a82eb03441974117858a0a92083c92f0ef502261da8682810f401406c402f808e2f4401740638026397a018cd85058a1022017c17520c900b60ea899506be00bc1ea812f052e0c84016402f909a3ddc16c402d8f4e3ddc20982c9081900ae4c18089133e00bc0438997005600b40188117132605f44c5874d120e2434482890f17ca31446158bdb08f211ec2b2843509ea140c3a1850d131e17c4105858b12e6018c4bd8f8501722f7468d897680c7011c10189a30112267c0158063005a249c38183591056041c08c420b822e264c66b802e82fb00bc10189a3022e264c28c857d02fa25ec3cf86f702de266a0bec08902fa267a101c8ff040500be01789a6820f1f0465e402f930e02244cf802f005600544c78507020e25dc12383510ea6241c5a78b6703ee32e2083c1070407045c4c9417d869a082a08bc0890426267a083c087132e1b544c38087132e041c4c5817d12f615ac04389970112267c101897306b2045a101c5850ade012208bc02b005a031c08b8203100505f64c38247002a263c283802b0062260c0be8d5b0a69091e00a898f0b9a173c2ec8993178e268a083c015131e261c044899f0ab2129c4558b67020e0d341a8897b12ee05f465285cd0bb21e244d1417d810e43ac4cb41078ab202244cf8efb094d02264d38089131600b4018801500e2263c4c9850d02fa158412388ae811302241a38087132e1b4c017802b020e268c49e825512ee264c35381f71bee2d341244107934e002c37b899a81130224083898e848f31446fb4089810e265c3698ba7130e2e842c189930b9e141c5bc8973005e00ac0448887111e2d9c3e68f330a6a25ec21a8d1b0d52) (ReplayFast.packedGroup 6 0x2f7213cc71f0c99092e17782bc80d70b840358842846f111c2228519002a1d2413c8034846b2a7c48940fb9c6603ea0f2c095067d012e025809f80e20032036c235046e0b544c8404b8496012c04f8ad7001a3c6c0364081803e006c29d404b8096027c00682eb173e020400a82d30ed2092c0f281570a0e1b6413583c50b2e15021e2ca471402473c524426b8f4a040c3ad89690f22072c13542eb813e00348fa852d0b25079604f81e50019027e175809f001a002c68342eb813e003400a82d30102178417587a51e36002c2ad841b226e26b47998157113a2d9c1f18b271196211c91942eb813e092c0068773001642a204fc09f009702044a5824b14ca0144006801505a61da428385e10a5a1dcc3d2855b148241dc5028cc50206087c46688cb0eb6237402587070d81027e1258051001a005416987690a0e02042f0852d0ee6027c4ab8a47198a23344658c2700963b7204fc3c501020bac028800d002a0b4c2cb8109001a0054169808112861da428385e1013e2d9c43885870a6a1c0c38085a508321ba421e409f8ed2141c2f088ab1196027c29b88a1081733d438192ae813f178446588ab01924abc1d6809e878b092c006801505a602045108597142d0bae1258051001a005416987690a0e02042f082eb078a288449d8a1b196a03c445588b316ce21c442d85370a6a169405e84190952156c4fe81f5069e087c2b582f906810f16175800d002a0b4c0408f33114e213c3d282ad083626b40ab89dd1ede25a43b783a11c8a045c7a842eb93da092c4f98051010217847a589e88497092c296800d0f4a23da125c24b055b156c006424b8da6003400a87a51162055c005852d04962e7c5d7426b86da104420682ad1ecd092e264800d0a5a3c6c47b41e1998a42720ebc5e1122a331204fc7690a0e17847cd891d122e2484450886511a214d42d28265013e331420c843d10ea224437b848882cb3b745e889c51941035650b80c713d1025e04b8165028d020606a80810019035606a82d3002a2a0a06ac0d5143e3c9c296850715061e948fa8b9f03ca164c0ab800b14fa1b4c53d91cf1772282206ac30d01aa0032040ca4506da3c9c4a9852d002a1e9478d82d317d641041c08a6300a229ec627845504d622ac457808110e22bfc21a8437087616a42d28c1f03c2025c0b2847f14fa0e741bf85b70dca203c44a82931cbe0dcc5b5406d8a5a1e948fa806d0b25035600a8a6f0a0e14b45f580d500a2040206ac00b229501b67208361208214b402782d3001601b44508b3701a901b67208361208214b402787730c220b4c48e8f9b074201b206ac0750a5a013c16987730dee42a44fa8a4904962832036c36120821d7c03688d7078a483419682eb0d462b2c10880d5246a075c4ce805b00f6361c33c43c586c226541758335042200341e283e507ce4adc86743c58f2a3d9c20542eba01e015417542cd91fe0082147c1550731094627d804d1131091e3598bbe8043008454b4039859a0f12010c0210f4a0db401c9041151100e600a82d320aa2974526807115021e94720859714d500864fc855b142229340388a81002a0b4c3d28021144e1b0c0f28361048e2a240ab860914d6002c5d28a8f14ba141c8e740218f4a01c45408a4d13f2156c5088b3f002a0b4c186803915121824535800b151e00845d18745086a3224606918c80430084186801505a6094452e40398ab628441aa830d0f4a01c4540801505a61b4c38a828f14ba3dbc65880388e2b1b4c38a855b0943128435284450d66385a38ac6d30f4a2e8a361c6d3173d00e670780388a47148c60d468188561a92153c303207d095e5dc81e680a31b0c30e81031bae1a0428d925d054e014464e874902ae12544ca825703cd1a0630e81031bae0b1c4c486808d871bdc2a945ed818203242f6469594f61404532465f94121404502456787d220a22a9ca7d14ce140630f846b801a005416942a78ace0b1a056c3e7015909ee48389050fd62afc2b7420d80821d4a089c3d3022504e61af827a822704e40898e072096357c306827f041a1b6c1534281859214ca106c20d0e2904e67038139054d044e7b98e0705022a545418a4f14f22a645148a8b0e9a24146158fc90a8629b406989fb06b2044c2e6878707422df422390fa82273dcc2358f731c0e2a548c88cb11ee60a047038a951506293c53c8a3d145246d466889051bae034c4fd8113017603ac0a285150fc1044e5418a4f09f22a548da890f11a219bc4868c51120e2f9453c8cd10c4228a4280810b021e044c18b4501952a2a0c4b38a4f14f246d45458cd1120e24143f58623157e0a341a0446b9bd228f213ccda908d6138c37640d3976a3dcc140858104f2357c30685fb0efa1404069915a8a0309fc8ff84df1b521264280861884f314647b982810f0e154c82583a10172034c0f3865e81a71464069878723961542069c6951abe183413e827905c6034a230c4611aed09e61b4851912d604bc22292b109be09e400488eb0ae91a562fd926f0d290a9e35386a5088e11145be8b7509be1e1c1538d5e84fb18346af85fb04fa09ba127c2d30e9a29d20f2c3610f4a01c45cc8f6f03ca093c4ee452f93222d02279c42f0a5d0b4e16984c98f4a0032169cbb9140e00340388a4305a629c43ac84c90016298422a86c3043e2874279875ba116))))) (q (q (q (ReplayFast.packedGroup 6 0x23444868aff129e041450380610b0e0b1416487770166038c10c846880c3253c1698a75029e29bc38180290e9e241c2c382c916ce2eb404d8ae3121e23444868aff17ca1abc0cf8bb3062602cc2d3841700c104161698a75002e2874014814f0e9e241c5d68a6f011a294c37b8a73020a1dcc73983e307ee2d9c39d85350a6e2bf411d809b0b0e243c468890d15fe31446928be50d5e253c16887d5104600fc12785ed03fa105420b8313061201841d08399072e1c1c6a6817a849f0b4443c82c9000a088c21e85691e6e14cc7cb410585a629d40a78a6f002e2874014874f120e2d9c5d6808d14a61dcc1fb809b0b0e243c468890d15fe253c380870305920b1405980e31b1e11a2071cb6710e614dc34d86990bd902ce387853281371cf4278877a811b005c50e82ef002e28741698a750052053c3a78907175a243c468808d047602cc0718be514de253c0828703049e3a7c5d983130b9a179402382d1058a2abc3fc88230135093e00b8a1d05a629d4014814f0e9e241c5d68703121e2344071870f14de253c38087790501041600b8a1d05a629d4014874f120e2eb448788d10166038c38782d314ea00a40a7874f121e2344537894f0e021c0c3ba828081c70b4c0a7802914ea29bc61185e7075e1cbc08240b3811a08ec1698a75002e2874014814f0e9e243c4688905157e243457f8d25120e2eb453780b30e021c0c0718c230bce0ebc39a81058e7a370c74f40e38052253c2b482b5056e33c2059c14f14de3e5c521408d86e6281c1698a75002e2874014874f120a2afc4868aff120e2f944a782ef231a087c0fd833d068229cc0ce808d052a363c5e787390d3208fc38082d106fe024c04a844519d1005e08280b314ee0b4c53a802901c629cc0a78a6f002e140c3a3826714a60fdc12785951a1602e421a8510802f02cc53b82d314ea00a43a8890704a6053c53780e314e6041453c8b670e92265400b8a5307ee093c13e86ab0d4e10d429e86db0172441213ec2d3193a083c36d8680802f26540718a73020a29c40598a7705a629d40148751121a20bc22290910cf61aac24c849303ee0c74191831f041e005c02d8557140e060c10f8c830489094e60d83b5016629dc1698a7500521d444828c2b01c629cc0a78a6f0a06099c52983f704a6165436380b903a22982133c08d01b1094e28183b50602041453880b314ee0b4c53a80290ea2243c468890d105e053c537894f14a60fdc2ca80b906660cbc0fb835f06ba27bc5038b5d043e09145a782dd05be0444254410594f2053c059810507ee29dc1698a7500521d4448788d1120a2afc0718a7314de094c10a873321ea18746628a4284a702cc53b82d314ea00a43a8890716ce0414529814f14de094c16d80b9070229840718a730e2e093c4828c2b1fa61b2c2258add1956235430e80e906be43d46a3859121260fec95a4253829e02cc08283f701c629cc53b82d314ea00a43a8890f11a2241455f8a6f1486331430e90f507ce1ccc1f2821511ce0022082c0e314e602cc53b82d314ea00a43a8890f11a2241455f890d105e241c5d6814f14de253c296808d01b229e43a4871705da26541808415155a28c40378485020a156486e90c308ca290c4f782150e660d0487a80eb0c3a193428b8377181e486c439810f140e077c124410581c629cc04680d90e9226541768717016629dc1698a7500521d444828abf029e099c28f8fd30d92124c10a90870e660d0487a85b500fa04e4129810484cf1c5c6db417b80ba1bb2071c75701670f2c5768a78811b29e47b982d314ea29dc014875114ee29e404680b302f628c2059c905157e241c01482d314ea29e404683d701c629c405982f7143a1fdc19f83030412281c18d90590b6905ee14391750e3a1bba046c0e314e229e40468a3102f6287418182090636298413e814f14de0b4c53a8a7700521d44355890d086a31445f88a4282f70b4c53a8f7314ee00a40f5408d80260b4c53a82871a9a36541d0817b091e099c22383bf0d56023450e427d84fa08245f992748caf35346ca81b102f6003a0c7c4e52446195a071ca79031e1464071851f002639c2071ca790e2e038c7e9418f8e2e063c3a444dfa1d215ca1dfc3bf088e1aac104832b0d89123e93184de85af0b5c0db84e50011053e36186d914f10176142827f00ba00242478d6d029d1ba601486e88eb30f7c3c5416782ce1d4a3a2ca6113de16d46e4473387ae0f8c6ea8a308e4302e45ee4471824207121eac7a70e663ddc1ea87210011041e3a8890f17b6046c44d40298e8a041c53c80291211041e1698a75020e0d44503424f87420ed42f0875a820f1d143b9875914a60fdc1078c37049e241c5b38bad020e0e8423891048eb73434083475985a61d1453a835306c627ba3a2c2d314ea0d3450e43b182e20ec238ac69b06fd1c362b487368dd30b4c3a88a7480530054014819114ed1b9640381cd0e3a002236cc19112111b0e47f8a768d672a2c00a8a708cf303d419f81a11df90c1e18392a48c0f015c2be86068c13065c6cc830902b60e7c7a085b7850a0022269c4d30e1a0dba2b5c31b0f361bbc1c7856a8b2f174c668456b8a321bbc37692d103e6215422280af0af515064ca89308a77031c27dcc0116d912a61fe866e88332a4c65f89f885d7296c283803285c33a6416842d59c7a) (q (ReplayFast.packedGroup 6 0x87c053815702120d3c0c2803d030647d451180a5000e136c4298274830b15fc053815705ee47d40528a1709b6001c394418380ea087c053815705ee454c47187cd10b609241a081f701d22a8c0c7414985ee06fc07683db02860d0463981a281cf328c52440a7813e00340738149014e1e941f1898081cf06140c185190afe065c009844501ce24d40d783050392373c0d841c980b21b820d8c0a70ec6185a0d7c57f032e14642228555126a306c823418f8afe146425841498292063c3698e43088a091c0cbc309063505260c781970a3205220cbc18f0dae0d940a4c6d70292063e0c181858096373c0104183814e29646e7811d8dee0082053c0a7023a0b34098c04b00e2297a08ec00d023a373c010804b014e1f64163800b070209ac2f4411d9b9e008402580a714ae003438b89dc81af10941bf40a7835e029c06c851b0cae040c00640a79226029c0d78955072a1bcc21580d710de3aca06bc0a712aa0e54379842b0926014c0c1830101ae06c430b87250019035e0538955072a1bcc21583010b1215547609046814f06bc489895500a6029c08e81310aaa155c0bf858901ad05fe0bf852482631104101805a81af060c4aa83010a92035c56f411d80a606bc4898183014e255418090470b1a3b04098811d07361bcc591842b0aa1060e0cb8ac682631494098817f8efa36246af411d84fe016c2208ade814f06bc127891300a6029c08e8185030e03740bf839b0c1202c414286eb088a06bc127891312aa029c395893509c6162423780090e2e09ba08ec1af049e244c08e842b0dd621bc2ab411d849e244c4aa80a70de60e2411a811d0a3e1b3c38e846f071615240e4818a823b029c0d7824f122608d42c680b10b12014c379819712aa48b4328811d088a155a08ec54903061cac0dc84e307fd029e28c80a7122614642bf84451269029e28c89130a32014c08e805b03ca029c12789550882124c18090070e5611849168ebb208e3c54232800901fa2c6413c818e814f029c4aa84932389047628c80530afe06bc13f811d0aa234cc1058203861210ac8ff411d835e14642bf8203078609fc02c82891e5a0c248ff8ac70b6210bc30b85770ae618f408e86730ec10a260d785190afe4034101c27f072e0e6c18491ff158e10bc101424f93220364377827f0a5e0c24127857f0dda2ab4249893500b509be32881b8849f1bbc297839506120c040d78991032e0a1413f80d913ba093c328826f0b1a02c4144904702fe06e46bc8008851314bc0d7899101b21bbc13f81970612093c137858d016227743288395050a0a242ab86ed0926126402d8c4b07fd0a262978aad061109be7038aad0aa224e425c86ec849f162478a8aad0aa1065e142827f032e420c829800909ba3d0431f83951ccd082e4aa80a7073d06be12783911682093c1c889550726014c28d820b035d093e0db824f050e09bc672899115ca23a425b91751c861cb2127c0d912261d644aa8499071e1bca0f2c57f0d5906de28d87590936172c16b8db08363154458f85568357055c51c419f801a2a5204cc09903c901f63c383a121f5018635a856480530bd41bf4017833e29dc484806114e201f400b8a1d033e29dc1698a7500521d444838007146229e40a7c3e321e901f6169814f033e29dc014806114e2005c50e8a6f14ea253c30e807d00f206340d881b714f2193c5308751120e241448780071856234451881ab140e07ec1278d950e2e43bc2258b0d14863afc6078e230b8d093e0cf82888357067c53b890900c229c436a8017143a067c53b82d314ea00a403e8a790c9e1d444838007146224146158abf14c206ac0db81b100f218746ca871721de436c225821515ba157c3a28a530a060da401b8ad10d52419c80a407d94f20184538807d0c3a0b4c0a7819f14ee00a453a8017143a29bc4a7864d0e460bbc1178a0714861d4c4868905121e07ec6288abf11a2388c66884f9181e17842f3812105a2171c43c90c680fb0b4c0a7819f14ee00a453a8017143a194403e8969070e1d44483800714620f8c270819f14ee018453890ef0cae24220cfc06114e2067c1278a6114f20a067fb864c849f053c0cf85590ca21e840308a71056e0f5c7e58a7305a629d400b8a1d14de0d343a8890f11a22414615890716ce093c4a786fb1ee62c4452985cd196a0a0215bc2d314ea005c50e814f00c229c40cf85590ca20d343a88905157e0bbc19e8215056e0f9c88a8386856f0b4c53a8017143a053c537806114e2067c2ac8651069a1d444828abf1b16243c4688c2b120e2d9c3d0824f129e3f2c53986fb1ee62c4452985cd05033b2c957427d82d60c52133c3fd0b8e19b2129c1170811067e030819f14e1093e0308a710c3a067e0828a78832b241455f890705de31a443980e9167104163d08ff717da275204dc6bb0d821a6422d406180c229dc04d905f14f1026e04d806114ee29e43d08b110b9a290c0828a730f022df458d84bf0cf504161698a75029e29bc529874d121e23444868aff1a4a005c50e8a3105e21a5c83d8f750a0a13e43848b73159a33147cb866f08a60ad40ca862f0632230a071c6f90589026e0308a771ee629e2030c017143a01845188007120e1ba2046c4130cdd018638082d314ea053c5378017143a0234529870300521d3c4838b67175a1dcc1fb809b121e) (ReplayFast.packedGroup 6 0x13e0098010808705640a98527093a47fc916805b09160022012c90b097e00868ff805a802300548b88011004a010c01040258a5225842e48759092a127418492888043002c52e8529002a45c454985cd004200943ac849b0b9618743198bc2804b002c00a9171061203a42948a9315720e7c9448a27050a12e42e5861d0c8629ac1a68efc80431274406804f036a315a008c01522e2009402180110041010e82981b70bf20b2a008c00b0172173400a91710e762a4c52e80110b2a2f143ac8ab900850086294801522e2008401285cd14ba00548b8849d101a0144916864300e229aa028c01522e2013c3ac880d00a20e7c142864280e3002c54983010612289c406834d0c3a2b745c0844b0a95014600580250a5229ac52e801522e22a4c05b849d101a1874027875907322ae42d884330896010c56e404f8d122032008c01522e2061c025880d00222ae43ac82d70c661312025c00b14ba2a4c53580b9192a2d9c483873b0b2a010c06884188087002c549834d144d0096294801522e2172424a849d0612419c1674021861202da006c9fb152e14640cf923d14520bbc8c883bb001a192c4b5400d81721e1c2a781a480170094005800d00861b4c6208f2101b243cc006800b088a390a006c46b00960034532850d004a002c57b8a7b01aa13e4027852d032e0d9c021807513e6282c010803d0ba6328c46688cb1a4221c46448dfd0b4a1bdc248400d804a0034005404f80160094027800d8afe47d4006404f8c3a012c012800b15ee014434a8071004a002c57b805108da375a025c04f00961abc005874b014a067a027c0d500961abc04f804f0456005c28681f4813f00945cf800c809f003406a802500162bdc1b08015002e1e9482a91f500ea2e944f88e8d004201442e9865a80971abc005804b01520032025c00d002a005c03a80210096174c012800b15ee1564028865b01a9012e012800b15ee156c504400b80ea132404f802100962954005802506c20354604904100a229440278a57002e0fdc32d400b8016012c010807584860092005c09f004a1d2c0cf91f50b26002c52c86f7035d009601282cd00ea04c2012c00d00ea00940538157002a2ef408e802107ee012c50c8a0306923b6c558411d92ca0092081c281020901d626480250da62ee45d184a080e304140104025804a005400640258e960094038865d0206286409380750c3a067c00580a702ae0bc42ad8f1b140627ac1aa8a5714b21e943cb83d70d9901d601280710cba040c50c812714ae005c06a817903460084599893d023a34e403a89eb140600f479c8a0306aa296406a8075014e055c1788a57128e065c21c8fa519921b3428a814911c60f64210827303f21fba0d1c0a702ae297c0058f1b0ab62eba0bcc65d014e055c8a8811d00420fdc69c8ee0824f029c0ab82f114ae005c06a838114a2377c62788ab0066001c52c8021023b1eac14d41038e96067c7b9874b033e040c0d18103002e01c401085d30cba01443a5819f20aa03542868b07184e23346514103801a156400580a91ee604745424071804a1d2c0388559013e295453d80a9033d01c604f8025002e0354053815714aa287c53d8a631c0e14340108051000e22ac627402580960b340108071143e1eac29680170a0e065c5dc80250a1501c606a84f90096008408187ab059a14b400b8507032e029c2ad802500ea32c40d481270d4201c44c284c307ae06c40e48349140a282c0bc8a0c83930db42968507014e32c40cb81a901aa01142e7815707ea072459b85370a6a2b8c05c843703ca232433481bb025603a46498e4a83cb2afc6158e591baa1b1c30241c981aa029c0ab889d114e2afc6158e59109e0cfc6ea86e70d8e2d4407986048363012c01087ab032e029c20d89450e4e0fd2093c04b004214b4081855b0f56009400b8507014e32c40cb81a90b9e3c6c20d853b1289040e02580210f560b34053825702ad03560538157024e28fc0258021059a0354081893d03cd040e0938a3f009606ba06ac127147e012c0108b2f024e28fc02582cd020627a4053815705ee00846ff8017148a173c56087ab142e03541a584fa8207049c51f804b00421eac1668f1b11ee049c51f804b00420b3478d8dff014e055c56081970ab609ac1e24071814e055c17b861d020601c40cb861d0cbe154c0828b970d29049e0938a41001a002c5248f730239049e093809f1489049e09390550019049e15680a702ae0bdc28081970e9628044f4894301e20d3c09380170a1a3ed445588b3033e21c442d87a512022bc41a082bd07ae0f6c10f8a471f9629247b980210ba6169437f8482835f090c0104127802a049a0d1c0a914c9065e05381570e961dc40c7c017002a067a0c1c5610305061600a80168307186c2e885aa82df15cc3208576815302940c180a902dd060e05281830afe33bc1b58f73023a28320c1c0a502df156c50240a580e2029c11d80a50c3a05bc3d29055030601444f68021069e26141eb83f48307087c053815705ee15fc58c907d180a03a4225834110ae01d473b416f814a187408140a9814e14642bf8237063624d42aa86ab03da05bc17180a8814b029410f801500e2381c82a800b13da29042de834f007a298c66284f9119a20b469082490cc63222052c0a51ee60082052d077014a415489b40a58afe))) (q (ReplayFast.packedGroup 6 0x1e9c1b58585052f0a5c3c9436b81f609ec1b5860f06e20e245108181020a446a1b8c0fb06e21d321c4c1851436143407d893b07c628546588771142e1d347ba836d920a1a646158b270b4109ee1c48185143624ec1b680ff06e2004451383d707c6340465884c304f628840c08d068713008c51180fb0ea603fc868436b836a1e9c1f282e706d50e1e82f8cb081ff23fc50f87a1120e2d9c0c28b111ee6173450c85070a6a10d41c080ff14461e043558b7d07762c6c64e4381978232c207fc1850eda3dcc50c850701f62c442e6890716ce14d44828c2b10e220440198a21020a040c30e8a1b19a203fa1b8c8ff144e0dc450d80231a0d0dc63d3838106e21e5a1c0c9fd0f4e0e045108fcb22350e06513890d15fe46340c88a2286eb03d419c43718c1e0f943d381850a1a187407d82e706d60dd41b4837086eb183c1f287a7030a143430e841103aa0dc64f28c9b103a243c1b6c75101f50dae1a38f5305c9049637b812486cf141c7a28f9a85bf12bc39b41658c3e0592094c2df02510d9623284f286c31154255402d8f4e00b2025c9910095084e31c821286ab167430b434f8b3a184a007c59d001d057e2ce815e8693167430843238b3a14aa18fc59d09450c762ce849e802f172400b43198b86005a18ac5c5002d056e0ad8016860b125c00b43038c02005a17ac5b9002d054e0a9801682b3056400b42eb8bf6005a16dc5ff002d0b5e31b801685a718cc00b42cf8c62005a166c5f7002d0b2e2f98016858f17c400b42c18936005a15bc49d002d0ab624a8016853714a400b428f8a42005a144c51b002d0a063b98011184509d63b980110ef505962e781648037006c16042738bb22daa106c351041904062d981008007176400140358e8e00d2137c7690a7d09ae347815c84d30fc40ae4257a5ae04c2127c01b0bd9092657c80b0803b00742d3424786ba0dd2121c1850c9108de28c8364808f0074023422b860209a20e6c7a70399084e28c846680bb0a1c02e420b85423bfa101d25b0239080691281aa83cb304c0bc41c99bb2061a0e3c5cb002d002e0058418836f002c1754125801604920dac00b099506c60058626835f002c31a41ad8016084a0cdc00b033506a60059158834b002c91d41a3801647aa0cbc00b23d1061e0058a0e82f7002c53f41798016257a0b9c00b1519059e005837082bb002c54941578016292a0a4c00b0b3104c60058a68824f002c2cd411d8016296a07dc00b144903e600589f681ab002c36d40b180162a1a054c201245102961848398813f289c2e98a1e80df03ec3644051873a2002027c45502cd00560058015002e29a4286862700222a4c6ae85a4804b002c75e4011802222fc00a91308023002c04f8011002e1da473980250e2e01bc36783eb15121c1c5498739009e01441808bd5072e052c13f805b08861aac107817280a3002c0278011002e1da404f8e73004a01bc3678a930e3a1cec513834d00a210d47e28445088647fc584805b0d7a052c4fc8753038e241c5b385350a72173405c818a80a3002c02780510022005c3b48a93144e0d3404f8e73004a1c5c0378a890152004400b8769014a289a054c6cf07d61c7c38387390e9e243457f86b9089610cc6a586eb035a0e6a052c00b0022005c3b48a93069a1d4c00880170ed239cc012871715121c1c39c890d15fe481435c40518016027c0098011002e1da473980250e2e2a2454987070e72235c052404f8016004400b8769013e004c73980250e2e01bc5448a930e0e258c39e83a100a202a446b842d0d5629ac0fb8753041a241c5088be5041e013a054c00b0022005c3b480a900de027c0128e730e2e2a2454987070e72419c24984330e9a112c5b040a9813e0044037844320cd02969028d14813f0044739802500de1b3c1f58309013e0e6405280a904f21e5c20181b88153002c00880170ed229ac0378e73004a1b3c1f5809f1b2a024c18483990e2e2a24549818d0e0e258c0288b5f014f1ce435d86b91b1e089c23c40a5802201bc73980250d9e0fac04f8d9501f233ec058409f802201bc73980250d9e055400580111ce6009438e806f002e1da436783eb19ca3f146a683a115261aac0fb820902b901d6184828e80a3002c0288a9280e3002c3a68a9280a30d341da8a26809f0c4c513404b82f61bba012c01100de1bbc1428e7300961934012404b802239cc550806e804b002c00880170ed229ac549806f1ce61bbc01286ed00ba2e645138285069a0f8c30784dd15a60e1c7e28751120a30ac68489f900960e2435586a5120609646a2404b91520e845528d64808742bc87740278f4e201a012c011132201ba008c01522e20044013815b050e1bbc008801522e2009c0ad830902b2054c0128ce50b8249fc7d5805b001236844cc4027802200946cc4011802a0044013804e802300548b88309009600444058529059e009c0214011802a009c025801522e2419c24a8b130021012e00a91710612012c24d86eb0eb20e7a025c01522e2012c2e58ce50a51012e00a9171061247fc2728af30a5218fc2e68fe120a60b5c1cf82850c860ef405b8027009500962dc86ed002a45c4028815b0b72056462b801522e201440ad85b902a6138c01240518b72005467291708087010c00a917100a2056c2dc8b1280a300548b889910021010e00a91710086) (q (ReplayFast.packedGroup 6 0x48433544678ffe0dbc07b824a83df1fac38a88728187173c13285350c3e3f1c6518ee703de030a22ac2bf0b1d10be52c876d03290ece31083b28857295c501915123aa2f3a198c7170a3e439c37780391fa610bc8d0842b1d0907be2ef81ee8197427c06540978a0e2d9c04b42a9932a0344198409790e214dc04b8f0683131dfc3c081890dde1bb41548b1b00b507960f2893a88a72f444a542fd887610dc17e82c4889f141c2ed90888883056416b831488730a3c167857284a30b7c12844338e8e137a215c995153623d2128c2510e6d106e1438074818b176c062441981aa1a921dfc29b077d010e136871700de2bd44c88042806f1b546578237006d09f617883a504f90e265bd8a3480df1c5c377851f00de3a1436a8388882f19fc54e440d83ee3262205c0d511f508b636a822c85e702ec075811480530bcc014407d8f0e41cc223807c88070ffc33682c907650ffe2ea8f54862705c418943fb8ae61194901407d85de01f21fbc4130b8e0afc13043f58eaa24146158a4f14da0fce22886291add0c7e41f8eb080f7004c18f807b09ba23f21f8c61f14d90c166848a6c84ab0c1412a406f8a3e1c5c03743ef834240d21edccaf0732111c6af91448133026406643b38c460dba1cac2c106310d2e07c834b112603ea1a4c15d03322a0219bc99520f201ca17ac2ad0de501de107861500ed0ac60258ab883370ed40d98fcd0eb200240ac8bd482a722745b388a11856232c205413f84fe47fc3ac82f512e9005600a868a827b178c2ef83b30616219a092c5df096614f200ac01520be054c00a87a116222bb45be8b1b004f12fc33d818e802b1a2c09e815302ba0d2c0da8347033604941f182b104da005401381d50f4e183c208840d04b2419c33e86aa804f09b415880b107c606140ae815702f6174c67b81310c9a3dbc3cd90a50d9e13fc0e580fd027e052c02d802703ae124c926815483af061437984c1072a0c6c1a44027896e110c6728154802b02c40c2815d02ae075c09880150d9e072c01382bb82f6174c67b402784da0f8c3d3860f081a419c33e86a4802b09b41f186ed08fe009c00a426d850a0fca0ebc1d70407193413c8f5883af0f8c78c81851ede1e6c85286cf09fe072c07e813f0296016c46f86f319ca0e540aa831b08860d24260419b8d1604f41f18153036a08bc36a818f0e2e147c87a864d00dd04f6345815302ba004409e81a90e06066a0d4c15d01f606ac1d3818503522d6c0c0817a8337054c13681b50daa08bc0cd83d502f5066e0a980fb0356001c465818502ae0d2c08481b50ba6328c09881d70406141c0cd41d7846e1ac20cdc5d309f2245c42e891d1092228407d81ab000e232c1d381791b6a393c0eb866f0336171a136c4cd036904f60a9815d01f606ac00388db0d160614008815702f202c40c787010e061bdc09e82bb0e0e1bbc13683ef1be10aee0d5800711b60e9c1778d8f07de37c48378b6305760cdc1ed88371dd60dba1f7c1ab074e061441e892316b60f460c8817a8287363c0a1869906fd050e6c786bb0d72089c210413d828604f40a282c905a208e46c7837f0d32113c35c42b185d20edc13f82b0802f07541e88759002e0edc970401783aa07b41f782ad20ce005c02d43efa45a3394004829b05ae0c621e8c2c123fe33941e8434d82b206e20d9c71907dd062e80881b282a70d34067c09f1451005e0a9880b03160a6c06782b7002d08be391822e87df0b0437643eb80b6054c18a43d183da0a6c169c2c104ab0b4c18c40dd8fa2037412a43b9876e0ee43e843c5855a0c621abc2eb20950726186835703910d2e17280fb069603e21e1c1eb146d0f060198b7e81c70ddc07143bf82b60c5217ec2fd05fd004e009846511ae10ca0f6c2cb059a016a0d7c69d035d06de30e8314835f1a7c127418f831e009447f815c831f067c012815d1ee605cc0f686f90df600940ae819f030a063c0bd811d0b9e055c0588185023a141c0b987090d2e1db45768b2f077603ec0d781b7160a227446d844f0a6e363c1274015830a05ec09880150e363f220f6c19f004a05740f683bd8daa1a943d083c083db0ef40cf802502ba3dcc0c28b1115da040c5be84bf0d5609040f683230e910ef60cf8025165e05721cfc21f123d0e76662815687331b5458e439386060e4a0d6c28f0e91038e37d80e2831f0bbc07d818f035a0f440d441ad835a0bbc1cc80fa831f0bbc07d81ad031e0e665fd81a8831f0bbc07d818f165e067a0c7c349031d0e4e16d805a87231e043bf82db16f90e3e2f1865887170c641f78016871300e47e9432188b621fc441838304460c821b8c4f9181e167c337436b8bb2141c26a427b8a1a1e8a04fc0fb013e1d3210ac87f01e60e0a07fc5630fed027e07f8a2704f6287c4838bad030a1c04008809f0ef60a8c48788d112760dac31182150712171c1b8438981fe289c0088907175a09ec50f8185013e1dec48788d10711085607f8a270022241c5d6827b143e03ec0c2809f0ef6243c4688353042a0e260b683718cde13e450b421584f6287c0c2836b0c46243c46880ff013e09945138907175a1c04008877b0546341c4828abf127614c4164856306de375410a8227043628844fe871721b50dae0c2827b01fe287c07d8a270b2e285a13dc37101f60dac172827a86d734041f2860f03aa) (ReplayFast.packedGroup 6 0x295452c8a5719a211ac5b98265064100ce48788d1120a2afc4838871002a00cc132866b03761044207836907420eec0d289e108d624042458c49082500ce53d803314f901f60068f7311fe3fdc081810501a6025c1f3801500fa1d4204bc185001225a411984e10646457203ec00d030a027c7b988ff1622173408181f1020a187403e8097121e234433384f70cd609940f28cd1120a30ac4838b670f42040408486af0f2a0e044b4818d021a113c06185c70df6299a086ca5114b2157c6ee876d079e23b410a845c812f2414615890712a63ca453e8a6314aa0bbc1e788ed1616124404b4101802a18740808cd10ea22414615803a81a70ef4006407d8f421c5c0c4405f95aa4aec32689d48077017c4f4400d8076284c3a6890d15fe0034069807d15164634548825d01aa074a03ec0d300fa23fc3a6890714be00341e58a83021a293c08981f10f0e17341c982110649044e1e5811f0c3a369a086c0d30076284c1a8807d11fe1d344828c2b120e2d9c52f800d1506259c4fd816f14da07c40a68cb5071e189452780e38e9a2434628882f09f200f48968129086a2a9412640d3807601f447f8a5f001a2a0c28385cf1a1610d420c83cb1506297c509819901721d3448788d10b9e09942838351120a30ac55f890d18a234944838b6712ce1abc0618a6d03a2306c5278a3d09f2175c66282f70cde1874311816b01a604241fb40d3949e27ec093803d084d00ee03e8a5f001a0f2c47f8a8312ce08ec3f690e7220a30dc1ae8995149e2a2c05c8a3d082a1d340cc890d120a243c6928c5115fe234401d8a911392278434b87131b1e0bfc18f407d87a6003647f807d01a60034071915b1522284c00a8a290e9e24341ab8a5f121e23444828abf18a234944838be516ce0eec08482ef1506259c52784f9098e1bec3c385cd198a19bc090810d086a10ec35585c703ee03245fe410d88ea14f426780c90825038e03e8a91002a28a447f8a8312ce08ec0718a5f0ea2241c4868b671a4a2bfc0868a8b13921c4c6c78a4f09f23e5c37c8eb104c220fc2b4846922c5043636a8a29001a0e6435383930819038e069800d00fa0d5c121858107b6065a006c0d3021201f45488a29002a23fc54189670ee60434071915b0e9e0034482890f14da0fc461588d10a1a1b1c52786fb0df2303c75f85c6821b1db41778a8312ce297c28390850b9e1d440608907120a243c5b388ed079e21cc55f8c2b11a20e0c0b2826508d9038e03e8a9114520bbc00a88ff1506259c527874d120e2434482890f15fe2afc46883db15162724019871316e6363c1b8851502421082069c07d1522005451488ff1506259c3b989fb18a6241c4878b6717ca2f6c06980e31426079c8ad8a4f09f200f489686fb06ae297c3b78861087604f408d841d18a9038e47f8a83145227ec629890d15fe241c5f28b6700fa259c11d80e314be1dbc063886103ee0a7c8728a8b1392363c09281fd103e2094234916305b1038e11d80d311fe2a0c51489fb18a6243457f8d25120e2f9403e8a91002a259c1758a4f09f20f6c54589c90e263e5c13086f90ad2412c6318a3c81a723fc5418a2913f6314c4828c2b121a2bfc4838b6700fa2a446848f3314da297c28c80d31426456c8c68a8b0e920c24029807b888a01ea069c8ff150628a4629890705de01f454888ed121e23444868aff12ce293c27c83ff01a62a2c4e480331b1e145407140d391fe2a0c03e8a2918a6241c5b38f3314be293c27c823b120a0bbc54888ed0eda243c4688abf121a31445f2801512ce1abc36a8caf18861a9c61e8435012607dc23e8bfd022204341b8824b06820f3c2b3407d802a23fc089915b0e9e097482589070b9a2d9c03e8a5f0a0e14d421a86ab1d9e240c25c88e9069e1d64437407d91fe005451481130e9e243c468890518562afc4868d2522b6097403e81090dba0bbc54180d305b5044e03e81091452005447f8a8302260da452f8751121a243c62888d102ce00ee1c8825d11fe044c5418a4f1c1213e436a803b04c61e1c2e68393060633148b2861d2342301c556842d038e488c83141678ea2243c4688905157e243457f890716ce0bbc4b3844f0a0e42142e78535018209942358435195e2a2c52784f9086e33dc33784830446104a03ec015145223fc54189fb18a6241c4828b6717ca30ac1208a5f072a044c684915b02ce150c1dd807d1abe183413f91ff11d21d6418e817f154635ec1558408866b03a415e42db94da143436383f112ce293c1fa84f91f923afc6078e2508aa09842e3411f851e0d7c1e58749137a10cc2bd811f0f0e0cd4108839284bb412c1c982db086100ee01d825d196e11f21cac2eb02261e1c5be8447055a3b3a17ac3591d89098e5be83cd08020bd41568889193a098a120c0c70ede21841d0839480f7090403d416f851e06b44de812702dd10c609f82c123fd0e563c381f70b9a10c2089c3db02250c560fb8bfc82b30e5418a81590011126e33281c68933471c057914d0aed125e1478319062a2154900449594ca14345b440a385ee141c0a280eb017a028a248c2f70a0e241c4878b670a1e0f3c22780e301e61fa2247c50710a10a46109857d0a320a42245ca570a8a296204bcb67012e2b8c2fa44858d36120e1c18466814f0bbc7e3816520c2115c2b78295014d11b6233846b8c46)))) (q (q (ReplayFast.packedGroup 6 0x120a046c3d904820ff407e85d109d6023207ec2410da1029e06a8e0e8043017c0da8091030a027c010895314f62824817874f0e0207ec17787f702d2241c486890501a60d3c692882f15fe2afc16c804d068221b4441819d052a0f7402086c100d2368c743845b00eb11cc39b40218212017c048809f030a06d42e980a712ae282c177874f02d2034c482890f063e1c040fd8a35157e234437b83a1150a0034532846b0b8e3112006c26d07c63534326879b214a1b3c0e580fd00ea06e46a5885509fe2ffc006814b0041029e02f81090122027c0c285d3036a1d3c18f8701121a24144878703075e0e9c6928aff157e30ac46880a703ca0b6402682c910da220c059841104ca2814177821f0fee11ac04d83dd1b463e5a053c05f036a1d3c48788d1120a2afc4868aff120e21c40848091013e06142e9831f075e1c0c37b87010ab20794132804d05a20b2444b80b305de363c1a7846b09ea120c04ec48906de081c04e82bc80bf042400a8091030a027c02f8241032a06643a782ef120e2434482890f069e2d9c57f8abf1856234413e837307c60b843ec85070b9e394c121826508d6029c24242e1830a0b840b78fc902fd0b8628c858100a6105c0bf85cd17ce18742ba85730f3603f422586cf062509f60ca81990e9e243c4688905157e241c5f2818505de0d3c1208109079e04f42ac827d034a141c2e78e5304860994235848484fb06541778241030a08ec08485190b0205fc1ab82e117ce0994337846b0c3a09f42ba833508250b862c082ef0b9a3a942e885fd082e02e40ec8e9f17fa0e8c170405f8122027c0c2801507e20c544a98a7b0e9e1c041778907121a2414069834f17ca2bfc615870305a210643ec823500be298a20cc5d91ca6040a11ac5810a3208d220bc6030bf90c561f883730122027c0c28015047604242e981e50ea2241c4868905121e2eb46288aff157e30ac46883bb04de09d437b82650e02013418582d105920b1443d8883112e203c3ea803f081a1f6418a837d1482104630f89c11f6910363a8890710e22d9c283908509e214d414f82af09110c562ac82650a5a0df452380b3044f026c177846b044e0c9a11ac235122602e418a8aa28803174c25a86210766104c71d82c887e3024404f8185002a04241e783f103d628ca1f8c5591962027c0c280150ba607943a88907120a243c5d68871000e2afc46883bb04de1bdc51a846b04ca1c041a7804d0592225c1b7846709120af428a809d040d0f3e1e78195033205bc30f827b02fd0f3e1e7874c87cf0a3435f43db8ba629521e9c2e7145a279c28387b4879f241c482800718560e261c48a32879b17643da43cb83ee0e021b0c3610ea50e7e177839e878329245ee89f4872b0b1c2be82cf092d0c761ca831d0b050bf62e983bc8023004456d41ef802207ba0ebc01105f9054e0088152801b00340eb43bd8022302a1a4c00d069106a600681a887770044445436780220d9a1b5c01106d50d5600683548733003484c404f8022013a0c1c0110305002e006800a820f0044083439580220f3a157c011055d0e4e006920481230034048401b8022006a0dec01103790e460088652871f00443234387801a278a1c2c011176108fe008823e870300444be426b801a09aa1abc00d167d0d3e00887ea864700447ba431f80222eca18ec0110a1d0c4e0069168861300348fd4269801a09a2181c01112a10bfe00692e285d700442dd4071801a01c2173c00d1f450b6e0088b048557003486c42a18022151214fc0111a0909fe008906084c700447ff425d80222aba126c0111021090e0088872848300344b14233802216a210ac0110b49081e00885ac83cf00442d741d3801a2a3a0aec00d02b9070e0068a26836700344fc41a5801a29720ccc00d151106560068a808313003454b417f801a29320b7c00d14d5059e00885aa82b300441c2414d801a284209ec00d147504a657a85b70ddd047e163812902b20adc1568285023d04a614482c7063104961508b8a823f0c247ea411b85de0c4c5fe410d858e0a2408641138ae225741849011001215d467d82872215043622081058366081a081c0110a0e07ba080cf97013503de2e3866e819300441d785eb01922542069c011075e3a845d940bf802202fa009c2b70025004600680108067158c5774027826214340bd8e1102390036006819f16222bb45be83bb0972009a006c00d165e00ca04bd027085501f620b8a6680670034019807d0f4203542404033801a2c4447f83871ee600cc0f8801500fa173404f81850ea2241c4868905121e2d9c5f28aff157e30ac468809701a603dc30f8a670782299207bc66709ee334413281011e66113c29a8ae30cd611ac20981c3057a204c40a87fd10ee19d407b41018fb2278424540d3802a3dcc04f87a10f02417c26c83a11962360204bc95314f63ca453182ef0fd6017e2d08a44806700343d0805f0ab223fc00a807d162217347b9809f030a1d444838905121e00cc5f28abf11a23d943cb87931ede0f5c4ec8cb113c22d4c261809701a61cfc283842e81a72d9c439848b1e6614d457182af08d60cf40f18482812f29ec53e8697032900ce00687a111fe2c4432683e507020b9c159861d00be156400a807d0b9a3dcc04f8185120e2434482890f17ca2bfc55f88d124aa00cc28385150a26) (q (ReplayFast.packedGroup 6 0x8f40be82dd014e0912034c9570c8a0c2c435880f05a2282c177850d017e01a41ee8c69067a03cc10b814701ae079a05fc9570592282c177823d023e05f416e82bd016b1b9c12280f30039026e38380b4813300a4010803f15160f8c3d3808f00ea08ec1778a650a1a255c3a7870104ba034c4828abf18561c0c1648095074207a44f98b6901e2362c7c382bd053102560238b8a811f00a43594067856e380a014c075007e0dcc010874f120e24344828bad17ca21c457f8abf0e0602fc38083bb18b60b1416880fd11220504286910f005207bc150824300ce129c0008c5b05a200a418587fb05b22094164886903fa026c0478317012a02620a0c74f120e2eb4381870107762f9462d82d1121a2bfc1778d8f09ea0a840a0409981320af41ee40fd817e008403a870902821d3c4838bad07761c0438182c90e0e00fc01080fd0f4e02d20a0ca6d0322299a08fc36f05ba0942033c50d00ce18ac0a0848903cd03f611c862b04f6293a05fc74f120a2afc03a803f06e6061405f8a1314da259c24682ef008203d414a87f6817f06143a789070e0624146158abf121a2bfc5f28075007e008411d8a6d12ce08fc07e8a5f0e0202fc34c809a81fb0614536837305120b1c0298655149e348c4fd928b0676068414a409b85b20b44412802904fe1a6c12781fd062d01d60108075007e058c5454075804200fc0b1811f0ab20dcc3a78701120e24344828bad1a4a20bc57f8abf0e060eec07e8a13091a259c10f82c905de0cf4434887f033a0f7414a80691b463a1c3608075013503f63a78907175a0eec3818905157e243457f8be50e02058c11d896705a20bbc1a780fd13f6052c20c8a5e8297161428c83b9029503f617780fc82c70f8c78c414b8afa1464296823b0212075409f81dd07ae259c16c830b05de20943fd833d013208940fe8bfc827f15f428c81d506d24b8406e411f830a047c5454125876e04fc6a683be823f0084167828f007e06141b9865d0e9e241c4868905121e2eb45f28aff157e2f6c381814b12ce284c2468125043e0bbc3fb823f01d206741eb8295023e332410c86c114be1a64225870100d615e416288150b0a0ddc23882f313f5052e3a78907175a1c0c4828abf121a2bfc5f28021007e061411d896705de08fc0928017072a27ec52f88610e0201ac16c808d0a3904960c286608237141c1e6406b8e061c0417582c8807f033c08d806b007e1d3c483890d120a32c45f2800715fe30ac1a78b53145e1684515411b80421d3c4838007147a008c37b83c280d706143a78907000e28f201fc1eb1469005e1b480168043008401f81c3032a06640d9874d06b2241c4828b6717ca2afc035814d073e06240c28f33034a150c205813d1c1a0bbc3a6890704820d644828abf043e413407680eb031206141a787f7121e23444868aff17ca318c1ec814b07fa13ac2e885630cde0e0c0858e7a80d700fc0e182ef033200843a6890f11a22f6c4828c2b157e243457f8d25120e2f945b381b3032a02440c28f331a120d3c0d2816f00d6046c09e83e3024a098427c817e824b0e1c1018d9282370e8c092406b82de061411d83590332090403583f907fe070408d86230c4213e417982a506420f9a035c18504760bbc1ac8199048202740b18d8f011e13ac16f8da300d5023e16c82d1104a023a0b1c185033209043838387057e08e41fe82c90ba24b242b5414b86b2318c178824108460b4411c821909ea0a84368409d8c4606fc607817e807f0084172803f013a287c4a98a7b141240bc4f8874f05de05a40fd87f7121a24140698aff157e0d0407680eb052a33246c786990bdd0276067803f00420b9404881850ba6027450589f3049205a448389050dee0c7c51a8b6718562a141d083e31e6634246a68a5714ca235c205409d804202440c285d305ca1d3c380831f120e2434482890f0e061bdc1d7887115fe2afc46881e504ca013416882c9112e02cc1778d8f069e11ac27a809d06fd00fe01082e5047602440c2809f007e254c53d89f10e9e1c041778907121a24141a780d317ca2bfc55f870301fb0b6416882c9104a0234047c1fd011e0dfa046c2251b1e0d040768238807f024404f81850476008417285d3007e07943a88907121a24144878bad17ca21c40038aff1856234414087030dee099438082d9009a0c2c16882c9104a225c407805f14ca02cc1778d8f069e13d40fe8489053e0c5a01fc091030a174c04f802105ca00fc3a88907121a241448782ef0e061bdc3808bad1a4a2afc468828104ca11ac22a823d1b463e5c523403f83ca156404881850ba6027c11d802105ca1d3c380831f120e2434482890f0e061bdc1d783a717ca34946288aff157e234413282c9058a0b6402687d3108221fc05988091122209443d840d044e13e47cb8eb106fa19bc15a8223007e1aec0fe81112031017e1de8fb502c63112028c28f0789008602f80210482070c0cc814d03921d3c4838905157e30ac177821f0fee0d040ce8091030a01440b7850d16760ce412140518042070c177805f039206643a78907012206141a7814d121a2bfc8c681d3120a2afc10f83410fee067448788d117ca065412081090ab202341b9800d052a0e846c78e9f012a014477c408d8ab206140ce81c305de0904084813d1c1a02342ea811b074a09940fc8e9f012a) (ReplayFast.packedGroup 6 0x203c02f8a5f0bb23e647cd86f717020a7c18782af091218a4139405f92ce005c509874f120e2eb438180190e020eec185880f05a21fe4164890518562afc486882f10e205a401b8a6d0a1a042429683f505de090c322836f057a368c10d80f3048a051c00e80cd084a3a7c3bc8206803328a400581d5002e008401b865d12ce29b4509874f02d2241c4868905147a2d9c5d68be5105e2afc61582ef047e293c02f81f114be0064727806b0cf20dbc46082bd1b46086c31680b480bf05a402a8a3c803300dc53681f10e9e2414615800b0042130c7e8875901d2198408282d70699005e5148017004200dc00589fb12ce29b43a88907120a243c5b38be5000e2afc6158bdb0e0628f46918a4f05de03c4415824b00320154077870107ea0d0a00cca6d03e2297c72783ef1fa2006417a4055821a198200bca29004200dc005823b12ce29b4177874d01a6241c4828871000e2afc6158703147a005c286870107ea0e3c04a82c9009a0b1444b88090c8a0dbc15e80f30dee051c3bc8ee5040d005e5b38a4f14da259c02a801703e21f645488e4f0cf20c7202ac6d5046e0b1c1168654806f0054514803700aa002c32e89fb12ce293c08d82ef14be1d3c38080d30afa14644838905121e001c55f8bdb0e0628f4164881508e201d4509803d00bd01d60058055006e27ec08d8a5f0afa008428c874f120e001c51e82130daa044c330405f966a046405c80e91c7215d40999010806f28a4010800b00aa00dc3a8890f17b6241455f890717ca2eb40f282cf051e1974003870313f6293c52f8a3d018e1dbc43082ef047e01ac38083a1102a0b442388053104604540fe80e903b2076c2bd833d08ca0f5c0ad80a480ab28a4010800b00be259c177874f0e02034c4838871000e1c0c51e804d0616225c407805514be141c2ec8d0b0dee1654157829f0c1609ca02ac21300aa1d64047405f9452002c010874f120e001c02f8a3c80ab16140ea82130a3203741dc80450eb2062c02a827700f20e6c007815f1f7e04b202fc2cf051e16141fd4053818e0b547364037859e0b1c1488e38801700dc0e18195002a0bbc0488185001605bc3a8861f0a1a2434482890f1a4a2afc61588d11ade3424363817f06ae303c75f845100ca104a005c091030a008400a803703860bbc0ca82410d5e156402981b30016241c4868905121e2d9c6928c51157e2344799809d02fe0d5c1ff806500be0534155803d00d201be275870480d30df443a887b064e1344026405f85de06145b38f3302fe019404e8be50ab20904357823b045e193402f8621068a209c440845f00d2043c088904d17fa076c11440698c420bbc032866f06e21744191840304c21b7c22a405f85de05fc032818507fe389402f8c0e80cb0afc7b1405f847605fc120805f09860bfc87a81d30e160984386405f868a0dbc43c82c906fa0984087870715f64132029c091030a00dc0e182ef004200540ca8241021205fc3a68357120e2434482890f16ce349455f88d100a606942e785d7089e0994337846b07ed014e0bf874d121a3144483818505de090429685190b020124159822f07ca0534029861d076643d430c887703a6112c4768e2a80a71d3448788d1120a2afc4838be502120bbc7128cd1181e17342ea81210bfa099c05c8ac2806f0084048809f002a079401b805f00dd00de048809f002a01d40108751120e001c0c28053146627c408d803714a9014e00a80750042024404f8751121e23444838007175a2d9c0c2805307a60f8c78f80650dee3ccc52c87170251014e0c285d30a3200dc84684ef0e2e0b8c37787490c3a07cc05790f50dc615ea01bc519030a244c0298043006e01ea02fc751120e2eb438181850776243c46889051856001c43885d30dee1c0403482c51012017a03ac091013e00840848015013201d4037c6f700de29f204cc021002a0424048809f030a07943a8890716ce2eb45f28871000e0eec381806514660bbc11a870114aa0b147cc850704c61764404829f035e11fc28f8a7c80cb00543a88907175a027c38181850776243c4688905157e001c0f280210ba61bdc38082c901320acc032864d0b8e19bc27c8e1d029e28aa04cc5d304ca0dbc1d9866b1382064a03ac1850ea2241c5d683bb121e23444828c2b000e174c13786f700d2187c7da87c9138101a65338043145d010610f8907120a01041218abf0e1e0dd41a04029871e0db43a94021805206640e1806903660d643a7890518562afc4868aff00ea0dcc010816f0132061428680ef05de0c24126829501e21ad46b8402180ea00a40108163031101d60148199038601a40d983590e9e24146158abf027a0bc404c818500ea05bc286824d04d203c48b54075830a00a40cc81c300d206cc1ac874f121a2bfc010863b0046074c18982a10896140c28385730afa0692034c0290332070c120802100d202640c2816305de005403a816e813300a40c4408f8b0a14641dc813e80d300a40cc81c3048204f4178806902de06240c2801500eb1d3c0bf8907121a24141a78aff18561682034c02103aa00a42c281890f4e18ec14b84bc80530054014403f89da08cc0a283768053033c01f83730042197403a802914ca023c2868a8b0f4e0bbc04c874f1416241c486890503f621c41218d25105e2afc615870101a6026c32280690c52))) (q (q (ReplayFast.packedGroup 6 0x11ea03dc005220a083c1ae8aa3066d01e62b1825680c7018c0ca813d021200fc0c28079034a01c42e78349121a24144878d25157e234413282f702fe11ac1ab866f00ca05ac2094079800a018c0cc824106c600540a6816f06c205fa033ce5f0d4a12dc013406380c6042401f818501aa1d3c483890d120a243c5b38bad18a22afc46880670e021c0c035807714aa1764283901e80ef174c496826500662f8c27c859700eb19bc31185c68067291c4a18a0105ee0b24019406b927e28b4380800a80cf00143a789051856241c5d6806301aa0d7c01f8185002a0e2417b806714f6254c522802914c5019e0028c4116b60e84621817480c70014084820f06c61aac21a803f030a1d3c4838b67009a018c52a85d9204d018e002803f030a1d3c483820f175a017c48788d1120a2afc4868d250ba62d6c49683a107521fb488282ed017242144a38d3908d60194200405f947e482c283832480ab01941d94053834a1d4c2838730809f0bdc6ea833f01da0a32026c2e7182e28b2021c0070ea6243c5ed8933120e2eb451b8a3313ce28ac4ff86fd16b600f40838530808328bc515850d009d00fe0c48a8b12ce28f4021874f120e1c045d688710e06198436e804114be17642838379001a224416882f7069e0974081869b028a00fc3058cda80832a2c3a7809112ce006c50982f7003229b428680408033001428c857d0f3e0062021ca3d12ce2a2c3a78907121a24145d68aff157e30ac38182f70086297c006870106f20b240268a6d0cf2014611c84ac809b28f4545874f120e2eb40218a5f001a259c381870105920bdc4868aff149e0134509855d01fd013604882cf009a0b2c0288660809b0014048908723ba1fb44ca804d056e1982026c2cf051e0e2c0e382cd01ca31fc7ad4043800a024414482c7237a0e5402181968093114c4a34047856e265200bc005088e1114351801680870014163828912920b4c2a0846f00cd00d602c82ad1cbd009e8d08063089100761e08a0c803701dc002401981aa1f1200bc99500e6469200ac00506be1604043400d8bd60eac13a400b800e3e6c1d88f98800f0c34002c015001605740298005000e06040124007801605740128053000a1c5c0c2800b02ba05ec2e9800d023a001c0a7861d06d6232c1ce400780a60614005800d023a141c002815d02f6174c07d8179035606a41788007074e37845588017123a214c45588cb0032077c06088a102ca055c132846b0a6a10dc241400d80a60014021800b02f600140ab84f900a606140ae85d301f606ac1788007002e214c46580b9194604c4171800d01f23314337861d02163d3c87a400d863614640c2858112d617f40248447045e0f946a98355006a01140e78e68800b002c0ae80250016014c006800480231e9c17480ad25021b3c769400d83220572002c00b0162014c0c280fb02f205740bd85d300aa047400e8373031e003409881b119ee00145758152800b06c4098811d0a0e05740bd85d302f23ecc013916315c61c04381804d10f610f40028ee70e36006a006c0530ab200741f181850016015408e850702ba05ec2e980b101f605e40068187002203e462a889d11462d9c4508b271a4a232c48e826500d621fc059826d0c9a1e6c367818d06de0b7410e81008023002c02983e3030a05740bd85d301f60bbc036807511ae244c02f8748801b014c0c2800b00aa0474283815d02f6174c05880fb04760bbc00680f90696004400c8c550d360eb444e8b67054a07f455f88cb01d6207c235826504960c9a006c00b02ba015408e80fb003a014c17780c9047606140bd85d3001a0e843808381008e0d9a02fc00d04da419c3e78fec803b014c0c2800b00aa0474283815d02f6174c05880fb03560bc455880171bc20324060869900be061c380801c80bf002c0bc80b10d361a641f488250476082a02ac00b00a606140ae817b0ba602c402a805f026233dc0ab40759a9a0c1c1d083ca80bf002c0ae8025001603ec029851908161464489844508c2105417783e30a5a06140ae817b0ba605e40ab84f902521b3c13c87010e062a8c35281f704b2096c1c083a1075e102402681bb034e21ec337857b087e23342258b3080ab014c0c2800b02ba05ec05880fb0356001c455805502623f240ab405580160574029818502f6174c0d1891d109203ec0d580170172001c42980b10dee05cc02f858112d617f402a844706aa061c0229247043e03a403f405f82f6055c27c82f102ba001c42988ef00ca236c46588870ba6005c1d3817901f23c44132866f08d60444085834508f601fc35b814280ab0b8c28c874906d216044b5812f0932111c36781f3006a215437a40538016067a01bc81308e10086167802100b247fc15b82c10eb20492010c28f059e07b402883ea8033031c2f08275060624743a188a115f9005e17883a70605002e010801707aa002a00bc189002a002c32e8017003228a44fd896714261d44483890f175a2f6c01b8a5f00d60e4440a8053149d00de514803714da00644fd8751120e2eb4381890f17b62414615890d18a220bc00b8a1302d228f44b3802100161974527870100aa0fd41dd80ef059220541b781c505ba2cd44d280bb06220074226838e803328a400c8017006e259c5368a130a1a1d3c0b489070e022d9c5d688710e060eec026830b112e) (ReplayFast.packedGroup 6 0x90435783d5002a06541ab81b300ca0ffc01e809d00de01a2001c1890003018400b80290e9e241c0008181000a001c0c28871175a2d9c38090d721ce0bdc231827505460eac37b8a4912b6283452c84ed05a2141c7cc832511221fe41218d0b000607dc21b80128003005c3a7890716ce2eb40008a5f1f360a8c03586f7000a001c01490e70e9e241c5d6800d0bb23e6c1518b670a0e020448288710e0213b444882d11426293c3fc8d0b1f320c9421b81d7000607dc009c04506fd000633080290e9e241c5b38061002e1b743808703006a1de400983ab005e01240028007002e00a4873874f120e1abc16887f91426293c52f81f105ee342c2ca8243064a10dc3f981f7000201160f180ca805f001414782cf035a26f401789950af60adc24d402f800a0a3c4de85850871004e00287790e9e241c5b38017005224fc516802f00aa06b421a8013132900d6002802921ce1d3c4828abf121e2f6c4838bad16ce0114030865d002e097c2e68047009228f45098a4f14be29b400682f70cf20c2c40b81c5006a11dc4fd4035800a011c5368a5f06be075401a900502560a6c0749109036e3bf201ac0050172036c1c684351536424401a805a808f001414782cf035a011c18c4061800a005c0148751120e24144878b67175a2afc5ed88d10122061402982750546439c03583ab0086452c38082f708d6018440286f704ca292450680e314b1018637b895b1c3a03da021c3310009005e00b802907aa001400b802921ce1d4c3308005007e00ec2228447132a010c78a867709d1010e0028447088a265421a890d105e00fc02191a503ee284c52789fb225a1cd44d24043800a111c8438445132a03842a6807300b60824102832d080e101426b403b800a2a6c35286ab0d06424478a85570aa201cc34883290656124c01d403f800a0d7c2c5808680771a147874017800a0244030802921ce1d3c48788d117b6241455f8907175a00e48a585d316b60e841518701002e082454d82a70272151c2a6893300860eac17b82c903c218741d9861f057a2d541cc4017800a00a4873809100721c043a78907175a01848a58b5b054601dc48788d117b6241455f885f01b2005c35581f70076155403189330086052401f8005132a174c17b83ab05460b240f086210766158c15e8dd501d20ae405b813702b1018e2e9801507321bdc073403b800a00a403b80170d5607dc06c90e70e9e241c5d68061012200e48a58b5b0546174c48788d117b624146158abf01be1a4403989330086129401f8399194600ea01fc5d305ee11ac1d582c9082a19c4232847f007e18741d983350af500fe17b83ab0ba621c40b38063042a060c1bd873f04421fc201cc51f0e2e1bbc01f80391d0a3f4a03bc0050d4e310c10485410009018e1fe866680c30614048402f800e28b40178a2e80ab001c3a7890716ce0c7c1d8853c80a717641ed403f800a14644a486ef0a8200e48614033a1ce0012016c00521ce00a60168029006605bc01f813d03660614286819901e20bdc027c753120e24140308242806700b409e8033007e06640c2802303a6013c17b8052805300fc019802d033204f4120818500be05fc014816e805b00cc01f8191007e00b402a818521ae1d3c380890716ce2eb43818ced0bb2141c040800d0dee0b444fa8a8505ee028c0f74061957e30ac0304055800a00fc01987a7005a06141af81d50e9e241c5b38bad00aa017c02481f100c617642ca8f9b01720e848828b8880c7295c51f802914a1017e0ea87a70c761614041916d097901563a78907175a2d9c016803f030a0106381806a80530bdc014402d806600fc0c2802d0e9e241c482890f175a2afc6158bdb0e020104381804f126601544f98a65092a0bdc07780f10c520af411e83270bba13b202ac005005a1d3c4878bdb009e24cc4838703030a1c044828abf121a2bfc17b834f00aa006c06a87c502c20f2407082c505920a9c0468c4301260dda02ac9e9005227b2027c005005a1e9c31d857d172a181c28c884d053a048c79f8211078e0cca020c03f00661d3c4828abf185600b40c28a3513ce013c0208a2f23c21cfc050404f800a00b43d3857d172a008c426829d01163cfc378402d800a162c06f835f03aa00b409a8151008900ce01f8063006604f40d981990eaa243c4688905157e241c0ca8241030a01540d285070b9e0d2413280bd05ee0d3c0f7846b009e0f641a2405583321d544828c2b032a06140bf8fc900fd00ce031803f030a1d3c4838905121e2d9c5ed893300f600cc53d8a3313e2291452a87030bb2141c5ae8d0b03ae1a6c2d14033800a1d3c4838bad007e061403d8063024e243c5ed893311a2241455f890d18a22d9c2e98b5b054601ac49686f704ca1c04164805501aa01dc0198c41198a13e4651861d00f2235c2b9844b10aa11d423d8435007a19ec5064055800a1d3c4838bad007e06145b3806300f62d6c151806b125a243c5ed89330ba6241438082c90742234455f890d1a4a083c3f6805f05da331427c805480f7018c3a7890f17b624cc01f818500f629ec5198a4505ee00a403fc543000a006c3a480d51886265203dc00500c61d3c4878bdb126623444828c2b157e241c5d6803f030a174c5ad83a105460994380807b01aa310c4ca87c5063605841c4803b0592328c03c406980d2)) (q (ReplayFast.packedGroup 6 0x2e000819e801300040c74005800205e2001c15d0003002c00681a50006000401480050e920614004802700920f5409b80e5032a01c402a85cf120e05bc43883bc801b000401480050e92150c004800b036603c418d80d9045a05340bf80270e420162005c00d0016000c0008029000a1d24004802700920f8c1ea839701ca016401a8055090e0a2a006c00b0006010c002400b800a0004014800306361d2406c822d00c6009c02c80b90dee0072002c0050012002c0cc82410002000c0138049005e0064072814d0ea601644868aff231a074c02580070e0e08340b7400b800a06640048001000600bc0a680170042074c1c3869716be3322003c8d7007900160008003030a0024013804907c600bc02f800d0032039402c8035000a359c00381630f4e123c3cc87530c3a24344828aff18562c1c03e4007800a0004001800d003200bc0c2800906e6014c21591370e020c7c04b850716ba007c0034005801a0064000802f00060f8c02f8117004e019400287a70dc900163a7890f17b6241c5d68b6700060614380800107c600241b9805312661c0c18f8007000a002c0b681710d9e27ac08a806900c21422006c001005e000c1f1805f022e01240138185001a1e9c0e6840f02ee003c0af80d9008e00d478a8fdf00b500360068009000200bc00180211352012409b81850e9e241c486887115fe01f417e91a680430f8c01380291a9a2d02001c189000600660008009005e26a2006c0010a3200f2001c6610006003400c800913f600043a7890f17b624cc4828c2b157e241c5d6837300de2a0c380802114be3e6c035800680430064536800913f60004078850d23ee00cc5098021149e0f5c789808515e2086c01585be8007000c00640218052009c1cb802d00ba3534019803b0dda11140aa878c8033000401488f5006e0a1c11880510ad90036330874f120a30ac4868aff001200040148967151627ec0068a6d0e9203c4281806d009e15947e880ef0e820be417d845708f20a3438886ba801b000404880210e02259c3a78907175a2d9c1b9802f0032003452f406d853600dc017806c80df2414615830480d7141c06240038006000200ec00913ea299c078801c80d3009c02883e1083501961ef828500bd018e01487170a5d0016158800480c3148c002405f8d0e001202cc2a70009015e044800480ab0744002405184560012026cbe1000901265cc8004808f01cc0024045932a0012020c0ab000900f660d8004806f139c00240359b9a0012003c0070a6100c66208004805f30dc002402d95720012014c3010009009e1da8004802b083c002401386ba0012008c35f00090026002800106020ed41af92a9083e1164197805701a200240c28b9907c6057c34381cb04a500260c4800506be000418083b5065e02e491e80090e9a241c5b38f9914bd0026002835f00020c041da832f083e0344954829b01220754165844104aa1d640188008801b1c0c005400383360012000c001001a26a4006800100520034016818500020d1c008802f0a0e176400187a703aa342c1c2843507422b2c355400380020034008802f006a00b40c285d90a0e080408480030e9a342c2cb84f9070a175c487801f0c461c0c1d588d101ed0046006802d030a000401f8015000600d41a8803714090036002802d030a000400d80110026003428385d9041e32dc6854011803600b40c2803d027a0bdc020805f006600140ea87a7030a0694283820f03320e4c16d81d30d5600448d08027245a183c33e4041800a0694283820f032a01c42e78325120d00f60198005005a006c107803d00be06143a6890716ce2eb40208cb70e9a2414615890d15fe241c24780451f822d9c0248a5714a20bdc1a785a0808b28fc52085d9205100f6002802d030a006c029820f02121d343808703120e243c3558b67175a234421a804d04ea0e841d5910501723e644a38a551a7201d48f640378c3e165a016c02d03fe000201ac351140100be1a88a02805b0014873800103124a7c00d802d0e9a241c486890516ce2eb457f8abf185601245458a3d14da07c452f8a4f037a448472783790e060b2407a8050805b000404883470cc200142c2820f03aa00b402c86ab097612fc22189290d1a0aa48088283015100b60029087005a1d1c3f6402d800a083c84387ed1236265402d824706ca45ec27e83ec80530d440a64017829a0d6c0d9401386a606ca006c35313d5000e1a88a088003000409e8029000600340b78005030a05fc3aa890518560fcc17b890f11a22afc4838b671222143412086af002e069402183230bae2c2c06181d30d3e1a740ca80130f4e06cc1af81d521ce053401684d306de158c16e821b04e20b0a016c2f7030a0e0c0798ddd067e04ec30e83d7052636943cc4017800a0bdc0bf8755121e23445ed890518562afc4868d25030a1434873814d0072074c00b865d007e06cc57880f101de00f41ec8fd104d60464193816b006d005e2868241032a0d5c684861f1d7e1b1c03286fb1c4a099a009c2f715e21f2c05183d90d2500360018001027a00a4016814d001a06140d2817f05ee0f543aa890f11a2241455f890d1a4a09040ca83570692173c032846b0cde09940b580e308250036000802d029a00a4001813d05ee14b40bf8755121e23444828abf121a31446928559030a) (ReplayFast.packedGroup 3 0x90002002c00180390085000e0198001800600040128001001606140588005030e001c098850d02ae03540fa804d01f20044018800d0f4e00fc0ea805700cd003600082bb0005001e002800b000e035401888d70e92011402686811cbd001e01383e31a9a001a002c001001602c400281310002000c0ab801b023a06142ec8cf707a100160008157003600bc0d58015002606140118005021201040938749008a1aac556842904f215ca002c001023a05ec27c80050006176428387030e020c9435588cb086a199c3378c170c4622842e3891d1259)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471399 : (runProg 6 (evenMask 217) (s2471399,get4 s2471399 0) p2471399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h32 h44 h52 h54 h56 h58 h59 h63 h64 h91 h96 h100 h113 h114 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u50 := (R u114 Z2541 114)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471399 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3427,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z873,(R Z4036 u100 100),Z873,Z873⟩,(R u96 Z1628 96),Z2365⟩,⟨⟨Z315,Z3645,Z315,Z315⟩,⟨Z1041,Z4145,Z1041,Z1041⟩,Z1857,Z2476⟩,⟨⟨(R Z521 u91 91),Z3841,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u121 Z1249 121),(R (R Z2063 u100 100) u120 120),(R u56 (R u54 Z2767 54) 56)⟩,⟨⟨(R u70 Z673 70),Z3952,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1452,Z2253,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3489,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u27 Z909 27),Z4057,(R u27 Z909 27),(R u27 Z909 27)⟩,(R u1 Z1655 1),Z2384⟩,⟨⟨(R u1 Z386 1),Z3710,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u54 (R u6 Z1076 6) 54),(R Z1901 u69 69),(R Z2511 u50 50)⟩,⟨⟨Z560,Z3878,Z560,Z560⟩,Z1301,(R u121 Z2102 121),Z2849⟩,⟨⟨(R u7 Z706 7),Z3974,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1481,Z2280,(R u96 Z3294 96)⟩⟩,⟨⟨⟨Z163,Z3546,Z163,Z163⟩,⟨Z957,(R Z4103 u100 100),Z957,Z957⟩,Z1724,Z2418⟩,⟨⟨Z431,Z3752,Z431,Z431⟩,(R u7 Z1130 7),(R Z1952 u118 118),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z593,Z3912,Z593,Z593⟩,(R (R u27 Z1346 27) u59 59),Z2145,(R u57 Z2927 57)⟩,⟨⟨Z752,Z3994,Z752,Z752⟩,Z1514,Z2320,Z3327⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3593,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z996,Z4123,Z996,Z996⟩,Z1783,Z2439⟩,⟨⟨Z466,Z3791,Z466,Z466⟩,(R Z1184 u32 32),(R u71 Z2002 71),(R u54 Z2707 54)⟩,⟨⟨Z633,Z3934,Z633,Z633⟩,(R u96 Z1414 96),(R Z2192 u44 44),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u1 Z806 1),(R Z4014 u63 63),(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1563 96),Z2341,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3441,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u114 Z880 114),Z4040,(R u114 Z880 114),(R u114 Z880 114)⟩,(R u96 Z1634 96),Z2369⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3654,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1051 u69 69),Z4156,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1875 u5 5),Z2480⟩,⟨⟨Z527,Z3860,Z527,Z527⟩,(R u121 Z1261 121),(R u57 Z2072 57),(R u56 Z2807 56)⟩,⟨⟨(R u70 Z679 70),Z3958,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1459,Z2261,(R (R Z3210 u118 118) u122 122)⟩⟩,⟨⟨⟨Z88,Z3505,Z88,Z88⟩,⟨Z921,(R Z4062 u63 63),Z921,Z921⟩,(R u65 Z1670 65),Z2393⟩,⟨⟨(R u65 Z402 65),Z3716,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u70 Z1091 70),(R u6 Z1912 6),(R (R u114 (R Z2591 u113 113) 114) u122 122)⟩,⟨⟨Z569,Z3896,Z569,Z569⟩,Z1309,(R u121 Z2109 121),(R Z2855 u120 120)⟩,⟨⟨(R u71 Z720 71),(R Z3978 u63 63),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1490,Z2299,Z3302⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3566,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z975 u52 52),(R Z4108 u100 100),(R Z975 u52 52),(R Z975 u52 52)⟩,(R Z1741 u100 100),Z2422⟩,⟨⟨Z440,Z3758,Z440,Z440⟩,(R u71 Z1144 71),(R u7 Z1968 7),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z602 u5 5),Z3918,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1377 27),Z2154,(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u96 Z768 96),Z3998,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 Z1519 96),(R Z2327 u125 125),Z3335⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3608,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1002,Z4129,Z1002,Z1002⟩,(R Z1794 u100 100),(R Z2457 u44 44)⟩,⟨⟨Z474,Z3823,Z474,Z474⟩,(R u96 Z1200 96),Z2011,Z2726⟩,⟨⟨(R u6 Z642 6),(R Z3938 u63 63),(R u6 Z642 6),(R u6 Z642 6)⟩,(R u96 Z1418 96),(R Z2196 u59 59),(R u57 Z3111 57)⟩,⟨⟨(R u65 Z821 65),(R Z4020 u100 100),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1575,Z2346,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3463,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u114 Z889 114),Z4046,(R u114 Z889 114),(R u114 Z889 114)⟩,(R u96 Z1638 96),Z2376⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3661,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1056 u69 69),(R Z4161 u63 63),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1883,Z2485⟩,⟨⟨Z538,Z3864,Z538,Z538⟩,Z1277,(R u57 Z2080 57),(R u56 Z2813 56)⟩,⟨⟨(R u7 Z691 7),Z3962,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1466,(R Z2270 u100 100),Z3257⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3514,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z937,Z4081,Z937,Z937⟩,(R u65 Z1684 65),Z2409⟩,⟨⟨(R u65 Z409 65),Z3722,(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1105 u118 118),(R u6 Z1923 6),Z2606⟩,⟨⟨Z577,Z3902,Z577,Z577⟩,(R Z1319 u122 122),Z2124,(R u56 (R u54 Z2863 54) 56)⟩,⟨⟨(R u71 Z727 71),Z3982,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1502 u32 32),Z2303,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3572,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z979,Z4113,Z979,Z979⟩,Z1751,Z2429⟩,⟨⟨Z450,Z3762,Z450,Z450⟩,(R u71 Z1152 71),(R u7 Z1977 7),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z613,Z3922,Z613,Z613⟩,(R u27 Z1384 27),(R Z2164 u122 122),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z778,Z4004,Z778,Z778⟩,Z1525,Z2331,Z3351⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3620,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1019,Z4134,Z1019,Z1019⟩,Z1800,Z2462⟩,⟨⟨(R u27 Z484 27),Z3828,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u57 Z1223 57),(R u56 Z2019 56),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R u6 Z650 6),Z3942,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1425 u91 91),Z2214,(R u57 Z3124 57)⟩,⟨⟨(R u65 Z832 65),Z4024,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1617 96),Z2356,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3479,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z902,Z4052,Z902,Z902⟩,(R u1 Z1647 1),Z2380⟩,⟨⟨(R u1 Z376 1),Z3696,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u54 (R u6 Z1067 6) 54),Z1890,(R u57 Z2502 57)⟩,⟨⟨(R Z552 u44 44),Z3874,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1294 u58 58),(R u121 Z2093 121),Z2844⟩,⟨⟨(R u7 Z700 7),Z3968,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1477 u125 125),(R Z2274 u100 100),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3521,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z950 u91 91),Z4087,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1698,Z2413⟩,⟨⟨Z421,Z3737,Z421,Z421⟩,(R u7 Z1122 7),(R u70 Z1940 70),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z583,Z3906,Z583,Z583⟩,(R u27 Z1336 27),(R (R Z2141 u44 44) u58 58),(R u57 Z2923 57)⟩,⟨⟨Z735,Z3988,Z735,Z735⟩,(R u96 Z1510 96),Z2311,Z3320⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3578,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z990,Z4118,Z990,Z990⟩,Z1763,Z2433⟩,⟨⟨Z457,Z3784,Z457,Z457⟩,Z1158,(R u71 Z1994 71),(R u114 Z2688 114)⟩,⟨⟨Z622,Z3928,Z622,Z622⟩,Z1391,Z2170,Z3096⟩,⟨⟨Z792,Z4010,Z792,Z792⟩,(R u27 Z1545 27),Z2335,Z3373⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3635,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1034,(R Z4139 u63 63),Z1034,Z1034⟩,(R (R Z1823 u44 44) u52 52),Z2468⟩,⟨⟨Z501,Z3835,Z501,Z501⟩,(R u57 (R u27 Z1231 27) 57),(R u56 Z2028 56),(R u56 (R u54 Z2756 54) 56)⟩,⟨⟨(R u70 Z664 70),Z3946,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1432,(R Z2221 u123 123),(R u54 Z3178 54)⟩,⟨⟨Z847,Z4030,Z847,Z847⟩,(R u96 Z1622 96),Z2360,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3432,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u114 Z875 114),Z4037,(R u114 Z875 114),(R u114 Z875 114)⟩,(R u96 Z1629 96),Z2366⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3651,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1043,(R Z4146 u63 63),Z1043,Z1043⟩,Z1860,Z2477⟩,⟨⟨(R Z524 u91 91),Z3854,(R Z524 u91 91),(R Z524 u91 91)⟩,(R u121 Z1251 121),Z2064,(R u56 (R u54 Z2768 54) 56)⟩,⟨⟨(R u70 Z674 70),(R Z3955 u100 100),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1453,Z2255,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3491,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z911,Z4058,Z911,Z911⟩,(R u1 Z1656 1),Z2386⟩,⟨⟨Z391,Z3712,Z391,Z391⟩,(R u54 (R u6 Z1077 6) 54),(R Z1902 u69 69),(R u114 Z2583 114)⟩,⟨⟨Z562,Z3879,Z562,Z562⟩,Z1303,(R u121 Z2104 121),Z2850⟩,⟨⟨Z709,Z3975,Z709,Z709⟩,Z1486,Z2283,Z3296⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3550,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z963,(R Z4104 u100 100),Z963,Z963⟩,(R u114 Z1725 114),Z2419⟩,⟨⟨Z433,Z3754,Z433,Z433⟩,Z1132,Z1958,Z2626⟩,⟨⟨Z596,(R Z3915 u100 100),Z596,Z596⟩,(R (R u27 Z1347 27) u59 59),Z2148,(R u57 Z2928 57)⟩,⟨⟨(R Z760 u32 32),Z3995,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1516,(R Z2323 u125 125),Z3328⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3595,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z998,Z4124,Z998,Z998⟩,Z1784,Z2444⟩,⟨⟨Z468,Z3792,Z468,Z468⟩,Z1190,(R u71 Z2003 71),(R u54 Z2710 54)⟩,⟨⟨(R u6 Z635 6),Z3935,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1415,(R (R Z2193 u44 44) u59 59),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u1 Z808 1),Z4015,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u96 Z1564 96),Z2342,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3443,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,Z4042,Z882,Z882⟩,(R u96 Z1635 96),Z2371⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3656,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1053 u69 69),(R Z4157 u63 63),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1879,Z2482⟩,⟨⟨Z528,Z3861,Z528,Z528⟩,(R Z1263 u91 91),(R u57 Z2074 57),(R u56 Z2809 56)⟩,⟨⟨Z682,Z3959,Z682,Z682⟩,Z1460,Z2262,Z3245⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3508,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z925,(R Z4078 u100 100),Z925,Z925⟩,(R u65 Z1673 65),Z2395⟩,⟨⟨(R u65 Z403 65),Z3718,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u70 Z1095 70),(R u6 Z1918 6),(R (R (R u114 (R Z2592 u113 113) 114) u118 118) u122 122)⟩,⟨⟨Z574,Z3897,Z574,Z574⟩,Z1312,Z2112,(R Z2856 u120 120)⟩,⟨⟨(R u71 Z721 71),Z3979,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1491,Z2300,(R u96 Z3303 96)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3568,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z976 u52 52),(R Z4110 u100 100),(R Z976 u52 52),(R Z976 u52 52)⟩,Z1746,Z2424⟩,⟨⟨Z442,Z3759,Z442,Z442⟩,(R u71 Z1146 71),(R u7 Z1971 7),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z609,Z3919,Z609,Z609⟩,(R u27 Z1378 27),Z2156,Z3052⟩,⟨⟨(R u96 Z771 96),Z3999,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1520 96),(R Z2328 u125 125),Z3337⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3610,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1003,Z4130,Z1003,Z1003⟩,(R Z1795 u100 100),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u27 Z477 27),Z3825,(R u27 Z477 27),(R u27 Z477 27)⟩,(R Z1212 u120 120),Z2013,Z2742⟩,⟨⟨(R u6 Z644 6),Z3939,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u96 Z1419 96),Z2197,(R u57 Z3112 57)⟩,⟨⟨(R u65 Z824 65),Z4021,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1576,Z2348,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3469,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z892,(R Z4047 u63 63),Z892,Z892⟩,(R u96 Z1639 96),Z2377⟩,⟨⟨Z368,Z3663,Z368,Z368⟩,⟨Z1057,Z4165,Z1057,Z1057⟩,Z1884,Z2486⟩,⟨⟨Z544,Z3866,Z544,Z544⟩,(R Z1291 u58 58),(R u57 Z2081 57),Z2819⟩,⟨⟨(R u7 Z694 7),Z3963,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1468,(R Z2271 u100 100),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3515,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z945 u91 91),Z4082,(R Z945 u91 91),(R Z945 u91 91)⟩,(R Z1687 u113 113),Z2410⟩,⟨⟨(R u65 Z411 65),Z3724,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1110,(R u54 (R u6 Z1924 6) 54),Z2607⟩,⟨⟨Z578,Z3903,Z578,Z578⟩,(R Z1320 u122 122),Z2126,(R u56 Z2869 56)⟩,⟨⟨(R u71 Z729 71),Z3983,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1505 u32 32),Z2304,Z3317⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3574,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z981,Z4114,Z981,Z981⟩,Z1752,Z2430⟩,⟨⟨Z451,Z3763,Z451,Z451⟩,(R u71 Z1153 71),(R u7 Z1978 7),(R u114 Z2675 114)⟩,⟨⟨Z616,Z3923,Z616,Z616⟩,(R u27 Z1385 27),(R Z2166 u122 122),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u96 Z781 96),Z4005,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1526,Z2332,Z3352⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3629,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1022,Z4135,Z1022,Z1022⟩,Z1806,Z2464⟩,⟨⟨(R u27 Z490 27),Z3829,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u57 Z1225 57),Z2022,(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨(R u6 Z651 6),Z3943,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1428,(R Z2217 u123 123),Z3158⟩,⟨⟨(R u65 Z835 65),Z4026,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1618 96),Z2357,Z3408⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3483,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u27 Z903 27),Z4053,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u1 Z1649 1),Z2381⟩,⟨⟨(R u1 Z377 1),Z3697,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u6 Z1069 6),Z1892,(R u57 Z2503 57)⟩,⟨⟨(R Z553 u44 44),Z3875,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1295 u58 58),(R u121 Z2096 121),Z2845⟩,⟨⟨(R u7 Z701 7),Z3969,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1478 u125 125),(R Z2275 u100 100),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z141,Z3524,Z141,Z141⟩,⟨Z951,Z4088,Z951,Z951⟩,Z1704,Z2414⟩,⟨⟨Z424,Z3746,Z424,Z424⟩,(R u7 Z1124 7),(R u70 Z1944 70),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z586,Z3907,Z586,Z586⟩,(R u27 Z1339 27),(R Z2142 u58 58),(R u57 Z2924 57)⟩,⟨⟨Z739,(R Z3991 u100 100),Z739,Z739⟩,(R u96 Z1511 96),Z2313,Z3321⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3579,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z992,Z4120,Z992,Z992⟩,Z1768,Z2434⟩,⟨⟨Z459,Z3786,Z459,Z459⟩,Z1163,(R u71 Z1997 71),(R (R Z2698 u100 100) u120 120)⟩,⟨⟨Z625,Z3929,Z625,Z625⟩,Z1395,Z2185,Z3098⟩,⟨⟨(R u1 Z795 1),Z4011,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u27 Z1546 27),Z2336,Z3375⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3641,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1035,Z4141,Z1035,Z1035⟩,(R (R Z1824 u44 44) u52 52),Z2472⟩,⟨⟨Z504,Z3837,Z504,Z504⟩,(R u57 (R u27 Z1232 27) 57),Z2033,(R u56 (R u54 Z2757 54) 56)⟩,⟨⟨(R u70 Z667 70),Z3947,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1436,(R Z2222 u123 123),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z856,(R Z4031 u63 63),Z856,Z856⟩,(R u96 Z1623 96),Z2361,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3437,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z876,Z4038,Z876,Z876⟩,(R u96 Z1630 96),Z2367⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3652,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1045,Z4153,Z1045,Z1045⟩,Z1866,Z2478⟩,⟨⟨(R Z525 u91 91),Z3858,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u121 Z1252 121),(R u57 Z2067 57),(R u54 (R Z2778 u50 50) 54)⟩,⟨⟨(R u70 Z676 70),(R Z3956 u100 100),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1454,Z2256,(R (R Z3208 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3495,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z913 27),Z4060,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u1 Z1659 1),Z2387⟩,⟨⟨(R u65 Z396 65),Z3713,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1086 70),Z1905,(R (R (R u114 (R Z2588 u113 113) 114) u118 118) u122 122)⟩,⟨⟨Z563,Z3881,Z563,Z563⟩,Z1306,(R u121 Z2106 121),(R Z2853 u120 120)⟩,⟨⟨(R u71 Z714 71),Z3976,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1487,Z2297,(R u96 Z3297 96)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3563,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z973 u52 52),(R Z4105 u100 100),(R Z973 u52 52),(R Z973 u52 52)⟩,(R u114 Z1727 114),Z2420⟩,⟨⟨Z434,Z3756,Z434,Z434⟩,(R u71 Z1139 71),(R u7 Z1965 7),Z2627⟩,⟨⟨Z599,(R Z3916 u100 100),Z599,Z599⟩,(R (R u27 Z1348 27) u59 59),Z2150,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z763 u32 32),Z3996,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1517,(R Z2325 u125 125),Z3331⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3596,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z999,Z4126,Z999,Z999⟩,Z1786,Z2450⟩,⟨⟨Z469,Z3803,Z469,Z469⟩,(R u96 Z1191 96),(R u71 Z2004 71),Z2712⟩,⟨⟨(R u6 Z638 6),Z3936,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1416,(R (R Z2194 u44 44) u59 59),(R Z3104 u122 122)⟩,⟨⟨(R u1 Z811 1),Z4016,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1569 96),Z2343,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3445,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u114 Z884 114),Z4043,(R u114 Z884 114),(R u114 Z884 114)⟩,(R u96 Z1636 96),Z2372⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3658,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1054 u69 69),Z4159,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1880,Z2483⟩,⟨⟨Z529,Z3862,Z529,Z529⟩,Z1269,(R u57 Z2076 57),(R u56 Z2810 56)⟩,⟨⟨Z686,Z3960,Z686,Z686⟩,Z1462,Z2265,Z3246⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3510,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z928,Z4079,Z928,Z928⟩,(R u65 Z1675 65),(R Z2406 u63 63)⟩,⟨⟨(R u65 Z405 65),Z3719,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1097 70),(R u6 Z1920 6),(R (R (R u114 Z2593 114) u118 118) u122 122)⟩,⟨⟨Z575,Z3900,Z575,Z575⟩,(R Z1317 u122 122),Z2117,(R Z2857 u120 120)⟩,⟨⟨(R u71 Z723 71),Z3980,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1499,Z2301,(R u96 Z3306 96)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3569,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z977 u52 52),(R Z4111 u100 100),(R Z977 u52 52),(R Z977 u52 52)⟩,Z1748,Z2425⟩,⟨⟨Z443,Z3760,Z443,Z443⟩,(R u71 Z1148 71),(R u7 Z1973 7),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z610,Z3920,Z610,Z610⟩,(R u27 Z1379 27),Z2158,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u96 Z775 96),Z4000,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1522 96),Z2329,Z3339⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3611,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1004,(R Z4131 u63 63),Z1004,Z1004⟩,(R Z1796 u100 100),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u27 Z480 27),Z3826,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1216,Z2016,(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨(R u6 Z647 6),Z3940,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u96 Z1420 96),Z2198,(R u57 Z3122 57)⟩,⟨⟨(R u65 Z826 65),Z4022,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1586 u91 91),Z2351,Z3390⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3470,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z898,Z4049,Z898,Z898⟩,Z1640,Z2378⟩,⟨⟨(R u1 Z370 1),Z3665,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1063 6),(R Z4166 u63 63),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1886,Z2487⟩,⟨⟨(R Z550 u44 44),Z3868,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1292 u58 58),(R u57 Z2083 57),(R Z2832 u63 63)⟩,⟨⟨(R u7 Z695 7),Z3964,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1471,Z2272,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3517,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z948 u91 91),Z4084,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1693,Z2411⟩,⟨⟨(R u65 Z412 65),Z3733,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u7 Z1116 7),(R u54 (R u6 Z1925 6) 54),Z2610⟩,⟨⟨Z579,Z3904,Z579,Z579⟩,(R Z1321 u122 122),(R (R Z2138 u44 44) u58 58),(R u56 (R u54 Z2875 54) 56)⟩,⟨⟨(R u71 Z730 71),Z3984,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1508 96),Z2306,Z3318⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3575,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z983,Z4115,Z983,Z983⟩,Z1754,Z2431⟩,⟨⟨Z453,Z3769,Z453,Z453⟩,(R u71 Z1155 71),(R u71 Z1991 71),(R u114 Z2677 114)⟩,⟨⟨Z618,Z3924,Z618,Z618⟩,Z1389,(R Z2167 u122 122),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u96 Z784 96),Z4006,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1532,Z2333,Z3353⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3632,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1027 u5 5),Z4137,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R Z1820 u44 44) u52 52),Z2465⟩,⟨⟨(R u27 Z493 27),Z3830,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u57 Z1226 57),(R u56 Z2023 56),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u6 Z653 6),Z3944,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1430,(R Z2219 u123 123),(R u54 Z3166 54)⟩,⟨⟨(R Z840 u113 113),Z4027,(R Z840 u113 113),(R Z840 u113 113)⟩,(R u96 Z1619 96),Z2358,Z3410⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3486,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z905,Z4054,Z905,Z905⟩,(R u1 Z1650 1),Z2382⟩,⟨⟨(R u1 Z379 1),Z3707,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u54 (R u6 Z1073 6) 54),Z1895,(R u57 Z2505 57)⟩,⟨⟨Z556,Z3876,Z556,Z556⟩,Z1297,(R u121 Z2098 121),Z2846⟩,⟨⟨(R u7 Z703 7),Z3970,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1479 u125 125),Z2276,Z3291⟩⟩,⟨⟨⟨Z161,Z3536,Z161,Z161⟩,⟨Z952,(R Z4089 u63 63),Z952,Z952⟩,(R Z1716 u50 50),Z2415⟩,⟨⟨Z425,Z3749,Z425,Z425⟩,(R u7 Z1127 7),(R u70 Z1946 70),(R Z2617 u52 52)⟩,⟨⟨Z590,Z3908,Z590,Z590⟩,(R (R u27 Z1344 27) u59 59),(R (R Z2143 u44 44) u58 58),(R u57 Z2925 57)⟩,⟨⟨Z743,(R Z3992 u100 100),Z743,Z743⟩,Z1512,Z2315,Z3323⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3589,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z993,Z4121,Z993,Z993⟩,Z1769,Z2435⟩,⟨⟨Z460,Z3787,Z460,Z460⟩,(R u56 Z1170 56),(R u71 Z1999 71),Z2700⟩,⟨⟨(R Z627 u69 69),Z3930,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u96 Z1412 96),Z2188,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u1 Z798 1),Z4012,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1558 u32 32) u63 63),Z2339,Z3376⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3642,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1037,Z4142,Z1037,Z1037⟩,(R (R Z1825 u44 44) u52 52),Z2473⟩,⟨⟨Z507,Z3839,Z507,Z507⟩,(R u57 Z1234 57),(R (R Z2060 u100 100) u120 120),(R u54 Z2761 54)⟩,⟨⟨(R u70 Z668 70),Z3948,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1450,Z2250,Z3200⟩,⟨⟨(R Z868 u50 50),Z4032,(R Z868 u50 50),(R Z868 u50 50)⟩,(R u96 Z1625 96),Z2362,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3439,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u114 Z878 114),Z4039,(R u114 Z878 114),(R u114 Z878 114)⟩,(R u96 Z1631 96),Z2368⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3653,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1048,Z4155,Z1048,Z1048⟩,Z1869,Z2479⟩,⟨⟨(R Z526 u91 91),Z3859,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u121 Z1260 121),(R u57 Z2070 57),Z2806⟩,⟨⟨(R u70 Z677 70),Z3957,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1455,Z2259,(R (R (R Z3209 u118 118) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3501,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z916 27),Z4061,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1661,Z2389⟩,⟨⟨(R u65 Z399 65),Z3715,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1089 70),(R u6 Z1909 6),(R (R (R u114 (R Z2589 u113 113) 114) u118 118) u122 122)⟩,⟨⟨Z566,Z3895,Z566,Z566⟩,Z1307,(R u121 Z2107 121),(R Z2854 u120 120)⟩,⟨⟨(R u71 Z717 71),(R Z3977 u63 63),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1488,Z2298,(R u96 Z3300 96)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3564,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z974 u52 52),(R Z4107 u100 100),(R Z974 u52 52),(R Z974 u52 52)⟩,(R u114 Z1736 114),Z2421⟩,⟨⟨Z437,Z3757,Z437,Z437⟩,(R u71 Z1142 71),(R u7 Z1967 7),Z2630⟩,⟨⟨(R Z601 u5 5),Z3917,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1375,Z2152,(R u121 Z2944 121)⟩,⟨⟨Z766,Z3997,Z766,Z766⟩,(R u96 Z1518 96),(R Z2326 u125 125),Z3333⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3602,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1001,Z4127,Z1001,Z1001⟩,Z1789,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z472,Z3816,Z472,Z472⟩,(R u96 Z1194 96),Z2005,Z2719⟩,⟨⟨(R u6 Z641 6),(R Z3937 u63 63),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1417,(R (R Z2195 u44 44) u59 59),(R u57 Z3110 57)⟩,⟨⟨Z814,Z4018,Z814,Z814⟩,(R u96 Z1570 96),Z2345,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3446,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u114 Z886 114),Z4045,(R u114 Z886 114),(R u114 Z886 114)⟩,(R u96 Z1637 96),Z2374⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3660,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1055 u69 69),Z4160,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1881,Z2484⟩,⟨⟨Z532,Z3863,Z532,Z532⟩,Z1275,(R u57 Z2078 57),(R u56 Z2812 56)⟩,⟨⟨(R u7 Z688 7),Z3961,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1465,Z2268,Z3247⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3512,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z931,Z4080,Z931,Z931⟩,(R u65 Z1679 65),(R Z2408 u63 63)⟩,⟨⟨(R u65 Z408 65),Z3721,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u70 Z1100 70),(R u54 (R u6 Z1921 6) 54),Z2594⟩,⟨⟨Z576,Z3901,Z576,Z576⟩,(R Z1318 u122 122),Z2122,(R u56 (R u54 Z2862 54) 56)⟩,⟨⟨(R u71 Z726 71),Z3981,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1500,Z2302,(R u96 Z3309 96)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3570,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z978,(R (R Z4112 u63 63) u100 100),Z978,Z978⟩,Z1749,Z2427⟩,⟨⟨Z448,Z3761,Z448,Z448⟩,(R u71 Z1150 71),(R u7 Z1976 7),(R Z2645 u123 123)⟩,⟨⟨Z612,Z3921,Z612,Z612⟩,(R u27 Z1383 27),Z2161,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u96 Z777 96),Z4003,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1523 96),Z2330,Z3341⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3613,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1013,Z4132,Z1013,Z1013⟩,(R Z1797 u100 100),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z481,Z3827,Z481,Z481⟩,(R u57 (R u27 Z1220 27) 57),(R u56 Z2017 56),(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨(R u6 Z648 6),Z3941,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1421,Z2201,(R u57 Z3123 57)⟩,⟨⟨(R u65 Z830 65),Z4023,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1614 96),Z2354,Z3401⟩⟩⟩,⟨⟨⟨⟨Z35,Z3472,Z35,Z35⟩,⟨(R u27 Z900 27),(R Z4051 u100 100),(R u27 Z900 27),(R u27 Z900 27)⟩,(R u1 Z1644 1),Z2379⟩,⟨⟨(R u1 Z373 1),Z3670,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1065 6),(R Z4167 u63 63),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1889,(R u57 Z2499 57)⟩,⟨⟨(R Z551 u44 44),Z3873,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1293 u58 58),Z2086,Z2843⟩,⟨⟨(R u7 Z697 7),Z3967,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1476 u125 125),(R Z2273 u100 100),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3519,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z949 u91 91),Z4085,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1695,Z2412⟩,⟨⟨Z417,Z3735,Z417,Z417⟩,(R u7 Z1118 7),(R u70 Z1938 70),Z2613⟩,⟨⟨Z580,Z3905,Z580,Z580⟩,(R u27 Z1327 27),(R (R Z2140 u44 44) u58 58),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R u71 Z732 71),Z3987,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1509 96),Z2309,Z3319⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3577,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z986,Z4117,Z986,Z986⟩,Z1760,Z2432⟩,⟨⟨Z454,Z3774,Z454,Z454⟩,(R u71 Z1156 71),(R u71 Z1993 71),Z2682⟩,⟨⟨Z619,Z3927,Z619,Z619⟩,Z1390,(R Z2168 u122 122),Z3095⟩,⟨⟨Z787,Z4009,Z787,Z787⟩,Z1534,Z2334,Z3372⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3633,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1032,Z4138,Z1032,Z1032⟩,(R Z1821 u44 44),Z2467⟩,⟨⟨Z496,Z3833,Z496,Z496⟩,(R u57 (R u27 Z1229 27) 57),(R u56 Z2025 56),(R u56 (R u54 Z2755 54) 56)⟩,⟨⟨(R u70 Z661 70),Z3945,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1431,(R Z2220 u123 123),(R u54 Z3167 54)⟩,⟨⟨Z845,Z4029,Z845,Z845⟩,(R u96 Z1620 96),Z2359,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3488,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u27 Z907 27),Z4055,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u1 Z1653 1),Z2383⟩,⟨⟨(R u1 Z383 1),Z3708,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u6 Z1074 6),(R Z1900 u69 69),(R u57 Z2506 57)⟩,⟨⟨Z557,Z3877,Z557,Z557⟩,Z1300,(R u121 Z2100 121),Z2847⟩,⟨⟨(R u7 Z704 7),Z3973,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1480 u125 125),Z2277,Z3293⟩⟩,⟨⟨⟨Z162,Z3545,Z162,Z162⟩,⟨Z954,(R Z4102 u100 100),Z954,Z954⟩,(R Z1718 u50 50),Z2416⟩,⟨⟨Z428,Z3750,Z428,Z428⟩,(R u7 Z1129 7),(R u70 Z1949 70),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z592,Z3911,Z592,Z592⟩,(R (R u27 Z1345 27) u59 59),Z2144,(R u57 Z2926 57)⟩,⟨⟨Z746,Z3993,Z746,Z746⟩,Z1513,Z2317,Z3325⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3591,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z995,(R Z4122 u63 63),Z995,Z995⟩,Z1772,Z2437⟩,⟨⟨Z463,Z3789,Z463,Z463⟩,(R u56 Z1176 56),(R u71 Z2000 71),(R u54 Z2701 54)⟩,⟨⟨(R Z628 u69 69),Z3933,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u96 Z1413 96),(R (R Z2191 u44 44) u59 59),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u1 Z802 1),(R Z4013 u63 63),(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1562 96),Z2340,Z3378⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3644,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1039,Z4144,Z1039,Z1039⟩,Z1852,Z2475⟩,⟨⟨Z513,Z3840,Z513,Z513⟩,(R u57 Z1235 57),(R (R Z2062 u100 100) u120 120),(R u54 Z2762 54)⟩,⟨⟨(R u70 Z670 70),Z3951,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1451,Z2252,(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨⟨Z872,Z4034,Z872,Z872⟩,(R u96 Z1626 96),Z2363,Z3424⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471399 ok2471399)
