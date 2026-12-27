import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2209013 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3490145) (lf 286725) (lf 286725)) (lf 6912598055) (lf 44535120437257) (lf 130857723322538)) (node (node (lf 1433735) (lf 139269) (lf 1433735) (lf 1433735)) (lf 12819243183) (lf 5436448841) (lf 24831082578)) (node (node (lf 118209782145171) (lf 10201735192) (lf 118209782145171) (lf 118209782145171)) (lf 1414163272302936090) (lf 1558297154224209946) (lf 3293453)) (node (node (lf 4228128799) (lf 116560715481146) (lf 4228128799) (lf 4228128799)) (lf 4228358177) (lf 6913024035) (lf 3522871))) (node (node (node (lf 73733) (lf 3359083) (lf 73733) (lf 73733)) (lf 19864535048) (lf 129206375243971) (lf 8389500973)) (node (node (lf 1812111379) (lf 14362001413) (lf 1812111379) (lf 1812111379)) (lf 1499299) (lf 1744981) (lf 208915598770236)) (node (node (lf 119309428007063) (lf 15302008932) (lf 119309428007063) (lf 119309428007063)) (lf 8389107771) (lf 139103053766813) (lf 3277079)) (node (node (lf 14966579351) (lf 16912449608) (lf 14966579351) (lf 14966579351)) (lf 13356277955) (lf 128108474179749) (lf 3424579))) (node (node (node (lf 1630343) (lf 3391859) (lf 1630343) (lf 1630343)) (lf 129205167038635) (lf 7315497029) (lf 8523735147)) (node (node (lf 46731190542357) (lf 1187847) (lf 46731190542357) (lf 46731190542357)) (lf 12685058197) (lf 52232641470535) (lf 17114587327)) (node (node (lf 120407194837147) (lf 117657945423896) (lf 120407194837147) (lf 120407194837147)) (lf 139100905971869) (lf 8523604047) (lf 3391779)) (node (node (lf 6644080675) (lf 139652339056726) (lf 6644080675) (lf 6644080675)) (lf 117111747289283) (lf 131407277777095) (lf 3162443))) (node (node (node (lf 1679493) (lf 3391869) (lf 1679493) (lf 1679493)) (lf 15906218155) (lf 6375989323) (lf 140203773485263)) (node (node (lf 1237015) (lf 14362402902) (lf 1237015) (lf 1237015)) (lf 12282290327) (lf 999917878962077846) (lf 3293443)) (node (node (lf 4093878293) (lf 128654940913716) (lf 4093878293) (lf 4093878293)) (lf 34638576148527) (lf 1004422578034032798) (lf 3391789)) (node (node (lf 55528894275619) (lf 136355146301546) (lf 55528894275619) (lf 55528894275619)) (lf 56630151012419) (lf 61030211084363) (lf 3408215)))) (node (node (node (node (lf 9518817198302440767492) (lf 3375461) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540137507) (lf 1477224663142154248) (lf 1941613)) (node (node (lf 1695919) (lf 10200743941) (lf 1695919) (lf 1695919)) (lf 16040452267) (lf 14027440272) (lf 3080313)) (node (node (lf 7896026202252887867526) (lf 12215001142) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12685107371) (lf 122610379350171) (lf 3244303)) (node (node (lf 6375596059) (lf 126456320278586) (lf 6375596059) (lf 6375596059)) (lf 21475344416) (lf 1876069) (lf 3522875))) (node (node (node (lf 1122437) (lf 3309933) (lf 1122437) (lf 1122437)) (lf 32438613270563) (lf 129207314800843) (lf 130307900350637)) (node (node (lf 10134659219) (lf 15301640197) (lf 10134659219) (lf 10134659219)) (lf 837769598329962642) (lf 1531270608053633044) (lf 16980484285)) (node (node (lf 7969822190145161576596) (lf 15704662122) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 68723570860077) (lf 995415378645057692) (lf 3424537)) (node (node (lf 2214846489) (lf 125358553464916) (lf 2214846489) (lf 2214846489)) (lf 1613893) (lf 127558718357668) (lf 3227973))) (node (node (node (lf 684626317392527492) (lf 3539315) (lf 684626317392527492) (lf 684626317392527492)) (lf 837765199746654370) (lf 15906480331) (lf 7449927759)) (node (node (lf 83418980732527781374738436) (lf 10201653272) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1499191) (lf 1540282755446358086) (lf 17047716088)) (node (node (lf 120409073901723) (lf 128653061865496) (lf 120409073901723) (lf 120409073901723)) (lf 1135011022429847708) (lf 69825364451359) (lf 3227943)) (node (node (lf 10699552938607316860963) (lf 136354072559706) (lf 10699552938607316860963) (lf 10699552938607316860963)) (lf 954875284410613892) (lf 130857454854342) (lf 3342667))) (node (node (node (lf 918828892453732484) (lf 3506557) (lf 918828892453732484) (lf 918828892453732484)) (lf 15906218149) (lf 14027448519) (lf 1144045712696983758)) (node (node (lf 47832447000599) (lf 15301927012) (lf 47832447000599) (lf 47832447000599)) (lf 136901614297269) (lf 136903762043033) (lf 3449251)) (node (node (lf 12684861595) (lf 102266795671606) (lf 12684861595) (lf 12684861595)) (lf 69823216672799) (lf 6376005665) (lf 3457327)) (node (node (lf 55528894341157) (lf 139654620758136) (lf 55528894341157) (lf 55528894341157)) (lf 98531217785703672605851654) (lf 61030076801067) (lf 3539287)))) (node (node (node (node (lf 1204359) (lf 3506533) (lf 1204359) (lf 1204359)) (lf 127005875298467) (lf 58829979639883) (lf 7315742765)) (node (node (lf 270353) (lf 12214255621) (lf 270353) (lf 270353)) (lf 8781505959783715651750) (lf 5704933443) (lf 16712016057)) (node (node (lf 13745439023113) (lf 1187912) (lf 13745439023113) (lf 13745439023113)) (lf 12819325083) (lf 122060556427418) (lf 3178773)) (node (node (lf 10805829787) (lf 139650460008506) (lf 10805829787) (lf 10805829787)) (lf 5033730115) (lf 59930162274341) (lf 3350935))) (node (node (node (lf 1105927) (lf 3375473) (lf 1105927) (lf 1105927)) (lf 58827831894059) (lf 1053962173398221003) (lf 139104127590573)) (node (node (lf 1237139) (lf 15704342533) (lf 1237139) (lf 1237139)) (lf 169328817643540) (lf 121510599237781) (lf 69826438225983)) (node (node (lf 1269787) (lf 16912621692) (lf 1269787) (lf 1269787)) (lf 8389107757) (lf 1826911) (lf 3162395)) (node (node (lf 270365) (lf 138552693194836) (lf 270365) (lf 270365)) (lf 55530505150531) (lf 61029808365639) (lf 3227975))) (node (node (node (lf 630801) (lf 3424633) (lf 630801) (lf 630801)) (lf 1417261) (lf 15906611405) (lf 69826438324327)) (node (node (lf 99516339658901) (lf 12214919222) (lf 99516339658901) (lf 99516339658901)) (lf 170428463505430) (lf 1540282755446259734) (lf 2064632)) (node (node (lf 981886983818403986) (lf 100067638165556) (lf 981886983818403986) (lf 981886983818403986)) (lf 4228341807) (lf 122610245099727) (lf 3457321)) (node (node (lf 11476983971) (lf 128658162139236) (lf 11476983971) (lf 11476983971)) (lf 1026937276964839556) (lf 130857387475110) (lf 3342675))) (node (node (node (lf 385055) (lf 3408255) (lf 385055) (lf 385055)) (lf 3154468903) (lf 16040714443) (lf 1144045712428351662)) (node (node (lf 47832447049751) (lf 15704580202) (lf 47832447049751) (lf 47832447049751)) (lf 136351858475188) (lf 136354006220952) (lf 3383707)) (node (node (lf 14832378013) (lf 119858981978166) (lf 14832378013) (lf 14832378013)) (lf 140200551866527) (lf 193520355377184) (lf 3473717)) (node (lf 125906229502117) (lf 127008023044291) (lf 13355938164705535279146) (lf 3490139)))) (node (node (node (node (lf 1597587) (lf 3424615) (lf 1597587) (lf 1597587)) (lf 2617548809) (lf 12175328519692063703115) (lf 8389501029)) (node (node (lf 1450129) (lf 589829) (lf 1450129) (lf 1450129)) (lf 1532085) (lf 5839151123) (lf 2072701)) (node (node (lf 1261025489527685128) (lf 14362484822) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1548349) (lf 121510733455565) (lf 3326229)) (node (node (lf 10671579287) (lf 15301640264) (lf 10671579287) (lf 10671579287)) (lf 5570617411) (lf 13134568224772871192612) (lf 3473729))) (node (node (node (lf 581639) (lf 3482023) (lf 581639) (lf 581639)) (lf 10994736881380318609451) (lf 5167996997) (lf 1135037413930401964)) (node (node (lf 29139004465171) (lf 16912449541) (lf 29139004465171) (lf 29139004465171)) (lf 12685090997) (lf 120960776315028) (lf 1720444884026638398)) (node (node (lf 50031738707987) (lf 100065759117336) (lf 50031738707987) (lf 50031738707987)) (lf 139100906021045) (lf 6376087583) (lf 3391773)) (node (node (lf 88521156264080) (lf 126458199326806) (lf 88521156264080) (lf 88521156264080)) (lf 55531042054213) (lf 1612349146651181094) (lf 3424585))) (node (node (node (lf 1417361) (lf 3539321) (lf 1417361) (lf 1417361)) (lf 7315365933) (lf 5436465223) (lf 110621361574202983892762670)) (node (node (lf 6641530511650192507012) (lf 1105992) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12416639143) (lf 122609976533143) (lf 3219847)) (node (node (lf 1946378261) (lf 117659824472116) (lf 1946378261) (lf 1946378261)) (lf 4228309023) (lf 140202699612319) (lf 3195179)) (node (node (lf 3557072931) (lf 128658296356966) (lf 3557072931) (lf 3557072931)) (lf 47834058006599) (lf 16644907238) (lf 3473749))) (node (node (node (lf 1302673) (lf 3539327) (lf 1302673) (lf 1302673)) (lf 7449468967) (lf 8781650092566125297862) (lf 202317522370640)) (node (node (lf 118207768879251) (lf 16912539772) (lf 118207768879251) (lf 118207768879251)) (lf 34638710399003) (lf 52232909905947) (lf 3178765)) (node (node (lf 8117414157133615939732) (lf 136351656640566) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1144019321196298414) (lf 6778806339) (lf 3408183)) (node (lf 1368103) (lf 1035945575395639430) (lf 131407546245291) (lf 3375457))))) (node (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (lf 6912663591) (lf 1477224663142154308) (lf 1071986469458493610)) (node (node (lf 1695879) (lf 1187845) (lf 1695879) (lf 1695879)) (lf 16040468655) (lf 5436448841) (lf 2039929)) (node (node (lf 118209782210711) (lf 12080021521) (lf 118209782210711) (lf 118209782210711)) (lf 1414164371814563866) (lf 1558295504352788506) (lf 3326221)) (node (node (lf 6375612447) (lf 117660227125306) (lf 6375612447) (lf 6375612447)) (lf 175926021685280) (lf 7181459523) (lf 3359035))) (node (node (node (lf 172037) (lf 3391851) (lf 172037) (lf 172037)) (lf 19864518664) (lf 129207314784459) (lf 110016824868412175078228012)) (node (node (lf 5570207763) (lf 14362386518) (lf 5570207763) (lf 5570207763)) (lf 1499283) (lf 46734814781461) (lf 208915598770236)) (node (node (lf 119309428007061) (lf 15435874321) (lf 119309428007061) (lf 119309428007061)) (lf 33539064504365) (lf 139103053717709) (lf 3326231)) (node (node (lf 14966841503) (lf 17046683720) (lf 14966841503) (lf 14966841503)) (lf 13624713411) (lf 130307497435301) (lf 3490115))) (node (node (node (lf 1122313) (lf 3424627) (lf 1122313) (lf 1122313)) (lf 129204361715875) (lf 12249124497688531386436) (lf 7449960527)) (node (node (lf 46732801155093) (lf 1105937) (lf 46732801155093) (lf 46732801155093)) (lf 12148056213) (lf 52232641470487) (lf 140203773386943)) (node (node (lf 120407060603027) (lf 119856968712216) (lf 120407060603027) (lf 120407060603027)) (lf 851282596235411612) (lf 8523603999) (lf 3424547)) (node (node (lf 2886000675) (lf 125358956118106) (lf 2886000675) (lf 2886000675)) (lf 125907840311491) (lf 131407277777063) (lf 3195211))) (node (node (node (lf 1417373) (lf 3416479) (lf 1417373) (lf 1417373)) (lf 11879686309) (lf 6375989319) (lf 140203773485231)) (node (node (lf 30238247673875) (lf 14630469639) (lf 30238247673875) (lf 30238247673875)) (lf 105015642742935) (lf 122060220711062) (lf 3326211)) (node (node (lf 10478020867438799962132) (lf 136351522422836) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 34638576148511) (lf 1144036915530088606) (lf 3440941)) (node (node (lf 3557138469) (lf 138554169589866) (lf 3557138469) (lf 3557138469)) (lf 56630687883331) (lf 61030211084331) (lf 3424599)))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 1204357) (lf 1204357)) (lf 56628540203047) (lf 1477224663142137864) (lf 7315742821)) (node (node (lf 927837191354318982) (lf 10201636888) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226791) (lf 14027423888) (lf 3080313)) (node (node (lf 7896026205551422750854) (lf 12482723857) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12685107355) (lf 121510733373595) (lf 3260687)) (node (node (lf 4228112407) (lf 128655343566906) (lf 4228112407) (lf 4228112407)) (lf 21475328032) (lf 59930162520133) (lf 3277117))) (node (node (node (lf 1220741) (lf 3342701) (lf 1220741) (lf 1220741)) (lf 58827831877675) (lf 129207314768067) (lf 139104127639757)) (node (node (lf 10403094675) (lf 15301910628) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 1531270608053633044) (lf 16980353213)) (node (node (lf 7969822186296669536392) (lf 16643981329) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4094074925) (lf 1135028616763703452) (lf 3473689)) (node (node (lf 270367) (lf 126458065109076) (lf 270367) (lf 270367)) (lf 46734143692867) (lf 129757741613220) (lf 3342661))) (node (node (node (lf 79174032212100) (lf 3252619) (lf 79174032212100) (lf 79174032212100)) (lf 1053937981860438178) (lf 14027432133) (lf 7449927727)) (node (node (lf 83418980840616371454885892) (lf 12080021511) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 34638307581975) (lf 12617996332616565440534) (lf 17047716088)) (node (node (lf 120409073868947) (lf 136349643374616) (lf 120409073868947) (lf 120409073868947)) (lf 1135011022027194524) (lf 69825364418639) (lf 3375401)) (node (node (lf 11208532131) (lf 138553095848026) (lf 11208532131) (lf 11208532131)) (lf 1026932878448541828) (lf 130857454854310) (lf 3375437))) (node (node (node (lf 253969) (lf 3539325) (lf 253969) (lf 253969)) (lf 15906349229) (lf 14966989007) (lf 1144045712696983726)) (node (node (lf 30238650327059) (lf 15435874311) (lf 30238650327059) (lf 30238650327059)) (lf 136901614297241) (lf 136903762026649) (lf 3482023)) (node (node (lf 14832345243) (lf 12214403126) (lf 14832345243) (lf 14832345243)) (lf 96114251522628260181950494) (lf 23623090256) (lf 3375413)) (node (node (lf 88255274414894044026257412) (lf 139654889193596) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 98531217821735768159698950) (lf 58830516477995) (lf 3359067)))) (node (node (node (node (lf 1335431) (lf 3539301) (lf 1335431) (lf 1335431)) (lf 127005875364007) (lf 58829979607107) (lf 68726792478821)) (node (node (lf 663569) (lf 12214902838) (lf 663569) (lf 663569)) (lf 11879694480) (lf 5704933395) (lf 16711884985)) (node (node (lf 18143619768329) (lf 14227767313) (lf 18143619768329) (lf 18143619768329)) (lf 105015911211163) (lf 999920078253801626) (lf 3195157)) (node (node (lf 10805829783) (lf 14227767368) (lf 10805829783) (lf 10805829783)) (lf 5570601027) (lf 1603340847750594628) (lf 3375425))) (node (node (node (lf 73735) (lf 3408241) (lf 73735) (lf 73735)) (lf 58827831861283) (lf 1053962173398212802) (lf 1135037413930598604)) (node (node (lf 1269907) (lf 15704563818) (lf 1269907) (lf 1269907)) (lf 169328347742228) (lf 119311307415701) (lf 210015244632158)) (node (node (lf 32437673631771) (lf 17046683665) (lf 32437673631771) (lf 32437673631771)) (lf 8389107741) (lf 6376087639) (lf 3195163)) (node (node (lf 270361) (lf 139652204838996) (lf 270361) (lf 270361)) (lf 55531042021443) (lf 61029808365607) (lf 3342663))) (node (node (node (lf 630829) (lf 3449251) (lf 630829) (lf 630829)) (lf 3020251173) (lf 8707854109071898132676) (lf 61030076833871)) (node (node (lf 117108525703317) (lf 12482723847) (lf 117108525703317) (lf 117108525703317)) (lf 170427993604118) (lf 12617996332616565440534) (lf 3162371)) (node (node (lf 981886983952621714) (lf 102266661453876) (lf 981886983952621714) (lf 981886983952621714)) (lf 4228341791) (lf 140202699612375) (lf 3506473)) (node (node (lf 1368227) (lf 136354743648356) (lf 1368227) (lf 1368227)) (lf 1630279) (lf 136904835916005) (lf 3375445))) (node (node (node (lf 647199) (lf 3441023) (lf 647199) (lf 647199)) (lf 4228243499) (lf 14966972615) (lf 7449976913)) (node (node (lf 84022336846697872777953286) (lf 16643981319) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 136351858475160) (lf 136354006204568) (lf 3178761)) (node (node (lf 12684861589) (lf 125356540198966) (lf 12684861589) (lf 12684861589)) (lf 140200551833775) (lf 23622975520) (lf 3506485)) (node (lf 810742502000967812) (lf 127008023109831) (lf 13355929156955920744490) (lf 3211615)))) (node (node (node (node (lf 1597603) (lf 3457383) (lf 1597603) (lf 1597603)) (lf 162730271342600) (lf 113813212455107) (lf 7315693645)) (node (node (lf 1712273) (lf 1089608) (lf 1712273) (lf 1712273)) (lf 1482915) (lf 6107586627) (lf 25502392428)) (node (node (lf 1261025489527668744) (lf 14630469649) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 4094124085) (lf 139103053766869) (lf 3162391)) (node (node (lf 12819095707) (lf 15435874376) (lf 12819095707) (lf 12819095707)) (lf 6644359235) (lf 1603340847750348836) (lf 3506497))) (node (node (node (lf 1122439) (lf 3506545) (lf 1122439) (lf 1122439)) (lf 102816082665643) (lf 7315497035) (lf 1135037413527748780)) (node (node (lf 46731190509587) (lf 16912523388) (lf 46731190509587) (lf 46731190509587)) (lf 12416622757) (lf 118761551593620) (lf 1720444884026638398)) (node (node (lf 10404224882845128286226) (lf 102264782405656) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 139100906021037) (lf 6376054863) (lf 3440925)) (node (node (lf 1335331) (lf 128657222615126) (lf 1335331) (lf 1335331)) (lf 55531042086981) (lf 1612345298024710182) (lf 3457353))) (node (node (node (lf 1679505) (lf 3187075) (lf 1679505) (lf 1679505)) (lf 11068532865973856059428) (lf 6376005711) (lf 140203773485287)) (node (node (lf 7822122132367603810436) (lf 14227767303) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12416639127) (lf 122060287959238) (lf 3227907)) (node (node (lf 4093878299) (lf 119858847760436) (lf 4093878299) (lf 4093878299)) (lf 8523341879) (lf 140202699579599) (lf 3244331)) (node (node (lf 6778298403) (lf 136354877866086) (lf 6778298403) (lf 6778298403)) (lf 56630151028807) (lf 16644907236) (lf 3490133))) (node (node (node (lf 1433745) (lf 57349) (lf 1433745) (lf 1433745)) (lf 7449600047) (lf 5436465229) (lf 24696963152)) (node (node (lf 100615985504407) (lf 17046683655) (lf 100615985504407) (lf 100615985504407)) (lf 33539064422427) (lf 52232909840411) (lf 3195149)) (node (node (lf 1302559) (lf 138550679928886) (lf 1302559) (lf 1302559)) (lf 1144019321196298398) (lf 6778806307) (lf 3424567)) (node (lf 3691307043) (lf 1035945575865442438) (lf 130307900137643) (lf 3408225))))) (node (node (node (node (node (lf 548883) (lf 3539297) (lf 548883) (lf 548883)) (lf 30239724199971) (lf 12101424440460528091144) (lf 129758144315562)) (node (node (lf 1433759) (lf 1089553) (lf 1433759) (lf 1433759)) (lf 11745452199) (lf 663629) (lf 3080313)) (node (node (lf 6715326495144419672198) (lf 12080783412) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12819341499) (lf 12765570287405265141786) (lf 3162383)) (node (node (lf 2080595991) (lf 119859250413626) (lf 2080595991) (lf 2080595991)) (lf 21475344444) (lf 7181459491) (lf 3391803))) (node (node (node (lf 303109) (lf 3441003) (lf 303109) (lf 303109)) (lf 1400875) (lf 120410416439491) (lf 139104127639781)) (node (node (lf 1812127763) (lf 14630469637) (lf 1812127763) (lf 1812127763)) (lf 1532067) (lf 186922681647172) (lf 208915598770236)) (node (node (lf 6789122479188201341064) (lf 15436226662) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33539064504349) (lf 139103053717661) (lf 3375385)) (node (node (lf 8191210140627843104918) (lf 117661971955796) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 13624729795) (lf 129757943210180) (lf 3178821))) (node (node (node (lf 4899151881) (lf 3473779) (lf 4899151881) (lf 4899151881)) (lf 129205167055019) (lf 13758980293) (lf 7449960495)) (node (node (lf 46732801187861) (lf 1187975) (lf 46732801187861) (lf 46732801187861)) (lf 103915996881045) (lf 47834326425623) (lf 140203706269886)) (node (node (lf 120409073885339) (lf 125354526933016) (lf 120409073885339) (lf 120409073885339)) (lf 1135011022429913260) (lf 52232909938767) (lf 3522851)) (node (node (lf 6644097059) (lf 126458467762266) (lf 6644097059) (lf 6644097059)) (lf 125908377182403) (lf 128108608413863) (lf 3244363))) (node (node (node (lf 1679517) (lf 3441021) (lf 1679517) (lf 1679517)) (lf 15906250925) (lf 7449731143) (lf 140203773452495)) (node (node (lf 30238650343447) (lf 14630838362) (lf 30238650343447) (lf 30238650343447)) (lf 855785096552431766) (lf 136903762043093) (lf 3350935)) (node (node (lf 10805813403) (lf 138550545711156) (lf 10805813403) (lf 10805813403)) (lf 69823216705591) (lf 1144036915530023070) (lf 3457325)) (node (node (lf 6778363941) (lf 139653681234026) (lf 6778363941) (lf 6778363941)) (lf 56630687948871) (lf 59930565173323) (lf 3473751)))) (node (node (node (node (lf 1335429) (lf 3424613) (lf 1335429) (lf 1335429)) (lf 88859811120685952352403462) (lf 1663051) (lf 8389501035)) (node (node (lf 1187857) (lf 12080021509) (lf 1187857) (lf 1187857)) (lf 16040452263) (lf 5839167571) (lf 3080313)) (node (node (lf 1253401) (lf 12483436602) (lf 1253401) (lf 1253401)) (lf 103916399583387) (lf 122610245001371) (lf 3293455)) (node (node (lf 6375596055) (lf 136351925076026) (lf 6375596055) (lf 6375596055)) (lf 1597507) (lf 59930162520101) (lf 3277119))) (node (node (node (lf 1351813) (lf 3285391) (lf 1351813) (lf 1351813)) (lf 32438747488291) (lf 981897982156300482) (lf 139104127639725)) (node (node (lf 1220755) (lf 15435874309) (lf 1220755) (lf 1220755)) (lf 33538661720085) (lf 186922681532436) (lf 139104060407996)) (node (node (lf 7969822190145161576584) (lf 16644186232) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4094074909) (lf 1135028616763637916) (lf 3490073)) (node (node (lf 2214830105) (lf 128657088397396) (lf 2214830105) (lf 2214830105)) (lf 55530236715075) (lf 1062977070777794724) (lf 3162439))) (node (node (node (lf 237585) (lf 3375481) (lf 237585) (lf 237585)) (lf 1053944578930204834) (lf 14832738501) (lf 8523735119)) (node (node (lf 117108257235091) (lf 12080701492) (lf 117108257235091) (lf 117108257235091)) (lf 1396149973036613654) (lf 1540282755446358038) (lf 2081020)) (node (node (lf 837756402579759250) (lf 138548666662936) (lf 837756402579759250) (lf 837756402579759250)) (lf 1564735) (lf 69825364418591) (lf 3408169)) (node (node (lf 11476967587) (lf 139652607492186) (lf 11476967587) (lf 11476967587)) (lf 1026937276495052932) (lf 127558852591782) (lf 3440973))) (node (node (node (lf 385041) (lf 3359103) (lf 385041) (lf 385041)) (lf 8707709976289488486564) (lf 13893198023) (lf 1076488969238724782)) (node (node (lf 47830836371475) (lf 15436144742) (lf 47830836371475) (lf 47830836371475)) (lf 136901614280857) (lf 136354006221012) (lf 3514795)) (node (node (lf 10805813397) (lf 116560447045686) (lf 10805813397) (lf 10805813397)) (lf 140200551866551) (lf 23623090208) (lf 3391797)) (node (lf 125905692565667) (lf 118211393151171) (lf 13355938164705535475786) (lf 3391835)))) (node (node (node (node (lf 1597575) (lf 3359079) (lf 1597575) (lf 1597575)) (lf 819750800901554310) (lf 12175256455500821782594) (lf 59930565189709)) (node (node (lf 1187977) (lf 12482723845) (lf 1187977) (lf 1187977)) (lf 11879678096) (lf 6107619411) (lf 136904835801273)) (node (node (lf 1261025489527685140) (lf 14228267092) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12550758555) (lf 120960977551514) (lf 3227925)) (node (node (lf 12819112095) (lf 14362001480) (lf 12819112095) (lf 12819112095)) (lf 6644342851) (lf 1603340847750594596) (lf 3408193))) (node (node (node (lf 188423) (lf 3441009) (lf 188423) (lf 188423)) (lf 10994520702001000833058) (lf 1679437) (lf 1135037413930598572)) (node (node (lf 1220629) (lf 16643981317) (lf 1220629) (lf 1220629)) (lf 1387141674136010772) (lf 121510330671253) (lf 210015244632126)) (node (node (lf 50031738724379) (lf 17046839422) (lf 50031738724379) (lf 50031738724379)) (lf 68723570810925) (lf 6376087631) (lf 3244315)) (node (node (lf 88521290514576) (lf 119861129461846) (lf 88521290514576) (lf 88521290514576)) (lf 46734412161093) (lf 61029808136231) (lf 3375433))) (node (node (node (lf 9887797121271134814212) (lf 3473785) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4094009381) (lf 1695823) (lf 61030076833839)) (node (node (lf 117110136316053) (lf 12483354682) (lf 117110136316053) (lf 117110136316053)) (lf 1396149973036613654) (lf 122610110881991) (lf 3187075)) (node (node (lf 1286173) (lf 12080185396) (lf 1286173) (lf 1286173)) (lf 8523341883) (lf 122610245099679) (lf 3522857)) (node (node (lf 1400995) (lf 138553766936676) (lf 1400995) (lf 1400995)) (lf 47833655337027) (lf 136355080093924) (lf 3391829))) (node (node (node (lf 647215) (lf 3473791) (lf 647215) (lf 647215)) (lf 7449468971) (lf 16040714439) (lf 202317522370640)) (node (node (lf 84023517438318590189256710) (lf 16644104312) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1531963) (lf 1794139) (lf 3211529)) (node (node (lf 14832345237) (lf 126456051843126) (lf 14832345237) (lf 14832345237)) (lf 140200551833759) (lf 6913040483) (lf 3522869)) (node (lf 1026915284114751620) (lf 963883583311200390) (lf 13355938164155175485482) (lf 3318163)))) (node (node (node (node (lf 873787397950718084) (lf 3506535) (lf 873787397950718084) (lf 873787397950718084)) (lf 19864535076) (lf 120410416455883) (lf 7315693613)) (node (node (lf 1204243) (lf 14227767301) (lf 1204243) (lf 1204243)) (lf 1482899) (lf 6107586579) (lf 208915598770236)) (node (node (lf 101715094462613) (lf 14630920282) (lf 101715094462613) (lf 101715094462613)) (lf 4094124077) (lf 121510733455517) (lf 3211543)) (node (node (lf 14966579355) (lf 15704342600) (lf 14966579355) (lf 14966579355)) (lf 6644392003) (lf 130307766132933) (lf 3522881))) (node (node (node (lf 1237127) (lf 3539313) (lf 1237127) (lf 1237127)) (lf 129204361732267) (lf 5436448837) (lf 1957999)) (node (node (lf 46732801122323) (lf 17046683653) (lf 46732801122323) (lf 46732801122323)) (lf 12416622741) (lf 120960574849172) (lf 17114718431)) (node (node (lf 10404368998033204142098) (lf 10201137176) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139100906021021) (lf 8523604055) (lf 3522845)) (node (node (lf 2617548835) (lf 136353804124246) (lf 2617548835) (lf 2617548835)) (lf 97926090784102505085681668) (lf 1612349146650951718) (lf 3490121))) (node (node (node (lf 1286277) (lf 3219847) (lf 1286277) (lf 1286277)) (lf 11611234469) (lf 7449747535) (lf 131407411994831)) (node (node (lf 7822230218758660702340) (lf 14228185172) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 101717107859607) (lf 122060287959190) (lf 3252619)) (node (node (lf 2214830101) (lf 125356405981236) (lf 2214830101) (lf 2214830101)) (lf 8523341871) (lf 140202699579551) (lf 3260715)) (node (node (lf 29140078338083) (lf 138553901154406) (lf 29140078338083) (lf 29140078338083)) (lf 56630687899719) (lf 1925227) (lf 3539285))) (node (node (node (lf 1695889) (lf 1105925) (lf 1695889) (lf 1695889)) (lf 11142328850567594852390) (lf 5436465225) (lf 24696946768)) (node (node (lf 118208171548823) (lf 17046757502) (lf 118208171548823) (lf 118208171548823)) (lf 1414164371881812010) (lf 1558297154224275530) (lf 3244301)) (node (node (lf 2214846491) (lf 139650191573046) (lf 2214846491) (lf 2214846491)) (lf 1144019321196232862) (lf 7181492323) (lf 3473719)) (node (lf 6912532515) (lf 44535120453701) (lf 131407411765419) (lf 3440993))))) (node (node (node (node (node (lf 548899) (lf 3309923) (lf 548899) (lf 548899)) (lf 56628003266595) (lf 1477220814650114056) (lf 130857655943338)) (node (node (lf 1695903) (lf 1187973) (lf 1695903) (lf 1695903)) (lf 12819226795) (lf 663625) (lf 3080313)) (node (node (lf 7895918115861830975622) (lf 12214255633) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105016045559963) (lf 122610379350219) (lf 3211535)) (node (node (lf 4228112411) (lf 125356808634426) (lf 4228112411) (lf 4228112411)) (lf 175926021685280) (lf 106993846205060452603936802) (lf 3440955))) (node (node (node (lf 565253) (lf 3457387) (lf 565253) (lf 565253)) (lf 58827026571307) (lf 129206509461699) (lf 130307900350669)) (node (node (lf 5570224147) (lf 14630821978) (lf 5570224147) (lf 5570224147)) (lf 1532051) (lf 186922681647124) (lf 16980484317)) (node (node (lf 7969714099905612644488) (lf 15704342545) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723570860085) (lf 1135028616763703500) (lf 3408153)) (node (node (lf 1318945) (lf 119860995244116) (lf 1318945) (lf 1318945)) (lf 111063963566275) (lf 129757943210148) (lf 3195205))) (node (node (node (lf 79791760533807327459983364) (lf 3506547) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 129205167022243) (lf 14832738507) (lf 8523735143)) (node (node (lf 83417800140907063963435012) (lf 10200743943) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 846777897163456660) (lf 52232641372183) (lf 17114833145)) (node (node (lf 120407194820755) (lf 126454038577176) (lf 120407194820755) (lf 120407194820755)) (lf 1135011022429913244) (lf 69825364451415) (lf 3195173)) (node (node (lf 6644129827) (lf 128657491050586) (lf 6644129827) (lf 6644129827)) (lf 125908377247941) (lf 131407143297191) (lf 3260747))) (node (node (node (lf 1679533) (lf 3473789) (lf 1679533) (lf 1679533)) (lf 12684992677) (lf 7449862223) (lf 140203773452463)) (node (node (lf 47830836387863) (lf 15301640199) (lf 47830836387863) (lf 47830836387863)) (lf 101717107974297) (lf 119311441764505) (lf 3416479)) (node (node (lf 10537361557) (lf 139650057355316) (lf 10537361557) (lf 10537361557)) (lf 69823216705583) (lf 1144036915261587614) (lf 3440943)) (node (node (lf 6778429477) (lf 138555109113976) (lf 6778429477) (lf 6778429477)) (lf 98530627489893313900199942) (lf 61030076801099) (lf 3490135)))) (node (node (node (node (lf 1597573) (lf 3457381) (lf 1597573) (lf 1597573)) (lf 127005338427555) (lf 58829979623499) (lf 7315742797)) (node (node (lf 139273) (lf 12080685108) (lf 139273) (lf 139273)) (lf 16040583343) (lf 6107603027) (lf 16712016089)) (node (node (lf 18143619768341) (lf 589841) (lf 18143619768341) (lf 18143619768341)) (lf 12819325099) (lf 122060556427466) (lf 3326223)) (node (node (lf 6375858207) (lf 138550948364346) (lf 6375858207) (lf 6375858207)) (lf 4765294659) (lf 55531981545509) (lf 3309887))) (node (node (node (lf 1613957) (lf 3342703) (lf 1613957) (lf 1613957)) (lf 58827026554915) (lf 1053955576194228418) (lf 139104127590605)) (node (node (lf 10403111059) (lf 15436128358) (lf 10403111059) (lf 10403111059)) (lf 169328817643556) (lf 121510599237829) (lf 2089087)) (node (node (lf 7969822190145161560200) (lf 16912449553) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8389107765) (lf 1135028616360984732) (lf 3522841)) (node (node (lf 2214830105) (lf 136353669906516) (lf 2214830105) (lf 2214830105)) (lf 46734412128323) (lf 1892455) (lf 3211591))) (node (node (node (lf 368657) (lf 3408249) (lf 368657) (lf 368657)) (lf 1053944579064422562) (lf 15906480325) (lf 8523735087)) (node (node (lf 117110136283283) (lf 12214255623) (lf 117110136283283) (lf 117110136283283)) (lf 170428463505446) (lf 1540278906820018198) (lf 2081016)) (node (node (lf 981871590655615122) (lf 139648178307096) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228341815) (lf 105785658223678075989245982) (lf 3424553)) (node (node (lf 1351843) (lf 126459138850916) (lf 1351843) (lf 1351843)) (lf 8412670172895966150788) (lf 1071984270166769830) (lf 3457357))) (node (node (node (lf 647185) (lf 3383707) (lf 647185) (lf 647185)) (lf 1433647) (lf 14966972619) (lf 1144045712696787118)) (node (node (lf 47832446984211) (lf 15704342535) (lf 47832446984211) (lf 47832446984211)) (lf 101717040857240) (lf 119311374647448) (lf 3547567)) (node (node (lf 12684894365) (lf 117659958689846) (lf 12684894365) (lf 12684894365)) (lf 140200551866543) (lf 193520355377184) (lf 3424565)) (node (lf 125906229436579) (lf 127007486173379) (lf 13355938164705535475754) (lf 3440987)))) (node (node (node (node (lf 1335443) (lf 3408231) (lf 1335443) (lf 1335443)) (lf 1035923583015338118) (lf 12175328513094859710530) (lf 59930565189677)) (node (node (lf 1319057) (lf 12483338298) (lf 1319057) (lf 1319057)) (lf 1499317) (lf 5839151171) (lf 136904768684216)) (node (node (lf 1261021641035644936) (lf 14362001425) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 855787295844155546) (lf 122060489179290) (lf 3277077)) (node (node (lf 14966595743) (lf 14630469704) (lf 14966595743) (lf 14966595743)) (lf 5033746499) (lf 1603336999258325028) (lf 3440961))) (node (node (node (lf 319495) (lf 3457393) (lf 319495) (lf 319495)) (lf 10994736874783114616866) (lf 5436448843) (lf 1067481769849749676)) (node (node (lf 29138736029715) (lf 16644087928) (lf 29138736029715) (lf 29138736029715)) (lf 1387141674136010772) (lf 120960776315076) (lf 210015244501054)) (node (node (lf 50031738740763) (lf 98966247473176) (lf 50031738740763) (lf 50031738740763)) (lf 95509714816837451367415836) (lf 8523604059) (lf 3277083)) (node (node (lf 88521290481808) (lf 125358687682646) (lf 88521290481808) (lf 88521290481808)) (lf 55530505183301) (lf 1612349146651181126) (lf 3408201))) (node (node (node (lf 1286289) (lf 3506553) (lf 1286289) (lf 1286289)) (lf 7315234853) (lf 5436465227) (lf 69826438291503)) (node (node (lf 117110136348821) (lf 589831) (lf 117110136348821) (lf 117110136348821)) (lf 12819308727) (lf 119311441649815) (lf 3195139)) (node (node (lf 2214830107) (lf 116560312827956) (lf 2214830107) (lf 2214830107)) (lf 4228309039) (lf 140202699612367) (lf 3162411)) (node (node (lf 1351717) (lf 139653278580836) (lf 1351717) (lf 1351717)) (lf 56629748359235) (lf 15638249700) (lf 3424597))) (node (node (node (lf 9961593105864873607174) (lf 3506559) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228243495) (lf 16040845519) (lf 24696963180)) (node (node (lf 84023517546408279781031942) (lf 16912449543) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 34638710399019) (lf 52232909905995) (lf 3227913)) (node (node (lf 14832607389) (lf 128655075131446) (lf 14832607389) (lf 14832607389)) (lf 860289795624386718) (lf 7181475939) (lf 3359031)) (node (lf 1026919682161262724) (lf 1035941177349128326) (lf 131407546245323) (lf 3342687)))) (node (node (node (node (lf 1089541) (lf 3539303) (lf 1089541) (lf 1089541)) (lf 162730271342600) (lf 120410282221763) (lf 8389501005)) (node (node (lf 1543675923) (lf 14228168788) (lf 1543675923) (lf 1543675923)) (lf 1532087) (lf 102157552558725185994768402) (lf 25502392380)) (node (node (lf 119307280507029) (lf 15301640209) (lf 119307280507029) (lf 119307280507029)) (lf 4094124061) (lf 139103053766861) (lf 3227927)) (node (node (lf 12819095703) (lf 16643981384) (lf 12819095703) (lf 12819095703)) (lf 97322144410151951708749891) (lf 130307766132901) (lf 3547567))) (node (node (node (lf 1368199) (lf 3359091) (lf 1368199) (lf 1368199)) (lf 129204227498147) (lf 7315529805) (lf 7449960551)) (node (node (lf 29139004497941) (lf 17046741118) (lf 29139004497941) (lf 29139004497941)) (lf 12685058213) (lf 1761367) (lf 17114718399)) (node (node (lf 102815008792731) (lf 116558433779736) (lf 102815008792731) (lf 102815008792731)) (lf 139100905971885) (lf 6376054815) (lf 3359011)) (node (node (lf 2885984291) (lf 138552827412566) (lf 2885984291) (lf 2885984291)) (lf 97926681079912863791333380) (lf 13208364209366475784230) (lf 3539273))) (node (node (node (lf 1417349) (lf 3375485) (lf 1417349) (lf 1417349)) (lf 12684992683) (lf 5302214727) (lf 131407411994799)) (node (node (lf 7822230220957683957892) (lf 14362001415) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819292311) (lf 118761685827734) (lf 3260675)) (node (node (lf 4093911069) (lf 126455917625396) (lf 4093911069) (lf 4093911069)) (lf 8523341855) (lf 1144036915530088654) (lf 3309867)) (node (node (lf 55528357404707) (lf 139653412798566) (lf 55528357404707) (lf 55528357404707)) (lf 47834057990211) (lf 61030211084387) (lf 3359063))) (node (node (node (lf 1302663) (lf 1089543) (lf 1302663) (lf 1302663)) (lf 11879702695) (lf 663631) (lf 811091)) (node (node (lf 118209782161559) (lf 10200743953) (lf 118209782161559) (lf 118209782161559)) (lf 1414164371881811994) (lf 1558297154224275482) (lf 3260685)) (node (node (lf 2214846487) (lf 12482838586) (lf 2214846487) (lf 2214846487)) (lf 1144019320927797406) (lf 6913024067) (lf 3506487)) (node (lf 3691372583) (lf 40136939708425) (lf 130857723322570) (lf 3473761))))))
set_option maxRecDepth 524288 in
private def p2209013 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e7637c805497370cbc5ccc69f15a72b4c3444b9793fa21425cac6e710c22d1a5c9c48d1723030c2534b8f8772164a5c6c6e710c2281a512c6d514492e2e1ee84c89713215c55884a6970f030c1584b8587722e0e2c98aad09492e06115823309fe13f409a81390826103c50f4b7f954216525bec3550d711f0642d87c0868f0e8c22283ce868b0d1c031834496f702c40824b79889a0f225bbc44d079d2dd6022811a96e7270427289b296e3145c28784e3015e14840a64a338a4228ca5a5cb4b0ed92dbe27384de96db2bb43424b6b90721eea5b4c6090b492d9e0fc85d096cb2af456f4b638a6615b25b0c3d30ba12d7e0fc82ce96bb0d9458b4b5b9546213a541ca8302512d661ad86b496af07e42e54a83804a00845414b558de21f7c2644b538d362d4654d885e969f13a434b4b4d8b4a1a9c25b4b4b90c61d325a4c53d168904a645a8129165f2234559cab30dce1edc0138021165d2ace012802315652d1e197869e968b0d6c35b4b4387ba14f458b8b1394fe13223a7c8530fc5101643787de825304a4202868f01ce222417680e1110621f40128021003e088c3a686e70faa2b7c44e80d5009604aa202c0e711120bb401380210d2e13ac44e889915be121c3ea86e70f6e1fec20284c70ad504a645080e711120384441802500421d3c45e8129113a2ce43ea86e70e9a088a3a7c8a10e9e0a5c448474f81c20094010835b04461d2c3a787530de21ba4376886d0f2e1ef435b8b1307112d0659e88ac82530bb427480d514d204a425c855d02e206d259fc6af0d992cf654688a88f1b1c2c416878c967715f457bc3dd0b6d039e0738af711692ce6013802309592c4e01380210a6215a427183d316251c3e16583888dcb01dc372870e9663121c2b84b0b964e1aca3a8c815041b21bc3da40e7966203a4073820c8437125429984fe841b06cc010802302361cac37587510e521ba43fe87250de221b44488025052e2234585832f11721b1c45e853d0d6e15c4359835d08fe191c106821a95fb2bf42054b07960e12b259bc7d5166b218c3fd4b3387420fda598c8a101c2009c01180210366046c39387290dce1ba43ea87fd166229a4256889c966314c42b64b2f9132121c2054b2d85d21a5a595c1b302351d5637787549653214c3a74b2795362022592cb230d3d2a36013802515192c8e4fd876e964327ec3eb4b1f8c8e2c762ba85b6963715d42dd4b198aea191c2dc4b178a7a1ada58acafb0e992c4e202889895ef06cc011802115ed2c462b68b0f8d662c3654d87f896170094011802102360adc57f872696130a2c0454b078fae2c162b98b038dd21ff2580c79515ff218c3b64afd8f6e2bee431880a95f3285c3a54af78d12046c42b8af590061cb2579ca710ff12bc632386b495df1ddc437879295db1ba4428473190b61cc2575c6b708ce1ad2383c077027a1c1c399c85d0e652ba630c8a6c95cf10ac28a4ae5899211943594ae38c9a1aca56fc02700462b7a570c855149216e256fc48d09512b76190869e95b71dc410f8ad98dd61d4256bc5510852145a56ac63100d12b4e4278ad190c62182567c6e710c21a7a566c4e50d2d29ee013802314f52b2e50b876a95931b9c40b4ac78a6e1ada562c53109b922064408750958715542714ac18c7a172a55fca4f055d1dd63778774957b1f5455dc6e71573213c3444a9d953a1a2255bc68b109e2ad64318ab38eda0aca558c6ed0fb52abe2548aad901e20e43ec4aab85662aa63ed8aa790061dca552c7b71547218c3ea4aa1947e1dc254fc6470d1a1ad454ec84d153721bc4364a9994e2213254bc597152b29443454a9390a2214c41a4a918aa6138a547c3db0b6d2a362ba8596910320e442a487b85461d26150801c841b2204000887b00ee0834384884b0e912a2e37887829513009401182b29507088c5418750950f1d4c542c6ed0f792a0e37588550d192a061f284c908ce16da53fc7e310a621ca53ec7090f63212c3d84545892a15141f284c894f7123c2544a4f8d16293c3b64a79891e22723aec737105a1d7253bc327055d29d610182b30b7629ce3b58a7190de2052537c3b90b2d29b62ba859494d705dc296844708a21812534c4e509b9299e2d485a7089e0f2252dc47514b5299633384750115298e123860694c315dc30585ee94bf15dc30985ec94bb217c410c86f1041296e147808a94b32054437874a94af0c2c2884a5584760c5a529c4a507a60ea41d34a519016293e431884e949b03c40778a0294971df4524c8391035291e1578a4583ae16aa521c3710aba1b12520c14b0a2128fe375880e947b03a41684a3b8772129251cc203059d28de3ef86f10fa528d60f985aa943b00240f48a1c9467147c0344a31867a2842517c2a5054e0072516c6010c0e09ac224806894571c1c37dc0550db21bea514c63f0b71289e36a80bd144b1b4c0044a2388561812510c0c5143f002450ec0550da6216c37c4a1b8d160b3c50cc84d142f21bc3bb4a15909a1a12509c8150b6d2846316862b00d1283e2148a0d8aae143a505c3650d69282630c8a07865e1a72502c425074d280e104820b1403002403b86d710ba1c1a4ffc70700ed27f634d89fb8dd221924fcc3a30bfd27de07f84de93eb1a9c25e49f383de0a74161801d13e30f1425d49ef81aa12ea4f6c02b0156059c0a6807900d1) (q (ReplayFast.packedGroup 6 0x15b462dc69f18b32b443fd4c57812e025407f8c5585d604b2629c6dd00fa01e428d856498a3015c02d85530a5a14c4363892d189f2c0c4884c4d9252312e31f857d0b6d311e05a8c468ddb1bb44004c4981fe2dba623c3a90975202e0f38a6c8dbb016c02b86dd1016154c2944c45921a30e614f8908901724d43c1805b00ae14a42838c39121214c448a880b1221310e03d80590036181c14f82489883182c33b480b98561fe43fd86f10dce21b43ea880b1882301c4944c41988224841dc84a50cfe1acc2c9863d0c1217fa620c07b00b21894302829f187f0a841244c39926a14c461c4c3d8ba619c253eca7d00ed30ee61b884c960730ac58186849873244461587f9186f1bc44368b44986b1a1c4964c33836615b2618c203185130be06182b2985b080c2dc4c2b890e15aa564c2030d0216e4564884098530d6c5a28c27859e3096439877b90a61dea611c8731713214c40c4a5390ee2ac4252483f97121a2a3efc6410bfe24a23c1c05b00ae14ba36ec07d00f2159c02d80570a5e01e403e85610a0e13d448a89190a62231444386c7125a1e0c36e829d0fbd1b764968531118a221c36e890905461f7e00e87df0d111b764968531118a221c34487df145e1b723efc48d109a213c37886e70fbe1f5452984c88dbb24b4164848d0a6201ec02c890d04921a2442686dd0de2205441f8c231252181431289210c0e18f432d89250aea08242dc4c238b0a1a023c1c915125a01e403e856109ea246429881bb054a0a6c150890d0d121b764848905091a2304441884d109e1bc437387830fbe1f5426684c9094a300c04f80f1071e031400486db0dba1cd409e8909120a0d3c610c31b05fd1bb636b86ed1075307e02c8887039e07ca60ec7e710061dfa60dc7e110c6210251bc48d07ba0ee42648a37094930660d986890ada2c0e5818850982f174c4928c1584060882609c4051099304618d890c981f16944904c0d81d21332585c93512520e0c5854c0b891a1292604c6c71261301e32086b2961714f42bb860b0c822c2c2ca4c0586160532601c48d094d30064fe880c97ff1b1c4964bfd842217425fdc1b316612fe65868b7c97ef15dc2ca4bf5885e145a5f9c355158d2fc61aa8bef83660e1a407ca4f056d1e7654a85948dd7203c37587d909591bbe377879c97db10bc28a4be78c820eb25f1c8650dd220342ca4bbf926a0eb629e86b2870724a41d686e70e4e1de43ca86d5125a2f8c0f38905053215dc0f38905121a0e0c05a8be712322efc48084eb122a244424683b909522fae3e98be98de220fc3404bbf921a0e0c05a8be7177e24625f3c4e9122224045f2c1b316e90e0e0eb8097012a0b1c14b831912120d3c16880e1024a0e0c0d9890097c71b54349892c97bf182c3208675175f121c4884abb81d224024fdc9fb10191b6624386748daf121c33e46d595760eb2369c3dd0b75185632885b8875b0eb449686150dae1a2c42a86eb0f76213437887770daa079c4828861108224a42bb86d312020354173890912220a64340890d092a0d3c5eb891d05a20b3c49884c50432146c5f184068da70eb449686150d16215c376872d109a1bc43bb86d50942079c48281db108224a42bb88c111060a5c3408909092e126407482d300121b6410c8baf0da52f4e1db859297a3125c51246d98366045236bc6d5075a24b430a84bf03ce24140eb86d912021a2c42688570de21bb43bb872d0dae0b1c14b80b5121203a41698219022d2efe14b89090fe703a437cc34f05a11b5e18c81e7120a185425f86d50db224041d6892d10c22f4c36b46d9812e025403c88c501aa049414e829702151b5e5ef89288dab185442089290aee245424686808c2b0eb449681e7120a076c0f2880b0faa24a42bb8919177e2f9427382e717a2244448a89090c2a164434488510dd21e5c3fe88c11106023425684a50146124424780090da61b5c36a86d90df21fcc02a81b102c215cc2b6838708fa0d6c1ac854e97cb0eb40f38919177e2f6c1794be3875212f25f0c6090d592f7e4988bdd8c261a725edc29712092f6610185ba977f21844948bbf12622f5e309869a97a3139c4888b8f12292efe1d6892d03ce24143ea81d7177e24042738911122a0ee45e880b509592f562488493143d2f4604b8095024a0b1c07080ff067224244868a19869e1a2c50c82d0977f0eb449681e7120a075c2c48bbf17a20c645e9c339121a06cc346829710a22424374834f0f2e0e1a5e8c05b00b20b1c25886370d592efe08681e7120a075c5df8bcb86322f2a5e7c29b053a00725e6c5770c2a0eec2c94bcb83661a3442886e90f2e0e2a5dfc057110e0b1c14e80da875b202c4948577075a2efa5e3c77710de1c921d6c911077224542758901008a0eb41db8bc30b22079c48281db03ca21044948577090e1a04275890112322304441808d0932002436986d50df201540d7890112322f1c5e4c29712112f1e07481190e521ba45e2c8350cf92f0e2728911077224525e0c577177f182c2c94bbd90ba1b5a5ddc1b307152ee605f81af02292ede0d88a2b945601da5dac25507092ece07484ce976309541c54baf82321b540d6871101952eb607482d297571d442014a1387ba121c33a883110de284a5d4c1ab06b20e225d3c0bf05612e960d98570974703842714ba1836604625cfc31b055d) (ReplayFast.packedGroup 6 0x103449a80c30bea2a7c17b82b099cf01e444388c519b5338636e8ce101fe138c1f8887b910e231443d4ce580f2015c14f8ce385460532670c72d0d0613ca66dc4e302020a7c1508b71085600725edc01907e2041427147498aea18645c7472d8e5a1d2466d8bda99bf186434d4cdb973624c2648c63d0ce91d2639689310dba1d24492868509b60fc4427886310c2221c4628bcf120a31ec517890c979f221c4628bce8e9324243a480e10dba136c64889350d0e213466d886f0c7a1ddc362834d05a13376373890c99b70f4c48488551072206c10185bc99232424622c6470d0a2144429887316b11d2636e84dc8e5b1b7426e872d126a1b74378851b122a1a1442a88391036213c43187d5110e231464880ff0202136c48083d3188a24941f88748988b191c2db867f188a129a648c72d126a1a14426886f0eee242407082d106b62422396c6dd0de2146c48a868510ae200c396884d10de1ddc26e80e1192203fc48482d1069a0d3c63f890c992301e4462890119222dea66cc34d0711324607081b3022a31160618bda954f121c3f1c1b30ae51bc602b805b0a522474622892d0de2324448c46f18dba1f8c5538921188a24b444388c500b6136c26e86f1124a0fc41e584bb0d1a02d4054884f003a218c3b6829b120a313e0f382b28de31b743f1891d154e2484622892d189e24d426d83d309ba15d434388551072206c2db863d0d8a0b7c3784c4f8a6e313a66bc3dd19ab13242db8cd394921f9263cccc90f31311663c8aa712421f8c48e86dd00ae221c02d86a70d8e24d429b8cd5123229a46228cd309b60f4c66b892507e20f2c25d80a9023a31bc17480d899af2c7c61186b699ab31e448e86c7126a14dc66a8bae8fbf18f43ef4cd59002200c43b8c45162d334e62284db0d2e0f4c48e853700fa016c35b887310ea214c41c8819106e2c7c49283f10b82244421685ff1252334630586d6954f015c02d8aa70a592b4e5698adc9977174c2e54cb18d660f4c5894aa7922232c44968aa70fc6247436e8cd119761b1426e8c9b120203fc3784cd199621b3a65ac3f109b531161ad8355188932c6553891d196a24a465885d31222249431f84870d8e24d429b86b3199f21d4666c67b199320e441b4cb1954e32d449487e3123a1b7402c8057110e231402d86c70d4e24d429485370b4a33242e585a703a632c2664c8c500fa249459984db180e332448c4ccb8752331c4884cc990e60ea442989110f72331e1ee8cc3890e100a65ac07b00b2221c03e805b0c4a18042ff842d00360e8c124829914692a9e03d805900ae221c462807d00b632d449686a719861b1c33885d30b4a169c5538529078a10b43028cc5945e0922661c07b00fa3306363866e996b1a9c65a4cbf875232f63428b5b094932d63f186dd196a249448e8cbd0b4a170448884db197532f63f1805b00ae1b742948cb5124a247444388c5078a244465d84db09ba170405885a7039e007265dcc43123132d603e85af0fc6247436e88c5122232d459984db123232e624a8533196f0f746158c75099132d63418cb38bb21692658c9f303e52a9e03e805b0036073421686048fb71f6c55382b0995f0d5435a4cad8c162fda655c64707ba2c4c3594ca981d230341ad8c1d05a1329e50b87d28dab24a430586d517ed32961688a4d059d1c26384807699470f742674ca195a61ba264fc0b501c204923f1c91d00ae016c294852d0fc6139c2758919122224b4621c533160530fe3fe8c2a8fc7240464f892d09ca244448c86c7126a14cc24a807b00b2221c46284870ad61ff43fd880110a6218c40187e30fda21dc60684fd0d66301c484840d0c7a24a46218607145e30fa64fc9011936244264ecb0d0ad9326e3468851090e2c160d98b04993315cc64bc80310011bc6484834d0dba1a2442686f10eee324448c8c8b99161372648c533189d1b9e02d80570dce14b2374c60d0d351b9e4988c7f069a1b74462805b00ae221c2978a2f05320c444828517065e0e8c34f886110ca1b9c3748795109e1dbc1c382b1036602d448084bb09d630d2642c01902962fd263fc6dd00fa01ec02d805900ae31fc64886c712621b14296852f192e18e433689290c1a01ec4628059110e28bc15282990496241418b832f0a161a9443286e90ede203415882af016a32144908577070612ec1d48592992f24c436e88c500b601644438a2f0532322448286090c760cbc1e286a510ca1ba43b782b1055e02d40eb84bb192b1a3c2d44a5d94ba17ba643c6e7190d324649686dd19221b12649c3b91221324634488510dd220d431e8c8f92223236243867a991703841684c898856288c18a8516990f218434d4c85878a320e2d285c1074d31fe02c80570d560a641a54c65825e02d415846dd8dba14c44988c7f175e1fec373886118c9320604b809505da13ac6314c7f92622414197869f10c21b9c3fd8baf975e15aa592cb25055d31f60d98c0d18ea15b255dcabb05a131ee193869e98f3016c02b852c98ef0a644824c6595ba319263ac4050ff1314610182d28dbb314436e807d00f2146c2b04b978d0e18645cb4c738aea2f62638ca7110bd31be03c88c5023a02a40824c6d8cea31ae4368c6990de20c2633c6710bfd319614c890c98c703540974c6196a21a7a62fcb510d65314e5cb868698a3314462986cc98bb))) (q (q (ReplayFast.packedGroup 6 0x1db437589250c8e0eb4106411392621bac49286dd022618f432389350dce1b14486834d06421ca440dc86110c620063ca83848f7b121c3c1c6090cf91ca649886eb124a044c323881b1269044e10686eb0f061ca44928887118a244424383dd10022484089881510de20c43da8675199627ca089c6eb124a083448883dd1002248449887830e52221c462811310c6218434d87bd13e718242d589f3183d044e3f0811290db30042c9480192621864375892505ef15d467a85b682271fec4608097012a023444185bd0b6e19fc2bf8911090e30ac08984cf0a7624040708a4d05ee04b23decccb12221ef42438803107619ea394c9310f0608343758925095e13ac4808911090e0f74347872910ca1ee642987b90fab011420447298d36182430c8c0e82271edc3f087fb0812133c08985728dd71bc4400851b10da28bc375820d0dba1ca4215851719c21a9c64447299242245424684bf118a01f448883f507721724252865b0faa2cd4394480190da28bc37586f1041a1b744988a9f097e01ec02c8887118a01f448883f50b92196c4008934953f016402d842b0a2e338431d8c8890db1bac51786f1041a01ec02c8887118a2a7c498851b0c4a24542d2848d075212943e9886f10da2c1431e865b177d2a7e3758a2f0de2083436e807b00f2016444388c50d32244440089350cb61b142e486e7153e0dda400c53d18561fec40088631006218443b869b0d66182431e8b048faf214c3eb84a4975f18645d74bdf964212925e1c8530fad2ebe1dc89fd894a27f43eb4a2f8ba6248451789310c32016402d863b12221bac378807b110e23142438b050c7a2c2e33a8af1990e20ca517c9110ba6248410686f10a36245424683b9094a1f5443187fb0d8e1ca649a853d18551bae10686f112521bac51785d3124224442bb860b0e52146c48a848d1709203655685928e53182c2bb8931041a1a6c432886110a6218c40687290f721fec2c9859507520ee40f38915120a320425d8901090e30ac05a8045022e131c2044a2f92521bac51789310c1a083434b8af10dce243419086a110c2218c3ca8385069e24241758bbb12012bc6498860d126a14f45a98c06945f083436389350c8214f4359876d90da21bc3fc8bae8dd71a3c02b805b0dd614bc25789311252016431c876d0c1a16943738921121a0e0c2bb8be315b91e06429880c8edb016c02c86eb0c72083402b852f095e169458589208dd70834378851b122a1a3c246892900f601f436389350cde14f43208cb10b910bde1758908841b1b7403c88c512320bdc496878109d208342718b7b05c21bac492868f0b991bae3788cf70a36245448c82f7125a1e042748901118a1b7410684e300f22dec14b89050186221c66d89290afa1db449083830dd51db6462888700f21b74378891919ee0bdc496820d09c61e042748b7b10f60a7c5b883a305420a5c02c86a714691bae5e186eb0b2d08361e986f112321b7403d8887118a01f4106851719c20c4418a8a2f053231fc1f883a1120a24943b686710c0d1db648c82f7125a1e0427489010de233dc28d89150186244449489350ca215f424385b7102e2054431886f0eda20c4159867517be075c30485ab1241083636e86f1123233dc17b892d153e24243c0851b00f6016444388c500fa016c1d2842f145e0f24486820d0d4e2c12106c911090e231403e83a507ee016c21783d30c7a170432d85f7126a16944908a0b178621b410684028f030bdc4968cf70d8e246436e86f10f022a7c26d47bb90a61ca23c0c9350dba1bc448c82f7125a33dc26d84dd0a36025c04a807900b2015c44388c500b624241ad86a70f0202c45bd812f01be0a6414d89ed003a0e9428b4781926a2424070869105a21e043cf88790f762bc449247bb87a62454443805b07e224441e484870efa20e43dd84030772303a67bccf705ee24b448c805700b613942974cf799ee242449889190dba13740708cff120a340c486834f19d5340e37889090dba246426e80e109b6221c4628a2f074a145c1888c7f126a0d6c6754d0185de1a5a67fc78305ee24b436e891909ba33dc03c88c519022dea675cceb168d33f619780c319f72d1c67cc86510a61dbc1584cf792320bdc49686dd00ae221c02d852f09ca29a426d8c5702020a5c06c84bb074221ea67acc710d3533ce204886519e3214c3dc4cef82be15b2676c57d0ca230b2675c86519cf1dec1684cdd8f3e1e02662c85310e61ad2582c5ff0c0210ac0ea8cc485ef0bdc48c48518d0a213c431886110372b7466e472d8d061b4217bc2f70e5a244424384e712021a1458288508eef1ff43f142f790361b7427180e105ee2424342884d10de1ddc67382d1069a31fc1ad893499cf242427180e10df2243240dc6f10f06245436e8887118a01f402d83d310360fc41e48911090e1a1442a8839145e1eec20183b912422f3c6708517085e189460f85aa99c301e402b8c4d8166053240dc3d30de21e0c48a86dd00f2015c492868510aa20e43dd881b19c200641d28517122205342438403077224846738c4c99d318fc2db4ce78c4a3222670c8c500fa0fda17bc6f10dba0bdc54fc87b074a339428b42f78dba1bc448a878319c22494342884f10c6208c3b6807b00f201f427180ff1202339c494866d0afa18fc14f82df052e24345b886c5120a) (ReplayFast.packedGroup 6 0x12ec0ba84b691771b7428c88ba91cb0e8c1e088cc91870c9c30c88c311c32c8c34e48dd855200f401f82e491b300b401582c691ab010401f85d091a3131416948cd8bfe098431d48c98b5621760e6885c918b24dc17589509187079c53b48bb8a0e14741308068916f10ac2118507079612da453c1e7055d221e1a7838490fb25ac15082a30fe921be1e2886388560e9a130c5ff04c2181a42ec25d03e5216e1a788538406212e1678aef070921261018221181a011a423c1e514d9211641b867c803b228c00e4843913e2112420c893108520e645d8840905b22dc41c4807917e20b2401c8b3100d1fd644d88028fe3223c3fa47ed91161fc23f5c8af0fd91f9e45587ea8fa3225c3f347cf914e1f423e6c8870f9d1e4644287cc807700a401d403190fe00c2045c01f0f21012e014804a809300a40244047811e00cc0234015802a022a009c01301150046008808a803b238400e484591ba0072421c8d10039210647c801c907323d400e482d91fa0072403c8f10039200e46c801c8feb233400e47f1919200723f6c8ed00391fae474801c8fcf235400e47d191ca00723e7c8c500391f36461801c8103020400e407f80fe0072020c041003900fe01f801c807700ec00e4031806200723c8c87d0039020e041801c807b00f400e40558f220152004c79100111c8e3c887228e331e4438c40778fea01da370c7f50dc11bfe41686fe8dc720b437146df905a1b7a3e3c82d0f8d1b6e42586da8e3f212c38f471590961c5237bc84b0ded1f0e42e87c28eb321743ac474790ba1d1a389c85d0e251d5e42d87568e37216c38d476590a61d921cfc853073d1cee429873a8f97218c420473f90c61cfa0e4c8630391058e43181628f47218c3f6478590c61e12386c86f0e191e7e43787ea8e731e7c39c470b8f3e1c2a3c4c79f0f111cbe3cf872e8e87200c3a147a190061fc23b4c8030fcd1d8641c876084fb20e413e425b9072096a340c8490d011d9e42386808ecb210c3404763908a1a022c3c8070b0d127e3e8849e88871f2c22147618f9e110a3a2c7cd08850e7e3d0839e8e871e8c1cf427d8ed209f23a0c76704f9096e3b2825a8e7f1d8412d473d8ec6096a0e4c74103911cee3a181c88e731d140e4470d8e7e07220b1c73902c51c2e39e81628e071cec0b140778e1a01da37fc70b00ed015638180548dfb1bf402a46e38dfe0152004c6e300111b8637080088dbf1b7c00446db8db60022526c0351499280e01b8a0297b700545ed4c578aea33fa5bdc63f167529960208a6481eb00d407a40c980460322065c023019507ae01281ea81ef00d407b40f3806a03ca1f3c03907cd0fae01c83ea87d300e41f443bf804e0efa1dec0270779011e0108046818f008c0634b7989d2315a599c04116652dde0178b78891700bc5bb4489807a2dea04dc09b09110fd602083f487f301041fc43fb80820fea1fbc04107ed0f3601783cc809700ec02542938136122a06cc02b01b1037601580dc81b700ac06d40df8056037a04cc09905250a5604c8294836f025c0db41b9812e06e2024c03b0091296e0208a5a820b00f40824107807a041a084c03d0211085601f8214821700f408543c9805e0f220dac0970369085e01f8216879f00bc1e743cb805e0f2a1e8c02f07a107d601681f483ef00b40fb41f3805a07ca696c02b1a592efe2228bbe868f00bc1a34d6582ee14bc033834a9ac710a42874d61885218126afc3f30ba1357663586b49ab710a42ff4d59859e355e61286b49aab10a432e85fe904f20e44134d5383f20f4c2e64d519536301a6a7c2af0edf214c3b74d4d8a8e269a411c8631045352e31385ff088a16926a4c0b702291c1638280769a8f09ec13c82ce9a8b0da42a186b68e0301543fa87009a87151c6a0c495099134fe33f85929a7b2db441a4d3b8c1a1a7269cc3a9080534de2438c6d075920de41b88390ffd34d607482d3183a1342699c0e105a534c62ba89a88f1b1e3403b4bbd977a00223d4c84b0f511e9e42e87a69a5f182c4d64d2d8156059c06f4d2b87a61722694cc6b0ced349e074893e9a4b29fc6064d2396a21a72690c63d0d89347e10485810b71347632886b29a3718344d64d198a62136a68bc5530d8934460d3857095332a643424c699a2216da40acc691029345621383a69a2712544d34d118cfe133a687c6770d3a343656888328c6b01dc38286f28c6718cc03386348f5b216c3d64d0b80ca018c31b437b833e068c534437986f602141bc4d0987ba1a1460984d099df21943fe8cef0d3d33166368a0a9033331440c4d078a4a148c0344d0580ca019c1a14d03890e18fc306867499ff1a1c54c85ba99ef0c844c54a6794ce33d601785a899b715d45c24cd9869e0b3a5c1c48f170521064208680961300fc5844ccb805600bc25d4a3b891e28ea658c4e509712f8e0f38be31015324e47a808a98ff067c2714c1b8032303e00d82a8980315d42bb89d88e0b216c3824be395420aba5dfc3a3085d2cd63408c1b09912c16015802f0979214658289350dce24c4089885112592c1637381130d5e1b2a54fccd90d8928be0f189f386560aba430c07701e61c2c41687208dcf083408986f10a361b9c496476d869a1b12394c4a5155a165a373c921122a12346498cbc8227044c36386e68dd70ee42018aa509491b9e10689350a7a)) (q (ReplayFast.packedGroup 6 0x368c3cb894314d21dec71180e105a225c213aceff06aa1adc35a8aeb0a6e150c471891b04e92e9e2438e4684eb0c6c77e8ee90f2e1e543b78785174e0ac413a82fc9e2f35f428a4f158a621442789ccff025d3c466588eed0a213bc6778850e9e1f1a6436547158e2a0322786c5ab1e1721743024f0990ba169a783c0c518053c161f8882c9e0712142b54f0193c215dc4e94eff90f21bbc77ec3551df70c6c5f74ef986322f8277bc13509fd38c62048e311c8d3bd602284069de73bb428a4ef1833a1452777c2130ba13bb60b380ab01b13bae0b384bc9dd30c6c5f782ff1dcf1e143ca4ee595fe3a326eac0390066375446b4ee38c4a1ab2770c6ef07113b7e31285aa974f0c945d34edd86aa397276dc2250c013b661aa8ed786422fba76ace2109d23a344a84ed3920a004400a80130fe13b46087856c9d9f2d4435b4ecd830a029409e4ecb831e14ec4ff4ec983c60c8c5a58222949f293c1584ec78ee23b165b584029d87004c4164ec18f0a0bfa75fc68911e53af65688c7a84eb02dc13a4dd79bae032275dc8691d73325c2b6471b8e3603ca75bc09f0932133275ac47d0ae1039e011802101ce045a759c96d127e38844d24eb18ee62bd408b4eaf855e0c8c756c1d9143d3aae24c80a509993aa61e284b69c4313a47104ea7892602f42534ea594921d8a572c54b15c93a8e23284c89d43191c4af4e9f8c822582060c0c102353a760d989369d371f0c4ff4e998af615e45de4e978a7a396274ac49109262ef2749cde507e2299a737c7050e121b6c7378b9c9d2307441244e8f8db6061439a813c9d1b1de443882d10d6e2b160708ac49d171d3410e4e5d86363972744c5d310b6277a743c48d13813a161a7897c9d071f6c6014e818e6a1cdc36d8e6f0dc539fe15082a3100d39f610883f31c9939ee04782229cf30ee4252867f14dd39ce344884f154639ca73bc3950f9539d63828b9d077612b2739c7050e122e7473786db1ce3124c05e883e9cdf12441d784a49b770b446a38dbb01e939b61d485aa9cd702f42544e698ff630aa5bcc90912022de448c4e678772166a3aec13d0eba08da732c8ab0c4a19044594e638c822742730c5771375397e24885830ec939760618bef16020ac272dc23f0c01396624684cc9caf0c6c72ac1ab070d394e24687649ca30c94727c0c50561393600a8011007d17d62f7843b0be938362d485a503963832725c7330eb208dc18080a10279392631485aa9c8f01142054e458c36121433a4e4383ce2afa383c1e70b3509d613a87069c8311bc5df4e3f8f1221e271ec67f0946165a71dc1d903c62f52555c0c315562e4271cc3a90ba616a271bc4910926289271ac53101c229a2719c49d0db538c61c783ea9c5f121c32086749c5b248c4758a2a9c57079c7124e299776221c4a782eb12f9389e1fe856a9c4b2bec57f8597188e0aca711c4e71c4303fc26e4e1f8b06387624d87ca9c3708040fe8a009c331c143d24e1789ce12da70ac1d7173d384e5ce8e11890215aa707c5a90b4a383613481f286470c8c0f182ae8f5b1eb43d24e0b890e2672704c4871be1373e246887310ee2f0c3a78dcf0ec9381e59b84a49c0b325c2b54e038c8e2c3e5878c2a9c030ea40eb85a89bff1b7c3904dfd842a006c0e58a669bf731d46154df9891a32aa6fbca7f0d6537d637788789be715f466b4df18ba6266a6f7c36505a137b62be86511bd71f2c43886b29bd31c440644de788ea0fd26f2c5d30b91378e36b89a29bc30f141d34ddf8c221bea6eec0c90dbe1c5a12dc1e5063a08ac12d4ddb8272287a6eccbbd0e3a03ca6ebc7150df9375624384089ba7024c04885709ba326dc29989c2923b247400a801100261f3a6e7cc97099236f42b54dcd877e00243d54dbd8736116425384a5017a0ff421e8dbc9b9715d42bb89ab0cb626b26e4c5750aee271432d89c69b8f2b7c24684fd08be36ca6e2c79f10422e042f74dc38db61cd26e0c17f014a055c09d425b8c2e096a6dfc5750af636d26dec3bf0f4a1eb4512858107d136ee38f8708842f0a8410b4db99ae236de3e588709b6715ec2bc85750072129460183b9017a36ca6dac03908be36ce1f480090f6536c61dd84a48f8b1b6c3e24daf92b614cc4ac4dad934e14cc4d24dab9376196c4dc4da993fe1c4c0634da7892a13326d2c31b114d368e6d185370a7a26d26d1c9c10a6627326d0c23d0c05367e25d83a109bd36762ad855d0029366e1a7832107093666242847f1455365e4c5834f05fd365607484d09b2725dc30989729b23083c2e84d8f811211bc6c6c60704c209226c5c47308de0e9a6c4c07f010615826c3c041007a137a6c2c9471a0624f2235c46b013518562be86149aef35dc6c1c3550d6d35ee6bd89e50c26275a6c0cd71180e25da6bfc63f0bd935f60ce814c9af727946b989d69af3300430985929aef2d144b44d7590061f9c6b9c5770b2533d60168cf491f3003c45d88f89ae30d9435b47d5890e1f52639c9d713be31cc4be4d6f8abe11dc2b28085034219c42e084de9adb11dc3388563810a159a2afc563010e157a6b5c08300fe159a6b4cc1d05a5359e0d0810a83eb0b1c14d81f499ff025402549ed8c1a18644e848fd829a145247cc3c5085612f42ff82610a2a189c4f648f5928603a44b848f180360754216860691db23a429684b691d3) (ReplayFast.packedGroup 6 0x15d430c867507fa21b27d8c6470c3209dc58c8faf902a19da7d6c32715530ac455484a69f57156c33286c49f5306640824fa788c6063c4ff4fa585a209dc1694fa3816e0ac2514c57d14513e86009801500793e7e24b8bbc9f3b137c2398b329f3711d45994f998126023c205890e9f2f151c4db4f95891e13fa7c9c0c3149d3e460df8253046d3e3e05e86da9d63008c010812915123ac44444f8d82323e2e39787e89f13186433e4f878c3219d27c2c85f0f3e13f23c4c78910d53e0e09c813501913e062bb87649eff0e841e54f7d8bfe3dee1d2846d07e93de65c4874f1ecd32b60f38cac9eef2aa42544f758d66301c32389d8964f2f045938c069ee728fc3b14f71999219d27b7c0930cf50d9e1b3864f0d692b563178ad49edb39ec0f3891e9ed70ed42014f69963e26aa7b1c039006a133a787c57d0f95289e5138b9c9db30eec30d87069dab0d547748df50d6d38c602589671c623c3c1aa8f630a6214f44ac8add10d62b443778ed91daa24da7b1c3551ec61ada7b3c3dd1ecb16dc33f84c89ec721c45688adc9cab39544ff4e138c3e1a6a677c7fd19de384a7b0c6210d393d7e3a78bc31cb2043c6014f5d8752302a799cc590d353c3e7878e318096259c17a89650d9e0d5479985310a6e150c2a0853d12b625542438e31199f333c35a4e31890e256448188cb12ce18f432786410c8e1b944b087b31e3e10a42158e31126e3884274837909ba02c407e87f11da607540e982910c02099414a4e319e1201143cb8cf11c613cce1aa86b710f21bbc43a8cc91206232c446838507120c7c18e81ab12aa121c36b867b0c1218f432786410c8e19344b0895f13fe180437d885d0c3625742e985a69e471bec30d867c9e1306cc1c44ec98926027c41f4e898c3a19da0fec58103fa16e2740cf090c0138ee1d18445079538a62888d119dda12f2025c04b174f1a64366404b8eba24cc47d88bd13d61b3c18d8d110096275c0f38da50ee22bfc6648ad90f2a088c10e888717760e2c7148385008609dc4be894f034e06c42b48f230cfa270430d861d0df63b2a025cd110a620c6c49988fb117a012c3b5877315fe285c2028ab10f2a221c5dd838b1c520e144be894f034e06c40c1835119fe268c7918da3138214ec76587090e3e2e9c4d98ea71c76302c07983b5099e1bec1ff8ec8974f14c417a8ba709d6146c28880cd01a604b40cc814c80970c6c15781d903ae0ac405a83231a2214c449988fb117a2e9c4d98e51170e02f44a7804b0f2e1e543c98bc30ef61e1471d8e811e66279431285a70d223a244be8cff01fe13a40954f3397860ac405e8e51055e075c72f8be91d5e12942be83a9076a37c42d44e81917a24cc47d8e811b46270427a853f0a7604f47994f4b87ba100a799c2ff06a239ba71dc48d138213a471084dd12fa0f5607086f8809724cc47d88bd07160e1402581830ad20d4427489a3138214ec7658e6f0df62ef43ec83b507aa3b125d3c531174e146c6d184e509b6012c25d83d30f2e0ea46788cc31345344618d8d1113ae079c6d287710ed62bfc51f8ad9080a1e54111821d110e2eec1c58e29070a010c0fc897d129e069c1a68f2305ca27040708e59099a26cc33f849509d6165c4e683a91c73146c25b4d1186363ccc4d98d110ee21dac57f8cc9080a1e544438bbb071638a44be894f034e33fc4d184870cf618f479189c1091a13241e983dd1bca277a688c31b055e075c15880b51e6626cc5c3894f1c72279431285a70d1e1a440258cff13461e6c0978487192e344271cce5106360ac41578b87129e38ec0ec81d7017a0c8c71c87f91856268a71cc93311f622f47a58be90ffa15f45e189df1c72129271dc0b5063624cc47d88bd091a38ec4e0848509d215ac7ac804b926a2eec1c58e29129e069c025812e9eaf06cc0644f3386363d5c3b58aff080a1e544438bbb071638a44be894f034e13ac34b8cff1346174c09689df01c203fc79989c09eaf128418d893311f622f415880b5174e146c4e68f5703623d0c7adc38b1eb31bbc4024f5786460c6c7ab8f590ff21e4c2b5856d070a11fc24281ab06a228aa7acc79f09fa2fa427f839d02723abc242843b108a15aa7abc31b055e0764158849d09363abc36f84850e2e15ac06488051eab1bbc5dd4f539e56100a5d3c4bd097213ac4a78bbb0f2e33c45d34f518ad6060c2b94f4f890a110433a4e6d83ae39b27a6c48f09493d2e2b58485173a38dc512858317d13d262c186da9e8f02d45274f4587aa3cd27a1c1b10ad93d0605a84bc9e7f027c07a4ba787522e9c4d14f3d89ce12e279dc51b09713ce603484450a293cde1e485aa96472c8c63d4f35892e1322799c3dd09a13cc66158c5918f53cbe63d8c590ad53cb60498d989e5710143da4f298ba61a5a793c12b025a05b40da4f2585d62d3a790c3d31e3712342644e4b808a3c823aec75d06aa0c6c1c287970f2a1e4c3b7878515360ac4157832305fe1adc35a8aeb02b207640c485370c9e1904471891b1c9627fa3aecf1b0eb93c8e07f84e90259315607f84e918a91d7627a8d830a860d5418d86b5070a193c32087970f2a1dbc3c2832305620abc17f82fd014205640ec875c9e43391c20483ab07d53c7e2ff8f1d8d4e143a13ac2751e3721e43778f1986aa3ba618d838484eb09d4367835506361adc1c285310a6e)))) (q (q (ReplayFast.packedGroup 6 0x2c13a882d2036213450b82d11ce2223c14c834f112d3526007800d001609d4416901b109a285c168885715ea1014017802b199612f47fe88390a361f3c1a7849d0fa20a643f8902d0a66007427387ed03663522816c00f001a002c60c84cd1116139c00e4ffda0363ff4427501f805e00ac25e901b109e2b44007800d001600b42d586090d4e407a7fdc02f005a3fea725c31b1c9527ce0f489f2a05721041aa829f0fa140a61228600a04f00bc015800f001a002c24a848d0f9e210c812c51b0979408e1ad82cea0432a8c3e5858b094906be0d78572a03f1a6c41c501b801e003400582750d1220b280ac1e70f393fae0d1819d062d392e1aa800f001a002c13a882d1a8b1a2442c86ef070933d607081a702492b16007800d001609d441688d98366224e1c3836796da1e5a13acac5111e0a5c4498cf511b20a6402e805f06921b1c45f8897069e0c6413a8feb113e12fc442887f070a216c3cb87950f261dec678878515360b4417f8a0b15d635141b380a51b761c243d8889b090e392a809ca850f3533d634882751fd6227c67a88ab158a223c14b88930532225c1a7800f001a002c17690130fd93ff65688ffca027226c7848487008a0ee43cb8af199e2102a562c275158a222c27490130d222bc444d501380ba00ac0148ee5825e04ac07e81b495e309d47f5889f001600340078af11072121c562888b09d21b1c45f84bf110a21fc67a869711560bac44981e706b6404c05e80c51dca0abc19590151012204c57d8a170dde20cc16883890cf605fc3268dbaa02b079c442887f003e3b6480a8a6e9ccb15e42bd8a24958b002c006800f15e220e413a8feb113e06cc06186c7117e00bc030802d1136121c80d88ab1e6e16a43048e650d1e19d4562883aa03709d47f5889f0186404e80e889a958b2bd464b8115158a15c27bbc1e7077229bc159867f1eed4036101821c95e3003c006800b15e21fd2800c6191f992bc680d901304ea3fac44f805d005600a457888ab0d224074061900c95e309d47f59001001e09d47f5802d00c23cdc3048af0a03b0ee425687dd0eea313a80dc68f2027404c3b788651ff940562bc857b143d404e67a88ab065e229a807c32f0561238647082b0a017219434e4e6983ce371e6a78c958f2e0e1213ac8a300ba00bc0158029001e00340058dc7192a20e48058e6904ea12ec355889f11b21fc480c900d91163fce097812b032606d213ac8a3201e22fc005800d001e325441c900b04ea227c2469015115e226c61587fd0e9e13241e9900d1fe6404c4555015801e0034005889f20161fd465bc48d196d09d62758274a01b402c2e4863d161d40265868c2a84eb228c005800f001a371c64a88390a361f3c24a900f117e1fb48059015052e0a7c3f88275112d39a6451800b001a003c64a88392016371c734851b199613ac3e7869511361fb424a8cf51156406c3f087e90f9633742ba8577115e200c80683d307ea19742e581f905b24022806c6950b9a40340fc8bad1125406e007800d001630345c584c9108222bc1e9900c9cd3402c017802d113e123435385ab115639a444d501983662e4c80bcb370ad940566548892a0271234734c3b9094a2a8c7344ff3913e12340078061005a162479b8ff3113540461dc81e70e51403e005800d001e32543638838a01b0b6434a85cca01714f436388be992b371c02e800f001a018400586990a5e332c275889b0fda32544558619090e1a6c4348c970fc5402669a8892a00f3ccc6154c95805e00b464a50059d4e07a40f080c520070eec1d98a1e9b8f002c006800f1b8e20e44518b05113e12347fe886510ce2f0c66484a5200222ac1dc87f4a003003c030802d1e6e18247ffc6d711353ff6007800d00162b743e88299168e1fc27fdc6090c3216ac4554ff797d2217a6e3cff70d8e22fc451800f001a002c7fd8dc70fe13fee582889f1126123429e8ca9111600ac014829905da35dc43988770e9e325c72c80e11fea04926e3c6c7117e228c582889f1fee224c246853d1952222c02e802b0052003c006800b1b8e1f3c7fc8ffb024a1a4c0934ffb9ace042c0cc85109ff306d40c88fe70a21371e29e848d10fe007c5a48dcf10e621c45e1874f0eca1e8c6e384c89fef1b1c45f800f001a002c14b829f0fe21d7444b4ff5834e15b27f9c00f001a002c4558e650ba618943f58df311653fc623785149fdf066c1bb4fed911e0a643e84feb89ca332a7f4cf59070d3f9e0cb81b49fcb06d40924bf783d22fda7f1c6290c4e01a27f0c2030afe0b4c07786da9fbf133c7eeccd30b753f6e10183dd008a2ecc3f28ad904413cae1ee804517663cac2044fd987c60f945004fd7867e0d040344fd5869e0b447e9ccdd0d013f460a285149f9f123406187db09513f361978be29f970c8442d4d3d9a7a19d2138c271038608d27e4c32f03ce353a7e3c0ad054a01027e2c5931f8719dc7e0cafb10653dce2bb8f7319593efe19981ad07153ef61688fa506b21c127ddcd2916f93ee67b985929f6f15ec3b24a1d83c228727d9c57b0f95063e30c85750c8e063c7d785b69f6320d433b418f8c322bc40c74fa780723e9a0c7c6471f6e1acc2318fb300721ad47d8818f0aea18647b786e50f6621b4231838f0a7a0f9a7dbc61916a53ed627284da9f673ecc30c8af09f4f1bec7d34fb38c8e) (q (ReplayFast.packedGroup 6 0xa284ac6a70d73002c01e8041214220b43428857192e1ae484a801ca143427c35c801ca13f002c85046b98fea002c35c851b0f9e14cc24a803f0082121c61587fd0ffe1d3c6648b8b0fd6426e2e88f178c7a19ea35cc00b007a010478b87cf213e1b1c40390a3211e426c27185370d7200744398877092a1d3c64b87f50992002c01f803d008200ec1ee84870fd615c42e681a703661a3c348812d0fd9427e41686851e2e215c64b9097003a1f3c7fe87f49e73111421642b984be0ae278bc00b00fe1ab484f87cd21461b1c35e882d11aa1a144278aff214a12f479c90a91fae0d042228f169e73002c19d830b067a3ce2854c82d0d0a213c57f83190fe20abc0eb8d050796429e2ec85a6a14b0c6405a82c105621fc2851c00b00fe020c3678567214313946c3509f8a22295c84ec1690299426e1ad902a953b2a744165099849e09b284bc00b007a010484ac4e316de14c43f68bfb0fe9424e12e8248a11f002c84750918cb61742847c63d0c8e23543f5454d8a9a0d7c35d508d8a7a15aa50ec3bb07662872844d0872111422e26784630999422670d821ca10f07940ed8a1ea10b03a408a4b5b96b612a2841c48d1647030c5574a77964629da814cab51c7a1f2a7bbc65f20512abe1dc8aaf1eed2d5e31e8b56a1030f7483fc4950a66132283ec55509b941ee1fb84e2a0f30cbc157478d8f1a0daa83bc1e5043941d618d8be2a0e71a144268a9b158d41c6199869ea0df030c81a506b892a41aa836c6510d6941ae2a384cca0d3151c35b5067865e2362832c4950a661332831c48d0f95418624684cea0bf143c82ec4770bfd416e33085570d8941660d980c30229415e40a867aa0ab2dd457a8752a0a718fc828c32f1a1d413e5688794a09b1a34825c8552093332433b50478c12411634688552087332436b504184ee0e1281fc1bd055d40f624987caa0771e6c81ccc97154d40de5678794a06b123c253503395362d22818c6930249409e0708e4aa03f0cac1c2501d865a06c4449501b89ce12ea7ffc2f102493fee12286069fdb0a3c1bf4fe586b621e47d6c6ef065e0e1277cc35901e20b42756c1e31d59393e1968e4e9d2b152c1ec84c89c97069c0934d358c821ad2665c1930215304e2998c0c8fb7030c3ed8b9295c321945a34acb8186407245fc3dd1a6922ce16988ab942e1fe244bc64114c1222e10a85d090ff028409d478b8d12304c26742758dc61e2a030c2d115960ac202fc3910829017666e82d28057123c015402f81e21332016ca1705a500ae0618fac80531a1c00fcbe91099003e1018ae10d0d003631f857d1591002e00f901b10aa33244278aff001e0034005806110820a5c3f8829f112e00bc0168da51995007e007800d0016018442082970fe20a7c44b801f1c9622fa00fc00f001a002c13a882d2036213c57f806110820a7c44b82970fe22e7c18d805f00ba0d0c31e802b10b21bbc42b8c971ff621fc017801f005a3a5444580290d8a14c43538f430ad615b42d59031035622ac45981e90c8a3cb2014c00b001e0034030884105ae00a274acbef18322f861a68b058a621b1244fc3531cad00ae80d884f15fe002c007800d00c2210414f8897052e1fc4582889f1ca23fec02f805d06862f8480d88590dde2154664884f15fe002c007800d00c2210414f8897052e1fc443f801f1dd20c8c33e835106a63cb2014c00b001e0034030884100ba00ac014837505be3f920afc38902be0e12666cd470cf52b1621e8c0a9137223c1c3815d1805223e0b08c0280c3003c006800b00c2121c3fa48859df20e12030d01b10ae325c03085730ad6060c0d8901b109a285c42a8cc9110a21fc017801f005a19ec33e8d4708ce18244ff85ab0df6186c455406180c2406c42c86ef1fda0e12030c00d0016003c1ad88bf00c20d341a787d105321fc41ac83570d8a18f480d88551992213c57f8afb109a00bc016889b113e2b1423f888f199722ac2d586090ced2b161ad88bf00c20d34362863d115e406a447c88510fe27fc382888e915f333442a489b86b622fc7fd8061069a1b14007800d0016406c42b8c97109a332c80f88ab115e2fa4813801d09ce226c55387ec915f003c006800b0aee15d4401865b115d223e447888510fe007c5628e990c3a186c5f48b9d1d2a031461dc1e105652b16447887f003e3a645f4859503c23a52030c061117e14c461d901a80c3003c006800b005e00b47ff86090b5622ac305806110050ae6184824880c340c418c82c9001e0034005805d005600a403086bd1fce18042ff830908de10b444b82a90ab2154c1a782b902162b14092888aa0633fec00780610d5a1af42ff846f0a0e10b27ffd01b10aa33247ff4fed801e0034005831d06563fb2817c1ab0ad940b66a386769ff7002c007800d107240b43e882990fe2406c4278ad11ff6281a816d02d10ca2bb480d502d9ff6228e190869c911f003c006800b04ea20b44478841052e0a7c3f888970d1a213c56888a318f620e2451c00f001a002c13a882d0d1a215c64b884f15fe223c42082970fe20a7c44b802f00560c6c7d182b1111602f44218ccb097a146c273889b0f9e228c7fec53318553b262438572911f003c006800b111e03bc071801d11163b2442184e719953b26007800d001609d44168ec9111d352605e82b0911f352444f800f001a) (ReplayFast.packedGroup 6 0x2bd45428799106a046c723840917763c2433e867b02c20edc12c827b1f4d0e0e0fc83830b9616243dc85da90a315ec0de8594905f23040468659905e19623dcc7b9106a44ac3ef89350c3230223dcc911090e07e41c185d107a61ee21c1c7df126a0e0c48489110b12214431e865b1252121c30586751e8220d289cc01b07e93d060228577090e1e043dd8cf115da430c7238687122a0ea449690bf123203a47a08116870724442c488510fbe24d40d98045227218f432d8929090e15dc33d88350f021eec59490c30236088c48a80b5070612e289cc911227224b402287df126a07e42e883d3090e102467886c7106a3e2449851398d1a213c57f913780f601e403e8297053e3b4c6d2890ca26b182c82451338f961f82882c577220944c600c80d8a25f01140d984870ae21ff43ff8b2919e233241118e470b221b5a75ac43f0ae5150e2a08eb486bf150c1af86b6a25b1bd402351298aea16e2887c5370d6535765a38ed28fbf1f7c357829f052e38c44864c8f8c3a2e7240cc35b0aea080c40c85b88fbf443c3ef87991992323a3efd10f0b121f7c373890906b60e1418c86ad0c123572887c7df1212443c43c86ef10ea33242c486e706b62214895510f8b121f7c373890900f601e403e9127123a44a42bb8b45125214c4887512992121f7c31e85890dce190449491290fbe1624373807b0d5e01e403e8ed31c62079c486912d0c020c24356512d8c12165457d883322571b5c488512980f201ec03e9127225a24723efc9310c3224241ad87df12523c563208d5c8fbf01e403d807d121224c4895891d225e0d6c2c488511aba18f43ef8601085644a45a98f15168935766ae8676a25f162402c805b0c75314e629892ca25b2d142988ce0a2572d4c893512980f2015c8948017048e0532894c07b00b21f340a58248a24f14dc5a25125874a0fda891c27913fd23961e288e498d30f7463451218ce2180288fc48d197944761da84a49fcb3f945a2511b812e025402b812f025a02a406f51198c4219da10bc21705c93a8e2338ea295cb101454d8ae4a22f0114111511590e621c45e18ad121ba1292889c3a916d144460618b21968e2c8481a4ce18a220a64670421f83ae087a887c5110a1e10ac0598ce1221b0a943e6445b88b6119c33a510b86b628f2884c42b0a1d441e2ed85c8a20b182c3ce46f18a361bc254cca9916f5440e54c85b6a20314c461550ff957a40d287ec6130b2921b630c886c93fb18344fe50fb9c0a21da87cd04f070d43de0d98c9ca1eb052c28a50f39a0620cc56886e8a1e3121c1dc86751f82164a877c3b910d943b664b8c2aa1d7074c10a50e983f6408a571ca9b15c5439e4ff83310df543961fa85c8a1c734ac26450e18752169286fc12f025a02a408550dd87522da434d50db8a1e247286cc0d50971435e31383c30bfe11d41d350d5864225a25bfc1e716fe3692869c60b0bd943464b4899119da262a867c17516ee006406d50cd869e221c773cee705f9432e1238604905f1b9441750c9854a0a9c4204f6594e210147b250c7828a05e2862c7a110ed430e3058b8ea18315540a38510a17f139425b50bd88a205dc0344e33893638ca85dc9090026004400a8840a1730684082459b804e00942cd458d8b1a0aba85bc36514160b3c31e8b669fe33fc428850b5818a3d0c59b8c028f8f105c3e38736a1672404009801500221fb2858c485211942be0b980d8a15b18fc4b050ab9dd2260a854d095059e0b4410180e9128d425e4af895110b6254a84aca3913713cd61c78f34a00b0ea425e80b502360ffc4884fd78c121ab418c838a8017002c7eb4fa180163e8256ac00b15a93f8e0058fe29f8f002c7e34e7d801639f2726c00b1c99020600580809ad7002c6b548bb801622ea03fc00b00fd00f6005803c91bb002c46e40838016020a01fc00b007d361e0058d868083002c02048d580162352683c00b1a0d28ce0058a32946b002c51a4069801601a2516c00b145928460058a109463002c5184d898f4a0efa36ec5150dba145a648c17702d60c5a579d00518051ae6005803f008232442e687eb212e36243f387f50d7220b484f84eb0d8e00743f6880707ba121c0d9853d163e2bcc2b846b98016425435c8d891be612f401f8041192217343f587e70c121a144278afb2152035c40587f0a153002c01f8041192217343f5868510aa33243fa86b90c121f3450890a91005324684b868f001620b46c486b90c1200fc020868510aa33243fa85d5090e32442e850979b12425435c84b71be7113c1e54a95952a2f026c4c00b212a1ae401f8041010618943178803085e425c416909f003a1fd485584b71b12167428785cd0f9e1fac24a85330c7e37ca855c00b212a425c41687f5213e007435c862510061f3456a803f0082121c85584bd075216742e687eb19d315f41ee8bab19d142ae25980d7214b1a3c7075097a14a425c6c4c00b01061ae4312862f085e1f3456a90951b0e12e40b385151b11425e00587f5212a1ae431288030c1200fc020868510aa332484b84bd0b3a17343f590a98c7e1b6284bc00b0d721a1442b8c970d061f3456a80d3212e13c2852c00b212a1ae431288030f9a2b5401f803d0082138c00e87f50d0a21545248b7b0fd617342ce84bd096e002c01e804109c61a0c06984f0a147151c35950a18aee))) (q (q (ReplayFast.packedGroup 6 0x31b45f34c1780b2016c17389210b4a2de431c86f10b5212f416181cf1c1d2f26496805900b62de431c8609097e01ec03c807d122a12343428855109a332420286750c7a17241e983f509920e9429885331e3a2472396c09505ce248462985a4812f121c60f409585ce24843968919012a24b408985d3124a0f7460b8c530b5607bc67080970992123448a82c30979025e03d80590fca101452480971791338603d807900fa14c42998ce11239314e243860916f224a460fcb7b17122f1260bc095125a1cb448c82e71242174c4928b6d126a016402d8c1f0b562de436386389793121c4188b7b12523c5c3004b6d87ba121c29e864715773d94418867a812b1cb45b680951791025e14c8248812b121c02c807d012a07cc344801b039621541fa8cc92135025648c8097012a01e4342884d142e0a5c4848299053a0b0c15d890d021604941a78aba97930b9c49090470b552de617389210c1218946294b6d8d061762396c2e712420164243872d125a174c4928b6d0ffa20d45bc867d0cf6182431e863f146a16ac49481cd0c012b6e0228adb185d2de62438b790fc624025bcc2e71242025c04a82ed09d204bc33e8609058616aa5b6c72d125a0b9c49085d3097e083485f8b6d0ef62ca45e482e712422de45f2c901008a305a5bcc2e71242174c4928203012e025417684e91a6604b25b6c77b0f76245449284bf012e025402b807d16da080c67282d312020384274812701be137c00c83f696db01f403d80791da62de40618be48e5b2db43964c538d4624c2396cc390c1212fc10682e712421cb435685ab03ae0c6403d807900fa0afc55f8ed2987320d436b481ba23a0eac75746a38d46314a36ac32711c11a8e61c891500f601e403e86d5002e006405682a701620a744868ed3064e1a8c432876f10362e1c480481b85ce248404b809500b20494093869503e6299a36ac6d50532243434d886b0dde0a5c6cd89088dab1b544808c39122a01f403d807919fa3b4a36ac07d00f601e47698a0710ca2f0c3b78c3900ae037c60f807d00f601e4769891500b61a6429782e71242025c04a900b0daa0cbc5038a2f1c9e0abc15881d9017a206c09384e90d2a24647ae85a8903721a464b89091182023403c88830242042c40d835706b20d3c48682a50f9a0e345de8a2513fe2e7423d856b00f601e403e85310a6a136c48e83a50a1d1b5602b80df012e025403c86d4a017043403e807b00f23b4c460808d11060b2443d829f16f20e34486848d180624441938ea7018a447475746d5a2361b540924dbb972a1f8261bcc3710bd3666193869c98df044c298853d123232c4272869718de29a261ccc3918a523464688c0c80bb017440f4ce58406011464fcb29044130e64888c391202320624381b30cfa31de64c883a987301f403d807919023b4c4888c11890e2e3633e87df971a20ca26bc57521dd0e0e2468bae866f332433e42e785ce044c26b838305820cdc30486ad0c3224c219bc33709ae0a6448689090fbe24d417386c71262241619088a3105f413c44346e7874a36321c1c38312020b9c26b82ed053a0cdc04b809500f2049409786d589d2042a26bc7df126a0b9c36389310c3201f403d807917fe3b4a19bc07b00f201f414b8ed3226e1dbc43282e70fbe24d43638a0912610b9e19b890905ce24b4342884d080a213c57d83831202025c04a807b00f201f426b8125025e038407f86d51232419448e887b19ca10ac36e44d7925a01f403d807909ae3b4c19b89090d0a213c57f80b5053e304415844d797920cde19b834f121a31dc3ef8935066e0d3c486892d05920b9c342885515b2213c57f8afb0706240404b809500f2079c656821d056624a40fc8203016a2494092812f0cb6174415384d702150cde49682e70d0a213450b884f15fe0e0c4808097012a01ec03c807d066e3b4c0f382d1193e0aca19bc6d1125a1a1442c86ef070a0c645d482e7109a285c42a8cc9109e2a8c2c486e707062404460808d00b207d435680b501aa182448a867d0cee11742538c03092636ea173c92d0da21a144268a17109e2bfc2c486e7066e24341738909069e0b3c48488590dde215466488c1011a220c44381ff06320c7418f8ba90d5a36643c142e78706240403d807900fa0b9c6d28ed2866f30e417a892d0fbe1b4434288590dde215456c8cc90b121b9c1c188c1011a016402d900b120a0ce435686090c6e19f433b86d70bba11742428ba9066e20bc38282030de641de0238220866f1b4442c86ef10aa2b6434c808d11060d5c0ff838502be41dc13ac275066d402e16482ab05e10f861f085b6a00b3cb433e4fd7816a0b1a7d3c0d5097934fe1238600986b03845484bff865e3f24805481395462bec4094383870628fc42a87df126a2ffc3638c3497ff0e0c51f886700f601e403e89310c322ffc5048ed297ff06cc14c8297121a2424190834f21f21a721c1c383124a2ffc4988ae903ce241414b829912123f2c4864bff8fbe24d45ff8d3f0706249434288590dde215c57a885514921624373857503663f5c536859307523e9c2dd84bd016a086408d4fa7836640127a0c591056d34fe48a868510aa2dac48884870772391a1c1c3831221204e69f84a48f73204c3aa821c87070e0c3dc4c09877221b23dcc1b3090e02344418045225e08843a98ad91652) (ReplayFast.packedGroup 6 0x2844300516180ae01a4519841f0a1d0c1e02b833d06760c1c0348a330846144a8afc47122bb145c548850f22b705ac6de51598d0a25e28abc0a9020945561ed847d08111ee6101857503ce1ee42cb51538b9a17248a8c28d04293d4e7a984ce9e4724bc47b88b904063c8c14c898e9e4715d45d4838502be0b3c18e877d199229242dd85b908ca192c7968f2313fd453e1ad86baa29b18142ff82890491452e02b8013002200543e85149869e32928a3c7130e3945161438248a287292443a86470759450629e8caa99a70f745bd8cd309a144fe23683a5085944f615382a50fe144ee33386c49b7b06646de51378c1a2582892c1a3224944ae1908952a24b066c288401f8aee007a88dc47f0ce944361ba83731da543be2be85eca1b70cc41c2487f8a0613f40c4887ea1af0ee4436867f175d317e62f869aa1a738c44a94c37986e1a6a861c5591da542b661588130ff5429e0d58f2c96a332bc5a888a2a1372a6c65750938426172a843cbd710ce33243098676a02f194440c500b9b06254a7ecc8130f6d3ea6223842e9f4314cc2b54f5d8aea3abe30c848d1d273fdc34d4e9183ce261a72bc9530642425a726c19f06ed38b628b850f02d6053270dc0630a5d36fe30c89869b7b02bc0a64db592a224dc4a98db3869e3b5a6c7cb4712b935e64cd8cc38772330a6aec95712be1d244aa4d2b80ae00447d04ccd999a26aa670c5750b253336498895e998342b44af4a21892207845104c6f868e145c2878c1f82d611342974c179d4a312a602c1b3202e2e425fbc48d166a1a041f283e319ba32925f2c3710636263a5e7c0e9018606cc51e8bc702292ede02b8013002a004441c4b098c1217fc4f64a1da00226da49ac28d00fb015c03e493199fa251a496c67f1b7924a62468db2924b174c74949218bba35e2335c61717ed19a602b816700d114ae33480890cd5149e29380650a5524663578e30922b00948434911804a2872486c0391fb1242601b8e1a8837106c86b4901915a38b2460c57721a5220e1cb8db490f70e746df47cd88ee363a378c57721851b761428e908d4711b489241cd839a424a173c0af1f510ae602b8013002200543f5420d975e25aa04ac0570022005400988d4811b015c584407d8026393202bc057122101ee35786ce80f343ac2e5405b875216b202cc365059d015e1738921012a016c1e2808d1202016402b80790de21ab4367807b0ba6169c5e781cf06860a9c3e6407b811a24d4492864700fa025459982e71242240403c805b0de21b3c35683c5090e0ea4089891909ca01ec65841138a7a0f742018f650f6901ee02c805709be2f3c054910d068501e604686cc80b7025402d83c90746006448a808d126a240424383a900f601e403e820d123a0ae449486a31262044c03c8057180a1b72089c6ad02261b3a15cc07900f601f404a83a9090e023449a89151202016c1e483a3041a247400d80590c0a092418a86dc841b14dc2478e070ad502364808095075201ec03c805900fa016c5db8929011a24b408986c71262083448a83c900360e8c3028249062a0a6428a8ed3123a0cbc2478bdf0d3d08361738921012a0f14480808d125a1b1c4988bb71252305c492807d1666121c1d4807b00f22f3c43d8ed312120cbc10682b91e96246215cc11300fa016c2728cb109b602b42a987cd0d7a23c2106c2e71242044c3db87bf15fe1d5415782b103ae02d42d384b909d62f92046c2e71242025415c83c5041a016402b8bcf011a0a941a142b992022edc494820d012a01ec02d83c900360e8c15c8604841b24045db8929182e1a0c1738921041a073c853420d92022edc4948c17124a121c04a83a900f601e402c807d00b602341e486850746213c42a860515a22dac124840307ba0834356893105323572046c09505ce24841e287cd013a24045db8929182e249403e80951666121c1d488c1011a01ec03c80591106016c5e7887b054e02c47698909121a0924344834f0c0a180442a884d10b210b431e8cc916d6292450b86ef152233342018d1f1cae3f6448c4c17812a01ec02c865b13f233043004bb792021a8c49886c7125a2edc60f86ac976f1a8c49886c7125a41143078611090e0c64460808d11061a3442a885919921bbc33d838b0c8a190c5bcc1ab176d2406243809507520b9c4908b790b3a24a460b892d0d0a21544808b6b0c7a18fc2018d2b1249305e5bc892900b2016c31c8609090e0254173892100f601f408986c70cde305c02c805b16f218e4363893505ce248404a83c516f224a42ce860910f624246378b4510ea33247174c1787920e8460b46a38c1a1a8a660c1d50f9a0a9c1244c6d961a423260bcde5182e2492629caa31815307e10686f1122a123465f809492031824396c4871a79025604a82e712421694304872d208a24b2396c2e7124202542d2848700b2016c5bc863912521824396820d120224943638c178afa18fc03d807900fa24d433a88331062208c54d85ed180e1034298853721b5240604a890100b2016c17389210b4a2de431c85a900f601f470781cb1982172a480c2e7124202542d286090b52075c39689190dae20d4594911712022f2627482ed0d2d1cb604a82e71242016402d85a50c122de44948639090e1cb43638c1e8e5b0b9c49080950b4a121c3968925182e2f2260fc9350c82)) (q (ReplayFast.packedGroup 6 0xdf40448bbf25461ab428a816919c54a9617f898ca5474a3c3665195a32a260a950c9e5134627044ef83dd091a15f431f8cd49deb0f7477a40e781ce222294fc60d13154a7630689e4a51f1b04947529b935a26944b689931356334c49f5299a46a260c606893aa4af021c5df9256a52f493494992950eba262c4bf90f313114a564af895521e62582949ce3113214a460448376a51f23f4288850f01664a2a946c31123f14a2e5df83a3010548be91789eaa513472426f4e919d22254a717c9991c5e2742943c51324a612e2942c551250700540088d86a5030e841fa527f92ba25548978936a4fb262c4c38a95131949ee0fb826ca4f3361c6b55277840628a293ace31130149ce4eb89b313ca268c4f58577181149c684e86aca4a702ac9295215935e279c4de848d2429041e057810724a604ba934c9ed0d3935ee6bd89ea8897112c1e8434980ca019c1a448fd854a23f292dc7810b254906197895c91fb490447e912500260a1c147860124d22efc287868f24b549be4d089e313ba26fc4a68cd312f546e64b48977064246e292dc013051e006c9368d9105420a6c1a686c124b5334e0748cd2a4b714c492d526d89aa0fd2934c01724d149ae43388a2a4d312e492991f8a4cb27b493289d495fb011457e526786de0dc400948fd854a23f2932c60b13c5498e4e789d112e649868368c2319d9405e4d6896d1352405c4d5525f8d6e1ad43239226a4bb0a3c1438600a4b7496c35b887315da1a1c48c898ca4b7277c4f4917d12f94966784893891fb006c1e48065088a23f492bc1a30336144a47ec01711f949561ba83730025494e0b3814ca4a338c44bf89911306262490d898aa49f257c4ac89672286491a926ce31131d1b4e4e089df0da6268a674c48719d1492e5bd9249902a340a923c95f12b225845bd8954a48b074c2e85241854a02240439240a4872624774895ea37318fc8dc4b5b96b61a12920c2a106ed48fe095812d02da037a91ec57d0b7148ee4c4895f1df6251a91cc9ad0afa26aa91bc63f001f15f40075235930612344c04a5193d227ac3428a511af5487690e89a0a467485c4f6922f1eea21cc3c08b892463164c4e889b7139e2dec4cc522f934627944ef8d7b1f82340a3dcc9d513ba25ec3dc8964a45b27ac29e89bea457489c0c792298a7a26da913c53d1371489604c826ca4470f744dd522193be26e44ec894717ce487e6fa8f08a43b27ac4df89e313ba486e8a18b7aa43336144a45217980227442be89cea42b27844fe89aea42714f44de5211901228fc54d88550d0a278469a89e8a41f33f44a2520d8aee2a5a905c9eb13c62c9c4ea5209936e2f044dd520792d625dc6818974a40b1de4427868512f2252c51e89bca4070a64776520194060b3a8ffc4510bfd47f60cc80af02153ee628e8cb086c7182c2bb8fb886c30d841b189fe835306a42b6818d023147ee10086550b7106b600981ac982f15f460b4a2194de3a9c2568a21094923463f0877911a147e67f88bbf0a293d1e7a384bca3ef302c252848f136947d632d86c4a3e7156c2ae90baa3e30a6c14e80408e4b208439251ef853a0a6c8e4511399922dac33a9113080547b627390d8a3d7136c26e83f301fa34aa8f4c0d52035479e85383889bb704d46ed51e5851608528f1c2a305421ae28f0c60d20a13f0e656860b1f85477e8278ee8a3bb1f544a651db842247662ae855b0d7a02541518213054247242e842118546084436291ad05424724271421186e60dd435f82111abe025404191cd05c70b8c2e851d7864e36648eac78905fd474e3b7873ca3a30dcc1ba8014a39f12ec47480d8a38f04042ae91c6a39b00541f691a8a3970dd407d82e4a3930fc402051ad820646b28e3c1010ab600428e2c32f070d470e1f885d0a3830e9c6c58430835b004400a8806818306b406041018202138a8dfc65f0cba34aa8dec42b229946ee19091b98c1a343a6afc3f107e6004402042118422004c3328d5ea36f00540088013003946d6306904881ef027c07b51b3863e3cb28d8c3671e1146be19090371dad46b633286671a5546ae67f812ca353367427151a799fe13b409551a586da1b128d1c29d0536201a7b5cac51ed51e2e246878aa34332c485f8173089e01a28cfc5110a1e05142118068a33b1dec3b2857f1949381e1dc8e071f41466e1b9913aa3332ea479651978c4e174c6f285cb227e07443034de78b96379c2e6509ba136217a121c243002546563ae89589c870c6c72151938d0e213c57f8b9ea3230fd42e8518f8afa00a28c6c6ad23170cf48c4c33b00d1461e2078a2aa30b0d6c4b751838aee2f743098a5ca30309641c250bd8626451202bc0572179002e02b800a95ab015c56a4fe380ae3f8a73ec0571cf9004e02b80128023015c008401580ae00526cec0571b39341e02b8d069467015c5194a6580ae2992024c0570091296e02b8a5a80d3015c0344a2d80ae28b2508c057142128c602b8a30a2ff1234014517d8406286a8bdc1e914da0964157517980ae01f40088015002601042e7517780ae147428c8068a2eb03548b9c171097104ce37e81330e1143f62bb90fc9d87015c00a8ec29927015c2ab8559192545c651786faa2df015c6838638a2db088459487971b3545ae1ad82d0a2d3312c52582d0a2cf05dc1a4516584d609a4163516380ae) (ReplayFast.packedGroup 6 0x112e008814c86fb4b6c34f8bd719ed0de61be844d06f2112c5ca83a3251a4b2493085a10ba60a7c90592c5258e0dfa667cccf25eb191c32089d898e3491c63892eca58f0a0436152c5869a28cc03481450a2e0a6495785310d6e3586439887117122b446b092b0a4c30de45ca928d25920e8c1be92c50a36482c36652118a62145a5cac44b06f20df42269211172a16842e98f3722ee4bbc8ca521186fa11342258379172a168479b917725de0d342e9829f054e0a949304b9586fa294622683ca88970de41be844d172a0e8c1d0928d2592112c2d08a5114660cec908801505261b3c98892c694a32e5422583c506f24a3496483a306fa11345285211850e0a04136520ba6224b92528c34d0a5e051428b853126224bd22eac51702d614ba225c379172a4a3496483a107460df4226834d0752112c257851b0526175498a931724162944908853d24114a361d1860524ba27e4189851703464a32225c44b172a0e841d1837925921b3c1b780150aae4b1a671cc3d19c626a45e089ac99c730f49048ce3223e2f044f05317a5e6136a98ac36f002a155c3328478a62720cc33b531186de155c00a52e58622145a96cc2410c094b260d192c8a50b0a9c1528d869cc339844db4b9586fa2e5496c92e4a40b004c9424b9586f20db41be878925ca0dc467f851d036a12d414c82f1025e4c4428d834d2626258c4f38b9524094c4e1bc836d069a1a1c4268a17262626fc4bd8a3d12994c4e1bc8687109e2b445a3913ca623154c987c48909b94c3614c82a503ed4bbe1b780990d854afe2a984daa32b497412086010c0a10a4338510d8c1a25da6b0cb4725d923f630690528d870c3c182826c86f30df422688fd0b424afc92e86c3221a3cdc8bb8d6106f122fe4b4899112fe26244c1893b040614f445f4d61a4ba4b8c14b8d611cfe4b3415187d10eba3b4a886c01b153a1f340d18014a0cf46544e04be58a0e17fc23b86708f1312bc5bb46c3a57e23f492e85a106fa113436192ef153a419c2e98f3719fe12d4257851b22ee4434981834d06ee39341a28099032a09b40938225260a4c343c48be525a94c364b4893b21524c2e5778f08a60b395c4b2510d869a0dd414b92cd05420a8c8a58bb706421fc481b8ee88d87141c36185fea0cf0df495f8a9d25de4b9428e84b5095e146c8bb9305221a4afc92e834d19fe419c1788e4d02554c266aa865b25024c1e87585d0a21b49741a68375036a358496682a305ae4434761914b007604bc18d88d921654c161be92bf153a4afc14b925d26074bf41bb530193023ba44ab52ffa23e210a97ec29b053a01fa977d2bf24ba0df454e8b77095e45dc26e819f0162358401e4a9d803210ac54e52bfa57e4bbc298834d06f20a5c94986b725f721dc64b92f6a5f330ac4c952f79c6230ac4bf52f5a5ea27a44cf90090d6d4bd6342884d15361adc58189a2a5e7068c2a8808d002a0a3c2e852f1932a26ec87989b8a5df1b0495f529fa5de4a7c34d52d185360a746c352bf86fa4b4495f52ef98f64bb63748960a5d726bc4f089bd13b61234605857d17d54ba64d8911f137d4afe1be92e50a364afc36652e793c626844df8b7b13b94afe1be88fd25ca4afc2d091770a361474964837701120a1c1408bbf04da145c1a2829d02994b965bb837ca597260491a8cbca57f0dcc95f52c78d7e11e295fd2cd25954a3623b801491fb4b1c1be88fd0a0e4a3495f52e385424b8a6b0c23f1ac2004a971c2a300fd23f647e837ca5c3263c4b292df86364b523c4c32718f61e2417e52dd8a361b42833d067131e279c4b2894d06362362833d2dd127626348338952a5bb0c8434f8ad124094b6e56e898695a700448a58ad31d8523f622683d11c760f2c28e8517003223f2905d26524161a6c432885f0f022a6c35b8d7aa5b3146c36552c786fa4b1496392d78a361b32963c6c1258d4b564c7897b10b62772969c5d1242d4b1e1be92c725a300641d18a9ca58f4b241be92c725964b3e1bb92cd85420a8c04152cba5922efc0088a9ca593021c0cd8bbf0a2d4b1e1be92c50a3a02240428bbf189a145a962c37d258711341e84d6380160aa2671c9a9223e274a61ec811147e2ac442a8685135e302c4de4a9d8a2e05ac47ec19b02990df61a688fd19c60df4961925d187a0f1489292c51ac64adc0418a9d0ba619c496352c5a592358e1888510987b4b2c0d1837d19c64b0c92e92c511fa0d349518d6308ee005461e8a9ca5974a8c28752c586fa338c96292c98d864b1e1878600a58b338c96185a12212143c2118f36a5870df46718e3b0a2a0c4c3024d638c060c4c28a437da24a338c92e8d6306f92a760088a9c9ac7449467188fd0d8249742888d63029a018c8a286010d7e0df295fc1a3257d358e6b18010a583447c00e52bf8d820df295ece3b0a1d4a3614785fe99c74a346714a9d900e14c454e52bb853e0dfa930c841100e200c93087eaa57349dc31f860d1f5d2a7654e86b6a56f004423790f4a56b2904945850e9deb26744ec89bb1dea2522959d2af0d6e21cc4388b8915a21a7c958c9e312f633b44ee52af93ca27ac4d190f313bd4ab627184db09d20b9a955c2c724a61452868d0d113114aa61498478a54f19bc04a4e9f9d3e259a951c44507460f22947c6471311495e4c689e90eba258a84ad09512dd338e92b928f06f2))))) (q (q (q (ReplayFast.packedGroup 6 0x345c1fa5309a7b22e547bb829f26121b3a7f2c5311da606b485d8fe5176d4c261bc865b1a2e4c227cfc9ff09323e7a9efcc070c8234a29eec47308ee17429edc20f00254f665ca91f902960c2c15286ad105a1fd446a8803107218f4306872ca7af0a949e75221a442277a5d5c203175548869e69220a7ab277c4d189c112fa3f6c4a75141801a25f277ad14113392a9677a8aa5270129763068a5d1a751d469c5875125cd4f4e91c857d13fa27729e8c8030c7a3f0a9e7c081010601fc9534f499e921c225b2cb6511394f361ad8974a7970cbc69d53c985322e52931c97306b6498a9e3c60d1a792f7654c880293f718fc33b4921924227ec5ee53c58c7e343a9dad0cb01064d462ff933d0ce148ce9a88978972b0d1c9da8b950d5a48cc68283caa4674ed41a38b950d5a0d040058445274148be7189375130e254c3208fc28ac702242b1522ba62a12e290ed22f243a48ac91953c393ba27544bd93a98c8e206298fc18f130d4b1e9d989ea984f38944384347868e4b1c2e993b52752146c35683c70d1e0c6400584b9277205cc056905f00d21ae498f82a11cb6144484b93bf0c7a14c49e1898912d2080c8a7835b184d4f0e1aa8caf10f24f063778ee8a44733c45c492230c2a33c41018f4aa77f26444ef885b12f94a8695089b2a0cf4a4c8338e3112fe26244b493bd87ba450c10186470b794eee5689384a7734c548fc8bbf010e494a9dbc97710b62762633d33d20be319a9dac3470d994ece4c889df1f9625f21e7c5d3252d0f3624692f0868f4b1c1e783470ba638ec1e593b307990f3e36392c6868f4b1c1a383cf1c760f2c9d9c44d262a1a3c25c53b1930e3a444c48dbf12a62ba49d6c9fb140d4e9e4e78da512bd4e460e781f6a44b273c461895e9e471dec3cb8f22a4233f2c4b951b9853a1f42567d27713390f3e1a385a106f20ea41e78345274e1e2428e84b522ee4e3491291b912fe263c4c4895313060f74243832f08062b3c3db51b9a37225949c892dea3734e341a29211260a31ec432886910d61dec64b86ef23724ebc92151b999fe4ec415480b30162145c29885590aae3f9c008812726664eb48dc53b199fe005c0ea932104da46e404c80850506042c0da86c5024e14c49d6d3ad215630ac51e893ca4230b2415082a325c621f43f88c4d090e484479752258a0e1b1499586630bfa48929d3d2c7068e0de41e783a90d1e4e9a9d6d3ad19a725fc4c48983127625a4669898aa75b4eb49d7c34f12e94eb61a791b8a74f4e3425c80b5274e25fc4c7898912a6260c1ee8487065e122a9d3c0ad274e259441c82a125bd4e9e19080ad016a4e9c3f5895f05420ac44ba8aff0f2a221a9d3c321016a4eb498293a710b625ba9d3c85b274e25aa9d6c0ad016a0b24150887d0fe200749d3c3dd090e122e76382b0879f0a5c14e829b0fa221043f58fcb10710d1e9d4848b079e0d1c9d353ab92ae41d630c9074a7532ddc95185a11e6e4e9e03293a0a74b25fc4c4898126b6260a9d1c32110b625b29d0c5151de23132963d2c70da2146c5bb539f92da4d0c8be539da72625b29cdcca110054e66568938ea72f263484dd09b15b94e563238caea727080c66c539185420a8c41c538f8d3e0c845a38952a71b4afc68b847507ed4e2e4ee89bf198e26829c4c321065e254a9c3d2e7270b1a7c34d860d19ed4d566fa8caea58f4d543674c23a562308c963538386aa25fa9c0c9bb181626b29bec6b726fa49829bfc07d1a560b929bec65125894dee26e937988e60fda9bbc60d0ced36066c08c0713154dd64c5875d12c14dce057803c9d0b3a144c85213a42627a29b8c19909c53a1e74389b2a6734ce4359536f82f201a29b6c16518994dae06984b8a0bf10a482f505d885241729b4c53d13054c7e98f9252a6cb0a8415187d10eba1fc29aac6d10d5a4d949aa936702d23132911c9d9133a382c9118402a6cf144428a8557177d4d961bc8a0f26ca154c940932d0bb14d769ae82fca6c74d8c4ac536586f247d42ec43d7949e100c167809f07b60f5c501536392aa331c4af536190b625e29afc9b9181a251a9aeca8b0f6909ce5dd893e846f0c0417f8273046d4d6e24383dd18162a94201535998f6260a9abc99f13b626f424383dd17572eac2de53558ab2021c5df850ea6a700440a1933300d14d464b5897512ee2a644b7534f951222327a5c96b12de121c7a5534d87ba2f629a5c98312de0d3c84a534992d62e2c4ba4f4b92d63d2c4ba5347935626945c58992a68b26ac628896ca6870d3c4b65341812a364446a533f81de243294cd29912d14cf62ff82890c094cee4c38a0b12e54ce632389891ae225d26d0c6631b414cde1218080a63f0214338931ea66b021433853338cc608f43005331828e01fa996d32d23e94cbe72d8068a65b35542ac86bd212218041428094a65711c45df5329a57a47e425c855924a54c9e1ad8968a64b0c9c180532389be02a46c3424384861802990c23f0c094c7e0a08147263e01a298ac50f262a145298fce5b00fd4c761a7917ca63726fc4ee8b8b13414c664dd9261162d4c5e8fc8f3b262b06749294ccb825e0a74665812a9af7275c4f289eb1af64b6e4fd8bd6a58f263c4ee89e312f619445054d9392e625dc6c98d72a58b0d544c4528d9c760f2c226850ea4c30d544c5520b83ce25925cac51b0915) (q (ReplayFast.packedGroup 6 0x4d4490e44e1a5360f34365844d07f23dfc7da851b06f20ea490e91771b02090451143f98d9645dc25783cd089a0de41e28293172a359c3c4814b0a16052427083f90a570a9404044e1854a13821fcc52b07f211e40d68013057246dc97a87f5100615f498452c18aea2bda94dd2dd0d954486016885e9b0345dc6b3d2d90482142c21482a522420c5a270c041007a13823c4c517054a0a9c94543cf8ba60f4212fc25f0c090f366b383cd0aaa15442a987890d9614242838531089a0de41e883c90ba600549a883cf146629546c082972526364e97d8f749b0336046c2c9df13ca25f44c8927714964e4a6c0d3f51ad721cc43b8d618ef6325c615905c879f174c6b083cf052e36026b3c6cb0a360f342a986cc879b1e246b586c707992a964d689a91f86255a3a8c97f130232dc4c443cd8d9611346c983d10d9611343c48d6b1b2614bc0bb817102ea15642ab85070a620ea42d085d31e6e006400d8015267a0f346c2875105520b1c176929b25e24e14552848d27a50f363a88cff02e205d4298829f1ace1a3c0938aa525360f344fe4d939ad6155c940855906f21b2c2848531089a0ea4257851d096a4b0497b932d079633fc9328019002a199c2e88eef1fce07e41428d67024e4bfc9f293f327024e146b98d9310d6262c9fbc6ef1b354fce4d0912f12994f964c389d5133225cc4a2804522d94e064088a3f192e219c34d9214a5ff499414c831706324e0438392fea703204451f8c9710ce1a9490a52ff93aa401c4cc52f7a582175a974cc2b13314b063c485310ba60f145ca82a527c935ae365844d0d9a146c6b583d0a4e348bc9494d6b8d961b345198d6b0036158c28d87890a6211342d085d317ca4a8497a9271049e1acc43b8c97013209b400592f6a4e31b2c366851b0f12174c2988d6b0ac62f949508cff003214841d48299053e037c6b3868f0d2204ac910922310e63dd290acc2b134135ae5ca82a5054e35aa82ec97f13364e4c4b547898f12154c3674ca185124fca3c4d05d19420ea467186cb242a28cc82e8ca10f120e8429883a90b421b3c2ab8559002a49c433385d10d560a149fb5271a4e226bc4de89db196e267a938d271223e4ace5818994a4e326b44c989a519d226aa52ac33b14a9485682e8ca1075248542a986c8a42b48549748685109e2a8c56886e9270141763c483c50bb535d67e4886499431e24365850720ba4cf400a85590d9d1e2636583a9172a1e246ba8ca10a360a941538843105a361c9604ca1854a0a9c401882d194220e26bac6cb172a1e2428383a9054a0a9c302882d1b0e090400e917725fd1b2e6ba8019074643443659270a4ff502c4b250d18d5a1454778830b21391b2e6ba83a31fca1b2c00c927f0d9a434495953298c7a19da959d3671afa01941e8868f265143462ac9367003235f40b2909d07464c542a9801b075216841e290d11b0b0a5c2e98d8505d64aae3478f129b0b1d449d29295064e2a949c2886710d63324377827319fa3612868c2a90d224aaa6c0d2af184636044398b8921a20d5419092b2a80b15442aa8014a56311dc337527f9aea0e8c28a81451de214c47f286cb1fce4ac42ab8553002a5014a0383a1075249942eb8cff0cce174434786910426437c14c927f2812502e4d089b113aa2b2c4a65409940e21943c08707241e26a2a03c3a90ba60a7c67f82990ea24a54347869121be4a6c55292f10c1a123450393d3a7a63fda958cd75074614540a285311fca1b2c9589405281214c41d49273053e0a64a0393f4a813174c6b0c29f255e0a646b093f4a56314c41d18ef1002a11dc2a8829f0742006c44592af1eea21cc438887717122b4464b92b12812499434d54098752488c6158df0a80f499443988710f022b44383940713a91c1e3838d7312c1501e4e893cb12b950161d083c5078201a4a01c23b0bae0c2c986826d050609fc2e85401933a26ec4b089ad21062522938c3a30a1d1b2e6ba83a30a1e35d41d180190d961b4428a8ef124e14ffe4b68bad127d4ff61a78986a6fb4df435946cb8d9635d41d1851506161ab29fdc1e712ad462635683c123114fbe9f7899ca7f325844d6905912911b2e6ba83a30a2a051477886cb0aae00542ed83a10b420f0c034823b0bb2199c18585d127ef09fc13653f5980e417a9f9c2850ba14fc65a28972a7df26b44ec89bb27cf12345c553d9842a4f7282fcb4512ed3f96778905f267a00526bacb951aea295c6ba8fe5172a39041858514a793182c4bb53ad93b227944ce89bb25ea4c268a18af69aeb3f949848b9527921ab46ba82a5256935d61d48e4121ea0a9440187f1107218349ec93ad1ae94f66401860d0ba6414c3f54fe5972a3f9452b8b95054a14c47f293d9172a0c3471d8b95054a4c242e993e69fcb4c245ca93c9054a1ab47f28a410a221fc401e807f0076010441c8145053e138c7fc868f0d22437c06c87ed09724fb667e8842a7d719c42e98e3a9fcb14c45ca82a51fca4f669ec855327cb0a9c3f5801d07520a7c3fa90c9090e0f7410184030f6a29c420293e49fcb2e547f28e3b0a2a4fa618a86049fcb0de45ca82a526124f242e9905f053e319c2868317054e091403f8fe4a7cf417c890c2a7061202048905309a6121762186c515061a18129f2cb8b0cfe16ea9f1c35b12ed4f8619d86aca7b335541bc932d0cb6) (ReplayFast.packedGroup 6 0x26244c089830aea45faa61c06303e54ede67b93b6a98311d423883a7010552fe04380850cd952f64c4897f13062a644c554bb8a2e4c849984d5b8cc2356aa5ccad1253d457e23a915ea70f213c42a8ad114924e1aa5bd2fd039e01fc0f981470d961442a5ad2e327d3442436593e8a96740344b454b1a7d218a472494af84ba288a9f4c42b22124fa48de54ad8afe16045de890d1d9613229a9c24326a60202a55c089085252a430381d5049135fe2be8d7ea95310a413054a788522332a52c3e31499528e0ca819f0259528630c88a2a93f1a6c34f83211b7d527666f89cea3ff108c8ff52bda57a5192a4dc4510a1d521ea4389da88970a9c03f416583220594225549983e245dc70d5497891a3c3aa4ac4470a2d524e5d582cf12d9524676983272295523e28884bd0336494aa32d4650a21523692e948b8c0207342d554438852510aa44c1b1070d521e9c989789db70c84568878511460bf43048edaa90b248ca18890ea907004c00a87e6a8fb51f44cc5481940616eaa3fc019085d51f64e789a927ce26daa3dc993132a12345f4547993562694960899297eb112c00a8bf49f3f2bfc18d889f0f9640fc7cf54779146261aa3ac19f03363f1428b5473877232f2a38c9cf28df4e4c4b9546d83664212a35c31b1e8d51a65038952a8cf004400a945ea8cb494c25e4fe588563f92a31c1d50c0148860319220a8c326fc56e8982a8bf508c41c545d86e2499c00a80111085516e07c803ca17b1b0485e8516a8b33324a2bc64b0ced515632586731ea227fa3e2c0bd122110563e28414a8a74c5425e54518aea29b448885929bd712346f5544d8972513425b544f9dda12e2a26ceed23f1512e2158080a89314f48a74b59995e2d644b4544794221ab2a22c6a704d9510e130919ea88345948bb5395a72a24eaa1fc93b15ba2532a1ec18f137d50ee70c83bca873028c0645437891a25b2814cafb205150d6519850725b150ce29e8994a863024c047891707ba1022a17c3dd1b2928861dc8afb15462882a16c4ad094a03145ea542b810610ba7ebc1d71fad46f600d91bca85310ac130542795ba2622a12cadd12fd508e56e87d0a197108c8655421848228caa0fc1ab0add467e8bb919ea83b02441c4541b88b216daa0cc00b0d59505e04980910ae5505610086572251504e01c80370b755046519919e9cab1bec13a8e54898306c42b9439988c613041cc83e697af2b445eb540f819e12f2a06d40d03e228cc771540d84ce18940f7800b08464532a05ca330d5950267058674a80f15a41c55403904e21d29f8c42b244644249f4c51702d63f8a687c3211a1d4f9606882c6a7ab15fc2db53d3801e25a29c0c009093d344697b91771a214d8e14e87eaa6b70a74420522181ae48829abc1430a21060e0c681829fc316047f0532d9c62262297fc63d25f723243004183830604621a3c59d068d3dc62438f708c2b1adc359864727990da62be863f0dd2317c749886510ce217c24884931712332454d861508b61ad41b48a02a5ef45dc28852b7a56e29026bdcd7b14194b2e4d083dd137d4a6e42e860099db080c6768a4b2045488e21583a70bfe11d49a85221a2ee12f2864c5110a1e051420f8068a133103428743cd90ba0f340f94ec380223b0a651c48d194541ee14f90c8a093359418b4fc58d46138a717c0151a5641ea19ac3350d3d386e25b84bd01aa13c26bdc42501051c1e21280148d97019c70d43cd84ce0c5a1bcc6cb089a0d1c84c85d3079a0f3c28d837907521c1c6bd91f50d8a18f49328e2f24ca4e1482488669af70d1c84c86cb089a4b5c1e74707868e4264365844d079e174c71d83cd0a2e0f2c00d851b22ee3dfc1d493e9053e500c14c92651116487431e86651af61c1c34d8e2f93c627542bb8fc48e0f2194433878119921c1c71750998d961134368851b07a21b3c1e68379068e1b4436586ab0a3628cc8fa86c52656199489d85a116ee026400d9099243b00540a485169f9f32344d1477783f639ca2eac7810ff90fe691493f0868f0fe4365844d07a248743bb86c70d961ddc1fc85d5068e0f341d0921d0a420e8c28b8dbd09c6113400c814d010a026400d8087146616841bc83a926a2093c13683190016493c6b1821705d638c493a89831f9e24ea90ec5d5068e0e841d1838d00320fe41e686cb06f20ea43bb85210a2e04c40a68087010a1b3c8ae86c50c7a19b45118225243a0a5c91088b51256276c4d7899f137a25e49ab83dd090e123465b8f530a762932910d2cb0d0a213c42a878516d63d2c1a78302a43b48744ed89af133e4d6c4de521da5961a1442788550f0a2dac9b18fff86360c0279bc3551d09360667f8ffe983f26e44dd896f040648f23bbc5d5068e0e8c1e686cb07f2307c28b45d587f20f34365844d0eee176495186c70ba9359e2438992972b2e544dd47778b420fe41e686cb089a0ea43678f3719fe4a8c1d0829f0a2e05ac0a4806925b206d43478691255a437c91087771ace3a1c9ea4d67a44614f443993f48eef48844e089951282488c24387769757080c4b64b9593c2447c4d644e1a47a16f41ee899c87f3175c1e683f906f21b1431e86cb095e0ea41e2938d172a0a9414f82a7219200743fa87eb090e0f745d543f9a5360f34365844d07f23dfc7da851b0a3a0ea42708b9500320e8c28b814d010e))) (q (q (ReplayFast.packedGroup 6 0x17642eb83471c1234dc4dc8c6d24bd0da61b48a4525c20da452294b7118a419c47e909aa0cf2554923924912c123162ec85d7148a0da41a388c50d1e395e25b84bb22ee02b472481ed055129162ec85d7068e2314a5b8369148a263c4d089bf12ca121c1ee831b202613ac25b84bb22ee033472b92e713c62e2431f8ecb906a19ea72bd4b11c9207b441c4a458bae0d1c46283691a36291472b88fd1315395e2ec8e57148933e61938cf90bb1395e1938cf98d1e12ec05a8cf9271d29166608a449a3752c415082a325c61f443f8946522ee29dc0eb8e4898cb307c525909494e7346c6874a4592a646ec4b048c586d223149708a45296e23141b48e5718ca4fc444a890b1306234c4b4897f274a1d4410183b507560cbc74180bd018a212c1a683571d961b145de91710c7a29cc68f4c65864e17649f88c7b10ca21a43b7877b192e41742438573034e2e1c63293931271319667f86910d1e3192462d4b7118a26c44d089bf091a0f748338c17982e278a833ca45296e23144d089bf07ba0da44b2898f0636419c809c94d23ba2d468098bba918b176452282c906d252dc4628b51130225fc879898b20ce308e67e893a96a30da42ec94b705922314890832718462d449de92f105d61f6c4a451218bb20da42eb8a45296e0b2446290670d22448433186bf0cc252d49bf51218d8a52ac1b9837523a24954859801127d9419e2ec868f05d6419c33186bf0cc2085c07d937ea0cf17641758cff0d8a52ac1b983751a56004491f48c599fe254c4ab895512b20c8424383dd091a2b74432886910d62f0c3a78c970dde300c2678573177602d407081a7126e23140924a458bb2419ca8c8369148a493273fc2032241291673f83690bb2419c2eb8347252638c486992750c8e25a44bf95110406121c2748b0b127618245228ada9cff0da42eb90d31cfe1d7494b93e90542494615187d09cff4abc9f48e7ea0cf175c1a3836924a2419c94994b126c9550e25d80b511c14e060f09380963f0f748a18b1eaa83550490852dfa5be263aaa0d30520ea4ec2a9fc0110fcd54f6774889f2a3b0d44a564a1da756186450e8bff12a5287630c88a310ca547450e8958a7574eac4c0553b8a22143c35192acaa73191c4f555378c8e275aa99c51704c202cc0a69335810e4cd26aecd5d12b9519e228863a86d317641b485d7068e519c2ec869106d245dc2eb83470bb207c472485192a320a6c91082972a66033ca9894d30b560fec3048de1081a54dc84d89e2aa6f15f46bf863f104a54365c4950d183d54d643888231afd54ce0f891650b5554c603f808301022fd2a97c86329a60fea908d211130d4cee99d89d6aa5b4bd431f89e4a8cf1a3c25b43698bae0da4a33898eaa1f05ac626546793420d1c14b897b04064e4c3be8cc915b208740eb87bd0b550da61b49467296f54a42ec54678bb21a445a84c23935a308c4c943698bae0a5c1b485d928ce54449f484e923e24bf42448a90a8cf0da42eb82972a561984331863d068e4fc4a33898312d225fc1ee820320af121c82b85bca8cf519c7e5896aa8cf0fec4318487161618242d581ef26b6519c4328bc30ef633c43a78b89290a4d2c1ee848d196e543c29d857f15be133c52685bca8cf52dca33552b868e1b14a5583fb10c60a7414d930381024c0a9f8d3a313012d4667f8b51277b18fc30690f31a1e25fa611d24b13492d464ce89ad137633dc24683dd0d3e382c432886917861d3c64b8c03099e15cc05a80e1034e0494a75436996a20da44f5829718450da65a8829706d2361284dd3b713150da684d8899121e264c4ce896b0c1a0da284dd2f521e6426c4c553b38d1e136a9d6c48716153bd69d689bb0cfe3bd25a8c5d90bae0d1c14b8d3716a226fc4d089eb277a25ea69bd51127e24bf427491f10912138a5a8c5d7052e4ecc323834724461824a958b511a6e260a5a8c6090c8e2d42a95d43318bd488e2d5922303e207bc8a684292a560a74040552b8ce2522a7b3cb890e9e269429e8f66aa531a3ca8855278772268a98fd31f132154964df848d13421bae1ee84870dd5548e87989d0a9070044a415521932a2694a8fc61909ad54762ba8e52aa372bbc9c94ccb81aa0bb42758ccaaa331394a885517839600faa88d51109b9545629e8a36aa270064082551189b61a8c8ad4651935a19444d9550d8ef62e24a86550f8ec61a045248cdd2a1b2bdc82e4ea59d4a2f628adc50f22b6145aa85cbbb16022e1aa84c29712c5541e4de848d13b618fc2be892b11e622d4a818c1729ee2fa41a983e5106a1dac38286771ca20c8ca82c60f1739540e77486ef0d0154065259276a66344249988510a9ff0d3c72e54fd818a1f12a7dc67729f32084418406181de02f40304c3d987a51428eac32111460d3c8ea54f79ca626f2a74ca330d4e53a2a7acb9f12c153ce4c0895320b224eaa78c471085d53be4ec939312ed53b656a86ad0b56099c1a154eb83662522a74c1f10b55539e607842ea9cb3ba492354e38a365192a70d0411f3d537e82c8944a9bb44144c354db8c7e26e2a36c969130651b449d54d99a161ab2948c0872521535e1b986c4a9ab0dd436254d3810e0064212814d0a2d53467748e9d0711533e771851104ce05a403454b3a9662622a66ced3173e452aa65d4192993108c2ff54c792ba15d44af54c5930e) (ReplayFast.packedGroup 6 0xad414b818913ba0ad44df89b1131e25ec64a82ed25aa4e4c10183190ef21df45518ad918063f5c10e4f1783ae0b1a64ac9a1136226fc2468fdb12990ad60c489b1137e23dc45c898f0e9216244b282b513d648b46e78d82856b06244c78965136226fc4ee88f711721d2464a82c913420da4243929706360ad43cb88351dd20d3478b86c4856b2f0c15a8e0118154a5e18d87da992b062464a89dca2872f0c3bd8c0b0756329264ac9bf1362263c4b28a45934225ec49788f711720d3c18d848d196e14ec8ce8c9483131d241b48189131226aca13886b0dde29144c4895f1372123494b418983121b32833c77b27250626a12829706d21d240c4895312fe4e941d485a50c1230426ecd04310cd0ad61ee848d0ede1d3c3b282b527ce133c2bf8581017a06346ec41898e9250948a1938f10ca1d3c5e1885f10ce0c841b484f520ce06249f482a1054600720c4c5dd199216242468c0b1ec60ea42d286091fc6055436b8b3915162554a3d8ea70afe160436f80090dc21cdc3d5875f077e014c21e82371e5e062409e4dff81e616046ff5067a71e21949789067091a1d942be899d1c164d92a12c74906d250944bf8487274a0ea42d485a503ae182433e94b30eaa20f2a12d1430e920da4a1294339f9625baa12cadd10ca219c5e1877b1992302c1d485a50c124fc636b905ca77b1dec3b2857d29dd450e8a193bca7db07bc53353bd934a1d241b489931ace255c9b28980a75716949c0d2a326d34cf40e68604a6cb0f749c7886710d6444c377863d0d8a0d3477452c98afa1d9205fc0bf27d20a841518842817f255c0d9832111b622744d692392972183431f8a5d046208ac3ca87fb0daa227c05f8f2d0ae54a5e53b8e0117bf2f7c9c75249a5221b12626c29b06d24924964829d189a0194031816b0c724a5c28752c98a22145c36584470c720a7494bd28b0b494926a5f86c503364b2428885170d96111c31c85a4a44b0d3c49c520f839e169a8ccc1a522cf02c40844eafa7d24bf2607c5110a2e111c2179199181d34de57787f28e931d244c789dd136234dc757896505d20bb44bd894d069e3c8ea8d8f089d5f263c18d8eaf129a0bac96a4eaf8636542a69bc74913aa26c44c783690d2e3abc4a68d3722ce3c8c14b897aa2cf1d241b4869713622754757894d1a6e06cc4ee85752492268436584870772459c2b98b070ffa02d43c082c703ae29ba791c34f13ba26fc7918a3c9d5f277427495249a6f263c4b2831b2a1626c23a4c7491a6e0ba4176920f1d5e4842907c989293a251c4ba8ed790d61bbc6d94eaf8aea1d2469b82e91d5e3b5c17682e9293e21ac3778c09127a36cc4b54eafa7e226aa69bc7491a6e273c14b92109a6f0da434b8d3709d2483c75789b90706266a757c5751d5e5482907c7491356450e14b93f09a6f1d2469b8989293a251c43586ef1b66357614b89749a6f34dc6ae8ed79b7e135c4bf4d5d8aea34dc3a4949f10d61bbc6ae8c091b660a5c4b54d5d981224f269bc98106421864574c69d228621aa50ed3431dad1d265748d37143a357469b874926d1357669b8e212a8134de9128988943b4da450e8987136e257419087db128a0bac9084ae99a6e54442748ccd1a6e54442748ae90e931d24907895c8e931d24432951f28491d263c08d5d19fa1d2449e4ae99a6e12fc27a8981113a236c4d48957064218642ba8a09252e219449f87810ede1d947d18ae90b260e4c9c04d37a6ca273c4dc8d3713354d969b4938f10ca21ac5e1874f0dde4d9433f8575298e22a4473891f130e26dc753953ca6cb4d949b4d3ab13514d969c788650eca1234a9089b6a55f51d4717529786d22d3a926cdb71b05492614b953aa2cb18f41d643698bb20da43639164a487490c58093a6a44726dc4ac8fc3137547764ae860b12c1466600c94f10a2d45961b485d90bae54a466751438dde09ca667cccf22434cb494986471c62260c4bf83dd0a7a2aee2438aba999f0d1c14b91211b0a3bd49e68e09199d3bd697a8ef50afa543443993f5195e4da2890c62524453bfe4b389a31596253a76ec98712ba275c4d48edd12893ace9628e5c99eb26044ab8eb31dfe32ba510cbc319e21d3c64b84a919ea102a089c5750c8e43cc8a191211bd6187430d83b9090e044c4c188a1122e237c6578a2110e1450e4ac951512a94486879857521e237ae4ca94331bd543ce4d2914328f1202e33b8fc1101542565f584a4a023259c4d18e87202133d674b8571016a010c67a4fbb934643c44d940db81b6459278ac9831322261c4c5853d0c164f7a67cc60b1e2931b645e88fb12fa4efc9c9831d063e1df43bd8cc928b21e5c618d1990cf92316323853d1f75206e4eb9229186225ca1b4c3691312277440d8c6d068e231467c895e90370da44c485d9118a257c6368df1296e26e44d5848d13ba0c9c49188eb115a31ec7418865017a03145e1876f1036302a636c369118a257c4ee898918f621943b793a681b702b406d48c586d217646368df113ba121c46289d90c1a1ba419b8866918b17641b48c6d1be2121c4ee88c5296e0d1c14b952b0c7a198458583fb0c12218c2d581ef26c534de4d5838313b931b61b489dd139e18644c4869b10d61bbc522c2971b3625d2462c369131238c41b4898913be277446289d925ea46ea462c3691312277c14b897506ca)) (q (ReplayFast.packedGroup 6 0x312c51483e529c104f632b80bf06d213d445a88f31256276c4d789bd12c6123418d891914420e7c2ba857f0b02274c31285a70b4a075c1d482af0ed61dcc57f8a8b080a2ac43ca84a9113e02f436f8737027a54749524a21818a3a0a3e2c53f205d081e32582070b710e7e2ee831b135e26f427a839f0c4a169c2d281d707520abc3b98ab118150e7e18d89af137a12344ed892b11e622d44e9839f017a0ac43b8876b0ee62bfc51f8a49080a2ac43ca8a810952227c3e28a6d0c3a106473a47c583d21644a2c8e74873f0c6c246839f0ee21dac3b98aff147e29242028ab10f2a51445408db1113e18745ce87050833192c82085b8873f0c6c24682b1055e07a40f087c5073e186c61e439f86362e7437d87c1144a0f8c1cf8797113e106440e85bb0b6e41043a1c64913fd10663b48743099214ec20c439f87c61d3c5c4839f1502106248cc0bf135e26f4246896313c2276c2be8be90ed62024a7b882506360ac472882af017a075c48c8a210c122b546bf85212131288605f83690b5a0ea4975491993b624ac47989d30c16514232bc0bf0da119561ae86570d750f7e45a88f313b626bc4de896313d2484c246831b06aa360c439887110ee1d3c3b28785192e3a5c2bf8581254a3d0c7668eab1b85044e32a820b247902fe05f8c2307be044c510829b052e54ec3538919237202fc61183df1442044c14d82972a761a9c48c8bf126c6191c6578875199221cc3bd8df9991a41725f8c0bf07be2884089829b18462fc4884850f0a22201c0578fc497e31a9c48c91a294430da405f83df0226308ca888bd509d23b7477f89811276254c565897e9233442421591bd0a4254ca392d38312aa397449e46eb839e0aa2089c0bf07be0da43758bd5022624644c489ab13724b14913899b139e1c94243848d24be0ee41768873144221da48cc0bf07be308c375836917aa044c14b89190c8e32bc4398cf117122fc47b3881b0aea0ee46168f4a97e3191c4b5881913311c9605f83df18461bac1b48bd502261a0c14b8724923326044c1897f2a2a261a089c11312322622089d2af022626a49148df913312f5631285a52702169a392cf370e4a497c4d589b9244e25d4439848d0e9e4d7a392c647195e21cc43a88790ef62e2466486ef202e1c94450891711be25bc4db8bf11a3e39142ba831d063e2f543b247258c8e4152375cc2307be02fc1b487250dd62f9e312940d0b4d1c96611929287bf1c941ef84e92a210f7e1ef829717cd38fe4e789ab13b231344cd4be798464cb46118be71c62260c4c5921b12fd38861aa8caf1c7e30825f3c9c113be27944d1863f16f62e2441a8fce87bf308c7108d8525ea2f9c4c488ad11d6248c4d589b9258a489c4ec8975195e1234439887110ee1d3c3c28c971d2e13248588f4301e203bc288813105fe0c0c18e823104661bf448083df0db5349690b87ca99eb3d9c4c94be798463bd46c247259c4202fc6118be7097e1444287953b081a0b247e280e11b7a05a435682970c121c9497a8cf51a4a3f5c4c44d25a5ea34947eb8eb312bd3f5e7eb86b510e621c43dd88231afe4fe27ebd26129f635fa692c947129254d49ca47259366277c4a789e512ce35fc392905897cf2f9c69282971dfe26244c192350a7a3c56655897e9dff308c7184d2597ce308c14b8efe97cf308c6928be7132134966118f371a4a497c43c86ef1e2a3c244a04f1598463cdc692925f10e61dec80b88790dde123492c87f31fae251a692c9c113be253c4f28e8712fa15f478a4be7930648d449d8969131614f46928be6a2434d7c4ba4bf197e2250280bc9a5127e1fcc4b64f159fa61fca729ce530d5a05a41a14e53889218da710c0bf18460da451986a71c4244841768297169e4fa478a86eb25ea485c6578873202e509472989b8a84b3bd437551219c4202fc3538a3306d244849f4c1f10b4d44867108c23052e361497a9121243326244c3881912d144866c292f51e6e32bc43c86ef22423c244a35121995e21e43778f09127220644a25055995e21dc64b887317121d3c246853d1d2e42346e9856d099204a423f81b3128e24e44a294a522513abe4d2893f135a14f487b8be69c43308c75790551c42448282ad219017e1a9c61183690b4e075c718898112a624ec0d980c312fe415488b4eff93663bfc4c852af9372044c4db46eb8dd626ca90ccc2324e13bfe4e0894f252e259a757cc2325264dd4718932d19da25a2375c9d71382277c74386eb1345349e77f89d6989b182c8784c238d8e02fa5bac7310279062669389a4817f02fc0c486932a21287650e896910a70cbc4294a1da3be228a05fc0bf0d991d269c9897a817f02fc0c4874906d21a5c2748c4d052e3abc9f4848923e22a4205fc6cd017e06241b4869709d228744c78965129a268418d80c303662e1c3b98af516e928760c48369017e1a5c2748a1d243252e44198c22a4331d240c493e905460a8446e92cd01024aba611d29519fa486250ec1890e920da405f869709d2509450e8c2325292876190938f10ca219c435876f19921bbc50e8db4a84b0da49f48a67039e0aa405980b115ae4e661fb8a90943b0ac40619218817f26c44c081890e920da434b84e9127e26ac05f8a1d27321e525e8c49917a13d9e3238f66a74b11342d24fd7929214f46f64c95869e0ad698587f28313) (ReplayFast.packedGroup 6 0x281a636d43d136d206e078933e827b2a8c56890dd1815012e09e804b12c6276c40d85750afa274c4f08cab052e31b2655c625281a2f9c1a385aa98db26344f38add10ca1deca434bc7946614425a1c1b30fe62f1c84248c58a0e28cc3538da0903704f44d789bd0096258c14b848d0c6b26343408cdd290d04f605f8531009618d433f813d11d626ac4568923137226244af881b13be360c439887710f21dec3a78c970dde3a5c26490b11e860e6c14b897501de43a444386db063a1bf240dc5310aae156415c826f0d8e248c47589dd284e21944348bc30e9e325c6018e591e861f142b5856d013e11fc0d98da8827b231431a857d0aea19fc05f8531009604f471886cd1036333c5f389e526fa21cc14b93bc90370a5c40d413d817e14c42ab855916861b1c05f8531027a26fc14b9432827b04f414b867f170e25ec98d87e919ba4e4a5c3c5810afe15d433f83210d3e21944348bc30e9e325c6058adf18064f9c7b18e590ad6027c5628dcc827b04f44d84b43911a240c4ac89571da609bc5a186c712c92d0e2c0867f06421a7c432886917861d3c64b8c031cb213243e2809f121918d605f85310c6a26ac4dc8989091a49344d5898913722f7c99646358c6a23164c19359017d18d60258b87118a18d414b8e30918b012c5c38635017e14c446289c112de18548338872918b012c05f8b870c6a370c2468cab1e6e14c44628ccf17ce361430a8b4310e61dec82e48c5809602fc5c386351b8632ac79b8d6d0ac6206c76288c50c123b52462c8c518d93b565f294ca9d8b361484c8cf9103225da6e1c48d0a62259c6db900a99571b3431ac6c70c6930764a28973182f303460e87f28c6b02fc2ac85570a6218d460b829712c9305e05f85310aae156431a8bdf10930a5c4ac4635982e26fc49788f7176e25ec246826f27261df43bf877b15b229243b48797150221245d4863498f731646154c17a8662f7e2468be910be2b725c3c0bf0a62012c4ab8b871366360c67a8872970f04f49c047878cee205461643df8fca0ea4762413d852e4e8a025c04b13b61e1c2be89e10aea274c4c689af137a04f429882ab09ea0f7c18d85570ab2324c3318b870c4a090c99991bd105a0a8c9b04b87931a2f7c4f34787809626bc4de848d131a31ec3c3813d13b613d415583df13ce324c2988b87182e278431282a105464ccc8de882c982f26bc4c6826f2a0d2e1e479892b116a25e41a78bf68f0f012c4d7898d027a13d415583df0a62324c13789d3131a0c6c4de848d13b623cc49588b529ee1d9c5f48b350f0e2ac43b4880907ca396493689ff06a60614952475193ae18944f242ff970e2512025c13d0a6213d43a8867f009623ac4d588ad1372262460b831b0d8e277c9628d83216a21cc438874f0f0a3a5c26482ff05fa0e6c7558ecd038e370a60bc04b137226ac29889dd131222b433f8b4710ca3cbc5ef8bc30e9e132422c8928948b19fc4f58cab1341012e52285750a620aac93a804b11a6260c44a89910c8e373c35941cd8c4a195c0e686008097012c522c6c726da155c2988a4526b2260a522ced50cfe4f5c60b8a44a7af15d45efc67f05564e3c5ef8f2f10ca009c5e1874f125a13229b6c5590aae15d433f8531247226a49c08f150cc626941558d6713264d1c1ee87e10fca2b445b58a07080618241d48243266628d23a8c13d0ea226e44d5848d131214c49b6924da49a277a9b6c9b9131226ac2468c7b265b1b1c4ee4f15802200549b64ed5a65a51823a8c13d0a621d4476a8983246a4e2c78a8990a7171b1c4c74ed5855638c409e8ed50ea214c42ab938b0d8e26fa9dcc63f18994e2e24693b90d8e305e1fd89a126360f743f087e50542305c5688b6b27160a8c1d4886328bd4ee63638a44a72b216c4b553838022005400987f49dab14c49c18ed513654e0e3a893818d8e26c29b6c0131085377615782b103c23772979c63f13591d4629892f30ea2260a9acc5310ea14c5e7539450a5e714c498b92f326b24cb64348c971856265298bc5311ace3cba988c57118b2228a979c48d18f54bae4138762a55f0d4c610526d9b6207a437d8a6d818a129a0f4c61d03d229b209ec0bf131a0aac09e52598cfe52b2917c6af245d48f615393d6a2f7146c8bd521b87e24bca900c48f0a05405e02b9016a3f70b4407880ef24013e7e01b8f9e9cab507472a51b983623b22424cb8b10912bce0138af29ac7462c6b14e07891a381a496c03912592b8e51194ba8a97152c57151a188e24faa083c199020d45ee98b8e38805b080c01642078b02081a8b7c4b5277145762be91faa27b006c8a950cf8aa6457284cc5af2a592a7654e9108a0ab068c988501784d646827ebc45122dd39f61098e7c9e6f0bd479b4fc588e649b202fc43900bd3d9e25a90ce9e7306449b64eff853244f277ac3a31e71015e13580569d671bec5ce89ff040e289263dcff718f530f67a783be984715a41c44bf184ae2ec42b4867c91270d4c0d5889287331a144278aff173e075c42c86ef113e215c64b885514922bec18d8a4f018a02f442688df122e228420c83e1136e195c4dd8be9189628a4248903f177a1ebc4ff8399123311fc2b543e1a2f651440f0861b1ce62e7432483e114491dce048838a8caf18942d3439f8d12216437788551492213c18d88db122622744d589ad2472)))) (q (q (q (ReplayFast.packedGroup 6 0x28dc0fe89dd168e217c54d8ae5162e09ec63441fd8c7a4bd431285ff0c02108c12081fc946f277c51b853d216a248c47588ad091a51241ad887310ee21e45e1877b0e9e325c3778ef9059e0b4426490b1203e03bc37e8be1040a1b6c1c78c0a97c322b44758f2d0ad528de14f89748e43123477c8be905621c242bf85811f1d0636341804b06ba06346278b191b8628dc3904ae1802a41ea51bc683009618f42c4863f146e2b844b0852b17c2155c8614be18a561b141b88b4b1da52b86324864b0c7a0cbc5708bc30ef61d3c5f0809301221dcc7ac857297c312347b18ef918160cbc74180bd0046288438487a917c214c4362834d059e0824737862121b6413c5034be1996e3cd41df84411bd928de341804b146e12345708bc319e233f4753948515c21d3c7b186490c9618f45f084cd099e14c41ee91a512d52f86197886103561f140c58fe88e4323dc49788b90c7a123431f864b0c920a7c4bd87210ef61d3c77c919d0eca16c492c80ef099d1c864b289e3053e25ec5f0852b11ee24bc45c87970ffa20d439085310d8a0d341b88389176e15a43c18d5a8e431f1465b90b50ad61c841958f2c97c303a45e78be11f15370e341804b06ba063462786cc98d314f42468b472032219442f886917861d3c54d8c971d4e3d8c74b8b450f8a374c4304c4f8d8e18f42c4863f0c8e42643a885ff0c024a8c120824714692d2ea54842915ef298c3edd0bd0c0d07f68c5940a831b1a0c02581fd0d8e063443288350fb6259433b92ed0c1214ac6ad90848fb7063441a8c8d06ba07f4363818d16322bdc4328b470b1222e449788f7106a1e5c24686770cf62d2c3ed872096971214195832d0e0220a400686228e4311fc2428ba914420e141ab87050e423cb257bc1fd031a2194341804b168e1b1c14f897a83fb063441a8c8d03f924261978bba83fb063443981fc8e4328bc5a585be875b0d5c1c441fd875a268a0c6cb19031a07f44b3848d0e9e14f45c5895483fb2e243798b19031a1d3c6788bc306ba1a0c0258adf03fa0f749f38c69286216f429d853d149a0a7c4be41fd9bfe313c0fe46f387c64f522dfc6f3173a011c0f1822283fb2e240fe848d0e9e3d8c5e18adf165216242528ea715ee370c2df8a250dbe01440d586f30e42011c079822121162422627c48d0e9e3d8c5e18adf171212947538af71b8601446274dff97862e4a0c6cb19031a2f0c6058c03111a240c5c4874f15ee25541ee93e718d216f429d853f18ef027c48447d587ba1f522dfca250f4a373461e848518ed0636341804b0d8e063449788b90ef60a7c4bd8c4f040603bc169418d86ba2c645e18ea7091a1d3c7b18c0b19fa2ce4341804b171233c43ef8af71b860f74a18818d053e16fa6e1c58903fa373257bc3e3072a16da2dfc48d0e9e3d8c5c4934912d614fc57b8c69075637fa0c6c74f091a132429d84cf031a2f0c7538f6315be2e2450191431b8616fa627cb8903fa1dec1018ef90b7a0b3c1ab890c96331a0c02589ab12ae313c41a886519ea191c58c89b299eb359c33d4b198d8e26c458c8a06989f255c6278683009626ac32389b30d8e2c644d88c1113252ba61978ae8989f1a0c02589ab189e33d44d94c4f989e255a73cc67718f20e2a6f6c4850ad631645034c4f8d8e2c6482889b0963326c4304860d135a14ac6ad924d1e291f7e30f84850fbe19d232ac29f12d90d76341804b1fbe0d7448188cb111a257c4ac895712ba531c4b3848d1d4214f466a8b190ffa3d0c32a4b1987c60f9444689030e9e2e2474b8b19149a28de14f895086bb3f7c76a86990d06012c843835d13ae273c454891f136e48a4a9b8a3710e6453c14f8972946f42d4246876f0d6621d443b8cc9192e19dc8588a2f0e0220a46f6862286bb0d744dc8fdf1382191c341804b10321b4e14f896e8a9b108c86590f500390d768438fdf0d06012c36988ad11d6277c29e90b50a9a28dc3fe883506ba42c436b864f0c9a313a51bc1e70f022f0c73c454d93be14f485a8923115a28dc439854c989f1874339941f120115364ef829f0c290d7643988350a7a153435d867b0cee0d74546c61d1e5928de0f3878116521dbc76c8c4f0446030c02391710de91b4e2ba9087091a3f7c7d88a8d0da614f432390b5146e448c3fe8dd30ca92a3656f8aad1519448e3c08b29151a3db4891512d89821bea891c1e7091a1e045e18b290ede313c9368223018644b2369c575091a3ec445e8933134628dc879853b0a7e1edc3da8afb154629c493686d322464b02879c3dd19853e2e82c8f8b1cb1421e7ef89ab135226cc32390f29fbf1b1c76a4fb1807200d401b8fde9dab1a0c0258ed512be25744b2818f12ce3ec42958ec5210b49347694fb192c233048434ed58d9a1a0c0258ed513ba4a944f19265210a18fc7d852a59d8a14ac9268bb6a10b1e044ea8cad13c53b56341804b1daa28244db848d254a27b4503908510c94a967629275a49a520c295c2a70a5549361529066a1bb0dbc9338371002a54fa842d2170ec9419e04285590896402e215921c9dab28244d4452b8cc609142958ecf8856181a762c55720b610a43308a0d0a2e1b2ca3383138626180a744c36f28b928266ba8a088cab15d42468cd507ca1ff441a8873216219542a687051d122e726e1c35724b136a636594669adb53f41574ccf9d9e) (ReplayFast.packedGroup 6 0x348c35b4fa9937e26c44ea89a112ca420c4a64ec58036383a71fc2690b4a11240344d93a86e25ba675d14113c931b663689b884d316a413485a498cf26fc4ee89a1129a3f6c4bd49318f720a9c152807e8f730214043900a89af0a9483d418da4ca356a05fc18d0502154c05f8299031a0a042a980bf21a21b1c6c990871d8a485c7d78c6724ca1ee426b929509d2400449889aa89af154c95f84dd07a60fb4070938d069a38fc26b895f19d6277271fc9b119d6255a26bce3f09ae45a44ce4e3f93424ee44f14d93831a0a042a980bf0d8e448c868953b210e38bc1b7852b1a2e499490b8c670c7a0a2471f8c910a5e111c6c983d30b6e205c5c4883528122f5c7d489b0a247021c521924d297d43460c682810aa60a7c05f5087831a0a042a980bf0d8e0a9414f953b0d964344843912320ce38ba843c18d0502154c05f86c72a761b2c8435123a0b60c4456b50d18d8e14ac843d085210d432e4af896712ca063c4ae50c780ca018c31d50c3916223bc4938a2aa17b22a4473891f1455421e152829903e6169c1a38a34a10b114431c507b808200f42714fa993aa26842ba90f09e4730946bb4edda84e27723a4c749131d29d60f38a748f7326c44ea89a107721ee26c9d2ad0a2d2d2e26d84dd0d462d2a6b5cb4712a10a061408d931dba35ac4c88e8513be25f4791894e9dbb06342748d93050235ac96392931b0a0bb434b8cab0bad35ae6c98281017e14c46b593388e4b1c944bf4d938d9a3b740c68281017e14c47d484e91b253ea667f8edd050202fc298818d1f52364e14b8d92a0db175c34b4d939b26277c4d9894f1346259c84c80450366030c646883d0e5e046a82ccc8d12fd3ea614b80ff05d63c96151923e9dbb0a0405f8531031a3ea414b85d71e4a3b74718897f225e24ea7d4c0bf0aa20a5c3128bd526a20d1c15085070b5628d41338ee285030a04366481984960c5a361c5171f5214421aec9e31f862592140c35d05021b0c97a8e3f053e3ebc40c8be49c7f485c71f4fdfa9d6382c2b846bb93a225144cc81b3090e1aea361c6c313653ebe56d896c88f353ac70585728527143c23c851f05253a5e4ce912f12913a0e6358c8c9ac715442aa92049aaf44d443a4d1d90322762676c9511f8625da627c2d125ea355a56dd21715b625da586c6ad08a6462a56dc97312ea4ee44b54807a79225ca361d21713be275c4d193b913c91aee2b88b0d1a3919464a89059127117d635d93cd0d7634749f1428186ba0a7c14089ab136619444b6835b17563562140c18d054e0a9414f829906ba0a0427480dd0bea15540db86c3280a3a5c2988f8b0d1e28cc28485a714aa075c1a68ada8d870a9c152880320f6201c67687ea8beb54ec28f868f1c1e4a2c1e4851707424ab2140c18d053e0a9c152829906ba361c7418531280a17d42908a330a122b5452a8c4f069a0a0436181d715b7358c4b389df12fa268c4a7820315b5358e35d887310ee1dbc5c48c97185e30ac567899a985f25446178938989f06341ae8299053e0a941538e830a62358c2fac2a7054a361c14f82990b123e2c3048ad5028a14541d284df01c23ebc4ef897d0ea2313c2fa4fb1902a49da7d7d2f51f5e453c673c35b19ce21ca7d7d3df12ed358e67f818d054e0a946c38299053e3a0ca02853106ba147c2908a331ac6142406f8fe704760c5c093834d01c20a647d786bb13be25f44d18c4f05a23234664877c9f5f21cc43b877b192e0b447c7cc2b12d53e2e86886ad1dab107c8c54e839b0e136c26e8e8307420e9407e8e0f0a1e145c2908d2d036a1a447894ea18b4a1ab41e1918a9d2f2b5435486a7218d3a0e26d84dd074a2d2e173851686bb0a641ae8b4b135626a44d986471032195272fc4db0d46143a5a5cba716952f8622783d096970d740c68b4b053e2f825a5ce5f1a4e2d2c15382a520f61fac3f3908f1031397e2748dff854a0a9c6c38b4b88562d2c50886a71fa12d2e7f2943519110d76366835d0c4a462c5a586ac96332c6496c4beb97d62e426f6cc970f89370ea75838a9ab7273c4ea93c513a131a631f878698cf273c4ea952313312f9693189d68d774bd435d4be1a78627aa57bc06500c618e22facfaf24ed06360c6868308370a64025435d8c4e108c99e935118ce2f9420d851702964ed20fec5ab06f2169a0c6c68300960d740c6895903fa1b1c4df832f0bea25bc369869f10ca2e244dd927713711b4e295854d06e246dc6ad84290cc218a457b45f58d8e26fc1b692f10a9b14ac82d924d236d07f60c6895913721a0c02589c103fa191c4df8b4710be2a6c35a835b0da507f60c689c106ba26944ac89b911be245c450868300960bd462781fd06b615344dd857d20da21cc43888790ede1dec72f8823207a1bbc72782cf203e082c10486db0eb61bf411a85f48a9b18942a686ab169728cc12092d9232a2c6628583168a9b18947718fe50a9a462a0fec18d0d061b4c025418d86ba1a0c0258b19091a063445688eb1246257c0fe86c713ba0cbc57289d90d3e21944348bc30ede325c75387c51696191432189ff055e1d9472f81c117792d2e0c6868300960d7458c895f03fa1b1c4ee832f15ca276434f88651786302c1d4886719921dbc30682af03ae16a4704867495cb14ac51b8371057219845a54a378a56416c92682b883fb1234341804b13be)) (q (ReplayFast.packedGroup 6 0x4df4451832110ce410c9ca4cd38aa614c43638cd324de46ec9db863f2747251c4dc898912ea34de69b8d9aa71b06cc1ee84871b2a4e0663a8570a01f2194435876f0dde403c6da4abb87ba2aea9bec98312d225fc02e893aa6db228ca3453619c76181a40ac81519192bbe1688aef23894d664a28973130e2d0c4db5351a74e262234ac3c51c1e1a548e751bba4de334c8dd93b6a6734d9c25e4e7986424edc3069339128e06cc73c5339a76e543441a8d0327294c363198378a5e301741ee867f176501761ee820301d201745ec52db8cba529a963c3f512690f265338e0f03e6019c1e451e19316263c8f08952a54f46741d289349f5302fc96383789bff10ac7164d918c1216949324d658cbe181a680c0bf047634042ac837123ea1b1c152881982920dc42ac8085053214446b286cb1031340614f823b017e37fc2a985571a4e0a9c6804d278036004c1fa86671b21340611d8dff0aa6042c05f8d0119fe174c2ab8531254e14ac363868f0d220a6491f8fa91f5e349c69dc993135244bc49f4d27a4ca34ec92092db1a4d34ee69d88650f021dbc69382ff12b9349e3788d272093079c4aa4fc18c161bc47e0867c9a030a941538d00a0630e847074d0184761b1c11d8dff0aa6042c2ab80bf232a199c1b780810b920e94144829919fe41248188d00a093412428a5031828a34b47c58fe72061465600a803e9bff0a9c6ff82a523294afe419867ca32b02fc2e982a7017e08ec8099195254f005404a8f1529064e0c31e865b2437200c626c5771899465611d80bf010624c43638c6ea0270dbc89d4dff854a37fa808d01313413e2e0a28d2d036a049a680c4ef1a0137fe11d80bf007e318452d913b0029318633283ef0b912b9e21583a725863bc252bcc610d65225e4b78d9309910fe623984770b9108ee15280bf0d9a0a9c8ca823b0a620a6414f8dff010a15540a481a300fe295c33788971116174c1e983a51de2147c8c58feb044a0fe44d9901113c9295e58c8ae6912f1b3414f91951bfe02fc042866f042a172a1fcd3f507f221cc4388cf11046225c52b89ac9bff02fc153823b25763e2c2b3868f1bfd3e2e05f823b054e4aec9e792a70ace472490d8ca11f16295418b8a33257e462a7c5c0bf054e14242868f8b074e4b1e22783cea57f107c28a52bb8ace472449a4283850609fc2e552a593ae1bc44d14289850a0a242e55195847602fc044919527b928f64e0897d147a253a1aec35d13a9498e9ff89a485ff0bfc4d44d27a1fa349a91ec64113393e0673189d69d5f235421588cc990b052c6428a409acb35942884a638852298a644c5770c823222531c65d14c50a3e238846d17f908ee11d828f0112021c95d4c85a92a3212147c28f0d99296e49a808d14b6172a147c23b017e0a941474c898bda500c35a428f854e0a7c18885110a2e148464493cf074a3e041478ea185161742644c30f1912458c03f8fec807f00fc02085cc9953143c2888149126a0e940204a57a4c62742498c3ef14090f464ea8f7312c908ee05f8ea1047632a41e882a71b5231bc4988d5514ad24c605f823b07a20a9c7508c6f195236a44988a57854a1b2c9e791c9074e111c2978c911942092a498c2a712623ddc3c4c015002641ea1e8c0bf047632a475083d10a3e2c6414f8c85054a48f452b91c90f124afa654ca410a22295e14f82a523924ab21fcc9a9136e48a445488e712ba373c1fc423b84763a8405f8a5719523abc1f7923c9d5f3a841e880bf19520224043923d0e0e31bc1d343d1817e32a404480870a3e0f4415282a7247a53041f78707052532a66aa8b191b51295e11d80bf14ae32a491e4d279cce2672654c089010e1c1c2874a57948244241528082847708ec366428d8b9a1724146866e8477295c58c80bf247a0a94290851f190a3a8414c80df053e1a0c67f83d104764afc1d2921d0a2e02148fe81b50d1e049c7d78ca923ba3ac49528d271d5e26ca952d1dd100e3ebc7e192a4a57f28cc58c83a70a1629547c0c66f111508ee52b8b19017e28cc91e8ea1261a0a7c28f918b05324bc489e921d07a608ec95f85cb0c7a0a0c13686091f014afe11d827f2889496632089aca023275c2bb90109f770d6c6ac4f81954a488c878848d257e4b1c4f285771f75295e98d8ea119fe290405f829f0a22496414c8a570d1e05148fe869101be1ab40958609195332a47d78d270c8226ca693c6411a4d32a65528faf1a4e488c878848d169232a47c088729633147c8c58a330a4228441208b18a57f14f495f4ca9936e275c91489731952251292cc50f0a22496491e531ba822295c31686aca5e328cc1d2850b0b92295433752c791524a944ae50f192da25ac4bb89730aee43c295fcb1328914a964d489b713ae48a44738dcf2891498e661899c991328446445259874a052449ac5cd126a1722750c0bf0ba63a8414f82a5054e41ec8e4913c9d433a8436652058036442495a4ea1817e174c7509171011246528cec47108da17228cac29f21d545c62e584750b993a8605f85d31d4202fc2e9851f14660a7c134916987924a0489e4ea1948214440a28ad50b4e169475092812a2e17328a1c57d0bdd450620f845290a7277c4be885312cd20362ba880ca26b257c9e589d8a1a30a9470750878406191c6ac5083936e26644e7934d12e53ebea0089d09a47) (ReplayFast.packedGroup 6 0x23a425d8519016a033414f884b0a6223444f189d5131e25942bb8b7e91a34a7c4348c970daa21b661589549097466c16b86c506ea38b45fa828f8e0e0a3ca1542d7a33619942e191cb17e9063616b8553031a0a7ca8c481f93aa263c4b287ed83ce1dfe18d8dc685af063436382d713ba26fc4d083dd0efe212c4c7881f052e23443f6481f85ae1b1c3bf884b131e26fc4d089dd07ba063449082970fdb404418d89648eff1b1c3bf82d7831a0b2440f88e1054221b414b88d10546237434882d70d2a383c82d808125c621f43f683a92922121c5a88e4691bb21b4468818d103e0a8c14b82a111c2287436086bd11f2237250ec18d05460a5c15088e10592346c1d483c511ba21f43f687d1069a1afc2438e471db61eda436c18d103e2384577869310da1af445b88bb24551b5636a8a071aea261a436c6c7031a0ba4349892111c228745ec83a9251a38ec00c88e50a2e37fc31e813115c6531c436895c95c70cbc34f886510be1dbc54582af1d224c941128ae30c1241425ecc18d178b0a8c8e74aef903e063415086c711c22bbc2ab86bd07f60a5c5ec88e517892f664318bc495df063440f88e11242175c34b82a115de0a5c68880632a5e2f1615187e70fe2230c3e84aefa51a12bc884492190b60632470c2c906da14ac152905b19a5207e0c68297103e23844688c71065e4a7c433886b19921bbc4908dc295cb15f415187ea9243183482986d71335238614f818c91a3063427582eb0d2e0d1c25b84bb019a0a7c1b485570ab21b0428383fb26fe3784437c2a10101216e27582eb20d9207e363885b052e063210cc5570ab200520c6c6c704320634425881f0aa63ed41e989dd13c618fc4d088151895207e3638219031a207c425c52b054a24846ca8bb6903f1b1c0c6877f9342277497389e3171218fc270c8351919063610c818d0aa629a436391230efe03842728b4b13de0a9c27082a51b0e0f1480d80b5023a207c4ec895f0c1a2bba40fc6d312a239fc97644e19f6a122c80d80b509c11dfe2958d951a55138693284e112be1b4e1978cfa89c313842a6c32f11c113864ae895512c22f5c4198d0289170e84946418d84320634152848b0a562b944908d9505324e0c72b832f054a24842958d95054e005424386d307ba0a6472b8ae11ab6042c2a687ed09d6311c86f81270d2202d470782b107523b1a245c77f091627644cd91350c1a3762245c77f18e223441978cff091613ac437860d0c4222c44778927137626741ee820310960d341ab8359103e2f64270863d0c921b1438487050a623f843bd8cee903f205c40f8aff19ba1bbc15882d3071602d4813486fa0a630444ce448b91a221bc306848a90df2344829848b93762674705848b10de2522577c32f0d2e0d1caa14a3792e633b431f8976831b1b1c10c8aef13de06341528e57065e2f145f189cf146e0d347344be3865e39e430c8be29cf349d482d8203069a212a72bc9210a563b4c6cac5570cc2510a6adc011002a00ea623c1b502da45ca490c08720cd06364f784eb24ca31c4197818d13b224844e7418d93de31c4197926517c60632490c921188e2382669d06715c12bc624387fb0ae523464b588d112dd2bbe10c877f15e22f1466989471372257c51b81b301d20d345774cd399a615344aa90011331334e49b900112891536101804504421d2c3a98a17150a0b3c3ea834d0a992f164b5895112e6121c30c8fc917892bc6363877f10b731c4932832f1ab63f346ba91348eff0a6410c448b929225dc4dd805d1339086624595190efe122c36389ef260a4b7c1978219130626244b4897f07ba080c425834d0d8a18f482b42198efe122c1b484eb0d8e27bc98292df065e334c6ca8e570752216c4cd89751b36121c1a78dc710961e5c10c8af090b70cbc9ca885b090e4d944b74d95a1364f2c433886b19921bbc6cd92068eff122ca8c86c70efe32564c7897b129a32544df4a1da5ee45dca27486f8cfe3caa3bfd04310de122c1b486c727464c143bf82ef065e1a5c50e86630cc2365473c851125ee12bc1344e798282051c7f1920f0551365685d885b22952876362834d1d02182450e486f85364e8c3bf829d1b2a416c1fd886f26b63f2c3e84d95853a0a6c94883fb10de4c0a3bfd3a3213615f431f8e7926f9122e36385530aae156435e877f091627bc9704cd3a7620c84669834f10b6490a669c97520ea25ca245c9ef09d6334c24588bb0972033406982a91fc6090a245c531091625fc6df9006891713ac45b848b161222dc8ea813111761452245c9690642122a669c9ef0a6231c484d93cb10ca358443449ef89d6436406a82ed288213ac17689ef06f21a5a245c4eb12ea25ac4b7848707ba234445d90d9096e12e44a883a9016a122a468d10d012e25da3bfc6c70a62154c3bf85530a6248442a986c70a62155c2ac86bd19a6234445d88f9036e0c846ca8609048618042ff82250846143486685590aae42ec9ad884126660d14056936e9b2b0c8498891bb1b661e5c3bd87f326952346468877f931e25ec4a689bf03661fcc75c877e91a349bc75d8983131225a449d82030d362194568874f11a2365275dc3211d764c464a3885b12713aee0d98ebb114549be6df8619128a26dc69b8972a423260c4c4896912fe4e3449d51bb836625ac2439310a0874e8c90885750c32))) (q (q (ReplayFast.packedGroup 6 0x155c2ac8d27054e00fc64982192706025435c8803090e18f49e38bb6807f00fc153818d0ab2155c693846b01024b741e284bd096e13c406986d110db2b543568ed5161900fe01f818d0bb518e636b8954807f27bc01f863910d900fe1e282a5007d21b6809928d1c7621b231cc63913dd2f5e8ce850e93df27bc5eb82a50b4a09a47eb90c9007f0a9c01f4bd793de404c0c68b510a3614442878a411c360524383919d054a45e4a4193d11da52f169cd8bb693df0a944f78b7f831a09a42d4949903e527be5a889ef1c712d460c686d093df063427886d10a36386c28d85570ab20a940c684bd019a11ac29886bd22f209bc04092a7161a18244f74b4393c241144ce4aef93a641144cc4921924220d436b899f202a25524f7cac115de15dc4f785771242079441a91050dae267a577c9e116062672560c9d3152f2c0c4cc49ef93de009c0128a97116927be49087fd106a374c2b5856d0cee1b5c22e8485035606c446b8a2a92431e0457685950d0e079c4b148d192f626fc4c782b51299228e912893a85b336945508cac83ef469410a418d831a07dc2a984e514d23ed41f983f10d8e0b64245865b23ea4b44058909f069a0dec16f8a5b0486311c08285d30d22182467f812f016a207c2a688a312a6121c76d92be8917456c21786c300ca36f216cc18d0aa63ed41f883f309ca0a942458c851b0d07de0c682d903ee196c24588d50aae15644688095250232846f2936091ab196c8fa85cf153a0fd484892450516222a468c1f70916063432d85570ab222ec6938095097a4c54056944a8917063413fc65b054a14ac1538d9511aa086480541f785b206340fb827f0ba6122c46883c511ba173c94092c70b9a238604290ea91bb155c2ac92c691a309a42d491770576073c25e8695815a0aa2245c18d0ba60a9414c82a711a109fe13f81f705b206343488695091644f4946486d98c2487234ac1f704fe1a440c686398aae156446e427f8c720b640c686951c7212dc25d863322ee09fc4f780cd068a0aa40ea81cf04da026404480851a4d09fe34a84bb0c7207dc16c818d04fe173c15e91cf1dda0064361427f8d2a38e431c82d90a6209fa31cc18d054a07dc16c863920261a5471c926510da27bc10a869111c226844f189d512ca482c243867d0aee389441948e19582212a436c1f705b221b2451c54d12a921b614c82ee8d2b1a4c0fb463983ee0b643498e39096e12ec05a863913de142493285590aae14c40fb818d0d221b0435e917905120c5c18c86950d4a26844f189d512ca482c61585771c4a1fea34ac86510d21dbc64b82b110d918e625d8283857a0bba0fbc18d03ee0a0c2e98f29078a12bc8fc80b3007e074c8b892810b990a0e0fb818d1c76238434b86c7261907de0c6828303ee174c13485a522ee1b1c25e863908924c521bec37d10ce21ac66486ef0db21a5236ac1b312891a564b5893d1b6625fa28cc6c503361b0c28b8401874a17220fbc1f70d2a0a0c16c84011c7212dc47484bb24ca146405a892106fa219c4358cc90dde063416c85cf0daa36d414e88a326522b8e04286c503362876361851700360e9444548a39a4e2fd471695310cce44ec1d28ea0880307dc34a828305b2100425e850f291e02d420686c50d8e18f493288a3124325ec4df898f16862532451d359114625dc4dd898b16862522451cbd711821c9c413926b28d91006141818d03ee100404282d90d2a146c3478c9524ca0df44338cc921d64ca42e54401831a0b642e794650a3a146420045cf8cca4922200cbf522760d763478a5a83ef1a54298828305b207dc71c827fa4ca0d741be886710d6332437786d712d6366c4bf41f7831a1a542ab85591a4e14c414181f724420a746be8a1d01021b1c0c6826f0d1e4a9c28a917704a209fc1aed3f313a909fe1be886510d21eec6788c9701ce37542b6856b035606c479641f7831a155c2ac8d270a620b640fb82a9003200441fa818d0cce0b64363868f068a18cc2e7828504fe09b48bb84bd016a49949ac93f31d2e403c45193cb12a50a0e0c682a50506174c14c8e0e85071a541ae892105320a9c0c682a503ee15642988a1d0cce0204363868f254e17242e5828905060f4c0fc84011de612f2200c63324ca45dc136831920221a94432886710d21e045948cc9192e3f7c9748d730cfa32b4110840112a928762ac85570a62520c859912f27050d7634a8299054a0d74688469585b213ac34a88e90ab233fc7f390de86bb1b1c31981f725de49941ae492185320a9c8e7469585b213ac4f78e3924ca33fc34a94a306bb1b1431e835d109719dc4198ad1140e4bb234acc4721bd0b660c682a105b2196c151829f11aa10ac13091770d8e2394a2942d9831a0a8442582eb05d20b642e982a30d2a00fa16cc84b031a248471d829f05b2155c9408a1d0a321a4c9154a1d879608643338eee85b3122c16c86910b99248617482eb0d262f12425c18d0542212c2e982970546234601f83c51c1d212e0c6829f109638ec8b788d111c312bc7788a0d0d1e2376940893491a31a5c79d930c90970634425829f11a223742ab85590d1e1b0435e909326fd23760c682a123361b1c3198099052e0d141278d10909706342758f291095093e127927a851f0a3c71648d185460a5c8e7484b831a13ac4f786970d8e49943198379096e) (ReplayFast.packedGroup 6 0x267c4ed89e10c7e26f440a8b7a84cb16d4201405b83e2016a055c18d25ba02aa0f6ccff0249059e0f685a6815702ac01f801d0a1e1a8c28881671cbe138c27381991a560b9c38392cc82cf0634368818d01560074287803f02ce0da4132832726562efc1d18087259e1b122e1cad500d21ab413385a684cb38ec1324167803a02ac288850f1482052438389ee82470dbc36240ab831a1b44044801d0a1e2efc0428511007e06348128e3928ca059c055829901b2139c0918ad51965048e1b792170d0a21546648a490b861b1431e829f146e3254841860b0245170e4cd89d919a2273a28ccb0313350c9e25e84b7262a13c40698e3e84ff1f44a3587f0824727644dd934d133900760c68553007e09fc28d801d0a324e1c342401d854a00fc2a9855707f6048c13f85071bc2146c2ac801d17c6004216bc95f064e277213fcb5104fe048c0c68553007e45ec27885c307520b5c4cf89bd13c233a44ed42d7831a154c091827f22f613c42e191f9078e0f141d4803f0fd60a6ca0c82d702862b523f5c18d0aa6048c13f917b09e2170c1e283a9007e1fac16b82a1297a48cc344834f10aa216452486ef29c91fae0c68553024609fc8bd84f10b8602cc8fc45c39c3612f406994ec803b200c00e87f50fd6492c41c451993c2279c306828e84ff2d44091846b0aa600fc0c682a504fe0ea472083c521ea0b5e401801d0fea33a43f5427f897a12dc27880d3019a21b44f741238a62063468181230ab2154c01f818d05ae0ea48fc850b242e09fa285c0b3213a53646be42d78246154c01f818d04cb386c1328685297a2154524946b248d048e0c685311a06048a132c9e113a6182c1474123831a00fc13286bd024509962ac85570aa641541b7926719260ae48db801117ba4e0a091c18d007e485c2a981230752099413fd265051e1a14427885515f629249184265824647e40a28e4121ea0ea40c6803f0aa627bc8c4831504320f04304863704ca0a440fc827f051f267c4de89e1012e276a13fd2170d0a213c42a8afb1492164c4e78a2913a1048e0c686d1007e154c2ab83fb031a409471c82a709e227bc0698219074e143420f8a5500d100fe01f812304fe154c14785c323ea283c288948f0336365452d428f824600fc2a991f51ab609fe32d85532026510c5218094824709fc01f8553051e048c28c91770a360b5c5e2826922b612bc26e42d7807e09fc14786650246154c28c851b031a45dc31e8d950b82433c271850b235a303c0f885ab0c120b5a45dd4f90ce914662878511265636cc059946523924dc2147c27f007e048c2e18d170aa6143c2888d75291e066c04a8d952339048e0c686d10a36048a080c55301120fcc2e78101051d09fe2e1827f117600fc2a9850f0a2238eca3290c103322b0c26e83f10082139ca7880670536344213fc8bb007e09fc2a9851911f2318494694e316a123e62a98519031a0254368851b1ae922ee01f827f0aa6063445d8665190a4b741528ca89177154c809818d14861b448bc851b17ad09fe0c692dd007e154c28785111c76048c13f85c126e24af213fc55319a5048e2a985110a1e06348098a4102921c1c5ec403f84fe170c091803f117647d454e865b141e523c1fa8d950b9122ee091865b007e155c2ac88bb16fe23e41fa93411b2a02b425e427f824600fc13f91f51ab72a7494691f50b86523a13fc5570ab2349c091865b117600fc0c68d5b07ea09fc00c842b1d5e14540328d7c9ab7176c49a427f87ea0e8413f8e388247048c5a84bc5a33a2efc2d28af71c7d048e6ad8123178a00fc0c6851b0a1e35ec8ce8bbe9ab7170c6ad4519810e14626adc03f178a048c0c6850f1c76386c368850f1c76063481294e3016a021c28c863d192a18248ee86ad0632293c4f0860b13a53256825868913c2274c7e189628247048c2e1c51b16a10b5e6ad8685133e4eb44f3412385ae36545e2803f031a143c28880b3291e519425e84b70d8a170c6d9807f09e2325409191ca9b67006c0e794f1089216aa6cac59d06f135ee2888e1b28ca0504a764d758a1e02240428bbf28c92876043819b06ea28726adc84f10aa2b44664869b0db2268216bc18d25ba0b5a52fd26515a2208c6ad926919ee297ca3b4d5b93c623044ea4cd3a91e1b1216bc18d0da206345e2850f1c76386c288803f1c72409495e948f09e202ac09181671ca6021c362806705ae539a5e2c18d0a622f145bf8cd31a07146c6814b7f8aae15646938b7f078a237268dc67d18f2221a677c88712d5334e5e2818d0ab2155c01f88dd126a4a9c1d09315204a1b425e2c18d0aae15646938531007e334c28d8cef1a36324c0088bc49a3706342988cd30a3600fc2ab85591a4e33bc040829d1a36267c4f3898d1e62258a68dc687109e215c5688c97253e4852677cd03078a33bc4cf89e113ce30ac3068f3299df340c6778685109e2b4434d929f0c1252642d54d03a4ca340c4cf900713cd340e342884f15a21a6c677cb031341334e6698c718d7a31c2676c60b1a79334e5a886670aae1564693803f031a45ec13f8eef0bb6325435c80ad01664ce264ac019078a386c154427f9f8a0e841d29315204900fe13f803e98e3155c2ac809497eb24c400a4be3854e020201fc18d007e0a9496e82a7202606342888d7b029200545ecc6d113df0a9435c403f831a)) (q (ReplayFast.packedGroup 6 0xaf486f450d849a0a64333801d0aa614c4342884d142e101428689ad1376262c78d83d3052e25dc1a78b67059d14362a985312566093414c8aef0d0a213420285310cce3c6c1e9884f1546215c64b85590aae2bcc49a8d95053a4d0436883a729d2143420f94190016325456a4b0da08a25fa579c685109a101414b8f1b07a6123450b8667214225cc9fe917f059e07e49694aef803a264c562c53116052b0614b896c94ab0d3c07782cf10a200222eac3e307ca12347de82091df21e944868c3d1cd511ae31f848d0afa33541f183e5125622d43f088171cb228a4526845d853e25e21cfc6fb158a15aa185c9a512ae0e7c4c0428f88fe0a3a076d10503c21a144278afb0c16166c5e6866b17820bd4426840510462a8c2468f631e363964a7e8f0712222e7407687570f8239d411a864306150a5607084ca852315dc5f4428f8c8619ea131c1f9091a2d84264424d803a154c298828f049a012c342884d080a4fbc581899b0afa51ea126c28f003a154c298824d052a1b442ab85530ab2349c298801d1466148428f8fe70c620a446ca82630b56267c4b1898d03ae30ac18d8d4f0ff90a4633385cb1c1e084c8b44263803a154c2ac86310cce13b42988d950d0a16ac67f884f109a215c42c81d710ba098c57f8405192e1bbc360829104260bc486f92f9253230bc1a794d0852b0a54154c68519c6215c64b8dd30ad6382c6b38ac108ba15dc154445d8c162b02154cb0312aa1a1442a8b6b109e2a8c5608b031baa1e745798994852b267c4f089d3135e30ac2ea86f0849b1b4414a86c104990a5633385570aa6156469382950b924a047074295851e155c2a985591a4e199c22e88dd04260064154424d8aae154c2ac8d270cce0a3c2ed8d9529da0194031824d052a0a4410982a9003202cc5f6445d8ba20fd41d280190a2a4e8484e94d8851f1af4147430b8be211746b9428f854e0dbc368830b08d62f64147430b9466142452a428f8da20c2c28a936706de29542a98531054a020420f918b00d2463431b86090b520a3c0eb8689109e215442b8aff1492325c9238c0f05650c2e2a9855707f61b4400e850d028a0a9418580810d5a0e9c56a8be088d70a9c2ab85530ab2349c5ec8cff0da20074276846b0a6202042e485cb254e4a040fc82130a2a042c7c590d1161a3ebc3048aef133e274c897894a95df1a14427884d15f6285c9318aef0de241248824bd98da215642ab855317b2349c2ec4bd988d62f641bc918d22822f8a5ecc2a70d5202045ec860906de00742a98531028a145418b840d074a089414285d1051e1a14427884d10ae2a8c4118405192e4fbc2f894db17ba32566018c0f816a3fd40bc4bdd9326025c4d54bd995aa176a52dc0850112296c8fa4bd7988e049a5bfc7f10a2d2d461b886c4957f019c0f94a379eda240a507cbbb127523e64a389750fe6262217bc61905ed233631e88ae916f019403188cd0c7610ac99b486d815a1ae23f8c46d074a1b0a0a6c065083e01fc0a6470792e6273c652863f0de50b5e16b898888bb117c02f427f887a15aa0c6c9e30aee2752057cd050d5900fe5958938803b063413f8707131a00fc0578369003a11743f8886d0a3a45dc28d8fe313ce169c0eb81f114ee258a436d1090a1e14442118141028e01a47f1816710591fc60c692dd007e063413f89db13a615d422e8087133e121c057801d2212143c3f8928d137a386c1ee896310da18f42fb8a132582186440b881d13ce2bfc54290250d5a100c05a83191e8121b600e827f015e44240c68511028e20b42878423028201a411f91630da1117600e845d141e1984a54917688bb063413f845d1d851fd69268ec28fd707c4724427f8fd61c1c00e80af007e0da414d8b510a364cc413f47f1a21214441fb819915211fae3838b51007e02bc1b4801d0a361444287827f08460504998806914221ab40b383191c760a847a390968e0f0074057919f16a2146c31693e088bb063401f80af003a14ac1b480850da209fe28d94e322124a341e394cf0cad02be0c68553007e155c1fd8531003a02bc45a88f31256267c64989db137a09bc295866307ba121c1eb8403075209fc36843d7890e0f743da8b6b14e210147b287ff17163d1426886490ae219fc24c817f036616ec526886084ff146c8128e3910c64c542788423019a034c0408a11265d02be0c686d1007e14c400e80af04fe1a144268a1716060c9e14b905c84ff0074057851b0ab2155c2a98531007e06341eb842304fe13c471c8f3b116e3b8c6ca81730b8509fe00e818d007e14c42a985570ab21af405783d7084610ac28d851904fe0ea471d8ee30c4a36542d383190486075c35c82a3064e2afc4aa427f8a36409406680d3142201a472d827e87af146c91584f10942043428c8b0311ae243c4ca895512fe4e0c342831b04de213442b8893149e101464b8f431d6e032438887050c920f947b243278d0a21545b5948510b21bbc4268a17109e2bfc9a78f4b064e260c4ac86f9090e227c1a7831b07ad0c9e342884d080a21545248b6b07ba34247a28b8b08063d9405380f10cfe1174a4040af8a36156429592b7054a086435c40ab86b2280a00ecb510156007401f818d0a36144428786a3064e397c27184e705ce0664057870729c60a8494547078a36143c28891a505324cac7769024864f) (ReplayFast.packedGroup 6 0x1234427884d0f9610142c08f1b103639621f0c3e10da1143656f898f1e86302c3e2856b04fe3cb42868f608f6326945c2898087c32f7c5aa88c5049a1ec414b801d0a6214ac2a9804b0d0a215c64b8dd310b21bbc42a8a49109e2bfc57d826f19d200e468189b911420f82681c3d300721a1442b8c971ba62164377884d080a39641508d0307ca3424164826f1ab630644304d5b83560d4c1c44d09891a1a144268405013a3adc0408b5b0752218a668c685109a101472c88590dde0c6c94b889f19a2293a681c685109a101472c8039059221643778855199209bc4af831b252e227c5278eb710c2119623f84650cf533a63428857192e374c42c86ef109a101442a8a49109e2bfc57d8f1b1372228446f83e192b23d0c18d8b9f113e293c0eb80bd07c226dc3128cd38cae36542d543e18aea0f82462c24d003a154c5aa8bdf0f622314295804b0d0a213c4c489830542334c4c3857520c5334e3128fe524a132ce2c08be88f6332cc00e8553049a14ac0258685109a285c9a583d300720074298855304de0934295804b0d0a21342028857192e374c64a88590dde285c4278aff15462bec3318adf0f620f941f1914919a632ac4628973299615d430485930752218c14d935a99a739644a8831b1f260ac444f8cd19d6e21823d8c68510ae325c2988f4310b21bbc42a8cc90cc609bc4ba834f1dd2257c46294cb0c121b5c3d8847f08ca34f2659c01d0a62154c137824d0a56012c342884d080a215c64b8dd3192a285c78d8897272626e264ad235112a26244c189690992133407780f1121a16048bf4bdf849a14ac2a9801d16aa012c4d5801d0a6209bc2a989a50a5626045c282970d0a213c426885917be2bfc20286ef122622744ab831b173e0ac444f8eb703b224325efc8590dde213420288551492213c4d28913113a14c47b284c90c9219fc2dd8f9f052e255a5c2c8db122622744b693430d1a213450b8405059e0b4410480ef01e224347b284c90c92125c8a44b558da200745ef89af0aa626f4246824d0a56263433185570a62325410985d1118a2e141e989d3052e258c6d28b550ed5325600e89af0aa626f4246852b131a14c44bc8c950ff220c43c98f430a562634331826f118a0d3c47988b51dd2221c5d48963063a532c7968782992b101450b89bd12f213241a783d316bf2d7c8484bdf8d0a2f7c12685530cc614ac2ab88c5192a260c659896f042617445c289b7052e09a2659c553109a285c42a8b6b0aae0d3c16781f921222e141e989b719862652654c31d1e593256126884d080a198c29585590aae14c478d83d321223bbc0fc82850c02181c312842b26820a744268a1710aa2b644278aff187e33644b98da512a130fe748821c97bf0074126852b13021a144268a17187e0f4c5ef4c3f8cc6424477781f912da4d0c1674bdf803a154c12688c50cc614ac2ab8bdf0426174414b8b8504b52f7e4268a17003a26042a989a511b622742ab853112da4d0c16781f921222e144d48a550c12532c12d4b858c4a3f941fa4a55909a101426484970cfe134442b8c97142e213c57d859314aa09fc3d58b03077924561d9891521f92bde5c38bde8a1b3d0c3e290e684d326f4721895884b726bc4c089a91c86255a126c24d04d21434126825b13a2154c4dd801d1a02262c49388ef116209bc298899d15ee258414b8977069e2e1436b8c2f8d8e499257bc8c311bb1b1c4f1425b849a007405f85531a0214346178531052e199c1378af704b626dc46e8994970b20d441e877b0e9e1bbc16882cf1e8a3c6c5d480ef03f60f64500425b84b626644b9834f187e098e3bd874f04c60b3a12dc60b04b625ac5f186f084b7182c2bb848d170a1a043b287631132235c37787fd106a096c5d48f4320092bde57b897e985f14c43638c2f12aa26644bf88c3134130be9328af717c61bc44ae8f3113a92f8e57d8bdd90661b5a5c2c48d0c162e1257bc98711bb121c7e0450d803a093429889ad0a1a09a600e80bf0cce34042ac85570aa6174c6f288dd25024a9c2d282690d8e2bdc84293a08a1b26a430589930837121c33e90ed107509362868bdd049a00742a9841a97bb154c286824d17ba26eca6d82970d0a21545248c1e97bb09345ee85890a1a0aac00e826f0a6230bc4d6868511de249c4ec848d109a215c2028c97099a3c6c5c58f4307ca0f8c5f1868510ae325c4268405181a03c407789ff0e261e9c0638b5b04fe0efa617c50d049a09bc2988c2f091a1a1442a884d10ae33242028c97099a3c6c14b8ca90afa25d40788c94995345fc61747b1891a1a144268405099a03bc0788c0d1ec63c6c4ff87090e261ec406383e91e6a2d6a64acf43133638441ec86d70c222402617c50d049a007429889ab0c7e303e50a83e507c61a14489889d10aa21345248a17080a28a460784cd149a2b02607c913113a2b04055c499015647ea50acf6514292f762a9850d0d0a21546648bdd1376536c5f6cc41136d2f8e14b897683bf0f8c07880ef1d66243430e81df0f392f76286801d0d0a2d9c4278bd9891a34925b3c68510aa33244d689ab15de26a25b0c685109a101442a8cc928fa14649f78aef8c1627ea286c24d053214344c6801d135e154c4de848d0ab214c4276899f090e0a5c4bc834f182e252c67f8aef034e15c4579cf5907112bbe14e810b024e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11aa423c53b069e452400280528fe712fca62478f84de007425f82190caa012c018866329ae1234342884d080a3d8c4278aa315be215c64b8a1715f613247a18c9507c60f948a489731b621f144ff86fb0c3a211a232c48d0d0a21342028f6310b21bbc50b88551992213c55189231312273c4ba8db1069e0b4407880ef00a61324232846b95be1fcc4ff445d931225d44af836b869e3ba2091c655003a12fc10c8077009612343428d25109d01de32a821902460a644ed852b13c218fc49588f305ea09bc357846b0a7e14ec03b878f08ba1e5440b883324ee19ec1b58c2288bb258c47988b5091a2a8c57f8a6d08ba1c8631f9277145e2e247968eca88d70a644b1852b13c223cc45a826f08d642d457f872108ba49dc517881d1e5a3812390c45d2a023be2091c8930062048c14c863d0caa14ac24682190d0a213c42a884d154633242028adf1ec62b945ef848d0d0a21342028f63109e2a8c56f88551492332457f82990a5609bc7b78b3b12c214fc29d8f07053e25844bb87211a3e0cac7394b3b8d0a21546648f6f14921bcc246884d080a3d8c2c4826f0afa2cec5408c0f8a7e1b943d58c3d223d2f7e13789d912be14fc7838b678cee19ec3088f2c95cb086432a848d0d0a21342028f63109e2a8c56f8857192e285c42a8a490062048c14c863d0a5609bc26684c91ba60a7c5728b6712ee3be468f933e96cf19543428857192e1234427885515462b7c42684051e8600c4091863d1ec6332413786770cf618443e28f2c95cb1a144268a1712be25d477c868510ae325c7a1884f15462b7c42a8cc915fe09bc5178a159e5a19ea449c6550a56123410c801d04de485c342884f10aa213457d8aa31492101456f8f63142a18f414c8893116e2a045b0829f15c92d86246892713a2258429f926d13fd2b9690b868510aa29244278afb15462b7c246884d080a3d8c45b8a810a7e1234342884d080a3d8c4278aa315be21546648afb1ede27fc91b897324da2542560ca4924ed22de49189d9139e2f3445b4a1586de246601886c48e43285c4bb872112c122de4ec89cf12be14fc29d866b1e0e28aa449c4bf16c1195600e8893043200c41b486550a7626bc45b8919003a26045f3865712ae075c8c94919803a26bc4c089ab11b6244c44e84bf135a0c2c31f8ac1118b1a3442a884d1492285c3799148916f00744d782191126260401889ab0d0a1ec44268663142e535c9ce4893803a08644d589af0a5648e400e852b135a18fc3428855149216e414f8baa8f632d9c4d746558caa086400e89ab135e12fc13780310f62535c31e8663135a303c1854655843200744d589af0a5626b431f8a15122622744d7868510aa21345248a17080a28a432a886187c60f940558a4d09991fce44d882e80a714ec29f848d0d12213c42688591546285c20286ef15be3d8c44d941d13fe1c142ab82cf0ab21fcc5ce86ff0e2e1a244278aff1546014c41f8e6f018e06f45cf482fa83a1bec2acc31d0709155e34488590dde2154664884f1546261c6d88e990df62fc430e879c8aa70c7437d450d803209342e843e18c020e0e8b186a726ad09361d28e2c843312fc018913b0516199c04482190032464210cc4bf0cce44ec14585d1202602140448e2d04270e941fa4031803a154c2ab855904263c5410c91b70022004c0208031017e077ca41824d176e0e0c9c1424d8d8e00c20efc5d3126900c62ac8557042608642a991b7003a3c542988c93049a0ae41f08bb700622b8457b914a8063007478a82b9002600443c8808b00621234344883f109e21544268857154629242028c97181639649f38f1b1d6e3d0c3e28f3504fe0f940ef8dcd077e081c70c439fa16a1a2418d884f109a215c42c88931f262a8c57f8405192e1bbc1588e591e3602f41f2886101e60d4438e901f073d0f861098c93049a00742ab85591e2a154c8db82b90d0a213c57f83e105922b84009801104321434a41882f1006189465594cd03ae334a417c01315ca45fa286c01d0aae156478a83e105922b848a58013043200443c880310aa646dc29885750a1a0a5c769450d8d0a21342028f1b07ca2164377885514920c6c20c8cd087c3155c2ac90bb043215642ab80110026007478a868510aa29243c8808b0aa646dc298884d080a39640778f1b07ca0f8c0788a031452200c42b8c97142e00c47a191492296077ca418625286a1ab48c586bd2991077e07783e507c603c4501868510aa29244278aa3091a15d46d881df0c9644a2126cc71042709341f0850d003a02fc36386630a5615642ab855304263bbc2e585d307ea0a8c2159429116e4cf4a3393a0903f0c84417450d903e0074298855304de0934295866307c202fc36388c50a1a0c8456e886910d6325c3778c2b19dd234601a88608a1b234c485898311a20f4c78d87e10e9e2a8c56887fd12321432468cde5130e36fc4bf83b92159207e462824d07c2007405f86c70cc614ac2a98531137e263c4bd834f11a2207c1e98f1b0fd2337437782cf05a23ba41c481f901c225940d385cb05da2d5634791aa903f007405f86c70cc614ac2ac85571bca24d440f8fa9053a218c9a048c5849a0f8400e80bf0d8e198c29589811362231410982970b96255c2e988c31351231600e83e1049a14ac4c086c713620c84331896d2686221c76d87949037) (q (ReplayFast.packedGroup 6 0x4c9c1921b290501de018801d00ee02fc680913b0cce0a1c363811f0486296c92e86070ba61a3c6d484490c76137428880631b79090e03b8031023e007405f80850cce340489d828b0a1a0224245835d09b9047e0188085003a01dc05f86671a0244ec145850d0112047c1fa9090823f022400e8077017e199c018913b05160214680850d0d8602140448d270166020203bc6d1049a0e0c0188077137a0074042811f054638b443783a50945047e03b824d137a14ac3318d17023e189492e412193a60f4c4ed8979290e080c3be8a491635047e12689d3006201dc4de8383131a25e41a7852b07c2276c2ba801d0cc6345c54e8085011254441fb84f3152203e408f8121007a090c304862d0d5207d449043e193a600743318d17050e0a2c4c689af07c242448b1884907a6148414d899f0a22258c661813106363b043db452b849a0e0c0188077137a14ac39089db06d22784044899f090e1e7424593988f3b18fc0428089003238b42068bbf0b4a182445d8d7e8e430214044801d2276199c649452b93c225e44e985770c1614ac63489da8a57278400e89af010a022489d86670516267c28686f1091620445488a8508b70f4c6614383853e007412689af00620a644b1901313b614ac4f088f3116a09bc4bc83830ee21ffc727899f090e3d4439043838062404c126897913b614ac56089e0849b1b443ce8031116e093433194d708b62da468b834d192a0e0c01886631a2e0a1c1a6836915ca535c04280890486458c304815505361a1c4278aff274e1a1c4278aff10b21bbc4268a1715f650749c988cf12a225cc18d8d4928a11e7601888b7049a198c22d836915ca26244c385750f3a0e0e1c188488f3b261c0428089048618243ce829b1d21325600e8c35935645f44b64b69806222dc12680770cc6116c4c194d712de4c744dc43838cc61b14143838324b921260428dff0101116e018824d0cc622dc137801d22760d341458287153a17448b1860107c202041e981550c1218940dd829b0d0a213c57f934f10b21bbc42b8c9710aa2dac6648415109250742ac8dd516d2227c7398f2d08b615aa5b4c95519862572424c6d7132510564c08987198625fa126c089010a00c445b8849049a0a8c7168bbf192a0da4342884f10aa105457f8a4913162da42d4829703ae53d25b4c9d929ae18f400e921716d110560448085006222dc424824d29ae0a8c7168bbf081a18f464a8369003a213c42a8a49082a15f45b4c5b707a6128e54884db01fe13ca20ac82315fe262446089cf052e16a470a895e849b22dc64a824d1316276498e8976849b1a2445b8849192a2154524884f104600c40448369010a1054251824d18960f4c5b8840d177e2da2126c84d142e0214044897505a2038454883f700320932251c8551492213c4118369010a0d3436284a3275e312c1e98b71081a4cac5b4cb691afd128e31e93d3131110564268a1710aa29244278823006230d4137808509ea485c6518ce91a2e0d3420a863f1a05105642c86ef109a285c4278afb115a248c4758975139e105481e9105152a2f3432187cb059e2ed40de83b3094638dc36d8b9d026606c418f816299d300c461a8ca3242e213450b88551492213c411808509ea18f467484151a07312c1e98b71081a2304a374415909a285c427882315f622b44758975139e40f48828ced152a2f3446082cf037a11fc1d9841499d32154524884f10464ebc62583d316e210346bf88c127fa201a651c84f15f62b6a61ac01d135626049a1896d0d1a21544268a49142e312c16883d31869325642488b7010a0224018801d2276199c1b98c938516143424586c31522137492984f323e23ce46c04adb92fe1bc44c34849916e01dc018801d134a26ec4c18adb06d226e4a6d8c93073321243428855199215f46468398992726ec34288551492325256dc085011244ec333828b0a1a464245bc29f192622dc018829920260dbc3448855199229246518d170c7a2b6c2ec90d1075232f433f8cd3985a3346646896a95b70dbc68b863d006214ac8099217185a2b6a651c03100ee404c3448855149214ac4dd8c95a9b6307a649c03120260dbc03b89b91a2e1a2431e885519922f1e646899a967728cc86448b7803a00c4809852b135626b431f868910aa332467a45b18a7615fc2c08bbd01de328c3c585b1181d1956342884f15462b7c4478b9d04b209543ce4219981e2182017c53f005d01de03b86d082471234342884d080a3d8c4278aa315be2bec49189d9139e257c45b80ec80ef0864018807706d2048c32a8ae5810a022433186251a964ccc8de9353178d195600e84bf0432195403b804b024600c41b48ae50d0a213c4268aff142e2cec5ef8c9303ae53d414b94ee992719542d48c718752447a5efc57d22fd2cee00e84bf043252f40254ae586d226244ec88eb124622b4246826f0d0a213c42a884d10b22bfc66486ef0f1e3574449c84d142e2154664884f069e0b443e580ef01e2160c2c28bbd051e27fa3c7c8eb124622b44af831b113e2fa45cf8a4f0b0616140eb80bd177a169c4ff860908fe190c33a4123803a12fc10c807700961a1442b8c97282e09bc00e84bf0432195403b80310096048c33194d708ca1234342884d080a3d8c4278aa315be21643778a170f1e14fc29d87f3108e25cc6d886c5069a) (ReplayFast.packedGroup 6 0x10143c588551992213c57f867b0ed213b45448e5106a23cb2276c855050f332482c42758d1221643778857192e2154664884f15fe227446d898112ae4c0418d83230cf60d441c58f2d0ad23d0a030c68910b21bbc426840510aa33244278aa3050e115433286c5069a5074980878b00c2254c4ac8955208a32343078645071206ac23540618d122134202878b10b21bbca0e88551992213c55190ab1dd20e141c4815f15be0cac0d58b0d20b2183c3228a2a80bf007400f810b006201dc27a8689109e215457f8cc904ea01840bd83750d8a18f42f484ed0e42017c4e88da5052e258202fc68910b21bbca0e884d080a1e2c0bd884f10461ddc54a8ced1182298423f805f04623a6a3bbc68910b21bbc774829712b91c86344884d080a1e2c1ba86c50c7a05ec42c86ef10aa33244278aa306a21c8445889bb13a219ec826861d1e5a06c4447838a8e431a2442684050f161b1431e885519922fb4344885519923dbc1a88857192e213c5518adf0eee1c823cecf430b06303a3c5c039006a418446f47778aee45fa276c68910aa332442788231226236c4d689a909da2a541a888c119da39141c8847f090e50ea2f4c98b1882261a13ac01d003e042c01885af08aa1994362834d04ea13b414b868910b21bbc2f48ee912c117a62f48269136d17a634488590dde2134202848d1ec63ba44ae84c50a1b06ac1c444ed8d12216437788551992227446d89ad1352182c8828bb5209a19f41c4815f0c8a429a13ac68910b21bbca0e884d080a213c5518afb130248d444a88d31306262c4c3927d29ba36c444d84c50de20ecc5da80550a7e1ecc1f48f1a80c31a2442682751e29007e286810b131a25e41a789bd003a26bc01880770b9e007c1438061013217a43bb8835106620f43bd87850dde0b441c2838901c20c640d384ed0d7e0694098814106062b5411286ad146607c413647778cf6121c4cf45e980ee0a1c31e84ec80c327844c6834f091a24ac47988b512c60c6c51080611dd2540c86687990b06161411585e9199228942cd47698c2219da2cdd5050ced14ae3828a2501de422a286c59b0a56007434488590dde2154664884f1546213401880770216173c00f828702f61da4286896f119e22444bb8d9311362fa41c2831d19a219142ef90048a1b042c00f803100ee173c143852b0b361da434488590dde213450b8855199205ec66c82d1006e2a0c28647698d12215c64b8855199205ec2c48031069a0d3c1a886c512de233c448890712ee18f4390d17f0b06323433b867b0c2211fc7968c0f1e850a1e04a863d050d166e03b810b0062173c8a5817b12d2262c4c188d3112a14ac34488590dde213450b88551992213c551859b11360b3c0ff84ed0c7a2d9a2cdc85519920d34362863d20b114ae00e896d021626049a180770062173c78a868910aa213442c8cc9142e1bbc167801d02f6236c44e850d89da18f41c281ff0cf6057c65444ed80ee00c450e86c4803f007408580310b9e16bc03b801f116a23cc4958ec3135e26f44f0897913a626340bd848d0aee182c3b38763156228fc6d886f1091a1d9441287670ed22ac434086ef19ba0d3c168850d01de17bc2f682310466220c235844b8a763c6a00fc01d021600c42e780770896007c0bd84ed11de249c4dd898b12ee2744246834f0d12213c42a884d10b22a8c6648a17080a1bbc6d882cf113614341a788ef116219ec1c281ff195114361a7848d1a8e3a8c23544ed89ea1a24427884d10b22a8c3c28a170dde13b431e82a9136e261c48f88e712e622a4148850c89db01dc01885cf003e13b4362450d891a226c16882cf112645fc0778231040a160c747830289db01dc0188a1c898b1a2442c86ef220a2ed44278afb0c16166c5e6941d109a101442a8cc91546123444d8c410df6191475189fe803f46dc00880150026520c344848d003e200a225c89d11b626944c089ad268625b44d486870aee182c4268be9142e0b4426184c514a90f864c5834f12ed0e0e01c80350f16237a148d3fd12e509d68db8011002a004ca41848d0522200a121cadb1315042e14f803100ee0074121834d06e21afc04a845505320bc40858275070626ba085ccff09da437c0da852102da290408591a684eb13b41788689109e2154426885915462bfc6648a170dde0f84a0e8275116223bc4dd897712c22d0c44d8ef9059e46040ff877684eb1a2442c86ef109e2a8c17a8699283a112c4ac8955111a226c13a904488971a2442c86ef10aa332467f844b0c8a19ec1c481a721be128e24381b31279112e34488590dde507442b8af510aa2dac67f8dd523620e141c4815f0656069c0d590df13fe039c49e86fb0c1e41121f0c89d1226236c4d289ad12da359c4c989570cf6407477c90450c8a28bc3078a2a84eb0e14307861104e9047e31e86650022047a1c1c9bd12f2258c5e7894a86bb182c82242a98c164132121c0310d8a199431e807704860a9414381490896144428b8b3b07461a9c35585ab04ba0c5a143cec327061a14126c487115d090e0188c8500ee007408f81490a220a64519825119c6009c0bd8243050e1a14154828b049a15a4457428b900e43c2143c99f0772274a126c685109e215442b885915462dac64b86ef1baa15cc1d684871e5a26547838954848726bc4d68d6719da26a208fcf15002a))) (q (q (ReplayFast.packedGroup 6 0x1dc0298625039a3654a454053873e003c1548919069a014c34288590dde00c4007807705520ddc54e834d055225a477492fd12a1014e34488590dde21342028a1710aa33242358cd905a207e407785d107a63c6c0298d47071213162b4867a88d71a244268a1716be1234344884f1546261c42c86ef283a2134202878b11362b7c42a8b6b15b20f4c78d84cf198603a407780530aae07fc37a9076873f00c4007891905522a741a6801d073e30d2225c625291a36540e6439f803a25b44c08689109a285c66c81f923210e66342884d080a03b44278aa315be285c19182cf118a082c2da88471e350c8e1a787f286272a8c56f8923131225d49d789cf1546226c2468db106260ecc60543138ab2016a185c9ab273e2602154c00f00ee00c400e82a9060e1fd43308429141a145c365814523fe01a2183c30b060e3b0a154c6d1001e01dc018830b055246dc183c371060d0c2e3308312855300c400782a90d7e0c1e58c931a855300c400782a90d8a1894183860128423b8a154c031001e0c2c03b8685109a1b141548313091a43742ba8be885532d4415482b9062710a450694110d4e0904301430b80ee00c400e830b0cc23a2478a87b9054a01fc58c8a40861700c403b801d16a21b1478a8429141a145c3538312855347d432d8371012a10a453194a90fb5048e4d08c4d13a9016e37e8b9d0db614ac0778fa4803f20640a4801b0d85003e368805b003a003c00f829f0095016e007801f003a00c4091836900b626944dd94db13720e644c1421982be479a02dc00f003a00c400f82c902460da402d8077043211541548bdf13160a5c4938685109e2a8c56f88590dde21545248aff15f60e0c4b094f506360e7c0eb830b0b520ea45ca430ba42e10645b042a9803a007c0078123052e0c2a10cc66d0d8a0dd492a91d11e2a00445ef880280b700c403b821908aa00744d5848d13b22624475892306d21a144278855109a216466486ef0552257c5ec844b0646016c23586c5069a221433b405b94661a9c02d911e88d711c428743238c7a1914362834d10b21bbc4278aa3064611aa225c4850c1e19f2191c8590dde1432154caff13b20aac7748d2506a21e3a10cc66d29aa0ae2091c29f001f007c00789db12f22784091818b902e49da091c01d13b626f4a4b89ae80c319b45a88ec2801f007c00e800f135a26ec4bb89d90d122134202806101db0f942254061803a26b4344884d142e215452489d900c2347c37980ed0217082c1ab82ce81db12344268405005e2154664884f13b2249c47788b113fe2ef45ec903d103616242d84061803a26b42468689109e2764018863d0d8a0d3450d85b30f95003e00f801d001e01844c1896f29b60d3c632406180c21234342884f1e1e1a144278aa315be213450b8383091a248c4c4897511264ebc03ac1ff059d018644e891311b626ac4c0896d0c7e231403a853b1709003e00f806112de536c00789b880c30a6400f80310d122154524884d142e018407684050f16213c5518adf0b12332417a80770d5e042c22a81231ede062c154895f12a22a6462586f31452082c10c42a98d12213c55188590dde226c42a8cc91ede115456f884d080a285c52482a912ea15f437983230cee183c3088e711d650c8e3448ded10ad0aa644d8f6f15be123401782cf191a19dc80f860f0df601544ff867b07121eac1028569285a3cd461e418b9ede2b7c246818b005e0aa45368c0312be02ec3798a031451062e7b7897515321bcc5148277181e39640c5878c85533dbc56f848d005e0d5c4ff86770c1e377a091c01f0d12213c5518855199229244268a17080a03b43c58adf15fe18fc3228cc112ea3be47838123145e4012091c5df22fd042e56f848d0cda2d4485d80130022005415c8ed30f222a6431f857d18961bcc5148a810416048a076c01d135649dc4b64061803a007c3d8801d0d122134202878b09ea2d9450b8855149233244278aa30d3201dc018806108aa03b40858f6f0552273c4b9895d1532312c3798a2906ae048e52685d4821709ec31f812281db1a2442c86ef109a285c42a8a49283a1c1c34488590dde50744278aa311362bec17a9105179a13145da80710a7e03b472a40618cda2d44a418aef0571017e1059128803f007c0858031003a01dc02f89af137a27844c6859b00c2258c18d8a210e420c8c76186650eda3ba44cf87950f32121c3c28cc905fa19f42f18c8c8647258c15183750d8a18f4191472186360d441188ee71dd10c8e0bd831b11e622d439087970f321dbc664832314291c860bd88f3116a0e2c5dd81a7129603ec15081a5105a05048b08ad504a23cb433d88350ede0abc0eb81fc8b37274c2cd95088bd3057c417459b85b2263213ac6450cf5017e02f8061852e007a02fc10b003a1a244278855109a21645518aff19921014377805f135a22c447789271376262c4b094f5091a3c1c44f8ee9064607641a88e731e5a3a8c33d405f803a1a2442a8cc900be007c085803100ee01840bd83750d8a18f413a85e90b361c6e64689548b371a2442c86ef283a2134202817b10aa33244278aa3059242ac33d87690712057c56f85690366166c72c8e710e3517a6344884d080a1e2c42b8c9710aa332442785890bd2254c4ac888d12060d44246867b0ed23cb43e58c8d08fe1e722f4c689109a) (ReplayFast.packedGroup 6 0x18405f8077006231bc5fa80f906ee4b341fa411fa46a261c4c78101975e25fa07cc00f003a02fc03b8031023e1b12030c6c7001d007e76b8adc801f1b44030803101f209a407c8061003e003c03b8031003a3b0c080820106d22f544e983751a2e11940818a9107a600744d7898d133e1a8c66182970a2e18143db8963026208943c28ffe82033b0c4c6801d135e25e40808a91219e03f4215894b25fa53fc4b1410182020da400e8bd5131a0484080cec3131a00744d791f50cb60d340cf9125153a0e0c548852107a6458c97e899f044a258c661831b26b903e6030800f006204048af8d1701f2066c16f8a90833703e4043846d0399040600f800f00ee00c4761819b1a2e19b4080810315220a841518f048203007c018800f00ee3b0c0cd8d170cda18f44f08061003a0a4c4e981010336345c00e85c107e21b0c53391f1028e1baa149c01d135e31344cf4061853e1b4400f800f00ee00c418389e1054a01841cc89db0afa18fc152839913b625e44cf825b902a30b2030c00f054a00c403b801f060e00747618c8500c24724080c2a91521014e04383f302021074867401f8da2007c007803100a60a7c8af825b0062003c00f8053053e0a84043807705262dc48e3841d084a50aa149c00f003e014c1f692cc80a7007c007803100a603e68af92911a2d014e0078031003e117454880e100ee0a941cc801d00a603e40418425140a0a4c1d486890c7a213450b9345197a19fc3448855149233246698bc688bb11d423692e51a2d0e661f98665111507361518e2c80a700742798b4a80970b444b6401f8da2007c0188077001e014c0258399039a2a740cf9398889717a44ff41cd8062003c00f804b07320da400e8bd5006201dc007801f00960e6468b863d00a607340818a9107a6007434288551492112c2358b6b109e1e1423286a30a2e181414b8131044a11748818fff298d11766bc89ce839b007c018801d001e01dc025805308ba433c561842b01c203f497e8687109a215c42c8a1715ea1bbca7981cd0df219420e6d3430399122e9d7923a88d7261c4c48575220511761cc801f08ba1a12232c5f71e39117600e800f1a2e18f401883d310aa2924225884d142e2dac025841520ba330ca38444b93562c744d44399806201dc007801f0096014c00e91f50cb6080454e819f032a449426e86a728c64bf483d84f3015a360200fc00f006201dc029801f0337067c0cd8b7f1521007e03b800f1a2e19b400f8165a35a2a4406fc2a10546472200fc077001e345c018866d003e014c00e839909161b0c54884dd02ca051c0a091c909e60a6c06f8d80873f262c4c38c4d12fd0e6603b800f1a2e00c43368053003a0fc456182a989b603f4279405380221e22025d4110c5a09041538a2309ad007e00780770062007464280530096007c3c4405386e2499c00a907a809700c403b800f1a2e19b402981490a221a9c28b932b0d862cec355831704ba16ac11287f1158603f4070840d003a0a6431e86870096213c42b882315ea4fe42f8860b29be4772029cd2b14ca2a42025c031001e01dc68b863d003a3c540a482990d86145c2888b3b26561aac353831704ba16ac552400f8062003c1548269001e0aa4018801d00a6012c03b86d123ea3b0c54e834d0cb626341c192fd0fda258a1c1c44b13a50c8e57f8da486272a8c57f8d6d0949017e325805e80a7014c368430b83a20852134c6610d8a4a4454e92cc80a7003c02986610062096e2148f1e839b255c77d893e80a7003c01882a900ee014c4c181cd04020da4342884f15fe09a4029800f006201dc0e6820113721a1442a8a49236e0dd4362863d136e15d42db83d325c6007457341cd80a60aa44c1800f006225bc0e68689109e213457f8a1719b207e412d836904d332ac32b8e1512b1096e8fa865b153a46420e6c053136e00c400782a900ee46dc342884d142e4d2c4c191f5153a4bf41344053801e00c4154807700a6073400e820119560da432b81d704b6189463885a484b726048c98956839b003c03b80530d0a213c551825b15be21545b58aff0552073431e830b06264b8c1648077290643cc43e43138d0a213420280ed10aa2924379848d10ae325c4278aa3002a0c8c0bd83d31806505c2678c770b790c2e018807704020a5c9a8425b80a60aa400e829704b50736018807704020da400e86c5153a49541ba82b90d0a21545b581cd00223c543f390f3270508068fa865b06ea0252029c00f00620aa400e80530cb60da410086250b4a0ea4344884f1546302c1854201801e014c32d8077003a0aa41cf83830d0a21342028855149218f41898975217625cc07691290aea08042468685109e2a8c4b98db102f6241c56f838310b21bbc4ff87050caa41341c5861d03621bea191ccbf10c50c4e342884f15462b7c191848d109a101401788590dde285c1a78cd9283a0e64232820506250c8e342884d080a285c42a8a491216262407686f3064632921cfc01d0d0a2154524865b0c7a227448988db130225b44d589a91b9616dc1f288c480a70aa40078077006224641cf805306d20734342885516d611744ba897321e625aa22ec01d0552003c0188685109e2164377884d080a285c42a8b6b07062a741a6941d08d60e6403b837702f60c4c0dd936308b911ae4c4898721e625fa029c2a9001e)) (q (ReplayFast.packedGroup 6 0x2db40d641df80760ae42438a27236e003c48e853321021d3c3fe856a8077004c00880150082077c3f38a27236e00ec52081ad001e247403ec533225d00ee009801500221f3c42190b3007629040d6403b807601f47694a41944e46dc29e8a4080fb289c8db80150026004402081df0fce01f40079091123a00c424a8f728077289c00a8013002200ec14b8cca9483004c00a801114811f3e0098011002a01040ef87e7090e289c8db8e070f9e003c0d6853d1483423c5874a27944e1a3c51384e921664e0c520886f0571290600880132329289e0099282944314cc63e4a1d891e294c8934a1b840603a46b492f0942b30648594a0d80c609048b14141892e0502502c0150026004435b8b170a6241ec8db49ef8976113465849218f163d344e5472592aa24f4392800f0d8e265c88889a089b313640d089349233079c1ad8b45185221cc6e381fb0f021dbc3b2832b065a3b641598579144d1c964d18955094224f4392823b132e123c29b8c04922b184433e48db8772121c57e86f08cdb0a5c14d8489239219b246ac4e505da0da406a8ee4918b121c8978e470f7e33c437788351e121ac464648bb9bca45442e648b78822194c2f6425f80ae05dc22683a304be01a2457c3c5097a015c2d544619236003c4994005800a02849008f9508c2105a449c53d0a6625f400789708dd70a7414d82991b0e0f140b28ea88aab139485f84b90bbe1bac8ab855509b5223e4b5886f1271220e4ba897d0c8e443a43ec5590fa921be2438045036615cc3fe87ff165233c46648221081216d4646484b9bca0fc42e9892503960f22424c0630a59211e0e68944905b08c417e4553863e154a412d0f90d3d206689f85fe902b314c3f048038802467487247f18fe22d223fac94d12f6272c4d089bf0366073402280e91f191fce39781188fe321cc3bd910a8fb74a2c93c807f256a4a1a3d8ce87001e0e623bbd0d512f50e663bb839913491e767428f37264d1e3e47a89b48f1726841dc89d48f130d6c4b847778732344a3b6cc3312811c1e79b82ce8dd7177c599808722ad0f6e10183db0c9216f2365cce716891b0e29b89708cdb068426d46558a6e30aa319c79315361e5c3bd8d771c6a45aa2e7c4df09b606842e7437986f238e22f4cf3b0a363bca2efc4e51f3a29a22eac08703422ccc7da45cfa2ae041425c80190b8f148c1e540a98976473c054801914d24de426f45b19cca166e30d8c8e8ac3275c0f38bc313ae26cc04a85610f0229ba2b0c67f094915663da84052101155e0e58de68a770a9c4f7452f83ae0ada295c5850f9514366358cae89af3e0499d446ba33a10ba232c1a1084911764df8b63139510962b0800f0acd10764ed8a2913c10fd683289a6873f129c1ccc48f091a26d21c1cc6d13810df61a88f0886ef33fc1b4c0d705da13ac8ba812e860f19fc02e42e59382368c65b42818502174c2d494e903de0a7414b91a3227a0e9449882df8a1e3bc495d42d5891e273215ac97d129e0b5414c82b513210b5614c8e84855318945ea82a908ea170433886a326790aa62ff8601074a4a8c2d591f110b90a4e0ea88f10c021124303428b86b609a65a38fad10d5093e0078984840325a46cc8950839b1254609419f8d7a1afc0d2403d89b6137c2ad855d016200f4695866311e1066e330865b07ed05967f185ab03e207bc8a6844700d10536a5791bc828f06040bf82d08283160c3e540f995364fd204ac9b32a4e275a03bc00f0d9d018633194d680a718345e689151ae500c600a80110026200a00ec23305f9003e00e803100ee003c05f805300c20254100800f00c2007405f85d300a6196c2e5807721d501860078031003a02fc029865b23ea0184680807702823fbc72680f90a2213740a3868f0b9503e600e800f00ee00c405f805300c2050407c41478d9636a436e8600828308042148d5529364b6a07cc01d001e00c405f80531a022352029c031001e007405f80611a02014c2e98bc50a1e145c07c950e824726c44c0890512d9025600e80bf0ba631848b8809514ce0a8ca8b40f9803a003c05f806100a6174c5e280310a1e145c365908502824e940344095803a34042e780be80a7007400780bf0062014c07c809502ca007400780bf0062014c07c809500c2499431e90f11a0207341cf8123069e04c45bf85171522136c20680e10d1e297c2e6877903f20b52090cee912a1047e53989b081f303e435f811f003a01840188c6f0c7a003c0298d0100ee066c0a38517081a04820a3c633028e050414b82a1068a01fc1d3814d033e01a20cdc00f00a618f400e806124ca02fc01885c716fe0a5c0cc82e505d6212c93f411f803a003c030926501f218f487886bf00a6021c68080bf0062066c0e6811f024604c45bf85170a22103452f87790d86107c1a7852f0b9a05c40fc81a501c20b52091d2650516475409189e2839b26c46b38b0a83370074030803118de03e431e800f24ca014c68080bf0d1e1a442e08cff0242103428b915b074e051c0c8807f025a0a6c1be927e8243499452f931281f3003c0298031012b1b141ba8087003a2b8c05f4053803a003c68080bf00ee03e435f812100a60252090c01d001e02fc03b8061006231bc5fa8d0101f20ddc35f812117fa4b3400886c3033638b20cfc099049d066e008814d085d048600e800f1a02) (ReplayFast.packedGroup 6 0x25344b289b124fe268406183fe9a4f41bc4a286f11279349669289ac90db252400689468a772ac43a94165928631144a741058c4a0aec2e98105017e0594363868f05530aa431286a30f223e6c2ff42a989b6137c0d08d6f0aca11bc2ff4165820a0aec14c86c70d1e0aa414b84db09be0a7485c41058576174c31284e50d8e041485f80a911d20a640b241058ba60f142ef80b1213e0a840ea81050c0a180404291a08577189432b8d27160e139434b82bb039e21b429d8f3b17892c1e31285a50cae2f549518b069a4f18942d28657078a0e8c5ea8b0785323c2a1ffc1b3090e2a9c58387fd0ffe1eec88983ff02352e464a389ab19c6266c5c88b37154d34964a489c720de25825c8c9471722257a68bc985130224ec83789529a270a5c14e91c922a5342634791529a0710448c34ce987ba3f745c54b67869e2d9a673c537134d338e4e2848f1355334e4cb848f1325173e26d84df0b9e06848ab84ba80bb19fc24a8997128625c402e89c4997f270424a89cc996f0ee450e4843936e210c24a89c2995f270c4cb895b12862b2c4d34cab86aa2612654c95b20d22562217c5150a2211bc60d842e994b26244bf8cdb13010b5616a89b2994725dc89389c683db07b42774c959372151c4e24c939f2e270a453c951114e25ca41cc839127d323e4c388c512fd32161a88353063a46ca5f9c355243e2fca5fac1b317e92ff614d8bfc98ff3ff463bc8371919112e1a7877d0ef633243cb86d71752183c2254c71a5b228342388ef498df43ec6c14c6d92b236bc29e800f12cd30f61e98c3c98d303a40ef4c658a6632da020c0411fc5223e447897498c3006c9f64c59927621bc4bf4c53878616aa622c5371c05310686284fc987b18f46f24c3ba6d2467477a4c359b464a8260ed0f71b05305e14d829d00fd304e31893e88ddb1bb47fe4c0f9aa21fe25fec299053a45341d1807e8a1b14346464bf59fd22a9a5f6c5d31c7d2f7e153807e97b311cc0d08010979f27ac4e6869b18b23ff25e2c5a50b4e4da442e8bbf9dea11c43004bb78556275c5ccc2a51c1e0a9c5cac3c500fd032e08c811b013e032a5c2d1710b9a379c9408ec496e31d3c3fe8ffc96d31924a0d867487b71e5c43290db20e20f6a1bfc08706fd0ec65de83b10df52d9e7e982ce96cb1804238860496c31804303844908592d7e236860696a336dc5a248f583f20882267c4c9099e14cc47a4b4b87e60fe47da42b5852e0ad217ccbbb05f23c2215ac2b5138100c633e860900612d0e05f82e4967737ec8404b198aea123c3b2420b86ae082c3258c8d106a1dec1674b13934226640c7899a961f266c12689ce961b191c8514afd888e44fa3e3cf9509fa42c422bc7c50ad604ec22b87c695df2bec551931695cf0dc41b7801095cb15740084ae39326269c4d283991ffa31d45c54ae1926e2a9c4aa4adb93be25f49c98990873f1d3c5e18399073e4d1a56bcf850d352b4e2bf8e1c8327064c0bc4ac393ce4e5c4f444d989be136426d466d853a19b2560c94f0c82252255fd3d9002129961fc89348cdb19b45324aa58cb61b748484551889244fc2a84a9d8a6e268a54cc9d70a6e270a548c5c929820a32532c29b2511068e0d18c7e81070a6c14e93ce81031254532407f80fe020c04080108aa317dc2e4442995ae10a42a8850f02d619746aa82611422519a541c9bf12822564484cb47209e2422540ccdf1b1d29fe98a92030a2929ce0e5821494df41a453f906a94cb151c589906894c707840018c3b055e05846eb46dd8dba181a530c00f14c218042ff914500ce44fa530c00f0c4e18a489f91450c0d022e8f9855d0ab6022a52fd17728a5295601a803714a70b4c4674a4192fa428c4b74a1595b22dac1108d53080d28161ba801085ff0c6c6d282fe908726dc60e89869083054c0db817886ff02241bf4839877224f23f3c949138e25dc24a8c7c889f113c25b459f928e2fec4cd42b9896e12e42278668849b30ac59b8a3a835b25fc4ca893d182e25aa020c59f27c900c688b8e6d1c8d00564cc860b1339004e69789a8802300440098015008200c415c93410c7a4e0c12681ac8fa3332464643db9c261bea0d6c03b0d123b0a018c0150026004401881ad011640ac1ed47a984fe12921edc03b1d8600c40d6868d109a2a6c502408b80763b0c0188c45035900c6695800f123a00ec761801500260044345884f006212548db848f108601042d78e2f0a622dbc50a4031802a004c00880310fce15d43e5403187b60a64009801500222904421800f123a123c01d8ec3197a0ea404588390d0a213c78780310c4a1e442d58abf08591e463128f0c87b700ec7618013002a0044520884307b62104007891d091e32f41d48297002600540088a41108600ec7618685109e022c41c800f123a2bfc24794cd03ae1f2c2be85ab0c4a00c21edc0150022004c3e8803b263a3b0a045c03b1d86004c00a80110d0a213c5689423002600540088a411086003c48e803b1d861a144278ad10d3e2a8c81a81610d3609640458791091e32f42208b9d0f821cc437e87a910aa29243d1858905ea2b8443f8391077e3c3c1ed8416948329045db8a53002a29541978efe94ab00ec5cc8ec294a700ec5694a41802a004c00886b8944f18aca6447cf891e2aaa0efd06b0a8e37da01dd383144e46dc01d82b903be)))) (q (q (q (ReplayFast.packedGroup 6 0x20c007823b04860a5c09980b30d1e137426d82e716fd090e06c80af054e003c11d8243051904ce007813306850a36007829706c5090e05782a701b202fc083c29b1a2502ce06c80af054e020c007823b0a620a5c1a193f510ee325c1218fde815f02bc28f85211466036405f800f0476174c31885a502ce02cc1fc828d07422dda059c00f01660e84a69828c816711ac03f80b30a2d020e0578a33020e036405f829b001e0a7404182df2586100427491c909b6141c1d3440181b202fc0578a33020e0b7c14b800f04760d8e099836285bf174c6094133801e090c2b34107815e148451980d9017e003c11d8107058a04cc2e986310b4a2ddc1d0828d07f2534a099c36305be04cc2b342df934a359c200898082670d8c0998999130e48a40a4c48718dd04ce3208577189a37aa083c0d9001e08ec3ce80db9c62142c94940af99fe04cc14b813301b202fc150800f04760a8c06d80af0a1e0fe416f40af815e052206dc13301b202fc15082a300fe036c16282eb001e08ec7d489310d1e48fc23285111e72041a162c2eb09d203fc140c29719fe3c92099c0db01b202fc007823b050204cc2e98bc918360b0653381cf079104ce00780d9047604cc121c2c50486004c1608980858b1e744048afb153620cc26b860b1a6a378a121c79d04864a9420f86410a1904ce06d80d9050233fc007823b0f3a13a44f2898b13a225dc4d6899d0a1a0ee474692710c9a193c57d8aa30f0a0bb41628133095202d47fc812e8267262c458892711de19fc24884930b26165c304861d0c36076c35686db063204cc6cb45679316382c4dd84018a7a31ba1b1c9e50f620d8a140c00f01b202fc11d879d050210042e9850b1c6231848a9829d23e20e941f782de8a17262c4bf86411d0634d2200c79d0802107c43a887919921bbc44286d68503003c06c89e50f620a041b1c9d7012a0d8a140c00f04764a4c05f85d30502318495191530a1e11cc94044019a6a4c6206dc0d9017e036c200800f0032020a217c3b91189107e4cc8cf913390d0e4d9834313c9100600780d90476100493840af889202ba200c0db01b202fc007823b05460a7405985150a2210bc720806517d90d0e4a789a311b6275a160c9b31ace25b492c8cc481b7036405f80db05820d0c00d85d3039e299a1a1c5d300fe3bc42878a6507f20fc421242c1801e036411d927105820b160328d0b28310b0606d80d9001e08ec9d040db801e036405f82c10292107c06d86ad0476020c68242c181b6036405f85d3001e0a9ca0c841f0105036e06c80bf001e11240a485d30c6e342c34880db054f0364007823b24e105260a4840108d505a61f885c8829311c433794f1010a4a9a06cc00f0942146c06c81491c7242fc81284eb0d1e4c5420682a70d5a18240b48ad50c62035c68885310ac64ac440182c113ca2dcc4d1809713bd0b0697a8f7510e221dc4118c971fbe43bc2cf41698a3603640a49025262a0a9c35684491c7213ac1608eed02d21aea160c1491c7213ac06c868f0a360a9c3569025262a182420690bf001e503c14d829715221e745f28d8519122f8a153c1491c7213ac06c90250d1e1aa40a585ad0582146c98a8eed0d7634140b4cff128fd052e0b98267058a0d0a0a4c0d90a3645bc8fc8f3b196213ac347869302960f1c0a481690b850526007851b23f205241e2813122de1ab456a85a302860b1c35c924f0542361445f92f51c41052e06c851b23f238ec778850b0a1d052628d83c5078e379c2e181d302861ae206cc51b0532003c06c896113ca052427584b71e7602d40698aaf13a2052c0f3829f12ee4f8c55a8e8c8297036428d814909d612dc79d80d3155e274400789e51376052c4ec8b1f1339052e28d814909d612dc79d80cd001e0a9403f92b5053e0e842b192b11115052606c800f13ca0a640a494eb09ca26ec705853d0ae21fe454d829f20bd052628d944c81b30a6428d800f029613942758149204a38a477685631fe2159c89282a701b242bc0318317054a092a35dc0d9215e53620a4c14b0d1e13ac272881d0a36003c1d491f9028a05245578e3b0a1e14c42b18425256211cc2e48f7510ee325c2cf8b270d75052e28d84b723f205140a5881d001e0a9495a87db0a62462430493de903b0a6428d800f12ce207425b91f9028a2abc4eb8a9d8fae268a40ec00f0a361284275868f16e6253c4d181b3103a277c1528a9c903b003c24382990a36025c5bd86090c16207435689d7192e462c19d8571078e14c46884be393ca26ec4ec899d1c164bd429e8f791d952abe1e38ad523192a76153807f15220e8494592051de22992548c07f001e409454883a514fd2a662b88c7518191f5e3058be3195916c641a8cc90ef634cc2d84729991a26722d8c7d90ffe129c2b980b51c9515862b085b112d625c4361824d12e516c62d8899913862a6480491268b6316c44ad8cb712a916c62d888d71132243c4cb8a9d123116c60f38d5d065a0ee43eb8aaf143a1ca441a8023017a238c48d85b10dad15864b389b3134622f447d8933012a275c2b081e7106a2abc39486d7018a02f42d84d698406191c7dd4d5d86b6371a6adc8391289316e57089652256316a6aac94d154e26826a9c94d12f625944d894ff131d354649b886f12a9352649f886f132534be30693ac9a571984331801087ff) (ReplayFast.packedGroup 6 0x19462ba87868c4f0b2438345678cb6159a2b1c0b300ed149e2be88b682a3196c2ff40cf801e372203fc0cf00fd0336066807e815b02b403f40b1816201fa04ec09d00fd006600c8150829f00640a741538032054a084c0190211005e00b814e823f26ac4c092f3023d1476774893a8a2b123c1da8cbc87ff017431286d080c30224042842500c10dd64e58533137d0d1624a8a2085472edc949428192b61d744c2416f8d66360c94740dd927a1454615408ba10e271202ec6250d9a022c06e8625028a01740208fe302aa18240b78281091e0a8c4d842818546272a0b7c281054605ba16dc95f1c122e32151c69b10ca219c435876f0ef633c466486ef1baa04449a786d7205a25545178c3082df33fc4ee89b112f605bc4d0428197220a044d0886f12990a065c886c90e4a121c5c68d5082df080c24385b10dad044636b896a8207367426d408b81ba18940a2805d0082182408184e917221b24347816f0222167c045848923990446088888e811705bc04586251fc61824152859f14860dc409f8e0f074218f42fc83a909c60ffc18b80e106321a944328bc30f762e2425286510cfe30b20b7c1450c4e022433188f10792383c60d83a31ff5040e06e805d008205143128609020605bc4d88281134905be0b78281136a26e44ac88a1122e237c28e899485030a94140416f8d3a2772081d30525be4db443288670ef633249f840dd820618940a2805d0a4e01047f1816f09d21a4c14f82a3068a03720b7c10300ba01040a286250c120a840b78375137d05be0b7828185b61abc3d885330d3621945e1874f268e47dc1d490a482df27744d885631395040e312814500ba0104304810302de0bac14089dd13621a764e589bf0ac731944d0428185020dd64ca8dd90d350a0667f828105b7256c6088996850314cc34d88650e9e0e7c83280b501c204aa0b7c05d020618940a280410c122a0c5c8816f1aa2281c197886510d221ac5e18c970dde09cc5c989431ffa24f210bc1b31299040e312814500ba149c0208fe3053e0a841a282a300fe0b6c70786910502037606e8841010a0dd4081821685b716741d0869705b6137a02ec56300ba010415082a300fe0f14852456380ba3f8c15088e905462e52267cc9f10c911765c5899682df27744e589a110fa253202ec1451fc6189c02e84e511d2177c1e280b1213e00f40ea913f0336181a02ec0410c4a182402e89bf12b230444ca405d8c4a3f8c0a2804100ba13ac0698cff0c1205bc14e812f01c21a445cc845d10ca4c149b692de88bb1d3c3bd9065138a26149c9897082df18947f181450082017427580d322e501763048a8300ba319c0b7813300ba0fd429989c51fb6250a0b7c05d02de1f843f28ad11992281c31c43f5932e24f4510896a853b034c275812682df44849a484cd171603a449e41238ef61d3c9a58b8b11f1010614d829d00fe0a6414b81451fc61894304804101ae0f1425d84eb09ca1fd435d805d099d01060a28fe30c4a182409182ed19fe20740208299052e1aec14b829919fe0344293816f07ea069c2b189dd0e9222ac22e45638d362194568877b15e241721fac17923fa04920b7c2970532158c068831902de0afc96a869d024a16a443280e107521d3c8fb83f480830bb47f180d1008205bc955481d85da3f8c06884e9169e04bc0b78040824718940a28299052e182444781230223158c088898f13ba25343a4834f2615044634d890510ca26144c4893b16521dec247820304420b4c08884a68fb7325c6aa46c99a9226aa35dc96f137e26e47e589828d73265449e8c7d12d518de677897e899f1a6c432877b0e9e41749a588f907ba133a2d6c9b1130246bc49f45638fa62f0c50b88651dba1a6c3a445558a8e461228ac537128514466508d6485af0a8c2d641458c4a02ba0a1c00f0c4a05147f1814305ae02fc4f489db0c8e2b0a16bc00f0a0e13ac273899f13d2276c5b689bc8287050c0078145017e495a0a1c00f0c4a05143148fe30c1245dc28a81430d920b5c2728d631e210b5e007851113ba277c16b9227258a348a288c00f2526003c28886370cdd1446323922d0a21050e31481450a2a45dc00786251fc6022436483f70aaa158c0a189eb245a2774a9c8511937e26845229308828718a40a285151fc645dc288814300fe0a84098800f0c121ae44c489df12be25d41b291d68d7318a40a285151fc645dc288814300fe0a84098800f0c1219bc31b89670f3a475a337c99112fe2db44c1455589ca3ee42aa82a1264518de323863710e221d45688cc91b321b644aa46378d66282c29885111e22050c09985ad854201fa28ac42b078a297a0a2c515028a340228ac00f0c4a1b220a2cfe3028a18a48bb85150b4710ac2cfc2a517bd14be35685ad063214ba2b3c2611549148631783c70a46114a28ec48f065e2d1c5908b2510ca031405e8bc30eca44742bf8eac850303fc17582808a2f11142e1450781a6147425c44d799fe235466544a981fe177a248ce3b11ca37cc2ff446b8aea38aa1a0c4ff09fa05641c88a1e83eb0d040fa446589d6020c28d8f3b01a6511a20fc01b07e222ea200c4e901be27da1b1c3b917050b7e06a8ff2854f06c42b8428d86b6333a121c35b12cd08ee49b87f112b104ce449896e81b313a407e907c8167020c057c00f0d99020e06c80af054e)) (q (ReplayFast.packedGroup 6 0x5360a282d7029a169a095c97f00e6174c1b48bd51316020c4c28537181e30aa080c67f12fe03644b48369130201cc1dc8487094a1f645518b6b0ff6391c846893b0802260a06cc369130201cc2d788951216234c06c85d3130e25fc1dc8813020219fc2bb84a50fa61f643ee8aa31786285c66486ef0ff632345d48c2b08ce351c0958658820301cc06c897f0ba6261c1b4898102022644007898506c636fc9c5410180e603644bf83691302174c4c38813112a242c4698841020204ae1ad8797106a3234327821882030d6c03980d90a160da44c0897f0ba6261c1dc87811786165c60584a51d2213b44c140d9882a1b3420a898f06d226040078985091e0364080898681b30da44c0800f130a04ac20a898f01b201cc214865b12fe379465d8925000a072c2988a610d8910a649d938510d2325c45b412b81b224ec0958982882b0364363893b12fe2a9c40286ef05921e7478440d981b2254c5e4898312fe121c06d86c71322423481987f881b70da44c0898f0d9a003c4c28533000903663de870f131e01cc363899105921e741558369130225fc06d82bb130e0ee450e898501b210a48a589350cbe0a241e98601082a18247ec47bd86d248d44c1870f131e260444a890b11a61b1c4c88b490a7a24646e7470f8e1e28244c3470f85564e2459281d70b4e18241b482ab27121a7c43586ef10ce33244c086d3018a2c9444a88d303c609a45d483572009145e4258cba86d3145c03983690ba624ec4bf866f954e15060a187fe86d30da47488541100a145c45b893a8a831d5428b893b222e25fa28bc36900e613ac28b82eb08023ca44a9898712fe260c039888f0d8e2644243853d245e15ac3fe87ff1652332461f90590dae07e431e86091efa174228bc97f00e60da44a98517131e28249c48b25168e261c0eb88670ba6169c66487bc8a2f19bc4bf896909d601cc1b4854106b6142c38785d30cae18945e293690b4a146c28385168e1f25a41ad836912a6225448588d3130e3a446ae8319065611944c291270a6e21d443c8c2919921bbc0ff821886d30a5c26b829712d224ec0d9897f008a2a9c127c7fd100a1eec59486ef02321c3c110412b8fe20d1412740fb85d213ac06a8cff02560da463180fb036923c625e84b7117713ac898454b85762e122a1c1cb03e515063269059106220ec64b864d0a822a6c8a7896900e6152c2a189830366100449d48418c9a15040399059225e20c449d8a9b229e25a4200854b13050f6e2438c8d0cfa193c382859a8417174c5ea4143808a2b6450a8e01222d01ce039897f028602fc4c28981131231944c182c510de24ea039c969041625fc0a18981017e26144c4848f00e6121c6228c651322260c1ed8d17094a13a41d48cff1176080c02e85b125fe19ea1edc989028602fc4c2897f188a26441058953178621945a3938a841725fc0a18981017e26144c48969091e225448588d311e22644243892919fe080c632898309d21b1c4c7820b000a210429c89ff11662a8c5e187fb10ca0f6c2b983810d3d22ce25380b51165001661587fd0ff62f0c56887a3000922ce1768f130256069c07088b30ae524a662c898891e325fc0a180bf130a31144c4414382860a5c478466f8d8e26420a1ccff11e219bc0a1938b27121a7c43586ef141e0e2c47cc1a718a9050e47880731322050c366466f92fe26244c1866f07ba003c4c28b7120fd23c64c488f1131225a447c8d69132123e64b489531312080c363898f27121a7c369886510d602d43bd86ef05a6283c1c58cff01c213ac72548bb9312262c31f86c723c122de553897e80e722ec45b89890d8e01cc4c793b111e3135c62c48bf875202a245dc991116e262498f8647131e22ec4c280830a36486445f898309ca48ac21582d6917f26244c38b1f12fd22ee4c38989132214dc32386b310e62e2443a8cc910ee325c4c489910c8e225446988ba916f02fc4c288b7132222fc49d8537036615b43fc8a9b02dd236e58688c5963221ca45fc8b7132226244c393a9117e0b144b448bf916e26444c480bf130a261c44a88d31306151c0b7864710e621d443b8b891992325c45dd4150cee19ec8178f43151922de05f89852716260424789871b7e3292455d36903f9224e2758696850f25fc84089828287050c4c289890c8e224c143887482871a0c04181430a363f9416b48938a6e05ba447ca09131d22160f087f51f6521062a08535049f093c4c84813877218744098bdc9017323c49d478d8c3a079473344ed930e260433f848f0b26261460b860908560fc47f292c3074d01ce3c68073130e202c6df898f0d8e263427686848f1b003c4c286af0592261c2ba88951216234c324864b10822634342885710b2325c377878d00e60cb480a859b0ce61c1429c941e8f1b0e141c581810f1921064c3882d8d8e263c5048073852e254a002c895091e129c34f8161094a1a6c220890b04b22e743e0873109fa0e44374848f09fe13f4002813b00e6105a0e8c1d10c01207605e82b28feb19fc81443b19d3216542c981e1076108665d4815f04321c142cd867c8f0f17c42f986450c863d223a4c5850bdd0d8636d8bbd0e120d844164707834246fa1fec3fd09491a96a098eb28683008c1a04633859218ca055c497015500f6007803c8917122c4c4469d95be24a2349c57516d1) (ReplayFast.packedGroup 6 0x158416d820106ee259c4a7880b153a3e02405cde50b96268c1e981f9008a121c339c4090c732a1c110420186ee0b6c0c6863d02d2158420082ed0402020c363896713461f5c4eb8de50b960fcc42588e10aca0044534820f28b50806366863d05b633fc1768377031a05a410089a112ca1f5c4ea8de50b960fcc4a980fd27b6516a100c3770c1a0bb416d84010ce600149c482010c1a202c1c28c790c7119ce31e82db031a2452100c005069e08046ec896a86ef0b6c2b089e506ee100417689610d8e278c49383e104d10dde2b089e506ee2374484894886ef252417483771e120a641f0437792921e6c64b8aa713390b6e2b08aa505b61b1c54642db85b618fc3398377198119ce2b08aa50c7e003c0c6867312920bb45e48893155e2672339c561154a043449181b30c7a15cc2b686730a621a6c362886b069a3b82491c63f100a1bbc4a4892319ee2eea491c7fb15a22d1c55a42db93b2248c16d4ab585323302491c92313b218342b08aa5001e27140c68cc1179226e434d853310d243b4548492393b2190c32288eb12461584552863d065e2d1c134886510be21ac1a6876f0f3e1bbc1c581b103561c244758923115a003c4e282af145e07643628d031c6614c427e42db8c7e251c31f8561154a003c4e286430c8a0b6c54849278c7a06342e4863d14860fcc008901309aa063431e8169250924560b4859e921324244b048b1891e3c3a387c6210dad158659f818d0106158455a85370c821abc56092f5247a3a5c73185411fbd15860418ab50d5e4bd40c685610a6e193432786410c7a224c17582ed12ee3a7c4588e630e1e30a22b0c083156a190497a863d24b215844dd923d1c163ff470387fd1cc61d3c6f283d31a8515860418ab525ea158429b86410802328c804923c8ac3020c55a9259091e19043578ac129d614dc2b68c05100a3a7c377829924c23c220c6c9150c822454326864f25ea2b942b0818d01061abc2e98f8119fe2b0c16f8e9f26ea0a7c458c1e7124e22c44778ca312ee4f8c43a88791aba3324377832b04312b960c68083122a2ad435792f50ba63e0467f867f091e125492c8ae51376139456182df08023a7c65181e7184d2ad632089c68ac324543578561156a3a7a572c64112292b0e4e385371d2d2ad60c68299000a24540418641138e14dc7058c6e8ac3245497a85d324b219043578f81133a2c8c4a482ab031a020c55a84010ac12ad648a92590d5e4bd42e98f81031a020c32089c7137626747058e06922b2454363818c955f18fc97989c718ca26ea494c9cf0c7e274248ac9e5154a174c7c085770c16268c67f818d010627341b189b3122a32044a7491585be24521f5c9a30c160fac48ac7d712cd0fae27289a3090e33fc46a894f0b9e01141e9840919e220d46f1418d8166063216dc045090e1ba4432886919e2325c2048e471baa3ff46159417071e24a41f5418d85b6174c932818d13c6274448a899c831b0b6c2e99265031a29f653e89d513421f5c4b24a7d88521f6e6ec86e8831b0b6c2e98111a4ca33fc08889cb13aa06344d08363090e19f44d8883b05be1f6a494c53914f924566ec8cde82231a6c4338cc9052e044414c890500090b6e97a8a8d1522175c67f8aa5001e121c49489d90c1a190c3228c8105b6245416f89469253121c67f863f11de22c449389c710de25241bb896105be26b42478c6513760a5c2748977040622cc3ec8aa3178633243fd88650cfa384c34f825901b10dde5a3832f10ce21ac66486ef071606c40d5892885bf13ac176837705bd2a9684c89de922b27143068ce313561a6c432886710d227f45e18cc9192e0ed481a8915185615cc29c815d12012a464cd863f13392a364ee863f13c5107e2e9841e94cb174c2d24a619c62297e60b810708560fc47d483a6948b12ec510c3c5182d22be16388af182d287e2928d0715aa07c460b8a15878a16aa503c5331da2419223dc53508f615aa4fbc0670c5e28d24a9c4e909ba157420a86bd1976212c10780ad17ad093e4a8893712aa01140d9824f15c124d62438a989253267439486d70c92192c30f8621218522de4f588959412275a447d1572a260f2c25d484182e60c5a416c95f1ad225423a1c64b0e85202e8ef93ca8f7b37f45c2402b932e25544c9802b12791c3e0fc8cba8b6f250c06189a68a1731ac85144ed892a2b5c2f38e92885326645ff895484f316ec13c85b6882b156c572436987e62e8a0a6c4951b761322095cc2516b904067188004802f04040cc801682034dcc0cc814e81b715ac2b6843f16f103663248673225a5152051c0a31ead01ce09e87fa800b0da44c0897f000a261c1dc80db13220364039896902021004405400580e6174c4bf848701b6264406c89690256263c0a680db132225fc1b489810a6e0012080c0db132225fc1b4898100e6260c29e8c2b0ffa1fe45e1874f1536302c78d83b907a6261c8b28de481b7003c4c2897f01b603644b48369130201cc363898f000a30242998987082a260a06dc0d90202264406d8987105a25a206dc101132225fc21489830d8e036a214c0d912d201cc20ac5d3080219bc49d410192fe04044c380730ba603644b484870256263c20a8537029b26140a6898b0c1a190458544158202261c33f897f06d2260403985d30256263c88a80d912d2301c002898b130a))) (q (q (ReplayFast.packedGroup 6 0xb5468080bf14be4a4a06fc0c11346275c27487d915462dac3fd8cc318560f4c68c40c181be253c0d989b31346011449988bd11f604742438377020a275c04a912f1c8e1edc3df8cf115f62a8c39787550dde20d43c680c11742046c0c18221222e3c24646809f04ee076c2338e6e86ef27ac4378c8113be18644eb83378ba619ba06fc9a3129e011427280df09be3ed4070853103662e843dd87fd0ad9045e3df872f1741037e08b80df07420b5a06fc11701be139408b82970151045e08b811d020a1b3208bc4e5022e0cdc7da84df0342455c4f74337822e275c4a789a3008a0f4c19b90bf0a4627ac2438cf319bd0cde1e989a3129e0ea4226840719621efc05a872f1655045e08b830789ca3ed426f81a1111d045e4a784e5134601141e9848708121ed43df8b6b14e21cbc3ff8c7307e20f2c25d80b5022e038488084dc8547259c4eb85d305450b961e2859e839725f44e08307138225f41ee820317661fa466e81ca85b71804302847108590b0631e85611032172214ec50b0cf506366cd8004823b04744338cc900a63f3a0b2cd330bbd04760b286cd136604740c689e513be15f40418053053a270465f8da319ae268a14ec9df0afa277c27589a319fe096c4be81978952388c62a88e91fcd0636029818c823b26cc08e89a30ba6275c67f89e500a61f5c4b382df0319047604189e500a604741ef818d929e268c6468167a07220ea08ec18d023a0a645e4879d129e3c2481d89a2823b2b34272896705de3f0c4eb8cff083e2d345a5819728b6047425c86a702ce341a0cbc3c709ca29a42b28197024e0a7425a85c2831b27344e08c7f1345059616d818d13ca0b044ef857d0942014c4d182e502ca096c4be42c193ca014c19b89d713460fd4160837687eb27344e08ffd0ffa1ffc5e18cc923ee0ea453286090db10b062508bc90802107c16043d18752299219bcc4d134506364f286e903190b6e25082db066e020c939433793ca0b6c19b43638532001219bc9cd13ae15dc305836313450b7614b896685b712842e989df017e0b5461a8ceb02cb268c162886f02c908060448085084a404a0c6c00f010627aa0c3c6c7139501f640a8f1a80e726544df89a5175e26da029c11100fa1b1c0c3854d0c7a063416d811100fa1b1c007820100e6278c4d08375090e014c1e88de507a613243f282dd16d634e46c842dd866e1f92029c2ed1126014a039c07d001e01cc4ce89970c1a14cc27640738c7a0b6c03e800f00e6063408886c70a9a080416e844b00a50b762998ffd0ffa1d3c87142018a9a01f4007807302221b1c10089a112f60dd44a68217126908062a6807d00e6003c1fa820100fa01cc2a6800f07ea0b7429986e90fcd0b760078869192e3ff456882dd12851536088807d00e61b1c00785610f62061c24a89971396112c100c2011285112e4e3860d132e121c26b8b8d12b5061e4dd899507d626fa039c07d0d8e063408881870ac21ec403e800f00a7014c22589ad138e278c4dd8baf1ffa01cc4e8444b890e0fac4df89cb06ea3ff43fd87ff0f46332427e85e10cf90fae30687da80a7267446b890f132626544cb89a10c8a190c4fe85330c1a1ba456b886510be21a4209840f0f022f0c3cf8c97180613fc7a1902f01421c140298d88830f01f40078111031a0f7c36383eb133a235c44c890f127a26544cb89a10c8a06cc29984950c1a15b43fd880515a21e8c37786a109fe13f47848fbf0662061c68143eb831a01f436383df001e04442438201129225044a1894d1ffa18344224201890e0b6c0c6863d008a080481c883b185e19f208cc1190b9108066f2811987d6172a03ec11105b615840c689a31382121c100811907be253c0d986cd010627346d1807d0ae215044eb43eb87a607e433943df85d6224a08cc561134633fc10081111382121c4f282db031a18f44be8119129e0b7c74f86cd0fae020c4eb8cbf1b4637945c283d31c1a0f7c2644119822215844e084870366011407483eb0232020c39589eb19924a7436b43eb938232fc6d18a98840315844d181111382121c16d863d13661b3404189cd1b463ff470387fd13ae1d3c7908de4839727045d6897c82230b6c2b0818d022208045a781cb0d8e268c1bbc66f129d072e16d8111040206345a781cb11ba25320e5c2db031a18f40b481110402167c0028acd0b9624940e58b4f270a21a464b84790c1a0f2414b886b0dde219c66483210dae18da16ec7fb154d08060c681110d2e0b6c0c6863d09d20444566816906ee02cc10086c724ca0b5c2cf82dd0896354c62d8d250a9a0fac69385b686ef0b6c0c683438c7a05a460b420189d206340888acd0ac20d0a088c20105b6063431e811106ee212c2e5444b95462f0c3fd88650d3635521f5cae913610dde1f5811124ca29f41bb42dd902228fc55888670d36272c4b2894d20de26c2088c2db031a18f4088816923e23792088c80b001e0fac0884201831a202c10082db0c7a05a42e485cb05ba29a42ae8e7d182e0bba16ec4e505b6063431e8169250a00142e581f907d608041bb86430c8a038416e844b121225ec8868c8112d524261a7930b0599112e47f8889118e24f449c922508960b32470c60d1209237633789a090171b341f5c20106ee0b6c2b0818d0c7a237417486c7129e202c7c083eb06852376363863d031a) (ReplayFast.packedGroup 6 0x23c60a413d8cbe24ac09e805306ce240c027806f00a201b4026806b21863f0c2a6891f107a174c37787730636242c152829f0b6e167a32fc3671206013c037805100da0134035813d2186023c049865f0d1219cc42a885903ae332456c86ef0cfa19ec11087730c1218f40fc831b0b56174448587078742167a1b3c13d05320a5c485890706ce24ac0298091069e3dbc63c838886cf0a5c483829906ce242a233c3c508cd0d9e048834f06ce0e2232fc06f00da01ac028804d009e42f47b68b151959178636389328a9b014c7b7413d8a9a04f449585e1123e024c339868703ae21542d38cc90f05178609e892b0cbe24bc049868510aa33247c4413d8cbe1784497806f00da01ac028804d0126013c09e90bd0c3219f44198ad129420a64485413d8bc215344878cff027a244c16f866f11fd04f62a6865f125e1784487866f282e23fc3fd8bc9027a245a2f0c9030cbe24bc048832f0bc20e2a339c687110239ea32fc673123e153431285a50cbe304c5fe46b18cae304c31285a526d211149518d072831197e2a68673123e152c03b80c08a97152c31285a50cae0a645f38c3a8a97189432b80c110ba1804511865f0a960b5c53946738ce624ac04886b10532242c2f0838906aa1c1c23045e18a9a023c3cb8799165233242f047078532242c04880930d8e025429b83550ade3d64a0e46b18a9a16240498903146e1d3456c8b2915fe1e6441a8da50ee619f47b7890b0632182431e8a0d0d5a17242ff8a3315f919ce2a6808f0d0e21546648ad90bc33dbc5ab82208a9b19cc495804f00a201ac036806f009a178485e80910a9a28dc3a98ad91652325c3cc88350e5e1ac4497454d8ce624ac027805100d601b4037804d0bc242f404780930a9a07e4110875315b22ca464b8799106a1c1c7c4892e8e0f0244358c6c707123dbc6e986b101291536487808f012615343a98b29150a20d420483d30ba218f47b7454d8ce624ac027805100d601b4037804d0bc242f473d8297120e305c3838b6b19e21ffc41a872f125e1b1c3478dd3012a18dc2a6472f81263e22383c2991216243c04780931f3210242c883d30ba2424404a863d198919ce2f086830bb518de1f885d109b61c1c26f45e18ba6243c495808f01261a2c42a8cc915b22dac73d840b03ae0ea43c185aa8b6f40c489e45618aea26da2aec8f3116a28022aad1390429153629e891687270e4c73b451f872a13f478d843910f6117c287c3bf0f5a0fa2285c685109e2a8c7538cbd14da400a276c00f0129138623f85350ad50c961928236898f0e4420b44a99de21094287446b8d0a2a4c33e4467943e3e9a225c3e90f5a0ef2211c539205d101e2bd8be887eb11fc3218cec84bf12e425d825f07950f5e42c86ef15da41041a8864504621d0211ac5770e021bf43af86db072223042f9864504690f4637186fd0e6e1b6c1c8887e861b108c315851f06190dde06684ba856b006c16d42a384ce05cc03441fd83fa003c15186cd0a363cec0a586ac854707f49b48423001e1b34347851b281a170c0e794c283971acc0e586b4831f0e0c6498c950a8e063c4e541cb8aaa1e2208ecd4d1349030632b862510ba16945df8604812b04744b3809501820ad20b2cd01017e082c041411d823a02544a789a3008a05940e589eb0c4a0ddc0d987bf0e5e1d54377811b222e0ab45dd41cb82ca02544a782ab1346011406082a30c120ddc3df875507a2277c0e5829f25250f462e98b850b4e07e410f4377812a253c4d180c11382121c3ea83771c8d0a8e34c8165134602544a780c113820a8c5428487179e1f54723814506ef0f444ef42a38d32059415580c11382268c41d8bcf0db2051431e929b03f905964d18095129e275c0f3911720721d4a04ac16512fa025426b896709d603044d189c1126622f447d811d090e0a8c4ef837704060f741fa89d7080e01744f582dd10a616ac0fe83570752368c1eb8402880f275c2ee875105ba0b9476f42dd83ae217410e8601165218f427042a3823a059404a84d712ce13ac06089c113460a8c2c488b71c6200140cb89cd05ba0de615d859e85bb341c63f863d14190aee25c84b701a628448c4419789d6146c28384651c72284418683a30b3d02564d980c102ca25f44d189c1023a121c0cb86cd0552275c04a8e07139a34040028c0b0fa61f645518a1716d61fec37c8cc3098e30aa0cbc2bb136505960b289b30182268c0cb82bb9686277a0cbc165023a2e9c4f581970553174c583419782ca268c06089c1090e26cc4eb80951c0e302c4e687dd1a021dd40028da505b9059667f82df053e040206fc0d51489030667f80c109d2037c4d98165030710040cb416592fa33fc06080df136623544b384e902ca27ac08e85dd0552277c1fa89d70ea20aec1bc818287eb080c0f3846b1d150dde002831b277d0aa608e88d512ce0a8c0f381db000a09de3ce877e83b713a494282a507e23ed45b7915303421a446238abf025e3ddc0698a1082cb33fc06080df13662354949816519fe030406f89b311aa259c2748895083e4a120b2c97d19fe030406f89b311aa277c10189670da62d1c05a886520361dec0b240df8d9a030425082c512fa268c243811d09d233fc06f82bb0ba6277c05f820305aa060c14c88b3194e2b6a0c1c2bb0ba6189415440df823a128404a80df094a)) (q (ReplayFast.packedGroup 6 0x2aec4cb49158366317244acf09112a1e4a1b2c3650115244e9c08b8a92230e9c2cf44258112021421245578c8a21f208dc5570b4d03de0d98ba101ee046a487c231045621f2486c96b127a34dc4ca48e192de26fc47089ba8a2714c42898da2921735c471a8dee8bbf01543d545d58baa177a226c44d12133dfc183490792be25846608fb126ed20a651a80df89d6037a339c6731052188a481cfeb0ac9212603388489203196c6c648d580fe12e2336c8d509ca19b247fc089010a4b1a47dc6a726d62842136c6ad04da341a47bc973127204cc897896a908f270c423897291e7139c037423b84762542477c6c7012923ae00283551dfa14723f8c7f1068a025400789c291cf0fc46f048e3928e27141a2897486e70dcc50248dfa6d216aa0a5c14b0b552376069817891af068424448d398662512468c95b0f730a644c2464180a619022b1c5630b3e1ee42158ef122ee090496c826b1fd51a764f6869a8c8319044f045e1937a484c299800f13911376a2d84dc88c306c40d58b750c25117e3d18ad10dd21a6c34f84ff09fa188430f815b072e117c02a846088bb1a0c04a8da30c2a21cc3a7839911a21334094876510ee325c9a384c908ba3ff4270895510e62f0c34e85e088bb11744e248d1812a35a44dc48cf954e2502268c4d11329232e68386ac918f0e74460c6df0e6d22fe1969488916f256424a895a912f34c44d545618ac226e244aca171471224e3808612911f1bec30948819ad2273a08bc117139d15762ae893d128a0f742ba8ea48abb03a42ae85750d023374628455d94362662285c9b9138a31a44a3404d809a1572016c02d009a142a11ac04d005a08d21e8c02d009a0f4206cc04d005a036206dc02d009a036a3a1c02d009a1d0a1b0c02d009a0d823c3c04d005a1e1a43ec04d005a340a1edc02d009a0f6a1d8c04d005a0ec210cc04d005a08621a0c02d009a0d022a9c04d0aa521860168c848b3701342cd4853805a0134577484b809a298a422c04d005a3ab232cc04d005a196240dc02d009a400a40cc04d005a246240ac04d103502ae02680aa90230134430405b805a013402d4313809a00b4189480b809a23423f9c02d17a11f6e0168ddc8d4b013435247d5805a37322dfc04d0b7d1efe026802d28a11ede016804d1bb51ed60168e648f5b01340168bf68f4f00b40268dc48f1b00b47194783805a0134488477f809a00b48444773809a00b47de4755809a24323a8c02d1c6d1d060168e988e5f00b40268e6e8e1300b479646e1805a1b82004c02d00111b7e01686de8e0b00b45de46db805a1b6a380c02d14491bfe016804d13fd1bf6016804d0e111bee026802d0e091b96016804d0dc91b9e016804d0dfd1b8e02686e28ce701343804055809a015232fc04d0df918d602686fa8c2701345ce45e1805a373a2dec02d009a2e022b7c04d149915660268a02851b0a3486544cf899e21ca268c7f11279133e5c4874f285e4b044a24121800a3cdc090428b92b226fc145896e899725744b9828b13a9045e4af8a0913b900e64e989db0aea18d201bc297260d00d6303846f16c1005e00b84de80670bf4181815b1d9900b601688f30d0e133c42a402d806e23ec01688df0a7a00e401688df006a00cc2684037805a237c01a8039001e238c24a8533099600ce26787e4805b00b44758037006600d408b8401119e088457c82d2822f00cc01a88c7022e3752267cb6b1ba900b601b8035099e213450b8a53005a0a5c465402d805a23cc2d780370072315c34388e7109e21544268a49142e504c2de8a550afa18f44778aff053e0b5c469831b07fe27e452344cf9d7e00b601b8033005a232c2ac88fb0d8e23dc2678b468ab300dc01980390c8e16f452c8220805b00d414b88cf005a1ed46ea454d87221e9c3e183bf0c26105a09ec13d00e511863e484168127024c4bd430d8266225a10fc1cb1a022d62106c5a90742299a09ec4c90fc21d3c56887fd1856337c4cc4093841a25ca048c531011f0d348fa406f882a47aa036c04d004200cc515406b8c7e34f2028ca1f144212f2027c6e705ad01360488093009a326442b404d809a1a1c495404d843e24bc2f0813d011e02fc48d806b00da013c037804d00a224043238f6f10622a6c887408f921e087c497806b00da013c037804d00a204f4480808f12361184041851b0c8e15bc286891f12163b8c186918a811f243c035806d009e01bc0268051027a2404047836710de23fa1b3ccff05bd023e047854c830713ac0c1408f921e01ac036804f00de0134028813d1202023c48b85592909023e487806b00da013c037804d00a204f4480821f125e023c049836708120f4c62489071ad217821b3c09101261efc5b587550ffe0d9c2b889070a62388a2a6c90f00d601b4027806f009a014409e8901011e024447f887d122e1394054854d0bbe1efc07087f28adf01ac036804f00de0134028813d1202191c7b7883517122ca42c48575185a241c14b8a36843f024ca0b87ff199219ec2b78cf1165201ac036804f00de0134028813d1202023c04994170ff61ffc5688cc919be19f448f8609121e3e6420483a90b6a087c2d5456f80d601b4027806f009a014409e89010122024c3cb87fd106a19ec31e8647126615bc2988a9e8a9b3e6445f948486cf01ac036804f00de0134028813d1202) (ReplayFast.packedGroup 6 0x7444f180530afa0f241ba89bf2596125466a43c9837627740e889e30afa014c4d0820f9236096c4bd41d18376074410782df85be12442ea8d2a85bf003c33690bf00ce111ca3385ff267a198420a801101fa29a2107c1d109d606ec007891b01be01744b292df0b3e0a941e28ea9109228d20e8c9a1037627740078049197226fa0ddc9a1090e003c02481bb041e13ac67f89d505be259490587d713c6196c24881d10cfa18240a884b7001e0d96223862883a320d4594876f0e9e08746d281f9131e17441e981d106ea35044df41d1a3864a120ddc9a11362003c243804907da3ff42b589bf0a6210040dd89d512421e2c3ec8a3f19922dac378867d191a100c4f186090c7a0f4c84891f503a247920ddc9a1090e003c4d883ed0ad614c40248ffd137e123c45c85d306ca07dc20f896500a60f2464681bb106a2f0c3b784a7094a28bc1da83ab07ed0fb6024848f0ffa1ffc5e18cc9094a248433e83a90c12299219bc9a1129a0cdc4d0886f13b9083e4d0848706ca174c1078b8503f238341d483ed129a011431c8e4687db174c1078365170a38341e288ff1342003c1ba83df14e6169c304841a841f0d944b285d319fe13945a584d907a60fc49428005063640444a9806f28b6083c3338cba86cb174c4d0800f009219bc4a682ed17921a5c4df8c7f0c7a014c6f281f70aa23f144fc8a648667006c1f7888a866310943624249828a22aa0f5c1eb10ca20d43cb83ed1b4601242988b4718da061c29c853519be22846e886e90d361a7c1b286210c3e0ccc14b81f70c2618d4099837d0df61d0c26283ac83d70fb4024853303d507de2e9865b23ea296c6f28cbb1a9644fc2ff82610c0e465c0fb914483d7092431e81eb18da0cbc5a3886710d6332437794070cf507ae3f683ed1b461d4c12485dd1b5618f402485350a721e242c48b8916520aac3fa8331052e04cc1018d1f06ae08740f587470dfd1fd64ca8c8d1a1a1a7a3f6c75307da368c12485dd1b561dec1348a3918da0a5c099424987da368c29886c5069a09a4636824907da368c29886c5069a40dc1c247eb919e26523c4c3ed1b4614c46e886190d36219c4358cc90dde19dc33e863d0d8a0d34611475386ca168e02986e9236a219a29ec05d0b4d116e1a682fc87ef02f4062889287db1a64057437d830e26e20fec14503f90d964dd81878a7a14cc04a800f009103de022837d030e03da16dc51b288e168c7e842b5890e266a140d13f07ee11d42ff426d84824b6416d913f084e240c26d423f87da34520ccc5231a0e146c11f82b4832326fc66f89b6830f1c7c37e412d83ce2ada07dc191033204b204cc0090f55022e3a1867a8093022c0c380491386186434d886b0dde28244ad829712e20a640c6408b8d9a022c4b8829f011625c404a8cab000a01244e180990fda256a04cc365134e03ec4a1891f1e11022e04a82c9011601244e1835b19f2271c1b289a708b6341c31687531e120e144a1831909ae0a041208f7701324e44136475386b61e5c3c9877b15362d2435a89b50c7a242c506800488b702541ad8365134e116c3cb87930ef62a6c5a486b7136a14c485f8cb112163ed41d08fc70009116e04a8049138633e44e38365134e3c241c28943063213ac9b5944686bf0d7c6fa8ba886cb02543a9897109421e2414c800508b60e643f5836509d2265c8f7848709b614c4637445b8ea625c404a87890532001402489c306ca265c1dc84a50fa61f6454d8a1716d6116c85b4789812a1d4c3c4893312e2256c02489c303ce12841cc87f51d1a13a465749338ea625c44ad80950092270c140808b03ce229440c8aab0a62368c4a184e9124732d42cf47eb928601244e1842f132d1d4e04a8297053e0a023a5c29712b51b7624890be8cdb139485f862991d214b2160c6c71b450126024899684930c841b141ef852e25c2024c92312b607bc06f8943008a0b0404a8049138a1b1c4e5829712e2080c8b683628093248c4ad81ef01be250c02485d3008a050c3958ba10cda0a5c3c741ef83de250c4378337138907be16080950d8e248c4ad89cb07d6271c24386290ba6271402e86dd254616ac3f581d703de24cc30082490e9625c2124c91b053e0184124474b840608743a6874b0ea62b4450b8c970d3e24d616783810ae524ce31e8c8d052e20d44b88b2920191b7616080950d8e248c4ad89cb07d6271c31485d300ba27143478cff134e121c2ff863d191a20d414b8bc312e2080c12d867f116518a616080950d8e248c4ad89cb07d6271c4d38bc9136a15442d283a92546302c0a887d9138a2dac6634551808218a42a8865b19760a6436e492f9eb615ca495c4870061248e16080950d8e272c4918869192e219c664899704d23234615834d124f18f45824923858202543638b471395247e3cd9039132d246e67f81830589245e1e282d6811725c43c4808a85832cfc16082991956246c4da8b1710f21bbc0028f0912860d9c4cb89170a19246e1608299000a265c2868053122e037c082491780a6191c15489c48583256c48b8997191a20f43778f19000a0b044e28d69053e25c2160c2c1122e256c4cb8c8d107a1bbc78c8005053e107c2cf491780a6191c4e285d301810b0648b89c50ba6246c31e80531a961894160491b8d5e368c3598875199224666468996922f1abc6d189b50c8e))))) (q (q (q (ReplayFast.packedGroup 6 0xd65d3818d0056003c076865b23ea17242e583f9024a05a420a828900690496198855481db014c0c684a1024a03b45e48517042103b60158ba709420cc40768de5197629cc1064125974e00ac2508667024a069c09e81eb01da15b43fd87bd05324eea09ecba709d201ba092cba70cce19940088cff094204942748bc901fa049c696819e824b2e9c333866519fe00ac0078049091e128434c81eb01da1ef4176829b22a60f4c940820d1b220a6434d82c3000a219409288e10e9e0a52076c4a103d6014c5d3800f0092123c34c89ed027a01cc68780ec827b128434c813c831b06345d386bf03a6172a171c69d1a1a07620e9c02b03a64792108c9ed275a10a20daca5b00f106365d386c10056003c02486990ba61a443478cff294604bc0f6886510d62f0c3778249031a404c0088211218e06d403790de84230544213859e83db527c14c8a8083b319dc30c817d991a2662097c5d300a61a7468685d305c503b65d3800f0092123c34d8ad710ca219c42f8869072e2f0c664879f192e129c252867709fe3d0c050843900a6177422b402b853e03b4015817d174e10040f582eb001e01240ec812f052e4e3a097ccff09421094247886510be21a45e1879f192e129c27e856d016a10340d3812f0ace2f640f641d9800a00ac0768401174e07ac2d7800f0092123c029938510ca217c4348bc30e9e1e7c64b8b39094e129427f8c2b014226544ce860d0a3e1e9a0bec02b01da10040f58ba7001e0124247919b02fa196c3328011052e0a7c0bd929f27120014432885f09b231743b7879f113226744aa81b109fa28bc390887c82fb2e9c0ec91a5005605f44348c9704210b8e4f68676842303b4015840103d630ac1a68269052e25520ecc6c5174d03b60158ba701da47645d3802b042203b20bfc3f305c6138a0bec00f270a07dca4f40ed852e0e7c4348c9703d61db42b5856d10ca121c7af893c80570b245d3800f0092123c01581eb01da05fc0ec886510ce217c4348bc30e9e1e7c64b84a709fe15b43b684e1014205f47af8e591016251c4a2861928b1076614b839e82ff0a5c1d5868f174e03b40078049091e0e7c432817f178607621cfc29f271d05fe24784a110ca2f0c66692c91a4903b622180ed052e0cbc4aa40ed8056110c4ca899b021a07ac1648ba7001e012424784a10d3e3174432886710be2f0c3a7839f0f3e129472c80ed1d6e13f421c817f01e6202c38e854d28b1110e01581eb0886136663d869e845b123c34f8c5d10ca217c4348bc30f3e325c59c84a7094a13f427f84e104fe30ac050839102fa0efc3ea87a50e621f0437d841b082e19141168a5c87570eac221c29f052e4e221d5cba7001e0124247869f10be2fa41d58589174e00ac00780490d3e21a464b81eb185621943a78bc3088625544ca84839e362b7c4968fa088872e9c0078049005607ac247869f10be1e7c27e839d10d2325c61584ff10ca2f0c2508b2d1be20e7c4ca857d18ba129413f80a102ba2e1c22b43ab8756110c14b94c688872e9c0078049091e3fdc34f43ab974e003c024802b03d6123c34f885f0f3e13fc27e8869192e21943a78bc318562fa42b08f1b15be3e84755887b125900ae48d802a868301749d5853c83b3129402e90e080570a5c14f84bf05922e9c0078005009212840159389091e4e3c432886910d62f0c3dd8c970dde076459c84a5223a108c29a83ab01ee24dc53b8ea714da21120ecc1d91d3a31720ecc48f168e0cbc6028b2110ca217c592893d017a2f0c3cf81e303b244741a084a4883f123c432885f10d22f0c3cf8c97094e13fc6198f430142031a0a2c0bf1a02051220dc0a102b204ea124c96b147625ca0a2c14504924a8c53243c98a6e32746b841ad85ea0b24247834f035a0f248d78e5d0376093c20f88950836266a20fcaa70ff22a6c89388ee87930d3c17a83c9126e107c0dd881f287d107e164810510da106e20f8c16879324f4134851d03761e640828cc900a632320d6c005069e06b44a08995068b2a9c7ac8f08835b00141a7848f030e0d140d68c2b18ca31fc3fe89470c7a098a1bac16d03710cde1da8483081e110a185c8710f4621cc5e184a702b213fa142c64f03fe3562095c12b1bdd085e05084fe841f1ff43fc874f1536350c61e90a2837706ec36641d1850a0c2a0ddc1d1134206ec243800f0092085c10789bf092a0dd2107c00f03760cdc20d81d10b5e26844a6848707da083c272800f0c1249941e486610cc6004420a85d51f6a42fc05486a310920a6c14c914c87934994304800f0dba10241e4441b9362355459b892087db014c31e800f0dba2124a3383ed0813111c2ff43ed80a618f400783c9892219b21bac375122626fa107c1670ce907464ee89a103760cdc0e8805324ca3dc40dd820e83a306ec4a689a103a2083e3ff8d5483a301142438ad916d610241e988f5212106ee4d0800f009222e40dd89dd03a226c424783c9041e27544908cdb10262a8c30d87fb01b1083e1e4863d041e06ec4ee89a1001e01240e889b118ca26fc274848f090e246c02e8cff12f618042ff8203254616ac0eb885d043a14ec45943c9837627744d0800f009207444d88c65137e13a42478487123633fc4bd8c8d040616c2107c1bb13ba2684007804903a226c463289bf13c6014c2be820e83a306ec4ee800f0092) (q (ReplayFast.packedGroup 6 0x7c4bd896b0d8e25f409085d3169e25bc0b28971041e3ff2090c97d12ea02fc3618e02818325b400f897b0d8e25b4060801f12f60bb44be86c3055225aa07cc95104ee25a2060c2ed052a2542057c0c1015e0bb44a880c112f628244b9832f0d3e219c664896b19a21b5c029860917322f12060c121018203e2090c51b024103e634182ed12a21b1c4be897305c603e4136863d0c8e25d42e581d10c0109b634182ed12a21b1c4be897305c603e44b881e704da0c641448a411a9e21ca144c6ab06320bb44a881e70d8e25f479e80b5056e353c3b8879710e628fc56c8f1905120012136c6c712fa1a0c176895112e60b8c19486ad0332148c68384eb0d8e09b460d83cb06ed0ca64b8896f18fe25aa171c9770c823f0a07cc4eb11f50306363897d0d860bb434180c10c82334407c883085bb12e425b80d3078e170a090c4eb0972003c176808308ca23ec18c8fe5019a0a9409081fd1602229a154c97d12a2128461587fd0ffe20145e18cc90dde334478c80530c8e00144ba8d01055209244b84295801e34044be875d12d10a264b886af110632b410e822312ee07e402181db0b9618f40e5428192e624e466f886b0dde1a645048bbb12a20a643bb42698856442425e87cd07421444008422d90ca217c545879f09fe13f409b8139082610443b2858506c1084e45889ae842329e43c641f790b21bbc4268a1706b2051c1c341818e8600961c28181071500860108025044501de0a489db03ee1a244268a9b158e01dc4e2420da8b6138a0a4c0df017e266c4e28537053205244c441f785324b120f6c84f15fe0ac442c86ef109a285c80f82d117de197c04f871483c7198c20a41b5836a074e4d5801f265906d60e981b5128d074e00789c50d5e037c4af86c713ba2d1c134899b10ce21a41f584871992325c2b58c8d09c214e413d8658836b06d4553899a836b1ff43ff8b2919e23324495899a835b12143f14191897a02d4297418d881e13f2092caa30cfe48e425284a707260ed41fb85850b022762076cc330191024e1e383c5001e0174140803c80e727c42cf4055a33a084a01ac09f05a100ae4ac8a09136d007e0928ba7031a015429880ed006a00ac0078049091e128434c81910bae2f240398093003e0d8a0c8c05d05320d0460b93b30d460e8446f418d824a03b401a802b174e003c024848f00a606344ce8e0b13b225dc67f8203191a21bc41a8949178613a4459418d80a600d4015860d0dd2219c664920725724eb44cd4111804e008c255405581da0a64002812501da0aac5d3800f0092123c0c68c2b0ad61384242819110ca219c42f8bc3104e1e7c59c84a509fa13fc77b8391027204dc02a8619036a04442ee8417035a1f220dac48f10be1e7c27f813909fa21945e184a507223bdc59c81b51036184c2bd87c10f4e105a0dac48f10be1e7c27e8865178612941c88b39065206b43e484170b7a460a0d6c719083d01561c883bf0faa1e943d587c10df6015420b8645044e18843a4419195ba00120c6c48f0ffa1fec5e18ad10f46129434d9385293e13f41d48609081a237a092c699005600d40f58125000a1aec57b899b064213620a6c96b133604f6006899c824b0a64076c03501da257c0158951024a2e9c0078049091e080c4aa929500ba04f416e85aa827b12841d492a3094a17fc3ec863d0fa103b60c680ed174e003c0248191021a053425f8b47091e2194594876f0ef61d949a7857f0b020cbc36980bd0e0a1bd409e84d9008e30520c8c18d174e003c024848f0d063ac45a3886517861dbc3b2906f094a29b475390790afe24f41da8844831b00d40158ba7001e01243578975168e0cbc433886910d6332464b86ef071609a40d5835713362f1c1f584e10cb105360158891174e003c024848f1ad621944338869065e2f0c3b78cc9192e0abc0f1896b19a2447406c86d6824b2e9c0078049005600d407684bf024a282424789cf115225cc54086d319fa219442f886b017a1dec3b2879f0dde15fc2c087050db61c7439a813d09fe05340a383592389053607a86f9083504f638e85350a7204be37f80f51f49049601a8ba7001e0124a63895d091e186474940ed806a2e9c0078049091e1a640f580ed024a04bc4af8f5d12b904be2478b4710ca217c4348bc30e9e1e7c64b8b3909fa30ac3b28f1b1d4e21ec2414125832215847fb40ed81da25640f5832f09b22652076c0ed03d616245d3800f0092123c590814d168e0cbc011845f10ca08b43f087fb1786120a076c035174e003c024895f18ca255203cc847136d01ce49e90d7128900d603c8035094203b40f5802b174e003c024848f0d3223dc35c807321ae1fc44a2407981da00ac5d3800f0ba6049432d81f70d8201e2092cba70ba60492076c0ed00a60b8c2e9812e81db2e9c01580350b5e003c02486af01da174c2ee86990942123c04981ed10ca219c434886b1786332464b86ef094a076427084230cb20eb40d98d5a81db2e9c32d802b01da05a42e48fc5036904be0768ba7001e04bc32d81f709aa1722097cba7024b00ac01a8053001e0124092896b0e4a06b41b141259a5e11e42a0894881db00ac01a8697020e0bba03cc33100f100d60c6802b174e003c024848f006a174c097865b23ea07b4298886510be21a45e1879f192e092427e8c2b081a2c2448283630851) (ReplayFast.packedGroup 6 0x27244e680ab12b6029c2ba8577019e0a5c4e289c712e20a643448c17130a21341a78a17059e0b440fc91c321221e3c1d283a101aa27d40a840a78156256c0f78049139202ac4ad88a503021ee4343884f0f962164377884d142e1e1457d834f19b21be405382210b2e0e4c1c4861b0c3a06c4230859b0606070c38042218d0e213450b86f9014e336442c86ef10ae325c25081bd182e0e3438082470b3608840d883ac848f002424f4221814e125c3f980f109861c142cd86ff08fe0a9a0c0c049139202ac4ad8687109e1f2c42b8c97109a285c57d84a1114a164c1c98299130a0d3c37c8269014e1c0400487a5093e130c82280eb84fe0ef2055c0491392229415489cb015603ac0c089a7009227244e689c50492261416d86090c16271c32d8a0d0c020c2446541818d12213c57f8e4f13e6088444281810ea2166a110c689109e2bfc7278afb13e622140c0867f0926206c2c94181910a00b2075c0eb0301076e35683191e8d060602482db139103ae05589c51386273412489850552272c14e82ab0c1203ac4e386110c1e0adc1558249130a0a7407589c703b6215c64b885515b233244278aff0302091c14a824b04de080480991c30a62265c0fc8b31191a08840d581b10c8601b2125c88b06660e840088a4706e20c647f586c4848f076c42a8cc90495060614e82470302092e31e8918848f08048098ca107e2135494241819116092c12e87070b5503ae32d81511eee1804123888b08da44fc77a89f6815701244e48249130a02ac343885514920a7c93b8970815701244e48249130a273445281810d0e213c42a884d10b2332450b86ef28ae09941a6836f06e20db445f891d12e2115416882cf203e038410480eb04f61f2c05589b5239a167a13dc57f0b661c0433a84850c2503ae343884d014e03ac5f487090b6634f2132c9cd0092272412489850552272c4e381810d0e2154664945710ae325c524884f15f6229417782a506520994195832d04f61894315862d138615d42c9869307521f2c1c983410932124c04e89b5134e08fc5218331123a12f41228669062d0d062ba859503c2164c1d887bf0e02002437f849f0c2614fc13f4265865201244e48687109e2bfc57d8a4f06820d1c4d380bd0f7e270c3128264868f01244e48249130a0cc47718f4713860ea467043318d4e0cc21a0c249130a05547278a11134e0cf635683318c020904683432980922724343885519924ca2177c04913920aa44e589c703021a1c42a8cc9265209244c2833d049226141848a2c830306044cb426584ca180213dc3190492261435686010482341c4d38265809227241248985048a1a1c4268a17114a0a7c36289710a62105408588151369060602489c9049226144e688a50d122154426885719922dac50b8c9703020cac243857304f60e041b68c8d12e20364167844104c909ee243856b0a62348464641818092272434488590dde215c64b885516d6332417781810902110475a856b080606ac1ee84630a9e1fdc372838504f619ea177c04913921a2442b8c972371060602489c90d12213c57f88a50302095c15741818d1221643778855199218d40c08c8c8553012415442e381ca286216dd045132d0a561248294856f0a944c242938cb649140ea8b5f05250aa65cd89c8853b0a7c4c282490e950a562cf898485130aec066428187522a5213bc4a5095a02d478b8e3c84db0d6437f426990a20b3a124c31b05ea092465589cd069a076c42c86ef071609a42988569119a1b12134c1db109e09241a8835315fe0c6c15888590dde215c64b88a50716057451787090ad503e67a180f88493076c9e08858841f160436d41db80921a244e441658b1e2fa20a1c86510be1dec54d86b7147904867f2859e818303042cf41198c8a1bfa057c96b007e25e40578c9b127102be2738133015e215c64b8f8e81631b14300830f0c0217fca4681d50d460f1405884e281f31c242b840afa2b200fe0578939007e25d4437896a807f02bc49c896b007e174c4b980f912da007c090897a81f300fc2e9897312d604640b280af127213941bd80f920723204897897b0f36201c29885cf1e1247d41f892850f3900fe01f896b015e24e481c80f90f3625ec78482990d8e1e7201fc0af127225ac022811912a20bbc566896d018600fc565872b028625ca08cc119015e23da0cbca7f04d105960b2896d023225cc057893912d623dc89784e50a624c3a0b2c11912e603e44bd80af127225ac090c42f0d8e25f208cc5d301f225ec2a58053015e24e4090896a81f302bc49c80f90ba625ac0228487023218f4090c16719a103e605782808183146c16d86a91fc902be06080af12a1030626b80c0815f02bc34880c109d603e4794897502421b1c4be864719a220c454d888300920d1c71c412192d6121c448897b065e2d1c433886b19921bbc668870f0cfa0e2c0c0861f036218d207cc0af12e603e4504897a815f030427580af0d2d03e64b9812105561b1c0f380f912fa0304275896b19fe175c243819703b625c44b7829d0c7a28346838378824325dc0298fc2818303044b9896d003e25ec363812112ea02fc4b888c5110504864b6801f12f61b1c4be80c112d6121c09089710d8615ac59b8248824325b400f896b12f61b1c680808312d229844be8487026631ba060c0c112da))) (q (q (ReplayFast.packedGroup 6 0x3f414f80c1028601cc27591670c0a055c184933d0c7a02542af8da3022e05e40efc1a71621045e25781711222069423a803a80e703040a1860502ae4cf403180fd0c7a23a425c80730752341c0b881bb03d6045c0cf80950abe069401d865d0d664024589419f833e34aa08bc2990376012407e81430c7a0a7c070811702a22a0443287811502219c4348cc9192e06847c3861919c20ad20d0c9b71ffa266208bc63d012a077c14540fd82860a7c0d081170b3e13944748065078a0e8c1d08307267a137c26d8507020603f423b8564822f167c15281a1052a01a414e81430c7a0a7c1e08421053242fc488823f146a4cf48988d0707a60fc400880fd14d214c40f180950d6621cc5c484cb163a045a14ac1a109ca0a5425b82a98b3e0e8c96c4295818213940d0801706760904033859f144614b200bc241062e167c96c8a23074a005a0d0c4e50286030414485f90bee405c14c859f062e063c0348a111fc606ec0d08295122212ec1f880b51dda0b7c36990ca852b13941d084db0a1221220d0c4e5096e0e8426d81e30d99063e0318c910571050e14f82a50286090412282990b3e063c27282550c120a2403488e9078a0e8426f84db02060c1c0d0809501a63cf468383a903761a6c55f811710ca132c2ba925a8513114422742558bfe27e421088e900d1063e0a183090b3e0a6415281570482063c2ff89f9146a10841d2806911d213ac19e804903760a7c01f868f0b9200ae01584950aba238a0c7c143062a167c0608157048a0a7c0c7803b05120e8414a86c7066228442af84bd04aa05b48cc42958b3e0a241d08143031e0a641528241053e0aa425e84b709d60fec8988065052a18ea154c59f05120e840a1818f05320a940ab8241053e08ec1fd9467052b1a3c2db4289828617ec2cf8de1074e0a24248428d8abe0692144c59f028617ec6f08241074e0f0403483a9048a063c01d8609062a03040ab829f007e1b1c1988513012a157c12a9167034a05b425c868f227a220430a88730f021d3c2c98ce10cfe4d7a12ac4eb0575063e0c786090b3e050c12080c1053e00fc12a83a108e612f43628d07012a06ec0f58c3684ab050c2fd859f02ae37841d383c104aa1a64248425583761b1c2af92a8831f050c2fd83150b3e0a640ab8049053e02d40c786c70662189431585130abe0254954803f07a60fbc30a88730e9e350c12a418f828617ec304859f053203040ab829f007e06ec4728d8b12221b141f7809500ba063c146425592b226e44db856114e908ee25b88ed08a210220cac495226613320abc2450482158c8bb8011062a3fc20a1c1431d9e167a0a1c1570286030414c859f0c0e0e8c25b84eb22623bb44204157818232440ca8601142214b20a1c1570286065622884470c05050e06081571922050a0abc4bd05ca4d820a1c59f22c6239429684bc81830c44060829f0b3e0c3c0a1837b052a181c1d284271f6a0aa42b24143861e0c1414c80c100920d3414f82f502861b1c6d1809506fe1adc438887510f21e8c66486ef032a055c3538d0724ba18043028c71002218f4338840d02f6299427e8501092a127445b88a1136e22fc09d87310397166c33b41578d8e025414f86b710ee325c43887a310e61dbc17a944702f2237405a823b05620acc12a81cb0c0e18f40ab876c8397103414484fc832b065462384eb036d050e18780c1053e06ec0a186070c0a18f414a860906e202545a981ca828706ec2cf830f05320304024834d0746109c1548095028612ec05a840d00921b4c4ac88b70a8e31048344143853e02540dd82f509d607ac35b814310ee1a6c64b86090c0208ec31e876d066a055a154c37106de00ea14ec4e513dd0a566958fec8183003c06086cc82ef05dc1a541578a6e125485188770f4213f427f8c9710e61eec0ef80e70ada15ac0ab8dc1086e1cc43094289892a1db2126c9b7134a09344ca426587160eb4195888e849700144c64249812a27a2093c413081e224a065ce310556215c57a884d142e213c27a86f91c3e1f2c2478495093a32fc16a87050dbe1c7438b89a319fe049c02281b311b20c7c065412781c2253c07a80d509ce049c0bd8c46848f0a2425c422183ae3b7a0e1c6450ced058619682b08117079c80a812d055e05842cd402588320e2c01281b10e12022a0c0c48700d5029e324911a80f71bec6f44049809201ec05380490da102aea2d8b6e814f02ac4ad80a7138606040e1898483df305c15f8c528387273414b8c1712e207bc0e1894283df119c02489c9134e0d3c1c688a50d0e45f44278855109a21644e28aa319922dac50b84050dde33644438ba902be07e40ff81fb063a1c2433d863d238617444cb89b507320f4c7b5805a838701244e4868d10b21bbc42b8c9710aa33240d98049139222948d88bbb069a21842b889270cf50606055829912b5029e02489c9014e250c34588590dde06cc055895b052e0a644b88985069e0e22086c67f0b1e2d6a053c0ab11a201244e480a70d0a2164377888712e202ac3a540cf83620e2a053c0a7134e01244e48689109e2a8c57d80ab12b604340678db10cfe265c30d8b8e821b0c7c3dc40cf814e269c02489c90d12213c055810d114a033c1dc8996819f2a8c57d84a5095a19fc24980c70e2e1b8c12a82590b31029e05389cb00922e5c4e440a78092) (ReplayFast.packedGroup 6 0x2520a1c4e50b3e0f1425d88e9053244c208dc03b053e1b4c416403b827e182408d803b05ca299208dc13f053200ac14f803f05ea1a0c4f681bb0106014c8ee80490d8e025429b811b0182488a08dc03b005604fc4f681bb0236182435685230a4a0a7c27282a5028612ec0ab8691089a33fc7f9415789ca12ec1e583a122a5050e01d84e5023604fc30486ad0a4600ac04184b50b3e0fc48e084da823700ac09f811b13da06ec14f803f0d8e02540298083009214dc35988790dde0c641ad8384823704fc30482990076174c53285a7078e0f14151826703e6462c08d81771961030624a80c081fb014c07e413f805604fc0598048827f00ac029813f0d8e03f40dd413f812a00ac02985371a521aca08bc02b00a60a7c0f580fd0c1a1f9c4dd40fd990e4c4a067c4e5053a242425d40c98ad6128c2b6408d8e9e12540e687650aee252201dc03b003e06ec363803b053e00fc04a802b00a60a646808049091e0bd4341835b0d6a21d4664853701821c6a01dcd01009200ac14f803f0076025489388751992014c67a403b8076015e36381ba807700ac2d189ac80570a64015803b0376007c02b808d097e22746808049053e00fc17a8957168e0cbc369886510be21a44358b250ef62e243cf8c970dde03f44d5810b022e012c1a680c90a6214d436286fd0dfe18f4399841b019e04fc68f8210827f1d9428181c1073a1b6a067c77b013e3142064c0c9093a085a064c0cf01922e940d9848508fe0992064c0c90e22138437d404b92ae012c45f803517de03248a380f4822f051c1ac882481fb075c32d93fb124a26a2046c03b0376007c015889d1a02012414f803f05ea0e640f589a50532255c5a3832f0da6219442f8b250ef61d943cf8ef9038213fc27e80a1118e106a02bc03b0376007c0158d01053e00fc04a8ce7168a21c45688b470532255a01dc02b00ae1b1c04a829f054a00ec07e811710e6167c09f8f77011904fe68082990ef6025414f803f05ea1a0c416812180920304811848f1756338a08bc6150d663ddc31e81210b3d03f634180730056340429b8048811b08541f88d090c6d015e363808d00ae00ac680839900920a7c01f82f50d060254060cb450d962d44614887310e204a40e2876f0f4613fc27e80a5030a0e7436d87350836058409d408d80ae00ac6808399053201242ee829f007e0bd44ab89590d8e02541218ca9010229bc50e887110ee0c2c077838f0f46325c3e340738d8e092202bc02b1a020b0201dc2a50c4a0a640158d01053e1b1c2cf8057007602240608be1047d015e2cf802b1a0201243638095053e00fc50881550c4a28c430482990c7a17dc2fc80731206023409f9335022e015c2a483d30d6621cc438887510f22e243d18cc90dde03f47b489a8827f0fc45f083a6811b0a7c0158d0105321b1c2cf85f70c7a012404a82a50c5618946d1808d043e21cc3a7813f07a6350c126413f874e0f3c8a94073810e11dc23a865d00ae023201dca1102aa189430482a5005601cc122803b02f6167c36382991a020a7c060811702430fc444541178092025429b803f0c2a21cc438887510f21e043bd87a319921bbc07e889d12ae26a44d5810b03d2191c384867481fb1e04024848f0eca531c07e89cf115a206207ec0490b022cf41ad86cb185213fc80f80a504f5030604a80491b46023401f888b07a609341ad8080811b117401f40738056340402486c7012a0a7c01f8a31054a0a645b089030c0e10341d28073062e04c495683991b4614143d18871168901ce680829f007e01cc04281a311161172039c03f011a174422e805789b6138c27484888057167c01580c1062a015c30283a300e63244775407380560c5402b8605074610842068157053204c4478804901fa050c31e852d0d8e02546d18501218a1aca02bc0c100560c5402b8c911422114430480fd028618f40dd81eb0a5a317c27640578c12015c5088073097202d414c802b026203f40dd81eb0d9a003c024869b10be1e7c27f86d3116d01ce14c81430c7a0a7c27581bb20a2093a02bc1430bee1824015831501fa18f4060829f007e3f440c7813f09d634ac04a8da30d6621d466486d909a100ae0a180c10b3e0a6401585f9062e09ac02b8a3100e60f041e2863a80e712f425b8173117500ae060859f054a00ac090815b097612f403984eb022d056e1e082a900d1045e0ab81bb01fa07ac14f91670532050c31e80c1095e14b44248a3508424cf4488847507f6196c04a81df022d048615280c10286167c0ab804900560a641c680fd0c7a0a7c05a913109d604840dd81eb02da05d412085fd00d210d41e08911146a0f4c0ad865b0da6257417b895e82b70f4c31e8095007e12540dd86830d6621cc4388c5f14ae1d3c3b287a304b2490426984ff0af604a4077815b112505d618b860514d60e8c25b415782ae288a0b6c0fd0532256406084eb02421b4c0dd4121857601ce3558d0704820c5a015c0c10286167c07e829f005605cc0ba80d302da0c5c09086ad22ce09142fe8073078a067c08bc1bb03d618f401f80950abe069401d865d0d66142c1c184cf162501ce060814301fa244423a83fb0022196c146402b8182050c2cf802b074617f464884bc8057050c2cf829901fa0a7c01f860502ae012403984eb022e1b1c0a8866103760fec6f0802a822f)) (q (ReplayFast.packedGroup 6 0x2a6c6b88297007d02ce01980b30ba6041a06ec0490a6e00ac00286b310ee325c60e80dc8223139414d8297019e173c1f8807e81d3297c04140b380660234015800501d202cc20086c7007e0254505887310e221d443b8bc30f46332464b8677023a297c02481110a1a264a088c537091e30ac7ca8db902223bdc4cc81390f6a166a08ec083002a195402440b3811a0474059407380e620dc06440b38106012401580050d8e02cc04a411d80660234074802b000a297c02486c7012a14dc5fc80c88203136c46b84de81d300cc04684e506ce03a408082970b9e171408340e98056001404686c7012a020c02480b38a6e01cc4188a9b16f901ce33b8c8d002900ce0468683006601ca02cc5ef121e17b2019c2970056001402c8355011a228401f8285006625041768367132a2694286863d00a6193410589b7077228740248a27001602cc3cb8835110e0c7410c40b387721e045e18276806700ac002803f06aa0a141af8f0917e61e5c3ca879316521dec3c28a9b1bde34d457586ff0e661d6401989951f22445a046c297010306ec01f802b000a207c56e40798376007c0158005268616b202cc02b000a01e4059804900b206ec00f8add10d2325c7fe899280b312fc03c80590102174c27786970d8e0232040c4bf00f201640158005016601240c38d3b01921ff43fd880517861d3c3d186ef23ee3e5404082f91071020614b884680b30bb40598049030e00ac00286c7012a0a5c01f879d1b060204537887310ee0f4c070877b192e15b40d38b550b9a07e402c40b3852e003c3668187001e025401580051b0621dc64b88730e9e01e425f829b182e02cc8a983d31e364be2059c08308563ea443189310b8212a41308a32811b02540c384bf0056001434182ed05d200fc3ce8d83025621cc43b8879025206240788bc30ef61d3c64b86ef091a3c6c44d8db9216243a4443839b063a016a03cc079001e00ac1b380b30536305c96b842b1de2065a03cc02b06ce12fc0028049011a0a5c01f80790ba6152c0dd890d1ffa4fdc4024079852e00fc024849500560d9c0c384bf000a03a4363809516ba21cc43888750e9e1e8c6648079039a3bdc44484d11d2a00bc1ed40e9852e00fc01580050376207ca4f408d86ce0a5c341811d0252012424a8187097e00ac002803f01d2252409281bb027a0234421413d8ba6014460b82c3078a16a2092c3210c1a08b4350408d8c16014c33b808d1069047614b804920ca1fa466e802b000a1be401f410189ca18dc60b40fd80560402060c0c11e3102a605480fb86fa266c4a3912f01f902a605486c7150502a600780490a6600ac00286c703760c8459d89151279024e02b803b007e015c67f80a903061b1c0498d5081530b1436380fa812700ac00281bb064213940548ebd0f2a20cc08e809307da076208ec02b000a014c687860d1b8503de323850c80af33fc02b811d024a03dc4af41258056001418d8bbb071623e44a3411d80ae00ac00287970f2a1e643b78cc9178e014c07b895f26a23af448d8105037503de14b80578056001434193af01ee09240da85d7139e04743ca8ad12942015a08ec02b000a3ba4784895f1792251a07bc03f005600149d780f71e323c244af89470292046e2eb8bc881ef00ac3c98633153602fc8938048808b007c25f802b000a264c56e886510d221ac3dd877b19e2325c3779393007e0b1449f804522aa06a407b4117a15200fa060c64726a9017601584e50182017404988e9097616ac0e786eb0d2903062eb86c7159a0b7c14180ce807700ec02b40678056001475e8c87226e183408d403b80563f2c002402b8056014c08b803b018230042c4829f00ce00fc09f926501060a640249223092a2b2208bc0c1007600ac4ec80531f860a644af40c180761a0c060824901fa1a0c060824900ce00ec015829f00a61b1c0dd8117137618346438817183d045e34180c10492003c02486c70376019c0f58b3b022e0a7c01f86830182092408e86c70376049401d802b01be241c47e899c824b00ac14f803f13a227b4643818a823b1a0c0608249023a048600f8056823b00ec34180c1049203f4363802b135a0a7c01f92b9037503f60da89ce8183019c01d802b053e00fc1ad925f10e62e240298c1f053e00fc07e81bb023a019c01580830d5e368c02482f50d06030208ec29900760a7c41640fd824221c4568812501fa2d1c015913681fb0a7c01f812110e61d3c092811d005627b406f8b890076019c02980fd183d047600f8067007634041cc811d268d04965a9812180760a7c033802b03d617d208dc9d101be252207ec77b06b6442c51c894680cf019c015805301fa06ec041804900760a7c01f811b012a34746ab9126823703f402b406780ce00ac07e81bb00760a7c3638be481fb00ac03389ed01f903ee0dd801f0d91019e14c8067007600ac0298d0100920a7c01f82f50d0603ec4af8bc703a620d404a877b0a6e048207dc11b091e03ea08dc0fb0236323409e411b906a20cc5e1876f171204446169277159e2584517812481f726ac91c825b1325019e01584e50b3e006c1e28ea911d212ec05a814301be383c67f80670236020c56a86c70d2216ac04a815701f60dec1e6415780760a7c015801b007e053c79383cd01c20d34627406780ce0a24414411b81be06ec296800f0236) (ReplayFast.packedGroup 6 0x192423f867a82af055c1f3415b892a25646468ec90b6a06cc169893701fe25420abc7af0f661c1410386e4829301dc3438857192e06ac0a441538022257403b868710ae325c42a8a491992257ca63888d163a09e432489551d9206ac0d8814f8df605362cd86d6828b00fc00894c700ee2574343884f0f9612544ac848f12ae12744af8ad310ae325c42a8a49111a038408b83d3163a2c6c13c8649028a05267648954828f0b2c8be4145835606cc2ac880a822f138c5b7853112aa2fec49b40818afa194c547401180ee257c01f89550d1a215442688571992101464b908112b2045c646863d19820ffc88086010bfe02c4362808125460044a4641438d4617fa08bc03f12aa257c03b868d109a1014840895910aa2dac6648487022e1c6c82283a90c7a3304304840307a627e42ff84450079045e33e867b0c1218f497d8cc0814316142c18aa30f46300c60581171f2a028407e413f8cee10fc33d403b8cfe00ea09ec533090502263328088825713d4294401989ea0062094c4f5029d049627a8152824713d4218412189ea10b208fc4f50865012628d8048823b006c1f891528047008c1e84021804216fa000c0011095046e1898aa8822f123c0c641118c1e0cda044c0890665043e01183f6820b0e3c2254027804e206a07ec0270fa90016002821281f700142f0404d800a013207bc0051e0103a600294f681bf001470d40dd800a49f2068c005220d033e00282f28183001445a40bf800a2782059c00505e102a60028978812b00144f34093800a267a046c00509e1020e00289bc810300142794079800a26ba03bc00512c501ce002894a80cf00142ec405d800a276a02bc00513a5015600285da80a7125475587670f4213fa020c07f0081011636a85728083235452884ba8073001401c403b8af215ec02d4011948634fc1228011082a109c236820c806700145c48aed0d0e1072018cd5f111500ae00286d0803f001445a898d13c204e409a8126801f1b3c002c00500761b1c0404005806600ac0028e310242003c019802b000a007c020895713560c6c200893f04e6264c6b387970f322ca43b78cf1199200c417f4041801e01048ed8041003e00cc015800512be06d418d885b128e06cc1c58b0126a1010600f800f00ae1b34007840109ca00cc020805500a6011404a80490a6e0254015800511d637d45be405589ca0b5c1f8863705c2137a020c0330056020c2f48e3903fa38ea00fc5af001e00cc0158005012638c2007c00f003e26940c38d6700aa010402a802b000a1d7404a4055801e00cc4ab801f803e0172020c02b000a1b1c79781ba801f00cc015800500820154275803b001e012436381bb00ce257c0da88c3139d019e0dd81eb006600ac9c4800505d62b7443586ef00ce25641c58cfb034e02d478940678056001456e885f0f3e219c6648865092a2cec77b84ff113204dc09c80670eca15fc2c086db0e0a1d0c3ef91190cbd019e019895480bb06ec363803a80ab00cc015805500ba434a02ac055030e01740158005012a360c6fa88ea80bb00cc02080a880ab0104019802b000a1a0c4dc8959018202a41244041807601042e9800f00560154030865b05262404363868f1c7608ea02ac6c700a600ac00281bb24ca343a020c3df0d8e0104007802b00c2196c14985c900aa2402022c955126e059c38d404180a600cc01581bb271207ac03980c90b121fec4028f5500cd00ee07e80338066011405f804100a600ec015800500ba2f240688399003e06ec36380950166368c359807718de21c47878e0a80bb01140208033005601740dd801f023d01760198045017e010402e8cd3052e053202ec0330bae011405f804900ba1b1c622809480bb00ec01981d302920252022c367007500fe00780488077011436680330076015c07d403b852e00ec01f40458d8e0104041805301ba0252020c033005600140228041052e01744d5893f26864c2ca49405d8066010405f8049008a0a5c03c848f0056001401f86c7012a1e7429b8db907921adc439887717861dec64b84a714f612943138def028e138401a810f072a15644a34041808a00cc020805d020a175c14b80cf057a2b3202ec02b000a01043638095008a00cc14b803f00ba134407b837c80830104366405d812a00ac3ce8f23022d01060dd8045006600ac002800f00920104174805d121a1aec0f58ffd092a048c3fe40418066023402084e501bd010634b85d7001e00ac02085a126d20d9425b40df808a00cc34780df008207c45fe85a481bf06ec0f5802b01bd02360dd802b008a00cc04684e50d1e07ac29e80dfa93e21a464b80c8811b003c0228033005602341ba80d7052e017460b91670032067c472823a811b22bc04682c6808b0d9c022408d8692097a022c08d0d8e0112068c9ab1b5a2b8a022c02b000a003c02480330376007c4d5899315ba21943a79081008a2692046c02b0066025404680df028a012429b816f10ee325c439877b18560c9a059c0490732025429b802b02de0934439874f268e51f446d8b0e811b0a5c015879d0066023404a836724be02fc43988771b463582046c11b0067023401980b30c7a014c1a180e90ba60bb4200811122c6018c06881f4822307448e18c1681d30234363808d006602cc0298105022203a4024802b000a025429b80c90ff2)))) (q (q (q (ReplayFast.packedGroup 6 0x11e414081a080a30144155814d0102006c2588f670082287c3468857192e213450b88551492148c02482990b9e0f4c065905d08f2312c068c4870fc6251a065c087182d0206020801b0d1a215c64b8049019214cc3f540518036287c024804100a20a5c04091e907520a64343879d109a2a6c50b8ac7117a27944eb897d132215dc31380cb037a4832040c68d109a2a6c14c879d158e27944eb89c1092a4282028c2970036287c2918051010212bc07383ca8103014400d85230092010414c8c170102021e04a8123010e11bc5ed40858ab2315a028c0410036012414c8689109a2a6c202879d158e063c4be81cd1381006e00d800f010a0a5c0284085a3da037c00d8ee30d5a1824020800f23da1a344278afb109a101401f83a9010a0344670899b188626e2068c999136e42044e740859dc61ab46f983a11c760a642b34051807e511c06b8ee301aa0a6408984bd074205a48d48085036e04940bc401b852e003c356805100820a6400d91ed0d1a213450b8175075237cc06e83a10b9e02bc259817301a21af41ea84e282eb1824346884d142e215466484bd27e200fc14d807f012a112409192911f55006e14c86ad00a2010406f868d109a285c3048df300360e8402a9153208a4172089c08d0971039e1d085ce81031a244278855109a215c5248a9b142e2bd4073817512fa253c4d1899113ca277c66c82e3022602041048f0f0f1a1bf20bac79d158d010614b804081ab1ab4a238df301ae12f2020c04100a2003c0ba80d51a0e148c353803f012601540c98083197231fc02e863d100605420c9d1e909ce38ec1e583a11b42040a06ac0d503260cfc3548bfd0979065e0a8865b1005064e3568609007e035479e8083092a03ec02b80a90182024c2438299182e12f41c683a91c760e842b3805d0aea284c1ee8ce90c9215bc7a94175815201cc14c824b069e0d14049416985ce064c244404182ea092401180bf00a205a401f80a90126015436b883510762e2464b92771ffa0174041829b09ce0474020416980e6008c640809281a312f46f983a101a1052e02a816880a3287c028829901ae2b54a0c86ad078e052a0c7d073129d06362ba8649151d062e2d581d7101d062629c86fe830f0d5c136418390b21bbc45f81ec82ff101450b8533102105f64cd8999002a33820b3c0bf0046017403980930c7e059c36c41738d1a21546648173125205f20b9d2170d1a213c57d8857192e164c0b08ec90029056e16c80be80d301a468384b902e61ab2082c27f0209056612286630c01053e07880ef009902e606086fb009a02e4309411f8d0a215466489fa812b0fc41d340238126056c02b817504920254011805d007e182408f883510761d3c64b90810106053c0ac806302f7019c0bd4159890e05fa0a7c02300ba02fc08f8835171218fc2be8c2d0151047e05f805d013718fc6464095817e008c02e8175049200fc049863f000a20cc646406d891e13f47ca8413077e05642ef406398924de4711402380da01dc0ad805702ea092401f80bf0c12053c04a86110c1e008c04d85ab053e0b5c0e7824b13ee07cc03182670d5a04ac390831b023e239c0af8fab0245047e04984870182020c63f892f0c8605b204dc0bf01361684049848705ae0ea401f8a1500f2123c25287d9154633243fd803f018209d427080db82da15ca04dc03f0b4e0b5c0e783c5078607cc031812b0b85008e03680a902ea09240a7809500ee056c02b80bf007e1824049802301b6092c09486ad23160cec1e385ab13ee150c00d809b0cca1744236846908a5026e04d811f0a4104a601f85250a461aac2cf8089142a0f14573812310ba0c5c6418129033a1b12011c077007e01e4243860f0c22030406d802306b20d5c0c1864318ee13820c1c60f0c2205b437d892f065a05ba011c4870046323413a864302da2bcc2b94023891e20d4419883b107a2f0c3d18c970dde29b475384a5094e108c27083850c26008c15686fb0b0a07ec117873a81b70d3c18d8ee9219a1e642f187d080db056c02b8175049200fc05f860905560534054814f012a18443078299182e092c044834f00da16ac16182bf01260144356807901b60fc41d384470245036e060808301f6036c63f406d87520f141e18079283204ac049848f02aa121c25287d90fba2a8c6648b6b0dde1fec13a840b1752138403640db8c2218f4321864504c61ff406d417f8fc601ca0bdc3c50b4905de18c832f0d5a02520bac6af001d05be308860f0c2505b60d881ab111d056e2c4815a80fb0f8c1d9807c82c3182ca75415f86e619948ec817e82b702fc305805682a726ec30589b6829f183405f414d852e0042079c459092a0fa43d9872301e63aac27f401192aa00444b08077007e2c0c03b90450a6a14e403b868d10ae325c42a8cc9090e22342b981198c22183c0d88c8d0c6a0462008c0770022223401f85dd090e1a34427885710b22a8c64b86ef00561a640a6853118da47d41a690450c1246040a78957147614542b981b10ce5053e008925d11e62b820a6cb0300ed031e1f480c70e321eca0a4c43d035615a437f84fd0f86131a0a2c15f0299045e2438b31054e06ac0a74011802201dc3438857192e213450b885514923324427895f298e223401f87cb15a6123c24a849d12ae25640a2815307a6045c0a4815b02ae) (ReplayFast.packedGroup 6 0x1a1c4278aff13e62a2442b8c970f0a3ecc3e585790f6a1b84388875f01a2213c57f8a8912fe03ac2c6904481d70cb42cd904480cb196c01f81d5248a458c303806508da0482068c31b046e0ac43db81ad1f05020604089828133002c00a800f002202648ed80d1130e0a4418d8d4481ab0c6c344884f109a215c0fb818315fe1e142958e1f142e325c23d82b105a2027c1b040d1802200fc250868901a2126c24e884f15fe2a2442c86ef10ae325c42a8cc901ce262c1f0831b01a9039e24d849d220a0fd454a860b03c2070c3c687010dfa1e9429c811701d5035645f8bef0fb50346344884f15fe2a2442c86ef0f0a1f2c850857913160f8418d88bf17de308409c87da81330054005800f002200fc250809901971a244278aff1512215c64b884d080a26dc4c389d10a66037424a8b9f06362fa40a082b103823adc380871101d902660058015001e004401f80990d12213c57f8a8910b21bbc4c18e6113762e7c44f831b0f960f5c1fa80ca8133002c00a800f00221a244268405007e41fc299884f15fe215c64b85af09422c0c04c8da51315026654a83f50209005e621803e802b003c06a8099054a047400a84e711f6005c0688b330742156c26e40d189ce02ac26d81e313f1017e02f8a4b0215005e27388fb054a385c1bb88e91a0e1aac11f8ae7002d005600780d50132047400a809300e60a7c054805d154e33943fe4099802a021e049800f00ae002c0738010808306bc2b886350311005600a800f0d0e026442b8c9710aa332406a8999191a24a40208086802b026400580d5001e0044068804102260052020c4e7054a23ec1238d070a4a1aac120801700822b9c11f837682271a1c4278afb1682215c64b88551492332457f921713e6035c2438113191a063432580da82270d744ec40d1853e003c0058687109e2bec04c8b4110ae325c42a8a4915fe035425f8011007e03444b5899b13e615d402f80df010b14e429a808481a31a1c4278afb1682215c64b81130d0e213c57f8afb13e6215c64b8855149203442ba818d00be035c0b68ec881a31a1c42b8c9701a100564ce8015023e266a04cc68710ae325c06a80991332021c2738ac51245026614f80d5001e026408ec65b0296167a04cc00b001e0044559868710ae325c4278aff01aa00fc250809909ce248c037853104de27cc06f409995661a1c42b8c97109e00fc08e899d127a2a5488290a11c3e06b404c83bc823b1a1c42b8c97109a285c5768125023a044a092cfdf0c1630e208ec4870a620474362863d0e5a05842b9411d869a2b9c1b482d082272a9c49c41098d12213c57f89f310ae325c4268a170216037e2b6856b09c212140b64099893a078404c40858d122154524884f15a600a424e81570109035600780d5012603ec14f80de81cf1f5c05f40df807e020c24a8057018202a406f87fd0ffe20143a787651f6e33243778da709923d1407783d90e821c040c3814481bf3ff401f40d78c362f4a06ac0d5152e002c0078687109e035457d801101ae2d0414f868710ae325c4268a1710aa29244278aff01be26544b789b91c222cc44f9818d021605b206fc03f092a00a42ba851881af0a7c007820101aa4acc343884d080a00fc83f83d301ad03760d88b6281af035c84882a50429035e01f8495160642844ce40d58016003c34388551992213c57f885905ea004401f85310a6614e429a88a1132a26dc4f980d50ac226e4646863d0e86536c32591a50eb21bf4099823915a61f2c24e878d0ab2078439c40d5807e14cc4ca8487136e14c414f813301aa0d348fa80d70d89035634388590dde22fc06a40d7937618f467640d58d0e213c57f89b713e6213450b82f5007e0b3c0fc80d701aa47d206bc9b711421a1c4268a17109e208c57d89bb2412054c85083b704d2127411a40d58b3e42441f78ae6819f104c208804c809f0a8402740cb8dfa07843c64049922e12f2020ce3b0c09006625b82dd078e16748c6400b852e010400c800b0a46012400791ed0672032c067896f069e260a067c03f0a6602041a78b0312d5032e020801906323512040c03f0a662c0c4bf4049852e012203fcf3501e5014623e85350ae1012600c833900820c646a28bcb114500de01b803e808b41fc62589ba806f048c23784712491006e2ac82ce8033010400d80491a0e148c50f80510c5a003c00c829703260154346884d10ae285c64b8299032e032a00cc297008a006c020800f0d1a213450b8855199214940dc80511a0e18b40248299182e006403f8037019e0b1c12e86010c7a37e201bcc170cb60fc48b1823d006d01fe04681090976067c4fc40458082006c50f868d10ae325c4268a1710aa292466480511a0e18b40cc84b100fe0a5c14c80810b9e0f4c1d283f10bfe18f482e8487178e2c7402240518036287c291804100a20a5c02a80d523d2139c1d483cb0742047426d85310d0e213c42b8afb192e30ac0be40d58036287c02a829700920104346884d10ae285c2028c970532032c14d915307a641fc4dd89b706ba2652065d34b1ffa4172028c29700a1021e4a28aa713310146028801b143e01240208299182e032c043817301aa0ea405784ba81ab1a344268a1701ae326c49d80d5128d035e4bf899b01ab33640a386f8810f148c024808707e212bc2e740cb8d1a215c64b808d0976)) (q (ReplayFast.packedGroup 6 0x124031899b133a25ac2be834f01a101260248081942a0b5a024c6311a0e0122031c31b149e1a1c427878501d62bfc5448857192e21546648063191a18fc3a18aa712ee365c3898f8280c7276400e897480c326244bf809b1315010e031801500a6002c0078011007e128403091db008622644bf899d12d600761a7831b0d120354427885703ee060c24e849b0f0a325c23d801d06c1010e00791db002a002c0088685090e2acc427885510b22bfc5b586ef01020c6c1588a47016a0ea4201840b07a6010c05980870a4a12bc7f98100810f12e41b580ae8103003c3428857192e2154664848700a600fc065898a80d72164377884f15fe014c005800f00221ab418c82b1016a3cf450740618d12213c57f806123c60f14523831b01010186344884f15fe2a2442c86ef007e12840358495002e25fc4ce806112d501ae4c1836b12dd018e00a86311a0e1824029800b001e004401f84a100c6476c823889912fe26744b5831b069e3d1c1d4868910aa060c20784850ec1018e3188d0715aa018c02491e301a6023475440638d12213c57f8a89007e1284823897f133a26544b5849500c30d3c06a4053802a002c007801100a6018432d80a680c32834683808680a7002c0078061002200fc0318899133626743448a910afa21544268857199229242028af5192e1da41528053132a312c1e98899007e01ac06f80c904de139c08180aa80d7312c1e988990a6214e426d84e309ce038449e81b3177215cc8ae870880a714cc06e85450de61f142b58053090a1a92031c0150016003c008806100c61a244278aff00d6341c12888551992213442b8c97002e285c05b80d9191a2c0c31e863f0a624694362897708f20d342738c8a81b31a2442b8c9710aa332401f88ad13b2121c065cb0309c215cc29c8119208902de05b88a1137226ec30780d9191901ae356918b078e019c0c8406385ea411c3048899133626743448a910afa01ac4278855090a208c6648a490ed2018c51440b7937206044dd4061801e002c00a806100b3003c00a86a715aa18bc02c40a780ce2e62043c6250d5a0c648c583c7097a02d40c540638c122b542f7815504e21d5c309406180220a7c2cf83c50252076a02cc03f053e167c1e280891d5212f409180d3012a0232027c0b701c60452020c0c1004602fc31f8058802b010402780cb0016003c00880150496015c01f8061010e029c3fd80ed09ce388c624806311f6078c351826104a903b60398aa7012503ae09b92ae810f01742ba831b0182020c07d84950f961d9c3b18795102e1e8451f889f01ae3bdc0f48709010e186c2cd86350df61d0c1f28b1c810f15d43e592be80c30104043404f8082002c0078011002a092c053874d00ae032c8ed80eb0cb601840f3821d03f2013c84840eb82b6015a06bc3510709032e020800b001e004400a824b014e1e5418d88870151029e005800f0022010400a824b0646015a038c22508b50146038864500b1010600a800b001e004401f84a10d3201040288987139e0c6c06585dd0d0e293c4278855109a215c42c8aff0f0a2b4c6648a49142e101464b86ef173e227c06b80eb01da2ed45d8825704a60d440d980a706021b9c38b8f8281db2e7c05a831b115200fc07682d701f23e8c4a284e701fe367a07cc1c100121c1441587430cee04fc31140ed838222a44db853320fe3adc3aa83511dd103ae44f831b115200a420c849d01d61e3401286fd04ae029a075c495136e06f40df85bb06020f4c27c8c4911a50096382802481af0a4451c89728197002c007801100a200544c3831b0082273c454803f0942485c4e880cb097e035c4948687231e213c42a885707ae127424d80d11992292464b83530ed2323462583d302ae312429a86d501f1035e00784a1001600fc008801500a2010490b8987139e22a41488ab901a30c6c57f878515a61f2c5cf82b118420bf424e84f9026a06fc60c86df0e2e50e2045c78d0f6e1d6c192865e80a301040058015001e1a1c4278afb15fe2d0404580510aea4d42045c00b001e00fc00880150082022a051c5750145022e343884f15f62bfc4f989890aea2d0442b8c9710aa2924045820701a1022e4c485750d0e213c3e5849d15a62bec57f8b410e02022a051cc8d0c96028a028c011063600fc2508aff0f9627cc5cf82b1093a126c0f0878d0dbe1c5c02886870636215c42c8c970dde227c1c383510dfa14d407c40d192fe028e24380d7031a036a04cc78d0eb501460d880a28083002c00a800f002200fc2d780990bba01044548987063601448ed89b70d121254299884f109a2bfc3e58405173e0ac40e0907f1d6e0e6c032c6e10b0d0146005800f0022010400a89870636026401f84a118360a444b980d100ca02b402888d91289034645489b70d1214cc42b8183192e3c0a020c00f0132002c00a804123b60044344884f10aa213457f8ad9080a369401f898320fe0f4c84881f9187d010604c800b002a003c60d80d100ca02b401f849b092a127433f85dd00221284343884f10ae216457d8aff0f0a325c3778a8913e603ac028804106362e7c52781e10f1a1c043ad8711046e13e460c8f8281d736944c140d18132002c00a800f18361774008803f0942019404e80d0808325a44bf893b01ae0102028d01b0b8e3cf2020c48703660eb4028804081a3) (ReplayFast.packedGroup 6 0xd3c13187970fde1ff4443806b1752086c27e8fa1063a1c2409c84370c2607fc3da8b66808b003c01f8013017e03dc011808300ae002c03c848f015203ec06087cb17d21d9c0ca87fb106620243d080f11e86070c030887d09f9004e14b801280371294253853320fe41947d08a071e6a0ff40794013801e004c00d8625006a0a6403386b0806b196c0a8860103a242441d28c1680371a2414c8045001e00fc00d884f109a215c42c8a17192e1bbc2478aa3094e129453d806512ee262c1f089d90846138466c803507261562032c48f154629ec0328f0f13124ebc035806e808b011400d8013157a00de14c800f007e123c25283a9182e025401b862f088e07bc3564045853201dc007803f0036004c2c482ab0d12123c427804512ee01967878974808b215c64b884f154629ec42c86ef109a101450b88551492019403f89bb131601140bf8cd880ff22c44274077801e004c00d8299007e002c55c85af091e16241558aa30f461294344884d10ae216450b8405192e1bbc211806502660c344b78c19185615ac03f8da680cb123c55184a7094a29ec03b834f19b201ac01a87cb07260714037806480ef260c29984e11ffa3cd403b401b801e00fc357800b135a25b43448855109a292450b801b010e0232047c9ab135a227497984e114521da42ac853901bd023600592771355021e007800b12da0a644c08cd90df207e407091ef09c61744333841480df387c41187a30f0a14ac3e58887063a00c409c81370f6e0bec093860f0f0d00c628185eb0605006e34488590dde215c64b884d080a213c3d18aed113a1ec44d2852b0a6600bc83f906501ba086c2b584fd01de116420981270e0a1b7c37f818723022ed411387370e7a0c7409d4013852e003c00985dd007e002c14c8031115226a44b982910d0a123c427884d10ae43fc3e58aa3142e325c01a84a5059e108c270801b0726071403240318532003c009800b00de003c01f848f28e625ac007803f091e1a144278aa3094a215c64b84a710b21bbc4268a1710aa332401880870aea0202043ca17091e262437c834f00d6101c443809f063a009a018c00f007e108c2478aa3094e129453d8afb0bba1abc2d784e10102162c2c7902d00621bec32c80bb0395020624787ca80ef073483f906501ba03bc063406f807e25b44c08685109a4c7450b8405135633640fc909107a641fc8f789a480370e5400d40318b2a1d040404013852e003c01f800b002622a44d489d112e61a14247884f109a215c42c883f104614ac50b8c970dde108c27082990522261c03580351c3e221c3828701063a1bfc0b781270c8a08c42f84013801e00fc3428857192e213450b88551992213c5518013091e29ec03782f509c201dc4bb83e1084600c48108081a05a1bfa03bc48f214101be0378299131501be007803f0d0a213c009848f15f621348828165178101660e184230df9004e005868510b21bbc42a8cc9109e2bec44e89ad002625b42bb83f503860a644c0834f00b20862035c1b1063e0e1a031c48f1546018a034c29f130101862bb861700c1018e3d184a708363e52030c1e50b2901265e6804880b3185c5da859480a7189430085ff10ba4a8c76f40498cd6184a021c48f14d90106209804c807b1bfc37d86350b360eec6704033a7f60872018c48f0d0e2164377884f154600642a9882f070e057441f4019891e36c200ac0a5030a1e1a005c043002a003c00580190c4a00c40208049002a006400780330016010c01880410496189403b80a91836016427380530a46066401e945b26f5014e0198043001601dc0078015003200c412580a900b2139c60d80410c4a3b8c79e8d05019a01a401e86a3264100ce021800b002a003c00c803100820174312803301250106125862500ee196c031860123b607540548c1b00b202b42738f3d00de08f468340318c4a00c40bd859e806700fc04180fb092a2e2c3f28b6b198e0ea403385a48063056432d8063148634fc8ed80308033010c049800f007e002c03b8023017e0064125831b006601742be863f0db220cc3c2882301d6149c6bf91430082104c2078231045608cc0d881350172058a019c00b008601dc00c824b0636003c0118093090e00cc0294059869e0c6c0498bf500e5014e0418093090e00fc33e883b192e3ff2019d1db1a3602a200cc00f007e010c05f80230126005406082f500a6017404b863f02ce1b6404188351066139c41180192286341c14f8251015200cc104827101323c3a029c015001e002c02c8053053e04a2029c6ad23160f1c15289f6809305ec16b404380a6002c0078011002a010c31280490d0e213c426885915fe285c377806100d60c6c52383c5078e0b5c040803d0336050a040c0af09ce0d3c51c848a80d71a1c42a8cc90c4a25fc646863d158a02c2030c687109e2bfc4268405007e01845cf81d700ce195a030c2871311012600a80430c4a003c029800b0022018418d806323b6306c55c8aff0f0a291c1e3804880c7196c30081511ef6424442e808103a10186005800f00a6010c00a86250cb618040a8803f12fe1a1400b898323b601ac60d81d51a0e148c11e812108da222a024c03f0cb605443008121044a11bc04782fc8087014c005800f002200fc00a84a100861a1c427885515fe3324544806106362e7c52781d7016a))) (q (q (ReplayFast.packedGroup 6 0x215c64b84e1113a1a2442c86ef10ae325c4268a1710aa3324427882325f219fc01f853109ee005c36286fb0c7a05bc2f6401592da1a2442c86ef17522274344885519920a3c344884f0f96215466487a3002a13f42f385e50ced005634488590dde213450b88551992213c57f8017002a0cac5f882ae802f0eb46a384c4802b1bec384816f08d5004e0d9804f075a1b6c38286fd00c211fc2b84005934a005c4c940018016003c01f800d0022000402b801300f2123c002874d0ff620cc018803f0846017400c80c10042005432f86350dee1d0c646804703ce088a00cc61b0776203400c401583ce1f3a002c00f001600fc00680110002015c009800500f2123c5518aff00863a9c2528783055e0c6c00a400580ba01e424780c10152017c01880050ff6108c27086fb0042184c01e8aad003100860f48aa113e5001603c848f0062017c2ba80c115f62a8c002811b10a607a475384a50636166c01387830eae082411c81c88027003c000800b001a004401f807900ae004c3a687790f2a1fec419802923b6020c07d90b509c2108c060808301f63ff480c8fa1090a079c1118021043a011c37d90410dea0cac31a4029807e01e42478029006303141968aa8805302a401f807909c2108c2d7803f0d5e00a42ee8037191a024a014c48f00ae030401180bf01ee40b437d8be910120122009c03f091e2a8c0218ea70026129200ac29f0495004e02b8aff007e123c4f98fb3004d0006007800d00260004008801500521a22016c4e1091e1294299906517163cd43d4880b040e03f2014c855199200fc4278aa314f6273c42b8c97084639c424784a5005200262bf85810e0a00243a187ab1e9e32341df4029810200fa00ac001001a003c0088031007d000600580130d12215c64b88551992213c000800f1352225c4d580150052108c01f40298016003c01f889d001a00440738aff13e6126c3c2829f13022e7c068835103c20844045847b0df9005600580130d12213c44b87ca80270004164800f007e002c2d78015002600a4344884f109a215c55187a3080a325c211801b23b626da014c0130016003c000800d002a004401f80350051004e0058001002626a200ac6af23b61ec2009c00b001a003c344884d080a215456c803f002600cc84883d320fe26940af91d923e9004e4d693fb22090006006800f0016004c008803f0d122cbc427884d10ae285c64b8001002a123c0168973139e108c270810b1ce21bf4569820f0f9500b600a848f005900563448857192e21545248cc9109e2bfc57d896d1352225c4d589f301461f2c08484950109000634488590dde215c64b88551992213c57f8afb109a2cbc008803f0d5e16bc32d8015091e25b44d48001036222fc048856c8003126c24e848f0cfe285c2ee84e100021214722856b0a7200da000c9f3142e184c31a87010ee6061c00081e101ca00ec1344015802200fc35780390029011627084a50a6641fc7fe8f350f52143a01dc6090c02138411286fb040a1c3201cc5af0d12213c551804310b21bbc42b8c97109a285c3d18855165e1774016897308461f2c73884a509c200dc1ca8cc91e9e3234132867b01fa05240e281c706ae09f201bcd470cb100b6344884f15fe3ecc4f9802c806b1a244278aff154600644f98fb30af2043c08682b2802b2cbc4b689a900221a2442c86ef109e1f2c00a836b1301005601f80110d12215c64b865b1ace130400a403383f200ca00ac689109a285c2028857192e213c57f89f3002a26944c980350c36411201ac9f30c261ed4096809f05a60a940fc91c3013900562998ef901ba3c0c01d4013801e00fc00a8013097e00340088b2f0d12215c64b884d142e213c551848f006227444b990ff20de108c70f852b09c239c436d87050dfa1c7479f8fa480631a24427848f0f962bfc551857b0af200644f9810f21fd004e006800f002200fc005889d135a26a4009868910aa215c6648c9701cd0056006800f002200fc357800b0f62004c0148e610d122cbc427884d10ae2a8c57f8a17080a325c021813d0aee00644bb802f13e600ea009c9ad214226a2006c297001e00fc005801300f200e424780a90532092c1a7801500ba003451c82030ef21df45518ad9094a087400fc3a904410036009801500ba003c01f80a9001601e4247800d017d005601c800f002a189401a40158026003c01c8299015200fc0058079008a123c01b87d30fb21f745518821142e2a2c3cf8cc90dde1fec211824b069e01ac05f80230182221c18e80510b0a00c437c82fb003e0052028c0c100a20196384867c80730a5c01c405597861c0a01cc00f007e002c0098079091e015414c803880ab011402a810680c314d40c44045852e004c041800f007e002c03c804500c2189401a805d18ca024a030c013001e00fc04180450532092c2c4800b00f2123c05480fb00c202fc2c2858300461bb405087790ff620cc37c902d09c2053a030cb351faa1d9c84a8b67071e03bc64b8e2704fe07ec07e40458026003c01f800b00f202a407d8057008a0174101848f0182017c030861d01be1ff45e18b29094a164410e406180ba1944324808300ba01f42ba848f018203a43d687cb032a42543fe83590e9a03bc1dd8f430efd0116009800f008a015c01f800b00f2020c07d80a9091e030432d82990496) (ReplayFast.packedGroup 6 0x4e21180eb15161fe2004c00f001a0044002801b04960c6c05f8023007e002c03c8003018200643ca87fb09c2005406b80130e12161411980db0012208408880928027138418d848f01822aa406b80bd10fa1c24397804d0026036a00cc03f091e030455187a31046010c753801906a221f46bf84fd00ba476c07d401b853e000a00ac03f017e008c0d88043018a3d0c3e987dd01f6208438591db09f635fc02e4013875e004a004c5ef0aae17ca001c005001e003400880a90012000c125831b069e005440040038012003c0068011007e002c0028079091e02a40018aa9018602f400a87790f2a1fec21184e1070a0d5c37e871f003612fc00b80f518a2017200dc03f01063ff40494015801e00fc005800500f2123c000800d0022001e5518aff094a007c157400380120014054801b0ef21e543fd8833000a003c01f800b00f21384211800d00220cac2ee848f0062030400085890d3200840018007003a12fc00b801500ba12142ac893480430014007803f001601e427084230002003400886250656123c01880c100423a9c3ee8775103a075c0128edf090a0a9433d802901390086002800f007e1384211801700ba167c085838d00990076060808301f63e8406f84851a8e19cc33b401b8002003c0068011000a00243128177007e002c03c848f154612941d480010c4a0034007803f001623243c88b65088e2b9c648812a8013003c0068011007e002c0028079091e02a401880c1017e0024125831b069e2aa405e880100330c6c2478aa30f0a1e8c07582fd045608cc11885bd0a6a1cba004c005001e0034008803f001601e4054800105ea002200ac0030c6a099438e81870dfe06cc07a82050599004e5e18744801302fc2478031018216240048aa9018602f400985830b0a1b6c382873500321de43fd842309c2106c00e84bf002900660608aff145e008200ac0c1010603ec10d80190fde1f843fd8bc30279004e24780bf00122aa405e802301821d8c3b28681002a209c3cb87fd0eea108c27082af203e094c0ee835700821e1a004c48f0062030419580150b06161400d84bf00421c9c3bc87950ff6108c270801300123a9c3e9879f004a121420785730a060e0405282d0804b18d40c380750dfd00862478aa30f463a9c25386db024e1cd443f401b891e00c4060808301f6006c2118c75005d006e24780190ef21f843fd805b090a3e8200ccaa300c63a9c4604015891e00c406087650ece1a0484a8beb0fde1ff45588cdd0846138475384a7002a12fc00e87330c6a103c43f4015891e129c060808301f63ff43d4806c80131c1400e40058016003400780110d12215c64b884d080a2154524884f15fe2a8c0008589007e006424790ff20de108c05e84a50752005416480090c4a3b7c0eb8b9f055e0c647718005005a0a7c4c188df127603fc223812b02d605c40cf929a800b003c00680110d12213c57f8001154600fc00c848f094a0ea40048edf03ae2e7c00a8005053e2622004c00f001a0044344884f154600fc00c848f094a43fc05e8857192e108c57f934f10aa332400085890012003400780110d12215c64b803f00320014427848f09c243fc05e8aff1c9e4d3c42a8cc90042276200ac00d001e0044344884f154600fc00c848f094a0ea487f80bd10ae325c2118aff1c9e4d3c42a8cc9000a00042c486af002a177476f81d7055e0cac004868910ae325c270884f1546123c25290ff017a41bc4268405142e21546648975008a00dc00e8f4f0c690056344884f1546123c25290ff017a215c64b8423109a101450b885519920054004c0090f9500564ec801512e90066006800b001e0044344884f15fe216437788551492332400280010032006c3128025055e075c76f82d7006627e2012c00f001a0044005831b00d1006e00589ab001a2bfc0078011269e00fc97989ad247216e43b48f0f1c3e127414f8981063640fc0124019800a002c4d5800d001e0044344884f10b21bbc42b8c97109a101450b885514923324000803f12da042c00c89ad0c4a006c52781f7004e012c01a834f02b22602013c0dd004d00d64b689a5009610541a686c5006718f467a40298c7a27e2013c5330a8a073475b807a8037002c007803f001a00440028689109e215c64b8aff269e213450b89ab02160cb419580df0a721c242b9838122f900664d585dd1e1e387c24e808e800b006400b800f23b60b2401f800d00221a244278aa3000a29ec021848f10ae325c426840510aa33243d185af21fe108c00d80bd13761384010c7cb1c3e161436d870102de016200ec71d025d0066007803f001a0044344884f1546001453d8043091e215c64b8855199200042c486af21fe108c05e84a50752007400c897709c2387c3e585850e0a1c0437f816f0c8a411433c848501f9006687f80bd0d12213c42b8c97109a101450b8589002a006200ec001001a003c312865b25363b7a00cc68910ae325c211884d142e215466485af09c200dc394401588462a8c8378a7b091e387c29587cb0e0a1b6c09e871d0e6a03d437c8fa500c2018a002c00b001e00548ed8004802b002c006800f0d12215c64b8017135a00540d88018802f0004006800f0016196c0294015802225b444e868910ae325c01f801d130200542cf808915ce005c0d580199d92264a00bc03f0d12)) (q (ReplayFast.packedGroup 3 0x2f400c822900390066026838d05ad005601f801100f2092c00a831b0bba123c06080190ce61214220843b1d6a3e842b584a5034e06cc04185310fa601cc07f8a8b0f3e140c098819f0c0201c4362401980f2092c00a80130636030406b8064802b0c6c0d88043018a04d402a4007801e003400880050006002414f824b063600fc000800b00f2123c0034009801e00fc005800500f2123c060800d0022008c05f801b04960c6c0098009045600543ca87fb09c22aa406b86ff017a0064382801d83ba474c1574019807e02fc011858308264bac2f9401584560c6c0608aa30f0a208c39f8ea705fa07741a880cf0f0d) (ReplayFast.packedGroup 2 0x15800b000a01e40008589001e00340088699000600243128017053e001c3ca87fb1066005400d8257007e13841258013063601742478aa901ae0abc05e876b1966006200dc0050d32002c007800d0002162400180090c4a0a7c00387950ff620cc00a803f00f2004412584e100260c6c2478aa901ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2209013 : (runProg 6 (evenMask 217) (s2209013,get4 s2209013 0) p2209013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h20 h28 h32 h44 h46 h48 h52 h56 h58 h59 h61 h84 h100 h105 h113 h120 h122 h123 h125 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u24 := (R u56 (R u32 (R u20 Z1181 20) 32) 56)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R (R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123) u125 125)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u89 Z1216 89)
  have good : Claims4 f s2209013 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u20 Z905 20),Z1812,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z309 71),Z3899,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1144 71),(R u48 Z2022 48),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z516,Z3980,Z516,Z516⟩,(R (R Z1453 u25 25) u61 61),(R (R Z2300 u46 46) u61 61),Z3378⟩,⟨⟨(R u7 Z694 7),Z4079,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1590 32),(R u57 Z2503 57),Z3579⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3801,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R (R (R (R u20 Z976 20) u24 24) u28 28) u52 52),Z1884,(R u56 Z2768 56)⟩,⟨⟨(R u1 Z373 1),Z3919,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u121 (R u89 Z1257 89) 121),Z2117,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨Z563,Z4002,Z563,Z563⟩,(R u32 Z1485 32),Z2365,Z3427⟩,⟨⟨(R u71 Z730 71),(R Z4111 u100 100),(R u71 Z730 71),(R u71 Z730 71)⟩,(R u65 Z1670 65),Z2583,Z3625⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3835,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1039,(R u6 Z1924 6),(R u56 Z2808 56)⟩,⟨⟨Z434,Z3940,Z434,Z434⟩,(R u89 Z1301 89),Z2181,(R u128 Z3247 128)⟩,⟨⟨Z610,Z4022,Z610,Z610⟩,Z1526,(R u48 Z2390 48),Z3479⟩,⟨⟨(R u1 Z802 1),Z4131,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1724,Z2626,Z3661⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3874,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1093 70),(R u7 Z1973 7),Z2846⟩,⟨⟨Z474,Z3960,Z474,Z474⟩,(R u89 Z1362 89),(R Z2221 u123 123),Z3325⟩,⟨⟨(R u6 Z650 6),Z4058,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1545,(R Z2430 u112 112),Z3528⟩,⟨⟨Z854,Z4159,Z854,Z854⟩,Z1758,Z2703,Z3718⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3775,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z913,(R (R Z1824 u44 44) u52 52),Z2753⟩,⟨⟨(R u71 Z313 71),Z3903,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1152 71),(R (R (R Z2062 u100 100) u112 112) u120 120),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z524,Z3986,Z524,Z524⟩,(R u89 Z1459 89),Z2306,Z3385⟩,⟨⟨(R u7 Z701 7),Z4084,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R u32 (R (R Z1612 u24 24) u28 28) 32) u64 64),Z2541,Z3596⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3816,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1009,Z1892,Z2786⟩,⟨⟨(R u65 Z396 65),Z3925,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u89 Z1263 89),(R (R Z2141 u44 44) u58 58),(R u128 Z3199 128)⟩,⟨⟨Z576,Z4006,Z576,Z576⟩,Z1490,(R Z2377 u112 112),Z3434⟩,⟨⟨(R u48 Z746 48),Z4116,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1693,(R (R Z2591 u113 113) u122 122),Z3635⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3841,(R Z189 u100 100),(R Z189 u100 100)⟩,(R Z1051 u69 69),(R u70 Z1941 70),(R u56 Z2812 56)⟩,⟨⟨Z443,Z3944,Z443,Z443⟩,Z1322,(R (R Z2191 u44 44) u59 59),(R u128 (R (R Z3311 u112 112) u120 120) 128)⟩,⟨⟨Z622,Z4027,Z622,Z622⟩,(R Z1531 u96 96),Z2398,Z3501⟩,⟨⟨(R Z814 u25 25),Z4137,(R Z814 u25 25),(R Z814 u25 25)⟩,(R Z1741 u100 100),(R (R Z2641 u113 113) u123 123),Z3670⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3878,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1102 70),(R u71 Z1991 71),(R Z2853 u120 120)⟩,⟨⟨Z484,Z3966,Z484,Z484⟩,Z1405,Z2259,Z3333⟩,⟨⟨(R u70 Z667 70),Z4063,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1553,(R u48 Z2444 48),Z3540⟩,⟨⟨Z863,Z4166,Z863,Z863⟩,Z1769,Z2713,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3782,(R u65 Z25 65),(R u65 Z25 65)⟩,Z939,Z1866,(R u56 Z2757 56)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3909,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1158,(R u57 Z2072 57),(R u128 Z3096 128)⟩,⟨⟨Z529,(R Z3992 u100 100),Z529,Z529⟩,(R u89 Z1466 89),(R (R Z2325 u105 105) u125 125),Z3412⟩,⟨⟨(R u71 Z714 71),Z4089,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u1 Z1647 1),Z2560,Z3613⟩⟩,⟨⟨⟨Z88,Z3826,Z88,Z88⟩,Z1019,(R Z1902 u69 69),Z2797⟩,⟨⟨(R u89 (R u65 Z408 65) 89),Z3929,(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,(R (R (R Z1292 u25 25) u28 28) u58 58),Z2156,Z3231⟩,⟨⟨Z580,Z4012,Z580,Z580⟩,(R u32 Z1496 32),Z2382,Z3441⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4121,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1699,Z2606,Z3645⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3860,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1057,(R u70 Z1951 70),Z2817⟩,⟨⟨Z459,Z3950,Z459,Z459⟩,(R (R (R Z1345 u25 25) u28 28) u59 59),(R (R Z2195 u44 44) u59 59),(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128)⟩,⟨⟨(R Z631 u69 69),Z4048,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u32 Z1536 32),Z2419,Z3512⟩,⟨⟨(R u65 Z830 65),Z4148,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1745 u100 100),(R (R Z2646 u113 113) u123 123),Z3706⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3882,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1122 7),(R u71 Z2000 71),(R Z2857 u120 120)⟩,⟨⟨Z493,Z3970,Z493,Z493⟩,(R (R Z1423 u84 84) u96 96),(R (R Z2274 u100 100) u112 112),Z3341⟩,⟨⟨(R u70 Z674 70),Z4068,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1576,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3568⟩,⟨Z889,Z1786,(R Z2724 u61 61),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3787,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u20 Z954 20),(R Z1876 u5 5),(R u56 Z2764 56)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3915 u100 100),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 (R u89 Z1249 89) 121),(R u57 Z2080 57),Z3158⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3996,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1481,Z2360,Z3420⟩,⟨⟨(R u71 Z723 71),(R Z4106 u100 100),(R u71 Z723 71),(R u71 Z723 71)⟩,(R u1 Z1655 1),(R Z2566 u58 58),Z3617⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3830,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1028 u5 5),(R u6 Z1912 6),(R Z2803 u120 120)⟩,⟨⟨Z427,Z3935,Z427,Z427⟩,(R u89 Z1296 89),(R (R Z2166 u105 105) u122 122),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z599,Z4017,Z599,Z599⟩,Z1514,(R u48 Z2386 48),Z3452⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4126,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1707,(R (R Z2616 u52 52) u59 59),Z3654⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3864,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1077 6),(R u7 Z1965 7),Z2832⟩,⟨⟨Z468,(R Z3956 u100 100),Z468,Z468⟩,(R u89 Z1350 89),Z2214,Z3320⟩,⟨⟨(R u6 Z638 6),Z4053,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1540 32),Z2424,Z3519⟩,⟨⟨(R u20 Z847 20),Z4153,(R u20 Z847 20),(R u20 Z847 20)⟩,Z1751,(R (R (R Z2698 u84 84) u100 100) u120 120),Z3712⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3886,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1129 7),Z2005,(R (R u56 (R Z2883 u24 24) 56) u64 64)⟩,⟨⟨Z504,Z3976,Z504,Z504⟩,Z1431,Z2289,Z3372⟩,⟨⟨Z682,Z4074,Z682,Z682⟩,(R Z1582 u96 96),(R u57 Z2496 57),Z3574⟩,⟨Z898,(R Z1796 u100 100),Z2730,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u20 Z907 20),(R (R Z1820 u44 44) u52 52),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z310 71),Z3900,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1146 71),(R u56 Z2023 56),Z3052⟩,⟨⟨Z519,Z3983,Z519,Z519⟩,(R (R Z1454 u25 25) u61 61),(R (R Z2301 u46 46) u61 61),Z3380⟩,⟨⟨(R u7 Z695 7),Z4080,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 (R (R Z1608 u24 24) u28 28) 32),(R u57 Z2505 57),Z3589⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3803,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R (R (R u20 Z977 20) u24 24) u28 28) u52 52),Z1886,Z2778⟩,⟨⟨(R u1 Z377 1),Z3920,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u121 (R u89 Z1258 89) 121),Z2126,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨Z569,Z4003,Z569,Z569⟩,Z1486,Z2372,Z3430⟩,⟨⟨(R u71 Z732 71),(R Z4112 u100 100),(R u71 Z732 71),(R u71 Z732 71)⟩,(R u65 Z1673 65),Z2586,Z3629⟩⟩,⟨⟨⟨Z141,Z3837,Z141,Z141⟩,Z1043,(R Z1926 u46 46),(R u56 Z2809 56)⟩,⟨⟨Z437,Z3941,Z437,Z437⟩,(R u89 Z1303 89),Z2183,Z3257⟩,⟨⟨Z613,Z4023,Z613,Z613⟩,(R Z1528 u96 96),(R u48 Z2392 48),Z3481⟩,⟨⟨(R u1 Z804 1),Z4133,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1725,Z2627,Z3663⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3875,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1095 70),(R u7 Z1976 7),Z2847⟩,⟨⟨Z477,Z3961,Z477,Z477⟩,Z1365,(R (R Z2222 u105 105) u123 123),Z3327⟩,⟨⟨(R Z656 u46 46),Z4060,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1546,(R Z2431 u112 112),Z3530⟩,⟨⟨(R u20 Z856 20),Z4160,(R u20 Z856 20),(R u20 Z856 20)⟩,Z1760,Z2704,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,(R u65 Z21 65),(R u65 Z21 65)⟩,Z916,(R (R Z1825 u44 44) u52 52),(R u56 Z2754 56)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3904,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1153 71),(R (R (R Z2063 u100 100) u112 112) u120 120),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z526,Z3987,Z526,Z526⟩,(R u89 Z1460 89),Z2311,Z3386⟩,⟨⟨(R u7 Z703 7),Z4085,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R u32 (R (R Z1613 u24 24) u28 28) 32) u64 64),Z2547,Z3602⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3817,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1013,Z1895,Z2787⟩,⟨⟨(R u65 Z399 65),Z3926,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1269,(R (R Z2142 u46 46) u58 58),(R u128 Z3200 128)⟩,⟨⟨Z577,Z4009,Z577,Z577⟩,(R u32 Z1492 32),(R Z2378 u112 112),Z3436⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4117,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1695,(R (R Z2592 u113 113) u122 122),Z3641⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3854,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R Z1053 u69 69),(R u70 Z1944 70),(R u56 Z2813 56)⟩,⟨⟨Z446,Z3947,Z446,Z446⟩,Z1339,(R Z2192 u44 44),(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩,⟨⟨Z625,Z4029,Z625,Z625⟩,(R Z1533 u96 96),Z2399,Z3508⟩,⟨⟨(R u65 Z821 65),Z4138,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1742 u100 100),(R (R Z2642 u113 113) u123 123),Z3671⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3879,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1103 70),(R u71 Z1993 71),(R Z2854 u120 120)⟩,⟨⟨Z486,Z3967,Z486,Z486⟩,Z1411,Z2265,Z3335⟩,⟨⟨(R u70 Z668 70),(R Z4065 u100 100),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1560,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3563⟩,⟨⟨Z870,Z4167,Z870,Z870⟩,Z1772,Z2719,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3783,(R u65 Z26 65),(R u65 Z26 65)⟩,Z942,Z1869,Z2758⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3910,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R (R Z1214 u84 84) u96 96) u120 120),(R u57 Z2074 57),(R u128 Z3097 128)⟩,⟨⟨Z532,Z3993,Z532,Z532⟩,Z1468,(R Z2326 u125 125),Z3413⟩,⟨⟨(R u71 Z717 71),(R Z4102 u100 100),(R u71 Z717 71),(R u71 Z717 71)⟩,(R u1 Z1649 1),(R (R Z2562 u52 52) u58 58),Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3827,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1022,(R Z1904 u69 69),(R Z2800 u120 120)⟩,⟨⟨(R u89 (R u65 Z411 65) 89),Z3930,(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,(R (R (R Z1293 u25 25) u28 28) u58 58),Z2158,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z583,Z4013,Z583,Z583⟩,(R u32 Z1497 32),(R u48 Z2383 48),Z3443⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4122,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1701,Z2607,Z3651⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3861,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1063 6),Z1952,Z2818⟩,⟨⟨Z460,Z3951,Z460,Z460⟩,(R (R (R Z1346 u25 25) u28 28) u59 59),(R Z2196 u59 59),Z3317⟩,⟨⟨(R Z632 u69 69),Z4049,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u32 Z1537 32),Z2420,Z3514⟩,⟨⟨(R u89 (R u65 Z832 65) 89),Z4150,(R u89 (R u65 Z832 65) 89),(R u89 (R u65 Z832 65) 89)⟩,Z1746,Z2675,Z3707⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3883,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1124 7),(R u71 Z2002 71),(R u56 Z2862 56)⟩,⟨⟨Z495,Z3973,Z495,Z495⟩,(R (R Z1426 u84 84) u96 96),(R (R Z2275 u100 100) u112 112),Z3351⟩,⟨⟨(R u70 Z676 70),Z4070,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1578,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3569⟩,⟨(R Z892 u84 84),Z1789,(R Z2725 u61 61),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3789,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R (R u20 Z972 20) u24 24) u28 28),Z1879,(R u56 Z2765 56)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3916 u100 100),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u121 (R u89 Z1251 89) 121),(R u57 Z2081 57),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3997,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u32 Z1482 32),Z2361,Z3422⟩,⟨⟨(R u71 Z726 71),(R Z4107 u100 100),(R u71 Z726 71),(R u71 Z726 71)⟩,(R u1 Z1656 1),(R (R Z2567 u52 52) u58 58),Z3618⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3831,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1032,(R u6 Z1915 6),(R Z2805 u120 120)⟩,⟨⟨Z428,Z3936,Z428,Z428⟩,(R u89 Z1297 89),(R (R Z2167 u105 105) u122 122),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z601 u5 5),Z4018,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1516,(R u48 Z2387 48),Z3454⟩,⟨⟨Z792,Z4127,Z792,Z792⟩,Z1710,(R (R Z2618 u52 52) u59 59),Z3656⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3866,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1079 u24 24),(R u7 Z1967 7),Z2843⟩,⟨⟨Z469,Z3957,Z469,Z469⟩,(R u89 Z1351 89),(R (R Z2217 u105 105) u123 123),Z3321⟩,⟨⟨(R u6 Z641 6),Z4054,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1541 32),Z2425,Z3521⟩,⟨⟨(R u20 Z849 20),Z4155,(R u20 Z849 20),(R u20 Z849 20)⟩,Z1752,(R (R (R Z2699 u84 84) u100 100) u120 120),Z3713⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3895,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1130 7),(R u48 Z2013 48),(R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64)⟩,⟨⟨Z506,Z3977,Z506,Z506⟩,Z1436,Z2291,Z3373⟩,⟨⟨Z686,Z4075,Z686,Z686⟩,(R Z1583 u96 96),(R u57 Z2497 57),Z3575⟩,⟨(R u20 Z900 20),(R Z1797 u100 100),Z2736,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3764,(R u1 Z16 1),(R u1 Z16 1)⟩,Z909,(R Z1821 u44 44),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 Z311 71),Z3901,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1148 71),(R u56 (R u48 Z2025 48) 56),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z521,Z3984,Z521,Z521⟩,(R u89 Z1455 89),(R Z2302 u61 61),Z3382⟩,⟨⟨(R u7 Z697 7),Z4081,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R u32 (R (R Z1609 u24 24) u28 28) 32) u64 64),(R u57 Z2506 57),Z3591⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3805,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1004,Z1889,Z2784⟩,⟨⟨(R u1 Z379 1),Z3921,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u121 (R u89 Z1260 89) 121),(R (R (R Z2138 u44 44) u46 46) u58 58),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z574,Z4004,Z574,Z574⟩,Z1487,Z2374,Z3432⟩,⟨⟨Z735,Z4113,Z735,Z735⟩,(R u65 Z1679 65),(R (R Z2588 u113 113) u122 122),Z3632⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3839,(R u20 Z161 20),(R u20 Z161 20)⟩,Z1045,(R u70 Z1938 70),(R u56 Z2810 56)⟩,⟨⟨Z440,Z3942,Z440,Z440⟩,Z1312,Z2185,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z616,Z4025,Z616,Z616⟩,(R Z1529 u96 96),Z2393,Z3486⟩,⟨⟨(R u1 Z808 1),Z4134,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1727,Z2630,Z3665⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3876,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1099 70),(R u7 Z1977 7),Z2849⟩,⟨⟨Z480,Z3962,Z480,Z480⟩,(R Z1373 u123 123),Z2252,Z3328⟩,⟨⟨(R u70 Z661 70),Z4061,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1547,(R Z2432 u112 112),Z3531⟩,⟨⟨(R u20 Z858 20),Z4161,(R u20 Z858 20),(R u20 Z858 20)⟩,Z1763,Z2706,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3778,(R u65 Z22 65),(R u65 Z22 65)⟩,Z924,Z1852,(R u56 Z2755 56)⟩,⟨⟨Z315,Z3907,Z315,Z315⟩,(R u71 Z1155 71),(R u57 Z2067 57),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z527,Z3988,Z527,Z527⟩,Z1462,Z2317,Z3388⟩,⟨⟨(R u7 Z704 7),Z4087,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1640,Z2548,Z3610⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3823,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1015,(R Z1900 u69 69),Z2788⟩,⟨⟨(R u89 (R u65 Z402 65) 89),Z3927,(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,Z1286,(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z578,Z4010,Z578,Z578⟩,(R u32 Z1493 32),(R Z2379 u112 112),Z3437⟩,⟨⟨(R u32 Z751 32),Z4118,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1696,(R Z2593 u122 122),Z3642⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3858,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1055 u69 69),(R u70 Z1949 70),(R u56 Z2814 56)⟩,⟨⟨Z451,Z3948,Z451,Z451⟩,(R (R Z1343 u25 25) u28 28),(R (R Z2193 u44 44) u59 59),(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128)⟩,⟨⟨(R Z627 u69 69),Z4030,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1534,Z2401,Z3509⟩,⟨⟨(R u65 Z824 65),Z4139,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1743 u100 100),(R (R Z2644 u113 113) u123 123),Z3674⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3880,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1105,(R u71 Z1997 71),(R Z2855 u120 120)⟩,⟨⟨Z487,Z3968,Z487,Z487⟩,Z1417,(R (R Z2270 u100 100) u112 112),Z3337⟩,⟨⟨(R u70 Z670 70),Z4066,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1573,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3564⟩,⟨Z878,Z1783,(R Z2721 u61 61),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3784,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z945 u84 84),(R Z1874 u5 5),Z2759⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3911,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R (R Z1215 u84 84) u96 96) u120 120),(R u57 Z2076 57),Z3098⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3994,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u89 Z1471 89),(R (R Z2327 u105 105) u125 125),Z3415⟩,⟨⟨(R u71 Z720 71),(R Z4103 u100 100),(R u71 Z720 71),(R u71 Z720 71)⟩,(R u1 Z1650 1),(R (R Z2563 u52 52) u58 58),Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3828,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1025 u5 5),Z1905,(R Z2801 u120 120)⟩,⟨⟨Z421,Z3933,Z421,Z421⟩,(R (R Z1294 u25 25) u58 58),Z2161,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z590,Z4014,Z590,Z590⟩,Z1499,(R u48 Z2384 48),Z3445⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4123,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1704,Z2613,Z3652⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3862,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1074 6),Z1958,Z2819⟩,⟨⟨Z463,Z3952,Z463,Z463⟩,(R (R Z1348 u25 25) u59 59),Z2201,Z3318⟩,⟨⟨Z633,(R Z4051 u100 100),Z633,Z633⟩,(R u32 Z1538 32),Z2421,Z3515⟩,⟨⟨(R u89 (R u65 Z835 65) 89),Z4151,(R u89 (R u65 Z835 65) 89),(R u89 (R u65 Z835 65) 89)⟩,Z1748,(R (R Z2694 u100 100) u120 120),Z3708⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3884,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1126 7),(R u71 Z2003 71),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z496,Z3974,Z496,Z496⟩,Z1428,Z2276,Z3352⟩,⟨⟨(R u70 Z677 70),Z4071,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1579,(R u57 Z2490 57),Z3570⟩,⟨(R Z894 u84 84),(R Z1794 u100 100),(R Z2726 u61 61),Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3791,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R (R (R u20 Z973 20) u24 24) u28 28) u52 52),Z1880,(R u56 Z2766 56)⟩,⟨⟨Z368,Z3917,Z368,Z368⟩,(R u121 (R u89 Z1252 89) 121),(R u57 Z2083 57),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z556,Z3998,Z556,Z556⟩,(R u32 Z1483 32),Z2362,Z3424⟩,⟨⟨(R u71 Z727 71),(R Z4108 u100 100),(R u71 Z727 71),(R u71 Z727 71)⟩,(R u1 Z1659 1),Z2579,Z3619⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3832,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1034,(R u6 Z1918 6),Z2806⟩,⟨⟨Z431,Z3937,Z431,Z431⟩,(R u89 Z1298 89),(R (R Z2168 u105 105) u122 122),(R u128 Z3245 128)⟩,⟨⟨(R Z602 u5 5),(R Z4020 u100 100),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1517,(R u48 Z2388 48),Z3458⟩,⟨⟨(R u1 Z795 1),Z4129,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1715,(R (R Z2619 u52 52) u59 59),Z3658⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3868,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1089 70),(R u7 Z1968 7),Z2844⟩,⟨⟨Z471,Z3958,Z471,Z471⟩,Z1356,(R (R Z2219 u105 105) u123 123),Z3322⟩,⟨⟨(R u6 Z644 6),Z4056,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1543 32),Z2427,Z3522⟩,⟨⟨Z850,Z4156,Z850,Z850⟩,Z1754,Z2700,Z3715⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3896,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1132 u24 24),(R u48 Z2016 48),(R (R u56 (R (R Z2885 u24 24) u52 52) 56) u64 64)⟩,⟨⟨Z507,Z3978,Z507,Z507⟩,(R (R Z1450 u25 25) u61 61),(R (R Z2297 u46 46) u61 61),Z3375⟩,⟨⟨(R u7 Z688 7),Z4076,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1584 u96 96),(R u57 Z2499 57),Z3577⟩,⟨(R u20 Z902 20),Z1800,Z2742,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3773,(R u1 Z17 1),(R u1 Z17 1)⟩,Z911,(R (R Z1823 u44 44) u52 52),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 Z312 71),Z3902,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1150 71),(R u56 (R u48 Z2028 48) 56),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z522,Z3985,Z522,Z522⟩,Z1457,Z2304,Z3384⟩,⟨⟨(R u7 Z700 7),Z4083,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2511,Z3593⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3806,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1008,Z1890,Z2785⟩,⟨⟨(R u1 Z383 1),Z3922,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u121 (R u89 Z1261 89) 121),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u128 Z3198 128)⟩,⟨⟨Z575,Z4005,Z575,Z575⟩,Z1488,(R Z2376 u112 112),Z3433⟩,⟨⟨Z739,Z4114,Z739,Z739⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2589 u113 113) u122 122),Z3633⟩⟩,⟨⟨⟨Z163,Z3840,Z163,Z163⟩,Z1048,(R u70 Z1940 70),(R u56 Z2811 56)⟩,⟨⟨Z442,Z3943,Z442,Z442⟩,(R Z1321 u122 122),Z2188,(R u128 Z3291 128)⟩,⟨⟨Z619,Z4026,Z619,Z619⟩,(R Z1530 u96 96),Z2394,Z3489⟩,⟨⟨(R u1 Z811 1),Z4135,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1736,Z2639,Z3666⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3877,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1100 70),(R u7 Z1978 7),Z2850⟩,⟨⟨Z481,Z3965,Z481,Z481⟩,Z1404,Z2253,Z3331⟩,⟨⟨(R u70 Z664 70),Z4062,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1549,(R Z2433 u112 112),Z3539⟩,⟨⟨(R u20 Z860 20),Z4165,(R u20 Z860 20),(R u20 Z860 20)⟩,Z1768,Z2712,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3780,(R u65 Z23 65),(R u65 Z23 65)⟩,Z937,Z1860,(R u56 Z2756 56)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3908,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1156 71),(R u57 Z2070 57),(R u128 Z3095 128)⟩,⟨⟨Z528,(R Z3991 u100 100),Z528,Z528⟩,(R u89 Z1465 89),(R (R Z2323 u105 105) u125 125),Z3390⟩,⟨⟨(R u7 Z706 7),Z4088,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u1 Z1644 1),Z2551,Z3611⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3825,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1017,(R Z1901 u69 69),Z2796⟩,⟨⟨(R u65 Z405 65),Z3928,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R (R Z1291 u25 25) u28 28) u58 58),Z2154,Z3211⟩,⟨⟨Z579,Z4011,Z579,Z579⟩,(R u32 Z1494 32),(R Z2381 u112 112),Z3439⟩,⟨⟨(R u48 Z752 48),Z4120,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1698,Z2594,Z3644⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3859,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1056 u69 69),(R u70 Z1950 70),(R u56 Z2815 56)⟩,⟨⟨Z457,Z3949,Z457,Z457⟩,(R (R (R Z1344 u25 25) u28 28) u59 59),(R (R Z2194 u44 44) u59 59),(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128)⟩,⟨⟨(R Z628 u69 69),Z4031,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1535 32),Z2408,Z3510⟩,⟨⟨(R u89 (R u65 Z826 65) 89),Z4147,(R u89 (R u65 Z826 65) 89),(R u89 (R u65 Z826 65) 89)⟩,Z1744,(R Z2645 u123 123),Z3675⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3881,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1110,(R u71 Z1999 71),(R Z2856 u120 120)⟩,⟨⟨Z490,Z3969,Z490,Z490⟩,(R (R Z1422 u84 84) u96 96),(R (R Z2271 u100 100) u112 112),Z3339⟩,⟨⟨(R u70 Z673 70),Z4067,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1575,(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3566⟩,⟨Z880,Z1784,(R Z2722 u61 61),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3786,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z947 u84 84),(R Z1875 u5 5),Z2760⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3912,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u121 (R u89 Z1246 89) 121),(R u57 Z2078 57),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3995,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R Z1478 u125 125),(R (R Z2328 u105 105) u125 125),Z3417⟩,⟨⟨(R u71 Z721 71),(R Z4104 u100 100),(R u71 Z721 71),(R u71 Z721 71)⟩,(R u1 Z1653 1),(R (R Z2565 u52 52) u58 58),Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3829,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1027 u5 5),(R u6 Z1909 6),(R Z2802 u120 120)⟩,⟨⟨Z424,Z3934,Z424,Z424⟩,(R (R Z1295 u28 28) u58 58),(R (R Z2164 u105 105) u122 122),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z596,Z4016,Z596,Z596⟩,Z1506,(R u48 Z2385 48),Z3446⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4125,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1705,(R (R Z2615 u52 52) u59 59),Z3653⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3863,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1076 6),(R u7 Z1962 7),Z2824⟩,⟨⟨Z466,(R Z3955 u100 100),Z466,Z466⟩,(R u89 Z1349 89),Z2205,Z3319⟩,⟨⟨(R u6 Z635 6),Z4052,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1539 32),Z2422,Z3517⟩,⟨⟨Z845,Z4152,Z845,Z845⟩,Z1749,(R (R (R Z2696 u84 84) u100 100) u120 120),Z3710⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3885,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1127 7),(R u71 Z2004 71),(R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64)⟩,⟨⟨Z500,Z3975,Z500,Z500⟩,Z1430,Z2287,Z3353⟩,⟨⟨(R u70 Z679 70),Z4072,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1581 u96 96),(R u57 Z2493 57),Z3572⟩,⟨(R Z895 u84 84),(R Z1795 u100 100),Z2729,Z3757⟩⟩⟩,⟨⟨⟨⟨Z35,Z3792,Z35,Z35⟩,(R (R (R u20 Z975 20) u28 28) u52 52),Z1883,(R u56 Z2767 56)⟩,⟨⟨(R u1 Z370 1),Z3918,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 (R u89 Z1255 89) 121),Z2086,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z557,Z4001,Z557,Z557⟩,(R u32 Z1484 32),Z2363,Z3425⟩,⟨⟨(R u71 Z729 71),(R Z4110 u100 100),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1661,Z2580,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3833,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1037,(R u6 Z1921 6),(R u56 Z2807 56)⟩,⟨⟨Z433,Z3938,Z433,Z433⟩,(R u89 Z1300 89),Z2170,(R u128 Z3246 128)⟩,⟨⟨Z609,Z4021,Z609,Z609⟩,Z1525,(R u48 Z2389 48),Z3477⟩,⟨⟨(R u1 Z798 1),Z4130,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1716,(R Z2620 u59 59),Z3660⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3873,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1091 70),(R u7 Z1971 7),Z2845⟩,⟨⟨Z472,Z3959,Z472,Z472⟩,(R u89 Z1360 89),(R (R Z2220 u105 105) u123 123),Z3323⟩,⟨⟨(R u6 Z647 6),Z4057,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1544 32),(R Z2429 u112 112),Z3524⟩,⟨⟨Z852,Z4157,Z852,Z852⟩,Z1757,Z2701,Z3716⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3897,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1142 71),(R u56 (R u48 Z2019 48) 56),(R u57 Z2926 57)⟩,⟨⟨Z510,Z3979,Z510,Z510⟩,(R (R Z1451 u25 25) u61 61),(R (R Z2299 u46 46) u61 61),Z3376⟩,⟨⟨(R u7 Z691 7),(R Z4078 u100 100),(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1585 u96 96),(R u57 Z2502 57),Z3578⟩,⟨(R u20 Z903 20),Z1803,(R (R Z2747 u113 113) u125 125),Z3761⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2209013 ok2209013)
