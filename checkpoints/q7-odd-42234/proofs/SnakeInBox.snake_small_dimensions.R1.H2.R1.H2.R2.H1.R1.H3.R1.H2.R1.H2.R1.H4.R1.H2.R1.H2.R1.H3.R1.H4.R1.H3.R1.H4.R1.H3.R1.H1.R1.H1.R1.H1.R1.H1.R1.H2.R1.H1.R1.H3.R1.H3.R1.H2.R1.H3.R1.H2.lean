import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s2447587 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3309887) (lf 548883) (lf 548883)) (lf 100617059377319) (lf 9371806279240076607646) (lf 127558517031076)) (node (node (lf 139273) (lf 3424633) (lf 139273) (lf 139273)) (lf 7449600047) (lf 109964519030918) (lf 8523735119)) (node (node (lf 819742003801809030) (lf 12482723847) (lf 819742003801809030) (lf 819742003801809030)) (lf 34638441930791) (lf 14966989007) (lf 25502392428)) (node (node (lf 2214846487) (lf 119858847760436) (lf 2214846487) (lf 2214846487)) (lf 105016045559963) (lf 136354006106264) (lf 3211535))) (node (node (node (lf 303109) (lf 3457357) (lf 303109) (lf 303109)) (lf 8560081976655523119240) (lf 855787295642878112) (lf 15638012073)) (node (node (lf 3422773267) (lf 3441023) (lf 3422773267) (lf 3422773267)) (lf 11879702697) (lf 8560262138234951729288) (lf 16040927409)) (node (node (lf 119307817394325) (lf 10201735192) (lf 119307817394325) (lf 119307817394325)) (lf 135801968320663) (lf 14027432137) (lf 25636626494)) (node (node (lf 1318945) (lf 128655343566906) (lf 1318945) (lf 1318945)) (lf 68723570860085) (lf 990912328639266970) (lf 3490073))) (node (node (node (lf 40134926082057) (lf 3359067) (lf 40134926082057) (lf 40134926082057)) (lf 129205167038635) (lf 14161584323) (lf 129207851638955)) (node (node (lf 46732801187861) (lf 12080021509) (lf 46732801187861) (lf 46732801187861)) (lf 3959840787) (lf 129206509461699) (lf 811091)) (node (node (lf 102815008792731) (lf 15704662122) (lf 102815008792731) (lf 102815008792731)) (lf 66524279119897) (lf 981901281160872082) (lf 141304359002361)) (node (node (lf 11476983971) (lf 136354072559706) (lf 11476983971) (lf 11476983971)) (lf 12685058205) (lf 139652943790286) (lf 3227943))) (node (node (node (lf 1679517) (lf 3391851) (lf 1679517) (lf 1679517)) (lf 12684992683) (lf 13758931139) (lf 15906726061)) (node (node (lf 7822230220957683957892) (lf 16912449541) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 33538930286613) (lf 15906480331) (lf 3080313)) (node (node (lf 2214830101) (lf 138548666662936) (lf 2214830101) (lf 2214830101)) (lf 136901614280873) (lf 990909030104334484) (lf 3326211)) (node (lf 99517413531813) (lf 12819325111) (lf 1925347) (lf 3473717)))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 1335429) (lf 1335429)) (lf 819750800968704134) (lf 17248542909) (lf 6644359207)) (node (node (lf 1187977) (lf 3187075) (lf 1187977) (lf 1187977)) (lf 16040468655) (lf 44535120453701) (lf 16040943823)) (node (node (lf 18143619768329) (lf 14228185172) (lf 18143619768329) (lf 18143619768329)) (lf 30239992635415) (lf 16040714443) (lf 208915598770236)) (node (node (lf 4228112407) (lf 139650057355316) (lf 4228112407) (lf 4228112407)) (lf 105015911276715) (lf 190221619118106) (lf 3326223))) (node (node (node (lf 1351813) (lf 3375445) (lf 1351813) (lf 1351813)) (lf 1400875) (lf 1153025970560958624) (lf 136904835670185)) (node (node (lf 10403111059) (lf 57349) (lf 10403111059) (lf 10403111059)) (lf 11879686313) (lf 58829979623499) (lf 15906709681)) (node (node (lf 7969714099905612644488) (lf 12080783412) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9076626847213796245654) (lf 6107603027) (lf 141304358887647)) (node (node (lf 10805829789) (lf 116561655005256) (lf 10805829789) (lf 10805829789)) (lf 68723570810909) (lf 121510733455517) (lf 3178785))) (node (node (node (lf 6198790635083801870468) (lf 3318163) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129205167022243) (lf 8338874188302428700867) (lf 1062978719843958954)) (node (node (lf 86321931657363) (lf 12482723845) (lf 86321931657363) (lf 86321931657363)) (lf 12148170899) (lf 1053955576194228418) (lf 2023651)) (node (node (lf 120409073885339) (lf 16912621692) (lf 120409073885339) (lf 120409073885339)) (lf 101717107974297) (lf 1531270608053633044) (lf 17249067257)) (node (node (lf 15235113123) (lf 138554169589866) (lf 15235113123) (lf 15235113123)) (lf 139100905971885) (lf 2883664) (lf 3457321))) (node (node (node (lf 9961593105864873607174) (lf 3244399) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12684992677) (lf 14295834821) (lf 1941709)) (node (node (lf 30238650343447) (lf 139271) (lf 30238650343447) (lf 30238650343447)) (lf 11363464594523139899412) (lf 14832738501) (lf 25233924152)) (node (node (lf 10537361557) (lf 102265856147496) (lf 10537361557) (lf 10537361557)) (lf 16711622809) (lf 22951903254) (lf 3482023)) (node (lf 6641602578041397330052) (lf 12819292335) (lf 15772442787) (lf 3408183)))) (node (node (node (node (lf 1597575) (lf 3424585) (lf 1597575) (lf 1597575)) (lf 10920688686960707141640) (lf 12819243169) (lf 196819158614054)) (node (node (lf 1204243) (lf 3416479) (lf 1204243) (lf 1204243)) (lf 12819226791) (lf 1477224663142137864) (lf 140203773485263)) (node (node (lf 10330428900450345598984) (lf 15704580202) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11437233557518980268054) (lf 8781650092566125297862) (lf 140754468831452)) (node (node (lf 14966595743) (lf 119858981978166) (lf 14966595743) (lf 14966595743)) (lf 855787295844221098) (lf 122610379350219) (lf 3326229))) (node (node (node (lf 188423) (lf 3490133) (lf 188423) (lf 188423)) (lf 58827831894059) (lf 5033730115) (lf 61030076801099)) (node (node (lf 7748434236364146507923) (lf 139269) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691421747) (lf 12175328513094859710530) (lf 17248886961)) (node (node (lf 7969822190145161560200) (lf 12483436602) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339772813353) (lf 680003) (lf 140204310388927)) (node (node (lf 1335331) (lf 138551887888456) (lf 1335331) (lf 1335331)) (lf 12685107357) (lf 139103053717661) (lf 3359011))) (node (node (node (lf 9887797121271134814212) (lf 3490145) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1053944579064422562) (lf 46734412128323) (lf 68726792478765)) (node (node (lf 117108525670547) (lf 14227767301) (lf 117108525670547) (lf 117108525670547)) (lf 12550824099) (lf 7315497035) (lf 1859763)) (node (node (lf 120409073868947) (lf 98966247473176) (lf 120409073868947) (lf 120409073868947)) (lf 16711622839) (lf 121510330785989) (lf 2105597)) (node (node (lf 29140078338083) (lf 139654889193596) (lf 29140078338083) (lf 29140078338083)) (lf 34638576148527) (lf 23622975520) (lf 3195179))) (node (node (node (lf 1302663) (lf 3391859) (lf 1302663) (lf 1302663)) (lf 1433647) (lf 4899528771) (lf 16980484301)) (node (node (lf 3691241495) (lf 10200743943) (lf 3691241495) (lf 3691241495)) (lf 103916265447573) (lf 1695823) (lf 136905775325369)) (node (node (lf 12684894365) (lf 128654135607336) (lf 12684894365) (lf 12684894365)) (lf 34638710399003) (lf 136903762026697) (lf 3178761)) (node (lf 3154452519) (lf 17114325151) (lf 15906660549) (lf 3522871)))) (node (node (node (node (lf 873787397950718084) (lf 3162443) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318121824421) (lf 17248526521) (lf 1908937)) (node (node (lf 5570207763) (lf 3539325) (lf 5570207763) (lf 5570207763)) (lf 1450033) (lf 128107132035269) (lf 17248936173)) (node (node (lf 88520954929289) (lf 16912539772) (lf 88520954929289) (lf 88520954929289)) (lf 135802102669463) (lf 12396576851988690042896) (lf 1153060608667254972)) (node (node (lf 12819095703) (lf 139650191573046) (lf 12819095703) (lf 12819095703)) (lf 855786745484361882) (lf 122610245001371) (lf 3277079))) (node (node (node (lf 1237127) (lf 3424599) (lf 1237127) (lf 1237127)) (lf 102816082665643) (lf 6644359235) (lf 131407546245323)) (node (node (lf 46732801122323) (lf 10200743941) (lf 46732801122323) (lf 46732801122323)) (lf 3959873587) (lf 120410282221763) (lf 1071986469257216176)) (node (node (lf 50031738707987) (lf 14228267092) (lf 50031738707987) (lf 50031738707987)) (lf 66524279136297) (lf 14295916739) (lf 1153061708850118846)) (node (node (lf 11208532131) (lf 136353669906516) (lf 11208532131) (lf 11208532131)) (lf 139100906021045) (lf 1135028616763637916) (lf 3178789))) (node (node (node (lf 1286277) (lf 3424615) (lf 1286277) (lf 1286277)) (lf 4094009381) (lf 112713432342723) (lf 15906726093)) (node (node (lf 117110136316053) (lf 15704342533) (lf 117110136316053) (lf 117110136316053)) (lf 33538930286643) (lf 12249124497688531386436) (lf 16712130743)) (node (node (lf 1286173) (lf 116558433779736) (lf 1286173) (lf 1286173)) (lf 12416622761) (lf 121510330671253) (lf 3195139)) (node (lf 99517145063587) (lf 69823216705567) (lf 811075) (lf 3309873))) (node (node (node (lf 1695903) (lf 3539315) (lf 1695903) (lf 1695903)) (lf 3154468903) (lf 598087) (lf 7449960527)) (node (node (lf 100615985504407) (lf 12080021511) (lf 100615985504407) (lf 100615985504407)) (lf 828761849185206420) (lf 7449731147) (lf 1153058410315055288)) (node (node (lf 14832607389) (lf 100067638165556) (lf 14832607389) (lf 14832607389)) (lf 11584834534455804051482) (lf 136354006204616) (lf 3260685)) (node (lf 3691372583) (lf 140200551866543) (lf 15637979301) (lf 3522875))))) (node (node (node (node (node (lf 548899) (lf 3350935) (lf 548899) (lf 548899)) (lf 100617059360931) (lf 12819341497) (lf 129757540286628)) (node (node (lf 270353) (lf 3449251) (lf 270353) (lf 270353)) (lf 11879702699) (lf 113263121064070) (lf 8523735087)) (node (node (lf 819742003734659206) (lf 12483354682) (lf 819742003734659206) (lf 819742003734659206)) (lf 34638441930775) (lf 16040730831) (lf 208915598770236)) (node (node (lf 4228128799) (lf 128654940913716) (lf 4228128799) (lf 4228128799)) (lf 103916399648939) (lf 1794139) (lf 3244303))) (node (node (node (lf 565253) (lf 3178833) (lf 565253) (lf 565253)) (lf 8560118005452542083208) (lf 1153025970829459632) (lf 16712016073)) (node (node (lf 10134659219) (lf 3473791) (lf 10134659219) (lf 10134659219)) (lf 11879702697) (lf 8560262142083443769480) (lf 17248936145)) (node (node (lf 119309428007061) (lf 11274616849) (lf 119309428007061) (lf 119309428007061)) (lf 7010591510958326464662) (lf 941365585509941392) (lf 141304358953199)) (node (node (lf 2214846489) (lf 136351925076026) (lf 2214846489) (lf 2214846489)) (lf 68723570860077) (lf 999919527894007962) (lf 3162395))) (node (node (node (lf 79791760533807327459983364) (lf 3391835) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 102816082649251) (lf 15235326147) (lf 1071986469458690250)) (node (node (lf 83417800140907063963435012) (lf 12080685108) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12282405043) (lf 129207314800843) (lf 811059)) (node (node (lf 120407194837147) (lf 16643981329) (lf 120407194837147) (lf 120407194837147)) (lf 66524279021593) (lf 1744981) (lf 17249067261)) (node (node (lf 12013854883) (lf 138553095848026) (lf 12013854883) (lf 12013854883)) (lf 16980091061) (lf 122610177917086) (lf 3375401))) (node (node (node (lf 1679533) (lf 3457387) (lf 1679533) (lf 1679533)) (lf 15906218155) (lf 14295802051) (lf 139104127639757)) (node (node (lf 7822230220957885309060) (lf 16912523388) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11363464596172608782372) (lf 14027432133) (lf 25233924152)) (node (node (lf 4093911069) (lf 139648178307096) (lf 4093911069) (lf 4093911069)) (lf 136901614280857) (lf 990910679573102740) (lf 3350935)) (node (lf 11611218085) (lf 12819325103) (lf 1859779) (lf 3506485)))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 1597573) (lf 1597573)) (lf 819750800901554310) (lf 12819308721) (lf 7449665575)) (node (node (lf 1319057) (lf 3219847) (lf 1319057) (lf 1319057)) (lf 11745452199) (lf 1477224663142154308) (lf 16040943791)) (node (node (lf 31338296188951) (lf 14630469639) (lf 31338296188951) (lf 31338296188951)) (lf 34638307581975) (lf 14966972615) (lf 208915598770236)) (node (node (lf 10805829787) (lf 102266795671606) (lf 10805829787) (lf 10805829787)) (lf 105015911276699) (lf 1558295504352788506) (lf 3178773))) (node (node (node (lf 1613957) (lf 3391829) (lf 1613957) (lf 1613957)) (lf 58826892337187) (lf 1153024871049330848) (lf 1925227)) (node (node (lf 12013723795) (lf 1105925) (lf 12013723795) (lf 12013723795)) (lf 1450157) (lf 58829979639883) (lf 17248919729)) (node (node (lf 7969822190145161576596) (lf 12214255633) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 9076653869361651826838) (lf 5704933443) (lf 141304358887615)) (node (node (lf 10805829785) (lf 119860189937736) (lf 10805829785) (lf 10805829785)) (lf 11658617006051033448476) (lf 139103053766861) (lf 3211553))) (node (node (node (lf 7379382255801213173892) (lf 3375457) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 837765199746654370) (lf 1613893) (lf 1071985919098699946)) (node (node (lf 99516071190675) (lf 12483338298) (lf 99516071190675) (lf 99516071190675)) (lf 12550856883) (lf 1679437) (lf 2023635)) (node (node (lf 102815008776339) (lf 17046683665) (lf 102815008776339) (lf 102815008776339)) (lf 136901614297269) (lf 186922681532436) (lf 2105599)) (node (node (lf 8338730055520019054755) (lf 139653681234026) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100905971869) (lf 23622975520) (lf 3506473))) (node (node (node (lf 1302673) (lf 3285391) (lf 1302673) (lf 1302673)) (lf 15906218149) (lf 14295867589) (lf 1941677)) (node (node (lf 2080579607) (lf 1187847) (lf 2080579607) (lf 2080579607)) (lf 103915996995749) (lf 15906480325) (lf 141303956299993)) (node (node (lf 12684861595) (lf 109962437656616) (lf 12684861595) (lf 12684861595)) (lf 136901614182553) (lf 188021991850006) (lf 3514795)) (node (lf 1368103) (lf 12819292319) (lf 15906709731) (lf 3424567)))) (node (node (node (node (lf 1335443) (lf 3457353) (lf 1335443) (lf 1335443)) (lf 10920724715757726105608) (lf 17248542897) (lf 196819963920422)) (node (node (lf 1543675923) (lf 3441021) (lf 1543675923) (lf 1543675923)) (lf 16040452263) (lf 128106595147973) (lf 140203773485231)) (node (node (lf 10330428900450345582600) (lf 16643981319) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 11437260579666835849238) (lf 1712209) (lf 140754468831420)) (node (node (lf 10671579287) (lf 128655075131446) (lf 10671579287) (lf 10671579287)) (lf 855787295844221082) (lf 122610379350171) (lf 3162391))) (node (node (node (lf 319495) (lf 3539285) (lf 319495) (lf 319495)) (lf 58827831861283) (lf 5570601027) (lf 13355938164705535475786)) (node (node (lf 1220629) (lf 1187845) (lf 1220629) (lf 1220629)) (lf 3959857203) (lf 113813212455107) (lf 15638077617)) (node (node (lf 1269787) (lf 13422362641) (lf 1269787) (lf 1269787)) (lf 31339772813337) (lf 679955) (lf 140204310257855)) (node (node (lf 6644080675) (lf 139651399532616) (lf 6644080675) (lf 6644080675)) (lf 16980091067) (lf 1135028616763703500) (lf 3391779))) (node (node (node (lf 1286289) (lf 3514795) (lf 1286289) (lf 1286289)) (lf 1417261) (lf 46734412161093) (lf 1639370194860736556)) (node (node (lf 117110136283283) (lf 14228168788) (lf 117110136283283) (lf 117110136283283)) (lf 12550824083) (lf 5436448837) (lf 1728691)) (node (node (lf 837756402579759250) (lf 100065759117336) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107875993) (lf 121510599237829) (lf 2105593)) (node (lf 29140078370853) (lf 34638576148511) (lf 23622975520) (lf 3309867))) (node (node (node (lf 1433735) (lf 3424627) (lf 1433735) (lf 1433735)) (lf 3288719399) (lf 4899528771) (lf 16980484269)) (node (node (lf 84022336846697872777953286) (lf 10201653272) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103915996881045) (lf 5436465227) (lf 136904835801273)) (node (node (lf 14832378013) (lf 136350717116456) (lf 14832378013) (lf 14832378013)) (lf 33539064487963) (lf 119311307448473) (lf 3178765)) (node (lf 3691323431) (lf 105015911309487) (lf 15235326117) (lf 3359035)))) (node (node (node (node (lf 1089541) (lf 3195211) (lf 1089541) (lf 1089541)) (lf 92919941079177) (lf 17248526513) (lf 1908905)) (node (node (lf 1812127763) (lf 3359103) (lf 1812127763) (lf 1812127763)) (lf 1369121227842879504) (lf 8560262142083443769540) (lf 16040960177)) (node (node (lf 119309428007063) (lf 17046683655) (lf 119309428007063) (lf 119309428007063)) (lf 105015642742935) (lf 114912858317001) (lf 2089087)) (node (node (lf 14966579351) (lf 109963645616186) (lf 14966579351) (lf 14966579351)) (lf 1548349) (lf 999920078253867210) (lf 3293463))) (node (node (node (lf 1368199) (lf 3473751) (lf 1368199) (lf 1368199)) (lf 129204361732267) (lf 6644392003) (lf 131407546245291)) (node (node (lf 29139004497941) (lf 10201636888) (lf 29139004497941) (lf 29139004497941)) (lf 3691405347) (lf 129206375243971) (lf 1153052362329948336)) (node (node (lf 10404224882845128286226) (lf 14630469649) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524279136281) (lf 14295916691) (lf 1153061708849987774)) (node (node (lf 11476967587) (lf 138552693194836) (lf 11476967587) (lf 11476967587)) (lf 139100906021037) (lf 1135028616360984732) (lf 3227941))) (node (node (node (lf 1417349) (lf 3457383) (lf 1417349) (lf 1417349)) (lf 7315365933) (lf 117111478853827) (lf 15906726061)) (node (node (lf 117110136348821) (lf 15704563818) (lf 117110136348821) (lf 117110136348821)) (lf 31339638579221) (lf 14027432139) (lf 17114783927)) (node (node (lf 2214830107) (lf 119856968712216) (lf 2214830107) (lf 2214830107)) (lf 12416622745) (lf 990910679573217476) (lf 3219847)) (node (lf 11342749859) (lf 69823216672815) (lf 811043) (lf 3375413))) (node (node (node (lf 1695919) (lf 3252619) (lf 1695919) (lf 1695919)) (lf 4228243499) (lf 581699) (lf 7449960495)) (node (node (lf 100615985488019) (lf 12080701492) (lf 100615985488019) (lf 100615985488019)) (lf 846776247694688404) (lf 7449731143) (lf 1121531562716496056)) (node (node (lf 8117414157133615939732) (lf 102266661453876) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11584825526706189451290) (lf 119311240331416) (lf 3293453)) (node (lf 88858040197222780681601030) (lf 140200551866527) (lf 15906414757) (lf 3178813))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3547567) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 783718705347707014) (lf 12819341489) (lf 129757942939812)) (node (node (lf 401425) (lf 3473785) (lf 401425) (lf 401425)) (lf 11879702695) (lf 113263053914246) (lf 13503584176538449985582)) (node (node (lf 1253401) (lf 13422878792) (lf 1253401) (lf 1253401)) (lf 31339772698647) (lf 13893198023) (lf 25502392380)) (node (node (lf 2080595991) (lf 136351522422836) (lf 2080595991) (lf 2080595991)) (lf 103916399648923) (lf 190221619183690) (lf 3260687))) (node (node (node (lf 1122437) (lf 3211601) (lf 1122437) (lf 1122437)) (lf 8560118009301034123400) (lf 1153025970829459616) (lf 16712016041)) (node (node (lf 10403094675) (lf 3506559) (lf 10403094675) (lf 10403094675)) (lf 1450159) (lf 8560262142083443753096) (lf 16040730801)) (node (node (lf 119309428072601) (lf 11275477032) (lf 119309428072601) (lf 119309428072601)) (lf 9076653869361651925158) (lf 1728595) (lf 141304358953183)) (node (node (lf 2214830105) (lf 138550948364346) (lf 2214830105) (lf 2214830105)) (lf 68723570860061) (lf 121510733455565) (lf 3195163))) (node (node (node (lf 79791760605864921497911300) (lf 3440987) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 129204361715875) (lf 14161600707) (lf 1071986469458690218)) (node (node (lf 83418980732527781374738436) (lf 12214255621) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12550840499) (lf 129207314768067) (lf 679987)) (node (node (lf 102814874558611) (lf 16644186232) (lf 102814874558611) (lf 102814874558611)) (lf 12416639157) (lf 186922681647172) (lf 17249067261)) (node (node (lf 15235080355) (lf 139652607492186) (lf 15235080355) (lf 15235080355)) (lf 16980091053) (lf 139652943790238) (lf 3408169))) (node (node (node (lf 918828892453732484) (lf 3309933) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879686309) (lf 117111747322053) (lf 139104127639725)) (node (node (lf 1237015) (lf 17046683653) (lf 1237015) (lf 1237015)) (lf 11363464596172608782356) (lf 14832771277) (lf 25233924152)) (node (node (lf 4093878293) (lf 98967321215016) (lf 4093878293) (lf 4093878293)) (lf 12416524441) (lf 5570617367) (lf 3416479)) (node (lf 12148088997) (lf 12819325087) (lf 1859747) (lf 3522869)))) (node (node (node (node (lf 1204359) (lf 3375433) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 12819308705) (lf 196819964149830)) (node (node (lf 1450129) (lf 3375485) (lf 1450129) (lf 1450129)) (lf 12819226795) (lf 1477220814650114056) (lf 17114718415)) (node (node (lf 10330428900450345598996) (lf 14630838362) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11437260579666835947558) (lf 16040714439) (lf 141304224653533)) (node (node (lf 10805829783) (lf 109963377180726) (lf 10805829783) (lf 10805829783)) (lf 105015911211163) (lf 1558295504352788506) (lf 3227925))) (node (node (node (lf 1105927) (lf 3424597) (lf 1105927) (lf 1105927)) (lf 58827831877675) (lf 1597507) (lf 61030211084363)) (node (node (lf 14161207443) (lf 1089543) (lf 14161207443) (lf 14161207443)) (lf 1450153) (lf 58829979607107) (lf 15906513073)) (node (node (lf 7969822186296669536392) (lf 12215001142) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 9076653868811560468630) (lf 5704933395) (lf 141304358756543)) (node (node (lf 10805813401) (lf 128656283091016) (lf 10805813401) (lf 10805813401)) (lf 12685107381) (lf 139103053766813) (lf 3277089))) (node (node (node (lf 7379454313395251101828) (lf 3408225) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1053937981860438178) (lf 42336097181763) (lf 1941613)) (node (node (lf 117108257235091) (lf 13422362629) (lf 117108257235091) (lf 117108257235091)) (lf 12282388643) (lf 5436448843) (lf 2023603)) (node (node (lf 120407194820755) (lf 17046839422) (lf 120407194820755) (lf 120407194820755)) (lf 12416639145) (lf 121510599237843) (lf 17249050873)) (node (node (lf 1351717) (lf 138555109113976) (lf 1351717) (lf 1351717)) (lf 9298010295745849426076) (lf 2883616) (lf 3522857))) (node (node (node (lf 1433745) (lf 3482023) (lf 1433745) (lf 1433745)) (lf 15906349229) (lf 7822338331541218279556) (lf 16980484301)) (node (node (lf 3691192343) (lf 1105937) (lf 3691192343) (lf 3691192343)) (lf 103915996995733) (lf 15906611405) (lf 136905775456473)) (node (node (lf 14832345243) (lf 116559507521576) (lf 14832345243) (lf 14832345243)) (lf 9150418326558640242840) (lf 22951804950) (lf 3547567)) (node (lf 30239321546787) (lf 17114325175) (lf 15638225093) (lf 3473719)))) (node (node (node (node (lf 1597587) (lf 3490121) (lf 1597587) (lf 1597587)) (lf 10920724719606218145800) (lf 17248542881) (lf 1612349146315407398)) (node (node (lf 1812111379) (lf 3473789) (lf 1812111379) (lf 1812111379)) (lf 16040583343) (lf 119310502125705) (lf 1144045712696787118)) (node (node (lf 88520954929301) (lf 16644104312) (lf 88520954929301) (lf 88520954929301)) (lf 11437260579116744491030) (lf 5436465225) (lf 140754468700348)) (node (node (lf 12819095707) (lf 136351656640566) (lf 12819095707) (lf 12819095707)) (lf 855787295844155546) (lf 121510733439179) (lf 3211543))) (node (node (node (lf 581639) (lf 3359063) (lf 581639) (lf 581639)) (lf 10994520702001000833058) (lf 6644342851) (lf 13355938164705535475754)) (node (node (lf 29138736029715) (lf 1089553) (lf 29138736029715) (lf 29138736029715)) (lf 3557187619) (lf 120410416455883) (lf 1153052362330144976)) (node (node (lf 50031738724379) (lf 13422960712) (lf 50031738724379) (lf 50031738724379)) (lf 66524279136309) (lf 6107586627) (lf 140203773386943)) (node (node (lf 2886000675) (lf 119860995244116) (lf 2886000675) (lf 2886000675)) (lf 103916399665325) (lf 995415378645057692) (lf 3457315))) (node (node (node (lf 1417361) (lf 3359079) (lf 1417361) (lf 1417361)) (lf 4094009387) (lf 11953832472922519257092) (lf 1941739)) (node (node (lf 99516339658901) (lf 14630469637) (lf 99516339658901) (lf 99516339658901)) (lf 6863008549520194945170) (lf 7315529805) (lf 135255098540210)) (node (node (lf 981871590655615122) (lf 102264782405656) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614297257) (lf 121510599237781) (lf 3162371)) (node (lf 10773132750418740527108) (lf 69823216705591) (lf 1859683) (lf 3178801))) (node (node (node (lf 1695879) (lf 3473779) (lf 1695879) (lf 1695879)) (lf 4228259887) (lf 5302198343) (lf 1957999)) (node (node (lf 87421443301523) (lf 11274616839) (lf 87421443301523) (lf 87421443301523)) (lf 846777897163571364) (lf 5436465223) (lf 1153058410315186392)) (node (node (lf 12684861589) (lf 138549740404776) (lf 12684861589) (lf 12684861589)) (lf 34638576115755) (lf 136903762026649) (lf 3195149)) (node (lf 3154436131) (lf 105015911309471) (lf 15906709701) (lf 3391803)))) (node (node (node (node (lf 73733) (lf 3260747) (lf 73733) (lf 73733)) (lf 6789194545579406164104) (lf 17248526497) (lf 16712016073)) (node (node (lf 3422740499) (lf 3383707) (lf 3422740499) (lf 3422740499)) (lf 11879702701) (lf 7969930299079227113608) (lf 17248936169)) (node (node (lf 88520954912905) (lf 17046757502) (lf 88520954912905) (lf 88520954912905)) (lf 135802505322663) (lf 14027448525) (lf 25636626542)) (node (node (lf 14966841503) (lf 116560715481146) (lf 14966841503) (lf 14966841503)) (lf 33539064504365) (lf 999920078253867162) (lf 3375385))) (node (node (node (lf 1630343) (lf 3490135) (lf 1630343) (lf 1630343)) (lf 102815948431523) (lf 13356277955) (lf 131407411962027)) (node (node (lf 46731190542357) (lf 11274616837) (lf 46731190542357) (lf 46731190542357)) (lf 3691405331) (lf 129207314784459) (lf 1153052362061512880)) (node (node (lf 10404368998033204142098) (lf 14630920282) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339638497305) (lf 14698569923) (lf 1153061708313116862)) (node (node (lf 12013838499) (lf 139652204838996) (lf 12013838499) (lf 12013838499)) (lf 139100906021021) (lf 140202699612367) (lf 3309861))) (node (node (node (lf 1679493) (lf 3506535) (lf 1679493) (lf 1679493)) (lf 11879686315) (lf 13490495683) (lf 16980484331)) (node (node (lf 6641530511650192507012) (lf 16643981317) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 33538661834789) (lf 13758980293) (lf 139654621749430)) (node (node (lf 1946378261) (lf 128653061865496) (lf 1946378261) (lf 1946378261)) (lf 16711622837) (lf 990910679573217428) (lf 3227907)) (node (lf 11611185315) (lf 69823216672799) (lf 7181459523) (lf 3391797))) (node (node (node (lf 927837191354318982) (lf 3375481) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228243495) (lf 647239) (lf 69826438324303)) (node (node (lf 711652314142883974) (lf 12214255623) (lf 711652314142883974) (lf 711652314142883974)) (lf 846777897163456660) (lf 14027448523) (lf 1153058409375531192)) (node (node (lf 1302559) (lf 109963242962996) (lf 1302559) (lf 1302559)) (lf 11584834533905444192282) (lf 136354006204568) (lf 3326221)) (node (lf 96218610196643) (lf 140200551833775) (lf 129757943185604) (lf 3277117))))) (node (node (node (node (node (lf 1204357) (lf 3178821) (lf 1204357) (lf 1204357)) (lf 819747502366670982) (lf 12819341473) (lf 7449894983)) (node (node (lf 663569) (lf 3506553) (lf 663569) (lf 663569)) (lf 12819243183) (lf 1646665) (lf 17114718443)) (node (node (lf 18143619768341) (lf 14227767303) (lf 18143619768341) (lf 18143619768341)) (lf 34638307680279) (lf 14966972619) (lf 208915598770236)) (node (node (lf 4228112411) (lf 138550545711156) (lf 4228112411) (lf 4228112411)) (lf 103916399583387) (lf 190221619183642) (lf 3293455))) (node (node (node (lf 1220741) (lf 3342673) (lf 1220741) (lf 1220741)) (lf 8560118009301034107016) (lf 1153025970829394080) (lf 15638012073)) (node (node (lf 12013707411) (lf 3539327) (lf 12013707411) (lf 12013707411)) (lf 11879686313) (lf 1663051) (lf 17248919785)) (node (node (lf 6789122479188201341064) (lf 12080021521) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9076653869361651925142) (lf 696403) (lf 141304358953151)) (node (node (lf 10625473221738958618640) (lf 139650460008506) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 68723570810925) (lf 139103053766869) (lf 3277083))) (node (node (node (lf 110512261243017) (lf 3490139) (lf 110512261243017) (lf 110512261243017)) (lf 129205167055019) (lf 15235342531) (lf 1071986469458493610)) (node (node (lf 83418980840616371454885892) (lf 12214902838) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12148170915) (lf 981897982156300482) (lf 203416228479026)) (node (node (lf 120407060603027) (lf 16912449553) (lf 120407060603027) (lf 120407060603027)) (lf 101717107974313) (lf 186922681647124) (lf 17249067257)) (node (node (lf 12013887651) (lf 136355146301546) (lf 12013887651) (lf 12013887651)) (lf 16980091037) (lf 139652943691934) (lf 3424553))) (node (node (node (lf 385055) (lf 3342701) (lf 385055) (lf 385055)) (lf 12685025453) (lf 13758963909) (lf 2072813)) (node (node (lf 1677910035) (lf 17046741118) (lf 1677910035) (lf 1677910035)) (lf 11363446580124630417428) (lf 15906513101) (lf 25233924152)) (node (node (lf 10805813403) (lf 100066832859176) (lf 10805813403) (lf 10805813403)) (lf 16711622825) (lf 22951903302) (lf 3449251)) (node (lf 12148121765) (lf 17114325179) (lf 15772442819) (lf 3359031)))) (node (node (node (node (lf 1335431) (lf 3408201) (lf 1335431) (lf 1335431)) (lf 10920724719606218145828) (lf 17248542905) (lf 196819964149798)) (node (node (lf 1712273) (lf 3391869) (lf 1712273) (lf 1712273)) (lf 16040452267) (lf 1477224663142154248) (lf 17114718383)) (node (node (lf 10330428896601853558792) (lf 15704342535) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11437260579666835947542) (lf 16040845519) (lf 141304224522429)) (node (node (lf 12819112095) (lf 116560447045686) (lf 12819112095) (lf 12819112095)) (lf 102816351084699) (lf 122610379350227) (lf 3277077))) (node (node (node (lf 73735) (lf 3473749) (lf 73735) (lf 73735)) (lf 58827026554915) (lf 4765294659) (lf 59930565173323)) (node (node (lf 12013756563) (lf 1106053) (lf 12013756563) (lf 12013756563)) (lf 1466419) (lf 12175256455500821782594) (lf 17248886993)) (node (node (lf 7969822190145161576584) (lf 12482723857) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1515577) (lf 745555) (lf 140204310388959)) (node (node (lf 725166411895472272) (lf 136352864600136) (lf 725166411895472272) (lf 725166411895472272)) (lf 12685107373) (lf 139103053717709) (lf 3293473))) (node (node (node (lf 630813) (lf 3440993) (lf 630813) (lf 630813)) (lf 1053944579064430763) (lf 46734143692867) (lf 68726792478797)) (node (node (lf 99516339626131) (lf 13422862408) (lf 99516339626131) (lf 99516339626131)) (lf 12282388627) (lf 5167996997) (lf 1859795)) (node (node (lf 120409073901723) (lf 92369177608216) (lf 120409073901723) (lf 120409073901723)) (lf 12416639129) (lf 119311307530437) (lf 17249050873)) (node (node (lf 29139809902627) (lf 139654620758136) (lf 29139809902627) (lf 29139809902627)) (lf 1564735) (lf 23622975520) (lf 3162411))) (node (node (node (lf 1695889) (lf 3359091) (lf 1695889) (lf 1695889)) (lf 8707709976289488486564) (lf 1630279) (lf 16980484269)) (node (node (lf 3691175955) (lf 1187975) (lf 3691175955) (lf 3691175955)) (lf 103916265447589) (lf 8707854109071898132676) (lf 136905775456441)) (node (node (lf 10805813397) (lf 119858042454056) (lf 10805813397) (lf 10805813397)) (lf 1531963) (lf 188021991850006) (lf 3383707)) (node (lf 2751782947) (lf 17114325167) (lf 15638225061) (lf 3506487)))) (node (node (node (node (lf 1597603) (lf 3539273) (lf 1597603) (lf 1597603)) (lf 10920724719606218129416) (lf 12685090993) (lf 2040041)) (node (node (lf 3422724115) (lf 3506557) (lf 3422724115) (lf 3422724115)) (lf 8781505959783715651750) (lf 119311039013061) (lf 16040960233)) (node (node (lf 119307280507029) (lf 16912449543) (lf 119307280507029) (lf 119307280507029)) (lf 135802505339063) (lf 5436448841) (lf 139104060407996)) (node (node (lf 14966579355) (lf 138550679928886) (lf 14966579355) (lf 14966579355)) (lf 846779546229620890) (lf 121510733373595) (lf 3227927))) (node (node (node (lf 1122439) (lf 3408215) (lf 1122439) (lf 1122439)) (lf 10994736874783114616866) (lf 5570617411) (lf 13355938164155175485482)) (node (node (lf 46730922074131) (lf 1187973) (lf 46730922074131) (lf 46730922074131)) (lf 3557187603) (lf 129206509478091) (lf 1153052362330144944)) (node (node (lf 50031738740763) (lf 14227767313) (lf 50031738740763) (lf 50031738740763)) (lf 31339772715033) (lf 14698586323) (lf 1153061708850118878)) (node (node (lf 87650737709102135901454371) (lf 128657088397396) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916399665309) (lf 1135028616763703452) (lf 3522851))) (node (node (node (lf 1679505) (lf 3408231) (lf 1679505) (lf 1679505)) (lf 4094042157) (lf 11953868503918561476612) (lf 16980484331)) (node (node (lf 117108525703317) (lf 14630821978) (lf 117108525703317) (lf 117108525703317)) (lf 1482805) (lf 7315497029) (lf 17114800375)) (node (node (lf 981886983818403986) (lf 109961363914776) (lf 981886983818403986) (lf 981886983818403986)) (lf 136901614297241) (lf 119311307415701) (lf 3187075)) (node (lf 10773132750418941878276) (lf 69823216705583) (lf 876643) (lf 3211569))) (node (node (node (lf 1433759) (lf 3506547) (lf 1433759) (lf 1433759)) (lf 7449485359) (lf 5302198343) (lf 8523735147)) (node (node (lf 100615582834835) (lf 11275395112) (lf 100615582834835) (lf 100615582834835)) (lf 846777897163571348) (lf 7449747535) (lf 1153058410315186360)) (node (node (lf 14832345237) (lf 139649252048936) (lf 14832345237) (lf 14832345237)) (lf 11584834534455804051498) (lf 136903761928345) (lf 3244301)) (node (lf 3691307043) (lf 140200551866551) (lf 15906709669) (lf 3440955)))) (node (node (node (node (lf 172037) (lf 3342667) (lf 172037) (lf 172037)) (lf 8560118009301034123428) (lf 17248428193) (lf 16712016041)) (node (node (lf 5570224147) (lf 3408255) (lf 5570224147) (lf 5570224147)) (lf 11879702701) (lf 8560226109437932765320) (lf 16040927441)) (node (node (lf 101715631349909) (lf 10200743953) (lf 101715631349909) (lf 101715631349909)) (lf 135802505322647) (lf 14027448521) (lf 210015244632126)) (node (node (lf 8191210140627843104918) (lf 119859250413626) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504349) (lf 999920078253801626) (lf 3424537))) (node (node (node (lf 1122313) (lf 3539287) (lf 1122313) (lf 1122313)) (lf 129204227498147) (lf 13624713411) (lf 131407411765419)) (node (node (lf 46732801155093) (lf 11275378728) (lf 46732801155093) (lf 46732801155093)) (lf 3959840803) (lf 120410416439491) (lf 1153051262549885104)) (node (node (lf 87421711769747) (lf 15704342545) (lf 87421711769747) (lf 87421711769747)) (lf 66524279119913) (lf 14698569875) (lf 1148553160883421374)) (node (node (lf 15235063971) (lf 128657491050586) (lf 15235063971) (lf 15235063971)) (lf 12685058221) (lf 140202699612319) (lf 3162407))) (node (node (node (lf 1417373) (lf 3539303) (lf 1417373) (lf 1417373)) (lf 11611234469) (lf 117111747289283) (lf 15906726093)) (node (node (lf 7822122132367603810436) (lf 16644087928) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 33538661834773) (lf 14832738507) (lf 2039929)) (node (node (lf 4093878299) (lf 136349643374616) (lf 4093878299) (lf 4093878299)) (lf 101716973658265) (lf 972894631594852500) (lf 3260675)) (node (lf 12148056227) (lf 11732412989545260630046) (lf 7181459491) (lf 3424565))) (node (node (node (lf 1187857) (lf 3408249) (lf 1187857) (lf 1187857)) (lf 7449468967) (lf 113812943986883) (lf 69826438324271)) (node (node (lf 819738705199775878) (lf 12214919222) (lf 819738705199775878) (lf 819738705199775878)) (lf 1499191) (lf 14027448519) (lf 2072701)) (node (node (lf 2214846491) (lf 116560312827956) (lf 2214846491) (lf 2214846491)) (lf 105016045559979) (lf 1117012018828214424) (lf 3162383)) (node (lf 100616656707747) (lf 140200551833759) (lf 129757943185572) (lf 3277119))))))
set_option maxRecDepth 524288 in
private def p2447587 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b643e588c511a22af441587650f8a2b523b4c7c911720d8c52780e50aea23443b48abc949f1bf42ba857711a2233423c8527157a28ee50785669163227441a4769905620bc3b287691636293c46248a983e6084a3e5c6cd1166006c06c8a3b05ee09a417c47c981ca1f2c46e80ed118a1f241a18341117a23044588a9f11522962458c2c3065e1b24589839b03ca0bd2454ca9f079e2c823e4c7cb11ba1f2446080ed01d62a7446286db11ca1b9443e887f0ede1d9444d87dd14ce22c445487210e3a2c5434187ff80d20f7c3c2886b0ffd1f263e580ed153a231446e80e50dca21f4442876f0ed2226c3e486db11ca1c8438e83cf0cee2c2c46c88bd0caa1b2455fc1e50c3617fa54ec0ed118a1f2c46e80e5153a239437283ed153e2304010801f003a21fc44287650ed21f743e482e7055e0c9c196834d03d62afa54ec021003e1b9443f87650fba2ca454e88c096531b9443e876f11362b4454f4b278bae2c9623c860c9647178436a4a9d94ce0b9c46482af15820f841a6832d117a07ac54e4a8b8042007c1588a8a96431b8443e876f11361c7c33b88d903ca186c58fc5e10caa17fa582c79311121ea254dc35915352b9616283ad05e91e261ac82ad08411d8e03487630f11293e3e4881315c91f2e07688c50db21f2c1978753160a039407688c50f961d4c527876f11362ad41f688e515a30f3c3904acf87420de2407c855113a20323e5c0e501da23143a987cb11820d4436c8ac111920acc010801f05ce1f743f187650ed6203c4188ad08f9703b446280e50ea62c7c1a886d9003a04140108a9f148a0b0c1f481eb160222f410987cb0ed620545674b1f94c6231258ec6d10c892c6e3e28b038042007456acad504262c0a58cc15107312c5e33480648f9b0f0c38a476d8eda1f323e3c8830f8d2c56340871c96270cbc370887f0eca20ac44788b300362af446881e505ea0efc1e08065078611ac47086030c9a1c0a585c021003a0b0c1a28b0b06452c4623485fc961f19b435f4b0d958e1b82585c1eb04252c263368aae960f1b6c1f68a9e93bf277c3ef4b0591820cf437b8b038c3e22f2580c61f0ded293e19786d9020a203458088c1067a22f452786f69603203436c82c3148a2ad457583e90dee293c567c8ab0046007400d8205002606e417a82f907822b3c06f4a4f804600743148a4e95ff226c57ec76f1096173257dc57115f3187437d4af7957a2342560c3e115812b9636c8023003a29141a581eb0dee2b945274af585960fdc1c94a638db2298a4f8c9f111352bce53a884a95e30a4403e4aef8ece213a576c8310e0a1dac44b4aeb86961be2574c76b110e1b92573c4f70e392b96010801d0c522afa571c35d0df12b8644887dc951b2a3438e4adf910e2b7642987a095b7188c37a4ad98cee185256bc76711011e8e44487a295ab18940f988bc95a70b141c947a591161e92565c2cb15952b46011801d157a1be44688acf8ae2293a566c6170ded2b2e1d9839295931b94563ca770e412b162b384fb0e392b0e3b7889b0e412b061658326957f084c45e4abd8046007c55b4abb8dca175c4428a1d0c1d2ae62358064956f149c2a44ab58db20b0c1a5832695671da43e44ab18986168a557c67300c92ab62d7871095571b9c554c705154f21fc552c891111d292e011801f14952a8e4fa87da95430f9c4f54a9f85860d141934a9d8042007452fca5f04252a6e156842a953329241714a978eda1f9254ac367055a0892549c82b0eca2a4643f86e4951f0f140324a8d94ee1b92545c6e710fe22443ee82e695131dac4184a8785ce2a164188a8390a61f8a540c891105529fe340871e94fb0d640f2821e94f71ba453cc71f14ef21f453ac89d113529ce51e887c88ef11dc3064a71859e0b3400c47c190f61f02537c3510ded1fce3b787f294db1dbc535c87d0dcd29a63a2871094cf0acc532c021003e0b9a531c3510df1297e3e4876914bd298623484a494bf22143734a5d8cba1c4a52dc5710de929661f688e494af20e452ac8831141294e1ae87530ded29462eb86c6949f233423c848c949b14bc23e8566949714a42a44a498dce288651087dc948f0f0c2154a4585861b641a5832894871d14520c3c30e2528fe15983a105c528f644e885494771b34365855d0abe0bdc0bc8a3989d2019251bc46b0aae0bec1e08a35877e0192519c5290d8d289e26f8a26946320644448806945f18042ff84eb0cd60192516c6010bfe13ac2364a2b8492192a514c6d70e8e1cda513c4e10e210e1636983850b3928962a2846f08961122511c5e50da92886448887e943f03c407789e6943b21b442d4a1b8166151a50cc1510b39285e076830e942b07cc1864a138ad2151c507ca0f106928461c986cd0e71283e3b78828941b16ac0324a0b877a27ba504c2d105a60062503c6450c9609b42708064940b1a4c348807c94071e043adc0510eb61dd2500c755000927fe2f384c50c9127f62f385e9003127ee00280510eaa22243b949f98dce0c344fbc87d13eb22743f349f3906a27c63b7887d0dc127be332866300c927b626185bd0b3527ae16283ad072527a61ea871e93cf07dc0fc89e5800a01a43ac888b0f01278e3c0806893c31c044efc7671125277636389db8dc621bc44e887c93b3110c21f864293af0d4c09749d588c6157a4e9c0d90abd) (ReplayFast.packedGroup 6 0x2514496852711de22dc49483350dca21f443f8a250ede1d9441a882b0ad22ef407280b3016200640d88bd685db01ac03785c30b2224e43b58bd511de22dc4ed86d115d625142be8be714120b0c164801902062894372808d01160224197812705da1d142154a09928a1b4447788b71252282449682cf00322894372832f0e8a2e12504c929020a251436888ef116e0cd43728a2514122fa2512c52710fa21fc3b78765106a20ac512856697d32514494833505fe149c03680551262092c372887d17ae1dbc4378be9128219743244be98bbe2e525f3c76b0afa041449c894503620b1c1668929125a0cd43728bd7925a24a429388eb116601fc43e887f11021dbc3b28767106a20ac42785690ace15145de809301e210bc06080050eaa1d5c3d481a70b992bae575874115992db641a876f10961722575c36915d506f602a88b7037a07a2575c939124215ec5eb852715d62db25f2c83d17c7214c3f749db97aa1b542ea806b00de170c2c989390ed6149c046808b11de22dc3a285e30bca00645f189450afa2f94214842b07da0f9c1e1892d126224a45ca8b8513b52f96091811b01612f8e49c852700d623bc02988b717c60da41ae83510202038c0584be38e8a0234045842908561bdc1e783ed07ce0f0c30f892d126224a449281f306620acc5ca830d10e222443f44be18ede21bc3634b59906e22444384b39967220aa509c49d08f224d23b5cbe312721dac4a28a130a4e01bc03585c717c224845ac86e510fa21fc3b78765106a20ac5e78bbd125a02fc583892896b30234045832f06762d625f0c08b01122f825f1c06f00d6015c02985c70e8a16ea5f0c12f02520cbc5e8c0b317a12f7e2e68aef95de22023b5c06f00d6015c029876b0b8e1d042dd476b8ed61be4037806b0dae171a5eec39b0e092f6e1d6840097b311e451dca3b17791dae5098bd500de01ac02b80530b8e16ec36b87410ed62f5e1ae892895fb2bf441a476b8dea24e4197808b0112014c45b82d717ae2484094835701660384053892d177a1b5415888310ed61f8c172839b0bd61c4a5ebc527017e2ef4575c8290ede20d42b480ed1785284e49c806f00d623bc02b80530b8e16ec50989450e821b5c57586f917ae0d440804a1381ca149c0458089142615a4059883517b21dbc494887d017e2f6c4904bd79252022c0448053116e2f5c07b835701c204c25ebc0e51272149c045808900d623bc49681030562028c098832f06d624945cc87ef0ed620f42b44aeb8116022403588ef17ae2f644a28aeb02020d8c0984bd981ca149c045808900d623bc2b488350ede21f45ec810117b72dec0984bd997b20b2407b892116f60be40f2892506861b9a5ecc08b011201ac47780fd02060d240984bd781ca02cc5094aeb8db22baa509c52714252f5602b80530b1e16d25e9c8b110f92f465498bbc979f03b42b44bcd8ad22ba6574883c979703b43b788350ad12f165e282e4979319d435c4bc78a4e15125e2c8b10fb52f0e1a8892c9783224c3b3882d17792efe1b086f6977b149c2a34bbb834617424eec52713b92ee6372887d11371dbc44d8b8a976f13242d14bb58e861c4a5d9ca4512592ec633b860c942b0ae450a4baf811a022c036806b0dee10a436c86d708012eb6076892097570ae41874ba9879e0f5421383b312612e9e33b860e974b14c45004ba387860bea5d0c1f30c212e7e295852d13f52e7616382c900311e7608887e7113a1e725cdc8eb116601fc05b80bd13f52e660f98310972f1b5c36a4b9585721b1a3acc88b0eb1280e5018068972703b42b54b9181da0c425c7c5a70b852e36158830e971719dc38e4b898c6e18d426884ae970f0d841134b85811a022c19a8b58970702ec1724ab7817e2ada5c0c6db16ff0fb439c4b7d88f218423b9c77300a12dee19786e696f30234045832f066a10841f0892c96ef0e6c5bacb330e092dce55386e496e327844404b6f87ce109a5b6c57712422dae2938b69817e151a5b3c3410dc928063ab8a0096cb2c0c43e4b6388f2159a5accb5912592d864f0882c96bf1b8405f8b5b96b6221a5aec89716b72a242a34b5987da10a25abc70116672ccc4474b55845a08cc2c38585026a04e425684a913f52066444881896a714dc2ce4aad8ea22d44547866d15592d4638a87130b622c22547c3c7151d2d3e27384e30bf92d3651384c6969713a42364b47968e19bc3368a0d00ca2d261e38714968f1c4438983c5141b16b45064b458a1213f435e4b438d1a147c35e4b4187da1cea59fc3c305ed2abe0b984ed155d2cf61568422967711743004a8b866a2a2a59cc765109a173259bc549166b20ac599c765166321fc3704b2f95ae1b82409c86d10252cb632685fc96570f543904b298dca2af4590ca8110fd2c2e1348064949f0d8c37b476991ba1da45858617149d2c6e0f58328949f0cbc3e48a4f11712c4e2938b0388f22bde3b788350acd22a638087c594ea22323b4c8dd16161da446087c91172008400f88a916261b6446282b105ce1f743f187650ed61f144188af716061bf2589c7c911721da446088a915992bde2ba8af69153008400f835706d6231445e82b105ce1f743b287c511512c2e3a988dc95ab224c38048a9804200744544a9d8e42296652b85668f97220c41c47698f9222e41b18021003a1d4c527876915c6)) (q (ReplayFast.packedGroup 6 0x6bc0b38392991f323c30649fd869a27f44dc8c978ea62c02646c39b0e05281631486fa93fb0d3456080e513fa31f44d449fd991a26f41a682cb064a07fc10081eb15820394484893911a61b8443f888510fa2244436889d111e216c41a8a05032603ec57a8399159600641cd83b1075e26ec3818065049a193422c89fd0c4217f2502c909127201f464b873f0cea28143078c998bae26da64bc5bd0ad2325629789b4991b0d34165832503d62b0407286e1110a21f4436889d10b620d464689a908f21844647c6c10ad53236469893912120b2c1a68ac1064a08040ff8be90cea19dc4db82ad191a25fc36f80e50c4e323c4ac857d0682221c42987a110fa227441a88811106213c43f8891111e15b42378c91034204442e8803f1927144c2514c919272234c21484210ea20e6c1d883af13761c0c032864d0a421ae2647c62705960d345608325040207fc07b804718d6006403e847f0a3e117424f4c8d875a27ac21083910152064c0b3824113fa01f464680650cb2190a646c4b70982019400c83b1028a0e4a645c4670bf932260f580e50645321e21484210ea20e6c38289ba990b0e641c8816b140d320e197833512fe0eb42104b178cd62c5a640c2b907aa0de263fc5370b4e1c545a9832b8b3609b40b58a2700c90c8e19586cd064531f623c8c7998f21b8263dc6e518f32f4c2b64c779126213c625870498eb0f743904c73851e0932638c5b10b5e0192637c41908120c92636c2f905ea05d406f4c6b87d603e41934a2d945a00ac3004c6989ce148a5dfc625177d319e43886c6972b12242e44af183b617fa437c89d10de2e52519c03b15e120c64188a3310a621da632c68f07f21ce2631c6170c09318615982b11315317e1d9871498bb245403e4b59972a2d645e7477f91121dfa62dc43f099131664e085711355315e3638b590acd314e013802b0ac12bde57b887c8f3301a4079878510d61e62627c2b305c51d563a2875498630fdc1964c238e82306a4f0cc3513c128a6449870893c330c41768c530ae224d430b894913c2313c4a649e19292023c046874714521afc32689e110b2308a629c61718a6253462ac6d70e8e1bd2629c6171292313e047808d189e31463a986be989f193432a89410cee2fea626c64d0e01284e047808908de284a618c05300ae16ea5e0c0bf1781306e36b8736973b22dc4778b9c97c715c4618482d910620b23cfc8830f3d228e60d88a2902b2f8c40a481191062042625c1630b9931262eb867715d51fc640287f0988f228438f46418c820e62622c7450e75310e0f2821c988302bc0a94bc38daa29c645b88ef14e129b650e883a90ab29b442a4ba9811a022c1e78ba9178610a25d4c08d01162ea252ac6c70e3a29544394c3f858a2c8a61ec05300ae303c2dc4c318c3a2982607c7511862303a530c08f01122982607c08f011a303a61dc6e11642151261cc2c90da930c633a8c310d0e253461a8be9128930de30c8b10986b199c047808d0e9a185c35f4c318cce023c046806d00de1a543a186bf0c2e186430d8945126a24946188929067e30ce373888510da216c6114c318cce290a541c83115060b92617c47914b21c72616cbe5061d291e046808b06ba291a615c013002e1502614c9f51051309e1858612984b0c3c50f830c8f071e0c0344c238cea301c5924755865e2e143aa8928984314bc5b286e6983f11e460ec5671076306e436885b0c1930663338bb4982f186c4924c1580d21e1443587ad034d304e16186d4982319dc5f44c0f8cce1aea606c3d505721c844ed830e98131b6c3a28b4090a3214c4284bf5802a05445db4b8f954e1c2a3b2c7650c9a2e3a5d6c52f179d2eae1978369175a0c3a5b8c749011a022c1f6835108511bce1d0870485db30043a582ed0de630023b7c6e10c9a2dc2383c8b110951bce4a4808f011a022c604892d0de61dbc214842b0e6a0e6c35e86bb0c9a1c1c447876510fe1b845b9c61712891dbe046808b065e0d741ad894512422dcc07687050dca0e6c43e84270ede0f3c1f387e7175624c2379c949011e0234045805500a624a460687350e660f9c35e86bb12620f3432683a108561c245b989450de62fd2606cc09125a24a41588949011a022c2148427065e0e6c382888d16e61dbc4a287e706ce0da44928921181703b45cc4b73865e2dca604c949011a022c1f68429084e0cbc1a8839b15562512603c6870bae2502602c64d17f1300e3b28b8f911e1c02176c2ed00de01ac5c74c0180de01ac2e34bff81b204c25fec7c50e092fee38087c50e392fe65b886e297ef164c1c94bf58c2e1bd25f9c5cd0e0a2fc6552884c945717a45154bef85960e425f6c0d305f52fae31e839897d327c438e4be78cea1c723b3c8590ece2f5e450871c97ab2bbc3704b5b817e0b9a575c1f30c1d289618689db91421fae44187ea905722843b5c88310b11d5e5ad86e68eab0234045832f148d0bb6037806b0b8e015c02985bb17aa24e4293806f00d623bc45b85c30ed616442c982ed0d921b3436b87250db61ccc4a2857d13b61d5c43e887f144a1dbc3b28835105615a45de80e501661d5405881b100311d5e046808b16f610a23aac2d7020a149c47588b310fa21fc440876f0eca1d9c41a882b109e15a42b38545177a024c21780050eaa1d5c3c580c3141305842e649db820a) (q (ReplayFast.packedGroup 6 0x32ae1b58caa98d70d3c6354b85865e2e1214dc0850535069e04181a6818b007c06240c7803e031a0eac02103a9075e01081d681e700c407941fb806607ea22ac02308a9115e0118456808700740214519810e1462022c01d0089030e00f80c299ab1d3c6594cd386ba2b9264dc3591935291e3a78a4698d3023c6344b4b80562d2a242c03d0909120601e8480890700f4241404d806e0132291c08f0a45037601380dc81bf009c06f40e1804e0382024c0370091012e01b804a835f022c0d740fd807203f2080c039020103fe01c80fe841300ec10441038072040a236c02b08d9038e01380e2840f00ec103420b8076082a102c03b040907a601481e88643022c1904c9d804e327262dc4dd18b5333630f86fa9103011c097403f807e0f9c4de8ccd11022b42668c4c30b35333e2618648999b00fc1f389bd121224e41f183e500fa0f3c4698367055a1d4c3128cc30c9a332c4dd8a5191521c82438c89110e22942665c3b3111e10aa663c4c30c85220645088831102331a664c1ad0855331e37089b8998b143c28086bc99871adc28186be99830d9c5804cbf979e256265dc333142d218e4368862971f2e3c3724c8f808e04c23efc8830fbd218644888608f03059c21247758dae1ce233eccb90cfa01a43c0888b0eea1c04328864f00a12abe32f864309ba17f241cc197072500fe660893911a60ab455782ad107226e465f803e955f26ec1d98427111f1c4c557871490b7196432d8064906b27bc389477f84820e42305c77f00d10466131824c807f20e44dc803f135226f4447836512b20d644bf8119131e2d9c43e889d106a2214436885b065e0ac430580ed191b11e4647488f907226e408c898f198625fc19a86e31102220c427888510da216c660803f13522cf41d989bb111e193415684290342323433a8687164e26da646ccbb0d75223e41c89b90232263c661897f066a1b8c43f8891111e33041568c8d0845330e66083ad1679330641c89b9055a1d2c3a889bd137632fe5ab86e11102220c450871d0dc22204441884f0cea193430d86b9197b144c2e44cbb8a26174265cc3a90e0932de140827f061902ee05d83a905c91dee02888490ef5327e2978566990f11e44fecc870c1920e601f8119131e24e446983670ea6187c64989bd055a108c1cd83ad07620ebc4bf8065055a216433a82b106ce26a464f8767114211e4441861310721f7c0f5830513f9327e5f388598d6e139c35e4839907221646474c938c3e1d4c1b386d70ded2c760c8842895470ac4076833306222f942b647e781ca0c423d0c6550d6d1d663ac80048c1703b4373887d113a1f9c41a860b062100fe3d0832f0232263c1b389b906b225fc15886e310fa22743f3836512b203b418888350afa182c15886e310fa22743f380ed061e0c4431088351102220c427888510da216c49b88d1120e323c237847b08fa2f3c29989e7030600fc64985d08fbb2c741c847a1855a04644c78c9b12fe1f744ac833301da18843d0893911a6108c214839b07620ebc0d0806508ce2a8c01f89b916021b2436685fd0c020c840d7865f03b60e6403b824c807f1b9c56f803e8fbb04644c78c9b12fe0ac431087a11272234c0238cb70d921b3465589b9066a1b9c43f88910fba327c15082a71972019423385fd0c02197c0e681db049a0b8c1cd839099730ec40d68424996f1e840238119131e326c4bf82b10c422c044dc83350dce21fc44887dd055a327e2118c9f044d32d63628bce90132094445880899670ecc3894cab8c5215dc37e47a1855a1e8264ec0a502d203823f2c047024d1e8608c898f0ea626e465586e1110e214c3d0887d113a1f9c43f88910fba1f9436686c91272234c3108c9b12fe0ac419a8cb312b203b418881eb044a327401f81a1084132ce3108047044e08940e681db03c60b9c17180b30736049c1c881ad05160934032865f19151f9615687e48c17182c2b64cb1838607041c84ca98da217842f28c83849a0e423f2c119131e24e44698621193625fc1588cb107360ecc1d8841d075e26ec032846719060ac431087490df626f42bb895901da0ccc55187e503d6086c18886050fd2193465447e58562087c0e682e30fca1f744028891107e229c3f4856d0e3a182c1884aa38562089c11281cd03d60b8c5518310996310840d0875313722f7e5ef86e0990726e464186e110fe21f4448889d0fba1f9c1718c9d039a07ac1138311008e32be0768958995b295c5e7403f807e011c4ac80ed06760442655c2ad0232263c64d897f0562188407289090ea626e419a86e310fe21f4448889d0fba1f9c18881eb044a32740238421031a04023e2c7c50e0532a6448888f0e05329e12f8390994b07dc2ed860e994709041ca4ca184920e4264fc39b039a0b8a64ec39b083627f264dc1e515c932460f5822493fb0b8c0e6821e8643062c0b381ae82330d3408c832303d627f436c89b9064226a423c86e1110a21f4436889d10b620d43088c878d82159a190c34d13fa1b644dc86db137a1884370887f11022244441888f109e2fa433a8677136e0ab432a86b90a26321c0d085d0823327f4190834d12723244156861b0852108c112818d02e204640d74c9193fa0c84072834d0db226e436d89bd059624e415686e117d231f443f867513522244313888f044a3244023818d083a) (ReplayFast.packedGroup 6 0x149c6a788a1113e229441687cb107a21442a385450ace15a42c285870b921734049842f095204d4244810708aa030c3c8880a9a9f2cac46b89789a9b26d44db8d4b8a5e295262ccd4718b20acc4da89bf1a93149c52a4c598566351c2978a5512e2316446b89929a8f178432e87110e2617f42748d4582f216d269bca570e390dc669b8371130e34f64ba89d11a5f185c46b899718b32cac1ea833103e634f21b8c371138a185c29788d71a5e26642eb8b5912c615d449e437186e231644c04d3d93b633f262cc52f1252230c69589830c2e235c4bc82b914a9307e2eb8c1e94df185c2ff493d86d21bf246bc6d914dd0dc61598371127a235c69589bf171622843b58a550d82316269dc3d5061d316633b8d3b0c1a24f436f846f08f226ac62c8d3c9a771874306847913550dc6159852f06e222fc4928d2b12e229562eb867714a90dc61b885d51a76175c1b84d3d88d234f269dc52f0c2e199c2fe846908c6112c2408d3b08f2159c41d87b710262294245871d0a2619d435a4d3b9a7615c45f184690c3a34f637e84a106d2012269dc9ad119e24d469543718a5e0acc62b884117c21ed441b884d113e1f6c41085690e421c741b881cd0cee199c30b8c630bfe11e423485e1135934de69b89c3130e27344ba89d10a5e0acc19f86e510fe21f44208a751a8134de69b8989130a230c4948d2b1822260a69bcd37139e271429782b312ee0cfc372887f1082175c6974d379a7a34dc45f89251a56175c4b84d379a7a34ec4508ad71a72175c69b4d438a72118c2244d3b9a76350619f871d0d821b9443e88b10c0e159a69ec2b31a7a25cc4b7852f1a7f21045984d3d856634f4420852f11ae24f44e0833f0dca21f453a871d1a5619dc4df4d3d90fe227c69c8d3b8e3a19dc69b4d39867e1b8a69bc8df128a34ac4e346f98db21be269ac6d90aea1be61ab86f89a6704e44fd4d1f8aea347a698c78d0eed0dc60c48d2d006a0f5c38e84fb0ef21eb42c385cd026a0dc2697c8e7129a34ac4e5437186e2069c19e8c4e9a5b021c04185d09a57346c2d885af1a5327bc54787129a4f24f4008800d001e2122692c33f0566149c372887f10fa221c54088411162348e42885671a4310e42e44d1988aa001440544398872151c2a280b90912134c68c4d1f86d21be268ec6d70e75346e3888715078e27ba68cc455100e176c5004d178f2e1e0a68ac2cd0409344e5958d119082227a582c181026a04e40d38b0501e5343e0d38d0d8ec21eb240ec1a7096220743d64d0b8f52069a684c5290b92173457387790f5a069c0ad81610b0e151c683c82d1089341629785689a071b8c680cd0106720cfc4bc4d0192ca0cd44b34cff86e2161a67ec2b9061933ee1248c8499f3036c67bc3c105ed33d6076856c99e733cc4b3834312a533ce19d8339129d085e1a18041042d33c60c881ae99df2c5c032846b0c0533b61478293039533ae124885b0c8933a642d864299cf01ec283864b115e092a672c50b0a0e1122671c05d00b216e46294ce18336040266fc9551656254a66ec50b09092e9e2eb8ba699b701dc2e34cd98052009c17c45c58bd20b1c36a45c18b8a01e42e04ccb80ea01c42e34c678d3a1a9c3214acb8a72179c36a491d833603f248ccbe5062124560cd8102809b0224026491192b603b44c8490d921216e42ad49098abe05dc2ad4905859214ec36a48ef85da1694477490393be1c0a47fc8410c2223ee2b2831091ef1914479c603115706ec45548ef8b2216a4457806491db060430548af8c86098c32548ab84be07a244ec9d90bc211ac263864291231d44665401991a60062444c8c71111220e471888290f7237c43d487991ce21e243bc8db10ed21d6467887490e7230c439486d917621b2435c8bf10d5214e46588529093235c424488b87c22b2a03ec8b700f9211e45b8846908722d44214037804a00da016c8ad0059200e00d8802809b00940264049804a0122025c0250095010e0408042808b02040224043805e010a022c02f008901f6457807c8023004403e400f801e01f2006c00d00f900664848018911323fc00c48839232006243dc915003121e648e801890ef244400c4875920a0062439c8fb003121b6479801890d723dc00c485392060062424c90d0031211e4778018908723b400c407380e60062038c071003100f601e8018807700ec00c4037806e0062016c02d0031200e455801880eb01d400c403980720062028c80300a1001640180048f23200c3c84069909201a23d7c8490f5d1e6e424879a8ef321ac3bc476190d61d823afc86b0ebd2076435881c8ebb21ec3ae47bb90f61eea3cbc87b0f2d1e3643d878c9037222c40d47d191161f423e7c8890f9d1efe44487be8f2722243c947b391061eca420c89118cd1e1e4488786907b224442147f591221fd23bec89d0ef9201644e88408f0b20143c247f9900a1fe2410c853108d1ede429883c89b321b426c41b790da06da363c8790d8d1ed643b86c68f6721cc36347b190ea1b1a26cc82109b106de3da81b68f0f1ecc0db47858f6e06da3bec7b1036d01a63c380688ef31e1403440518efa01423bbc77700a11d863bc8050800b1d84002475f8ebe00123aec75d000928de0158a36943f00c450f49e78066279a447c08b111d2fd629f8bf499af1d445a34aaf8bc22aba56cc5d715b1)))) (q (q (ReplayFast.packedGroup 6 0xb941ea85830de6225c4288dbd14121bcc44b8851111a29d43f983d707b235f41d087df189e073c15982e5073a1de44f1878f1aea031404c8dc18bae1eca3e4c035006215b200ec01f003a1f240874dbf897a148a6dec90711fa34d44784dbb91261bca6dbc6f311262b5c6db86e3128536de37988930fbe225c428888d14ea1fcc56b8db69b7311a43024db787420acc1728a090dca0e8462781cf05660b941ce8583122636d61eb83d905660e846be89e3171635d2049c099012615a2248c491126536ce234855a9b63313c1ce8daf839e27ea6d6c533013615a26d5c4630ab51e9e159839d05ca1d8404a87a7027929265248d629b53060c2e64da78de6224c56b87df105a252c48d88e505660e843728c4f11c60e7417289cf039a073c05c8527178e1ecc22584350baa1804500861d0ee6114c4d94da58de62b0e561888c9b4714b405c85469b3f367c1b847b1943a1ec26d0c4fb0acd296652c8b149b3f1bcc449882d157a223444b885111261f2c41682b30a4e15a42e4856717c200c421c4d9d96661bca697c5cd0e3a17240d084f7084a10a430582670f520f340ac81a68fc31bcc44b8851111a29d44498ad70fbe20b41eb83d905660e8462788e3073a299417281cf01721b94489894308a335f4305845113c50dc61b887e11a5e261a6c9c7150e2619cc5064d2f9252230c5a34cad8c16278c6568d690ead32b605e80b708a31dcc2288758914f186435b47e1914e1f844ba89d11a5e25846c98cad139935a6295852d0eb132b66b48d23132e149c65687209b37112c3004d998bc217fa6b4c3d51ad1364e05f833d11c2251c48b82b316ce21fc43e8ae114ea238c1ce82e7039e364a6cbc1c1049534be4ba8d2f067e27341988d699a46265a697c9751ad234bc4e64d69928e1b9443f8ae1122e0414471888710a221f453a8d9c8fc3229c1b887e11ad136062eb89ca9a5315dc56d47e19b02365c3f0833f1a51365e3f082b31b02366c69486e510fe21f44438ae114ea214447182e7017e365c6cc8d9d95920f641eb8d8b9b1609fe0d385cc84ef09dc13f820e9b3700840e781d31a521b9443f887d15c229d44718d971b32364e56483d907ae2c54372887f1502364a6ccc8ad11d62d1a6cbc8b500fe2d1a6cac435108134a646f8d289b27182c3c1877308a21d746c8c52d01721d5a228c52b08a215126c7c677046d362e3d4860b1afb2b9c2e447e18fc235f44f08d3c9afb35f419886670e261c441e28a0d1a46231a3f1cd8d024d1f866c58d7d0cce1c4c388839b078a27846278a0d0fc21f6c3f18ab3116229d4428872116560f3c46383510b9a06842148299041e07ac1918d8d81ca35fa6c5c1cd0cce1c4c38883c513c228340158c629b130da41a889529b0f34b46c2cd0f0b99360e2f4823f0c89360645f892519ad35fe29385689afb22fc4928b469a37149c3d948e385660e7c06082e4914f0dc44538d1b11c627426bdc191084d35e6008800d007535de172815d06f135ce2ed884091c727344dd8975067e1b8c43e8a750e420f5c1ec871d10fe2b846b1888710a2221440987f50b06251c48b82b30cc2238c17182e5039e35cc33b8d75162a278a6bac7a50fa208dc1bd8095027935ce39083d707b21c744a3891702ba058433b837b0b9e08dc57387d113c5238e39083d707b20e7c6b946618cea14dc4a488e3039a0b9c059867713921784455864b0c8a12f433085fb00ca16a42b04d738e3a2c544708947122e278c305875b0f5219dc4e485e11ada35c632a86029adb35b44dd4d6f8bc219843014d6d889611a42e689b1034e35ae28b8041092135a6473894d168d346e68d8d678b4e34f633387109a5325145a348a786e234f4453894d18a626f2453c8a71a350cae38a87110656167268dc8d312722d1a63fcd1b0b5616b469448a78566229c629c5a70e2a1c44136853718a631fc32e867100ca05ac0ba85a10ac22ea62838c5a914f169c38a839b18022d4c5d481330e42229c1bc4d658e3e229e3fc88a69ac70cfc1cec2b307392e7e0e781d3173d3586542854a950f02fc5438b689abf14ac2968a009abb19dc38f4d5b87aa28526acc6e314ef29dc5954d578bba355629a88409aa7069c2e94d5183e207bc4f24d4f8ce61c4a6a6c5170b9135160d084269a4b112c684c6010bfa09ac0f44b4d969e148a1cec39d03a60b8a244c65d091231c438844898ce61784389826904c2180c322864908c614245a6437186e212244dd89c3130e245c4a388e112ea274429382b30fee1c8459583d907ae265c69189cd067e1b9443f8887150221442a380bf1a11348e30b88d68fef149c45088a5105a1f2c69187b2891312243fb89cf11ca246c4bb89bd1a4a26223fbc4890fed2d5642885c88fef2d544c28c1117d2260c33a87f696ab0acc5aa89b51382149c370887f10fa21044588a751a43159c62cc6070e392d56159852f18b21c8438e83d907ae19d452a87f71a9a243c49f8b55138d316629788a1114a20b43e58ad70f6621442b385690dc200d43b48d2113712d56370888716be214468447f78bc2197432187110e26289c6a24489891226f44c485270566185c6a389cb0bae315c4208be108de11e441b884d105226cc2b485c90b9a151c2a28513020e112c24d857712c51e463fb884516aa0dda244c6171a8e31644c1897f1302) (ReplayFast.packedGroup 6 0xd444bc48e9924e23044a88d3512f20ae41ea81f3062a03c440ec5cd0b92069c26a8d0c89e700144c484f304f51f8615c8d3a84f7001413d88a115ae1f4e370898484f700144c283711312249c47c88c112ca09ec1a186e50f8f21fc4438ad7154a214463b87a78e420f5c1ec87050e0217246be83a309aa280a13dc9851666261449388f911821c1438083a3074a1c841ec83d717aa09ea37cc2b90a2f0f5421dc1f313f102d64b280b50a2e261437c8337087513ce27987208df3145c49388c10df225e43d388a1113e229441687cb154a2144382870107460e942938bc70ad2173426b80f11a1d1e9e28b86f9165625e237ccd231309145e05a89650686145c586463189b6148a28bcb3307ae0f6449388f911821c1438083a3074a2cbc42788a104f502d605a898509e62b0c4b280b5130a13cc49388f911821c1438083a3074a145c39088a1114a20b43f588510b9a172426a87731a4625e415c830f19fa041c0f68d5f0a8d14d6494800d0022003c43945178e0a0e941d1870109e6249c46085270e422284452882d0f9621445e385690b9a135c3b087ad0302069a279c3d50877348c4bc40b58dca21fc43e8887154a29d442887050e0235f41d183a5016a1c8213dcd7d0c1637143d484d51aa502d649388f911820f641eb89e30eb6019e26a85c8800b0dc4033800512ee02d44de827b12ee02d44de86f311262b5c3e587eb0fbe271415983a105ca02cc37289cf0876258c6918451975a266221dcddf0d96347a05ac6f3112e21444468805112620b44e2891b11ca0acc6d38529067a1ecc2c28587026a04e409b843b0b9a17240d384f30f5211442ef8a00800b019c1b783710dfe001405a892311ea25bc6d286f3079e0f641ea83d71126223444b8967105a1f2c53a88510a2e25b429a89731a6a253c2e6810b1a0914d647a8923065e0d046974517865e14a45b48d2e816b0dc46d28005067a0cc4197806706e202d42a185171b7a1bcc44b8851111a29d41eb83d9079e1bfc1b78d2d1a5d145e002832f067e0cf41b883d707b20f3c1b786ff1226250c50440b587ae0f641e7836f0dfe1bcc449888d112e201453a8851016a1c7428b8937120e34ba28bc82d07b20acc29487b30b0a161c27c8631087604d4228c5450b9a1724269881c816b242c49d8d2e800b019c15983710742001449188bd11ea25bc6d286f307b20f541eb8893111a225c4b387df0f962b5c4028a7510a2313c172871d0dca25cc05a896d1a6a253c05dc5cd020e341205ac52901721ecc2c281b30a2d001603383711b4a04f4002845107ae0f541ec82b307422994627839d05ca073c37c86f31126223444b87cb100a29d442887a7017602d469685cd0a6a041c01a856c8f4f1bcc44b8851111a29d42a18dbd02c334b46be85cd0c16058468546f987aa242c49d89911b7634d46da895a88a30f5c1ea83d9079e0acc1d086ff06de11443798893111a225c3ef8ad7100a29d44288a65189e0e7417281cf0dc6244c4a186f90f1702ec05a85359afa17244f1875b0eb2133429a85848df326544a1891312be0d3c69744519b8e2702002cda507aa1be40028d23131d001615983a10de6224c44688970fbe201453a885114ca313c471839d05ca073c05c84510a521c742c287b309f218c421d878b0962207c02888e900091e2e26685c888a302e4379889710a2223453a8893105a0f5c1ec890b1276114237cc7e11b8e26e228bc4f908762792033cd9f0f8e25dc4de806704f70cc419f833d1332273c69a896280cf367c3e389bd0a6e25dc2c1837104f6019c09eca9711321bca04dc185013604f2033cdc7139e35dc4a5891b11ca0acc1d08c4f073a0b940e786f3112622343f588110fe60de41bb80950df2145c3bd87a71b621f4c0338d6a8df302544de8963018a15d437c878b13321e8c1878185027909ee6cf87c7137a14dc4bb858305660dc41d08dc7139e1bcc449888d0fbe1fac40887f305ca02cc6ef89630a2e02ec15987df05ca258c05a8977189e073c1ce894b123623946ec877b1b620dec3e9827b1ad708dc2ee8d748a2f02cc4de8d6b0ae226cc02085171bc311e42474d6b8abe112c2348d6b1365377e4bb85750abe1be42348999009a0da409680e51731377613e82750429376e28a8475091d04460c48183022137660c387a68f8f0dc43e38da49baf003c4354dd5801e21ea6bbc2b3074235da6e9ca8b118935de65c8893111a1f7c3f98d769ba3322444f4dcf867e2b223e3c37107aa1f1c4b38d9d1a4625ca6e6c89710a2173205dc0bb0fbe31da6e5c4fb1b9315b42b3809f01e5371e372887f19132a9437947c79b3e0dc43e38c891b8e0f5419e8dbd065e0f5c1ec83cf0dfe0dbc6e4892b141137261ea8dbd07ae0f641e786ff06de298c2ba891f1411371e3e3833d065e24dc1ea8dbd07ae0f641e786ff06de28226e2c75b1afa278a6e1c677138d32261b8836f1b3e1f1c19f833d1286244c19783d707b20f3c37f8a098de6223444b8a7510a234ba3e3cdb707aa0f3c50480830102021449b892b06a21b6468f891f1a5a213c3cf87c70222322410a4a0987aa0f3c2c18dbb0f3e1f1c5048db5006200bc01988fd02220d440d08429053208526dac3a105661f7c17280bb189e073c1ce86f3111a225c3f98a7510a236d26bac5310f6528263ef83a10566)) (q (ReplayFast.packedGroup 6 0x39660728de31bf615aa40ec8b500361b9443f888715ae2a944288c770e0a1c0412d881c9caf0fc40058009000e1b5c3a4873b03360644729886d179e20fc3f880ed0e921b5c0058009000e390c43982b106660c440f98cc1117d395623c88ce9ca7009c0128369024d2a1605f8a849c87384c01380291c85393e46386751c9605f47278e3f07e239463a5873a9c9f1b0445a800b0012006c00386d710f6391c29985310dca221450e860d0c1e11f44f34e3f8016002400385bf1c7d392e3478e4a9c9b2f8443e4e4b8d1a01f2724c3b307212e8e709802700522e8a723ce13065e0cd466c4e459c260cbc1988cd999b2230a721c35d05f139061d683909c7f14bc4244e3d87b21c82510c341144138ee2698bc69c7305945de4e378706092a086c0ed021938d643888da9c670e845c74e3184020fa41914e2f96661c0a712c0ef0ad1384e0058009000e384c43d8e250dc138b61ed8cb70e3d387e45a88ad00360a0463b8e1f0b9938ae12386449c5314bc2938e27909200642d385609c4b21fc55286d10056002c00480071c4700a43018e218c9a199c38088829c3f060c5014e1d8c36386601280291c31386e0ce81970729386615682269207240c1724bc58a4e02fc5e28bce9c2f14242d14e158c2203ac6a84e138da200ac01486170c01384629387cb16c5383e5f0888c9c1b149c705cbcf141e2da2704c1a10b99381e2eb8c1c9c0b141c2d047ef916e002c004800701da0c3c3f787b7179e35fc297801918a62122701c1f30bb20c44077875c9c03036417b4dff87360bea6fec56b14db29b4308480f88f20104308848f901e123a222c44509fe12126fdc47b08fa27926fcc3c90796019251cc7130e220f241e58a3896171c4c38885ff02f22c2a6fbc479108237d642b86109be715ac6f8c841106d20562948b6884f337c44d9847904f2112c36c899905620cbc1b4836712c625dc07681f300820c4440a848c9be309e422586d913320ac41978469137a149c1b4836712c625dc07680bf03e60c44614854894531ecc5144def8caa1ad23edc43d090909e61b486cb0de2258c13c86d9133203b4158832f1bde1f6c4fa831103e60d9c4bb4def8db2266415886ef0d920cbc17381cd0c0137b61c98261073109e605980bf0abe26f211ac279036a08d208ccad3072e0a3408c4deb83ca17fa6f4c6c305c5379e1fb8390950b0e841728a850a8d37961ad8ae49bc70c3c13e831088e314c4238856a9a471d4c6914ab98aba157c0bc8ab8946b33e451a4ddf801e004401c4dd98a5e2d8a2b1c0270056158a248c087010212426e6c5291b9721c45484dbd8556109a6ddc5290b0d36de05180dc9b6b19d45464db185561aea5e6c29b041d288605f8b6714420b9257bc52717992266371852715ed1fe63fc889895132a243da4da78a4e25b26cfc5df0eb9363e22580b30a911f1e01a80310ad5010e3b88042800b00143a987c69a830e9438247d3909e31dc6a687728f8f313c6a089890fa621f453a8985124e23e446087c70dc1362e3288702989f350462789869aef176c0f7860e9adb167452485609a8300140178d411ada25da6bacdcd0de535b66b68753139d35b619f8dc69ad7149c5b14d538a5215126a0c02f189e274269dc471195934be0d185cc95f315dc57c4d0d8bfe180c30e846c93bf277c1724d0b9a9a3712656c5310acd2fc61ea8da495df1bcc5f885c8944714bc42047f38a4e159a3c5c805109500be0028753005d0e76656859a86f718640adc6550bf900be0178dd115de25cc017839d067a0e843798893111a225c3ef87f310a21c841eb83d90e3a250c48982b302c235f42e682e9120e182c0e781d30fa21ea40d3815b1b1e0dea1cec943122623744b983a10566288c4e08da50de60f641eb8893111a225c3ef880514ea214451f82e5073a073c3c5816095df36740174a239b6e36923d6c6030f2722ac324402f805e228456b8c4f12ea34e44e646618bd21b52279c2cd144502d609a8586805f00142798c4f12ea00bc05a439f8cee272205ac33f128e245c39083d707b21c7459586e510fe21f44438ae1116221441cf85cd034e1ea43c98dcb0c1500be6278975005e02d457789c2816b25d419f8b6710fe2b844fc8543110e214405a8885102623844a389170e420f5c1ec86610e391de6020848c8cc30acc58a8677120e1de44e4875b0f5a19542f08d6d0cc2180a656c1970b41313e3a88004970734b46c54aef96ce21fc159852f1a822102524c169014a03721cfc72107ae0f64159839e941305a42b048e383e608521cfc161073e0b921b8c65d0e2d09ee371887d13ea2852017c00504f6238c1b8872107ae0f6401784f291d3073c173402f867a02fc4748b67005e221c4288d7c93f30acc1cf8b8291d3021c04180810ba6044c3cf884e805f02fc19e82b316ce02d443f888715022b8456e8a6705ce073c6568031005e043a13dc00504f6238e3a8897484f7001413d83718ea226ea13dc27b12860dc4696427b84f613ce3a889cc84f71c841eb83d904f634e444388511b161d4448b437195de34e213dc33f0dca288447140b5867e2922002c00506e2262405a897f12ca09ec27988a1113e22943f5885111d1241e1ec83d713c523a655287050e020e6c1d183a511d217340d089071a4625e415c8337142d241e1e783d5084a) (q (ReplayFast.packedGroup 6 0x149c3fb8c750e420f6c5818829109605842a34639804a18e446f48bf8ea6188c37e48bb8c4a3862012c1cf1c26009c014802511860eb417d4025918e01f4473800b0012001c012886b066a1b8c4428a1d0056002c0048007005207cc5d388770bc235c245bc7510e2520761ee80e9061d1fbe372877597a615aa012c025118e0cd4372887f154a1c04326802b0052186c3024025839e01f4473800b0012001c44183b3004a21b43a882ad16ce21f44438a7510a21c842e683cf1a8909c629b856080b71c842c383cf02660e4a012c8c7066a1b8c0048365039e0ecc46383350562384c02d8027004a21f44fa8271024e1dd420882a1083e0e4452e824c8eeb00240e783b3118e384c0128029043a07ac18683cf07220a2c10547238ea22cf2138c87d13ea073c1d988c7066a0ac4709800701ca0c3c1e783930326040a0e7c8c700fa232c0e7827100160024003887b11060024003800b174621cc19a8d5911cd09c600380090016073c441807d11ce231c3a78ba310e609c4199872284e3001c004800b039e220c13885830e9e016402e88bb0c7215d42da8d3c84e3231c00380090016073c4418ba310e61d3c1388333066222ec45f86390fde3302138c0070012002c0e788830e9e231c03e88b71092314c4698ba310e6232c3ba8271017e22ec1b487ef0dee187c00247ef805600a436486ed0c011e4633387128eeb0024003800b039e220c3a788c700fa239c31c886d0e47232c1ea82b90fdd18e60138025000e0da4098812d0356040a138c8e704e222ec2bb88cf0a83149c5ec42718012001c0058ba310e60f5415c852716d220a44fa8a16839f01f447388cb118e0f540058009000e073c6d28872839f384c013800b0012001c0148e4305f20bec43d832f02af0e6c555407d918e384c02d802700160024003802902ae1c8c0e7888304e20f3c1f383ef07e2092c03e85411186153617c840305f51506003800b001216f4424852f0a0e232c15c83a10a8221dc67386470baa19345144541857222d4456801b1b821e42257c3351b8d103621884ae84e31d2c00380090016073c44188c702ae1c8c206887b1c8e384c01580270e721b2c373887f10fa221c55288b110a220742e4887305621bcc42985410b7e16f403e82710a9a149c382801907362fdc2b0454d8012001c0058e470dce21f440e88730c7221fa2a0c0070012002c54088ad00362124671852f11a6210421c8566893b1fc4188440d8dae1d2439c41cf82ae231c3a281cf1c8e237c3ba8723000e245446381cf1c8e237c004800b174621cc19988bb1ca6391445f832f004a00a41f7820b082208720e7c8c702ae1c8c00389150e8a002c0048ba310e60ac424e887b039e14943658739079e0fbc1f8807d0b7a1504206886d01da30b45e7440d804e009457487150a9a04b4206812895d3009c01284070806049a24ec009000e002c5d1887305621d1402c805d0dae1ce41e783ef07e201f42de87ef1176347c72985b5080e1c520e7c009000e002c46381cf10da2ba4076802b004e002c0048007179e35fc61141cf8012001c0058ba310e6231c15887450e46055c015802718360f3c39c86c919ba2454373887f10fa2b84458849d039e01f41388e290c71308e2978e268c7322c415888b5115a006c2b4856701e203bc6b98dfa839f0024003800b174621cc1588745116a22b402c8027004a006c02e817d035616fc71f8129024e15a42b38b6306ca03bc43a886b0ae616d438a839b07660b8c46581cf0c7112763a2805900560094005800900ba001c28085bd109214bc5b18875093a15cc2da87150766339c71a4c1b8012001c0058ba310e60ac445a88ad004a006c01486e710fa27d4458830d061e07ac0fc81f303ee03c40778dfb117e159c1b2821d1c7e14c4150807d09e2279a391c157118e009c012800b0012001c014872310e60ac43a5873d079e0fbc1f88c1b1106308c43d81031c8e082c373887d13ea0c3418781f301da22fc45d8365043a10440934a858a522a1260dc74b0012001c005872310e6392c60d4e4f8d961cda725c3350662237c45f86d71981306e3a5873d07ce232c004800700161c8c4398dc71836237a5e5c0f10ad11c8e709802700520be417d872308061cf20abc8c71c96393c0ab88c3001600240038e5710f6207670980270016002400380291c8e0be417d835906b60eb4435886d11961b940f980ed057221f44fa83108ffb1d843fe83aa8e47384c013802905f2106417d4157918e392c72780090016001c72b887b066a0ac41f8817d0cea22d4456805900360174373887f110a21f45408a1d13ea22c45e588d31ca21c8c0ab85b516be368c2df88bb0356329440e8e59033d207665281ab02fa22d44568027004a002c004801b000e064c0a7812711960d9443581f30c2633f431cc3d11bf5055e004800b000e1b9c43e88b110fe2b841f880791c26016440e88830e221c541cd83b305ca02fc45d81ab0c72396c0ab856917c203942ea819f0e5e1b5272dc5bf0b3518e6005805d0c72132240ec17d16be2072391ce130e461b542ea88409ca30fc400580070d9615042df8e509797002c00480071cae21ec19a86e710fa22c433a8027004a2f3c2b488bb01ca06ac094800b0012001c43d83350dce21f44588885143a2f2c45d8573190e233a5e5cbcb10f9) (ReplayFast.packedGroup 6 0x23c04685eb0d7a19d431c8945193f1b845dfc88510fa28744588c868e531ca431c89450dc221f44588885143a023c0468c870cea2efa394c729186b186449a4bbf8e961aea451c8250a311ca6047808d0d721ca435f46398bc218e449a861d011e02242f1806f090a127c2f88bbe8c73178430b89410baa023c04684790c721af43a3894d0cee228c38e46398bc2185c5df8c35129201b403786950d3218e25dfc08f011a01b403786b90d7e1d1c34a4bab9162327a5b8c1510b412dbe3a789488fdb02340458b6e8c731b242ea808d01162dc44968e690c7224a41ae8ae3177e10ac21486f7124a0eb41e78623126224d415c87ed124215d449c85271bed1fb615c8337061a1fb450e8b7c8c732dc44968e690d922eac293893917c6347c49a8639124139a6046808903d607cc49283670c4a08925d5cb71125a0ac436485d5011a022c5d584290e720da43438921128221c441b8bce97572dc449682b105ae1bfc046808b00aa014c1e783e7079a10ac42087e9175534462978d110e4102ae05680ab0da9399e045808900d63992474c2b511d13996098812f0146040a530c08f01121b84442887d143a22c460b893514c224e4293856708de18642514c17916229d4475808f011a01fc459847916c615b44fe86c10a6614c433a86770d021c843088941031219546a88c170d71298630c8a609cc7166c6934e6181b2157272fc4a30fb61292509c44b1425197e32f84610c8614342244e5d87c239640b489ea9cb30d1417b4e57855a1ada72ac6d90c4a0d5437b48fb8d8a23ea729c705112620b456b87b30a8e0b6c3724e519316269c62489a08017002c1944e4b84921922721c2f905ea05d47214e47858a0bd41dac3b5076e0192722c2c70bca0be417a85ff0c0205d42758e4384da019271fc2d105a6222271bc3f9048e1a4c39f86c90c8938d671a859b0b3a130c0a78e0b048e0e4414a86449c6b38d41238e370b32130c1c9819d1c1538de32185a10a1e053c7054e35872e16643244e298d9a0e4c1cc817904c2019270aca3d116227f42b3856d0d021b0429885331c2927f651e88b113f9389e2bd8049093d36261ae8d8916d625e2711c821114938862f286029c3f14fc29e88889c3b13b40bc80649c3327bc1e587149c271d4c709842503520192709c7530556108a28acd4d0b92173428a81631405382e496800f001a00444444e058ea20ab435f452d8a5a0aec3ae4df980a2219c3294ddf8a6e38145a94dc19242003c008800d10d911162528445094132b62178cac947314942b34007800e28e251ac007146936be0038df89b4b001c6ef4835800e20d2695c0071a552c2e0038b0a9573001c55c432b800e0caa6c9c0071b2531fe0038c7e9af3001c6bc4cef800e33ba244c007091133ae0038cea99f7001c67d4073800e01ca665c007199533a60038ce891df001c4774071800e01c201cc007007101d600380748077001c01d403d800e00f2447c007111d2246003889098e3001c6384b17800e2c5a642c0071909216e003885a98db001c6364b51800e2d42584c00716112ab60038aac968f001c5a34a8f800e2a3a66bc00719ad28360038a0c945f001c5174065800e0192503c007140d27be00389ee9417001c5054d7382f205b41ca4d7190e221fa6acc0d70b0135162b980dc9a6313742634ce384c238da66cc25f049529de53b86e098a705bc2134c4782e606ba3c8c75107861e42621c33505622a62616c3591885308e0f882770c1d306e075856897ef001c01d8039055e0ac4159888910a61b6c6184bd987da2e8e1a683228017002c1934b818c4a1bf209ec13d147d2dfe3a18738967b064c07e4b1b8e3600122b1c2050526158a358c4250d621082581c0e516352ba628684849507121424f491581ca0f3c19348e787ee1ce246fc6db1681236e3a486f691a7149c2b548cb8b36231e287864291771a442de873e8057060c39040298e7e1a7439d401b8e9e1bda005c2910409001e00388df1a46006a004c6d906aa1d2458040078016002400388c710d6232c01580290dc621fc4428a1d1176234c2ea860d11b6181430c8e5491b72a940058009000e3882469c00b0012001c463886b11961b8c43f8aa50056388a45dc01b005600a433a88d30c06180445d86a711b619dc5c088e691a719d400d86c90bc2236c33b88e7119f1d2c5bf48cb9c260cbc19f8cd8918f006c1a68e1c8a5b0af42968840917700ac0148d70916b03b46bf48ad9a62030a408c5290a8d1e7e1cd83928ac70a2c32244758fd6311a238c24707f20e620e7c24d072d05860e98dae80fb11d42b3405d851e0e6202cc0bf15062daa012c5291c15006e0e780070012002c00d8883004a237c1d9874f0f21006e00480070016073c01288df118e01f4473816100360062013c7050736016a00dc009000e002c0148cd310e61bfc013857510da0ccc2b888cf05620164435801b109e224c4508d4d1afa1c14390871d074e387a00dc04101da22d4456801b0f3e1fac40887cb021e20741888de31bb615a4238809903da279202cc3671175009e02c802b004e01742af85630a6e16e2461c1f30c7311e455141618012001c0058029039e009446f8cd310e605844368e0d118d05860048007001600a40e7802511be334c439807d11ce231c15888ad0036041431c8577119e))))) (q (q (q (ReplayFast.packedGroup 6 0x11e430d8b9706f62f6c4a68a6b11621b6c2178b630a4a304a5edc6e91787221443e8a1d182d0dee49286df085e01b4197833f12520b0c30181df040a2f0c36d894d14c20dec2bc4bc3864a0ca41e783ed01ca25342b68a570e412e5e3268667172d2e6e33a8c070c1d2e5e0538948970f06e430040a79d62029c56ac35d1a461d4c38586d717b51c2e30b8a52814f2b54380889710a2224c416870b065e01bc036806b0a6a029c49c8d23125a0ccc4908e6f0aee24d45e38b951d012d866c68ac08e1701bc036806b0a6a251459986f317361c2a56acb6115aa2fe44a2806f00da01ac29a80a712721f2c5b58bbd124202cc49c808b01120da43f14ac3817e0ccc1724a7180a60384750479f88c61582053cb57128a2f8c49a8eab00de01b403589030a6a187c4f0808d0112029c23c879f0ac2118c5c3894d06ce29c41128e77108e082c36c8ac301ca39c42b64b8796ae25144f080a71d561e7c2b0855d00da187c217808d01121b5c36a8bc3170e082c1b38224970f023404481db038608823cfc61f0a7214ec42383671ced029e5ab89451d562e1c481842f00a603743cf853b014e2e5a5c3c61f1d651e7e4a6806f00da01ac7558b57128a240c29a805301ba0054538879e9587004c4a6806d1d562d5c4a2861f011a0224112820b064e0f3c52849038c3e02340448b868f3f24840598b57128a2f8c49a842f00a60b5c06e8a490a761b5436c892d05620ccc561847917ca240c49883cf0f3d3aee06c835f05f13ae6297858497370e6c5bc893094e329c44968ac312620b4c5cd4ac39d6e0f545614b8783ca2e1a75bc3a10e053ad61ac82f49d6715d41b58e669d573aac758cb5712893ab612c8257041d0dee21786db129a1b84442887d143a29d460b871d126a19dc234837b12813aae4928eab1d593abe47d8bce9d572f8c49a84791d522484047808d00da01ac03786171d561d4c69186f70d7a24b4197835d0cea07cc07685350c260ac442fc49d10bd3aae30b808f011a01b403786d70dd63aaa756c617011e0234036806f18aa1d4c755c6bf0d7a195434a4ea98aea3a9e30b893c9ccf399c37d493d8ea624f2752c6d70e92347a751c3ed06493a86045808900d6040c0934e9f81ca341274ec3b90e2d3a6e12486449d33004c0704e978dc22f4c6824a3988f228e23f6c3ad0fd93a5623e8cf49d271a1c3a58e9187ce1ce2746c0131d193a3e1e187450e293a360dc8c6c9d170ac41884e89907a1612743c3b30e2d2eee28c8bba9d0b0234045834d07c210825edc08d011601b4035842917b610aa65dc2b119753a0e00a80dc9d03149c73885669cff13542e94e7d91421f2c6bf4e7b8dda156a73cc225041639de0468089044e06e41124e758cae1c425f2ca1717ca33d25e1c42f0a9e118c5e14e738e4206242b44e71980620da733c6d91ccd39be045808900a604c409780a301c134561938d15064539b62938c3a9cd7161438084a70c9a190a734c1c10731398e29e86d4958b22c453a8ac4943314fc50c4e5383be0bea6fbc6830e3d30f622585fc985b228444f882d154a1514596c70108962cb25cdc2d1108d2cd6262859a8883110436a4a138bae18d2048c091108d22b63a887cc888f111c24247298196049a31cc71108121c5a2f8c5a7187910be21789490bc217c4047808d00da01bc33386b90d7e1d0c34a45f18c7225142f08941085e25242ea808f011a17ac3708885143a186449a84790c1a2ec433a894d0e861aea217c42f0be2015c02986ff0b7517c62178c3d0c72251417686d10d9e01bc02b85e10bc6179426488470b462fd405289310e521b8443f8885154a287438286f30be20e6c494855f05ee0d6c2c0472980de178c242808f011211a430c849e8aff05441cb442f8afe10bc49c86cf0ab618e44a286e1110a28742f8442f885e02cc3948639128a1b3c036806b00de015c2f085e30992166c6938855966a2042217c639128a1b4442a8921085e0cbc1a08343125224940f282f8885f215449087290afe1b3c2ae893900da01ac03780570bc6178421784c91cc52156045857f0d9e157449c8089026204a419780e50c722514372887f1502149c3f78a13178d15fe3948639128a1b3c036806b00de015c2f085e30bca1324423859b1a4e15fc49088ad127203342b08c2d10aa17c2456c9210a5e178c2f28847012217844a08639128a01fc4598b9b185a1b943ab887f15022a944388bc70e0a1c0426b8e3905be19444564c2d811a022c044806d065e049c07b892d04160ce419a8925185a24a25cdc639128a1754036806b00de02cc06588110eae14d44148e5305b22f822bfc5e30bca211c31c89450da20234044810517360cbc1a08343125224940f2822705f21884069857e973701ac036806f0d9e1ca402b85e10bc613242cd8d270a5e18e44a285e5108e015412689410da21b94217887f110a24e44388a1d0be2158405280d30a6a0ac4159892d12620f841cc45f18baa11a449a84790c1a19d42f8442f8a5218e44a286d10baa023c04686e50eae21fc44280b3017e2a045528a1d12521514382870109ae0e6c12d864d05f617bc0f286b9124a19d46bb860d085e2e6a600c1ef0eb91ca63948c0099bb1b44364834d064d17c6047808d0bda17c435c47298e5237dc49a808f0112178c30c85f119ba127a6fbc74b0e52) (ReplayFast.packedGroup 6 0x149c38e8cb90b9a2d7c6be872100560a043944c1780a600446eb4c158dc2265241cc19d1071303e3248643051e092a603c053001e0034008885297cb1b24398864297c7014c3438ce90c8e1ce42f48bdb851a092a5e2c0530b5616b46d788349787014c70c8710976705dc17b4bb19142213c38e8c75162a1a0c2e48c770e0a1c044f18e3b04b61d6a5d7c0530cce322c5854b9f80a611a46d985fd0c022424276826b00c92e061b3875317012e7600b84c104992e6e16982d110e52e5e00a80fc9293064c4a44b8582920e5a481c62712052de619d897896e70ffc1fe853496df1a3439b4b6187e20fbc29a4b3d8a4e0ae47264b1b833202c2318c4fd0c612b561ea82b906292a5e002897a899b133428c4a85845218d2538c98914d719dc4c14a6192f60ae44bc4a4789be1322519ce0f0e0127862d1859b02da054a4a6c05f0b7525260548152928b014c0068da4928305b449cc4e90b7524d610083249263149c62b86c708fa11ec3f88c24925b1a4c39c492980a6003c008800d1105249622584a09243011c1134903808e0892459c29300d7014c03544398d8210e2423c2d7108d21a61068b1a805f0b5c01744b38bce12ca3edc2b10fb516de029816900c916ce2d980610b6d14b6361852c908f08340024833806a37ea3f3c021173d00be38d802e8cbf00cc6a844b38966197a3f1c2b315091f6e1998bc48e53020c60a454f8a1e339a251c5d7176110be2f48e4a85db0d3471842798596379a053c6d704f1023e2f18d42811b0a2c6cb408b838e338a044c1bb19b101fe25084ff094901be0548b3c80db014c519406b801e35e202ac1e90c05014e037806d00d6014c29a807f126a02244a2861d00aa022c4908333125a235c5b78089128a01bc036806b00a614d402a808b12420ccc49686d900fe24d41978be3127218744348829105a22c444986f316c224c2045c055065e01fc49a8089128a18742bb8e6680ab01bc036806b00a614d403f8935011225145f189390c3a10bc02a835106d224b449082b1017e022c4a480a70c9a17fc2fe81cd089635845ad408b80de01b403580530a6a02244a2805506a224b41588369124201fc49a8be31272022c1cd8bc4811702244a2874f13c21c5202ac08f00fe24d404489450c3a023404582ed00aa25243a78baf076610aa02ac06f00da01ac0298535125a0ac403f893517c624e430e842f00aa029c434864d106617fc54b81cd03d22d6c0098a7112410bb60448d231289023e04489451a4602244a283670fb5022603f893505da2494310808912722e5c251408980fe24d417689250c4202240478948811301fc49a862100de01b403580530a6a02340458089014e1934370887f10fa2a045528ae113ea153c394892d05621f8c4908365044e08940e681eb05ce02cc3f387e48fc701bc036806b00a614d405f8b5b0a96073422586048fb701fc49a8621011a02240368e788e5301bc036806b00a614d4379893117ba3a122a7c06f00da01ac02985350dc221fc55286f312622f745bc42ed85da303c4a4854f10fe2a04434454f80de01b403580531a7214d2251c07f126a10bc588408f811e02345cb87510d7d0dee234856080a7014c0ef82ed0a9d014e029807f126a211c22e82ed06f5014e56a894500a6128c492834312420ce4496832f0116022407b87288947014c197807f126a023404481e50c42089a029c07f126a014c52389490c3a21a441488b117c624e46bf80e5085e029c32685ff03be17f42938903011e0224036806f0fb60814251857712422f3c5d945f185720c42029c05305db01fc61a4057868a3a8a029c94500fe24d4029894d14c20dec234845d12721f8c2be8b9d0a4e211c1ad86e503be2c844594053928a10bc17680531d1e2524549886880a701fc49a84690896014c02b85f10b751f8e4a289390116022453086e50afa21f41ad80cb11621f8a475c0b305ed21a6053864d00fe24d421785fd10d211a449c48b3885e18046c782f890d310bc053864d187a2f1a407c01303be31b23f6c0b30a951d5616886d480ff2e5c03f808f011a185c628454f885e2e5c2ff41bd83e6175c40740918a9e1b5203fc869125206f45b98463173a1d544a480a70c9a2514535842f11d6023c046807f00da0154459874b0d761afc3f68675180e1a1c2fc861b1262093c4a089250c9e1944370887f110a2a9450e8d410c1a2e6c6bb877308e607ac50081cb01212dce4a281bd089639b449c475594d61d544a24b41878622da535c94d128a2f0c3704869928a0b5c43489490eaa2e5c4a4808f011a01b403787510d761afc30d8c4f0d2a24c41d98a5c8eab06f422587550be22e5c53445f18be21b9449c887f149f2a045e34869928a023c04680a70c9a21a43a58b8518661aea434c94510d225144a68925067e2f6a434c94d0dc221f453a80a70c9a023c046861b17ce1ae2342ca4f0af506f60de837b885e0bb65cb85fc837b06f45b942778db60b2c1fb8324837b11e4217861b172e24940de892d06722f6c30181cd0dd207cc47588b3110a21f45598a1d13ea22c430886130d821b0c2eb85db1b4209dc3428e0310d106f65cb861b08f2121c217806d00d601bc1bd8bdb129a1b6c53585350dce21fc5528ae10c0607340de88ab17ca25243a18a6905da2d025f2ca3f12622f746f34a6b890e)) (q (ReplayFast.packedGroup 6 0x3cde0ce819516a5124e1278017092617942fc8f37001e053c0ce859f18b612f478e4f3785a20a4479ac24303953cce1fc83fb001d3cc66ae882b1891124e127861909253cbe0028d0313453cb614a828d0c893cae794872111422b5c681897310d2268a794c977139e262419f8977139e10ec4cc4493802e11b42f285f900c213742498f21833a06542cf44938026003c0368153051a168436981ca89030ffc1fe800e863b05a40a9424f80f2120403d8f2108020b342498537002617942fc8f290a0e143c32186171bbe0c740a9805f049d3ca629b8cd10a6e01e403d84010bca0b340098ddf0daa054c36c805f049e0c72793c00513493c9653a8d5c96fb2df44d94f21892614dc240807b00f2004c2de89ed0b36377c284815300be093c7904f2385662b3a790c5370bf2179430d8f1f0d9a1d2c39b4f1f8daa072c36d82088927005c24984b51e3b18642364f1b8bae183a249c61709253c6654787169e2f3a14782c34505e93c0e293899c892701e4240807b0926100416685f90bca005c00983cf08961864236806100c6054c2cf85a10a1e14947798f0d049e1c840e588a103d63c12249c5f90bca120403d8079002e004c2de8f030b36054c369806100be11b424984990c421444348824f03960fb41044f038b7a167a240c07b05a212046ef8537071a17942fc861b1e053c5623c84a29e27103c20586ba9e230d6c70044818c2e112c2f2848105a20f3c1f086dd0daa14947868f0f8e4222844168ad70dc215144dc4f0d939e30ec4de44818c3216f43468480863b1b540e5831d0db93c2e17d8de501bd3c260f98e4c9c8f0d847234f078c2611e44d64e078cee381a782c7cb0ace11e472689ac9e07072c104831d0da93c064e88e4d13913bfe5e389bc9dfb1b7436a4ef9856210ea240c01708da137427184810a210ef61de80649def125c271846c98170cbc19a83291c152b1e0308011001a00dc0b9816d02ee05e4605887f154a3bf45638d9310a5302e4a286cd0dca0cbc17b81271ded2b1e563800d002201ac4a28efd0de60c8c1a28872958f05dc0bc800d00221b347058ac71df2214c37282b910fe21f455289f50de621cc17b835b06b23704605886a9dfb05e40bb800d00221b3477e831705ee14d437983e110a53bf60bb8179158e00440068e0b1df20f3c366885305721bcc43982f708760d6460b4ac780220034705817702f23be4372816d00c2364c56383e71d852b1e0b680611b260f3c5634efb93ce0c3277cc6cd065e0cd417b88729def37045b385349deb13b43214ef380ca12f46744b85858a191432c885b076a2e12778c19903260e62777c1930152040a776c06100c60f3259ac53d16693bae1e883d313c53ba60f2835905f93b9e0f8867b0c1d2f360f78bcc9d87003c7614ee5941a0f142d6888b07c2053c2118427069e06ba771c3c91a9d3abe41b87e91d5d3b8629b8ddf18b6168276fceb105f53a3e0328e851d1d3b762748e849db70b045f04ed98da20be2699c1351a652d463a18b509daf065c165839910720984126437987423adc3fc83789dab1e8c09d4ed394d21c541e38b089da30d3c1914b7f8d1e2dfa06ec55f12120372767c2a104393b3607c83229d8b0d4c02681289d833b047624ecb87c20e4a764c4a708913b1e25385849d8b067428782951d87003400888789d83143c0ce8295001d031e500844f018d2b7e1f5806d05860d141f4894506512a1654283908ee3178c62740458ee20112087c34300821ba456f810e9d7f0d0c0208a5e9d7b077c17c4eb387ee1cfa758c2c9058e21e2755c52718ad3a8e1a78ac0983f19dc60f47758a4e1dd43704ea198ca1ce434689449d1f035417b4e8587820efc0324e818a521d5a737ce6f0b3939e629b8b531cdf166c0a484bd00c91dfe1dd877e9c8b18a42b883550df52d465a88e451cdd39de2b8862318a939be38987110b5e350a733c1db0c01393633b8767174d392e3a78d2a9c8f076417a4e458cda350a721c46b1c63077c3014e298d1a003a122c245001d389e1d883af00c9387615888709c330ef41dd80649c2712a45014dfb9bce2d441dd8c709bd70f9c1c84de78e86317a6ebc3e10649375611e83909b5f1a24345800c9b4b36942f385e910d536963218649051e1a2460b405380a6384a6cbc0531c39364e0298e289b1f014c7214d7980a6391a6b0c0531c4d35460298e44800f014c0034a3580a628d26a1c0531b5d20d602988349a57014c6954b0b80a62c2a55cc05315710cae029832a9a73014c6c94c7f80a631fa677c05319dd1226029848899d7014c6754cfb80a633ea674c05319d1003e029800e801b014c006401180a60042448c053112131c60298c70962f014c58b4c8580a6321242dc05310b52d460298b509613014c5844aad80a62ab25a3c053168d2a3e0298a8e99af014c66b4a0d80a6283251bc053146d28be0298a2e8093014c024404b80a6012a032c05300c9281e0298a0693df014c4f74a0b80a6282a673c25b0ff9338e02985a90b4a019266cc0d902e205cc70086d30ab930d61a48c3498db014c0088dd498bb014c2de85bf18b9314639c88b30659313e02981e51bd618042758e42947b28f44fa8ba10d860c4261ec6c90d962e7a1dac053076930d60298a351c0130ce136826b05f93096370888710a221f453a887f154a) (q (ReplayFast.packedGroup 6 0xe0451a846308ba005c0de819d015e17e4274844b080628342e3807b04a22d1c547841304dd100e00a83cf0c3629ec359840294f706747a246b385861abc3594381946a0e040de4a358c2e29ec0578f79037a06742fc84e9079e171c2818a350c36100a53dc0af1ef2338c0de85bd09321cd43968db0942b149c4dd463980e618e20dec0af037a005429e8f36880b20b456b84048d673d5435980df06920bd45998bdd129339b44dd46b39e860bec19786e310fe21f45528a7517ba27246ae89d08d5f05dc0bc82fa8a0701e47b24407868e3d0a0dec1bd015e3de42ac85370bf213a41e7861b0c2e100c7ac854d049e0b1c7b54403800a26844d18969134e25ec33b833f14f509ee0768954837b02bc2f68f790a6e3c9439885a719c615642d484690bf20f3c30d8617009a3c8428984990a061acc357807b09fa1cdc2d186cd02a625242a6801304a209bc1cd84070806049c0de8d01142a09ea790cce30a6e0fbc7918f209e4b0ff436d8f249ef302bc7bbc61916953dd620480051ee726747818c3a9e2f0b0c78b4f71980e14d40178ec29edf1d145a34a9395262f1a50ac705142a224a7b6c3491e853c967908f250da93dae7a385a2999f143c008423f847e003c2f48cce9ed302c4038427b934a265c4e6827b12e928563f58ad70dc6268c4b98a1513293d9e74282f69ecb01ec2004f37887e3592792c2cd059e01d2791c74b0d1a36c2790c73118b600346b2c24f0b451cc603c819518b6168a202c6e1178e26e21c0c19d0b7a0fbc008424f82da06540a940af849e02bc20285ed0bf23cb46b284631e6e1cc41c08b7100ea171a1c0ce7916a609041c086450e671a8413747318a6e1cc439a87330c8a0e2436a47318a6e39e45a98241071619143988b229acb02bc2f68f2d080a093c1e78f251aca06745b88f210c3a11747954f219aca067420280af0bda3cb4792824f079e3d84790850f0022185c7914d65815e10147af8d649ec70ed417d4f498ed62c92792c3e708093c8632186470d9e0e342d04d658b36167c367838d0c9110162028463049e3cdc05785ed1e5a17e42358d650a9e003460383cf1e42100443c8a350a6a3c8c30f802e9e4700347954f21880a3cdc05785ed1e5a093c2fc846308d635942a7872d0e6a191424c824b04ba1aea6b2c5371e5a0f3c5a9859b19a204cc0a984c310a6017c0b58bdb0e2e191444186750d0e100443c8a350a6a35947914405815e17b4796824f089610140ce854f00220a1c30e819d0c73003463680110c71101605785ed1e5a093c2258b35050e1874790840519a314fc668800c9e430654038853f0b39101600c8e6d10f50a1e7b0846d00c6303a057c24f015e17b41e7828708c614dc7708e1d02a20e2c36a87330c2e3caa143c617049e17e405782871e420f3c2028f2516e23d1c795853d08c216841c6838102920194155826e9e5721ec58688789e4b286470e853d10f621e443b86e11e4a21f270eca191e8e166a143c07b051a0a1c2498c5b166e16840398381029211847ab4b71801a141c59bc53f16e11016790844b07f210142de8c5d0022003431cce6d003110161fb83f91e42112c50c8f471e7e166c2cf8e0b002231b429286d30702006443b86e110fe2cdc05982fb1c3a14d2057c6390c2e10142358463015e3c842fc824f079e186c7a4840100e63cac7acce8517db0b245f64f49815e186c202846b08d217e41e78a351e961c844508ad7079e1b847aa4a3585860d1451a82f4880b185c2024acf9392265c624897486f30acc1bc4405815e101436e8ace9e573cac0028c6112f52b3e12780af080a2b3c7908f449ca3149c60f41bd938e26bc4b98995037a257a567cf210802124c2f68f48944339444b44405815e3c842fc83cf080a1b2c36c83170c323d842d08133063a3d0c7aa86e110fe21f43fa8a750e42269c4e88f231311101630b84048813268c4e7886912e510162fc80af1442093c20285ed0c32186c20485250a7a14fc43c8877183e21d2204cf61079e1b5415785a1026600147aa8acf134910161618adf068a0bd42878501080a102435d4a219e4217e41278f630da614f429f8f5910a621ec00c8883007600e443983a105660ca4510834f10d93d8e2f6824f1e913d8626e843f08d93d6678b834509ba3d0c18e859e815f093c7ac853708d63b8405787310e661c9c2cd8c5b09fa3d1c0a38db100c902be790831d07da17e42f6824f1e921b542de8735015e126416a8e851eb73c4c17e4f5987de3c842f68f5b1eb21ccc2cd8f5f89ba10fc78e4f5d9d0a0bea7adc5250a7a14fc79e80190c2e112c61d8c6c9eb33c842258f490daa16f41578011001a21dc00c85270bae2a265448bc69eaf09bc0324f55939e271c4d78d5d08f220ac2514f53803a22e27a8cf03179e25527a7c019187621ea790c07918b63c827a6c5d713b93d2e00289a694cf299c4644f498daa16742cd80af1e8f316c21f80749e8b100403d85c69e870b0c17c44759392265c4c389610cee11d465d4f4193320cd44c444998932138c2914b3f85862cfa79fc5bd0b363cf629e853f00e93cee23c8eaa863b029418e44938a7a14fc039424f849e124c79b800f051a0a5429b85e508d211ac3228c5b0b36003c79d85c6959f1b8443f887d0fea29d439089a7159e262279dc287052a1cb479cc5230d75) (ReplayFast.packedGroup 6 0x22c2258b73850e2dcc3708b7d938e26bc72889b896e721fc43e8a8114ea1c7433b8bc7136d28d60358945064528867428eb4815302a401c46b192ee26640f9854d939e272c37085d7110a28745be4245848a1b84442887d143a29d45108b2b062f0c5c38e428784763c32122c9a316e63d5211dc5271379022e0e785f90bda186c122853711960a1c045823b0d1636bc705800f180e3b0c60b851710f5022e14385ed048a14dc23581cf0c3618642fc80af00ee05f478786451e4a2d4c0c8819b0dba1b5451a82af0116071c79780050d6201c42a6887f10fa221c4648901125e268c4cd8969134a25ec4d3898b065e094c5528a7510a210ec1ed8cb91a153c3e29b839d0cea1a8434e8f0f16a6064421384291d0a0cbc797800510fa3e444d14f0f83163d5c2148e85065e00144d18a8d134d0a1e2f682450a6e232c23581cf0c3617e41438f171e1e08ee3228f3704763e6a787c68b1b5e301c60b8d17908e14d211dcf7b19de08ec0a9428785fe091423581cf0c3618642fc817d1e2e00144648901125e268c4cd896912f6269c370833f08f221f45468e1511621a0c3408d171b91091630c81cf0bda02bc2258f61050e190c32481c10d1209140e38f31073a14947868f831e1d3cc61ce86cb1e623e641964f579e4a050c31f8f569f37171c5a948cb8986232a14ec29d04dd145e15c83390a2d2e8e01c803b17453e660cd859e918f130c4634f9785860d1c17a4f0f9e1e268a7cac26707993e4e38289d09f232a344d9847913f93e362ce85a10b7a316a7c4cbcf12b9073e72d81ce9efb2f1c4bf4e5b8b7e01e405780290d96396c2ce84dd18b61a1c7924f5b801a051c7ad806498831a1c39e4a6594ca2302398c9fd10f9073e3988537188227b424c85f90bda1a1c79b8645039e3df45a987250d760aac152824a9efb1a1c3228f371ef63df467741cf98821a1c05781ce8f0305ac3c04c418e6211a430d85371dc217e42f680af1f1216f424c8c410db61c9439786bb1f1a051c1528c5d182e003c70586e110ea21dc2eb84791f1f221450e8ba09f1b33bc14f815298831b54620816b02ce3e2e3a584270d421ce27c4c5370b361d2c7bc4f7f88f22e827bacb6313191cc60578f750a7e1b2c7bf844b0b7a18e4398800e9f0f11e42eb8f858572315a7c1c6e110fa22c461d8f8196c626a27bfc6cb0051314e0ba8c529efb3d6c0a94f7b80be051c039824a8c7316f431c4f7998b63d142de873c9eeb17b430c8f6108da166c2d0806109c616f40a98c410d1e1b5439281bc9ed70ae44ca4f6981de20ca7a8cf511315028e05180389e1f26541ea8f0e9ecb190c14786489ec70cd41a089528a9b01dc032824b01a215343224ab79376261c55b89609eb71a4c11d86449e8b142462d4f439d0a08ec12f800d1d86301c7ae82fd1e2e21ec43582af065e145c4444f378bd209143224f258286053479280649e63064c0a6832d038201c2794c59b1aca1682792cd8300e13c865b189b094c331845304203864e0c9401c82031289373e1ea898e9acb065c18e4d3988f6159a667c8fb0c212dce1ea899495c726941ea899693ef27dc50b47318d1e073e3a58738837b0a9435d4153801a054a094c35d05ed02be30b8cd7015e13a409481bd087e10f429e8ab10e56118c398861b08ba17e400b83cf0b76017c0a4817702f2100c0e7854f0e42228456b8d031ea9073e1f982cb039d1cc629e83f90e62004428085a302da16ea558c443087e14f43248f2d13b20e342d1819d199d29ee12086488e630fe41fd80110b7a1a3428841bd8c3606f2395c19d0e6106f60578f79037a338c2ac812909d20f3c2fc840307c20ebc155826f0482153c39589c712e63cc44ca472b9a02340c43e8a750e3e29ac6ae89711df2264a2a7c99913120ac4794454d8da217a47b444818d0e1912201c2c51ec50c5e33b8992847f28341dd8d38837b0f9c094c0af0bda06f4796823f0c2e04a216ac98b12d225ec4cd88c312a908fe00b84030a9e06740084129815e04a429b8f76825308fc0de85ed1e5a17e405783cf05aa11a42ac8553062e10040cc818f0902186c02680050252262c4d1896912f633cc77c4481946a1b342a64317862e186c1e78005134625a44d38dcf12f50c5e60983171e850b562fc85ed09d2112c5a5862105aa10047ba86dd14690b5678b8f74847f06f42f68f2d0bf202bc274872b0806120468686d70a6e16a42a98ce30daa0fb445983f1047e0b52459c6d70e922b8a395c5910e6a190a2cac9a30de62612240c0af037a100c2f68f2d090214dc2d485a719c616541f683f1047e0b5436a8be509862d84603800d12520e845ba887a85ab0b546208ab10019165605781bd0806120467185590bda06f42fc86870c861914261826109323d6a201c53d080512060de85ed1e5a17e405784e908962d2c310872b14f61b2c369853f0b2a190c348848104120fc45b0800f1ac912061ff8b73090222cc6b2c94518da302c5e2ca93003129ee79684e907da0fc47b785bb02da168c261800d0a6a31b46038e0b095e24a2395c3cf14f62f1436985950d5e190c32485bb00ca1cac1308a5c978b1acc36a85c5055e0b2443d886b11122d1e19c843a94f71b3439386af178a16ea51ac6d50b8a0b2403846b38db6304a201c015098a35920dec61703790e063a78b46837b)))) (q (q (ReplayFast.packedGroup 6 0xa1c236853d1282168a221cf1b1e0d022e30b808a853b100c162825f1e9d02be34389d88117094c23186ef08d202bc221808b0bf217b467185a9050e13a4014861b0db6364c0a88597029e29ec14e48c78bae184214ecf0f09320a7433a868d047a31b443a88770bae2c945398d028887094c67184e9015e17e4231808b0dde110c24cc2ab1cb5110e231861b19c614dc274823d0482110c6c9815110f621dc43988791e862ee2221cdaf05a633b2130c2610c910a1e30b8443050e2dc446385bd0b7e12647ab48c7889611745b9444388c62dc2202ce2707290a1e5b8844304a6164422589d9118e3d9433a801118ce16fc143871d080a2282633cb7104a616442218f65118e00444ff8ce304ba09840c880af18ce109a5b8c253015e022c5b884e91e3a13a42c98d930b1e338c6f682d30c3636be2348ced05a20b2c71f887710f621ac43a85d71b5d2f167c786e096e3094c057808b0dde16442258b711f321b4416982cb173638fc324887b066a09046718bc49f3313a42c98d930b1e33b27c8c9a51362265c4dd8f8388f20ae47554f7d858a0eb41ae8f7b87220a0c211429d9c4e0a740324de7854a109a129c61704a610fc29e8de70b353dde156834d08413dce4d689711d7e25727aec339131d2e464c78b9112b1379e6f385bd0932094c29e843f073a3d5e0de80109e3f3c7c4d64f4f876a0e4214ec2390539379e129843f088636946f34f49982226b44f98f1f9ad626da785c5010a1e1aea72dce2704dd379e225845d08c62dca6eac8a10bae3d226d2c53d073a232c7b2801099db17b436a4ccb8dae1d1c6324ca1971625c25d4cf091111094e30b825296e310bc2cc88ec8c831b442cc864095eb3ad47798be71d851cce1688ca084a7186c2fc85ed0e66094c785808b0dde02bc5d4861915ea0b441248cb103952bd64658af516e216641c982d319952dc659b839d0c86369443d887310f219d46854af58d0e16fc5b886431e6e21ec43588750b3211e43708af5110a21f44448a1d11622e843608b62975317b439982531e16022c37780af19da375426e859911da2ea46dac2d305960e0c43d88791a0236d43224ba99baa16645d44dd58b4236a61c3864899db17b404586870c8a09041d88ef291db0b444764ba9873209046ea4b718b7e0b4c0a8847116e11cce04582531e1639bc12085ed0c8a17e4399825301163c2c1d78e6e850b19dc4b841bd8d1e1d2c0de42538bda17e4129861b050a18640458f0b05a202bc6d48ba90b4233b40a4844b19de2dca6d4c2d119da3002142c08b1e160b4436a8e5b1b5216f43928499050936a6168859b1802316c11e807b1e3d30062cd859d09ba18e60a4806484a717e42f68f0b01161bbc057844b1c3a2ea459b85a1073a21ec439887702923d0c30d861910d621d46d4887b0bae210c401802d1bce2fdc44186e508f218e4442888715ae315c6778a1d10a231dc299853104a618446a68c010eed3d0e01c803b065e0cd419188889e17185c7854b299652234279ac8610c693c2e29f85370a4a112c7a785370c323d84045844b085e2dcc29b861908da138c2fc86d30d961b3c04580af1cb600a43a585bd050937561d8806499db0ebc6ea4ca7847a0192476c24907311bbe04580af058a33b437784e90ab2338c1da8ca708051bbe6768537011623b416285ed0bf211ac36a86ef1af123b60458ced11da155c7854f31858a0eb47884f0b8bf23b7e235840291db022c6768537015e3a74730855d01b6034c05982c50bda17e4234846b0c3633bc6bc83b504a60cbc1c8823d048221ec43a802d1006210c441886d10d621dc37485d70082043c442888715ae204c50e8add0fa6376c77388ed022536a65dc887899db3ddc6d44285801e3b7c67682850d753b7e79a800e9b5317e404580af1b522cdc30c846d00c20b141d68f0a9d6b1a1c7794da9858a13741da85f907222b4c20181510b6e090411e8f4699b701ec66d44918146002a045c6170115091629b8f291dc2316c03c831c8117022c12285a71eed0916122808b09d217e422586190c362d2c2ac8491134600147ac8f5d058e21ea248cce304a61b8443f888510fa221c552881314ea214424882ab1d6a00147a588c91202266c4d287050e3a1c843418da90a293ad67ac8e851e2e3d7476f826f058e01c403a8f431d69342e19f8a8c848b02bc045824508d2338c2ac85a90a6e13a42fc85ed1e6226bc4e684790c3625cc7ab899503e63c3c33a8d0b0c263a1442b8595954a16527abc6db00521b5462e82cd059e01ca798c0af011609142348ce30ab216a427485f90c361b8443f8885154a287478786750d0e342c5ee8f0d93622c9c4e44d0b85561d2c213842304de342c78682511e5f06ac1b64f0f8e9636c439e85010931094634786870d1a003c1284f0d869e33c446f4d0b9eba0d6c3668cf10051091627485f9089616ec12289cd13722f1c41688930b2a1abc1638949859221ea122c17902ee3dcc370894910fe2a0455286f31efa1abc17e82c705920cbc5e2408b99ae022a0e7c65f0c21022e0e7808b0c32186c68582450d613ad6370887d14ea2e2c75a4daf867211e46d7482b989220ac4f44eb5934225c428b89929b5f3e3c3734d0b839e186c30c808b0bf2342c2358f170e6300144d189a11336269c37084790cee1cc2685c1cf0c32) (ReplayFast.packedGroup 6 0x2c460983191ecd29e62f08655181e12f40328f73098a211c0678147058629e4609484780e2211a53cc0b111ef0c6467b484780e60d1451a47ef8a7e051c067877588f21dd40584409981e131420486dd0fde145c435853f1871153629b854c8fdf387c61c88888a9b036c5b8440990a614fc1648efc8537073c30d8409039e07c432a86190c3617d43f7854d0dc221fc552829b12ea1bcc4b2429b8dc2178414d88468eeb03943ba437787420acc1bb4847910a21f453c8a1d14ea22c41e783d9108e249c460897d08f22c9458a8c8d0c26176407281eb0cbe0c8c073834f12a115362f08d0310fa29d42a647ef8bc225a44bd829b1a151f663c186b18bb6380a354c33f068625422a6c29b13d2259c4238978853719d447b40eb868603ac63d41f18d52073c30c861b1e3a273c4d389d1139625dc4d986b10a9a07c4370887f110a21f45528ab3143a22c459386790e0a0b0c1cd83a3074a0d1417a82f7039a079c059829b0fb2258c700823b16c51f66075810e8537246c472894b13c601a43ad87d909960a6c747821712c51cc64b48339131517d62fa808a8d53073c30d86190e6117de50e899b1e2a26821b6ce2716f90bbe1d782630721073e17785f70caa186c30c866b0cd22c5c35386a90292389c3f78b7d06da27ac1e786b1039e3d525bec2cb1d950db6713814906da06741f18b7d0a6e338c2d08ddf002213225becb7d0d611fbe0a487ef1af227ac78b832f079e1ac45648f548fdf052453987ee86db108c21381ad06d929ce6718b52897f0a5c2f786c9075a37944f583211f15124e23c8b630c22149c129429787ce17942f186d10d92186430d80290b7a16fc3a58c650e723a8429a820518ba003433a8c0b0dce21dc43a8a73164d023e17783e70116180c14b81df03ce023c30c82ef075a0b146d7839102a205241268c6d00ca124c03984b90906112214bc08b0c06023c30d82ef177e1d2c0f488ab07ce06e41688399029e0a5c00785bd097d0a5e34782a5052d2efe30d88ab0c320bbc132826903ba15fc13c8c6d16e61d2c5df4b73879e0fe41fd8b7298db3be479f4b739c1631b460b8b730a692efe45582790afe1a7c1c88dbd032e1b347858c650e72382c6368c17002219d419c86e7177e21d25b7c5bd16dd023e177874b011d164e23c89b0897f1a3439e408f8116180c177808f03ce077c1d682c51b5e164c1f383910e7a1a3c126408f8c360bbc455808f03d20b4425f817900ca0f9c2728399037a164c0a78e290e7912fe1688dea811f186c45582ef04ca09a40ee894d0afe09e477983cf07f20fec63380110d1a12fc35d84ff011d3bce455869f0b2636f61c886cd005136d62f0861b0d3a22ac322423f847e1c42177ccd705dd15fe169857e915322a438f4b7199c6158257ac2c502a236f450c4ad382a228646f683930b46338c0bc8a3989be16ea2c7c2290721153e045860285df022c30d86191eae17847b98e2b05de3b0c4e789b3029e153c0ce88ed0dc211e443e88b113fa2d8c33a85250476191447782410c063d240f4454f8bc23dcc7158ec31f1e17847b98e2b1d86053c2a788ed15e9153e1e783f50a9d0bbe7ab85e11c563dcc30d808b1472163c783814f033a066c476820516e20b1456986031bda0bba5b8c19d15eb180c34fc8ab16e207a22c7ca391eae1784715861b011636d4162860303ce077c1028af5033a066c41c82ef876e0ed41778ef3097a0c8c34f84ef0dba163c36a4af58bc238ac7b98011001a3cac1e786e110fa29d457a8149076e2b4a7cdc35b1d1d36d62f08e2b1ee623cc6da4f99942a3c826dac9ff0c8a192433a85991f32067470d88ed1b6a0e627ccc00f001a14d4685886a94733d5c2f08e2b1ee6186c0458a391e0e3e647c7c2c50c06079c0ef8f8e9f3317847b98e2b1e0e180c0a788ab13fe3e640f483e511d93e6613481dd072e0b4c43d4f07801a31b251ccf570bc218640458f070c06079c0ef82c514723e3e7c7853d0a7e01c27c7c14f164639bc2d186dd097a0fd46c94a398bc238ac1628f731252004400688750dc221f453a88b1147217845918e6f158e2bd2783cf570bc238ac7b986190c36022c2f086e10c06221450e88ab13fe1914324867514f20f3c7c78f07029e1b4c1cc4f07897a22ac7c7814f0b3a3c1c6b985ba9f1f22ac007800d03d221ac43a847904d2184c1c881f31c7f0b2c71f4e2b8d1638aa7b9c4c30d12190a7abcf1d0c3226cc30d8977139e272c472894b0d62153423c8c7d03d61b84072887d116227f469d8b630cf214cc32f80eb12c63b461f08ed09bcf0f8c6f34d8b874e362a7a7c3a70e093c7630c861b1e393d262ad856101b2160278ec1cf135e271c787c6771bab375438e41cf8dc221f44588a75110a2874608893f11b226b44b8872108f22c5463e8b631a7606243608533039d1f5630587d505353c1e5a9839504d2338a5afc28b06451fbe5be89bd139e1ac44bb854d1366262411d83e1067e07ac23c87ef16be0394768896296fb3d245be4ef9897e01d272dc4bf00212536031894c9b7b168c26f83b51b5f2b4c1cb828d049933b64b8899303e63dca633c873111221ec4358b7386723be25b8c269072927662f185e50071250629e8011029e168a377c16d0b45022e66b808a850f36f4032425392da07cc4c7408b811618647b0825309d2)) (q (ReplayFast.packedGroup 6 0x191479b8db104df06f412542518b7e16f40b38251139225d44d889290bae11e434788cf178a265a128c5370b7e16f4370887f110e2a9442886a11e9215345948ce30b4a2c5c15583bf0a4609bc12886ba8d431c1438085c91e5a193428981bc8c8319d4347800d001e0044643887482cf14dc2f086870caa191447781668317175c24941679e9223ca063c1cf1ede186430d85f5039e031c01486c90d961b6c7e4873d0d2e1a3c35086870d1a1904593873d0d1a1a3c36d8a3882a7062c0b3815294731b2c370887f154a2efc5ee842708460d6c190859d0b4605cc51c4bbf8dc221fc552870507362efc79646418c822c9e37089a513922c9c4ba46418c062ca4370887f154a32f45a982710ab60c74524818b0c8132f62d485a517ba2edc5dfc4271e5e108a594c1e719c63d22063c61b0bea073c7e48f23018e26944e489750dc23ec4593c5d711fe265a127c5d711fd031e65e81cf1f920f3c30c861b0bea15e43708885143a093c79188df07e20fbc59386cb1652167418e82d70dc221fc5528705018e0e6c1978fa896531b3436582d70dc221fc552894d0e0a0e6c063832f19e63ea4747831d0877137c2d140c78dc222144098fbb16521b8443f8aa50e021c1412d887d13ea221450e8a810876193c2eb8bbf167a2a4c71c8bbd13ba1ddc3b987fd057e0ae4160878d018e263259ec99d04a633f44c7443b967a25c44c986c308752c9e5b78737001a003c008867510ee2c9c43a424f8c32186c2fa824f11be1b8443e89f51a0229841f783f11e4621fc552804d0e021c143268f2d0d1a2dbc72786c90b36180c27e81cd0d763c4c2088e6519da3f2c2938870849f3c8c370887d13ea21fc552804d129a1c04382864d11be0fc41f78a611a023cb43468b6f1c9e1b2430181cd03d2004c12785a309fa1aec78984111cca33b47a68fcb84a62e42796c5350742301a791c6870caa3cb265ec5f50a6e3f1c2d48ce30b4a073c2fa86e1110e214458b8fcb07e20fbc5db8cbd1e453f2e3438f2c9f931d2c0e74c35858630d27e3cb5304e2065418e4f2d8bc23cb43228fc58112180a320c123085111c632086a710b605242384641848e1a3c1fc8e2b0c82191a377c4c31f8a1bbc4f64fc590b63dca7e1c1951b7d3f0636d83ff07fa2dbc7834b3d936e1b844d08b3d132531461658c509f7f0d141f68a350d1e233a47fc87d13ea221450e887f067207cc15c88fe919f1b6c4674fbd857221042988a1f18f92e3647088df0e7a265c1e78b8c9f7737844994c5187ee1b6c7508c509f5b0fdc7d64fb993ce184257aca19129a2bd2184c61106122f82759c6db1d653ede2938f569f6b266c7818b62976f054c0088bb69f631b6c5b78fb09f670ff439c4fb18db61cdc0148faf8d1e0ffc4944fad8db600a27d5c36508512b1e0078ac688e311c43668c649b7f14dc2ce831d0ac12f965f285bd0a452f8e030806317c52f9634387370e7a1b245f28f731b7d36962f384c51b49190636486410051153602f854c9d6b00340088eb49f531b3417b4eb5803235ac43a4be39d6a2f8c0324fa787e216fc39e4fa587f63ccc008800d00312f8e36484bd17c53ca679482709f4727bc2d68a0b0e293e865c5895c9f3f25ec1a089549f3b0a2c0e0820a9f1f1b142a34b8d943e2e32242c4b509721212767c1fd1d9d2e3619a8b8c839709240e54f8b82de05c417b409981320312730c5731cc13b6e6af8edb14012c6e32c8b1a9df33be47618879048e15fa7b3c2d1072d35ee0ce8d7a9b7b36f41c9428d851a0e4a7abc2b317c13d56293898e9e572e2c4d64de1810e02046f04f1d88f233d278ac2cb07c23bf67138c2696272c4c43e4ef98bd23dcc007868b1e6d2c6e25e842e95a70b4c5698b1b00193bce2f384c51ee638ac4a04bb397660192772c5e91c56003a765ca0d05563b9273cc87110ad38a6783814f1bda29ca67dc5e905a233ea70fc42f0e6612f47134e0385a62b4a5ddc0510eb6209c5dd4deb8d0211f43064bbb9776278a6dec3e307ca3c1a681cce31cf133de2a68064991b196425e852108ca16942774c7b801a305a1decc270efe0ef2636cd430e2d2f565ea8d2c9047208c28c4c39876a0b14613c39307220524605c24100c92efe01a80330c212dc65068e6e9533135c3804a799c721c124e9c2710ae629222c7c2cb07c2163a3f7c67713410dc63f7837091ef0f0c1b8c1e7141a0dc23f7c2690cba17840ef8d43097a303a0e7ccd7039d1dd60738832863315cc18c440981ee00e218fc2c30c060be436485e30bca124218cc53713a50a6e23c8c27191907c64bf8335131d073e0e785f50c3207c42f086550536273c4d983190c06079c0ef8c0f097a13140328eb110f2153429f8147019e1dd44de431993a2269c30d86550bc217d44c482b30742180c4e7897713120cfc0e68a98853707c432a85e1039e17d414d860303ce077c60784bd098a019418c887b0a7e0b240a380cf0daa02c447b86dc863317d414d81f10caa178430181e7039e077c60784bd00ca153426286190c361024161831912d621ac3f7896c8633077c2f081e70caa303c25e84c505860c64197834316e214fc2f08655181e12f403280cf028e0b0c60980b1063e29e25b8ce8f10d90c660f381df0dc621f453a87210586178432a8c0f097a01942628f73079e211c0a380cf0a7e) (q (ReplayFast.packedGroup 6 0x39161638ebc9c731b647224b9d80f62e72206c4cf08191cd639a8ec097370b145cd4d31887e34c26cbc26d1b2d383e1598e0f0de524861b289209b3319746cc4e378e3a181c4ee4e038cf607e478d424f8caa093a676c5e10cba17f467685fe9beb178432e83710bfd01661c080589b371afc66185229ab330a40f2822704460a841054d5197ba286a5d2c533174930a60ef8d508c13182418a44b583ca313c300845d1d610166534805906ba236c52984b50d922f8c58b85bb09d217f246dc6d711b50166691805897832f043794bfd94aa257255bcbfd0e3911d65d0894e80b301644cb898714d2366c4e88ae308ea178432a8d590bfa36d42258961156e30a465d447595c6272423a85d71b6a3e426cdc7530dae34745b7811893b7276c4de405994c229a402c8d9b150f29842f086550bfa17fc0e68d591b6a373c0028955133a3c0c4bd898b06662a1a6e7c75317020ab424b86be93b725fc4c78b1312b22cac4ed8cba9b6b15dc49e4d9b94d2298402c8d9b1e06269c52a89a09b3729a453080590ea6366c1b4893d0aee1bdc36486cb182e0ab40024c17982e166c2ce8f61168a17f45a68b170d7a1e0414a86949b3700145b0c75319820ab41b386c90d96305c2cd859d168a0c8462d842b0bfa05ac58b40598ea61b5c68e85950dee2dbc1f8832f06d23cb40088b61001e00346e08059003135666ac87938bc219542fe85ff1ec21e4a6b3c5e10caa17f42ff8f6103ce077c6074d598bc219542fe85ff1ec2078c0ed8c0e99db3d84663cf650112192265ec1cd1b3531fe0b9819e98a309a40324c338c9a1ad2498c333126112d63a98a6914a60d7436586fd0b3a166c61981211d0a12f427084db096930ce2bd80df1f523a1425e84e10a4212d625a86b50d7e0a2434a40df814a05a406f41219f52048418e81950849286e15786c514360bda60bcbe5182e16ea5f2c4ed17c9305e0bc817308552f9627286be97c70f040bb8fa8978b0cc45434bb586620cf44a945ef8522082a2f5c1e71db230cc301431f8bde17ac18f4b739d0a18367c58424891f123c306480f858e203a594c64d17f52c9e1ea8a9c95bf1d2446f4a9d88f22a72101c2c315be080a3b3c76716492c4e6e7899c95eb26b433b89b294d3185c047432b8a6e169c1954a3f8cea1a3459289290232287444286e7065e0cec21481ab12c128e619889848f631ec45d049d381da0cdc18848f387de0fc478348af8ce60774301486f92e2175c4b68fb712c91d960f284068e5b1d1463f46ef8d22331a353cdb313a62d4a350c5db1066159a25fcf371eb601ca238c4c3115d031e063887c87ff1b6c7d7873a831712f477a411987de0fc449440c7934a26ec4cb852710dd023e0e78619018e26bc0c58297139a046462e872d07f211c44dc8d6b097e023c3b288368233073c0c58297018e186c7d68fc90d42046414b85e10d0e19541ff46a18c32031c4d781cf03163f2423c82971f5a26544e6861b12e61a345b78e4f0d921bbc4e3808f0bae19345d08c0310ad0ffe71b8ef30c8a3c1c1248bbe8317031c30c81cf031616f462e868f07fe199c3a18a69176a28342d582671e710ffe30c80c7135e073c0c5847918ba1a3c2df85bd0c3625cc4e6874b11de271c2eb83ff132a2e8442b885d154a21441f78b270d410ffe36d8fc10e71062e063818b1372268c30c89af0c3625cc2fa81cf1f9211e429386a707fe265415c81f30b2a3c1c7d386750d0e110c73c89c68d4f268c3468b6f0e7a1b6c7918995138e0ae434bc1f30bae21c46fa418b839e062c128c7431acd062e06381cf0bea062c4e385d70a6e268c30c89af0c3625cc4e6825107fe26547e484791742215c57085951e0e0fc47d380290d2e1b2430181cd165226141988a3e8b2b1a3c1f7873c87ff1b6c2ca802907fe3c1a2cac6db07fa00a2128c0c7139a073c2fa818b138e175c29b8619135e186c4b980791f922dbc6df86c90db616a423c8995162e2e843018857165216520c5c5370c32178434386551e46180c39e8b291b69031e30d8619039e031c14b82510b7a16fc39686e1110a21f450e88b114721a9c78f88f3011e19a458b8697029231440c583f91c4e28420c5c00f002200340c588749473186432a84711dca3ad2396c1cf052e186430d85f50a6e059c479808f0cd62c5c67189091ab209c2353c1cf052e1a9c39684bf011d0a5e3338a3884a3031c12881cf1f5a186430d8b13052e3f2408cc8f3011e19a458b869717ea052439e873716e63ccc36683b5023123ce47981ce852f073c30c80c704a22c4c346829707ce1cf214bc251039e1a9c04786cf0bc6179414b8af500e92c4e2f086870caa38dc7798645049e09245df800d0dc221d45898018977f0fec03886418a7e380a128c1cf0c82094451cc743047d09460e7864104a2023c479c3e7097d19063358b17029229ca128c5e10d0e195432282411a05093e2f08f72818f18640e780c70b7a16fc12786670e8629a45da8a0d0b56099c29186e10d76221443e8a1d11621902127c1cf018e18642df85bd0c3617d47e482510dc221f44588f990dc221f445888ef1e3e3ed443f8aa511e63efc51c824f164f0a943828701073619342138423037a0d6c2918061035d28e61f7824f801a382c1278c1691e71b84443885110fe2a9435048ef8bc21a1c32a8be317ca) (ReplayFast.packedGroup 6 0x28d4179857f10720dfa51ac1510a7e02c46708ad281eb032c07a80b093b71a2c1238b8486ff054429f82c51cde19042d1837f097a2eca4a4c6691915072e2f082c503be072a4a0c05f03ce28ba496c3b500ca05246d749158a4e265c4c98c2d171522ce30f8361189d229e16283b51af20bdc0f380d500c9022e301808b0bfd165e2cb83948fb701ac00889451c1638fc618467f9bda09322f5c6d70bd5183630b80588bd7332c3a38b6f0a6a15962df83fb0e750fe636b8ccb0e8e2dbc1fc8ef50b7e34720d2c1a50b99158e1fd814f11da01dc2df8bbf0a1713144a04493898a192a1fcc3f91f490ff6390871d079e19d467d43718bce398a0adc0f11ed1014e33f8053137226142938371139e073c1fe85d50bae271c0ad89cd0a9e30b441b8d2087fb014c1b889cf134619fc4c281cf19ae26e429389cd07fa26541a28c290d4220dc44f8d7f1ad61c845c580e5135e0f3c4e383230bc21954285856286e3014c33f898506e2175c24989c68a9f2a045528b2d178d142e0f286210c0230a4627845d1291124e3a58687049e3e9c3ed8f0686e326e47b789cd0a4e0dc44ca8b07068a039435088370ad10dc64dc89a30a4e0ae45f08a891052112c2a380b3134626e418a86c90d9a149c15c8841106e2d646b5895f135e0d6c30c85eb0bfa19a47cd43158e960c545b78c5d11e63bea18ac74b0e762dbc479415b8cba0dc42a78df480b317840ad40538cfe229c18a83810baa01642eb8565092627241ae8052892719fc18a88a70aca1b042858d230cfe0c54453860d0aca175c36085d506ba185c38584931d82359c4c989ad164e272a249c493185a0e6c1d28fa90166151c4148a81105a22c442688930f8e3cb46bf87690f4d18362b2835d0baa016464c80538caa093c30b85fd0b8e359c233819d1d0a014a2b2c5d7116601642de85bf06ba236c78f8623125a15ea18ac315114d0ff615c8d12862b0ff41c083151e062694285c9a7133a1d4c1ae86170e161bf43648c2d17161c7439089a10cea0f3c32a8d670aca125c2fe43159a460e0418a85270a1624522b2c6170ea60d7452986b50d9a19a45b98b168a17159402c83fd19b610042e3850f0a02142c18a875306ba185c385886d0dfa331435a86cd055619a47cd8d61092613ac1cd860d00c9159618a875307fa0e041ae8059033a066c0c88ab5084a10a41cd85270aca24564cb8f9116b223be76089608acb0ab429384931d820134093870501662d72249c5270e0a224c4468897105a1f2c53a8851177a35fc79685cd020e337a18ac3fd00b226f424985c71a4626f4589898f0e4222843e583151f023b0465f431580b226f4589872111421dac3f5898f0572185c127886d136e094c56c85650629124e3a9835d033a066c0c88ab508522c4c4c782ad0e420ae412988a10fd61f2c3b58315195e3b0424989a887fb0d7446d80590b7e16f44ed8a3507fa3c7c3118e0b1f0621d2453c05912f62c742de85bf1e3e14d2350ca81154a354442043fd87fa25140358a4487fb1b5c1fe8f188cff19fc4d189b90d42335c70847db8d261d2c1528655114e23ba350c67f0d41029e37a80a70df919fe33f87db12292a1e1b486f68fb70b5c2eb87db1c1e26846918617150d383e3ed82d7163b185c002886d8ea60d9c1568cc50b8e067458e47db8bae1b5c2de85bf0e92383c2df85bd19ae3c7c51a800d0022003c494892d10da0e843ed8d231c15383e64c89171de931a635e8c690d6d24b63a386d7001a00440078ee710ed245648a867e922f0fbc4964915922e3c0c4ce8a35134e24544aa8ec11f6a20dc6918c61108124565b48e0d1052262c53a88b117c21b641a887211afe0abc48a4a358b7a16fc78f8c06922f0b5c66b8917146a3b041598e0f1de53b061b48577117d28d61b4875313b600141568625198a171c0ce8ec093b716f42df8f1f1de9245e16b8cd7146a276c48b82b30ea6383c75584791362188c46b493196d6258a48bc2b31c1e23844a3891713a225845718931132d3cb64b18bcf1331276e3a989db1e4739540024a358b7a16fc78f8dc11dea3c8c705835107da28d2791c52716b13c7e36b83ef1e313bd600680111de93c663a38efb8d1e1ce243ac00d0022003c43a4ef5801e0062779cf3b1361383e2938e0e9dcf34a44774ee58a6211ec62b4ed7854e078c4904ec588ce019233fc0591372268c53482d71d8a17542eb89c71c221bfc7b7865d1b3219fc00285fd08ce078c5068f189c23244c46e89cd0742176c2ec87051126225c4168851178e368c50088070b92134c70884549d8b0164350c9b90d42268a587c521161d3b060d584289d7b03042a346a18a4e383c66b89cc8cff33b44e6467d8d821a822f6c67f0cf90c7e2f6831e9cf3067473c4baf8c322eba2c5c5290b15393e1db8e4e9d6b0c3c07880ef1df51e9e69687a6977734b45dd45159a5a14525d8cabd176123be12788ee95a705445694439806a10e2090c35b0241296623e8a5884070d1410147d5810a1f52758c3e31ef536be1628dae9cf301dc76b4a3d83e628f26c4c3511b1121a616b88689cbb0f8c7be449980c61262423c075108d0a76031829c848b15641224d478bae3b9a095cec5025512262448d469c8f0b1c72348e9867e23a2727c2c31cb933ae2f48cea8b2b1d2c2ca48af8bca22ba59fc345167d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59c681806314b51c960f38d6e89ef178451a440b8a6e35b20b3c5bd10e6059c62e808f0e5d0cae2ec8ee482cf048443985bf0b7a1a1c047874b119e1cbc6348e0b16c2003443a800f055a210c401809f0896059a135c7451a5509163ed86db1c15027e370887d1162221450e881308f231f469d8b63091627f404f80f10d8213dc7dc415383ce19ac302412190e6102c4e385d7135e1c9404783150e961b3436d89950ede268c0a982b90242338c2d282ab077e366c788826b12be288442f8972824314dc2cd859d1e92091426e855d024216020a9c40b10e61d2c047898502a616a467185a505562c5c6cd415390e6102c392832b0ede268c3a58595011e273429b859b0b3a054c0998f791e8a316c1e784fd18660de23b7c873062a1b343a5859507ce1cf43468e2886571c94195440b8ede102c2d28e850b4e2d143928a6919c616a429b85950e960aac6cd864d04d63d645b786750d1a2edc1f88423065e1b9443f8885154a28743808f0c96df1d2c35e8c691f4e13f44f041e1855207841134a3f8a262f223b7c40b0b4e2d143928a690b4a338c3a582ab11be298451f876f1b3528fe3a588df0b2a251c4d889c9132e261c23c85d7066a1ba451f887f110a21f46348841143a27d42788531171a18425a2c87308161694671872514b70f9c047874b05561cf439d868d0d9a148c17786be881721cc0478a5b0a6e1c942ce859b17521d2c46f8eef02a6091462d8f79168a157420582ad08221604026812682a714dc392859d10e63d24091cfc30e96094429b859d0e7a1a340a98dbf04e2156c0a18a4902462dba5d4c873011e14dc392859d0b3605245d4874b07ce1cec3648ad2975314dc70e8c01162e2e162f281dd0bfd296e392859486571d1419547258b7a21cc2df808f14b621cc04785bd0e4a338c2df874b05561cbc5d48c688e4b16fc2de8873011e1c9452d44f38db613ca392c873011e1c942df85bd0e5e2d840068875001e301c23c88771006210c37085d710fe221443e8a1d13fa184433a86791f7a233c70547258b7e16f4439808f0e4a296e783872f8d1e1d2c1528c688e4b21cc0478bb30e5e1c9436686c90b7a14dc5a686b50cd22c5c0a48b8514b52ece2df85bd0e960f9c6328739175321d433a8c9e970b16f40a481750b420a345b084c896e726b47bf897084870b4400782431e660e42090ce8502412dbe2128f95085105360a68914943314dc00a82d302a22efc0808a190aaa02c25b0c5bd0b7e00421b5c57506d52d760068011006d2c9e2f08b9e963b03342af4a5b8a6e3e3413849318c3a296a439c9311d4a1d2436b8b6f1cee3c7c502800f18f6004400688751b8211e430b8872945b1b5c1f683511a29217e23c81f3066e03b442f8ba090e71d2436b88d714a6222443981f3154524c63a485bf07e23472236ca2d1a1207a4031846c8cff1d4c46b466580ee01c4169865b8cfe0e622cfc989133232ec4b14597926226f2282c2410cb6191221dc151143210ec5fa43bd8b56386450685ad13de09042cb4385870a1b4c1de8663097a1c5c6d4859e870b1b545b883850cca1c5a24dc505093524b636c892c96330b4c58c4b1b8f8a1c82589c6cb1b26167257cc6550bc238aa579cef51d860044006800f10ea394443b4ad3946a17f42708064958729d463a4a4785622b0a51ac60104d617f2320c50b029e190447680708a1701dc03c850a944b079c17d436b86d6333243cc3e70e7515fe15283e90afd21ae43c886b175221da501c8d9121e24fc5014a0586ce325a4efc20b04490806151820104491d562f28754851b0a341cb466185a2198249ac05110161152496c355140924562d18a470b3921b616583f312691e4e5798b8a8bd716b45068b0903c617fa11fcfa3047d165e2cb8a7a8aff10a42118171035d1596512871e87f3277c38243819c12109207ac6df00a60e041fc8cd3075a0d740ef81e70c2e1c2c691875311b61b2472e80f51b5e24b40a88669169e17f435a846100ea1a5207ac6170dfa079c0ef824f0c1a19542258a351dee1ad433a85650e3a22844168bc7003203d477a456590f203d477c43f98dbe014c30b87530afe1b5c1fc8f1f0bd6236c5b7856506d21f6c7068dc08aff348c1c086df00a615fc436879312fe26dc4b689bd131e094c1588b8b0662228452a87eb0ed623ec56c47939a461e4c48a8d230ea6185c5698ec115f226244c1895101da2ac257cc52705622be42ea8be110522dac5fe896295f3149c2a78c2d106e3e245c58f2c95a72b4c36486f70dea0da42bd4ad38a4e153c616883716c62ad679589b290db1d4c30b8381055a0d9c660886d0d921b2c5b08db5182d24563a98d230c2e264c4cc86770e3a245445086c9105a362437b47938a4e261c4e489970562175c3da87b71e422f3c477457f8ea6348c30b83810bc2093c3068655089638ac2ff8ad30f2622ac760894908ba389c2bf8ab51dea2be400c4ab58a4e178432a85ff1156191433a81cd156a2f1c4148a750e3a26244bb896305622f1257cc3e51c3d2b4e3a98617055a373c5a686be956b149c2f086550bfe38ac12789971332382c61683e5029e1c741fe869f0cea395a558ce7d171528ee1b48af8946b11845588c3893b70b142f4824913b62e14344800f029e0e5c58d83b486ff149c51d40f582a214fc162807901ea) (ReplayFast.packedGroup 6 0x8fe11f82671e0e142c1fd83850799062e2f3818a852f0f9c06383bd0d921b2c36682970d221bbc4f68d970316309a14bc3bd052e024c06380af054a1a1c32089290d9a1b2c3648c85048239bc563818b0b750ef604980c70d0e1cfa133c23f0d22099c39b4385829e23b41c280710c7a2c621c2c3bd070908fe36586cd047e2dc4393877e84cf130c5158f3d1e7e2dc438682410c8d031e05780c704ce014a27ac345058623aa063c0c701260c563a588de818f099c5348f6f015e0a942c184f5018e0c544c989a1057212bc4c185bd12e20ce437289dd10fe17542a74315862a1b82206c921063306e410543158a4e21fc43e888715022a9443088b110a22af45e38d2d062a2ef438087050c9e19440b2875b00a2209440f85d710e2121418c8c61081a278c67382310cf618da27aca69054a02bc4dd8c99131e267427a85bd12da23fc19c86e48b7b0ab41ac8a7d1852082a27ac0af12fe07c46e3426781263dbc1f3808f0e961cec39e86c90d961a3427a82670bf913d60578c5b0b46166c0a48938897f1ddc2ee8d9e883b0cd420e42f185e21dca18cc87d11620c646b585188937097c126448588fa1fca20ec2b113b90f360a783fb0e7e1b2c58985ab0b390c66443885110fa22c46bf81810ba10c5601a803111a50bc67128a00854b024c2ca429f8a9e2cc2063c9c90bae031c3704267962e19a40a48b12824b28bc0f18064812702bc07a85bf0b7a04940078b61001a31747b789290126382c12286db180e080c1f685351e86371a049c0af1dea003c006808f0e961b84401802d10fe21f44438a8110a22f1c5de85c90a260a1c4588cad012621dc6b58266850f1a1c6f742678a4e21fc4438a8110e221445e382bb05463462128c0310f31041e293887f10fa221c56b8a811162214463b8bbd0fe635fc3e385c90b9a13d4083415b8a4e21fc43e88411162176c3f9815b1afd090e0c08798824b02bc07a83ef0b7a02bc09280530d1e1d2c152808f062a216435b86cd1c4e0bbc31c8dbc824b0fbc66b868f0e960a9404788590d6e1af42898123065e099c3724123884610a47138e8504da05c41e641078302041c394411f8db63eca086cf5710f902be08f868710e6023c05785a919c6216c3a58124815f048c0868873015e047c64686870a6e27b42ce876f1e0e090c73083210e96233c7428a9b0e7a382c63d83cf07ce2d1c15c8c06848714dc08f89ed10e6048c08686870ede0944494800f0b3a04cc0478cd1166a14d43a588cf0e7a0f3c1f38c67180e395c326837882471654086c873011e047c34385bd0b7e1d2c0918c5d16c200340078803108604342d48ce310b6049615586b6821b21cc057808f02461a1c4678e0b191a14dc08685351cc2370419d86e510fa27d44588bcf19ea1b14298853308fa23ec50b89e7079e0f4c61c8c06821b233c70580af066a1b9443e888713ea22c456e84690219048e3a580af191a1a1c29b82a507de048c35e85a918a609c424b855c8247216c032829f0d6d047e0578469023e1d2c2ca812310e602bc04785370a9a0c640928ce30b4a0aac5a182f1077e0b141f3841d02a7311c2134125823e1d2c057812306321534439808f0a6e166c2ce8321024a3f1c0a98e85050d054e29084e1090a1afc24f82ad0091049605783190e9616541f383ad029e1e2439e84271cb6012434686a51505048e0578469023e21cc047853702a604943a582430d1a048c2d48ce30b4a0bc65db83f10e761b2451a41238a6e048c2ce42438e9602bc29b8fa71b7e16a467185a505562d0c5db412582a6047c43980af011e1d2c46f83e705e21cf439d868d0d9a1a9c2d48ce305560ebc20e84270486108c0088b5d035e00f409284a085e309440578537097e0bc221dc24d04f10bc621d81510b46147c24d41538b2a047e05784690b7a16fc08f800d0d1e02bc439853702a616a4671829f0e960fbc04786b71b2e109c50c8cf082a716f42df811f001a1a3c00a88730a6e054c3a582a5011e21642648f2882a700540578b370992148427081bc823f02bc234811f0b7e16f405788730a9a0bc45b0800f007a2d74047849f0a42054c03242f1823e15342df80af063206bc1788ce3053e1d2c1f783bf084d0bc608f854d0b7e02bc18c81af04e21d2c15283ef08520bc4213411f815e11a42df85bd015e21cc08f8c5d16c2003c29a803d16ba1864250849f0ae6144c6e08b6704cf2d54443411f8d1e21cc29b82670b52338c14f808f0e960fbc35b8d970846109c6788125023e157a510c353008e0802133c0af04ce09c43a582a507de314a50cc5731639278603c84c313c110de3108e6683473d8c5bc8950821b02bc19a85370ab609c42b980b31b822f3c67a810d0a6610dc47d847d0346279a440c1e3043d1f6e1b288808d4f14dc353472f83be38822b1c6c90e7512fe05785730026286220ec3fb029e37b2151c4d30b910a0e20c841d1cc9099e29b855b1a8a09c20b3c5ff0d720a0c04441218ac63c1a057c167024221cc343808f0e5e0a8c13385e10caa093c02c8941155e17fc32280af14e612fc04442678a6e01e43b785a919c6169442d8d830a461ae412e826704ca27fc5f68070854704843438873011e1cbc151476f966a166c2ce84bd0286216c79242a38bc219541278b4d0bfe191435c8089054622aa397c8730242)) (q (ReplayFast.packedGroup 6 0x945468f06806f21ac76180370cee062a01bc0251e0e21ac76186e510fa27d453a88bb1c160ac465b8011001a003c391809b10a621fc5528849103a2b8456b8843006e200c016806b046e0f3c1568cd7039e24a4340822110ba32e430581cd00320b8c1d387730fa6132c43a8c270da219545884237804a3c1c4fb86e48137009478386e510fa27d4158881d14ea21fc3fa8ae10022003c0068843005a27a43f083d513f233f465b8a7f13c61e943e8809b1aba07dc1be8c8104aa08da45dc86b1d860044007800d15a22e8a43bc0251e0e1b9443e8a7510ee21ac5688ec290ef003400780110a6a1c8c42480251e0e21ac76186e5110e214443e8a7510fe2a940168ba31c16335c4948cb918ea1c846be85cd07b61ca2391c0251e0e21ac76186e510fa29d4008800f001a00b4390871d079e0a045d18e0b18ea2cac42988771b820d9445d888307661c8a45dc88710a221f453a887f154a32e45c1487b8e52173243bc0251e0e1b9443e88b1175921ae0128f070dc221ac43a887d116225140358bd91c16014c693862110ee2eb46e04877928a01ac5ec82ad03b121ae43e88b100a63764693485d8022003c006803700d60894110832f06b20d341b281cd0a6a382c6e082b116b5209669b8d048f4320b440a446d87da0c8a012c46d0dae185c529853500a6349c4128e0b001e004400687a110ea39dc760802500311e8623686d70c2e294c29a88251c1601ac008800f001a00dc4398c7b0ea6230c5438dc088db185c0358011001e003401b887308da14d41ae8ec318f6209452986c90d961b3442e88750f420aac43b80f519c633e42e180650b3612f4435487790ea11e44128e0b03e6349c6ec883b143a3124309818b0cea19543068643113a3d8242ec06b0022003c006803710e611b429a8a530d920d743a986fd0f2224a44128e0b1d8215c46e0801901ea1a945e7854f8a9e20da3d0c06b0022003c006803710e611b429a835d0ea61bf47618c7b104a382c23c87a110ba1edc6ec884901ea15d467a8dc08f4307cc6248613031619d43d048738c4a2a52236c2d7001e004443988770c2e2bcc2f0846c90ef21cc07a8d27001e00440068019104a382c7608025804a3702439cc7b10e621dc2df887490ef2094705875311861bbc6e0487390b221d43a98d1f1b8231ec41288c31c1521662b884e2904b1b64502894500d60d4419183ed0db22b045228f70903f16fc57d47db80ea01c403984690c3201645dc818a8f331d4452e477f8a621774420477193d6055403084c70edf1954321473f8022003c0068ad1108d0c6618c82268e5b0b0c62747278db20d5466642619b2e05e42f3860309d210fc13080648e1b14e423185611b2e180a377c57506d2185c37e458b80a626444df8687119d116649d8053129500065528a810a521c14380854504b6059426b87730ec201443c7880b10ce162c00080c305be1bbc22c88408003000422a458b950214a42a284d7107a113c32986ef0186025c04a88410c5e162a377ca810a8a135c6d1840d14011a9e3908a570fe508ee11d80530d4b149c64a467b8aea14ec58e463d83ce0192271c75315b511662ee8652881b0ad432983cd8bbe210218dc46f12490a864c5897b15462552141c19b0b85078676b8ec4822b1b44369844880770d94023803b01660c6a01ec459002211fc1e6403b822a0d94023803d0342049c06581e50c423564614822305861dc401d41d986ca011c2068224807b00f42b985770c7900f608a8365008e04b415087db016603640d08283007a076472f84a109c60784032403d822a011c1b2812d0fb6068406c80b3007a0766314863c807b04543ed804706ca04b406582830356076401e801105da356220fc46709490a0e03d81150fb606ac1b280470cf618a44968cab0506107c72389de8cf704543ed81a1008e0d9409680d9016618f65ef89b916722ef20ecc1d91d9e003a2e1c5c300a6171a150c36501aa045e0d68c8e822b18841b28047022a03e46ac411586ca011c18d811706ca011c06580d5022a18f405182a1094211fc4a2820102050a8605184591d0a019415382a0879b146c24f4117808e0d9408b831b8eca0f32150c06d044a108418d820a80db01ec03b82a1044a01b4210463d820607640ff82228c73014c2e1873c8c6f0d7467c45bf8c3a15c461e450b81b60d8c2ba8cd902610a262de85fd00f60a2428586b48b7b17f466186bf0a17125c5a644b58c520d8425a44718a8603d2209c5e110b6180c0f381df181e137c03243fb856235221e6c6211ab10ef611d8bca8307060c0c0830e870b079c2ff42a583c628ba14fc64f0ca21dda14bc6db07ee1cea0c5c011001a003c43b41218d92022a08fc1ab1f5502be347811e80a702bc07a80528233053c48a40c78cd61ae2049c81b1711014e057812100a6048406382a501260464348818b11760fb404980c70242046434882a503161cdc45d8413081e29a41e784c3015e1784238864b011202345ed821f18523404372860110fe21f42258a8113ea2f1c59e418b89861b2436584710c962784009824a823302bc063818b0232024c15282970bc229a414f41198126046411f42979dea099e1f8823f8e9631020c5c72d018d048606382a5012602bc14b823f02421a442618a2b1e7a3cfc2d1894d02920544032818b10f5) (q (ReplayFast.packedGroup 6 0x161a43bc00b006f03dc4ec803700e121d60ce85c290d703b45d6833710d307cc48c46738bca07a2209c2c7059201c200cc0d506920bda003c0190cba2f0c52e800702f2104a067c0cf00e10e16339838490bb30ac3aa450f8a1e170a429c74f1981212636486cd1165211e31e82f49087178432a8a6e84c3178432e8a5d0e2205e4032826904c23432331c6630e222076513824589d20912169c2d300e1200e1a98ecc8feb0d0419989cf13321d4c72a47e18d121a2c00647db858a0e5a3ecc6cf0c8a142432447d38c8a192c27084c68fa30d3456047ad8aea0d8c06c812c8f4b26f425ac5751279006e25a8989003626f431485710e9e029a00dc3670a8618a425a898900361d3c36c8cab076d12d631483610e9e1bdc36484b48eeb38344ad47718b5203d2177c39305de05b403240d181a201c20d7cf8b035d1cfe1248f668e471a0c1eb871e8cbf17646aa453d87e20fbc00645358a7614e403886cf086f11a421b452d8bfe17f40f3846b00c9145638089d089d70f941c8446d87ca003203ac53f0a7a01c2039c963133226f419d80ed15ed01c6038807500e60032220c4db0c850ee60a185a0863318942ba8e5500960c6411243b78476165c5078f2c86fb273455b89ce86971d2446b431398ea080c28a43078e42295c68242e399c63982151c6c1154a20f438082378c5e1612101c71d05021c820e7c35b078610920c5c6211621056e2f0865d01d31c442fe84e91615026e1a582f680d7156c2ae84eb0b6d00de22085fc80330b141dc87130e2a2974584867302da1abc0ef8dae8023193c380400f85461512006c09b1d8600dc63d80251e0e0044007800d0dc221f453a89f50032214c074802d0e7e2222016c3391ab500660128f0701363b0c370887d14ea1c840078011001a00b400c80251e0e00dc63d809b1d861b8443e88b114ea21fc57088431006251403583cf0e3a1a0c0ad8889108e3b4429a8dc10d5202fc4748af70a4e306c3ba87f282b7026c76180251e0e00dc63d86e110fa29d438e8683001e0044006802d0032210c401833915ee0c1c0ad40e98a6a00dc63d8011001e00341be402d804a3c1c01b8c7b01363b0c370887d13ea29d44428a1d0022003c0068843100600b40e7833903e62c540c586c305620ae415e82bb15d614d442986831e62370411b875d0f060f74074831283170094783803718f6026c76186e110fa29d40e78339031627d443f8011001e00344218803005a21045a383db18ea1ac458a8782839f0094783803718f6026c76186e110fa22c444288130022003c006894500d6222410186c905c60f8476888471b821aa43ed88751bb211e40208849091a073c69242e3802200340078889004a3c1c04d8ec30dc221f453a873f002200340078853006e31ec04d8d1684070044006800f111200dc63d809b1d86251403582030a6a0b8c1bec86910a50b8e1f08e3f065908de0c580251e0e1b8443e88b11a71062e299853106fa0094783809b1d861b8443e8a75162a1c8436e83cf004a3c1c01b8c7b0dc2221450e887d14ea08dc0c586c101363b0c008800f001a210c40188470a6a14bc1718869109221d44298c8d1e290df604d8025001a003c008852f109214c42998f071d8600dc63d86e110fa29d458a8885143a08dc0c586c11086200c39082e310ea32341be8e3d18ea214c78a888886fb0044007800d013600942978849039e3c1c7618803108600dc63d86e1110a2874360887d14ea2c5429985310e420b8c43a83cf0e3a1a0c11b818b0a4a27d4016894500d2197c4008b270ae637041a18ccf11120f7c54f800485c711e463e86110312197a11bc09b17163b0a04dc011001e003411b88830f22003c008800d013600640298d270a5200dc0128f071876112c11b88830dc221fc29a8bf710e2062c32e85e1048a180c263806303d1091632e85e10f5908de0128f07006e31ec0078011001a026c00c86e110fa27d443f883d154a014c6938529128a01ac382824510a60df411b8e0b03e633fc67e4245801e0044006809b0032014c69380251e0e1b8443f8aa50e0a2a0440881650e02096c40188430a5230ec26b877b10ca1ddc41e802d048a1614218852d10e2194a04dcaad1252026c008800f001a0b8c444837d802200340078853004a3c1c370887f154a25143798b070a690b8e008800d001e214c0128f070dc2014c693803718f6210c401802d05370ce443e89f503e633f41e883d3057222c452687d911fd026e171809a808721f44fa81f30672221450e860f0d860c4418681890bb2184c6bb88b115660a6c07680ef106628040218ddc85c7178402980370022003c00686550d0e2274282860303d20f9c3b8409b804a3c1c370887f00a6349c008800f001a062c2eb83e701362fdc5114237865e0ce4236888881370044007800d0a6a2e6c32d815500be0edc64140378022003c00680370136326c429409b804a3c1c4358ec30dc221f453a88bb1656382a01bc0251e0e0044007800d0a6a00dc370833510fa222453a88ba806f14d40128f0710d63b0c008800f001a210c401802d0dca21fc43e8aa515c229d44fa8723109222ec70582b110ee207404d8853006e0ebc1d98e27073624a452387030032193411b818b0bda1c7211bcce30a6e12f42d083870e3a19d432340378a6a21dc01b886b1d86) (ReplayFast.packedGroup 6 0x1cb644f8b8a8e4f19dc3b346fd86923802312c7531a6a0b2625a862505910dce370887d14ea1c840c48c7c825b0334096418190fe21f44438aa511622144382825b107a14bc2b48c4b0b9a34b44208587030202743b983731da91a5635b8cc30d291bee3168584879b0aec1e643eb855a1ae21f4c3e907d60032246ca8117790b5616a819300250b56054819302a909ee3708aa71971084e340847682ff15d4741409182fe3b04691898b012226744aa80e9134a05fc30e892f12023d4470688370f9625ec5408aa514a62ec436b89a682ff02440bf857b02fe1d4c691861717021bf41ae82d48123348c37d897b0ea6185c0488969131607cc150899b059211e44aa827b066e010451e87c3101a294c109848d0d9232f237dc617012225a44c58753096a2554461899b054316fc498409186ce1d4c40f899b0122187c58086fd109215d4025847905420d560f588728123187c36c872706aa38e472a836b1336012c23c8009134e024436880d308c617f432a89a1171622843b586ab19222b62048c9a7133611e436c86fb134219542f080910bf91bee5c588a10f961dac2b68b0315b1153e3968765185214ee2f18070881b2bf46ec417f86d203a430b87531d82269449e86f7133615d4364899d0a9e35aa04ac095134904ee2ba86fa812b232429485470e0a05942a2870109ae24bc12d877b10ca1dcc3d189010b0e025429d813b02fe1734426840d19cd146622a88090a311fe61f6834d08451c5605e87568d631b9443f8aa515322a4a332c02b0b990dde75b87f906ed04fe01c813f016114ee00f87148a731b0c35842e38296199200cc2c300310b3e29b82e2859b14e46d540e18a720b3a069c2cd01c101c60698070828b0514038413f827e01c20a5c14b00e103260648070819b033403840cb819601c20a8c15100e10b3e29d8070814b029403840e1859e01c2056c0ad00e1005600a80e082ab00540aa40138026055207ec01301f9040e009810291af25d475f89b0843b076c10e821f0c42012a469c04713ad1cee1688b228e6f1d2436b89170e6e1cec34883f1004922ce30e834a911f1d2453140ff96c626aa055c0ab01fd22267ba856916c603b44ab4835920a2b2c0384831879e10920a3c14700e1200661480cf05ed1ebe1d08b1a85a715645128ce285a30b4416947ad8d921b4419481c500151a5e370810790fa041c53a82028cf70ce4442887d008628744fa88b1147a2e8407886c10d861ac46d08cb70f05142e23c852f0d2d0d8e23c852f1c0d0b2606c83630aea01342858bff0f5a063433d8103059211ac7008c5105f119ee3d683630aea2ffc0c6867b02051e6e06c8f6c8e2b161c2c2815d086227ea1ddc7150776282c63887108e2b1c542d888348f2720a4540882d14ea2b144268c7718ea080c43d453f87ce1092000ca8100022ef20a6c62506ce2e043a982ad0ae20c6403d8c6881bb14dc0a685a31e8e03720a6c53f002a01e40a6418f8856108c0c78c468e0f17443838bce8e9b0e5c146824c85230a4410446f58c2e3152349c6910d26003235ac6b5136d1afe41888148d6b25744df88151305198e2558e128b8f11e45368b628aff341c2c24325864e0c94444891c8a3f223c21544ef95be233c516868d0505125e36286c10a5e26ac4b7895b10be264223fc52f1321105e03c80770d2902c6058807081f7269c1598988807303ec01c40e98e9a185c333847f01d21b2437b84170e2503a633386170e9a03a223fc6670c2e1d3435f847f0cce185c3a686bf0d921bd4388871317ca05e46cd8065092e09a4631447f969e2c2a1efc6d70e923a42121c0770afd03de30c894880d325941a083351a020cbc121896f00d225a400286db07da03dc4ba8c0916fe198a07bc52f1aea1bcc449888d0f9620146828b050b0d01a6121896f12ca0d0419a8d01065e248c47a836f05960f8429780f71c9225d41ef8837109a227c68285cd01ca01a419386db12ed0f7e552883d0e0a161c1cd8133072903de1978d0112ca0d044a783e101ee090c4b784ef07be09240e0847e87bf34041f0824312ca0d044a7832f07be3d0a277c28b048e11fe191827712e203944bb867710490f7e4b78205064609dc07280f912ee170463e800d12d6147c23f88250cea19dc28884c112e103de00980f707bd090e4b28341129e34041978053000a25a41f08243002603dc58c83df91660c8a121c0531a022594002896907c21e4c1218b7d02922c5c469897100a630444bb42438f26014c4bb8965000a25a41a083350dbe0e6c71383b312ea090c1ef8e2e88371ae420d86b487bf19341ef84dd097201c42f2808f0bf90f7e326853700a6166c1ce85c70a0211ac27740698e3a1c84101802b07be20043cd87af00d2069c27d8c770f963722121c92311ea25b46d387051126223412188968f27014c4bb8d0112ca00144b48341066a248c47a88d712ea1e4c1cd8e270e0a1694449888d112e25b46d38243905a1f2c53a8ac510a2368c6bf8203048617323c9c96500a600144b48d0111ae25d44bb88f50f261694612896c8f273404029800512d20f841658b7d029225dc19780651dfa0aac4b8842103421e4c2e642ef89da365c17748d78ea23b2a469c7331b4a3d0a45dc50f0e7122ce14582049113004c1024663919e1a341418d1484c3198c13048839c46)))) (q (q (ReplayFast.packedGroup 6 0xf3c0a88dec818f014c047831d014d01ce02980730d92179411480a70ee203d458b8ce30b4a0dac0f182a918c611a40258221041601ec1498523018d08a60298015139e1b8c43e89f5110a287443f8aa500a6005403985e113961bfc2ea899911ca246c2c184590e021c14328864f073608a467189bd097e05944d382b9074a210414f87730eb614ac3dd8edb046607dc0db830d03ae3bac33c8aea84532a9437f805300e61784382839b189a273c2f285e30da22664031805f0b7607444c486f3056205446f68397051a0f3c2f7825d0d2a2d1c207888083a3079c169860482fb112c3f6407380a6266400a891b02fa273c03989891282338c4de86e510fe221443e8a81154a2acc50e89f5189a2afc04585fd12ee073422581f3041e2aac2a28ead0d821b14611860f0c222d1c18884fb03121f52039c05302fa01cc4e7417d80a6029c09080f480e70b5c0298073137a048401b8f4a80e7014c4cc82b10dfe0054472891b0b0611642a184af0dca36444d3887f110a21f44438a81154a24744588851189a0a9457c824f001a05f41f286410b2217242e680730c9208ec77f8e3b020a08a42428b63113232b468c8d0f13ce10e40e881b6854b1bfc2a184be843328344978a348243338c2d482a481c727444e786e510fe2a045528b2d0a9500de67185a9146a19ac1d78a2f08c62e1412f815105a20e5a00ac05305d626241b0801513323d0419989cf12c6187c23887a4802b005410c82eb006e05dc20a832f0aaa3a6464e85010e6a385c1f44015806e05dc02982eb13120d8436486d9139e023c2aa812101c600542fe81e11695086601b817705d60cbc2aa8e990a020fa41758555065e00dc0bb8e990a0210541f582188aab014c175898906c20c7401b817719c615640f18b170c09140607180150812034c19344158a6e3a6403a43eb80a60bac4c48361063a00dc0bb8501162e0faa18ec61f011d0a9e4978b090c09086601b807907c20c7402982eb13120d840bb85a314d2137c27e8065054e031a01bc053006e08644e78771162d086601b864d00a60bac4c4832f1e820d044b181210d921b3c36885e30bca102405883271d4604cc0a383cf134e2c241bc89d08243014c175898906c21b7c047864d0bd62d5c4e8403780a60bac4c48361006e022c0f18ce301ea273c04781210bf900de02982eb13120d8419786c9006e273c66680f50aea1fd44b140378bca178c36886cf0d92014c1758989065e1b7c7a08341011e258c01b80b1064e0ca40a382190242181210cc05305d626241b0832f03c6086410d8065024e10545f24361814e25dc19f89ce85d70cbc02983611c8a15540f280a712ee273c19c8343011e24c449c899912c6365c17584e90bfa1b2443b45559db20bf46cb808a86c3014c49e89cf014e21241b0855501e924f60bb80530dbe24f40ef81e703ca01944bb84ed09d20d0c0478963128b05e42fe493d82ee0cbc49e82f50da22c5c045493d8dbe365c0478edd0c0924e60298e8512630cbc17b82fd058607940e2c999067225da095c5590aa616c2090c4e90bea0cbc02982d706820cfc7a0896312ee24c44de846919c6118c2ac85530b52078c15380d3043e19ac51781c51b3604842048327082a04aa498c44b1cd924be22580530b4e26f407a8e6d139d059602984bf131227444e5836f11ca160c22c8a81154a1c04382864d0c9e339c07a8053137a05942a5844b011e18142fe81df03ce178c0a88dae897f014c4e880f5139e1b8443f891d00a627444de8a81154a1c1425f892d85be3e3a25fc053137a27444e58aa50e021944472858308b22a046d1891b04762a042a2884109ae12fa494c8390c8124961618f04923b2a9465c49058bc224140454881910225da1dcc39d0b86166a0bcc5e30195058e03a817902ea0ee426280b08227058c0b28112923303342af46f38de6269a48bc0170bd2142248ac26902ea0192482c1db03c601940a38a7291f7187432a85e111f52406044807b1a6123ee2ff85fd1156119c22e8508903f001404844d98bc2366432e8cc70bfa34c4233845d00f6022428440a789b2029c1dbc9890c3a0d745298d231d82207c36486cd1332258c4de80f501ee03b44e28e851a0a04a441b80b30919029e26c80a71a463b042b883b6814f188c3a980a691d30b4436a44d992ee23a44b189b31a461362474cea911d123d6231873a91d304144d9885f81d227444de894b11ca246c07a89c51bb2000441b409b8166026a379c6f3131113664cc84d90d821b1442f44d9933203b423c81f3172637f441f86c30fe2136242bc6a110ad06560ca80128a1319143248509098d0fce1c883f507e600321b0c3611999236e3f98a4f106d04ee1b4813a89b3274c4cc444d889a1362432c35d11b51c3651884b08b630be40f38ab90abe0bdc231841285f30be42d882fc8ce314dc61c89db097a19642d285a11b4a054204dc2c3013516c6368870d08250f2663883c90b6114ee2f2853a8b6316c46388b0903ce19c417d86d10826202623186028ce331c40f385b11612156430188af0a750156031867100a91f0e30086050bca178c58b866b076205143a647a382ea0e52131c263072911d623c8b9308e909864bc897d12a2217c4b24007800e09823b3cbb512a20cdc4bc44ef9126228463a85ec86a31d4c1a8824309dd) (ReplayFast.packedGroup 6 0x73c3c081ab02aa004c167c0cb05ed0a6e43f8aa506361c1401b8031138625d4470829a839f0eb429f407380e6073c2b982cf077e0c620e7c07305a60c341ad8105090e073c1de86e5110e214443e887f154a2b5c207843305720edc372887f1502286c219c03700621b9443e8a7513ea38b463a888710a235f4305880710fe2a044ee85c9178e10d471d8454881f29d44dd8ac308190ef666b8072839f041466b8037137a23944e886e5152621fc43e888715022a9445888510e0a145453c83bd04b6135c6c2407385a60c340828407039e27143c880731521073e082840f0ea21b9443e888714ea214439083cf1c12073a207c0310d4a1b9443f887d110e2b5c41e8a7510a21c8410183dd081a270c4dd8dbb158a3a042e6815d0e511036018820318ee2e0a04ac99f012a2672203c57301b20c6474284650abe1b3c07b43b787360eb418d4319876e3c42169c791132e0c34462848715560e6c18c82c508260b4c4c5842d080e263a18cc35b0f22265c1868f11006200dc4c786e510fe2314082800113222fe432686df011e2a04219430d86320ce4186835b081a3c4420789910dc221fc66b86df0672023c5528a81131e265c380864d08670bdc059854b089630a44a2440f86320ce41868f11131e0d6c370887f1502103a20ac6e1091a21fa207c8eb1021103618c833907862ddc4cb430d86320ce4169898f0076104c21682c50e622314243830d080f3d54206430d86320ce4169830d131d0b4e20986d30ae60b4a186c3190672265c15784070c320c32203c5271a7d0c3616286d10bae0c344c9431980760c64203857312da369c207879112e9103e209842d058a25a445e8487081b00dc3708c3b10fe2a946a087010e0a135c12d8934880f00c401b803b0632259c45e8105076e25b4203897700a625bc3c889750dc2000443f4407807627c41628b2b12d10ede20986d305a7036416943859a0a0c0c390431986320d6c17a82f703be079c0658f9b0bc603da18cc03b07862ddc4ba421f8826200208ec25b1bf100d60f28359055a186c6148227043e00d47748f97063217bc025811d0f1100d61ac861b03ca0ab41138c291d0a0f043348a2f0c0a178c76c84670196012a019c2e10e0900c61c2890b0a5e00cc01880350ade20dc41d883d143a184430985d50bae19d44878655076d0fae01b87010e0a16142c3825b09a2057c6fc43b79d8e190a1c2c031006a0e1463c8912870b03d4029891b070a00cc01a87c9107620fc3e58a1d0fe2228456c890f096a23c439083cf076e19fc47e43b780a6246c0198031006a2a8c56a88f90ce202421c2c3850c2e244a1c2c6df011e242c29789f30f8d0dae36785e50bc624621b3c075028e02c218dc7051349091612482410296050425d8064829b195c3a88a410e2229740ad8a8f0c36137c122409b8c4e395a043c0ed010732d4188403797aa250c041893b01ea116401b89231a5a212c53a871d0cea0532041c31b06ce251c5ea8943006e248c04180870a5e1c1c2e7892b109e2134206882d154a24cc71c89370e0a20545de839b0136249a18dcbd51286247c1b580f5127624dc01b89230106021c2e4840d109e24cc41687cb0c5215dc0238bc706361fca1b5cbd5128615d401b8b8112450d9e5ea80e912850d861d98798863b0a4c0ec42ef855a0bba18cc62103ca0bd43688b3b08250bbe1b2890284230ecc3668c5f05de1c4a071c14500c900de01b8bd5128502161658dd681030b0c1e18f0480af1b6c1618056806f038c49380371f76038c49388170eda0204691892a81030214040833111c500de04080830c463b0433f891f176a24ac07681f3006d038e691892b063224cc0f980850102021c38586d7129637840718817127e1db442181cd04210c661ae8083010e3b0445f891f0ae203d43528706861b366447b83850cba17f466384d909ba3d846388c6c85a7116c2af42a9835205ea053c2c31cb1006e0538b81003615c42ba804b014e0d9c3a982ad10e6053414983188037029c169801b13a20aa41db42eb91623c72154c2a905a726cc2bd810510bd0aa637f85710aee26f411d89631782165c4d38829105a03d44588805112627142c38f931e5a04cc1cd8b7c81c7175c07142a78bc2022a152c91311ba279214fc5e10901097630d8e56849f141c69886028453186c156834d044d086603d80770c71074616b876712ce0ccc4a741659a462642071c4790cee123a063c4331b2901ce4de89d11296239448d8000806f1e74745401580e6348c071821900a6273c06389d100e60054114816519c6078c3028559080e262455583a1006e269a0b2c05313a21b9443f8aa502ca1bcc38281e507363e5a0b2caa500a62744165870507360592071c053002a08644e889cf0dc621fc55280c700e61c141cd81d1137a038c165816582ca2be41278ec307ea24a2071cf4b05860d1461482f70166038c36485e309210746029821913a200544e782290dc621fc55287050736031c0398ce3006e3d2c16181d0806f031c1148ce3170a1694039803706da178c0a842298432014c4e789d1002a301210cc0c7125e283445785ad00a60a9c10c81e703c6097c13486d10bc63d2c110c151072d01ce0298999018e01cc4e885a7141a16b449788af054e086407a81e703c61b442f189cf131225dc1588b471e96)) (q (ReplayFast.packedGroup 6 0xac43908203059e0c0c18c87df0f1a0edc0d98de905ce0ea406242cf909e10320aec52f1a2221043d983dd106e213444f8bad081904a608e809505621b5c03580e90036270c09486a5136a295470689bf0aaa2f1c225860c825301ac04a811d0b7e26ac23c8617096a256c02588c315460d544b7409580d61b34364809513020b3c074806b012a270c36b811d00361a944da812901fe20dc3e58a81154a1232094c06b012a26d407486a5130205744e14095899a0d7436b811d00361b7c04a8ec1117e15c41c081290e3a209444f876901da0004657438181d20254760852f023a1b5c00d86d90d9a25840768bad060e20dc3e58ae3107a22841d6805a825303a404a835d117e15c476086230ea614bc36b811d00361b3436480f718522504742806502523e2c067842508ba0f3c02c8307073e057465740958a5e1b5c074811d0036025438e88a1113e1f2c5b18bad136223344ab8625000226a204ac75306ba14bc36b80e9023a006c33a809513622bd42e7884d113e2cac3908091079e0eb41c045cf8d9216f6552883d1cd502563a9835d0a5e1b5c08e801b0d9a1b245b18a9d106e0f3c1ea883d012227ac04a8ae5075a04cc3c083910b1a06ec12f824d094e33a2266c52f0dae047400d86cd0d9213344be8b63153a20dc3e583d5107a2284048858517161c7402d84a7130619d41d88ce8899b14bc2438ec112a203b45d688370f9620941838a59107a213c34183dd05a616142e48827099916ee304856e891314bc4c040079c96122430f80068b5f16bc6388a8f1a9d16de4be849d12a1169e1b382208b470a944ba4599892e11e42cc88c30f62175c4ae459988f2253c4b880ed0bae37ca24ec47903e603b419b8b931bfa20fc361849c854b26c44b088c3130d00de01b82a48b2f00dc6fc4031806e343a000c031006e0002277c031006e13ba2c8c0370062198a2bfc031006e1ffa2aac0310f25153601880370cf50c4e018831282c300dc0188160808700c401b804285e300c401b82f0813f00dc04f453f806e3ad2128c03704a114e60188ba48a5700c468c452380623b6a281c0370ff9140601b867c89bb00c43ea44bf80622eea257c03700623baa248c031006e34ca247c03719cd123601880371761121601b80311c291206018853888e300dc4194459806235a221cc0311abd10d60188037120d10ce01880370fcd103e01880371b89102e0188728880300c43d343bd80621d7a1dcc0310eb10ede018875c86cf00c4500431b806200dc4f14319806200dc3c1430d806e00c430542d3806200dc3b142a7806e1d82144c0370ef5014601b805084e300dc3bb4269806e1d6a110c0370ee5077601887f6828f00dc01885ec828700dc50f40dd806e279a035c06b0cd60372080cdd113d1037636480dd0c2e17f206ec14300d61b2404581dd03ce088407a86d90d9a1b2c2fa84630aa615640a380b1096a338406e8100828f03d4231806b0d92022c0f181dd03ce1b5c0a8881e828701ac364808b03ba099411080f50d9609a42fa8ee108c602942ae86eb0b7901ae11080f50dae1b6436586c919c601ac13485f51dc211ac03285b70292050c2ae86eb0de20a24200878080d7088407a8ce30d96051c770846b00d6019437586f1029209c462d83b884e31b5c36c85030f01051e110814701ea338c36b86cb0d9209c42ad86eb0dda1bc42ba86010816292466d85a11bbe0034270819d03222454212414781ea338c3658147054e168477084e119ed0a9e07a8ce30d961b2403586ed0de230a4153854d04e22b4c05283b919ca166a153c6cd08d617ec6c7414781ea1b2404581df04d217d47708463028e14b2134c6cb0d9239ec2fe422181ea1b3436586c90caa0a9c1108ce31b4a232c1dc84bd00ca09a406d81df06ce051c1418a7284d303d436586550d92088467188cb077212f46d282a7061a019436b81e9103e340c0a4887511d9088632a82a70dae1b340f181e704be077413489ff0442207a08ec6d9023a04860748996823b1b6408e86c90b7e263416989930caa04847b98689132211fc3218dd9094e3a2441b41218db20b4c4c986550c1a04742df898d0dae006c36686c906320484167c637059d0c664c8889d1bb219d469b41218db2047416989930c1a118c32a88430c2e1b5c36686c906320484671800511562e14134822101210c6636c811d05a6264c306846308d6195442186d70d9a1b2c36483b9061a00140488e271c690c3636686cb120a078c0ed82830b32019406880b085a71b6408e85bf131a1b5c787801a859f185c58b852c823b1b6408e898d0c4603d44c786a50d9230b436c86d700362644364871d171619d44c9860d0caa112c3218bc7094e15fa0aec7530c460d7436b801b0d9a1b2407b8941185a3a140328721025205bc418411d8db21b5c00d80f51322263c35288c508f235ac2a088db106e1f2c2298aa5107a22842c3815d006e1c143808b8b02390a6e21784df122d07e67b589a2837f192c28387d282f3104c1674095875a3ac2039c1bf02f100ee3c8830d05a601cc203805300760d6c08286e510fe2a04552883d039e0a6c18c83cf07de0fc4006809509e21b94443885110fa22c44fa86a519fa2f2c0fc8c4b00621b94443885110f50c66029829b07361d2c44388510701073e3a5805306b60eb41628aa107ce) (q (ReplayFast.packedGroup 6 0x4840ce8e7713190676074899700a626440908543099e259c24e8953008211fc23c8dd9106e20ec41e88130b0a376c3bc819d08f2376441b8aa50bae30743168700899f009c502449d8ea61bbc090c98f00a20482200c84f1126228463b85c90e021c1420084d5091d0c662b9831888ab1b6c45d88de88a739e4734832c884b135c2cb43bd83323b621bfcb771f2d04b60968a2100190da6254858486af0d9466442e3910e214443e8a750cc90a4654086c1193215142a380c708a6176c05c422b88421aac212420983c636e2103c2030afd07464ea873a8187081c1048291052633ea05bc0c3077a1e3a028c0b700a20744311886483a301443a380b70a86009c37a86170d0902de05b83690add02de1ab805100a60594294822b03a225e446088b501da20dc41f8a81107a1fc42a385450b0a02dc21884cf1926259424e833703e614ac15d831083a308ac1ab805100a605942948027017e205441488b1100a16142c384a702661d2422a81d10fc602441ef83e710f20f2c28780530a86009c42e805302ca14a445a837f1eea11bc2bb865b05c6117425a422b84561156649805084570d5c2a180510456175c4ae85770af61bd2115c05302ca14a44a988b912a2253c0f982b10656210436387b317c2315c5448837108a20a423c8889179616146d18ebd0aee133c295816112ba1e14117822b0b210d5e028854308aa0d5c459857a86af014401383570e8e2b3222ac88f00a1061e53a88050e42080c58a8587030e15fa028c5430ad6006c27c889f154a1c04294883d0b0a1344382825b0b0e057c452885111421dac2d18023086201444058455172a128c1f545a389f222844168d5289f3006c29485830a86009c27c854508961834385856f06d22e2c35a44f9803614a4414882d100a224c380870504b6161c0af864d0b0a134425387210e3a080c0c386750c5a13e41ae8a028aef014c47d456f804e1d4c566456b81ea05922accaff165515560a583928a9f2b9c1868822854b153c01386171a4628143a98a53132e25d437b83690549153e69180271476265c013896109c615c44dd8e0d0e16261a271c02709c5146e3b2800a89ff06e410244f7991220da270c5e3087e17f2266c2c71ca511c60b582d4817302e406085a688cb18c4323445b861a05721f8ce0308e10dae1f8811e86a727d429f404380861b9a08bc1890afd035e06b8116863311a41b58c36822f0d9408b420b84163e74345864484cb1e5c18c422381f2234a096c04706a61194032807f08b6088c0ff84090259088e111826504491196232851b094913260b286e1138105963a9816487cb17941f242a186ce05720b2c0270c2e294c0b289810542009c30b86f706d2256c529898102ca33044b788c313550a8601382a11a521dd44da44b5822a0b42258c2c51c810f2e03d80770b8505de0bb83cb05ed128618c87c103f512362c38481907a20da0cec431099e1c340ce44578e9e347a223c50d0905103623484a1094a13fc2238445173d0dee1bd84b087eb03842b043e58bc610243d643dd80e215721cec3a300610e062b0846b1d09063e584871918e20aac0c7437b90360c6a1afc0d906be079417c435d8bc2190a1a3c61b068e153a1aac63d1e2d09b63678e3101c1098e2f08cc70c05074e2098a36833b133c22b41998bc6179406541638a6a0dea047c2cb011e003208cc1d3074e310a047c3f50cb5022e4e38983066a264a035c14f00f214dc0358119011e0b441368ded07321b246718a73073a066c0b184c905c613840dd808a82c7053c1c98ded097a23b40b18064811f023c32a89ff1b4a0904671408f88c6178c035814f011e0664539408f811e28d20ccc01700ee14dc671824d073a386c25c8e2680d7053c03b853700d61d540cc8ce314e60e740ce82630ac209b425c84c500ca09340ba8e1a84db1d5439d82e284c714dc231873b1dc10666035814f0a6e066423182d10e761cac6f641998a6e01ac3aa814f07ca37b436882c5146a187c34f860304da098a08cc14f033a29cc29b83550232053c0ce8a73033214dc2fa872b08c619541688b8501610d560a7819d16a629cc29b85590233023c03c8a3509ee178c08c431380ea05442d0430983ba1c82181c74b07da1cf2173c1f917c10576328864f044104a668089731472265208ec1df1bc903163a283e704210256361887d13ea0ce40218481196e0c6203ec87d1162221450e83090ad5009e074811d012a0b5c1588129004e01f40ae8961018a164c02585a306aa2a8a0aec5750aee26ec2c988db1d56112c2eb860d139101f607480270252025408e807d136223bc062c0e9023a2eb441b8a81102a16fc4dd407d85ae121c7538b810b45016e2a185710aea255c45c807c804f1b5c094852f0036296408e809505620cac36f80270ed203c4077805b04060c641db85db02b9016e450889f0f662a9441e865f0bb61c043828585076e0ea41d384d104e1009e04a81290a5e047415886d700361b345f8809100b621043da87b3113e2084449802680b714bc36b801b00b620dc44f8c590add016e29786d7023a006c3668aa5107a1c142c3839b0266016c1c988a1079e1fac3e585ba80fb01f441b87cb154a213c45087051e9e0c4a03ec2b102ba14bc69d807d1a0a2f2c062889f114a2a944288cb91e9e35346c340c581de) (ReplayFast.packedGroup 6 0x43c46a81af136a2dd45e38701074610920d7c74b025a26444cf82b902961b3436481b3138605944e080d70dca21f44fa810f137e06fc0ea8f1112b6244450b8311079e07cc0d7896e83ab1a1c1e08e85077e281c42d822304dd052e0ea815682830eb408789bf03ca1ccc25889eb048e038c693814b0282179c674417d8366270c0b289c101ae04b4372887d13ea2644016817c82af27140d989c305ae055a0eac1b3138605944e080d7025a1b9443e89f51322043c4df88d51d261a1c3a5899f0e720ae41e7853d065613c429f412d836604b44e141b3821e09ac4df410f8366043c4c8812d806a04b2087c10f03671e444e1410f82ca270416b88d501ae085c43f888510fa2a9445882c7021e083464d899f0572350413f877f05121ef40eb81b30bbe08cc0fb81b68367350413f82210a7207b2087c1651382035c10b887d13ea21fc17f896f021e26ac01d891103aa0f340d941d58d8a2e620d9c21710fa22c443f8bcb0ace21c410b8885143a235415e83f0821f25bc10b887d1162221450e887f01ae043c0d981d505761b0c15c899f04b211d215dc165042e21f445889c101ae0b1c43f8aa511aa1dfc0f6899f04b20a6e5e7895a84b30eb416280d702ca27041ad8f3105ee2f444da41ed9a8209fc17841d582ca270406b82c7042e21fc55288d50d8a1a9429885330a720ee40ea8f31133e350413f822083ab085c4438add10fa27d4442881301ae0bfc4ad8911142e01046f18ddb02220c6a0d9c9f505fe0aec0f685df0efa0c44420823304b1043e4b7821710fa27d443f80d705fe0b5c0e6810f03aa07b40d9831110820a6c12cc9110d4a3cc44cf41d582ca270406b825911aa0bcc0ea85390f7109663288259171d043e17f816513820abc15c899f075a379417d895b1222043a179cd71042d0b1e3278bf88537059410b89c111fe25ba13fc65107462e3a135c3c30f31095e12b816513822ab44e180d70dca21f4458887f037e14944df81b111aa15a413589811912267c13f8591132109fe372887d116215a456b8c77110e214443f8bcb179e03bc158877f07721eac13f426b81ca095c583891101b20d6c722425782ca270455689c301ae1b9443e81bf137e226c4e242458e8a3b4a0dfc24504d605944e089c301ae1b944e18245037e0f9c4cf83ed132221f44fa887f01ae05944e081bf079e322415c8981168e0c3c16381df12de3aec488424582ca27044f881bf079e1c844e241db81ae095a0dfc1bf047e17a400b8165138227141b2899f19f6092439988ed0cea05ac42d82450536018c1798cef1302076c685896e86cb27141b2837f955a270a1b2c1651382035c54880d702ca27042f48c891302077c371887d13ea195455f860312de11ac0168f1713210d7e39988ed032e071e0b58012837f06fc34385c0837f17a400b8cfb037e06ec0e3836506be093c321436584d617021afc64d133e05944e089c301ae38cc2bb898086b306246bf42f3876a11ac30181df05e60fd2104c62104110a6616583f304e711c41cc425782ca2b244e0424598161422071c2470482091400684b7173a038a111c4e70881085e06b836483cb0f8c236407d80fa1b9a041c99112b6244404141af855a0d64211410f8166043a0c6c0df16f905f601a896e82af05944e080d70dca2b5c46a8400825b05944e080d7025a1b9443f8aa50d4a2f740b289c101ae04b44da86e510fe2a0427a8546825b0b0c06b8165138204b44ad81571e2104b61a282c319f20d540b289c101ae25bc09689ab008205f40e68a5f03d6015c08989c50dca2214559821704e621f453a810511aa132c555829905ae0e6c12b81170a0609a42788e3d0635044e372888715ba044c555417d82ca270406b86e510fe2a941a282c317ba0bd2096c1651382035c372887f154a04b45ee80a6825b0d141618cf90a7603dc1aa4117868a0b0c1f48421035e063403b84ff0645035e06b839b1552132206bc0d702ca270408b896f06722644161834312b60cbc17b86fd016626d45de8b210991045e0b280d7065e270408b89b503ca04b44c8833b12b60ef4264887f15022a94382870107361934774817d0c0504b606b81e502ca0dfc4e0411782ca035c4e0811713220cec1af895a822f0d1c06bc32f02ca27044c0833f066a0d044b7895b082a26444c081170ae6035c11185730c4e04b2111c1ab0445045e0b289c113562644370887f10fa322453a899f0b9e27143908b1518fa080c08b45cf85960f8436d874b158231ac75045bf933e322443f84c8806700cc5de4415936a05944e08b2f02ca2704449870505c210522ddc82d0f660b6c5de4591919e114c3a5829688a70fdc36d82cb0d1a143c141819708a50d960b286e3138103261b280c9024d10de2f2843687bb03841ee456f910e21441718d7d0afd11fe56b82e3059d06762b7849d08fe21f40ce447f9326014c23f85bb132e1d0c2c88be10baa2eba2ddc121132a014c4c8880508fe23142c284a9046e1b822d1cd2f08b516465a887431bf6298211bc87f107a2a943808237030115ee20988348aef193442d8b8f01b637fa2b7c5e10caa30dc24e44e38e02265a24ec05308fe067443e88b11ee9067660a81218242133c4b3849d12a623140ce899909c6263423c8485101a1de4225860d1e1e264a27cc0270e15138e2b884e2833b))))) (q (q (q (ReplayFast.packedGroup 6 0x5407a862b0e3a227c552883d00a2234401886a507d5009632e8cd4802b392c0ca801501c223b429b873302660e6c1af810f0a4a029415287370036016c012842e80b719343e283fc804b006c33a84a700b6163200ac0270e7600940ca80271596179c1c780150c9210fc0358d73141101ae012802715960e3c2f380150c9210fc25d84a70cc201ac1628133033200c405286750b7206fc00d858900b7388c38e4015832a00940138acb071e016c6b989ef09da19340528675054a16e45fd801480b7009c56582c5004a118c2b0855b02d205fa012c027014a06540d48acb058a009431d83951b2e016c22f840480b715842ad817502fd00960138195014a06a45658661004a02ac09d855f0ac2045402d83ba8277117c0bd8064822b15c4013806b159602942a985b90976111c25a40ab804e065405281a9004a2b2c1628e83004e04ec34e8d1e80d701ac4ff405b8e1e328c6384025804e065405281a9004a05d41ca863f08c6009c0ca80a503522b2c25a89090a1a05ba012c027032a02940d48025087e18fc6b98560804b009c0ca80a503522b2c2f38649070607442b880250d261a4424181150aa60aa2012c0271a46065405281a90bce07442ba80ab0cc21924035803115960e0c7b282c5024217040128717054a006c2ba867500b62092012c55302e612d40cf850d0049074601381d083530b445f588e882f71b44168843f14f505be2b88482814b02940eb838f05a20b143688027032a33ec035824701c2348c1ef85c103b615d4055817b1d0605bc0cf800d09821dba0bdc0271a46075c368819519f60384052824100d60b440ed857501560f7c2e0838f048e05ec2b081a90c8612ec260806518fe00920d4c19519f603840138d2303ae1b44052806b05a2076c2ba85711c960a94018864d0a5e39c4444417b832a33ec07080a50482009c03581d70da20b441c181db0aea15c41ef85c11a460e3c018824708be154c21f843d00ca05ec0d4800d0a22144c2978b6d1111076e72584630ab6243427684df0c85075e013819519f6075a02dc0ed00b625420dac52f1be215a2035c247048201ac6818ce3001a141c6ef8313071e0dc2052c19519f6009c05281b50da2124c16841b5959605441cc40a5832a33ec01381b503b62b2c052839883b7076c0da819519f6038436882c505a2192c21f855b0aea3a0c52487a283b706546b981ed03b627bc2dc41db9c4e1f720dac1b503b607b627684df0c8d076e0ca81b51ae6392c2dc41b5832a33ec070802711ea15820cac027036a0e2c0ca81d781c22c8a0cac027036a0e2c565838d0cc217a429b819500c2195428441b5804e06d4330824903ae1f640f241d7836a1cfc12485e90c9a282c15283e70762006c503867517f506fe3a083ba836b0384013873b07ce006c72582a503ca009c56585e709820e2432586490cea2ca20d9c65b05aa017c0b5843a8027070465883991de20ec400941998ab605fc2b041898122268a0bec01b139d059625684a90b4d002e16183291d1a002a0abc2691145052e2f48e9a800707ec0da8003171100661a482c31a86006442341418a7617cc76f412d8bca1b240cc84090692146a087c25701c103fe2f1880881270adc1db4031812600c44e1875101fe084409640ff82ca270404980ff136a043c4c088d5079e0f840f2899109e20ac419a86e5113221f423d8352825b04b401889c30126031407f89b5021e26041b08165138227144df85d717162ac420e88a101ca264456b8b7b064d04b601889c3012603144e280ff0d4a0ecc157879914aa26fa062c75107660f9c0628c450e72143c6bd869b1965024e07f80311386024c3a28245025a26fc32e8a5d151e289c2748262825b05944e0810f1302267c15985d70d4a34fa049c0311386043c4cf81651382271400280931356188426c8c11137d024e087899f000a03fc01889c3090e024c4df861b19d904463a285af0489024e0b289c10dc221f453a8885143a21fc43085d7138a00141098677174e128c6ae87231c7a083421a89e9094206d4239809281ff0dfc018c10f130200c42df40dd8816174a06bc6430c621ae2018c165138204b44da8031042e21f453a80dd1356271458a88b1110a28741b780d703b62a3463e8479050203fc0c4857f0d820c2c30840dd938a18642348059171626fa041c2030add00c60b280d71382043c4c088d50dca21fc43e8887154a27d456e885102960ac40a08cb90106041438087050b9a17241d3818309aa00c2041c5330a620bfc45889f511aa256c0418cbb1d2a0bac0f981f7008b037429c80450221052e3a589910b16233c14b862b08a505060b289c101ae1b9443f8aa507ce1d2c09689b5021e260438087050c9a0e6c0a082af0562264422a8839052d05064388841137e17540df86870c861f740718a10825b052c0b289c1021e260406b86e510fe2a04552812d0a86235438283a70281052e0b289c101ae1ac20a0c6a5150221042a385db0bb202e2096c92d0e09043e0be81b3138605944e080d7025a1b9443e88b11322043c4df81570d0e050435281cf0535050608789bf037e05f40a581410caa0eb436486430c8a13f426080e300e227ac7898fa883ab0f6c6fb41af84b61fec62583aa82fb267c0d7817d138906be4cf8165138206cc4e180d70dca21fc5528d411502) (ReplayFast.packedGroup 6 0x1ce2109c52f10fe08dc3278c0284230b5c1a08193191225820a5c4790a99009e0a58026825b178c09641fb8b0616e20fcc5830b6905562c1815483e3160c2d941ed8b0630aa018c5a1006107862ce803082a3054401841db8b4a00c20ebc5a9006107462d6803082930524018414f829e00c20e4c4b90061071e2d580308383130c01841bf898a00c20dec4bd006101d603a8030837714dc01840438672010a0d9c0590f8506c61f6845482c3235c07a41258c36049209fc4d30a3102e62948368803f007c05c40d381a604fa010c02102c106a631081e0833f008c295419b8dc203d2096c413025904ae2a8812a8333188476b41978c4e28820cacdd30235064e7cf8188830307c4054417f8e6206220bdcf4102f905ce545811a80d301a4090416f8b3600c20b6c6e108f221f445889fd1b921a04341826482d70c6423485730a6a242458b4007800e370a045c007011504a6003812882d3001c1734167800e07e201bc007006d055e003837c8277001c4794135800e3d22093c0070af1048600389728237001c46e4115800e15f2081c007138d03f6003899481eb001c4e640e9800e26ba071c0070b0102a600389b88143001c4c2409d800e257a048c0070db9023e1018250811321fc0c08c0280fb3414297809d1b5a1ed4410858680f3055c2e4405388f201f200dc07900361a1c32a814b0bc2190c071805307ce1d2c12e8aa1047e1a7c1274079811201e42f086870caa190c00d80530062023c30c861b119e33cc373887d116214bc444408f8caa178404740898bc21a1c32a86430036014c0448619011f17fc48080588113178434386550c86006c31881670bc21a1c32a86430c62023c00d861b009a08fc3a588cf037a099c6d88f130d76022412584110c06040c0978f610aae049a047c5e10d0e1954321801b00a6141c1e58d311f8901e603c8619011e1d2c143408f8d0e19542f0864300f2186402984db09fa138426340798bc21a1c32a8643000e26bc2538053006214bc5b18481004b014c75c80308037195414f401387ee0b2c36d8013065a0094658827905160814009801a804b0b2c1fb86db00260cb401281c105160e1c32d4029943a110a012c2cb07ee0e640b58013162e006c36d82cb07ee0cb4014820505260092014c6db05960fdc1cc832d00a617940dc80f5032e00a42ff401b8db61f42009c3f70596014c00982730721004e02982cb07ee004c00d828f004b0f2c759401b8cb6093402f82d48027006c165805307ee004c13b832f03620394012805d8dca21f445880e500a634140184025800e014c01888dd138e14bc68288370f9620f460185870b0a1944317884118ee02840b2401b87ee0b2c36d805300f2006c07a81c1065a023c13b401b85960fdc36d8091065a0c9c02e801b004a0a2c20c8390804b1b6c16583f7004a02461fb82cb00a606cc00380e500f227341fb82cb00a601ec14c828b047209dc19780910e9a02a416a816d172e2bdc08d82cd1375024636d82cb00ba006c02983f700f60a641458c6e80bb0fdc16580e9012203f402e865a81fb014c16a805f02d631cc13c40e980f20fdc16586db00a603d40e080e9065903d61c881c7073103a6165805307ee004c13b8079011f0d3c07e407987ee014c03c807701d2066c0c982991d660ffc047805b03921a6434e85fe81d30fdc16586db065a02447598e79032e39a2048c0070db60b2c1fb8327065e0cb40f589cd139219d455d405185a21552013c64501c6190a012c32d0fa2081200dc6db11cd0056347800c8013001c46e89a3138e04e409a8164800f13e40038027140a014c07a400780a200244bf801501220acc00d86a516c620dc4388c89136e0a943a7800680131b7c012817d02221b7c012817d1d4a03a4004835081d3048401882a50dbe00940be8ea50036121c00a8091004e14bc4448837191216dc5028964804b006c00a8091004a04841ea80e9054a2fc42448a9c804b1c6c00a80910ea63c8a00dc025003626a4028c0510275006e00d8025004e28ec30e88650e3608ec1a58121022a04ee07482a4822b0054048805112b225fc27b8bce8037009400a8091004e006c6918121022a1c2c0024115802a02441ea80271476214c1528051195e0c1c2b540259a460054048802702420094752845700360a941ea8721113e322476082c912f9009626781150092009208ac121099e005404882b912d6255c0768337022a00c44348d04822b00540488053181a006a087c4790a5e315a07ac015103d0296029803080d71f2c20040158ea603a4152806b00a2133c69181210562005401380a512e225b445e88591a3e25ac4a785991e3a014c00d87cb01572284277871c814b01ac6918121066203a41528051056200540f980a501ea1a9401889b71932210428587e913523b045c840a58ea601ac2678d2302420ac400a802710b2347c052895d12ae175c2cc80530e4e006a052c753004e347c42c8d23024207cc0358331099e0ac400a80ed1546230c1888eaf135a1fac43888a1092e014c00d8af50e3901ae07482a500a2348c00a8121004e28143a984f9130625fc4b285d710b2347c2db86c504c1016e0dd849a804b15c430e840c802b00941528051002a00fc01385e10caa01ac00d805b0cea19140a582410e1607a4421406b804e3a4a02dc025054a)) (q (ReplayFast.packedGroup 6 0x1fac0018f311936069404e812100420b1410380fc804307cc4e940039716227c4308aa511421dac3278651023619340508cb90efe29540ae87bf103214e401085d7174e32946f581f5000500862998b8b114a2144450876b113e175c08d8b25004207bc074878715b20c64117847d097e027203ec5e515e101de2f184630bf901ae0e8823680330ac40c4801301f9002e36286c30206046c005810500d602a403b818902ce0b0415c82b30142006407a86510c9e01f40c88837109a227c68280e5160e025c0be407d81ea02a4052817d056602841a782b90582041436286c30d4204ac41b884d1c7a35f4362808f0ad100660b38189056602841a782bf05720b04054810502360f0c59f8081003202cc0ef8179085a0ee43ca807d00ea07240e3816e80fb1b145de8829116220146bf8587030a03ca03bc00b055e193403e80fd056202846f283ad06b60474453817900c204cc38b807702aa088a099c07d01fa0ac4050800b06b6326c090806b01521b14361810301ea073c0be8857189101f603580a90016040c326807d014a05f411f80f5069e2e2c095c6c50d86228444f882d154a1a842a3870505be028203ec64d047e01ac054800b05fe041436286c3023603d4009817d000220dc426889f00fa35fc04bc2031afa39cc128406b80161b14081811b0c9a01ac04b812b1e62028415882b5056e03f40a387170265051e005806b02563cc405082b101fa0e6c1d9801302fa001c0ab412b855e06240b382b3069e028470080d91d0a391423583f4812f01ac00582af0376025c0c4816705660d3c0508e0101b20e0204bc0a502fa01ac005864d1e62028415a82b70386228444f87cb154a025c74380f4812f040c08d864d19720c640ae80e91a760d9a035c00b055e193403581db012e3cc4050825f056203f204bc18902ce30d415980a080d7002c15781030c9a01ac0c4816705660d3c0508e01025604b4742826d012d01ae00586c50206046c3268f3101420ac415a82b701fa01ac445813381ea004c328831904ae03a40ae816506ce16142408d3a80d7002c79880a1056203f45568133002607c2005c6c5055e193404e800b01fa059c15880a1075a01ac0a381a503f608e411141fb8c9a002c0b380fd0562028403581470792069415786af03f61934005816701fa0ac4050806b028e06941d6809d0d8a018c274872f047236ba0d2c1db03ae01940f38499047a100c038c0ff00e1051e005816701fa0ac4050809d0c9a3a7407a81a5014a05f4081864f05620ae408d8007028d069600580fd056202840b3809d0d8a06945508239826612345d641a5801603f40b382b10142193474e80f5013a1b1408d817d08021f2c5e7406b801603f415880a102ce19340d28e9d00d507c60be8007047101ae05480f5013a01ac05482b101420eb404e86c5055e07c417d8223116a04cc24641f1815203d405086c5023602cc06f8547154220b4200817c80d70294035817c834b002c07e81670562028464d81210c9a069407a8a4302fa3c2408141a585620ae404e810302361bfc0f880a502fa001c327814797162adc452848f10a20692035c2b1023601ac45a400b8d8a1b0c15781030c9a093c07a8147068a002c10781f1015202940be86a10e59083e1a28cf902560d54272826d012e02b6136834700920d142f1853b063e029c2d8841b01c62ba424f409783b61acc61b817d06c603a2005c34501ea0abc326820f0d9e002c67c80e11c860d52005c0f5022a203c054864d0d9e2afc02481210d96027408d800b012e02b4074845d0c321112107c64d055e0d14361811b006a048402482070152203c10783551d0a056472780a7143605740c480cf10520afc2168522841f02a404e811b022a025c0748619017b148420f40978d8a1b0c2e3854108f207bc05e809704b2236a103c34519f20d5423585610ab614ec61b80e2828f083c12780a105660624009817d01ea0bfc04e86c50206081c0a38b69015209845be839b000e2ada130c1bb149215842ae846901c5051e08d8829150220b453a884d112634bc0a3871c841f093c05082b30312004c0be83e101ea02743628103023609840548b69105220bc540882d14ea2acc42688931afa34bc3828cb9028e0e6c16c82dd02ba1c7c5be830d064209f413a8f77041e0482130c0a10566062417f809d055e1934103825f87c2076c0eb8e2706da01941c8825f047a03fc0a8420782fa0adc15a82b301ea1944362811b04ae05942c2883d109a227c6978d7d040e1c8212cc44f0541095e07a86c519720ea44468157100a1bea127c64d047e06241598b41014108fe1d988b684731b14441871c846f071c03242238fb60a3402d407780ee016c275415582aa071a10bc7130e22071c547416f82de359401841c39716040a0c8c83d032212b42c24191907a21046dd82bf092105860b08960818b14bc02940bb8bae19e423b40b78a5216f205ac1c3017625e4052887d116234140778bad0a5e21fc41e8a811182006c4c18191079a261c55680c512fe25ec5308bbd016a355c05b40bb81421b84052801b130602ec4c381919182084a05dc88710a221f4458887f150202945568c0912fe06445de834f017625420e1c6e1014106463a583cb07da1b6c10b85c30506064419183270852070c1568204842f1b6c1f6874b0d1a) (q (ReplayFast.packedGroup 6 0x4ac02a8111005e040202ac1530ea2199c659806b013603ec1f68245183200e454784e900aa07b4279415b82a61d443338cb300d6026c07d41538ea2026c52e8e75103a2a3a07dc12b005e272c07d8dcd137900be01787ef17d104e63d08844813705d4333861b1c0a1d440ad82ad02a62c3c09c8a8f1832026a0bac61b034504e63a8813902e9068e1a682ad0ea2068c547866d17ca1c420d1c7510a3d01ae3a8806a82a71d443338d9b09ca34f204dc2ad0c4e1d445878a8f01361a5438c8417052a054a098c1a3130501ae10b866f161201ac5a440d586b606b406a8130835319d4021404f9afa17242e6854f009e102a0d2cbad1325068e1a0895c834325641a0897e80d31aa403441919b9626820c1c1830b9906166b58cad033d0606370817b8a5221fc43e888705c62a0441e8a7510a2003c2a2858504062c54218837a82b31f34771806a828f065446041298562372a049c2b5012504360de8031002b00540a787e0820326244d389cb0dca14bc2eb810c81bb37644d94017802e01ec259824c8193215407a408b998e05bc17e406d837a1922030c4cd05ee03843cf8412803f009c4f540158292047c67581508013056400a80a502f604a415680a10012007c06e832f00c2011c313814705de07640ba86b903fa1d44289852101ea01b400385e1041501b638e8101114a06244288e270ba206840364061802a02940bd815900c219d4074808b01920372030c15901d2022c00a80a502f603740308007019311e45eb87cb0ed603242b64061802a02940ac817b0012007c06e81290c360182045c159002a02940bd80dd01420ac4004801f0252022c36085d5028e0bbc7ce8a550c8a040a045c1290302186c0454181802a02940ac80e90d8205ec33a8c2e8117002409482ad0d7218c42ea86430bae022a064c3050c29005609481590012007c00a80f50ea205d40ac801501ea053404585d701ba02841588078802b04a406e81590012007c082801502f60324297811b03021f2c1c2889f154a20f415183ea8303228463a82ce81930564094801f01ba028415880c902d601e200ac2ad0e960dac30d8014823f06fc2f3864280c30ab435c814d01ea0ab405086310302018428e811f0312040433a8184823f0ab40f281850fc21a8c08f41858bc233a20c0c6311b361a8c1ae4165838207920acc0dd066a02d44c48159011629c4370888510fa287453a81811e35056609480dd066a02d44c4815907360cbc00f81050c5605944c386e110fe21f44438aa514ea214458a8c7503aa0b4c433830d0e02096c0d786531a82102c73f418186021c7a0bcc6430a0a06f40324175828e026a0acc12901ba0cd4197815902ca2dd44c34165855a02d44c4875108560684448855912f5056606e8335016a26245ba8987076629dc4bd41558e3a28fc2e44139855a2c243a88138803f03740d1801f014104ee2978a328013195404580dd00120cd405a89890cce261c58b81590c9a055209bcb17035a0ec4115400980120374094832f01420ccc04e813b02f60ab43338b170cd2195407a81ad026e0274326816503ca1ebc0c44165835a0ab4326842107361c0c4468a75000e1c7a09dc667001204ec094832f055a19a43a5812282730f1c1ab40098c9a037409482ad0c36199c58b86690caa0564045800902f6022c0ac8129055a037409c8335130e05564608a6b0dc221fc442887d110e2a944308a1d14ea214400887031426380c63a8255081d04e619780a101ea0ccc04e81ad14a204de1e783d50842389c0c44037800e2fea004c4f10c9a0cbc05280b50e961a3419a812316861af408d80f5079e0f9c074851303121c041bb8379112a08cc1168231001204e409b831b006e113413440dd82520cbc07e897903460d04156861b02aa2664052801b0e96022c1b580150c9a199c58b8669024605641e783e707de262c00684f10d1a1af428989970e02225c1bb837910a208c409b80dc802b1d2c1568e57198600520aac15502ea04a430d82ad02ca19d435c86310cee0d74045417581fa05d4599864d09c505d6094861b055a1d4433386b70cea05965f480fc82bf21f453a847e82ab03f40d18129008e25e419782ad0c4e0bbc11381b902aa2c5c0d6815f0bde08aa0afc0fd034604a40b58979065e0554333864d09c6224c3e58b17035a06040ba8d8d0fc905560cc81470c4e0bbc02382ad044e06e412e86b90ea2144c290899700ca17bc0d6842107622bbc4c5414785de189c156831c8267011c22e8097035104ae16b833f00d1004e4cb80131349009627f860280171774005401f86660272005c5df003d000e001817d004a040c00580a50bae0322087c0f712823a3a057c23303de06da03cc10f01d100e636d874b0da2178c2f281b1015e081401c4025800605f4052852f000605f408880f50206193c328800b014a03d42eb811b17c21ed4446884b0f6e20843828dd9004a161c0af84ab00f103ce2c2878b0b99032605485291a362a24195884f18ae172423c847d027d00e601c832c812f06b4064408f82360c22040c61b00f9000e081800b0006352405440038206193455680030312001c0408c371baa03a2040c0f5010200d40508c890e59020638d8121000a020441580fc81031b44367812d041e081a001caad01ea002c081864d000e352c0dd8b8b1142) (ReplayFast.packedGroup 6 0xab407a811b0c36178432a817301fa0ac4000808f03ba02de38e83cf0cea0032000c0b71142227c4168000816f1c740aa8675016e21320b9c6550bc20ab408d861b0a4e025445088a503ba20b43e58851056a0adc5e3800f0309025617f836f012a05540c3884a827b03d4050861b0312322409e889f039a2c7c0e14053806e014c4de815311ca2624372887f110e2a04552891d10a20764382825b125a050c4e5823b10e1050e315806780ce165a080c1591912267207dc5e10caa0252075ca8100032dac000409587c20252029c0370dca21f453a8053007e0ab430d80eb0dca221c428887d14ea19540aa40eb820e038a04dc3e110fa29d431585e10caa05ec04acbe7001b005447686450c8605e408f824703820ec40064053806e1b94022805312fe041c0b240538dca21f44588a750566371c0ac8e370fe501164ce8107021900de02280a100a600140c4817d01ea009c018c003006d009e2f08655004e30dc45080e90f961dac6ec8c87006219d40eb817880a705f408d80f500a60dbc03e81030006001c5c585d7113e2a946c580950f9e03ea03ec1f1012201f204accb9002206e2029c2ad0c3603d40c48c89113e2e2c38e81030cea178432a86b90316026a022c0450dca21fc4428aa5143a02540a988e5131225dc7a58cb90202272c2eb82c71a8e02240a189b300a611e405d88c703d603ac186815d04420e9c5c740eb88f203ac63e896301ca3b420a1c1830122186407b86c903050406472887d1162178432a8c37136637640a581bb0202266204ac6e510fa29d402280050286025401380e2812b011400281950dca050c43e8a75004e02545358a8c812b1b9443e8a75110a287458a8ca103ca2e2c0b98c75012a2dca0f2ca7519422e2c46c89ad08f20dcc242816c832b011400286e508d2186402c8083032a25e40a3896514d6010a0cac4690c32016402280050dca21f44fa8a7501062a340af8285062e0ac401041838c3211a40dd87551a121b442f181b302a222ac0f483af072d050e43e8a75119225a438e872104062c543f785e10caa30dc4cd8373029615fa07fc5a30e01009e32a85e10e421c741fe83cf0cea141401381e901fe33bc16883b1072501f630d865500fa01dc16840e3971605da022c61b055a01144c48a8d0cea29ac04fc5e10caa30dc06b405184fe0b1c1344045855a186c02281530dca221443e881314ea2e2c38e81770cea178432a80590d7230dc2258513029a0794245404581c6027c02280910dca050c23182d100a201f630d8655164601f407041438dca038c022861b00b2014602880538dca221450e8195139626cc4cc85d708f2014c05d86110a62050c63e40ed8e02060c22d4051855a186c02840ab83ae076c032404581c6186c106848708d205ac02c81950dca21fc43e888713ea22c456e80ab12c6272c4cc859f0bae03b474a82b1062221043bf81f70a660112055c61b055a0144372409f8c3602ac6e388c91316266c0f780590896027a0f7c9a70fde2a320dccd8b044102ae30d846900b20654372887f15ae32244d3898b01562682071c61b069a371c0f783e1059607c405880e3086e1b944438add1ea6020c4e58213028b03dc36485e310da054432d40f7962203dc58b814906d9038e05881f107c20d34156861b0096038c1128201045206e402d80e103ea17cc23584631c4e04940a2839483eb186c2af8909162e36dc66e85fc81630b2c1f0834d0c3604dc03e807701c210240668cdd016217f40a2846b024907c630d85e10caa016403e807708d604940a2836c810721f453a82ff01061c820f7c2ad0c361b8c43f887d191229d44d38b8b1342178432a805900fa01dc2358b1101c2049406880d30fc2035a064c3e117dd002e00580c882c3002c0b041ed801608420f2c00b0b250766005851482af002c0ab41d180162852091c00b0245071e0058f00836f002c79341b180160e7a0cdc00b033506be0058f20835b002c56741a380162b8a0c8c00b1dd9063e00588e082ef002c4e441758016265a07ac00b01e90596005898682b7002c4b04159801626ea0a9c00b13a1053600589b08223002c4ba410d8016269207dcb8b1c9a227c11a8f34806306ec00a80fb02ca00c207dc0fb002a389c202839304820b4403281bf03ae00c2080c0fb002a0db207dc1db0cb20432009c0130dcd024e23d80928027002c43f887d10823d5c1588012813718c43214051910e214443e8a7510fe2a94380864d02a90036028800c80d70b6c16c8aed1f1d006600582b3003101561d480c107f100560a4885b002900be370800110fd002e3c88aad001600bc0a68102805f015405282450016028401780fd0562026c3338c19151e0f1427480fb0bae186403c4055829a002c081817d0152028401783fb01f9002e55687510cce32cc04d805502a61d443338cb3005e298403580090136056c1228c190a5e0e6c54783c5099613a40c880fb0c321b9c43f887d15c221044378a651ac60b9464c8291001626b207dc5fd0ce61812017c02f05860d1407d875102b222b45a0817709da07e207dc3c30ea23c4467c818e805f2ab4017806b015214bc05087510cce32cc0c482b302a6040c04d85d700f21afc5448619013a112c1a783e50bf900be3a886671966026c0178055816a2a5a017c1530ea2199c659806b0136)))) (q (q (ReplayFast.packedGroup 6 0x400480050036164405a80a5001a04ac047400d80020024197874b07da006c2c882ad0ff210a40c88171024604940068cf10ac50036156874b062a0dac78585c2800b0004004800d01ea02840be8005013a0cf4090800f015202fc5de8bc11052062453a81730385003e30d82ad02fa03d40078aa510c232240c4807d0206000c003870314260e6c2c7400f82fa227c5c5871d020619d404f4005801a05f405080010012003c0748011000a004c0c480010012009c0548d6b14ae014a008c0110027040c0038dd4802311e408280f5003202a4293854102e61a9c52c82e1018206241ec83d708162fca007c00d02fa028407a800100120cbc007800503120f8409b83190152004408180071a920b6455b40118c32015402980b7113d003e243810502fa03d40b582ef015207ac726810302e606241d080130d06055a006c001065e00344608989001e01a44a882ad0c360044025897d044a11e4370837318fa07ac442887d01ce287453a88b10c22080c280401180020cbc004800d001e262403482ad0056186c4a8801108d201640988a711716228445287cb10a200f416583e1006634140a240338066000201ec00100d2186c234805902622e2c44f886111421dac01e852f007e075c0ed8b170412019201fc5d70a6a00041978009055a00ac30d8db302c62924022803f08de12546488614808b178c0b781e10146141c1f48cdc807f11a461b864d162e18cc76480d0807b2e2c452885111421f2c2b4803382161732008c1650d2e0682007c9890002002417f8105001e013c4be400f93120004004832f0c32003c0b584690ae630f41f28d09152e2e1c042400f82ca1a5c4bf400d8002002417f8341001a258c007804f12ad003e000832f001204ac156802b068222e40ad861b001e04c45c588a1113e1f7c3e58aa503da32e46c58011054e09c43c780330a5e00f429381a0807b1b14165854308d206cc0e6809901ee0ba42f1839b02a22df2019ca550126159a007c48700020d0445c815b0256186c15680090bc2195461b81a10a4e01ac0ee8203012a004c0c9400d800204ac1a080090162003c022803d02560d0417f800d007e00cc0a6817703a2307a019cb3115022a940194045800200241a0812b0162003c093832f008e0204000832f001204ac00783410162049c02382ff008a026a023c6550bc2186c15683e101ae1f8407c81ab100604bc10d85fe808b00040048341025602c4022400f800200241a0812b01620234007803d82a626f411d89cb00d6175c3d98be1112620a438282e10a8d003e0008009011a04ac17781eb090e0d04058803d02b2038c0d8817703a2228445285d714aa20b43b588510c2a0ad416d82b7001e11ec0cf8548807b00040958009032e0bbc0ff8199011a09340238487068202c430d82ad065e020c16583e1007e04dc01e80b7109a227c0aa403d8722196c713814f007a0542041c0010682020c44f80970e46004a04bcb8b1341020e0418c8913423c0c0358a54811b04ac17781ff0c360ab4490804703320d0405885e10caa03340a989bd011a015405b8837109a35fc3f985c901ca11bc2898133093d0236472815303fe02340178096819b19542f0812b0c360ab4490804705de06641a080b1019a063c0ac81d101a60dbc02988a103ba1b0c2dd40d382b218ac0ff808d0302025a066c341025602c4095861b05fe01141b7803f00aa02dc41b889f162a1c74390868306b215fa05bca81157a03aa02ac05500b1011602286e0812f01b46638065037e102404b404590fe322402240b185fe02c40b58019001a02060a98d9d134d003604d800d0dc100660b580b10c360ab42f0865500b201dc2ff808108d6102406681e301c20494176824b01a61f84232801881370534027c37302d900ae0ff821c803319543f086b88027322444f884d1aea00ac0274001800202d400980a501ea006c00181030032175c09d408991b2264c4d6897102961b9a009c013000202d400d80a50a5e02240ba812902ed022600080a5003602d404d80130dce175c16381470111026e46c852f0dca21fc56b8aa5107a300c63b8f4f0b0a13442cb40138002006c2c880b5014a004c047c0f50032040c00181890a5e175c1d08a288027000405a801b014a023c0bb852f0bae004a047c001016a006c2c880a50dca21fc5708c8914ce084c4d04083820225fa02ac46708ba389c1b680c90292329c0a84037977226da006c87f110a32242fb4001806e0004002800d014205f405480f5006203d408d8055113e2294552891d10a21c0438283a7028501560c486550bc203d458a805301fa0ac463a8055010602dc04740838a521c7410186750c86129c07985850272102a029cb1505fe03ec29481870e42080c42586650afd00360008037001a26f40a988e5131225dc372827b10fe22144438bf915562a045598a1d10a2096c496814313960b1c4388d4702ba09a421c84330fae2f32006c0370002001402986e510fa29d404181b702ca044407186e5031e18ac2f08655013605ec0ba82b1168e0f3c0d4800c810700dc000800500a6041c372405392fe0564468896d0dc621fc442887d110e2a945598a7513ea214465c8b150106263c12981d518ea0464745830d044213743d4821517f239fc08481a6800300dc029817d015203d4050813d0062) (q (ReplayFast.packedGroup 6 0x354c38a84d70019004e00280550dc6221c56e800b1ea6005c01b8051003e004c43e88b115ae00442284013800a015400b86e300a2002c4438add1ea62b5c00980630082009200fc1bb004e024400f807f00da00e42b040418082002c371888715ba3d4c4288885143a21fc5528ad70022044c02189ca802f002c371888715ba3d4c00b89bd15ae004200bc00500aa005c032c00515f200f40058073009e0f845be84ff00de0c8a00bc091002d014643e8a7500163e844b140378016014401b89bc80c700444bb403983b6075c031803900c9007e02381bb0da9000600f8000810315ec000407f8282000203ec725000101ee258800080ef029c0004075899a000202bc057000101ce492800080e3073c000406d8a760002035caa1000101a60e5800080cf0a74000406388060002030c80f00010036006848e80bf393c000405d8b8a000202acc9b0001014e5728000809f0d14000404d81b60002024c2fb0001011e1628000807b0eb4000403983ce0002014c091001d005e00082c50bc2030c0e58834801f00040078075187d003e000801504921cfc2f483b50cb201b2005c001000a073c000800f000a3cc40ac835b058a0eb417b80b30016005a007c00106b6001416283ad05ee02cc7988105002e1b8443f8ad71502003c40888d0802f000400283ad058a00a41ad82f7023a0bd403980750daa005c048402590fa29d455a40178002047403a835b058a0eb417b88a700c60bd403980cb08c2072422480c9002e120a007c02f002226f2004c071000100164f980010012012c0078005008e33ca011c00100ae0fb41618cf906aa2c5c23580390049003e000804b000a0294004803d0012012c0078053009a001408280a50a5230ec011802e801f00040258005014a002419780d900763914007817f009e127419c852f00363e1c4b8400f8002038401d80d9160e015c0968045001e1024235804909be1124102807b090500f601e8b0701ca3a5a029c001000a2c1c0728e97014901464b6834312b1013e4b58339131901367ae896c808b0004161835500be3e6a01ec111067205d201ac1750676056a015c1110686056a002c001000a0024015815b068600d4088402b800a054c01581a3161a054a015c2ff000a00a4082809b02a50016015804b001233cc3708005038900ce00081bb01b20be40f380ab0002012403083c1007900ae004802b0096004c370887d116203743708ad702be00441a188bc80570004004832f009601144bb834312c61b8443f802700560f9411d89bd009a049c0198d810d410116000804b00120cbc01386e110fa29d4027880f0032057c1a18ca08033000403a82c30caa178400c8c1307822f8c17b8045019d013e00286e0809700d40004049800215842ae85f908c6074a023c0a51d3e2c1a01dc4070001003e000835b1852038416186db025a1b52004c009001e043401d814d1842029201dc001014a00ec0ad8035022200fc0ba82b910d500fe0008035002700fc009403b800200ec02e8b0680530004015803a80130024007801b00521b9c4438add1ea621f4458800f014a011c10981a4808f084c4ae40438176351c07f402980021d2c01a801b05860d1436d83ed00ae090c0f58325040a1b9c1818c29110a19d430c8028801300040828035001e006c0528049007600240ce80890dce175c43f80430572288a004c00f0036029402386e7110e214443e89f5110a287443f8aa515020024525802e801323444db898f13520ae46a08008808f2324023404980020d6c01a80a500ae0c5401583cb0dce081427f887f10fa39143cd8a81116202cc29788111f01011e017899c8087262c062899a805b0e94384401d800219542f0811f0c86104c36a807503be1cbc7af85fe801f003c00e802d02b2054c5dc8180805b000400780350222054c086802d0a2e05d2016c00f003a00fc29786e917a606ba00ec00f021a007400080350222054c0cd887d13ea22c40168175002607440d7401d800200d40888153004e1be40ba400f800200744d3803512ee010c00789988087000400e8043006a25dc02389a68087000400e803512ee01244d3804b13320ae429788e50dc6010c69f887d0c0e2eaa025c01d009200fc371852f16ca26ca024c01d134e0124025400f83e60ae447286e3168e2aac5fc8887074a0e8c42880670dc6221450e8051118e003c78d404b800200d44bb899903e60ae447286e3168e21f41e883d313ea22c42f880ef0a0223fa024c001003a00d44bb89a7004e011e00089bd068a0b0c47286e315562fe443f888510fa0e6c1d283a31502029c17a8a1b016607342a5875709ae031c36082210b2e02bc2914045800206fc045401d8dca221c56b8add02be0074008403f80020b0c1a28cf906aa11ac58b802b186e1484056403d80022c5c29680770da2179429d83dd0ac217cc51b4019800200641aa4033800203540008355162e0d141618019037a190c3978e450fc213a40b786cb18d5004e30c802b022a012405e80010056012430c83451d0a0d5478b821f0bc61174252807f002617f2015c001068a1864161812d021d009e0008345058606ec67c8b1706aa11ac0ed8561026a14ec61b401980c6178442d81bd181d004e356811680230034200400f89f612ba006c2d70001002670180bb01d90016082815e8003) (ReplayFast.packedGroup 4 0x17840be800b000a000405485270e3a004461687cb0c3235ac0744019803e19542f0801d0c8602440de804f00320114030401f8caa178401381bb012201740408463037e01f46074017800a011c38088a9112a0f3c4318a84802b000400580050bae02a438088a9112a22344318a750c6a2c541198375086a116451940138f960042006c82d0021002e000811a800b03d4000c00500020f9c03d806b007a002c023801b0e96003406f80750092019c639821900b50036000874b003600141f3807b00d6002c004c321007a011c2138de7055632a402d8049009a33ba000c00b001a056c00080350dce21f44588885143a05d40a9800500aa06b45d6802880030054006800500aa0444000817503e6071c0028055022205d40f9803d0016011c2f08655018630dc0348161039a00240244001801a002c0028055005600f40a983e100be01dc58b8a8d00da19d400081b0801b0034002832f001600f402a805319e60f845be80c900ca01bc5af805a801b1b8c43e88b113ea001402a80130a8600340288015002e25dc4cc81f3010d005e3718013001a01442a1801510fa29d418b887d116222d200ac005007a002c0c68076801b004c002803d001a003e00a800f16fa0242006c00b0dc6221c56e8f5310fe2a94540800506de14a4382802f17f2))) (q (ReplayFast.packedGroup 3 0x1c403583e7001201ea008c0a5000214bc2eb887100f21fa401d80210139003e0278022801b0f2c2ca4007800a00040be8031001e001c000817d00220004002800b0152186402c844b001a354a003c0050002001c0be801300062fea003c00102fa001c009c0010bc2195461b800f02fa00460008005001614bc074801316c5003e000801102fa005400781030006175c01e8016801f004401e800e802b0004008817d0cea001c2f080290caa017c0bc401180020064008810302fa001c001801503110066000817d0022001c02581210312009c07e816707aa07cc2b28001065e0cdc019809c8023000400c8675003e) (q (ReplayFast.packedGroup 2 0x11c038803d00d60f9c03d80df00b60122002c001000a002c07e80a90a5e175c0c4816702d23e1c5ac8f8515121ecc0da832b111a212c23e813f108a03c401687090b9602e41ce400f8002001c052852f0036040c2eb803f00ae03a40f585c680130004003800d009604843a5801b0206003c07e801102ce) (ReplayFast.packedGroup 0 0x1000e006c0018103014a0034004800f000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2447587 : (runProg 6 (evenMask 217) (s2447587,get4 s2447587 0) p2447587).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h43 h44 h46 h47 h48 h51 h52 h58 h59 h61 h64 h96 h107 h112 h114 h115 h120 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2447587 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3611,(R u1 Z16 1),(R u1 Z16 1)⟩,Z929,Z1586,(R (R u114 Z2591 114) u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3860,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1130 7),(R (R Z1796 u107 107) u115 115),(R u51 Z2823 51)⟩,⟨⟨(R Z525 u107 107),Z3951,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1327,(R u71 Z1993 71),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z691 7),Z4054,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1457,(R (R Z2274 u107 107) u112 112),Z3384⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3675,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1000,(R u96 Z1634 96),(R u114 Z2689 114)⟩,⟨⟨(R u1 Z385 1),Z3883,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u96 Z1194 96),Z1849,(R u120 Z2892 120)⟩,⟨⟨Z566,Z3980,Z566,Z566⟩,Z1368,(R u120 Z2049 120),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩,⟨⟨Z739,Z4085,Z739,Z739⟩,Z1488,(R Z2327 u125 125),Z3437⟩⟩,⟨⟨⟨Z161,Z3733,Z161,Z161⟩,Z1039,(R u65 Z1675 65),Z2745⟩,⟨⟨Z440,Z3907,Z440,Z440⟩,(R u57 Z1235 57),Z1890,(R u57 Z2926 57)⟩,⟨⟨Z609,Z4006,Z609,Z609⟩,Z1391,(R Z2112 u107 107),Z3291⟩,⟨⟨(R u65 Z830 65),Z4137,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1519 96),(R (R Z2429 u107 107) u112 112),Z3501⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3803,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1091 70),(R u114 Z1725 114),(R u114 Z2786 114)⟩,⟨⟨Z472,Z3935,Z472,Z472⟩,Z1281,(R u70 Z1941 70),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z644 6),Z4030,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1416,(R Z2168 u122 122),Z3327⟩,⟨Z882,(R u96 Z1561 96),(R u121 (R u114 Z2519 114) 121),Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z949 u115 115),(R u96 Z1617 96),(R u51 Z2610 51)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3866,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1146 71),Z1800,(R u120 Z2835 120)⟩,⟨⟨Z532,Z3958,Z532,Z532⟩,Z1336,(R u71 Z2000 71),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨(R u7 Z703 7),Z4062,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1465,(R (R (R Z2300 u46 46) u47 47) u61 61),Z3390⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3707,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1004,(R u96 Z1638 96),Z2693⟩,⟨⟨(R u65 Z405 65),Z3895,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u120 Z1202 120),Z1860,(R u120 Z2898 120)⟩,⟨⟨Z575,Z3984,Z575,Z575⟩,Z1372,(R u57 Z2070 57),Z3245⟩,⟨⟨(R u96 Z768 96),Z4102,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1500,Z2362,Z3469⟩⟩,⟨⟨⟨Z188,Z3756,Z188,Z188⟩,Z1048,Z1687,(R Z2751 u125 125)⟩,⟨⟨Z448,Z3911,Z448,Z448⟩,(R u121 Z1252 121),(R Z1901 u69 69),(R u121 Z2936 121)⟩,⟨⟨Z616,Z4012,Z616,Z616⟩,Z1404,(R (R Z2141 u44 44) u58 58),(R u96 Z3297 96)⟩,⟨⟨(R u65 Z837 65),Z4160,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1525,(R (R u48 (R (R (R Z2456 u44 44) u46 46) u47 47) 48) u64 64),Z3512⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3821,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1100 70),(R u114 Z1733 114),(R u120 (R u114 Z2791 114) 120)⟩,⟨⟨Z480,Z3939,Z480,Z480⟩,(R Z1294 u58 58),(R u70 Z1949 70),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u70 Z664 70),Z4034,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1420 96),(R (R (R (R u43 Z2193 43) u44 44) u47 47) u59 59),Z3335⟩,⟨Z892,(R u96 Z1565 96),(R u121 Z2532 121),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3654,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z974 u52 52),(R u96 Z1621 96),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨Z368,Z3875,Z368,Z368⟩,(R u71 Z1153 71),(R (R Z1825 u44 44) u52 52),Z2846⟩,⟨⟨(R Z552 u44 44),Z3970,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1346 u59 59),Z2005,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u71 Z721 71),Z4068,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1476 u125 125),Z2304,Z3420⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3713,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1019,(R u1 Z1647 1),Z2712⟩,⟨⟨Z417,Z3899,Z417,Z417⟩,(R u57 Z1220 57),(R Z1875 u5 5),(R u120 Z2903 120)⟩,⟨⟨Z579,Z3988,Z579,Z579⟩,Z1377,(R u57 (R u43 Z2078 43) 57),Z3255⟩,⟨⟨Z792,Z4111,Z792,Z792⟩,(R u96 Z1510 96),Z2374,Z3477⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3762,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1056 u69 69),Z1698,Z2762⟩,⟨⟨Z454,Z3917,Z454,Z454⟩,(R u121 Z1260 121),(R u6 Z1915 6),(R u121 Z2943 121)⟩,⟨⟨Z625,Z4016,Z625,Z625⟩,(R u96 Z1408 96),Z2148,(R u120 (R u96 Z3305 96) 120)⟩,⟨⟨Z850,Z4167,Z850,Z850⟩,Z1545,(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3519⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3835,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1110,(R u43 Z1748 43),(R u114 Z2796 114)⟩,⟨⟨(R u43 Z493 43),Z3943,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1307,Z1958,Z3088⟩,⟨⟨(R u70 Z673 70),Z4043,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1431,Z2263,Z3351⟩,⟨(R u51 Z905 51),(R u96 Z1570 96),(R u114 Z2573 114),Z3579⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3661,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z978,(R u96 Z1626 96),(R u120 (R u114 Z2685 114) 120)⟩,⟨⟨(R u1 Z377 1),Z3879,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1163,Z1837,(R u120 Z2887 120)⟩,⟨⟨Z558,Z3976,Z558,Z558⟩,Z1358,(R Z2034 u56 56),(R Z3210 u122 122)⟩,⟨⟨(R u71 Z729 71),Z4076,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1480 u125 125),Z2317,Z3427⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3719,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1032,(R u1 Z1656 1),Z2729⟩,⟨⟨Z431,Z3903,Z431,Z431⟩,(R u57 Z1229 57),Z1883,(R u120 Z2908 120)⟩,⟨⟨Z599,Z3994,Z599,Z599⟩,Z1384,(R u121 Z2098 121),(R Z3259 u125 125)⟩,⟨⟨(R u65 Z821 65),Z4120,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1514,(R Z2379 u112 112),Z3488⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3787,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1074 6),Z1720,(R u120 Z2782 120)⟩,⟨⟨Z463,Z3929,Z463,Z463⟩,Z1270,(R Z1926 u46 46),(R u121 Z3029 121)⟩,⟨⟨Z633,Z4021,Z633,Z633⟩,(R u96 Z1412 96),Z2161,Z3319⟩,⟨Z873,Z1550,(R u57 (R u51 Z2502 51) 57),Z3550⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3841,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1122 7),(R u51 (R u43 Z1754 43) 51),(R u51 Z2818 51)⟩,⟨⟨Z506,Z3947,Z506,Z506⟩,(R Z1319 u122 122),(R u7 Z1974 7),(R Z3101 u122 122)⟩,⟨⟨(R u70 Z679 70),Z4048,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1451 u61 61),(R (R Z2270 u107 107) u112 112),Z3376⟩,⟨(R u51 Z916 51),Z1575,(R u114 Z2583 114),Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3613,(R u1 Z17 1),(R u1 Z17 1)⟩,Z935,(R u96 Z1614 96),(R (R u114 Z2592 114) u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3861,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1139 71),(R (R Z1797 u107 107) u115 115),(R u51 Z2824 51)⟩,⟨⟨(R Z526 u107 107),Z3952,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1328,(R u71 Z1994 71),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z694 7),Z4058,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1459,Z2276,Z3385⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3689,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1001,(R u96 Z1635 96),(R u120 Z2690 120)⟩,⟨⟨(R u65 Z396 65),Z3884,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u120 Z1196 120),Z1850,(R u120 Z2893 120)⟩,⟨⟨Z569,Z3981,Z569,Z569⟩,Z1369,(R Z2059 u112 112),Z3242⟩,⟨⟨(R u48 Z746 48),Z4087,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1490,(R Z2328 u125 125),Z3441⟩⟩,⟨⟨⟨Z163,Z3735,Z163,Z163⟩,Z1041,(R u65 Z1676 65),(R Z2747 u125 125)⟩,⟨⟨Z442,Z3908,Z442,Z442⟩,(R u121 Z1246 121),Z1892,(R u57 Z2927 57)⟩,⟨⟨Z610,Z4009,Z610,Z610⟩,Z1395,Z2117,(R u120 Z3292 120)⟩,⟨⟨(R u65 Z832 65),Z4138,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1520 96),(R (R Z2430 u107 107) u112 112),Z3508⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3806,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1093 70),(R u114 Z1727 114),Z2787⟩,⟨⟨Z473,Z3936,Z473,Z473⟩,(R Z1291 u58 58),(R u70 Z1944 70),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z647 6),Z4031,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1417,(R Z2169 u122 122),Z3328⟩,⟨(R u114 Z884 114),(R u96 Z1562 96),(R u121 (R u114 Z2522 114) 121),Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z950 u115 115),(R u96 Z1618 96),(R u51 Z2613 51)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3868,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1148 71),(R (R Z1820 u44 44) u52 52),(R u120 Z2836 120)⟩,⟨⟨Z533,Z3961,Z533,Z533⟩,Z1339,(R u71 Z2002 71),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u71 Z714 71),Z4063,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1466,(R (R Z2301 u46 46) u61 61),Z3412⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3708,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1011,(R u96 Z1639 96),Z2700⟩,⟨⟨(R u65 Z408 65),Z3896,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u120 (R u96 Z1204 96) 120),Z1866,(R u120 Z2900 120)⟩,⟨⟨Z576,Z3985,Z576,Z576⟩,Z1373,(R u57 Z2072 57),Z3246⟩,⟨⟨(R u96 Z771 96),Z4104,(R u96 Z771 96),(R u96 Z771 96)⟩,(R Z1502 u32 32),Z2363,Z3470⟩⟩,⟨⟨⟨Z189,Z3758,Z189,Z189⟩,(R Z1051 u69 69),Z1693,(R Z2752 u125 125)⟩,⟨⟨Z450,Z3912,Z450,Z450⟩,(R u121 Z1255 121),Z1905,(R u121 Z2937 121)⟩,⟨⟨Z618,Z4013,Z618,Z618⟩,Z1405,(R (R (R Z2143 u44 44) u46 46) u58 58),(R u120 (R u96 Z3299 96) 120)⟩,⟨⟨Z840,Z4161,Z840,Z840⟩,Z1526,(R u48 (R (R (R Z2457 u44 44) u46 46) u47 47) 48),Z3514⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3823,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1102 70),(R u114 Z1736 114),(R u120 (R u114 Z2792 114) 120)⟩,⟨⟨(R u43 Z481 43),Z3940,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1300,(R u70 Z1950 70),Z3084⟩,⟨⟨(R u70 Z667 70),Z4036,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1421,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3337⟩,⟨Z898,(R u96 Z1566 96),(R u114 Z2568 114),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3656,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z975 u52 52),(R u96 Z1622 96),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R u1 Z370 1),Z3876,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1155 71),Z1828,Z2847⟩,⟨⟨(R Z553 u44 44),Z3973,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1347 u59 59),Z2011,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u71 Z723 71),Z4072,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1477 u125 125),Z2306,Z3422⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3715,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1022,(R u1 Z1649 1),(R Z2721 u61 61)⟩,⟨⟨Z421,Z3900,Z421,Z421⟩,(R u57 Z1223 57),Z1879,(R u120 Z2904 120)⟩,⟨⟨Z580,Z3991,Z580,Z580⟩,Z1378,(R u57 (R u43 Z2080 43) 57),Z3256⟩,⟨⟨(R u1 Z802 1),Z4112,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1511 96),(R Z2376 u112 112),Z3479⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3763,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1057,Z1704,(R (R Z2776 u50 50) u56 56)⟩,⟨⟨Z457,Z3918,Z457,Z457⟩,(R u121 Z1261 121),(R u6 Z1918 6),(R u121 Z2944 121)⟩,⟨⟨(R Z627 u69 69),Z4017,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1409,Z2154,(R u120 (R u96 Z3308 96) 120)⟩,⟨Z856,Z1546,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3524⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3837,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1116 7),(R u51 Z1749 51),(R u114 Z2797 114)⟩,⟨⟨Z495,Z3944,Z495,Z495⟩,Z1312,(R u7 Z1962 7),Z3098⟩,⟨⟨(R u70 Z674 70),Z4045,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1434,Z2264,Z3372⟩,⟨(R u51 Z907 51),Z1571,(R u114 Z2577 114),Z3589⟩⟩⟩,⟨⟨⟨⟨Z35,Z3663,Z35,Z35⟩,Z980,(R u96 Z1628 96),(R u120 (R u114 Z2686 114) 120)⟩,⟨⟨(R u1 Z379 1),Z3880,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1187 u32 32) u56 56),Z1846,(R u120 Z2889 120)⟩,⟨⟨Z563,Z3977,Z563,Z563⟩,Z1365,Z2038,Z3211⟩,⟨⟨(R u71 Z730 71),Z4078,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1481,(R Z2323 u125 125),Z3428⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3721,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1034,(R u1 Z1659 1),Z2730⟩,⟨⟨Z433,Z3904,Z433,Z433⟩,(R u57 Z1231 57),Z1884,(R u120 Z2909 120)⟩,⟨⟨(R Z601 u5 5),Z3997,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1385,(R u121 Z2100 121),(R Z3260 u125 125)⟩,⟨⟨(R u65 Z824 65),Z4121,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1516,(R Z2381 u112 112),Z3491⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3789,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1077 6),Z1721,(R u120 Z2783 120)⟩,⟨⟨Z466,Z3930,Z466,Z466⟩,Z1272,(R u70 Z1935 70),(R u121 Z3038 121)⟩,⟨⟨(R u6 Z635 6),Z4023,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u96 Z1413 96),(R Z2164 u122 122),Z3320⟩,⟨(R u114 Z875 114),Z1552,(R u57 (R u51 Z2503 51) 57),Z3563⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3854,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1124 7),(R u51 (R u43 Z1760 43) 51),(R u51 Z2819 51)⟩,⟨⟨Z512,Z3948,Z512,Z512⟩,(R Z1320 u122 122),(R u7 Z1977 7),(R Z3102 u122 122)⟩,⟨⟨Z682,Z4049,Z682,Z682⟩,(R Z1453 u61 61),(R (R Z2271 u107 107) u112 112),Z3378⟩,⟨Z919,Z1576,(R u114 Z2586 114),Z3598⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3620,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z947 u115 115),(R u96 Z1615 96),(R (R u114 Z2593 114) u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3862,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1142 71),(R (R Z1798 u107 107) u115 115),(R Z2830 u56 56)⟩,⟨⟨Z527,Z3956,Z527,Z527⟩,Z1330,(R u71 Z1997 71),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z697 7),Z4060,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1460,(R (R (R Z2297 u46 46) u47 47) u61 61),Z3386⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3690,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1002,(R u96 Z1636 96),(R u120 Z2691 120)⟩,⟨⟨(R u65 Z399 65),Z3885,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u120 (R u96 Z1198 96) 120),Z1851,(R u120 Z2895 120)⟩,⟨⟨Z572,Z3982,Z572,Z572⟩,Z1370,Z2064,Z3243⟩,⟨⟨(R u48 Z752 48),Z4088,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1491,Z2360,Z3443⟩⟩,⟨⟨⟨Z164,Z3737,Z164,Z164⟩,Z1043,(R u65 Z1681 65),(R Z2748 u125 125)⟩,⟨⟨Z443,Z3909,Z443,Z443⟩,(R u121 Z1249 121),Z1895,(R u57 Z2928 57)⟩,⟨⟨Z612,Z4010,Z612,Z612⟩,(R u96 Z1402 96),(R (R (R Z2138 u44 44) u46 46) u58 58),(R u96 Z3294 96)⟩,⟨⟨(R u65 Z834 65),Z4139,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1522 96),(R (R Z2431 u107 107) u112 112),Z3509⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3816,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1095 70),Z1730,Z2788⟩,⟨⟨Z474,Z3937,Z474,Z474⟩,(R Z1292 u58 58),(R u70 Z1946 70),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z650 6),Z4032,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1418 96),(R u43 Z2185 43),Z3331⟩,⟨(R u114 Z886 114),(R u96 Z1563 96),(R u121 (R u114 Z2523 114) 121),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3652,(R u65 Z25 65),(R u65 Z25 65)⟩,Z951,(R u96 Z1619 96),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3873,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1150 71),(R (R Z1823 u44 44) u52 52),(R u120 Z2840 120)⟩,⟨⟨(R Z550 u44 44),Z3962,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1344 u59 59),(R u71 Z2003 71),Z3198⟩,⟨⟨(R u71 Z717 71),Z4065,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1468,(R (R Z2302 u47 47) u61 61),Z3415⟩⟩,⟨⟨⟨Z88,Z3710,Z88,Z88⟩,Z1013,Z1640,Z2703⟩,⟨⟨(R u65 Z409 65),Z3897,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u120 (R u96 Z1207 96) 120),Z1869,(R u120 Z2901 120)⟩,⟨⟨Z577,Z3986,Z577,Z577⟩,Z1374,(R u57 Z2074 57),Z3247⟩,⟨⟨(R u96 Z777 96),Z4108,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1508 96),Z2365,Z3472⟩⟩,⟨⟨⟨Z190,Z3759,Z190,Z190⟩,(R Z1053 u69 69),Z1694,Z2753⟩,⟨⟨Z451,Z3915,Z451,Z451⟩,(R u121 Z1257 121),(R u6 Z1909 6),(R u121 Z2938 121)⟩,⟨⟨Z619,Z4014,Z619,Z619⟩,(R u96 Z1406 96),Z2144,(R u120 Z3301 120)⟩,⟨⟨Z845,Z4165,Z845,Z845⟩,Z1532,(R (R u48 (R (R (R Z2458 u44 44) u46 46) u47 47) 48) u64 64),Z3515⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3830,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1103 70),Z1741,(R u120 Z2793 120)⟩,⟨⟨(R u43 Z484 43),Z3941,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1301,(R u70 Z1951 70),Z3086⟩,⟨⟨(R u70 Z668 70),Z4037,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1425,(R (R (R (R u43 Z2195 43) u44 44) u47 47) u59 59),Z3339⟩,⟨Z900,(R u96 Z1567 96),(R u114 Z2570 114),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3658,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z976 u52 52),(R u96 Z1623 96),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u1 Z373 1),Z3877,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1156 71),Z1834,(R Z2858 u115 115)⟩,⟨⟨Z554,Z3974,Z554,Z554⟩,(R Z1348 u59 59),(R u48 Z2016 48),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u71 Z726 71),Z4074,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1478 u125 125),Z2307,Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3716,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1025 u5 5),(R u1 Z1650 1),(R Z2722 u61 61)⟩,⟨⟨Z424,Z3901,Z424,Z424⟩,(R u57 Z1225 57),Z1880,(R u120 Z2906 120)⟩,⟨⟨Z590,Z3992,Z590,Z590⟩,Z1379,(R u57 Z2081 57),Z3257⟩,⟨⟨(R u1 Z804 1),Z4114,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1512,(R Z2377 u112 112),Z3483⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3784,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1065 6),(R Z1716 u50 50),(R u120 (R u114 Z2780 114) 120)⟩,⟨⟨Z459,Z3921,Z459,Z459⟩,Z1263,(R u6 Z1921 6),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R Z628 u69 69),Z4018,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1410,Z2156,Z3317⟩,⟨(R Z870 u50 50),Z1547,Z2488,Z3545⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3839,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1118 7),(R u43 Z1751 43),Z2806⟩,⟨⟨Z501,Z3945,Z501,Z501⟩,(R Z1317 u122 122),(R u7 Z1965 7),(R Z3099 u122 122)⟩,⟨⟨(R u70 Z676 70),Z4046,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1439,Z2265,Z3373⟩,⟨(R u51 Z911 51),Z1572,(R u114 Z2579 114),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3666,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z998,(R u96 Z1629 96),(R u114 Z2687 114)⟩,⟨⟨(R u1 Z382 1),Z3881,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u96 Z1191 96),Z1847,(R u120 Z2890 120)⟩,⟨⟨Z564,Z3978,Z564,Z564⟩,Z1366,(R u120 Z2040 120),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z732 71),Z4079,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1486,(R Z2325 u125 125),Z3432⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3722,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1035,(R u65 Z1670 65),Z2739⟩,⟨⟨Z434,Z3905,Z434,Z434⟩,(R u57 Z1232 57),Z1886,(R u120 Z2910 120)⟩,⟨⟨(R Z602 u5 5),Z3998,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1389,(R u121 Z2107 121),(R Z3261 u125 125)⟩,⟨⟨(R u65 Z826 65),Z4122,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1517,Z2422,Z3495⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3791,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1086 70),(R u114 Z1722 114),(R u114 Z2784 114)⟩,⟨⟨Z468,Z3933,Z468,Z468⟩,Z1274,(R u70 Z1938 70),(R (R Z3050 u107 107) u115 115)⟩,⟨⟨(R u6 Z638 6),Z4027,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u96 Z1414 96),(R Z2166 u122 122),Z3321⟩,⟨(R u114 Z878 114),Z1553,(R u57 Z2505 57),Z3564⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3858,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1127 7),(R u51 (R u43 Z1763 43) 51),Z2820⟩,⟨⟨(R Z522 u107 107),Z3949,(R Z522 u107 107),(R Z522 u107 107)⟩,(R Z1321 u122 122),(R u71 Z1988 71),(R Z3104 u122 122)⟩,⟨⟨Z686,Z4051,Z686,Z686⟩,(R Z1454 u61 61),(R (R Z2272 u107 107) u112 112),Z3380⟩,⟨Z925,Z1578,(R (R u114 Z2588 114) u122 122),Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z948 u115 115),(R u96 Z1616 96),(R u51 Z2606 51)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3863,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1144 71),Z1799,(R u120 Z2834 120)⟩,⟨⟨Z528,Z3957,Z528,Z528⟩,Z1334,(R u71 Z1999 71),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨(R u7 Z700 7),Z4061,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1462,(R (R (R Z2299 u46 46) u47 47) u61 61),Z3388⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3696,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1003,(R u96 Z1637 96),(R u120 Z2692 120)⟩,⟨⟨(R u65 Z402 65),Z3886,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u96 Z1200 96),Z1852,(R u120 Z2896 120)⟩,⟨⟨Z574,Z3983,Z574,Z574⟩,Z1371,(R u57 (R u43 Z2067 43) 57),Z3244⟩,⟨⟨(R Z760 u32 32),Z4089,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1499,Z2361,Z3446⟩⟩,⟨⟨⟨Z187,Z3739,Z187,Z187⟩,Z1045,(R u65 Z1682 65),(R Z2750 u125 125)⟩,⟨⟨Z446,Z3910,Z446,Z446⟩,(R u121 Z1251 121),(R Z1900 u69 69),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z613,Z4011,Z613,Z613⟩,Z1403,(R (R (R Z2140 u44 44) u46 46) u58 58),(R u120 Z3295 120)⟩,⟨⟨(R u65 Z835 65),Z4159,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1523 96),(R (R Z2433 u107 107) u112 112),Z3510⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3817,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1097 70),(R u114 Z1731 114),(R u120 (R u114 Z2790 114) 120)⟩,⟨⟨(R u43 Z478 43),Z3938,(R u43 Z478 43),(R u43 Z478 43)⟩,(R Z1293 u58 58),(R u70 Z1947 70),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u70 Z661 70),Z4033,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1419 96),(R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59),Z3333⟩,⟨(R u114 Z889 114),(R u96 Z1564 96),(R u121 Z2531 121),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3653,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z973 u52 52),(R u96 Z1620 96),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3874,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1152 71),(R (R Z1824 u44 44) u52 52),(R u120 Z2841 120)⟩,⟨⟨(R Z551 u44 44),Z3969,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1345 u59 59),(R u71 Z2004 71),Z3200⟩,⟨⟨(R u71 Z720 71),Z4066,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1471,Z2303,Z3417⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3712,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1017,(R u1 Z1644 1),Z2706⟩,⟨⟨(R u65 Z411 65),Z3898,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1216,(R Z1874 u5 5),(R u120 Z2902 120)⟩,⟨⟨Z578,Z3987,Z578,Z578⟩,Z1375,(R u57 (R u43 Z2076 43) 57),Z3254⟩,⟨⟨(R Z787 u112 112),Z4110,(R Z787 u112 112),(R Z787 u112 112)⟩,(R u96 Z1509 96),Z2372,Z3473⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3760,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1054 u69 69),Z1695,Z2761⟩,⟨⟨Z453,Z3916,Z453,Z453⟩,(R u121 Z1258 121),(R u6 Z1912 6),(R u121 Z2942 121)⟩,⟨⟨Z622,Z4015,Z622,Z622⟩,(R u96 Z1407 96),Z2145,(R u96 Z3303 96)⟩,⟨⟨Z847,Z4166,Z847,Z847⟩,Z1534,(R (R u48 (R (R Z2459 u46 46) u47 47) 48) u64 64),Z3517⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3833,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1105,Z1746,(R u120 Z2794 120)⟩,⟨⟨(R u43 Z490 43),Z3942,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1306,Z1952,Z3087⟩,⟨⟨(R u70 Z670 70),Z4039,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1428,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3341⟩,⟨(R u51 Z902 51),(R u96 Z1569 96),(R u114 Z2571 114),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3660,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z977 u52 52),(R u96 Z1624 96),(R u120 (R u114 Z2684 114) 120)⟩,⟨⟨(R u1 Z376 1),Z3878,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1158,Z1836,(R u120 Z2886 120)⟩,⟨⟨Z557,Z3975,Z557,Z557⟩,Z1355,(R u48 Z2022 48),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u71 Z727 71),Z4075,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1479 u125 125),Z2311,Z3425⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3718,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1027 u5 5),(R u1 Z1655 1),(R Z2726 u61 61)⟩,⟨⟨Z425,Z3902,Z425,Z425⟩,(R u57 Z1226 57),Z1881,(R u120 Z2907 120)⟩,⟨⟨Z596,Z3993,Z596,Z596⟩,Z1383,(R u121 Z2096 121),(R Z3258 u125 125)⟩,⟨⟨Z814,Z4118,Z814,Z814⟩,Z1513,(R Z2378 u112 112),Z3486⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3786,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1071 6),(R Z1718 u50 50),(R u120 Z2781 120)⟩,⟨⟨Z460,Z3922,Z460,Z460⟩,Z1269,(R u6 Z1924 6),(R u121 Z3026 121)⟩,⟨⟨(R Z631 u69 69),Z4020,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1411,Z2158,Z3318⟩,⟨(R Z871 u50 50),Z1549,(R u57 (R u51 Z2499 51) 57),Z3546⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3840,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1120 7),(R u51 Z1752 51),(R u51 Z2817 51)⟩,⟨⟨Z503,Z3946,Z503,Z503⟩,(R Z1318 u122 122),(R u7 Z1968 7),(R Z3100 u122 122)⟩,⟨⟨(R u70 Z677 70),Z4047,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1450 u61 61),Z2269,Z3375⟩,⟨(R u51 Z913 51),Z1573,(R u114 Z2580 114),Z3593⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3670,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z999,(R u96 Z1633 96),(R u114 Z2688 114)⟩,⟨⟨(R u1 Z383 1),Z3882,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u120 Z1193 120),Z1848,(R u120 Z2891 120)⟩,⟨⟨Z565,Z3979,Z565,Z565⟩,Z1367,(R u120 Z2043 120),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z735,Z4081,Z735,Z735⟩,Z1487,(R Z2326 u125 125),Z3434⟩⟩,⟨⟨⟨Z141,Z3724,Z141,Z141⟩,Z1037,(R u65 Z1673 65),Z2742⟩,⟨⟨Z437,Z3906,Z437,Z437⟩,(R u57 Z1234 57),Z1889,(R u120 Z2911 120)⟩,⟨⟨Z607,Z4005,Z607,Z607⟩,Z1390,(R u121 Z2109 121),(R Z3263 u125 125)⟩,⟨⟨(R u65 Z828 65),Z4135,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u96 Z1518 96),Z2424,Z3498⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3792,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1089 70),Z1724,(R u114 Z2785 114)⟩,⟨⟨Z469,Z3934,Z469,Z469⟩,Z1275,(R u70 Z1940 70),Z3052⟩,⟨⟨(R u6 Z641 6),Z4029,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1415,(R Z2167 u122 122),Z3323⟩,⟨(R u114 Z880 114),(R Z1555 u32 32),(R u57 Z2506 57),Z3566⟩⟩,⟨⟨⟨Z315,Z3859,Z315,Z315⟩,(R u7 Z1129 7),Z1773,Z2821⟩,⟨⟨(R Z524 u107 107),Z3950,(R Z524 u107 107),(R Z524 u107 107)⟩,Z1322,(R u71 Z1991 71),Z3158⟩,⟨⟨(R u7 Z688 7),Z4052,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1456,(R Z2273 u107 107),Z3382⟩,⟨Z926,Z1579,(R (R u114 Z2589 114) u122 122),Z3610⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2447587 ok2447587)
