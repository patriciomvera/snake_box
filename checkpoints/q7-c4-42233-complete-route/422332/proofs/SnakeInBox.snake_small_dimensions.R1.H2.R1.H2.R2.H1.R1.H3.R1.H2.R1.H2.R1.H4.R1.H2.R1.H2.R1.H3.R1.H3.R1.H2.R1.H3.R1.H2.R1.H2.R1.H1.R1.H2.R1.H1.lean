import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2453610 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195179) (lf 155653) (lf 155653)) (lf 100616656707747) (lf 125908377215173) (lf 55531914428452)) (node (node (lf 647185) (lf 15704563818) (lf 647185) (lf 647185)) (lf 3288719403) (lf 14832771277) (lf 110016824881924623630434348)) (node (node (lf 1253401) (lf 16643981329) (lf 1253401) (lf 1253401)) (lf 531454995955236886) (lf 1777753) (lf 9445818463007429755056)) (node (node (lf 14966579355) (lf 139650862661696) (lf 14966579355) (lf 14966579355)) (lf 4362592287) (lf 1826911) (lf 141304358904001))) (node (node (node (lf 1597587) (lf 3195211) (lf 1597587) (lf 1597587)) (lf 97318121824421) (lf 1630403) (lf 16175145189)) (node (node (lf 1187857) (lf 12080701492) (lf 1187857) (lf 1187857)) (lf 16040452267) (lf 14027448519) (lf 9298240007368016167084)) (node (node (lf 7969822190145161576584) (lf 131951596797976) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107875993) (lf 123709622395033) (lf 1876149)) (node (node (lf 123705863954585) (lf 123159932829786) (lf 123705863954585) (lf 123705863954585)) (lf 140200686117047) (lf 140202833862863) (lf 3162371))) (node (node (node (lf 1122439) (lf 3342703) (lf 1122439) (lf 1122439)) (lf 7181017131) (lf 7969930299079227113608) (lf 59930565173291)) (node (node (lf 10134659219) (lf 16107044871) (lf 10134659219) (lf 10134659219)) (lf 106114751783085) (lf 62127843418185) (lf 132507192090799)) (node (node (lf 2214830101) (lf 100067638165556) (lf 2214830101) (lf 2214830101)) (lf 34088887402522) (lf 122060556427418) (lf 68726725247036)) (node (node (lf 6644129827) (lf 138553766936676) (lf 6644129827) (lf 6644129827)) (lf 35738154827808) (lf 436900847076180000) (lf 3260685))) (node (node (node (lf 630789) (lf 12080685108) (lf 630789) (lf 630789)) (lf 7315267629) (lf 981897982156300482) (lf 68727060930667)) (node (node (lf 1237015) (lf 12885426193) (lf 1237015) (lf 1237015)) (lf 3691405347) (lf 6107586579) (lf 62129789829200)) (node (node (lf 2214846491) (lf 123157516910646) (lf 2214846491) (lf 2214846491)) (lf 68723839311925) (lf 139103322218715) (lf 141304358887615)) (node (lf 99517145063587) (lf 13356277955) (lf 9445746397716005126304) (lf 3277079)))) (node (node (node (node (lf 286727) (lf 3211569) (lf 286727) (lf 286727)) (lf 12282306727) (lf 8412670170696942895236) (lf 15638241477)) (node (node (lf 647199) (lf 16644087928) (lf 647199) (lf 647199)) (lf 4228243499) (lf 15906611405) (lf 132507057873069)) (node (node (lf 396330512580509704) (lf 17046683665) (lf 396330512580509704) (lf 396330512580509704)) (lf 105015642742935) (lf 66526426767385) (lf 811091)) (node (node (lf 8191210140627843104918) (lf 128656283091016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823350956087) (lf 69825498701903) (lf 141304224751809))) (node (node (node (lf 73733) (lf 3195229) (lf 73733) (lf 73733)) (lf 97318121808009) (lf 396360752573235268) (lf 16712081641)) (node (node (lf 663569) (lf 12886007872) (lf 663569) (lf 663569)) (lf 8781505959783715651750) (lf 14966972619) (lf 69826572574827)) (node (node (lf 6107160603) (lf 98967321215016) (lf 6107160603) (lf 6107160603)) (lf 136902151184565) (lf 52233044189211) (lf 8121147447)) (node (node (lf 123708011454617) (lf 136354072559706) (lf 123708011454617) (lf 123708011454617)) (lf 140200551833759) (lf 14967070879) (lf 3227907))) (node (node (node (lf 1122313) (lf 57349) (lf 1122313) (lf 1122313)) (lf 129204361732267) (lf 8560262142083443753096) (lf 495455339820105770)) (node (node (lf 1220629) (lf 16912449543) (lf 1220629) (lf 1220629)) (lf 132504104607919) (lf 101553901350691461298487312) (lf 140203907735727)) (node (node (lf 6241361941) (lf 119858847760436) (lf 6241361941) (lf 6241361941)) (lf 1548349) (lf 1810525) (lf 141304224653533)) (node (node (lf 11476983971) (lf 138554169589866) (lf 11476983971) (lf 11476983971)) (lf 141300197744801) (lf 123710025212113) (lf 3211535))) (node (node (node (lf 1286289) (lf 12885991488) (lf 1286289) (lf 1286289)) (lf 3984766962290204688420) (lf 5167996997) (lf 59930565189709)) (node (node (lf 10256524826167014998022) (lf 1736721) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 33538661834789) (lf 14564368533) (lf 141303419363565)) (node (node (lf 2080595991) (lf 136351656640566) (lf 2080595991) (lf 2080595991)) (lf 68723570810909) (lf 121510733455517) (lf 140754603065534)) (node (lf 125906229469349) (lf 1613893) (lf 6778806339) (lf 3178785)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178821) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6715398561535624495238) (lf 1468216364241534982) (lf 16040927431)) (node (node (lf 1695889) (lf 17046741118) (lf 1695889) (lf 1695889)) (lf 7449600047) (lf 6376005711) (lf 139104127639757)) (node (node (lf 84122774184073) (lf 100065759117336) (lf 84122774184073) (lf 84122774184073)) (lf 855785096552431766) (lf 14564368537) (lf 2072825)) (node (node (lf 53330676293663) (lf 14631469146) (lf 53330676293663) (lf 53330676293663)) (lf 4228309023) (lf 12913153249393756454942) (lf 141303956250849))) (node (node (node (lf 1122437) (lf 3342687) (lf 1122437) (lf 1122437)) (lf 128104984289417) (lf 396360752573235208) (lf 16712016041)) (node (node (lf 1712273) (lf 14630469639) (lf 1712273) (lf 1712273)) (lf 35737416605737) (lf 16040845519) (lf 69826572574767)) (node (node (lf 120407060603027) (lf 119858042454056) (lf 120407060603027) (lf 120407060603027)) (lf 9150449853405433594024) (lf 52232909905947) (lf 16712016089)) (node (node (lf 8265006124671490523280) (lf 128657893703776) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1144019871287591070) (lf 17114587295) (lf 3293443))) (node (node (node (lf 110512261243017) (lf 1187845) (lf 110512261243017) (lf 110512261243017)) (lf 128654538801323) (lf 12175328513094859710530) (lf 130307900137643)) (node (node (lf 10182836931262867980292) (lf 10200743953) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 132504104607913) (lf 132506252353741) (lf 140203773485231)) (node (node (lf 12684861595) (lf 131953475846196) (lf 12684861595) (lf 12684861595)) (lf 8389140541) (lf 68725718605901) (lf 69826438225983)) (node (node (lf 55528894275619) (lf 139654083887216) (lf 55528894275619) (lf 55528894275619)) (lf 9445602264933595480224) (lf 123709890961617) (lf 3326223))) (node (node (node (lf 1417349) (lf 1736837) (lf 1417349) (lf 1417349)) (lf 15906218155) (lf 6241755205) (lf 68727060930661)) (node (node (lf 10268893331) (lf 15033171985) (lf 10268893331) (lf 10268893331)) (lf 29140413874196) (lf 14967054487) (lf 132507057856689)) (node (node (lf 6375596055) (lf 14228652096) (lf 6375596055) (lf 6375596055)) (lf 139101174472861) (lf 139103322218709) (lf 141304359002361)) (node (lf 1368103) (lf 11953832472922519257092) (lf 13060772240729089523746) (lf 3195173)))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 1204359) (lf 1204359)) (lf 26391030841380) (lf 13893181639) (lf 15973810342)) (node (node (lf 1433759) (lf 10201653272) (lf 1433759) (lf 1433759)) (lf 12819243183) (lf 6375989319) (lf 132507057823917)) (node (node (lf 6789122479188201341064) (lf 119856968712216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107974297) (lf 16711885001) (lf 2072805)) (node (node (lf 53330676293657) (lf 16107864176) (lf 53330676293657) (lf 53330676293657)) (lf 69823216672815) (lf 123710025195679) (lf 9482770506747171700960))) (node (node (node (lf 73735) (lf 3162479) (lf 73735) (lf 73735)) (lf 8560118005452542083208) (lf 128106595147913) (lf 132506789159081)) (node (node (lf 5570207763) (lf 15301640199) (lf 5570207763) (lf 5570207763)) (lf 91880723694654925561987088) (lf 53331750412361) (lf 13503584176538449985582)) (node (node (lf 2214830107) (lf 131952670539816) (lf 2214830107) (lf 2214830107)) (lf 4228358187) (lf 122610379350219) (lf 68726792364093)) (node (node (lf 3422855203) (lf 139653010145376) (lf 3422855203) (lf 3422855203)) (lf 35738289143856) (lf 53332690051153) (lf 3227913))) (node (node (node (lf 237585) (lf 10201636888) (lf 237585) (lf 237585)) (lf 4094009387) (lf 120410416439491) (lf 129758144315562)) (node (node (lf 117110136316053) (lf 12080021521) (lf 117110136316053) (lf 117110136316053)) (lf 434227) (lf 8855446076609906966672) (lf 1974385)) (node (node (lf 12684861589) (lf 105565330604086) (lf 12684861589) (lf 12684861589)) (lf 8389107757) (lf 12839366271999406604316) (lf 69826371108926)) (node (lf 55528894341157) (lf 4765294659) (lf 141302345441441) (lf 3277077))) (node (node (node (lf 1679533) (lf 15033475168) (lf 1679533) (lf 1679533)) (lf 15906218149) (lf 13758980293) (lf 68727060930605)) (node (node (lf 10671546515) (lf 15704342545) (lf 10671546515) (lf 10671546515)) (lf 846777897163456660) (lf 14899937430) (lf 9445818464107210014896)) (node (node (lf 12819112095) (lf 128655746220096) (lf 12819112095) (lf 12819112095)) (lf 1135011022027194524) (lf 8265136760400524181660) (lf 141304358969585)) (node (lf 10846892702916925472774) (lf 125907571876035) (lf 55531981545509) (lf 3211559))))) (node (node (node (node (node (lf 286725) (lf 3244331) (lf 286725) (lf 286725)) (lf 11342766243) (lf 125908377247941) (lf 486444291670442020)) (node (node (lf 253959) (lf 16107044869) (lf 253959) (lf 253959)) (lf 3288719399) (lf 15906513101) (lf 132507057873125)) (node (node (lf 18143619768329) (lf 16644186232) (lf 18143619768329) (lf 18143619768329)) (lf 531458844581478422) (lf 66526963769417) (lf 974947)) (node (node (lf 12819095703) (lf 14228717640) (lf 12819095703) (lf 12819095703)) (lf 8523358271) (lf 53332690034767) (lf 141304358772929))) (node (node (node (lf 1597603) (lf 3342667) (lf 1597603) (lf 1597603)) (lf 128104447402149) (lf 1695943) (lf 16712016101)) (node (node (lf 139273) (lf 12214255623) (lf 139273) (lf 139273)) (lf 12819226791) (lf 14966989007) (lf 9298226494919463764140)) (node (node (lf 7969822190145161560200) (lf 136349643374616) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614297257) (lf 9150593986187708924056) (lf 1745077)) (node (node (lf 123708011454623) (lf 125358956118106) (lf 123708011454623) (lf 123708011454623)) (lf 140200686117039) (lf 140202833862815) (lf 3187075))) (node (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (lf 7181033515) (lf 8560226109437932765320) (lf 59930564976683)) (node (node (lf 10403094675) (lf 16107233392) (lf 10403094675) (lf 10403094675)) (lf 132503030849709) (lf 62128917192781) (lf 17114734831)) (node (node (lf 4093911069) (lf 105565196386356) (lf 4093911069) (lf 4093911069)) (lf 34088887336986) (lf 999920078253801626) (lf 68726725247036)) (node (node (lf 3615787041520735256611) (lf 139653278580836) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 106115691421881) (lf 436900847076114464) (lf 3293453))) (node (node (node (lf 368669) (lf 12214255621) (lf 368669) (lf 368669)) (lf 4094009381) (lf 1053955576194228418) (lf 62129722712141)) (node (node (lf 30238247673875) (lf 12886089792) (lf 30238247673875) (lf 30238247673875)) (lf 3691405331) (lf 121510599237829) (lf 62129789829168)) (node (node (lf 2214846487) (lf 125356540198966) (lf 2214846487) (lf 2214846487)) (lf 68723839311917) (lf 123709890977949) (lf 141304358756543)) (node (lf 125905424130211) (lf 13624713411) (lf 9445746397715736690848) (lf 3162395)))) (node (node (node (node (lf 286739) (lf 3244337) (lf 286739) (lf 286739)) (lf 11745419427) (lf 8412670172895966150788) (lf 128108474179749)) (node (node (lf 9961593105864873607174) (lf 16912449541) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468971) (lf 8707854109071898132676) (lf 139104127639781)) (node (node (lf 396334361072549896) (lf 17046839422) (lf 396334361072549896) (lf 396334361072549896)) (lf 104465954168998) (lf 15101272277) (lf 811059)) (node (node (lf 1318945) (lf 136352864600136) (lf 1318945) (lf 1318945)) (lf 69823350956079) (lf 69825498701855) (lf 141304224686305))) (node (node (node (lf 172037) (lf 3277149) (lf 172037) (lf 172037)) (lf 128104984289445) (lf 3246987285079943315464) (lf 16175145161)) (node (node (lf 1187977) (lf 13422878792) (lf 1187977) (lf 1187977)) (lf 1450033) (lf 16040714443) (lf 62129856929871)) (node (node (lf 6107127827) (lf 100066832859176) (lf 6107127827) (lf 6107127827)) (lf 101716973658265) (lf 51133398278219) (lf 8523800631)) (node (node (lf 7084274890716363292816) (lf 138553095848026) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 864796144030826654) (lf 140202699612367) (lf 3252619))) (node (node (node (lf 40134926082057) (lf 1105925) (lf 40134926082057) (lf 40134926082057)) (lf 129204227498147) (lf 1663051) (lf 486447590205374506)) (node (node (lf 29138736029715) (lf 16912539772) (lf 29138736029715) (lf 29138736029715)) (lf 106114751766697) (lf 132505178595529) (lf 17114718443)) (node (node (lf 6241624093) (lf 123157382692916) (lf 6241624093) (lf 6241624093)) (lf 4362575925) (lf 53332555817037) (lf 16980484317)) (node (node (lf 93469629776035) (lf 139653681234026) (lf 93469629776035) (lf 93469629776035)) (lf 7121298999747529801888) (lf 141302345490653) (lf 3244303))) (node (node (node (lf 1417361) (lf 13422362629) (lf 1417361) (lf 1417361)) (lf 11879686315) (lf 6241755211) (lf 59930565189677)) (node (node (lf 10256632915856606773254) (lf 1736849) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 33538661720085) (lf 14832804037) (lf 132507192107217)) (node (node (lf 4228112411) (lf 138550679928886) (lf 4228112411) (lf 4228112411)) (lf 106115557138605) (lf 139103053766861) (lf 140754602934462)) (node (lf 8412490009117514285188) (lf 55530236715075) (lf 6778806307) (lf 3211553)))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 1204357) (lf 1204357)) (lf 1384489) (lf 13490512067) (lf 15637995687)) (node (node (lf 1302663) (lf 139271) (lf 1302663) (lf 1302663)) (lf 4058562945784431853606) (lf 7449747535) (lf 139104127639725)) (node (node (lf 88520954929289) (lf 105563317338136) (lf 88520954929289) (lf 88520954929289)) (lf 104465886920854) (lf 15101272265) (lf 2040037)) (node (node (lf 35736342732825) (lf 15034122336) (lf 35736342732825) (lf 35736342732825)) (lf 8523341879) (lf 15101321435) (lf 141303956250817))) (node (node (node (lf 1220741) (lf 3195235) (lf 1220741) (lf 1220741)) (lf 6789194545579406164104) (lf 396360752573218824) (lf 15638012073)) (node (node (lf 1204243) (lf 14630838362) (lf 1204243) (lf 1204243)) (lf 62125695672361) (lf 8781650092566125297862) (lf 69826438324303)) (node (node (lf 120407194820755) (lf 123156577386536) (lf 120407194820755) (lf 120407194820755)) (lf 9150449853405433594008) (lf 423388948615282714) (lf 141303956185305)) (node (node (lf 1335331) (lf 131956428636256) (lf 1335331) (lf 1335331)) (lf 1144019320927797406) (lf 9371954918371161129118) (lf 3326211))) (node (node (node (lf 6198790635083801870468) (lf 1089553) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1417261) (lf 120410416455883) (lf 130857723322570)) (node (node (lf 99516071190675) (lf 10201735192) (lf 99516071190675) (lf 99516071190675)) (lf 7084346957107568115856) (lf 132506252353737) (lf 17114718415)) (node (node (lf 14832345243) (lf 136351522422836) (lf 14832345243) (lf 14832345243)) (lf 4094074925) (lf 68725718605853) (lf 69826908110942)) (node (node (lf 29140078370853) (lf 138555109113976) (lf 29140078370853) (lf 29140078370853)) (lf 9445602264933327044768) (lf 141302345474265) (lf 3178773))) (node (node (node (lf 1679493) (lf 14630469637) (lf 1679493) (lf 1679493)) (lf 11879686309) (lf 7315497029) (lf 62129722662989)) (node (node (lf 100615985504407) (lf 15033573472) (lf 100615985504407) (lf 100615985504407)) (lf 270245118056103956) (lf 14564253847) (lf 141303419314353)) (node (node (lf 6375858207) (lf 119859653066816) (lf 6375858207) (lf 6375858207)) (lf 864795044384964764) (lf 123709890928797) (lf 141304359002353)) (node (lf 30239321546787) (lf 11953940561512599404548) (lf 1876069) (lf 3227941)))) (node (node (node (node (lf 1335431) (lf 3227975) (lf 1335431) (lf 1335431)) (lf 22542538801160) (lf 1646791) (lf 15570878630)) (node (node (lf 1695903) (lf 11274616839) (lf 1695903) (lf 1695903)) (lf 16040468655) (lf 7449731143) (lf 139104396091597)) (node (node (lf 7969714099905612644488) (lf 123155503644696) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288719529) (lf 14564270233) (lf 2072789)) (node (node (lf 87045020344130017658339344) (lf 16644735096) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 69823216672799) (lf 15101321423) (lf 9482770506747171700928))) (node (node (node (lf 188423) (lf 3211631) (lf 188423) (lf 188423)) (lf 8560118009301034123400) (lf 128107132035269) (lf 9150666052578913616040)) (node (node (lf 1812127763) (lf 15301927012) (lf 1812127763) (lf 1812127763)) (lf 91882494582086001678942224) (lf 62127843434569) (lf 16175194347)) (node (node (lf 1946378261) (lf 136350717116456) (lf 1946378261) (lf 1946378261)) (lf 4228358171) (lf 121510733373595) (lf 8389492828)) (node (node (lf 6644080675) (lf 128658162139236) (lf 6644080675) (lf 6644080675)) (lf 35738289143840) (lf 53332690051105) (lf 3178765))) (node (node (node (lf 368657) (lf 11274616837) (lf 368657) (lf 368657)) (lf 7315234859) (lf 129206509461699) (lf 130857655943338)) (node (node (lf 6641530511650192507012) (lf 12080783412) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3557187619) (lf 8855446076609906933904) (lf 62129856946257)) (node (node (lf 14832607389) (lf 109963377180726) (lf 14832607389) (lf 14832607389)) (lf 8389107741) (lf 12839492372788972978204) (lf 572022031244836926)) (node (lf 88253503491431971867082756) (lf 5033730115) (lf 9445746397716005191888) (lf 3162391))) (node (node (node (lf 918828892453732484) (lf 15301640197) (lf 918828892453732484) (lf 918828892453732484)) (lf 15906349229) (lf 14832738507) (lf 68726792429645)) (node (node (lf 12282159251) (lf 15704662122) (lf 12282159251) (lf 12282159251)) (lf 1499191) (lf 14497136790) (lf 8892402629997261095088)) (node (node (lf 14966595743) (lf 131954281152576) (lf 14966595743) (lf 14966595743)) (lf 1564735) (lf 9298167940976811278492) (lf 141304358969569)) (node (lf 10846928735012546469894) (lf 125908377182403) (lf 59930162274341) (lf 3227943))))) (node (node (node (node (node (lf 548869) (lf 3309867) (lf 548869) (lf 548869)) (lf 100617059377319) (lf 7822338331541218279556) (lf 59380406452260)) (node (node (lf 647175) (lf 16107217008) (lf 647175) (lf 647175)) (lf 4228259887) (lf 14832738501) (lf 139104396091627)) (node (node (lf 18143619751945) (lf 16912449553) (lf 18143619751945) (lf 18143619751945)) (lf 105015777091751) (lf 53332287234073) (lf 974931)) (node (node (lf 14966579351) (lf 123158724870216) (lf 14966579351) (lf 14966579351)) (lf 35738356211759) (lf 69825498701915) (lf 141304224751857))) (node (node (node (lf 873787397950718084) (lf 3211601) (lf 873787397950718084) (lf 873787397950718084)) (lf 128104984289447) (lf 1646665) (lf 15638241481)) (node (node (lf 270353) (lf 12214919222) (lf 270353) (lf 270353)) (lf 16040452263) (lf 16040730831) (lf 9298240007367613317292)) (node (node (lf 1269787) (lf 138548666662936) (lf 1269787) (lf 1269787)) (lf 106115288703145) (lf 1794139) (lf 1135043460841767092)) (node (node (lf 106113677893785) (lf 128657491050586) (lf 106113677893785) (lf 106113677893785)) (lf 140200686117023) (lf 14967070927) (lf 3195139))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (lf 7181000739) (lf 8560262138234951729288) (lf 61030076801067)) (node (node (lf 10403111059) (lf 16643981319) (lf 10403111059) (lf 10403111059)) (lf 106114751783081) (lf 62128917192777) (lf 16175194319)) (node (node (lf 6241394717) (lf 109963242962996) (lf 6241394717) (lf 6241394717)) (lf 32988704620570) (lf 120960977551514) (lf 17249050861)) (node (node (lf 11208532131) (lf 131957099724906) (lf 11208532131) (lf 11208532131)) (lf 141300197744829) (lf 436900846807679008) (lf 3326221))) (node (node (node (lf 630829) (lf 12214902838) (lf 630829) (lf 630829)) (lf 7315234853) (lf 1053962173398221003) (lf 62129722712109)) (node (node (lf 30238650343447) (lf 13422362641) (lf 30238650343447) (lf 30238650343447)) (lf 417811) (lf 14832836821) (lf 62129789599792)) (node (node (lf 4228128799) (lf 128655075131446) (lf 4228128799) (lf 4228128799)) (lf 68723839311901) (lf 121510733455565) (lf 140203773386943)) (node (lf 99517413499043) (lf 13624729795) (lf 9445746396616225063072) (lf 3195163)))) (node (node (node (node (lf 548883) (lf 3309873) (lf 548883) (lf 548883)) (lf 12282290339) (lf 8412670172896167501956) (lf 15906676933)) (node (node (lf 1302673) (lf 16912523388) (lf 1302673) (lf 1302673)) (lf 4228243495) (lf 1695823) (lf 130307900350669)) (node (node (lf 396334361072533512) (lf 92369177608216) (lf 396334361072533512) (lf 396334361072533512)) (lf 104465954168982) (lf 14564368585) (lf 679987)) (node (node (lf 35736342749209) (lf 138551887888456) (lf 35736342749209) (lf 35736342749209)) (lf 69823350956063) (lf 69825364451407) (lf 141304224686273))) (node (node (node (lf 303109) (lf 3342685) (lf 303109) (lf 303109)) (lf 128105521160357) (lf 360328107062231048) (lf 16175145129)) (node (node (lf 1319057) (lf 1736711) (lf 1319057) (lf 1319057)) (lf 35737416622121) (lf 14966972615) (lf 62129856929839)) (node (node (lf 10404368998033204142098) (lf 105564391079976) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115288604825) (lf 51133398278171) (lf 2039929)) (node (node (lf 8264866511433774596240) (lf 139652607492186) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1144019871287656622) (lf 140202699612319) (lf 3260675))) (node (node (node (lf 79790579942186610048679940) (lf 1106053) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 129204361715875) (lf 58829979623499) (lf 131407546245323)) (node (node (lf 29139004497941) (lf 17046683655) (lf 29139004497941) (lf 29139004497941)) (lf 132503030833321) (lf 132506252353743) (lf 16040943823)) (node (node (lf 10805813403) (lf 125356405981236) (lf 10805813403) (lf 10805813403)) (lf 4362575917) (lf 68725987057755) (lf 1153060608667254972)) (node (node (lf 1351717) (lf 136355548954736) (lf 1351717) (lf 1351717)) (lf 9445602264933595545776) (lf 123710025212065) (lf 3260687))) (node (node (node (lf 1679505) (lf 13422862408) (lf 1679505) (lf 1679505)) (lf 11611234469) (lf 6241787981) (lf 68726792478797)) (node (node (lf 87421443301523) (lf 14630469649) (lf 87421443301523) (lf 87421443301523)) (lf 32988906012708) (lf 990910679573102740) (lf 141303419363561)) (node (node (lf 6375596059) (lf 139650191573046) (lf 6375596059) (lf 6375596059)) (lf 106115557138589) (lf 139103053766813) (lf 1153061708313116862)) (node (lf 8412526040113556504708) (lf 55530505150531) (lf 7181459523) (lf 3277089)))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 1335429) (lf 1335429)) (lf 26940786663433) (lf 13490512067) (lf 16040648871)) (node (node (lf 1433735) (lf 1187847) (lf 1433735) (lf 1433735)) (lf 11879702699) (lf 6375989323) (lf 139104396091621)) (node (node (lf 88520954912905) (lf 109961363914776) (lf 88520954912905) (lf 88520954912905)) (lf 106115288719541) (lf 16711950553) (lf 2040021)) (node (node (lf 53328528777241) (lf 15302557796) (lf 53328528777241) (lf 53328528777241)) (lf 8523341871) (lf 123710025195727) (lf 141303956119745))) (node (node (node (lf 1351813) (lf 3309933) (lf 1351813) (lf 1351813)) (lf 8560118009301034123428) (lf 128106595147973) (lf 132506789388489)) (node (node (lf 1543675923) (lf 15033171975) (lf 1543675923) (lf 1543675923)) (lf 62126769446957) (lf 1712209) (lf 69826438324271)) (node (node (lf 86871888846994) (lf 125355600674856) (lf 86871888846994) (lf 86871888846994)) (lf 9150418326558640242840) (lf 423388948615217178) (lf 1153058409375531192)) (node (node (lf 2617548835) (lf 136354475212896) (lf 2617548835) (lf 2617548835)) (lf 1581121) (lf 1843297) (lf 3350935))) (node (node (node (lf 7379382255801213173892) (lf 1187973) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3288703019) (lf 120410282221763) (lf 130857723322538)) (node (node (lf 117108257235091) (lf 11274616849) (lf 117108257235091) (lf 117108257235091)) (lf 8855234388183685070992) (lf 8265082710607389065360) (lf 17114718383)) (node (node (lf 10805813397) (lf 138550545711156) (lf 10805813397) (lf 10805813397)) (lf 4094074909) (lf 68725987057741) (lf 69826908110910)) (node (node (lf 55528357437477) (lf 139654620758136) (lf 55528357437477) (lf 55528357437477)) (lf 9445602263833815416992) (lf 123709890961569) (lf 3195157))) (node (node (node (lf 1417373) (lf 14630821978) (lf 1417373) (lf 1417373)) (lf 12685025453) (lf 7315628109) (lf 62129722662957)) (node (node (lf 10671562903) (lf 15301640209) (lf 10671562903) (lf 10671562903)) (lf 32988905898004) (lf 14966907031) (lf 132506789224625)) (node (node (lf 10805829787) (lf 123158187999296) (lf 10805829787) (lf 10805829787)) (lf 1135012671898681516) (lf 139103322218701) (lf 141304359002337)) (node (lf 30239724216359) (lf 112713432342723) (lf 59930162520133) (lf 3309861)))) (node (node (node (node (lf 1597575) (lf 3342663) (lf 1597575) (lf 1597575)) (lf 26391030841352) (lf 13893165251) (lf 130857454583974)) (node (node (lf 1695919) (lf 11275395112) (lf 1695919) (lf 1695919)) (lf 11745452199) (lf 7449862223) (lf 139104396091565)) (node (node (lf 7969822190145161576596) (lf 125354526933016) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288719513) (lf 123709622493385) (lf 2072757)) (node (node (lf 87046201075363972919820304) (lf 16913170556) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 106115691372719) (lf 17114603743) (lf 9482770506747171569856))) (node (node (node (lf 319495) (lf 3285391) (lf 319495) (lf 319495)) (lf 8560118009301034107016) (lf 128107668906181) (lf 1925227)) (node (node (lf 5570224147) (lf 15704342535) (lf 5570224147) (lf 5570224147)) (lf 91882494649641645491191824) (lf 62128917192783) (lf 140203907735787)) (node (node (lf 4093878299) (lf 138549740404776) (lf 4093878299) (lf 4093878299)) (lf 4228276267) (lf 122060556427466) (lf 8389492796)) (node (node (lf 2886000675) (lf 131956697071716) (lf 2886000675) (lf 2886000675)) (lf 292768064666468384) (lf 53332689952801) (lf 3195149))) (node (node (node (lf 630801) (lf 11275378728) (lf 630801) (lf 630801)) (lf 3288703013) (lf 129207314800843) (lf 1941613)) (node (node (lf 7822122132367603810436) (lf 12214255633) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3557187603) (lf 8855446076609772716176) (lf 62129856946225)) (node (node (lf 8117414157133615939732) (lf 14228570166) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738221977645) (lf 123709890978005) (lf 572022031244836926)) (node (lf 88255274378863047984037892) (lf 5570650179) (lf 8302034753247350751392) (lf 3211543))) (node (node (node (lf 253969) (lf 15301910628) (lf 253969) (lf 253969)) (lf 8707709976289488486564) (lf 15906480331) (lf 68726792429613)) (node (node (lf 12282224791) (lf 16107044881) (lf 12282224791) (lf 12282224791)) (lf 531458844581576742) (lf 122060287819926) (lf 9445818464107209818288)) (node (node (lf 10671579287) (lf 136352327729216) (lf 10671579287) (lf 10671579287)) (lf 4362592311) (lf 9298154428528259072156) (lf 141304358969537)) (node (lf 10846928735012479320070) (lf 117111747322053) (lf 59380406698052) (lf 3309863))))) (node (node (node (node (node (lf 155655) (lf 3178801) (lf 155655) (lf 155655)) (lf 11745435815) (lf 8412634141899923931268) (lf 15906709733)) (node (node (lf 385055) (lf 16643981317) (lf 385055) (lf 385055)) (lf 7449485359) (lf 15906480325) (lf 132507057873101)) (node (node (lf 396334361072549908) (lf 16912621692) (lf 396334361072549908) (lf 396334361072549908)) (lf 101717107859607) (lf 66526963769369) (lf 974899)) (node (node (lf 14966841503) (lf 125357748158536) (lf 14966841503) (lf 14966841503)) (lf 35738356211743) (lf 53332690034719) (lf 141304224751841))) (node (node (node (lf 1089541) (lf 3260753) (lf 1089541) (lf 1089541)) (lf 128104447402121) (lf 44535120437257) (lf 15638241449)) (node (node (lf 401425) (lf 12885426183) (lf 401425) (lf 401425)) (lf 16040583343) (lf 13893198023) (lf 1957999)) (node (node (lf 6107144219) (lf 139648178307096) (lf 6107144219) (lf 6107144219)) (lf 106115288703129) (lf 52233044189267) (lf 8523817079)) (node (node (lf 123708011454621) (lf 131956025983066) (lf 123708011454621) (lf 123708011454621)) (lf 140200551833775) (lf 17114587355) (lf 3219847))) (node (node (node (lf 1630343) (lf 3219847) (lf 1630343) (lf 1630343)) (lf 10994736874783114616866) (lf 8560262142083443769480) (lf 495455339820105802)) (node (node (lf 84672462880915) (lf 16644104312) (lf 84672462880915) (lf 84672462880915)) (lf 132503030849705) (lf 101553310987325458780586000) (lf 16175194287)) (node (node (lf 4093878293) (lf 14228553780) (lf 4093878293) (lf 4093878293)) (lf 34088216248346) (lf 122060489179290) (lf 17249050845)) (node (node (lf 11476967587) (lf 136355146301546) (lf 11476967587) (lf 11476967587)) (lf 141300197744825) (lf 436899747296051232) (lf 3162383))) (node (node (node (lf 9887797121271134814212) (lf 12885426181) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7315365933) (lf 1053962173263995074) (lf 68726792478821)) (node (node (lf 30238650327059) (lf 13422960712) (lf 30238650327059) (lf 30238650327059)) (lf 1482805) (lf 14564368581) (lf 62129655382064)) (node (node (lf 6375612447) (lf 131953610063926) (lf 6375612447) (lf 6375612447)) (lf 68723570810925) (lf 139103053766869) (lf 140754603065566)) (node (lf 99517413531813) (lf 111063963566275) (lf 7181475939) (lf 3277083)))) (node (node (node (node (lf 548899) (lf 3350935) (lf 548899) (lf 548899)) (lf 12282355879) (lf 1630279) (lf 1062977070777794724)) (node (node (lf 1433745) (lf 17046683653) (lf 1433745) (lf 1433745)) (lf 7449468967) (lf 5436465223) (lf 130307900350637)) (node (node (lf 88520954929301) (lf 98966247473176) (lf 88520954929301) (lf 88520954929301)) (lf 101167352037526) (lf 16711885013) (lf 64877763379250)) (node (node (lf 53328528793625) (lf 139651399532616) (lf 53328528793625) (lf 53328528793625)) (lf 4228309039) (lf 69825364451359) (lf 141304224555201))) (node (node (node (lf 565253) (lf 3318163) (lf 565253) (lf 565253)) (lf 128105521225897) (lf 396356904081195016) (lf 16712016073)) (node (node (lf 1450129) (lf 1736839) (lf 1450129) (lf 1450129)) (lf 62126769446959) (lf 16040714439) (lf 69826572574799)) (node (node (lf 120407194837147) (lf 14228455464) (lf 120407194837147) (lf 120407194837147)) (lf 136902151184553) (lf 52232909905995) (lf 17249018073)) (node (node (lf 8265006124671624773776) (lf 125359358771296) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1144019871287656606) (lf 17114587343) (lf 3285391))) (node (node (node (lf 79791760533807327459983364) (lf 139269) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 95669055742114) (lf 12175256455500821782594) (lf 131407546245291)) (node (node (lf 10182728842672787832836) (lf 17046757502) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 132504104607917) (lf 132505178579145) (lf 16040943791)) (node (node (lf 10537361557) (lf 128654940913716) (lf 10537361557) (lf 10537361557)) (lf 4362575901) (lf 53332555816989) (lf 2089087)) (node (node (lf 29139809902627) (lf 138554572243056) (lf 29139809902627) (lf 29139809902627)) (lf 9445602264933595545760) (lf 123710025179345) (lf 3293455))) (node (node (node (lf 1286277) (lf 1736709) (lf 1286277) (lf 1286277)) (lf 12684992683) (lf 7315529805) (lf 68726792478765)) (node (node (lf 100615582834835) (lf 14630920282) (lf 100615582834835) (lf 100615582834835)) (lf 32988906012692) (lf 14967054535) (lf 141303419347177)) (node (node (lf 4228112407) (lf 109964048269376) (lf 4228112407) (lf 4228112407)) (lf 139101174472877) (lf 123709890928845) (lf 140203706269886)) (node (lf 8412526040113757855876) (lf 55530505183301) (lf 7181459491) (lf 3178789)))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 1597573) (lf 1597573)) (lf 26940786647049) (lf 13893181639) (lf 15973810374)) (node (node (lf 1695879) (lf 10200743943) (lf 1695879) (lf 1695879)) (lf 11879702695) (lf 7449731147) (lf 132507057823949)) (node (node (lf 119307817394325) (lf 14228324376) (lf 119307817394325) (lf 119307817394325)) (lf 101717107974313) (lf 15101272217) (lf 2039989)) (node (node (lf 53330676293661) (lf 15705210986) (lf 53330676293661) (lf 53330676293661)) (lf 8523341855) (lf 140202833862875) (lf 141303419248833))) (node (node (node (lf 1613957) (lf 3342701) (lf 1613957) (lf 1613957)) (lf 8560081976655523119240) (lf 128107668906183) (lf 136905372803241)) (node (node (lf 1812111379) (lf 15033491552) (lf 1812111379) (lf 1812111379)) (lf 62126769446953) (lf 53331750412365) (lf 13503521126143666798638)) (node (node (lf 119857371906203) (lf 128654135607336) (lf 119857371906203) (lf 119857371906203)) (lf 9150449853405299277976) (lf 423388398255423514) (lf 2072701)) (node (node (lf 2885984291) (lf 138553498501216) (lf 2885984291) (lf 2885984291)) (lf 35738356260897) (lf 53332690051161) (lf 3178761))) (node (node (node (lf 7379454313395251101828) (lf 10200743941) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3020251173) (lf 129207314784459) (lf 1071986469458493610)) (node (node (lf 99516339658901) (lf 11275477032) (lf 99516339658901) (lf 99516339658901)) (lf 3691421747) (lf 8855378520966094717072) (lf 9372026984762365821102)) (node (node (lf 12684894365) (lf 139650057355316) (lf 12684894365) (lf 12684894365)) (lf 8389107765) (lf 68725987057693) (lf 69826907979838)) (node (node (lf 55528894308389) (lf 139654889193596) (lf 55528894308389) (lf 55528894308389)) (lf 1597507) (lf 123709890896033) (lf 3227925))) (node (node (node (lf 1679517) (lf 15033171973) (lf 1679517) (lf 1679517)) (lf 15906250925) (lf 14027432139) (lf 68727060930637)) (node (node (lf 12282175639) (lf 15302008932) (lf 12282175639) (lf 12282175639)) (lf 12148056213) (lf 14899937478) (lf 9445818464107210014928)) (node (node (lf 10805829783) (lf 125357211287616) (lf 10805829783) (lf 10805829783)) (lf 1135012671898681500) (lf 139103322218653) (lf 141304359002305)) (node (lf 30239724199971) (lf 117111478853827) (lf 59930162520101) (lf 3162407)))) (node (node (node (node (lf 1335443) (lf 3162443) (lf 1335443) (lf 1335443)) (lf 26391030824968) (lf 13893165251) (lf 15973531814)) (node (node (lf 927837191354318982) (lf 12080021511) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226795) (lf 14027448523) (lf 9298240007368016167116)) (node (node (lf 7969822186296669536392) (lf 128653061865496) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136902151184567) (lf 123709622493337) (lf 1876181)) (node (node (lf 106113677910169) (lf 17047388286) (lf 106113677910169) (lf 106113677910169)) (lf 106115691372703) (lf 15101321375) (lf 9482761497348356702400))) (node (node (node (lf 581639) (lf 3309935) (lf 581639) (lf 581639)) (lf 1400875) (lf 8560262142083443769540) (lf 61030211084331)) (node (node (lf 5570256915) (lf 15704580202) (lf 5570256915) (lf 5570256915)) (lf 91882494649641645356941328) (lf 53331750395977) (lf 132507192090831)) (node (node (lf 6241361947) (lf 139649252048936) (lf 6241361947) (lf 6241361947)) (lf 34088887402538) (lf 999920078253801626) (lf 8389361724)) (node (node (lf 3422871587) (lf 136354743648356) (lf 3422871587) (lf 3422871587)) (lf 35738289045536) (lf 436900847076180048) (lf 3244301))) (node (node (node (lf 237573) (lf 12080021509) (lf 237573) (lf 237573)) (lf 4094042157) (lf 129207314768067) (lf 62129722712165)) (node (node (lf 7822230220957683957892) (lf 12215001142) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 450611) (lf 6107586627) (lf 62129856716849)) (node (node (lf 1302559) (lf 119858981978166) (lf 1302559) (lf 1302559)) (lf 35738221977629) (lf 123709890977997) (lf 141304358887647)) (node (lf 88255274414894044026257412) (lf 3615931174303144902723) (lf 9445746397716005191840) (lf 3227927))) (node (node (node (lf 385041) (lf 15704342533) (lf 385041) (lf 385041)) (lf 1433647) (lf 14027432133) (lf 110016382146554406048989228)) (node (node (lf 6715326495144419672198) (lf 16107315312) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 531458844581576726) (lf 14899789974) (lf 9445818464106941382832)) (node (node (lf 12819095707) (lf 138551351017536) (lf 12819095707) (lf 12819095707)) (lf 4362592303) (lf 9298167940976408625308) (lf 141304358904033)) (node (lf 96218610196643) (lf 125907840344261) (lf 59380406698020) (lf 3162411))))))
set_option maxRecDepth 524288 in
private def p2453610 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c405780ad0ea61d5c39f873b0d4e0dec1a4865d0dfa172c3ce83cb062a0d5c46d4af795ce2ba457ac90711d6152438f88f715e719c439d4af186a2238a577c71511d52bb6573890b15d723ac393871512052ba64758091011a159c2b885b295cf23ac03680690b3a169c38d857a95cb131428185be95c70b5c1764acf8a0e2b3a570c6290dfd2b7e38e88da95bb02c4055841b0c5e14642234adb8e2e236a56cc1d705d92b5e07b831d02412b56354865311f52b4e07b812095a30e0c3ab4acf83321702566c2b704392b2e15b86e295931a9c37d4323815e02ac1918a6a958f1aa43a94ac5841a187a561c20d0c352b062f385fe957f13143704abd898a1b9a55dc0af015608241194ab9862a0f5255bc3ef0bf92ad61be82fe9567199c39e4ab188420f9a557c5e70cbe17f2556c193019a041a555c37b06251e9642387a495530b7c18049f393e6022a553c26304ba0f02552c2d705fd2a8e06682ee95430d2c1dd4a9f85b20d2c1764a9d86fa0bf254dc6330c2d2a5654a8a998e3623aa54bc5810a811eee3dd8066952b23ec48388eb0e3e1c8c47b88db1527199c3d14a9186ae1cfa547c20914b12a36333873a8f470d5c39e47a18f461e82545c3610e7d2a2604586b70f9e20bc41f475987061d62542c1d705e1207e422881e86ef0f8c23c840a86eb0ddc03a837494fb0c6c535c2090475288e1b88a2294c31b1c105861894b30c6c1854a55834e15dc2ef4a438ece1dac1d289fa8f5f108c3d74a41891201ec2bb86a2947b108451e861709fe1b1c36280fd013d28f601184210c2e186c3638210945f12142054a2b8d8e1bfa513c04b021928560bb818307a115ae2b6856a94270e8c364876c90d70e843b5484f8832185a425c51109f51f464378a190fa121260f8821a800b0014431482781c2205e28d8a588fb7105c27e47d18e46217a3d7c6c50c2d1eae0f8861e8eb7083418745bd90fe199c43d4493850e0efa030c1f1061d017e39583890ead000650c8000800b00b40158a7e80032904443800510c6018443380e110be28dc1d0888f0e4e0dec52a805f109e00ac014800110921d5c08681710b7a03ac0ce87db108a1fa2030ca5501c200ac0148061111e04340cc88770b3a289a030ca41110e00144318a5501c200ac014810d00c221ba215c491092501860cc88770e4e28f4285837b09f20c4c2cd8a42800b038452a8a41110e217c07287d1000a223c0308a8510ed0186014802b0eb6219c086810110de062c428884b004e284c4418a0d10d6018402a885b064a0b4431683d304760e8c5154061891e28bc0fa87aa800b00a40158a41110e295439480e101ca1d6c086806100be213c017800510920e4c3aa8757093a16f40ce87e90fda1e8c3d787c7102e209c5308411099210ac50a4a27944e13fa3adc02b00521d6a3e8c7d110ce29540708a6b111e1e0c3c08877110621bc509ca13005e00a453e4a27805e00a45134a6b805200ac520888714aa0434433872901ca038402f884f005e21245448877033a1e5c3f488830f461f1c53089ff0ea60e640458a39093212442898a6a94c3213c4248a60951300a40158a41110e2954086872901c216f4543c3930ead16f601780290b0216f443784f909fe14342078a6a8fa3290452a80e1150d1ed604587b50fa12a1e014802b110e1d6e086819910ee1ca4542888f07121d6a542ca3310dd1d6e51e886e8dbf1d6c1df86df0b892a0e1ab8340950313142e24a7f85ae0bc253ec4c5086529ee15b821e8d2f1a5c03d4a7981c2283252aca4114aa221a521c8511096083c521809e94ef16243ad4a758d361c0252dc69b14b529ce1d08a3694e3082430c4a6f8b5e29b6369876694d710ac4354a698836185a533c209144129560708a5494cb00ac014810c94c70a8c04f4a618d5e1ac40454a5f8b121714249c4930ea529762c984f894b71a7403d4a59883613ea52bc41b09f929562848a148fc721143f14a27881e106c5134a5386f628c2528c757093a1d523f2c8470fc9293e16883d2949b0d4439f4a4b8b4a11742a34a4986360c42523c6c30ed12916104830e9487167c27c4a418e2a21ba51fc5850ead28f60cc887714771d5c2858a398b0213e251bc315061928d618d83a1062128ce285859d09f128c616f82fc945f00b4014821a945b16a427f4a2b90a2212c51585af0b62027a515c851109613fc2118615013e0e943b64a2986960cfa513c42f10d528962ae854094470dbc03d4a21862e0c3a50fc40f0c3528762d384fe9437153439f47fb90861fea50cc2d9142f00b401582f0942b21bc509c86b141b106c506481b8c6a100422447ab909e00bc01480051092022c3e587ab103610442174a118836186a507c8431035283628684fa891f00bc014848e941718ac30e448f885e123c2194a098c5e186a503c2d906ae0bb24fdc4af13f5281636a84af013d280e2f3865f0c91280635d865a93ff1c9c3aa49fd8bce199c32349fb854e027a4fcc7790ecd27864f080108ad715ac03d49f78a3613ea4fac1cd039527ce3e489f180ce1e9e3d387bc8f431e8400849ef8022019c3d088450f751a46349869100f527b622e89eb8b5614f24f4c72b07261d524f3c67113cb0d8439e49e3883613da4f0c08b0f4a211c3e449df8f92022a4eec1250192031a4edc2090c35276609a801300f5) (q (ReplayFast.packedGroup 6 0x246a48ac9850a0e24524c5c9b5124614144c54b7d87fa11025bdc3f708812de6055805696b3198433889ba919f26bc2a689a291971cec39e8357129615344a448c784d61952461c8010a9a211a21bc6190c3e10dc31d48bf806600dc27648bb80ee04d245bc047008a187a459c653114a1a92457c1d7140d22ae16c8ad891530df41dc48a58ca609c432d48a185ae2de2012c8850049227643888a4913321a4450487590ca2272426c88d1131211e43c8846908b222442248439122210a41ec881107920ce4368832905f2184417482990b220a2410c87d1041203e42e880e900321d4400409f90aa027a020c0310081015e018805680a700c4029405580620152027c0a3009d0136051804c809f00e4027404d8072013204fc84d013d007600e809e8037006c04f40198032027a012c8c3004922964578024914322a4012489d914a009244cc8cb0049211e45b8024908b231c0124843919e009241ec8bf004920ce4558024905f2284012482991320092410c8bb0049203e44e8024900322cc0124095812a0092049c0930049011e0238024808b011401240418082009204bc0970049010e021802480cf203c0334011901e0042045c82f01151ec641787b08f8320f43e047b3907a1eca3d6c83d0f591ea642187a88fe7210c3f947df90861f7a3ebc8430fad1ee642187b88be3211c2f847ff908e20a23fbc84710411fc642388008fab211c3f847cf908e1f523e6c8450ffd1f1642287f68be320cc2f8408b8f9e022a3e0c7cd0115019e3e280668f7f1efc03347b38f82019a008c7b300211ec63d880108f5b1eb400847a98f52004251ec01d1479297e3938a5e967b1c9c59e4af5803a2bd2521c04714852c963958b5894ab0c745924a138f02284a502c78f14a910460238a0481d300ec07442bd814e0af215dc0a705750afe05382be833702940cd419d814a0672067c02b019d034601580d08573029c15c41df805a077a0edc02d03b5077601681dc81d700ec07541f9807a07e20fdc03d03f507f601e81fc807f00fc20843f1805e0fc2263c0a9098d013e014804e809b00a402644c981521322590c0b116410c8e3188322945f00dc51744db8162136a204c0370811015e020805689bb02c426e44d58162135226cc0b109b1135e05884d681b700cc06d40dd8066037216ac0af05a90b4e05782d2835702b40d540538082014a0d8c0ad036101560208054835b02b40d649fb808e27ea07fc04301fd08460228210880b00dc20241ef806a07ba0d7c0ad035d102e01b840a880f00dc203440d806e10320f6c03503d907ae01a81ea81bf00cc06f4b1f88f22c7a1bbc03706ed2de638582e103b617fa5bbc19907752dd6028812096e7108c30f4b71834a0f525b7c4b109461bfa5b6c6f9094a1c025b5c45d0d9a194a5a4c45d16912d7620d8513087d287e02881228f9307c450f47bd96c21acc04587c9108e1ef45ae866f0cda019a5b4c0cb020d2d9e343868900f52d960a4873e8f8f1f1c0454b638b3a1daa1f9c43108660f641f94b618aae2d7e1b4873e96bb1cf439d836906ce15540334b5b85220a3c17e4b5987362d5e2c5875696ab03341b482ee96a705241774b51894e194a3e1c067105e1f0a5a7c6610e792d362a6899089071be424186fe960b2c141804b4b834e0f423d2c7a500212d262a4853c8f4f0ae403387a71011205642188149027211c4094b478cbe265a06fc0c3029e037a5a2c40f0c2d2d0e2a6873a96831b2c3b74b3f8d4e1dba59ec5850ea52cee1f486009673120c2204b378b4e1dba22dc45b07cd2cd63cb84d30dfd1a8632e86548d2f1a6434b469f8d3e01e43504b338bfe18142f483f0966308241854b2f85be0e4c1a04b2d93d21d54595c38312b10ebe1068312875b0ebc04c83ac9653155c39f81430b812c9e49989b313720adc1c183b88aef15d42bb807a86e701dc03c8372964b0e7c079830c96470d444bc4b218906135254ec2df1539298e0228a628f8f21143e34b1f87c6118a41cc84510712c7616c82ec96331dc43b34ad5856e1b9a3a4c74915a92c3e28689e295ab241c587806900da2b542bf854915222c4e39188da962318b446b4ad58a922b5447f879716312c3e4838ad511fe152439d80b1015e197437e87010d76188447d866711ed2c1607084fe95ff0e4c57f837d12161ddc4714af58042108407f84fe95ab1d2457a4ab5865a0f2a3a4c5790ace23aa2bec2df156915ee36587668af32b9c05880ad00d201b4582857b0af215f42f1878b161e2c443c7874911fe242c48188e30e4e0e0c3aa809100da2b54589846095f32be427c457b8e3615ea56ac6a715a92c5e05880af0cba199c37d86bb11f515ee57380b1160a02b4034806d0af6178c4838b1711ee152439188db15e623fc3cb8a8b11c52c6e1018618963329344714b178e3201a4036871f0af92c56025821a9627108427b4b118f0e178a587c7750bc52c165828b0d8a1623aa585c3830ea92c2632f8ac08f971f2c0454b078192038408c4b0580d201b4272857896071dcc361876696031ddc4354aff815e02b41bd837d07a6238a57ec6610e752bee32f85fe95f3038417f4aed8efa02bc05683a1063e0f4a574c8fb0d7a1bf2573cae715d2237c576890b0b022a1a57bc37b06920f2a574caf711fe2b9c574890715de242c57685810a92) (ReplayFast.packedGroup 6 0x313c4538bcf114531664338bcf10c5313e548855506ae1cf45b08395072e149416c8c4f0b6e1d4c3de8c59068a096c4f887c313be20d435788af0cfd31661cb835718a70b645e582ef0f6602dc3f3812c989f0e5c1ca838316c22a442aa8c5318a2313a62bc99b18ab1c7c4df4c4f8fd6313c4ef4c53872a0e5c2c489df18a32f2c4f84c4f8856066c2e24c4d8eaa0b641ab828b067d1f8e3f187ba8c8b19141234c4b8e2622bc4d74c49848e0d12608c589182114ee29d8c4792aa311638d894698872e642df4c418bce253a61fc94f0d52254261ec62b14d130ee20d84fe9873106c30f4c378bd617a43d24c358bd607f229dc53b136e30ce38d8992906312742c8c7b510621642618c0bb01d530be15583d2985b07241274c2b85fe1d5c51cc0e1147130a61a58b76984f26041be896c984b03dc40b4c239842083427f85a51825308610684231825307e4b48c1d86f62f3260dc0a3014e087a60cc1250a81305e143828f0431305614589f2974f0bfc5ad8ba701d1304621585be977326f435489ba976325e4354897a907f092c32a453b85b22ec4604853b133a2324482888b127a275c4e9856d0e3e27040eb88ab06aa0d4c41f85810b1616246088751161e2634446892517ca144457c896a911b1a9c5ca804b050e086c4ef81f113e2187c1f784bf081e10b241fc9d3133a1c7c4e081d711560d4c1aa834913ae15b44bf89071116223448288c917721d5c3a9898b06f60e5c1ca86a712d620fc246842b093630545878be5131a249448a891a982b2f540f8820d041e08641558c1302f705ec1e84c13803a00640224bd5862613d430f483f93be022c4f8883f0d6e19cc26186050dce11c41558bd50b853046445890511921d544f4839512d6277c3e389f1100e2f9460782bd124a2e54606cb0f13191d2e02584328d27108430f456d920a23241c189ff0eae12742c581388a7714ec2b5c71b133d14ee16c871b11d621c4497886f11d222b438c899503ae22ac1a4834b06aa0d4c4b882f101921d2c2c0858b0b1214ec3aa89e906f60e5419c895d13be1f1c4f888070d26265c60789990d0a1d342b68c0d0ad5303e33984c30dc1303636c82cf057a0f441e68219063a07c40d68a1506251a4e2f386690c9114ee4978719132a075c45688e910de21c447586a71776265c29d874d0a8214f43498691025e04c422e865108be07bc44e81cb0416006a5ddc5e70d6a2eea3a5c719132a075c16c82f1019222ac1a5897106a60d541a488ad11d221bc43888eb17721d5c3a98997072e0e54353853b0e9a197434286050bfe26642f485eb0d5e277c3e389f10f4a1fa426184710196066c2e1453b8e9615ac32986550a76117422f826b0492092c45b8019142a031a09cc2d907060d2c09c4c0b83ae1812604c711180f1c544ce4c05911624142e085c508da019c416855a82730bbc1a083b916ee0eec05b8139055a033c3eb87ca97f32b044cb4bb19762251c5d88bf91325300e20d862b18031aec30b4bf99762267c5d88bf917ff16144c84bcb85b22f2a5fcc92f10de23a44568991133a1d5c3a98397072a1a9c38c899503ae2c745dc834906aa0d4c19d899717d6197434285ff13321c24357853313be2fde2a589f097d7194c5f5874c97e703dc08e4bb197622fbe38d89b697632ec438d895497db13843d44bb197d21c7c5f78bf317da2fe45fb81d705b20bb41a9835505e2032450c8ba30eae1d4c1bd8397072a0cec353871b1356232448289c912fe2ec45ff87090a6614dc2a5849713e52ffe2ff86010cba0fa432984ed17d7112c5f54bb1920a232416c82ed0692286428085110a1a24944c68b9505560f440c58a5f0b8a17044ef87c7097e2ec25fec7cb0fbe03aa5fdc68100ce20da5fcc71b13812fde2c2871b13552fb638d8bec97eb0f6401f4bef97de2fce38d893c97e303dc5064bef97d21c7c38d89ab13821614445890511922ee25f6c71513a52ee60eb85e70bfe2ee458e4beb8a9214d25f4c71b13ad2f9e025819902152f962888be381ee13e25f0c5ed09be1c3a5efc19b0b8d2f76064834b05dd2f6e0e68a9e97b3152c5ebc4bf0b7d2f560c583d097a72c3c5068a69096206142d94bd192762f044e64bcf863a2f3607b830c97970d4c0e982ec9763153c4f881d317612f2610f821d036a07f25e3c4e109be04a44f04bc5938a13144c44bc3855a27ca5e0c2b707712efe1c982fe977b128426a4bbb8bfe277c33489f097731d5c3a986b30cd219ac1aa8bb7872e0e544f947ad86920bb2134c0cf0f5a1f62120c1d5069a0ac41208268976b04ac4f74bb38fae1efa5d8c54f0a961eec1a98b1c975f13142184bad817614da5d5c0a9014a1712477c8ef003a006400d880097530b6438742698cd609a25d3c7df0f952e960cd87b30fd92e8e1a588aa974326d42a689a8973f16bc2d8801c973b128c256844697370df41a883b89733130c25e89f2972f25943338962972b012c10f4b93937215344d64b9185420a940e54b8f8416187a5c6c09d0952196c452824e971718ac30b4b89895a12a41f34b8787060e4c4ac4b2b8eae262c5954b7f96fe2e164e5866713852e0e4c58967158e25925c0c18102692dfe4e589c316b3179c2fe4a8796b2271433389bc93171cac5434985898a246e02584308ddb1bb43778652922b262c48a85030a12))) (q (q (ReplayFast.packedGroup 6 0x21bc47488ad12e22f2c3c689990d5e2a8c4ef89f108ea11c438c8c0b132907063ab838306f6262c48b895d179e25c209cc35516a5037e49785b90b12162c2c0854905b2037c4ce886f11d222b45e581390a8225c40928aa30f1a266464d8755068e1a9c35486b1047e265c4ef87f113e2195412384710d16073c0e086011329326e3a88c890dc214ee23a89f081bf16242c585810a920b644ce88e9115a245c5e581390a8225c409280df0f1a266429d895d072627a45188b5b068e1aa40f989df0fe2091a29dc0f709f2146c5bc853a992f103c2184c4386960d0229dc0f7063a04641e48bcc801b00a429d800d13162572006c92f0b12162c29282d9001a267447488ad12ba2f2c1c989e9027225c455182ff14622d6c3c680e303e6277c4cc87e50fe21aa409685f1848e0d1a006c5890b160b644ce88e9115a25741c989e9027225c45d382ff16b61e34005800d016a02f44ef899905e21c3c35481d70be114ee014853b192e24bc3ab8383072a0e5c4ce886f11d222b44cd89710a0e2f2c3c689991546310a64cc1cf05e1325e49785890b16149416c899d10de23a4456899b0a0e2f2c09c89710f1a26645518c970eaa1aa435889df17321f943f885c719320bc40eb8c9499330b640658105025a0d041a382eb048e06f410d4c97915a23a42c4858b072a1d443e38c9695470b641aa8aa2992f23a443787bb181e325638c89948a7724bc014853b0eae0e0c4ce899b122e25c43c6899919272b946128982992308fc32a453b805216042c58589133a23a4456891701ee13e409c85010a3625c45bc8983063a1e344cc84c50b8e062c08c80df04df1d1c2a040298a7600a44ab894704de1c544a589490b0a1d5c1c1837b131625044a9854d11b2227c42f873f06b6324428383429923250c647cbcf121d096e1ac873d04b60cfa645c715128d32261cb839513bd09be01489470e2a09ba643c42b093610c25dfc2df177d0b961ce8bde84df00a44a9853b12ae251c46c889f10be252c643850705ca262c3ab8b2912820e5c1ca838312860d0c2a485551912255c3a986a70eae0dec4a58737091a297c35986af0316253c4a88c8b06921cf432e865504de0de40a885410b522f7c1078bd4991721841e882c917be16a407e853d0a820ebc22f813301250d0e3ab8395072e1cfc39d85bf18220d6423789f285cb24a429288d9113e217c2c0858b0b12322c2aa8557191a1d5464789df0fca27c41ac873d04b60cfc1a182e50259323646c889f10be0e54644c9df13e20d6439e867d1911322e2c4858b0b0224a446c889f10be1cfc39d835906b632343aa8c8b191f0a1c147821d161e012c4a24c8d8b12162c46c889f10be0e54645c9df13e219ec644c71f1299321e4878947190e262c3ab894106f60e0c5e78942990f16042888be512820b7c642c39315f1320e23b84d499030d445bb4bdf91b6006400e801b105d146628c89e28fd330443e38ba50fd211bc5ef4b938d761952014c53b005224b45c98a9098fb1c7c4cf492d805214ec4968933126331f4498492d805214ec49688cb9196268462cc35705b22a44618c3410a521d5a465c357163a073c16c82ef179622ac4d08395072e23c443b88b511962a4423a855313e21f0c4ef8805106a16346188c5917c219fc62dc6af0ea524b6014853b112631f4458c87311da24b2449cc7d104723b4458887318b50046228882300ce224c0084c7f932231f62a68a9082d305a405d812c805300a429d8c7998f224fa63dc715133d05be0b781650215314e0b58c5298f3267c1ab88ab18ef1c7c4e14c31816e02e41a2870f051230c2014c5250a7600a4532893298eb0b641ab8a910e7a11d45e58b5518bb15643d9882a94cb0d5c478887705b22a4439e8b53105b11d42ac882d1796019a014c53b0052299462e4c738036203a62ec7570b12162c5b0889b10b6235460ac35715221cf42aa82d9163a0cfc3aa826518292f5e00d884494cb2f5c2dbc5b70a4a3174002892c8b6f149462e8757152216042db85bb125a29945f28856989b22b4474886f16c21d5c2c4858b152215545e589f1189a277a5d9cbb3019d31c62c0875697af23a44378525125b0b641ab8a9116c20d043ab85550b16314a014c53b005224bc496871512752da62aa8bd6925b14943dec3931256226c42d88d507060e541cb837b05b20d5c496850715222d8439e8b1d05de155413280cb16d227c43d987bb0f861d4c4ef87e70f9a20d43de86af025a19fc1a281d1048d24b64968bcf12192e964f88ba513bd00a6014853a98df0b3c3804c6d89721712014c03b005231ae38a88e898d31c54633c71313292e962c48c11085615545d285c49863190412340298a4a319a000c02b005200040844b69872a0e4c1cb82d90b1216ec3e089df14ca1f9c3f089f104b60d140968c3116d1319e16c8a1718b61c544564c658802183a631c0f7023d318621585c298bf0c7460e403b807631761ab88e91156313e38f88f480770b6450b8c4f152215541ab873d16c20e541cb852505b2317401d8009007223142838bcb18a6042c3e183450b7620143a9863f048d31762928c5b952215545b08395072e0b641ab8b1d1796314c0e789f10f860d144ef88050b12091c3de8752989f0d5c627891711561c7c48e4c59963a2f2c0e789ee989f0e0c1c9837b18b2) (ReplayFast.packedGroup 6 0x25f41c18bd090470b645e58a17154632945288755111a1ac447088a712de14244118970994b0e0c47088a712de012c2848ca7194904ee16c88c1110623f44bd838306962f2c54f82ef06820cfc5288755039e05b405b813b0516022c3e089df0f4a20143f3824717c204b2345c5b51956224c4be886911c61a2c48987570ea62cac1bd86a7195a145c07b8313041e13e42cf8c20995b185c3f6c7190c751a2e56888e1114e25bc3ab898b0ea60e5c1ca86af0f821f843f6868a99572b444bd45f196f20b643c788c9120a274c4e7898d1796328c65489250352145c56b896b07260bfc51889e903e629440b8828f0d52022c5d38805017617c2654cbcb11162414464804b0a122a8c6538ca50eaa1ac44ce88238096160428584f709f2103c0708431021613040b38822994f10ac24c8430994b1d445db84c10dc211cc3a54ca3931a273c4e9890511920ed45bc85b50eae262c3a98397072a25ac35787c10fc21fb43458ca1924a2b4e0d4831d0a2e2b4a345c509154606743454c3598fe323c61a4c9f8e321c6c4b88ba31329323e2c08c8d8a26278a61acc350ead2f464be834b17a130d61c1839507260e5c21282d90ea632344bf897b10ce238445386af19121f2c38c87b90ff625dc5e581d711560d545db8c870ce6013c2ff8c35043532363a986a7072a0e4c1cb837b084a0b643c788c9120a273c4b586af19121f2c3dc87fb1162249402781a90a420c745e482ab07960d2445582ef13820324312811d0c32185c077820d082a2132458c88b120a232416c88b1190e037c4e04c8783ae19cc17885ff019630da63fc789191600a2633cad1128516e628285b898a71ac43aa4c4d8f8e19e460e87bb0aaa19dc39d4c1d8aae30161ad873e947b2ca45b487ba8cf30d64172c6790e7900a660e87370f12255c46c889f10be252c494802912a61e743cc83b50db228f460285810b16162462689450a0627fc172894105be0bfc5188b5b04b603840f989df0f8e201c62984f909fe103c633890f0a22251a633c7d500962e54071842f03be0fac3d242e58b12162c2c082fb076a236444f8c6705ca243a633c04b18ce0a1c147821c98cf1f1c3e588070ff6319a626cb0f128d30163ab8a3d8db20ed446c889f129624a41cb8393072a250462685810b121f1c3e588070ff630144878a3d128a012c633cc531791317e132873c98a70af41308c5186b21cf251ec8db0c56106c51e8ac309fe03ec4174c4d872625041bd8953129624a46268c8f0a062ca44a38b690ea60e5c64d8c8c989b1d4c4a2862b0d4e29a2625c199077d30763c48c4685cb03dc1728c15884613fa172c31d179a0e7c1724c0587263012606c3e308f2101a602cc5f12812fde40989f103aa2cca3c4c00d18f200343c4899e97d3130c23986e0964f146c4f14a5f807e10c21f9c7bf102a0fca411c8b113bd1e265f4800d805200344118789136e312c49949318f8620141ab82d914bd1e263c4878512ea0d2c59348239262208c4974931926200340148823189a0e0c4b8879306ae1cf44cc867118cd297e5038c5314bd2fbe15986790dc50bce015802d05e52f5605386e4973308fc35386b1048e20143e1865511f129960548b9894bf0d140e7824694330d5c5488b610e7a155433e87ba9263003441187111339232e26286e491632a8c6284893870622361a58bc090471c5400645b7894e118a01dcc9f0a790036006803b0b6d1ef63eb80ce8b6f266c4da893b0b6e2e84548403b801a00ec49988cb0a4a299201dc00d007624c444d885b11aa14943de875714a2162c5b08c14807700344118c4d007631fa411c00d111a16142db8823116116de01d85b6911b1d5c01d88928adb1f3412341c18a9e15b2006c00d03822fba424c4c10cc61b82345c04b144e042c06580ea8adb049c299446b8a6611ac29b41c1801a15b40e0898b00521a2c3ce896b1092249418e8925131625ac60e875690931a2c49e888b120a23240e0800d17962a8c424888d1356303428387530eae012c5ec8a18911b24f42838aa31796222c48288c90eae0e5c3a982d90a4a301438f89c103ae0bc40828b0f111a2632424c68b127a141c5518bcb0382262c4b5888b120a23243a986a70eae0dec00682d917aa26ac4248a5f0b822fdc644488d990e22325eac68b127a141c5518bcb0382262c4b587530d4e1d5c1bd800d05b2149460288498e3e27040eb82f1020a21245ea4c9f830215120cdc19b0f821fb264ec5c508da170264dc04b190d324e107861e990b112c3294bff829e030c06d4a19990e2eda0e0c00d038215b638d89d2838316242c58581001a00a40e08a1915461a2c4648905127a1e645e586d90ada1d54587898d0e3e27040eb888c8adb24f45e5856d120a23242c4858b072a022c40682bd17fe2e5438f81d713812ffe2c08c0c97eb1c7c4e0468b8e3600322dcc04b08622fd421941c18382003209cc2d9027107062c082d90e3624945f28511190a25aa006c00d1325037e3128a68801b00a40068bff125e1d5c1c18395072e1d4c06f899d10de23a4456899b132225c4283878d179626643578aa3191227c45cc854b0b7d037e3ab83830ea6267443788e9115a26444b8878d13321abc6448bcb01be153c5fb40df9316257448b8c9313350036014800d01be24bc3ab8383072a0e5c3a981c1133a)) (q (ReplayFast.packedGroup 6 0x31fa19dc1fd009e31fc19d860d0f9d2cee455891c8f9f0d5c2858b3a8c1b0e0c306871f12e118361c9837b0f2e183428587ce8c1b16d4285886f1796144c3c845298d76186219dc1fd06ae0e0c19d897111560ff638f8976867707f41ab873707060e4c1bd804f18fe1e5c30687250676036e3cb8ae706ae0b642da810100a6036c45782f3179626fc45c88f50a52261a06dc1010f2e2b9c1ab84d315221cf42a4865d0bb6179445f8581034e068c3a986a70dfa0b24167807b07fa2df427684ad0032036a306c79715ce0e4c1bd85b50e3e21bc438895d0f9e329402983ff17961e421ffc79715ce134c31a84490c1a0ffc38082cf00f6069c2f2854915210cee455833a967722ac4ca4a058c561bda3e7cca712b91e464cd88e9115a260c294c509105a1d4c5488c7519362fca0fec3830726013c63f81fd0e2225ac4bf85150f220c7c314873483fb013c63f81fd0f9e28141a488ab0e3214a257cc58d0ea51f3e3e78a058a1626723e7c78b07060dec38d871911d621c44b8899503ae28143a685d50f9d281632e868517f11f3e1e882cf0aed14a6285899480af06a418e83d304ea0de40ad81590bca048c2698056892f06a418e8122867725dc4b18ca5123907f60fe8be513a50bae06080da83fb0e0c0278c7f03fa160419d899d11d621c44b88a0514b60bac4558c9485d726743c5886f115a23a41c1839306f60b641a4835506a60bac38c899503ae0bc4065874d0ac22cec4c8433b8f9e16041c1839306f60b641a4835506a60cec50b8bf503ae0bc460d80c90e3625fc24b879701962be42948b3b8b1a32245db8c370bfe11cc3004af98bb613b425a84d307d2263440dc5090e9507f60fe89050e3623a20fec04f18fe07f44558caf0f9f22ac5fa449792d625fc4928797194911ae16786fc889b134c40d41fd85b20cec50b81fc8677232415ec71b115907f61bd839307060d240fe82eb0ea60cec1a9835505b20af42268c89176e1f3c23584e109be033c64c87a4889b125c29b85350e1215245fa81d705e2032462442bd83fa0af2175c99d122e25744b8878b19490af61c1839305b20af417581d705e2032438d896b12fe2be449242eb87062fd415e41fd8ea60ce419d835306aa0e541cb86d903fa0bac5db87b5108211ac38486b7089a192c23a853485d71d4c353833b06921acc24b85370a6a1c242a48cb301920bac624899d132e1e2c3428bea83fb0e0c15e8353072a0e4c16c8cb30192032c17581fc857b26744b889910f16164c61741fd8db214a45fa8b3b0e1e30dc2f587f9101207f415e821896771c2459d84ec99670b6417881d717ea32be64a899c97eb1c6c5fa4c4989da1c6c38f83e90c022702294c5710aba26aa027cc7f009e00e449c8c490a51327e19f885b836e095c123452990b623542da85290ead312664f89391136216c46a83570b6a2a4439e86790cee04e46244c9f993e24e2654c1bb03b9328e5bc8ad2993f226c42d88d506ae2a4439e86790ea619dc3578139176d14a61ab82d915221cf433c8529068219dc09f8c5c989331742c68bb6926319c43734039809e31fc49880388a530d5c16c8a910a520d025ccc6710dc124c664f835705b22a4439e867905e60bb465681390cba19dc33081cf12620cfc5cc8754926304e416c835705e61d445ea87bb12621f342948c48993f0d5c16c85b51182220c47e88ab17962a4439e813908ea1f0c41a867f105a302619f863f0ea920b654883570e7a11d409c8bb70b1a20b201cc04f181200e43ab4af983522be201cc8af0ea600e447a8c0b8e3e23a2604c357115626f438f899880731abc5e582d9142e0e541c9835715221cf409c86770dba1efc5db87fb00722f225f9c5510aa62eda57cc31d17e5224e15783b8904706a42ef404f9812013a3cdc43507c2101a2f8c1d71611013e027893d0e3624ba09dc59f0b36304a027cc7f009e17c409d88928be3013c5bc85f105b231fc3cd882313a626346518581195224940d4851715a6177c2f1896b09020e4c17f84d701c2128427e482398fe2be45bc87190c761c6438d898318161d544f488230b1a27a43aa871b132a208c4c888ab085615841a48c9f0dc1302e38d8cad0d4e1274657858f181532c60eb821a981732ac5e582d9142e265445688ab13be0d544f8867307de302a657c71b0b0226544c881d7185e186428b81f1162a245a5eac0a917a932b61ca8c529957306c0eb88f4994f245c652c1a9063a0f3a64fc65d0e992be663f875713161d4c3578b790e321c6c411c99512ba208c569891695cf2be405680b115ce1792027c04f193e224e4e7889312fd321e38d8970809f31fc647804e986b11844594c2f940a15846438541034604d40628a5c95f302b405885e29163087c10d82830579013e21285f118fe1e6c57c88c9120a1d5c4c5875306f60e5c1ca896b0d4e1abc3e589df0f721fec4588925009e06a418e8c2f17912be663f8af91869321e2b085930bbd30d63ab898b06f61c6c48b871912ba06a44ca831d11560d241e74be58e36266a57cc7570ea61a9c357871b1046037c4ca482395460b6450b8bcb03ae306c4568c89190e2eda3cdc9cf0d171c6c4cc45f198fe30d42f8879b02771a2c09d88230b020b64652888d1226145c4b88be515f22562652c58107062e1c4898bd18a2e2f8a411c13b1046) (ReplayFast.packedGroup 6 0x15c4400c62d14e115c638a833680e3005c00a8013113a005c00a8013113233e400b8015002600c40138cef10fa0c6c457880e80df0d740ec82f4806b0ac40ea8218806703f41894031806600d43198030806b005c00a8013101e2864677887d115e214a018c027006200d466f403390e200cc00b80150026330c4228571004e01bc42a850b10f201c41bd839f074204d444887270eae16042c2880100e713942a0407190aa142c00b8013002a33cc391802700de0c3407e84f1035a01c467c8017002a004c39b809f06921cfc2a488c300e6150204fc3cf07961bcc3cc4071804e0c2c00a8013002e20bc677887d00e201bc580809e90ab005400980170e4620bc45f85490e362a44426407390aa01bc038807313b1027e4268379115e0f2c112885c806700cc66188888067009c018803519fa33bc43e8033002e0054009803519ba027c430871d05f221341a4873d1566197441e802700e2005435d86190caa083c127409f99ba33bc43e8571002e005400981d7113a027c2ff85e710da20f204fccef10fa075c1098027002e0054009865d17d62204333884d0f1a24b4186830b03e2083c10c82ab16da0f4c0bb809e925b0b9c013839d073e0e8404f88910d8a1c9c67a892c97d7004c00b8015113a21b643680270d7618640f8821b009621642888bea9a0712d415586fa99bb33bc43e8017002a004c012889d19ba19c467c4d0187d617a43004cdd802e00540098cef10fa2274391882f03ae17fc38582ed19f2005400980170e46337267fc3490e7933f666f885c99eb133437b44c988561322666c59d0efe15ea2b8c57110e133260c889f28ae3005400980170e4620bc4348cf5199a15242b88cc899eb005c009801519e620a4434887919ea005400980170e4620bc013830d19f70dec6144cf5804e004c00b80150e4633cc07e882919ea33e638d884c99ef1dcc3b54cf5802a004c00b882f10d233d44618a8a99eb0d8443c8b7700de004c1c18a4d026a22442a485a70a8133ce2888beb004d33c607b8a4499df1c7c4384ced8a7a12c43294ceb82ca059c3ab4ce98c3e13d43b74ce78b6203f43b78ce58c2a13fa671c61f19c30c2427f4cdf841208e266ec357105d336e3c083a10ed10a0e14682830771325607081f10605009e013885291970adc465486586ba0bb4031c25d077100de031835f05de0f040a48c950575009e4328859004e21a401b8033002e0054009889d0a221c6c276884d0a922a2a66cc62d0c31335e3f981dc99ab145c27c4cd38ff607e2668c1350a81333e1b083b895430df45504ccb8d521d52432c017002a004c43288791996152444e8ccd806e00cc6664ccb999621c2666c50b09d9332e00b80150026009c434871b19932a2c4264cc781c228ca432c017002a004c4328cc597ea2132432c865004e21a41b0837d16ed330e38a887099831aa45014cbf8422187a65ec6b30f8d32ee253861e99731cac1cd82ff02e21d5a172c36705c932de395839b01ca0bfa5fbc3ef08da10a23e6c429085a14240264027802e005400980270f992fd638d889c9433005c00a80130f9b213438d8870804f1f344328bf5004e214e5fb8860804f16d4448835707260b7c3958853004e1cf4548825b186204e423a8c5c8f9b2fd44488865002e00540098bf7105e004c00b8015072621e4395835705be214c013889d0e3e21f45598a190f9a0bb419f875516b6216a5fbc72310e12fd665c8bf50026005400b8bf7197232dc3b487830f0200942d38cba87b70f6c2274cbb8026005400b884d11862bcc65d4bf7996e32e43bb8bf6997332dc00a8013002e2154038806f00e61dbc3b383a50f061ddc3c089d9109a009444e871f10fa2bcc2a48541118532de00b8015002632e41d2809b067616c43b587770f02213401286cb002e01cc4408463196e2bf265dc87d0e3e227265cc6d50da6027a65bc017002a004c2a4853d11850a6e14d82d4996b0e5c5ab4a778d5e29da659c41b0a4532be1df81430771329e3ba8766994b146c27c4c998b4e118264ac4c50b8d3226102839d062131d61cc8b5b13fd318e1c482fc989306542e34c2f83ae17fa60dc5e90bd61e825fcc2b704312fde3b48bf58b6216bc1d1809e97d700cc0188c6291530adc45444a9895215125e5c17f07551a3e0ec8ac08d1b1a3c346807a8d4701dc03a86a296fb0adc3724b3b898e2fdc412484785fe09d41c387c6905b17fc3e7c70b05d91e46479801b0032211a31ac3670cfa1cf2306c5eb05b61c3a226c14b04be27c21ffc5af06eb1b4c3b7433b8f062d8a179c17d01fd09d617f828d060107f606582dd05dd036e1f589ee80af07f40278c7f0676015c3e7873706ea1e5c06d41598036007402140db81b6145c285891681b70d5c39e865d05b20bcc5e585b5089a134c28e86350dee23a445686a7105a1d4a02bc1fd06ae22ac0ac804f18fe07f439b833b06ea1e5c573835707260dec4b180db00ae2cea06dc15903fa1cdc19d8375009e31fc06d899482b30ffc0278c7f03fa1cdc19d83750f2e0e4c1bd860d16f21c7c1ba895d122e0c740d483d3024609d40ac83788c1b013c63f873706ea1e5c269871f12ba245c18e81a907a6179413a815b06f10ffe63f81fd0e6e0cec1ba85b507fe113638f8bcb10de1e421ffc04f18fe1e5c573810100a61134438804f07fe)))) (q (q (ReplayFast.packedGroup 6 0x1c8c47544938d4e27a2026caef0099113656e8540809b240c54b86a7009a058447983b50e9e023c046809109262b6c226838b0d621ad414388ff11f60efc3f781990c5a234c46b80f7182e341c6874adb82c223cc283850311d6234c5f888e6889b240c249816111e61c9c026889501420e0c3ab8a510b02162c045880d17c613e427b88d301c2106c0cc810b11ce0efc1dd804b089a097c15d44938926234c28888ea8927240c57388e70a0205844798727009a2a5c35382fb076a1d3c0cc844d11fe2b6c31688d70096043408580b517ee2ff45e1838b09252ff62c48c6c97ef058465a88f2978722540508bfc889b05844798199009a2a5c35388950142214435786b1098a348c2e285c70c3e162c3a8840f13be0efc1dd8bf708992bae0a589f095cf14344754adb8fde2a5254bcaeb16151ede57789028f0b08340f781ca8dbf153454643638cea1eea026c363009a237c395874f02c200a638e871100510d8e0b083b50e9e02c4057890706c61b7c338866711fe1e1447d46df86c6013446b88df0e560e241da87b711f62a5c47f87550e9e058405880af0d4e1b7a54bc6a915951ede046808f0122058447988df14ee23bc1b1804d11ae1edc47f874915961a9c32a8add152e017a3dbc16106c60ed43a780b1015e1e1635d86df8df618de37e86290f390d8e48388df009a235c395838902c223cc44a80a110a2197439d873d164a017c528814b0aaa16ec1b18bc3077d013605880af009a23fc3db86a70dbe240c31b86ff0df61e1432e890713ca2b6a36fc04d11fe1edc353872d0dbd2b7604680691a4a023c035824e94ef161402f47ef82c202c405786ff0df61a143ce46df876a1d3c0b080b1015e18b437f86fb0e8a1e72026c21311be1cac1c4816111e62254050885115de240c53b804d0a0e066436f83bb077e097c15787c70f96277c3f787fb0f6e1b7445082ff18c6038c0fc8c37036b06d42ff47b791be1cac585404d92060e2447589ff11a60584479872b071229dc109889501421ac428888db11ce2c9402f8503098a1f1c2c087b709ee013464b48db8d4e1e1e3198a688dbf1cac1c4858b03221b7a2bccadd120505864758aef120615e40b082d9162515e639388da82c31e1c483857906a22934573890b0706058468bc1450775236e573890a81b3032417780d911b52b9e475850b1a411e562a9855113e115e657388e30f06242c3cb88ff0f2a240c39380ad0af202c4475850b0bba16043a987570d621abc046808f0122345c47783970f0e241c57388e30f06242c3cb88ff112a02844288bf38f8e19e45f98a2a9a4b007c09a4d2383e2082446b804b159915e6475855d0af1222615788889a4302c405687490b3a177268fc0c901c2046a570c0b1015e1b0c5704d1d8d620e644ff4161912a028442883510706058253dc04b14f534560db83449a270d4439e4b0d89221274370478795ce1e1c4818775015a34540588d130b022c342ee4d1b88be14f24edc62713b52b9e5868ae69a331c9c5854d138f1e238c48583831a25345e05880ad0b26177268ac5610af1344e4858d118e4e1d5a687c1d717bd3436072818f0215342e13083b89a13199c2ff4b6586d22d9417a4ae9816202bc32e866715d1341e05680ab063204824f7c1d113dd3416300870b05e133f616886f899df197c3234bed8f6a21025aec28518a528ae39d873f0cee0d6c3dd45cb8b5204cc2a0415b8912056c03d42c389be2fb2020c4d30c56237c20d851316ba01041618cef0b96102c1bb8487145633cc52d859f0bba05dc27e4cf38d8a166c2594a2b8d8e187414b86fa8b97283458781850b36296c3638c3c8587010446f862b0836144c2698b5d19de12145178573141a2c3c03d81850b96166c52d82c31455010646f862b0836144c2698cef088e037c3d7861b0d8e296c2cf84fd01ea03e40298203008133be011861709ee186c363801299bf134c28e85da99bb18b4661c2070c31308e33d8ab698431ddc5378beb14b616c4609c3a50ed52fae3bb8b678daa2c061d1876894b7237c00d8019003a21d2520cb0f141a061407f4a238f1a0b443804a198e7e16ec1dd42818eaa2944675828713bd058639f825b0e7a0cfc1a08a5107760ee423a89f1050205844ef45e589a61e5c2f249d9805e00b4302492d80ce20dc33f48bf8bee1f3a45bc39313d20bf435387aa895312a42a0482991a6006c00e801910510f0e1a4837b015e02ac1e183a111be0b6458e872905fa07340eb81f10466235a448cc2915bd222615a89f282771b2c5344013802604ea0acc01302b11a36009868c910b004c61048818026304a43ec0131845025600980948127004c04940438026010a04bc013012d01160098044808f004c023469780261a5a2bbc0130aed21e60098b6690e3004c520486d8026296a434c013144501ee009807a8d23004c3484861890e101a0a8c1510269216600988b680e3004c03847438d96187a038c6a7116d00c61a38027837a07e200bc3610e8500560e882db05e1004e0098017002a33bc43e8027006201c442c8319105e0c8440781d7063a2a7c434485d8d961da2429c7730ed101c6038885290ab19f42b8c3630e7901c60098017002a227408080710ae233e2375c6eb0bc115c61da82e700622794677887d004e005c00a80130ce2199c442883d0d76) (q (ReplayFast.packedGroup 6 0x17fc47f865d0d8618ac37d4037806a239c01b88df009a29e4554406d806a239c20d806c83db0b5c180406d8e3600c448586cb0be6023c035806d1716187c3528102806b00d43db4103985a195201ac16111e600d447f84c5006e00c4485810303da238c3bb81fb0dc21a9c3b4837b0742086a0fdc091011e0234018890b0e921ddc38e8bdf0cba197c3a688fb078621720f6c0311216040c0b088f3006a23fc2628505033217142c081fb0cbe23ec36581ec8437237c3948a3083f70584479803511fe13140cc85050b8a1604018890b02061b8435381ed8ede0dec448410382c223cc01a88ff0e5a131428280311216241c338810311c61e7c0cc86e10b8a1a9c0f64103820623ec1da85f30e5a109401a81fb0c76084c47f89070ce2058447984c5155e1b841f786ad04361b9a081c5f30e5a109401a81fb0c7623fc483867102c223cc26280311216097446f86e10dce0a1c081425d8d9608241d08ce91469040e31e803511fe19c40b088f3098a00dc018872904ba040c475425d82c223cc28284310936343441d41038c7a058447984c50a0a040c18082d7162507ee01a88ff120e19c42f9806b00da1a940b088f3098a14143a480311216024437086e70d4e0a1c30b840f086210a402583ef03f60ed410d844d11f5086e0b088f3014221445848a8d04ba155c3d341fb82c223cc282803511fe1314018890b120e19c437086a70e5a238c3cf81990b8a07b62c08766806b00dc018890b020202bc05586c303da240c0fd87810ee6238c483803511ae18b45388b1711be1ca42b8821b039a08f43f783328437225405088510c0a17fc680873d07de1c2c2f5836506021eec07187a0806b07ec018890b0f02238c0b088f303321dcc4838505006e012c01a810b021a086c05a81d7149a058447980a110a215542ab87b30d731f6406841fb8062242c3618037016202bc37f862d11ae012c10d81fb11d50956578873c83f7075c58941ed8ef22b8201bc1fb11be058447981ed11ce14140f887890c3e186420780370c5a235c0f981f5009610c421784b9097e0fac35c825502151ae644a80a110a2039407189e084ab05844798505009622540508851031e06544ef89f10f4a075407182e3172a042412f8255016e0d1201bc1f10f12187c207861903f6237c0b088f303da239c28285f30142214447f84c50fd218ec109842907de1ae447d865f16121b8437381b504ba0a3c0fc87f90f8a1f544f888071142076c0ca803705711ae60f8803112161e2430f8749012201b435c865d089b194c32a83e508c2169c22646b983da239c0b088f30a0a23fc26281f10f12187c20787e9085223ac1f783eb0be6186431d8213112a028442886e10dce0a3c35c8195036a07e43fc89f10f4a097c0fe8b12836b17ac0da483b912a028448d46b98062058447981ed11ce14140fd88df11fe13140f8890b0f12187c20784310c7a1b84147810308520fbc46588e3014221442e285c7020e160458681490ece1ae43bb883b120e31444f8410382c223cc44a80a101ca040c2e28b0d12372fb435c48cb8dce242c31e816111e602844288199056a17142e38581161a1dbc35c837b10762bac1dd47e991fe058447981ed11ce13140f887890c3e103c30c85050c62246c46b47898062242c0f688e702c223cc35386c30d9623fc47d8579898a0c8e32f86e083f7058447981ed11ce00c448581fb12062bb419188e311ae15e435386c3119623fa2bcc1ed11ce07ec481832311ae012c0b088f30a0a07c430f8619081e18a45d788fe83f707ec048808f011a15e447181f10062242c1d0830b062a2f7c4578a99120d15e60f688e703f6012c109872d02c223cc28281f102020ed40cc810b01c20c4c187837b066e0eec1a8857883f7235c0f88031121607ec47183a114b107ee048808f011a235c3c48bdf03da239c17d816111e614140f88895014221440cc87e906260384083810b155a032c53e828d03f61fe43fe87c50ff630dc4038a9702e6022c1a58a9f093a126424883c1154e10a415d8be913e12a5e0b088f3014221442e28c9d084e1efc0ec860094fb058461488f28fd3058467d88f28f1300c4485816111e607c418b830b06f60e844718c810af31c7448341ed83e2036620d80311216187c3658a94809b1ca42bc403195de240c048808f011a1fbc5ef872702c21d3c3c4804d11c605844798aef12061c9c3f480d911a60244047808d0fde2f7c5518cb505b2084c44a80a103da237c1c9898b13d20bfc518858516b6277c3e587e50ff605a401841ed809a238c0b088f315de240c39387e9196a0244047808d0fde2f7c16c80d911a617cc44a80af015602840358851063629f455d86330c5a07340f688e711fe0bc468081b3195a032c4f047e982c223cc05780ab0b12262c3a988df0d5e29f431688fe81b323ac2888a9702020244047808d0fde2f7c57789030e4e0584479804d11c6225405680ab014221443a48ad711be0b5c06c832d11ae075c57182f10192051c276811b0e360fa407089070c0a09d417f86350e720e6c3f44a978122023c04687ef17be2bbc4818727009a238c0b088f3015a02ac28085030e9223ac4738ad711be0b5c06c832d11ae075c17880c909da1c6c1f489070c0a19c433388ff180623ea06cc0af015a02ac090812301c2036457b82fe8fdf) (ReplayFast.packedGroup 6 0x29c44ab8a3b0cba23ac4a9872706f61d5c2c0807315b6252c4aa8a7112ae28ec32e873b0a9223ac4a9872706f61d5c2c080730136251c38f850b09f213dc3f7841d094221842ed85dd09da0f240878155035528ee475895314e2255c393837b0eae16044ff86a700e628ec4a7865308ba129c4a48585129613dc2858946947723ac4a98a7112ae1c9c1bd87570b0227fc03986a912a228ec4a4858512961ebc21184f70c42142c3924a3b91d6254c538895706f625544ff86a912a21c9c3ab85810d4e01cc24688d910be227c51d894d151a152429e84a717162bdc4a24a3b91d6254c538895706f627fc354895100e618843d748e7830e2bc2417c6210c3101ce4a38aef128a23ac4a98a7112ae1c9c1bd88d910be227c38f871b129a25544ff8a510eae1a9c2c08af7129e01cc5ef829f0caa196c32e847d0e7a1cec51d894b105e149423083e50a1613da417ca7112ae23ac4a9872706f629443ab889f10be23644ff8af7129e0a7c35386550cb6197439e873b147615240a5827f0b0225242a0845f024a0d6462e8c2307de1c2c2f485eb0c0a0d1c0e6824711ce201441780b30f6128ee0a5827f11b2217c44f858b0aaa277c1ac89f080e723ac4a98a7112ae1c9c1bd87570b02060c0bf8a3b129616144a4807309f128ee0c188eb12a629c44ab872706f628ea57bc5e71566199c54686b50bfe308c0a582630f6627c441589df0b16163c2ac4af182fe1502577caef17be061c0c18c3a95df0a9c1518c3895db18cc5ce4aeb884613da573c0d501e20472550c79719f929c653885af14e2061c5ef829f0eca2a844a7865b0caa11f4048861f07ca3262550cc471542250c1a88ab315bd29c66228a7095bb0ea41d38bde94e32554538895115ba0e844a18d130ce22b7a56ec94115ce0dec56e83a507462f7c47589530e5228c40f88b7295bb2b744a04ae989820fbc2144ae7854e2b741d286d317bd2b76475895314e225544a1872912a20dec46c885f0adb0d4416f8a4d1a2619e45188341067e11d409f86610f760a0c0de856c94e31b0c4aa837b0ece1dfc3c0894b12862b741d48a7095bb25543b3877f0f022b9c56e8bde95cf250c4a5837b074e29c64a082df06a229341a085490a9a04945384ae18846338a56ecadd15bf253438f894695bb1d9c3c089430efe252c4aa8351149a2acc4a785490a9a27b44a44adb96861cec5a4894895af103c3a14abb8c721c02553c5e70e1d2a861d283a317bd2a6616783d4952f03e40494a958a921cea53ec103140129e630c86550df209ac0814a718a822522531c49f1905242e0c281870619241e13582d29207064453248ff8d8627e247dc66716b108e6101823891ef145427b48f3841e1862475c7171915239e10581ca91c70b7c4a048df88f6118a46bc1830755234e2a3853d02a604d2465c0750afd22de0628134912b00c43b587890ecd22464a18941121e0df46404881806200640ac4859969a264a428c49f08ee1362427c0f509f120ee36887688fdf105c27b47e98062006c00e801910991f4e222844708fe102a3dbc77b16c600c428a859d09f21d9c27b8789830627ea3a4c2a5011d1a3e07e84f8811f00c40474571806216c45cf801b0032296c02280430625126e5a6873a85e70b7c179405785ce015a01cc2130071013e3a7804e801b0b9c006444d8cd61a3a1e1c0a916750bce39588b680af084c02b40398e9e00e2027c2e7009d00363a7800c833702940cd425d8e4e1d4a12ac5e719dd086e3958c6283f712c45c641c78d8e33720b0c31b1911040e14e8c2c81b3031417940b18062006c00c801d113102be42780ab8062006400e801b10b102460188a62811f006c440408d872628c2036c54d0b7d01ae07b8319061d01a6393858918b500c601888ea806b098c12f8b94806300c438f88f680632bbc01a88d3120602ac39488df0062242c034806d0eee238c047808d012202c401a88d3120602ac39488df01ee01a4018890b00da2a543a2806a815700c4485806900da00d446980d90156237c3a28a9501ee01ae047806b061a0c3c3b08102815700c4485806900da1ddc471837d015502b60e381ea815702bc46b80d9006a234c05680ab011e0234048816117be0b5c0eb82ff160e0bc20b0c71d00d902be018890b00d201b43bb88e301b202bc0558aff05be0bf40f88233039a2a7c56f40d98062242c034806d0eee238c01a88d302c223cc047808d0122036446f82df06fa0bf417f81fb11ae0cac5ef8a9f06962a840e882ef0506065c05a8035019e1f4c3e281f883f7084c38e833081b300d4469808f011a0244058c31906422f7c5d188d680db0244047808d0fde2f7c0368907014319c43d1406d8fde01a447f8907016200c4485806d0f02238c047808d01222f7c1b080a103ae2c42050c67b0cfa00d4050885116ca0bb417a87b305ba1f6406740b1962e01b6018890b00d21e0412a4069806a234c05780ad1532241c036806901620c9c67f83d48163238c0368d1280d3241c036808f011a02445ef806913ca238a034c091011e02345ef8907006a234c034832d115e235a034c0af015a01ac034837907a901b6018890b0ce22ba447f404d87760f0414282ba806f008c205403591d600d4473808f011a024403688fb006e036410488d70e462f7c0eb85e70062242c05880af0be2))) (q (q (ReplayFast.packedGroup 6 0x1ebc600808f14aa03f4493805309f613fc00981810b520fcc063884307f2270c0eb8b15133e28344c743f98e3e148c1fc83e70886133c23243f389d2267a0e9c19501961c9c0ac81d307e632f4363861e87e7032c362861e83a7187c36286c70035056607e839f0625032e39388cd121201ac4ab888f0e0e1c0c21184210836263c1eb8a8f127e074c6448313116e0c7407080fd02b2210c4938c2d059206cc5308509055218845fb824d1386032c4e581d71a0211342ff87a916910f5e2118cfa83a71c9c20d898f00d6255c0f8820f110a29544938b1503ae073e63e89c2832b01ac393895719e6073c00f80fb19d22834673898f127e06544148a55073e249c18981f1162a075c63b419580d61c9c4ab893f13a203ec506898f003e2424447872d193a212c27d8581124e1404285804b1372131421985c50b7e065423881d3162a07c445b8cc50e3e10da0e7c06b0e4e255c6798cef124e27444668909111e1c1c21781cf141a13ec27f8ce7131e14042858581127e012c4dc84c50e9610c42e285bf07b2065423881d3162a0bb41788b9503e2097c06583130f76333c0d987a083a7074c0eb83f2839f10bc035872712ae33cc677892713a22334484888f01c203f44fa884307ae14340f8820f0412023c49f8053091a33944c7850917ee012c58a80cd0196073c0e987a10f4a1eec40c84c114bd143607e8cef13a2186c30f8c6d1932014c67f8b0f0a1a0fdc6728b7b07ce214423b859308c9326607e861f18da272c30d8a8f0c4e0e744e18c9902b127d639380fd085e01ac67989d1041a2b0c683831b0c4e27d2683c7270c3e31b44e58727127e255c4e88cff0c4a17c44e14cff8e5a1c7c31d442f8e4e33cc677892713a2103c21184210836210c4c7820d0a1233ec52c8313127e0384279804b17ee10bc06483e909da1c7c38d854913862bcc4eb4cfb873e0e744fd80aa99df03dc425831d19dd33ce393899e99df10843ad884299d3083c1ce88b699cf0c6c5224c89861e0c2c07e839d1912108c4404ce5961e14342518b7a99630fec65889c299c70fa422583e699bb1c9c2518b7b133d333e30f8cc5830e12c41538cbd8032007442142b18962061c153801a80c7018c158821e993312ac64c49f593ea270a64ec0fb09fd27d6381820d061e187c3538c6d1396197c50185ff047e27d264cc3e707d22aba64bc39f01220c541ce8881061d322e27f8c89861230b430f406b8e4e01ac640c723133d31ce26289b898db1b3c3668880985b1b14363888097db1bfc37b827705a501ae5f6806a982b1fcc3df4bed875203f46738312969b16c407e8ce494e71b0c59b4a218d861e043b64375862e2cc2035c06b06ea0e9c616859d0bb213fc414c4210846006402345d9841a006c3698b7280d70dd41d38c2d00d61d843b18c15015501ae6168a7306ea0e9c1bd806b0bb228845a6876713f61b4c3618bed0f2200640588b07003620a45d78024969b30b41ba8a73074e0dec03585af169a1e4400c80b1003620a46408cc486eb30b41898375041e318e2d7808e86eb30b4189820f06ea023a62dc20f110a13fa623ca4d068230662a48c18985b03bc616861f084613d45e18880985b03ec184820f07fe05625fbc04b02112fce319861c80d703dc03540ef8da61b54440406b81de01ac18c830f061a083c10683a9008a024420fc41f17d92fc63cf876697db2d3427f40ef863203bc187830d00d60ea42ecc091074e2fb20d7c11f023205340d785d90ecd2fb644285af09fd01ae18c8bcd00d603dc1078209041a2fb402280d3184a031c5bc817f023221f41d881a5026d2fb639380f708422fa6425899e9477142c4b045998b3228ea511c29705a914ee35a8cbc86d718b4511428186da0dac03d414586c2333c1dd89e51516098414081450a752f8e28784f697af1dd45b14bc3874e1fba5d7c2b718951e561a88383149a344c1dd83b90aa2154c5b289f1050119e63938cad0cf21e54515c6af0b1a09723cac39717e519e665686790eae29442c787c713be1e545154b9f849a006a5c6c6d50ed12e2e39389ff14a22a225b2c2671a15018e131806282b70b840f9821a806300c40ad40138062004a0acc03102b11a36018868c910b00c4442487d806221f200dc031003500660188018803b00c400e4b4d80622e7a34bc0310d2d15de018857690f300c443c4871806221c2436c03110d9290e0188a4290d300c4434441180621042029c03100a50156018805493f700c44fd407b806201ea348c0310d212d2617682f10c02051c23987be967700c42b4856500f52c5e2f38d08962700c400e8bd6908b00c442285b10b5e0062422c0310b6216bc00d8b9f108912062ef85e30902135a588c27b04f20be2586c72906fa15b2375c4f709fe146c07f46e98dd21baa583c031003a31ca3c4c031061e186c3c4861895ff12ac57bc547143a14f42b9c1530c0d030606080fe854b0a94108456f806215bc2b9807a95e315942a24aef8cb2194c150824e95b70a7c1274a71894e0f942304a3b8062115c03d8563025e1502508c633142122de07d831283c7078c5c847ef8daa1dba303c17d116d0f2621184cd19e501ce6228073084623ac4a98a7112ae0dec4aa89ff0792253c354895114761a9c393875700e6123446c885f113e2e2c30b89450c0e2bdc4a643c992aa) (ReplayFast.packedGroup 6 0x259c49582b710a6258459b895f04fe228c46e88630382258c06f895b098a140c55e86630cca2df457285c50d56153c66441c18e4e1ca4030896d0daa1d8c3b7858100d6259c495885312c2214459b895f04fe228c43187050e06197c56a85ff03aa0e040e08a6490a71ca403087630e4e25b436a885290a31d8c393872900c225b436a885112b222dc2ce87830ed922de39480610e4e25b44288959184225ac36a8763166e257c4b088b7124f037c4ad890380c21ca4393896d0daa1d8c59b895f0a9a01ac4b3876f119b160457248b78e520184393896d184225ac035896712c621ae3388b4290a31c9c394806112da1b54035896712560adc46688b70eea25844358851157a256c3b1876f0b02258c59b895f04fe228c4318705124e259415b824103822b5448183be924f1b5420d861f053a242e3a2865490a3258c36a89670cba197c4b28655053a187c20d8850916f018439488cd10d6258c035896712d619c445b48cd8e5201843b18727171a25b2435c72900c21c9c4b686d500d61d8c43548b78e520184689896a90d70ed439687190f3e214e2ce876e8ec71c9c394806112da1b54035837b05460e8c4ac8763125630e442888530e3225aa429c72900c201ac4b3835117812146396880f8c7618623b1c0610e521c9c4b686d505460e8c20f89630d271a4c4b5872900c21c6c4ae46938e520184035896712b210de3388d12883f189c30c43eb824e2ed21efc59d0ecd03e620d8bf280d71ca4030872712da01ac4ac87810d861d9c39480610e4e25b4361806b12b21e042d885af1602296a035c7270e5201844b686c300d6203c07c859d0b6216bc2d3884312c202444af829d086e25ac1ef8b4281f303e439480610e4e25b4581896b101e01ac361841f04220a741f5441f8e520184393896d0d862c0c4b5880f00d607241f5cd1307bf197432a8b9681f31ca4030872712da2c0c4b5880f00d6258c36188a311ba218c38287030c5a080c428835110a603e427f840f08361d8c4ad89410d26244420f873d07d619745cb8c8507bd214e0ca861690a3203c103862d0f5e023a421c5b118c520665878a0d0b6216bc440480f8e5201843b1894100d6258c393896d03c62e8c495476592ba1c6c4b5476380c21ca4383c72312b91a4e030872901e213e4288895c8bb3167458141b38e422502035c0610e521c7c4ae4061836601840358729049913c649289cf130a26da1fcc04b07e1093612685af07f21d8c3af857101ab083c18980d509ea2e3a274c019041e22da1fcc24d0b5e16c41fc84658ed20e9c05543f9849a16bc36a87650ae10936232824d0ece1b0c1fc4465803e327423283a7075220a2232cc9d0ede185445b424d849a1dbc06d83af032a13fa126c3a707521d842ec88290156025c12684438612187a1fcca6f10d61dac1fc837b074e0ea456e85d9003202c4407888d004910de3648852885f06641b089e70099107e1ab8703184618d45518a0703fa27ba1fcc3a7075200720d9c1b300c10fce2d08ca68367082401981b3041200cc06a83a71052187c1d3882901b61d9427f4337858a08ca126c41f003908b61048a1083c71b0c66c41b38bb20e9c36a861f062613d43f741958842011a06dc0fd01dd03560198313116e03bc065c693008500ce1d4803280c301ac393895700c2035407b80fd01f6249c06581f1041e08241068885011e24fc029884309ee2e2466e898f133e012c65840cb81aa1c9c07b8061019601ac39680db131e106c50884f70c3e0cdc1f9830a81b7035439380fb01ee249c07e80e100c201ac4ab80cb13021cb43818509032a08b421184211102210c1858337038e274455680db0c3231b45c881e31396073457d89c281b706cc2078509119a24244478611045e189c15489c3049a2ba44e5834b089a2abc0fe80da845b1c9c03589570196260403080d5032a1c9c06a80fd01f6187c61689d100c213dc258888118da272c353861b01ee032c035872d06160cdc4ed822d13862e44557825519c6210a0cac0fb01fa06541fc84f6832b108c210842f10850356393806109f213ec21080d50626061c211806b12ae032c4c0842f032a210a217c01b053e2f6c0e5419586f61c1c1a582ef13ba0d0206ac72700c213ec21084f900d6032c396820f041208344428843030e060418680c7066e03544cf406180d61c9c4ab80cb13021cb4030842109e6065421b820f041a22144218443085e0c32221c70702fe2f74063443789e61cb4187842f866e14444cf41958e4e0184279806b12ae032c4c08209148a0c4c190837b124e30a44dc850b133d018639380cb1302018407080f701fa13c44938195127e082450889db0c36187c4c789c30c5a1a9c63689d11396197c4cf86e10a1631ca0cac5010e4e06544c7804b133e042c2858199137106563938b0f133d018639380611386065449f84ff04120c4c1fcc61f07e70ac4662419580d61c9c4ab80cb17462602030c72717d21c9c4ed84ff00d6032c396819513a20cdc030898f0c4a29a430d84b112161d220e9c6270c3501864938981127e0cdc15b804b00c208720cac6210f5e186c30b82090e920cdc48540cb87e61c9c0e98209127e07c40ca80cb0c5618844c789c300d61c9c4ab81d7162a249c07b8be887e701ac393895703a6082449f820d041e07c40ca80cb0e5a)) (q (ReplayFast.packedGroup 6 0x83c43e4b49872625aa59fc39312c625945cb8b5895f7142c52e4add870625da549c62b14e7303420384850a79299e1c1897e94cb075c4aa4a5f8ace28ba522c2c90df928ee00c8134943307ec53949ef88021cfc5468b22912322444a544b38b2a12ca13ec29f053209f24afcb0f141a1694440495b830622021b0c02108be0d822b1c56300f522ee4cf804f128d1fb6548895115fa253a394c09b0e5107ee30481fa89cf060c0bf80c70125138e1ab835112851006526897683f7139c0c381fb0802138c242879b0b4a024427d8881054e1e6c30f4729813a0eca273c1fb09ce00841f1836089cf10040fd84e3090a1ca4203436186c2151a20ec2cf12b510060fd8a2f0c1610040c3895f05460a9c30f440183f6121430587ed08190d860a9817f026907ee30481fa84a3010c27e41fb917609441b0840111ce2864273841d13de07ec00c441d883a0eca4f7c8bb04a20d844738a3b087a27ba51dcc0d0a8a04d403a8aee943322ec128836111ce27b400e80191102011c50e48bb8e4e0d82200c3770802286445d81fb0a7922ee1bb88bb0a892866153865286c318241b049f580c2218c4ea470593aa1c1449d49eb987e255a4eec47907c610124edc93d12aa018401c491192a60b641a0485780c231fa381c00110ad143616c8c42876302741d5436192221c6c48888e704a2276c1b083b10a1a0ecc4f587150b0214341f4837b124e218c4c2450d8a1a239c4fa450f8a161072286c39d11ce0dec20e8b0f1052143c31d84ff193a082444080970c3e1c8c35387030eaa14344ea470380c2274c4ee895287630ec42c9891106c20ec43cb8cdf181a14f21d8c36113b6244447383b107660274153829908761bf43c983e90c5a1c8c38143b186c2239c12883b113eb0e742d2801d00321fa464b8bdf10422a4c41e49ef8b4a18de414888109f50ec6473839d0761107627c84f7110203ec20e8046876320a4645436193b62444473825106f60ec41d682a7054627ac31b85930e2a01ac30f843506c118de47389db076227ac14c82a7013a164c21d863693d7027458f853c86c30fa431d861f07c2011c0628a670d262a1c4f5898506c22d643d1894e86c325dc4d7894d06c228624f5c0610f46254a381c70310c631fa4edc5a713b5277654387a2887710ec23f84d493b714f458f847907c6129c3f684068e07270c4e585e70e05263e3188cbe930b1d5c428491192220ddc20089851176169429e498586ee151245dc01d003222ec205495f8b4a00724adc78d0df9249e4e189cb155e2742424c0c31091244615182a70c16187a481ca870e7922de204840d004222ea305c43507c21022158c1e504f9094612888e700360a7c04882b10c16072a158c727054e0ac421a8b8e8563094458f8023080e01dc1584853950e214c4e0486380c21cac4b448539392197c4e7485196fe275a3c2c9cd137e2abc4e34727854e0a7c32a47058072254a2a1c7970df90ac61588401830e05fc29f42b1803e04d42a242518e0a1c9c2a1840104a2117432982b10a79094604d809d0766007c254813500ea094439186330f0921260a781348a87182404d8023003e101c03b84790a851c9e2d5853d08a6129c39387ed887a13da3b2c2d915051c9e0118609080d1c1601187050e4e114c31284048ec70e845f847278e0a027404d89eb0e4e0eca3a2c43d0e5310d427b47278c1602740118b6b0c4a083420281cb00f20942382c09b06ee007c011840b00ee150e09a85a50a851c0e4ab893f1386075c3004693939e272455789c088db11b462e46658912194a331c07700f20de2240c38f0722277a0f4c1e9064a0be211cc18f0b8205c408541c18b3e166c0d9c01b1979041e1ce83d280d712a458f854480c30184394806a81bf078411c406b80d6259c331896b0e4e25b406f86650366120408383a516822594330895d161e07044ad448181be1c9c4b6866512ba01ac4b3866312d606cc04d8b0f12c228ec519818302ee12043c189591a2619845a089648cc706cc393896d12ba30843318107030628cc4b041c1820e13141d28b3f0dc106ce035896701be1c9c4b6866512ba296c21181b309ee13fc0838511184203640e0896b12c619c427285411686257a332c5af0b62296a331c72712da2f5c610810712c1070607f80ef003e185c30f8627042106ce03087270e5225b44b0859d147613da083c0610e52041c4ad87270e5201844b680df10322572083c0610e5207044b1806b12ce16d44ac80df0e4e25b439681070846296c2d8871912d61e7c2bd89650cc227940d94149856e2af2083c50312ce13144ac88a311ba218c3318a5b02be16c427f80e101ea05f40c189110ede066435386cb12ca212437281070b8e171415a82af029215244f8854113be160c4af46638da616bc3b788d709fd079e0f382f883831ca4030869281f313dc27c842301ea220206fc72900c21d9439480610e4e25b436a80df040e03e44ad88531206258206fc7270e5201844b686d500d6259c429896101be2564610896b038219c4493896283830184394872712da1b543b18b3712be214c4b080df12b230845a1896a81bf1ca403087630e4e25b436a87690e52018403583b510a61c9c4b6872d0f3e037c4b287450daa195414e86190c3e106c3f640df8e4e1ca4030896d0daa1d8c3b7858100d6) (ReplayFast.packedGroup 6 0x25c1884af78b4e2bda5f8c06115492efe2d18ce8883b1a7420e4b8d85b22e32573c50b17e10d861b08d1a92df144457348858e562efa234c20f1109053e2c9814e835711a40d541c18b3a07021edc46907b500c613d803091ef029405383c08ef702dc43e451592ea25e42bc896e87630ec43b7414f8a2a13e447b877b1129037600c801d11a6306403b847b19a1030e061814f01b933be4a6865f129d2b2e4948acb1285122624486a4818b03144e14c978032325a672cbdd19ca15ce29e85730a8d33b61d183a507f5306625584628763026c1d847e38fc605a2493c471124d2a0e4bd834b12a11fb616c87ed18322a0a674c783182533962e98a5c95ff12bc57f439197120e4404a48a588ba22923b1c7630edd22ce22e88b299c721ec47a89bd12ee2c344b14cdf82f2060c090440188021cec39f867106a225ea66ec32503c20be2332c4570cc933661d183a50fd1333e16583ca9993212427643e1891214f20a9c45d07c2054c4f64cc58ee61af43b343e190f20f8265ec3511a260cfc32e8c9099631b244404c9986f61db264bc01b003a2082645cd1312ed090612087be990b26544cb866718fb344c4b84c73834e1782628c4e30e79309e22f8c72982f169c3b34be381e2010a5e2c50713252e1e4a58507121d0cde4db8507124907fe0ff83369227244c5268924970302e40674b13852a1bf20bdc18702f51e4600e8790960f0d2c1dc428595ba0a1257ac5550cf61cea56ec67d18a1297e04b846293bb0f8400d86c11711170e67585c28563092c1584985814a029c1df428d80322c1a142cc1d176d086660b89ff050a0a3410c492788ea17f22afc55f091523ee1b28d170e7d02b613680ac835712541ed417582ea05340d548cb83ae2c5a202ca8d080a27f245bc413008d226648b85091305214664b830c8f372c2c4b84785938a26c45e286e082a7054c2a343118126226404a8315062118260b886088e8b0d5c16c833e8c13059c0854563990a2752242cb3b0a8110162a4844b0a790fee00c8b1287c7157c2b143e188ba1afc32941ef88b2007204fc079119501ae0f7809f090a0f843cd806b00420f8c30443e187c20fec03543e18c4a07bc04f848513ba101401083e10c13151c0a98607145a04d229cc4f70a2e2bd2275cb87184d10ee4c984c513050a860a387ba84a32bf441e422f8cce25da0fdc04704a107be0f7862f03f607bc04f84850c4610320fdc71503df07bc2d3806b045e07ec1f083e90c121e142c08061124e2e0c3a986a719250a5e150829d0c3d07ee04f848503f61884315840c83f713ac04f41ef80d6027c29c81ef045d027e03583e307c2027c14b853f0876188c31781fb116d10ee1f08be2852f01ac1f1809f045e1c54311862f013222dc2a2422f8b4a16a400e409f813e01ac1f1853c83f7297c516409f80d60f8c04f8c730e36182438e85a707d200ec2a288b70c56164c31988570f0905464c185031325027e2d3806b07c61514639803b0b0207ec1f48609013e0544349885310a208bc0308784845f1cf43ab8b2316b22b720a8c0211702053403a815107c208bc31d8745191508be2c98799045d027e1f481fb00d60f8c01d8c730a8a00840a88b81029a182404f807507c218b42c9879d18fa0274363843b052d027e2c08c99013e18b44c289d3138e23ec4df498590a201844c2831518fd32663cb859507a20b2400e4c8b8f320f4414d8a239446187a644c94703ae24ba14bc6fd052e187a642c969071225f263ec01d05a6128c25886fc98e700ec52481ef0039291636487811489318e4b2838912f1310e25684b10c3d2996532893c987f273c35489d6984325dc333897897e7083c185406b80d6188c317871508112f6e271873e97231cfc39d8b230cc229344bd406b8c1201aa188c08f11020c423a2c5930e892c7e027895094bf061452f4af182fa13fa52fc17d0a7d08be04f822f07a1292622e8cec9477010c0228a48816302c456881b2945f0cfc4f0c16b02590cce02a8333046521f61a283410512091a21ac12f00f50e4600c8131086a01ea1c7c341068a0df41c78391048a219c45389e08adb23a4437899912ba25c421e856c8c1730540ed44e992f60df44b3443d92ba0df44b8406b80d61c6c0358a5f0c1507be32982a10cb103164f4896280d701ac06281ee886b1b44124c2490ca90dde0998092818b18cc5b580c5181a101c539865315e201dc3678181147507be035887d0c7610f421a80c516d613dc50685a9110231b432a861f0492040a062cb6b145e102c1bb80790cb200ec5cf8aee80d707ec0f780c5163e2e440f7806b0c6606041f4840710a201dc5c085810b4a13a44fa89848c17102c20483770c1601dc21e8bda97231d145394b1f83de169c58f495f8daa081c30f41ef89d628ba062c87d0c7610d421e8bf300d630840c08723141a257c30380c500ea010c0f78b91171d30863a2863a97e7102c1bb807717b52c7e3b78b1f0a792fc62c984f697d31e8c4a54bdd8b2614f258fc4ab163d2f6e2a2860709f52ed60d185e4971b0d5c1a24b89973e19525bfc53d152615125bdc37d12d5238e16c88e2967f0e4c4ae4a938302212243eca930b2621f250cc6c70592150a4c2c985167e2d2243eca93143207ec3158c0d080e102403b8af10c0e0604316887d13ea1c8c63f487d8626))))) (q (q (q (ReplayFast.packedGroup 6 0x3d465244058b4e06bc13788a5168233cc3a388e684df169c0d788a5087609bc21e85a701ba26744cb840513f110ee0c1817f08aa2872137c1af166e169c67b876b0d4e229406e899904de15cc50e841b0e3210ea137c421145a05f413748a5803234d2376c45d140222943768ac98206186253ac12d1a2929ce0e482109417264c4b889471852245a332cb410d960ea4055457f8cca15fa4fec061154d094600e82508af326342bc89c0880b03744ce89970b4e06bc53a83a50ede10143908994880b1a9c20249f993c2266433087a3128d278636187810ecd10f63b7876b0d861e7a195c43d0655107e104841e8e5f0064151443b932e10ec191899485471e4400e801b1066325c41e8579004906be2d380dd035e1fbc36a829f13f22c643b382a30c8e1c9c32d86230e6633ec23e86a509f2150403a8606854706bc2d380990daa1fbc15189fd0ece02742b9872f09f1242e68989ce8fc70084505478581ba266a368c0dd133a25c44ae835185be0d44623432b80c221bc474899d132e25c44ae835105be23ec39e866d0cde0d043f182fe835f03742d381af06561b2459b82a306f6304c509882f13c118fe4db89b112ea26bc3338d128657169c3c281af8b4e2c0c0d786d10fde1d9c14f890a835f026404e85a701ba1fbc36a8beb06f60e9c15189fd0ae6237c50e84f9081e106c2808523133204944cb897112ba260c21d82df0a1a0d1c2188947009206bc195892f16fa18fc56a4a0b88261baa4f0c99d12e225741a882df197a27820edc7d503b50d361a689f093fb008430f83e511a50de63118d3084a3006400d825084f718c46614157879a0f4c140827b02ae0de24f0c997132a2acc4ce496f974624ba489c5e7175121263198d46907f10ec4cc482391c60bfc4b58a911281191e04c809d13f62d02308c10b11a1115622a85468ad31b0c5054485927a19c449c4435886a12122b2c09b08ba234a272c72317fd115625383e511bd03766a480dc87230cb45ba413580ee1154049813486c327242f389c0866327841a2426b8a3e208a0bcc4b51591037606e8cf309ca1e0460c877f0b4e33145a0836106f61b2c38a83910a9215a459d856510f2135432a883f0e4e09ac69380ab0df61c8c1d481790c5a0cc44b7891317b626dc4bf8c2912a90e4660c8b4106c21b2c29e85411916115c0bf86ef072202aa272c71f01ba169c5a0836114e632fc2ae8afb144a142c0c18cc881bb1c7c2d380dd0d862cdc2728099197618b459144e581ba1b0c3088565182e1e0427281ef8b4e027421183b1193a07ba272cb370122169c272861e8c23037438d86c3182e1e0459b837b0b4e1504092872300e61d946a64567954a25aa1d5c9c112aa30bc49e40dd8c8e159c1d5885301ba152430844e5884215cc27284f88c8f037435383ab0b4e14f4225871b0c8d03761d580dd1092108c30b48498b4e32ec4fd8b368757169c57d8ae7084610842b940dd81ba15242b388530756184635389fc8757159c38a85a70f0a2cdc60b879f074a02ac21184e509ed037638a863b0b4e14f42a08c0d1a9e0eac369861115e203721d5c5a70a822cdc1d5817f0742212405584ed0846144406c84fe997f32fc365876716821c5459d8567114a1e143cf83a5015532fe5a086cb13da15046a7817f015532ee04d8d42991714f4631854102fe27ea591c09b02fe0ea446f854700460f9465f49fd8e76273c4db8abf13191e1636a87ef0ece0e8c3cf425590a609544818b2313fa322a12ac9cf139209544e043ab8a8214f43b7817f0756082465d80aa8c8f214c3c286470bce26f44c38abf135d353e38a86d50fde1d9c1d1871b0f3d3536286897e956b067c55a4d4b938e26fc33389d29a93169c58745738ae6118c46f80770c0d351e103861c9a8b065c1dd4d438ede05fc46f854707ca185a4c7c0990ede05fc46f854700460f944c743b18da60ec20f7c8d303de34ec52f4c13874e1dba2d5c5ab14d916b63be85ad1825330e3678cc291671b344594d418f122cc269fc6cf0cb52986530801a9a7b12b425886169a6734cc4cc4bb99772270a69dc4ab094e2b124fdcd31012227ec30c46d7854e1b5a69cc6a904a934de02280470c3534d600e801b1a4d34ce35489969a63186c3a4861698c712ac2538616895f1864257861a845f2e5c6318389045d34be67583ba9a5b01dc03a86a49a5721fc45e88f913e534a643d88b911ea27ca693c047008613fa163c2c7040a08ea692c667129d348e07e88809a431cf468dc9970cce265268bc447088a11fc26c4d0f954a251a46fc54711be150228ac97b0a2a25da677ccef12a13436243840c9a17034c07680c69a130e1415783be9a0f131444486e499ff06442e24cfb813e1222590c6ff16421be241dc3a3107529d600c801d14e920ce00c801d003620ca53ac01b113909a657182ef03a209a2267c4cf14e9326e0308c9a828b1cac0a240d5874e03525fbc50917ed33462da8cd0947f018451f4cf38d96305c42e8a6f0ece16c4048861f01560a7c32d872708fa29c21a1cbab06852eee3598bba878727641e1438f85be0e3a0d7c849035d326e2848c9a828b0e240a24ce980c21c3a599c9d91665311638e8c4480af1d3c02b48a193b2228229cc4210a71035636a80d499a3018400645718b5e15c201cc2e7007130662d581528623) (q (ReplayFast.packedGroup 6 0x196a0d9c75305221d5a06fc32d149d02ae1d48018811f2e7468b4047833214142e3401d8b0a2b4200dcb471329006606f8c970036007400c80250e322132012c01d038206cc00c801b008e02ac012809f011e1d0c4408251051a230a06fc1c10366006c00c801d0156027c44085f303a6037c146ca331139074e0e9828d0036007400c8047011e07040d9874306f202ac01285f107fd02ae0e081b30d8602aa0e0c1c106210ec633783670e790c461e283fb03a60a34030801d003600641d8837b00ae0e4c5ef831110e90ec61e283b107f507061e283fb00c2070458541d38036007400c8047011e10440e98c96882302c40d9809f11de220400d801d0032227421d87e9088a2d0c208444588761fa405881b30032006c00e8047011e199c3a1837888870744161870e8877006c00e801917e91046519879087ff1c745ef40b180e20ffc1e283fb0e9e018405843ff8b022292038c07103660ffc52d81c113d10ffe1e283fb00e206cc00e801b003228ec1bd83b083831a9c055419b9822066c2e040719102023c51a80710f22006c00e8019008e0ffc01281c1113a290441984c5013e006c00e80190f220f8444e88a50b0216fc4618cf887ff0b442b487810c5a1b0c59041c18036007400c80471102212c44e4071878a0fec030801d003600640e08071114a16043a941c1803a006c00c81c11a4d0f1e168863916690f161e3873107890f8628083c7803618da1e2c01b003a0064023808f0c350ec6030801d003600643ab85811a4d0ebe5b48b2900c228f45d28c9b0f8d0d362898a5681e32c841a68bec808703d40788a6100850e4627a81851a610d8e27b8d3d1a62061427d42a5854a186a1a8c817187a03d46164305860a0dec54f834b05b2073419f82ef047e03240e584e6869f23b404f8908869b135403c82d2865708ec04f81fe85d3090c19f426f869e0d3212acb9712d508ee5c289d683ff268c4d58667134907ee2758a3083df16742ed41e78ce60d8a0d7c85713a9047e42c899c81db17bc38740518a36014206fc84d104200944618af280a3037c1968051023e0e44069819f035e079c07684fd082607ea0f3c1af01be1f6a0d7c05115da037c1c8819f00a20cb408f80d301da22dc06f84fa81db07840ff801a81bf146c19680510c6606bc06f88810832111c2528a6881bf18cc196805101be146c0768183033e024c50f841501ae111c222847f0502333c03d41af840e0b1411d41658502079c03d4163962e074422685e7151a2acc49382e906d21c3c3df82c318b9032e07880ca829f13e407a88a48267279c4e840dd82ca058c17f409f813e053c04f8597026603742bd41358d12231c37c40dd8266037422e809f0b2e339206ec09f0266165c09a80dc82a704b443e413596820e9c33240dd813e1dfc3c1877501ba054c4e740dd8266027c3c1859716820dec365813501ba256465e8d1311c619c4390896281bb027c3c180dd12e20b7c09a809f0b2e2d041bd86cb197904ce09981ef0b5504ce09981af013e165c1fd81ef08762d8a0f7c133138e027c3bf87830eea0caa099c09f0b2e04cc0f78aff0ecd07be09981af013e165c5b1843b114905f6336866f0f7d04ce1a881af013e1dfc3c1826f04aa27144bc88f910fe027c2cb81ef114a2c3421d817d0266259450e83af032909561a881af04de027c3c1877f0e6e165c0f788a5087605f40998b3714ba287435385d3032a2f741d7844b02a6198439e82550e42138a1bcc01d0032006c41e4351835e027c2cb813516c61d9c21d8aff114904d604f8775026906be04f8597035e1b543b341af813e1dfc3c18775035e271c195c9d3139a25f43308d1284df027c2cb854108aa174c27b41af813e165c5e1809f0eea1e0c0d7415389d2054a0d7c0dd0a4a0caa0a9c09f0b2e25ec1a88966826b03744ce40c1848a0cfa04fc0c10e2603042d380dd026a1b2c3b3877d168223fc0a981af04de2f2c46b854109f2027c3998618813f027c67d82a382061952137c66508ba2dac1f088b2826b030438980c10b4e04d413786c302a6146435385ad0a2a18fc429890b10a6344c2bc89c884df1dbc1d4809b131e350a09ac0c1035e09bc09a877d0ec207bc0554135835e169c536801d0036006446f88d3003204d4231426f818206bc2d3876b0ede1de435386d30e5e006400e801b0c5e34da0a9c0c10b4e1dc458c876b0d9610ec0a980c10b4e2c6436586a70ee229b458181af0032023c1bc8a090545054e06085a716321b2c3b8876b08761042060c0c10f0900ce5a680328183169c13783ff15fe2cdc06087630742054c0f7c09b084607bc2298af68183169c1378aff07fe03740608a4b13da1594098857e8183169c2218a1d01c20ffc060826f15fe1d9c1d88781166e0dec06e8721128e1fb45f8896a8183169c1378aff0ece0ec43c083ff01ba030422e89ed013e122432940c184de169c57f876707621e042218af708b2114c27b8a1d01c22cdc1e283c706f603741ff809b0e8e146c37580d90182007c2a08549013e208c17c8a9b03d5208e030882291cf26744cc8af313291d1e27b8a1d01ba148c078861f14be185c101863a8887108c13743ff84de0ffc21186d3143a110c2d3826f0b561ddc1d846d19a1e2572202cbc5122d09be13785a7035e22942028b410cca0dec1d286d0887b) (ReplayFast.packedGroup 6 0x1e5c0c2859b0d49060e543865d0f2e060c3628cf483071cdc12a8a870cba060c352c3ff004a0b2437c418381c22a1c39b81831442221411d469d8842108c07e8a61012503b617080ec8d2b0c84678468d89f613dc07a81d28087108421180428ccb19944d744b388a626ec33e8d2a88a719bc3338d2887c71e5c26684b30b2a11ac22983e28abf1e5c2af846b07c701ec1f181ca8ccb199c4d845218a421792330c9890cce261a1cec39d073e006232ccd251299194648f86671239193e3cb8281079e0f340d382cf00f51936138876c8c7f16bc510463985be27f231bc7810d861bdc25189e08c5f166c2e9461b972220bc4f745d38a162baa1c5c38b13fd0c2e3c4830a833b33ac0ce45cb85ae32e21b4c2d706d22d4c39f45ad8d7614a409a81028b57018463a45a78b1e0e343ab40df83521e5c06f431794d2106c18b89e28b430824547831b0f1116661c3818d077d165e2c58cfe8aff13144448d070dce1ac43e381e68af3127414387c680e30b442698639078e1c0434286950d3a21b443881cb034e12c40bd83d1054e01c22bac67506ba076441645698d620e2c3aa45658b1633ac2e045198ffa07e2114cc370bfe17f40e882288a2b05b40b9891085d30b7c3d487a50f961204174450589ae12842cd84f689fb26dc26289ce89e71cb402b41fb85f607ea126c2fb0499139e04f899e89ab140c54040fb8d96194a049c0fb0125034e0698092816702cc04944af927a2c544c6430380c20c0a1fbc3f7128112ae1bd83ce815f330c05741318262024a057c0190d9a02ba244c71d12a107b607081ec890f04a44f944838a9a2a2a23ec715133111864e8845b882a2c7a22ac3d7073e186c0e9830918b510564cc80610e2a2732202c1970b890fde4a1838912ad0fb621086168407080c50843758aea21a21b7cb3f133d031e063809286db31044a643638ed2061c3b34317896203fa182c1a90f2e0f5216ac9370cce24d2027c061009d0a962bb836f1531041e164810685330a9430b4297824e0d02138c5a104e109ee1e783d505320b52138c5a3003108ce316820904660c4c30c80fd07fd08ce119827104f20c6c4c08957041218b4257830513f509e6104862d1a8109c6104862d062e1e241ba42338c5a0824210861a81a3042c08680b501a108c635f86c1003108ae2f581f884531e941f689f0844f19542558658844b1b345b942238caa196c23e8460844316c400c4047898a011a0f4c58b1899072e3cb8c72832b10541fb843e82ff108427b859b01ff13ec1c884f6803f00840bf81950a0213ec27b8581030a164c2cd859d003e006407f81d3192618ac35386cf0dae2fcc18a81cb13aa1d644be41cb84ba267a010c4051335007e0bf81e90c6614040ca84fb01f613dc0c281cb0042007c2c08223052e08846368654844700641088c42844327d45c1899e83d314040ca8362839718ac0e940218a02065427d84f7030a05fc0e5805303a61894010848716710086010818508161c74220869f094631b461a41e184f207aa0e9cd3d1a61072e00f871d03961c8434f41cb8a02065427d84f7030a31b430b861f0c66081c0098914832b106c0bfc8991335032e23e8a7108a902562c2898a80ef276443d40458e3a01dc3468723064a025406980450196024c10181e1039609c4328864f0c3212245bf8423173e05fc28b811f11cd05fe07a819f09f204840c382310465032e2108045812a034c39180510e3a01dc3468d0d01961b3430f820308b60112065c71d064a032c30b861f0c62081c11282270906006466f819f074a0f5428b87988197025439180510e3a01dc3468d0d0c9a193c06982f707ce024c10181ca812b0c9417c8095033e032c11181198d9a1b3c00c40cb812a067c0d483250e3a01dc0b2847d1622108c66e8325003207a436782c5040e09ec1e68799013e04dc0ca80cb018d0256192871d00ee059423e82f90d1a2c4439180511a1a025411582210452186c08c84f3024502561928cdd079602540bf81e90d9a074a111c6170446187a0f4cadb1a7e00620bfc17f1a15025666e809480ef01dc03a836d01ae07a43524233879604541194483840e089455a801888ff13fc65984f888b31aa44e640978c5a0b4411a409588b2024e0498097012a006222cc19507cd1156326861685470a8c32e868513ae1e8c640895685471aec31684550dee0a8c3298c3d14c5115631686bb08aa1a1432a852908b201e408144598c5a115434286bb0caa194c2948c6308b20a8c03d82cd0df630f4641445980ea040a22ac9d705461e7422a865d0c5a26e435d81c70a52185c1018b43135a1bb44dc8b43135a00640ca8a950b95115631682d1088a0a8c35d86fb0c2e128461e84d4888b1aec03c86870df611dc22242a393aa0a8c03084110c5a1e5c29481f103f625b2222c4450cad0a8e35d862d0c32104422a82d1059a1aec22c868505451166155896d13022e6c4eb44558c5a1aec37c84830dfe13340e3801908b21a2435d865b08aa300222cc62d0d761be43448ac888ab16645384445820614a221dcb510c3d1046104862d0a510ffe36386c500310fee20d895f10310f163c18b6686f316bc2d8841b10920062011c02300f2121c577431986322f32188c6c318790a463bf859d0ed90a3651c888484a30744005801505da051c5d941d395b6))) (q (q (ReplayFast.packedGroup 6 0x1b4008809f00d608ec0b781290b02031447c89bb031e0ffc012848d0112039c0c587310cc9063e06288f90e6e004c12a8a870022027c11d816f0db2057c1c9818a818b1cdc00982550022027c11d816f0212199c0c7815f037a12cc35980c4837b1cdc04f823b00c20e4c16f835b1811063e09485810e6e004c12a8a8700da004404f823b02de1974035810907fe0094246808901ce12cc60e866482531cdc00982550022027c4c5823a80230044543873700da04a400c818f047616c4510418f831e1cdc107418f80da04a400c815f0e6e07fc0088a870c5a0b543158661002609540848581144208ec2c2858d0cca1e5c0d1816f09660da42a986590e7e0d240a1814707a20f3c37a83270bc619442808a2682df0b7c2d541298e6e07fc0088a87025219940b785810b0a288411d416f8252199439b8a870c561984281848d002201840098255165205bc31f823a82df0424592823882532a1c362848d0e6e07fc008806d00c2004c12a81090f2e193411d812903661d5c1cd84b30aa61cfc09e853508960f22094ca87099a026c00985810a720f24233847b0dda176a073c4cd07c6129c2af40898e6e004c12a8a870cba163c59281ff0cca108c1f1401186f62a1c31682d50e6e01b4030801304aa1b6416f816f117a23e40088a3103ea02245c5823a811326ec33e837b02121cdc04f83a503fe00942468d2b06b60a5a008c9bb0cfa21fc1bd80610e6e0954084815f0766027c0ff812901120b7c1a0834714620bfc39c835b037a039c0b885350a660f74008416f8e6e095416f837b00c204240b7823b013e0e940ff8025091a063c09482ff06820d1c0b887390c8614d20c7c66711ea21ec45c866f05be01845f08a3103ea07cc22983eb06b60d020b7c2df06f601843a783b302be302452885ab06b6114a036c737150e0184009825502121b6413f806d06f60e8c11d8a5105be32e4259805906b630240c5409d80c229443ab81090b16063a036c27f150e18ac33087370c5a0b541da801302121974036823b043a160418381ff013a19942c5816e813b026404e8a1909a214e42b9846309f2174429e4307843a1cdc036823b04fe04242c6858f0966154c602421d8e6e01b411d820f8026262c12a406d950e1b1c31586610e6e197404f8a21148a07fc2c084b505221994281806c82df05bc0c7cc1d0965062e45e8b8a82df140c04080850b12123c12e83af0d6619f44dd41098cf619b44dd40f1895a129c29e40138e8e1cdc078801304761dbc17d80d50ae1004e00980f102de03f4189820905aa184c084840f0e8e1b0436b80fd062607c4543865d0e6e352c030818b0ca20c6402b865883171424025821d1a0610c20b7c10901e2004c211840f0d822a1c39b846900320c4c13f80e10d3a03dc314862d0ca2352c16a8509009601845fb8431021605bc237842b0315042607880130846103c3608a870e6e04242348019062609fc070869d01ee18a431686511a960b54284804b00c22fdc2188a510eae042c23786090317050425941098dae1cdc6a5806101e203f4189820905aa1d5c2c08a5102be1d3c0848a370e0231fa084cc2113de23ec39c84750e6503c600984230e8e2a1c39b837b07ae30840c58025075208ec078862d0c260b5408482ad0c361ce41dc40f180260f5c39b8423031600941d481870e8e1b042128a87031e082410780f10dae1e72107c0fd0e01063e3a386188317004c1eb837b0e8e1cdc13f820f074e08ec30c8109950e1cdc08486291a950426610874700c223ec30d8a510e7211d469784b280271d1c0848665002613fc649859b0b3e0092009c7470212199456280fd0c3e324c009850f1a35042639b810902b31b5c6a5410982121cdc54387470316056411d809f03fe15344f7418b8c5a082430e41598d82140c030810918421d1c39b82d502b213fc64985810e5e2ca40d98b690eae07fc1c6854d182212ca0acc0e101ee2f9c32841098e8e2b143608a870e6e056407080fd01ee024c32883ed1002187c649862905aa07c41838309004a352c025848d00c2142410e810902160aac0c5814107a60f2c3cb87810692199411d873f031e11d42dd8239836612ca0acc747150e197439b84ff09f6173c332815906f60e741d084a30b4a08ec0ff8a3f1a9618a43c986f682b31974543874709fe13ec2e786650a02160439b8c930e5e07fc11c80190b6208ec0af8a370cb21b0439b8ce714aa056418682d50ca207c418f8d4b00c22c5412e81d71652326c4dd81b30ec108e632e8a870e8e13fc27d85cf0cca1cdc649872f03fe153451b86590a021604360848d0b5e08ec673830d06260b5418f831d03e2352c328806100962c540eb8b29137606cc11c876197b2114a2e7c59f0b36173c50c80188e8f2a1c1ff80fd0ec219942cf84ff0e6e2a1c361823b0dae352c1ff80fd0d4e1d1a3b0c737150e1b0c11d86d71a960ffc07e86a7167a07fc51687478c2a2aac4ff46c18d821982399c3b9055a12ca360ca870c56106c561873301fa1b02399ca0d1a351cc6333867b117a23e443f82848e5f16a42d280188daf1c5468d41858f2e0ffc67a86a483072a1c32e86d7030a1c0434e81828e0313e4376c50b1a351bae1d28a208daf1974543818509fe060c07e8ac30d830ffc1f68092830b1e5c2cd859f0d49060e543865d0306) (ReplayFast.packedGroup 6 0xb643d1873f0c6a286c00884751742154c45a88770d7a1efc0c781df12e9063e030835705b2063c54f41df80c221dc45a8cdb12c22b8c0c7c8bf088503c61ab87a30ce226cc50d89a68143099460a822e80eb1c5403a899f01421cdc3db80f08143063c03ac71500ea0d5c3d1865d18d217cc0508d2113321aec3c9862914f101d603a897081e3047c548407593ca0e0c32e8745047e01d407885f317260042078c0750db22a2c1c18765027e279423a82d904b600ec50b87c3106a19fc31e81de81332a2c1c18765027e279423a82d9001a1c3c2da852d0ab101d654583830eca04fc4f284750e8a0b6412d803b06ae0bbc01587c30fea1c544cc89e7163a06dc0ee838305ce084c446845a8077029c052835700760f04470403b80ba016403f808100b601f46058d2905b223a43d1867111fa0d5c39f85490022197445788d5048223c42a688ed069e292401d80b104621c9c32a823f053a0cfc52c839311b900ee1ab803b08ae026439784350a8201d40928607165e03c446e42418f2e1aec11c423b977e08c441d806a847318b467e422f8bee32a20d7cc7b035d088625e85830b7d08761aa887c839f1c744ab4133933e1c8c0e789d713a219c409942158a36189418b420f8ad6083c4eb8d131301083e2b589d1133e275c3388c7683ff12f43558322837b0abc141837f0d5a090c14940f186360584186872f073a03c427f41338f46255a00bc715037a005c0998713065e0ca423e821509ce2644388899d125e265c0ff820e837b08543db8c7a826706f438a80170d4e08544cf877d0e6a185c2778a42802f1c4c38b81330f6e1c4404f8715023e214c4a3899d002e25c2099c2150e221c4c09988ea83f70de458741df8e2600420dec711037a063c31181bd013e2ee40fd8c3f0c62077a0fdc1bd013e08720dec623037a27144e489bb043a1edc0fd421d9396085638a8d32837b301c0de87b70c46214c10a87151325085638a849a841f26bc2f8894a83ff153457e41bd8c4618c45dc81bd03bf1aa449c88cb03bd06f63118631127e2ee44e885f1037907ee4d2886b136107d64b9854d12fd077e38b8950837b1c5c4f5418f8e2a139a0adc36718be1f3a086c5a70f8e14ec57c40cf819e002c3bd40738b06152c25b85be80c723ac4a980611286236442f889f021a018c4aa80730f2a255a039c941128623ac4a9806312aa0184448857d01c228cc4a34063921e25044a18929037a2544031807312960df45d7407380e62f5a031c94311d6254c0de895112520434030890f1282236444f895707ee063c0ad81f50d4e1ac4357894b0eae169c2c0808b0fea07ec4a2804b14f6018c56681df03e217cc40741fb88360d3464a861e837b043447589531282250c49481bd12ae063c4a080610d4e07fc4a6894312ae056c1fb86d911b2217c44f8a510b4e07ec14787cb17160b0c47189fc83ff20bc0f881fa83eb29dc4a141bd80c2243c46c885f113e176458186c30ee6252c5378a470b0216c46798091129e20bc54e894d03e62b3c31c854b0a9e0b0c120410d91d6254c49489411286252404f8957031e1a9c1fb8061121e236444f81bd03ea252c5c38baf12a230f4086894483eb297407088e305fd043602581991896042c08683bb17fa0ab407180e5028e1f0435c41bd925223ac4a989431292027c4ab8941031e1a9c1fb890f11b2227c28081bd0c7a07d44a2804b03fe083c0cc8c4b02162ff415680e51511083e4a48953013e255c030894111b2227c4718c6716b632dc41841ff9286252404f895700c2236444f82b7175e1abc35885990b22319a0facc3d0a2625445d7894a837b14044a98949013e255c030892911b2217c44f894f0d6a1acc0de894500961d5c03186090a761ed42c8881d033216e408683bb097e0a820dec09f12a601842898c7e831f1d3c1fb89fe8267275c4c081331385062e4e78cc11391060e2a987be82e30a9c4ad416f87e60d8c2324159874e0ea4094c6d300310426479864c81cf0e745e640c5871a2d5a04ec59f0d1d02261c68d2e807b16bc11040258f2e0b442698aba8027154c5af40118e6e056400880250e6e00f411d801304aa308433280610afa331c68d406b84e21d9a01ec0111842004c11788fb0022004c11780610212294401e807d00fe12ca01ec011002608bc610806b16ca00f2035c011002608bc610873704aa017c0308a51021201ac2598171154a19643918d1a80d70044009822f13fe1a9c610873704aa017c2c08a8704fe1ad404480250cca01ac4cb85d307c100f639b801304aa05bc39b801304aa0044610805f0b0201841178a51004a19942de8109150e1b642598ceb02e232e41df830305c60b8401e8c8d0cc100f601e80610f7627c43e287a1104a07e4264821508620f6421940258e6e00442da89ef004a1534195406b8a021424328859f109d004639b801304aa004454386c3092608ea008c01100d6060c332406d8b461baa035c06b00222a1c32e8737013a01b411d809f0f021bac0ff86f70b02153425a85be80db16d4012406b80222a1c32e873700da01ac11d409d950e140c044cc3d0cc101b63c086370d4901ae39b801304aa19745438011030a1994035809503fd01ae32e8a870022061439b809f0476009639b801304aa0b7c1c986650b560272008c7370026095454386d90cba)) (q (ReplayFast.packedGroup 6 0x2cbc1c98745036e095c1178741024a1efc62e87f30f5214b40ee85e90e1d04961ab82d9007601d4503809b00ae07044918b5503fa266c4318969165e0e4c3a281b704ae08bc3a081250aa226a42c98a24845f24ec16888c50f2e073432e8cfd004a015411b874902be08bc33d8c54845f00b43d987bf01421f9c3d4870f09be04b20e0c5b506ae1cfc0ddc1610272060e03082d90076281c01683570e7e1e8c23a80a10e1e09943e188050b6a3174042852d001222b40dd887c82c3281c3d1826506ae1cfc23a8061005a063c01d88af09e61d9409c892d0382058202bc5b5140e00b40c7803b06ae0b6411780610f461cfc23a826500ae22bc2798139181224b202bc0570c5a2432042ca070f4609941ab873f08ea00b401d815b0305015e50387a304ca0d5c39f847500c200b401d82d916aa015c62e87bf010a056a117c075140e049e093862d1275049e0eb8621137d026e3cb84cd045e16d41208075118a123404d8a07005a063c01d83570f461cfc32e847504ca08ec4d48553176e049c4e3892d0462075c37e82d1127509062468a07005a063c01d835700c21e8c39f847504ca08ec02b8897123204242a9892d0f7e075c0ad4057940e1e8c13283570e7e11d4030802d00ea00ec16c8b5518ba30c402b8bb70c5a226a11dc65d0c422dac008422f899a1e5c2da8a07039a08ec3d1865d16da1bdc16886bf096200441178a070f4609941ab873f08ea0184016803b05b2245c49784f316aa316462e423b80ea266c03a84cd01361e5c50381cd0b3608bc4df88af12760b441ff86fe845f13343cb822f16da183c16784030ade072c03d422f8d321a5c2b781ca806306a40188304838314b462e415785a20e741e98157034600940e08055058d00c62668b6d0dfe2dbc01886e882c31e8c03a82d90e1e015c320874481631ecc3f38549024a14b409689a902be309c25489dd0162024c0b0418f86ae2c740c780750f4619c4120823b06ae01b436c8b4f05ca1cfc3d184750076154c01687c3100a095429687f5031e19c416c870f045e00e463b423b831e0d5c03a806d0e7e1e8c338847505ca00ec1738241140e00b411d821318fe04e412dc5b518b908ee50380750f4619c41ab873f031e09041728b4f047509060308c54831f01d44cd818f00da1b643d1867105ca0d5c5a7873f00c2281c4cf8039047708ec09f8b8d04aa06dc66b8802847700b43d1867106ae1cfc23a82e5169e00ec16c87b30f8602843f387f5100a1c3c0ee8255017e06dc517418f86ae01d403686d90e7e1e8c23a82e50076154c4cd899f10de22b43df806100722c740adc3570e7e154c3d1847500760b640ef824080db00ec1ab82d905ce01b40ad87a30e7e11d411d8061142e281c177813904ca1ecc3e187e70fea20140c7897113322d3c12a80b704b604b4296870f045e084c126856c84b7021c1c0824390b61d120c7c2d901e201b40ad823b142e0d5c39f813900761e8c23a8a0704ca019c41b87bf00c216d462e8243118225ec084818f0cfd090e1ab873f027200ec16c8a170f4611d450382650f8620145a7824304ab0d5c16c8341171a0a2442d42438f4603c411d8a0704ca0d5c39f813905b2285c23a803b0b6a3174030852d0e1e0d5c0ad823b0f46281c132873f02720b6450b847500761ecc3ec87c3100a0bbc5a780cf0fea08bc33889f10ff20ff458682b7111a0f041bf810517910906050870e847701b403a899b0f4627343388c5482b703c403a815b0f060cec03586d319d907be3c186cb00d5056e078878303de09c42bd835700da056c11d41ef86ae01b40ad81ef0477240c38f899683df0e8c078878310b9056e04f806d06ae2d3c4d388c111060184503810980760d5c3d1873f0aa607bc0be406d813e00ec1ab82d90f461cfc32e810900da056c0308a17140e04e40be823b115a07bc4c841bb8f4618f40dd41ef88ea00ec1ab82d90482077c387415b8f461974084806d0c7a004403a871f133504263d180750212266c0ad81bb8e3e00420adcccd01e1042612181ef06ae1cfc3d1847501e21dfc36c803b05b2018454f870f142e0bbc09c815b117e06ec3df892d0c7a17b43208011067e0d141bd837d016e1ea445186c30c420422121c1ef06ae1cfc3d184750cba03c43bf809f00ea00ec16c897d10ce229c4b980610e1e1b0c12089790caa08fc1218c99067d090e16c80f10efe1e8c0f7807512fa0184361870f04e2090c3b442418bde19bc12042438cba0dec3a287270c8225e20f7c3570e7e1524078877f013e0b64121897112e614b41a0859d0a1628cc1bd81ef0bbe0a4426681771961090e1ab873f0f4611d407885b500760b6411d8a9f142e04e41328c5d0f7e22b40ef423b81e206163bf859d0a1628cc44a84f682af0f34331815680d701ac3b4406d81e2090c11d89bb115e24dc316806d030908ee078877f047501ae1d1806a848703c43bf871f0476265a093c075110e231401d87450eca090c093848681e303c404f83570e6e1cfc08f871f119d09065f086410481077e29682c3036e2e32078c09f00760d5c39b82d901e2077c43989a1115e2d843d1873f0c6a2acc23a89f10f861efc40488050fae09543c081f505de10bc0674255813e03c42f987a300221af432e876906f632443a2424187d60d120efc09f01e217cc03a803b06ae) (ReplayFast.packedGroup 6 0xc9c396810f0826105c21c810b0242048c07a80d7003201ec16081e507960f5413e83a30dde1e62087c71d0e46146c02884f7064e1604087803d07460f3c1e581250ebe0b04511410f80c2043c092837b0eae267a092c3cf0de60f2a087c0610e5a04cc3cc84ab0ead033e28d8351019e278a085c0d317c6047205dc059014a018416f89e913160e4c44285ab197212745d3808b017a02ec402870f165e0d1c12c86448213044c27d40f9821e13ea067c5810e3a1c1c04f898b026502fe05281b31652066a05cc33f068e04f40b440b187aa09dc13d40a98b36167c00c40a783521482052c0a5057a001c46440a5913e1c8c45640a38bba043c276409b8836144c22340998b3a3232043c6330836146c34640858ed21d9c393803c810312d4218407f8e222f9203ecb2109421bfa03ac07511d501c62c0837b1681017601e80f880b719c44d7405980b231ac480405980b623f402c81f1010e2374030805d153a238202ec05903e2021c46e8061011a28c4484837b0f02291a02dcbd50d4e016c030808711ba01640f8808d1211016e02c809911aa081c0f8808711ba0184529805910861dba02cc09911aa029c040807f00fa017402c80a900b623a4038862d0c4e23f4694871b010901c64748c4f11d21864058809911aa033c03888d1065a020403f807d00ba016402d86a701362f5469588fd162e073404b407191d201c44728509017223c404388dd00c2028c052850b0216038451980bf07262422067c8e1010e23741be8984817f28cc27c8c71121102e603888e50a062eac2c0807111ca028c05280a9086223a420784f70a2202fc27f40718132284446a4025804a01c434d886881631c6c48240878172238404380b111b102fe07086108173026446a831b16620e84484839d06f6018404c88d5014e02a410480b311fa2f543738ccb0d4e197421d88f881670c6c13c40b1869623da050c0110e75026e05380a90d4e1aec37288fc8133026404388d88133302c65540878e4623a2042c931120901b607e8c6c80af2d7415c403b98f60a8a006c1a30bae08c42a140098012154c2a887c280131cfc39d83650cf61f0a003c06d000e31e40368075000e2754109800d03060034109806d00ea001c4ea8061140e00b401d835705b226e450d87a30e7e099423a87b301421f9c38780570012002c0db833081070fa427640398a3a1792006c35702721cfa003c007007201841ab873f19a206ec006400786ae1cfc10981390072018400387a306ae1cfc23a8a0704ca00b401d82d90f6602843f3870f00ae0e5c1c188a7010a00240058a7480af0d5c39f8a070e8a1d940db852d001100e603a80070f460d5c39f8475140e0994016818f00760b644be83830e8a1d940db813f0f861ecc41a882b0072015c387852d0012084c04c405780ae01d40c789cd00da1e8c503873713ea0ffc4cd809b1276107c2088d4a80af063c503807500da001c3d183570e7e11d44be83830e8a099401d802d0eca04fc3e1883500721ecc3f387bf118a0b640af8057124607f4096899b0a4a077c5d0870f0a1602744fa4057940e01d4003897d007600b4462899b028a026c4b48695127500e613285f70c8219fa003c075031e001c4e688c50072281c016806d00760d5c3d1873f04ca11d409c80570e8a06dc041821303ae26fc496808713ea188422a8bce810f281c01687a306ae1cfc23a8265007601b4173810904b631fa041c7a306ae1cfc23a8a0704ca00b401d87bf00ea063c4e688c5039a01b416c893b014204940ad80090e1d015e01c800700ea0e4c4b4831d0726307a003c3570e7e04e43d183570e7e11d4503826500c200b401d82d90f661efc3e187e70fe6201402b800d042602843878007010a002400581b7067e0d141cb812c8013281c3d1826506ae1cfc23a803b005a1f0c40287bf0fe61ecc3f382d903ba2acc43e80bf025a021c0b58242800f001c0418009116a077450d8ab302a5015e2da8161030500e6503802d031e01d401d835705b2015c20a89cd1182248401c87a30e7e02145aa81fd04ca11d43d987bf0166317202bc35700ae02c4030800d042602e40678a1b116a0212067c3570e7e018400682130f4611d45038265005a00ec16c891913422d540fe87b30f7e02ce05987e70fe62acc09340b980ae02c429280b90be61c7c030800d04261e8c1ab873f08ea281c132802d00760b644c98917019e2d840fe817d0f661fcc3f3812783ba32d453a40cf86ae245c0fe80b28173015c3d180110c7a14940588061001a084c1ab873f08ea281c132802d00760b6417781390f661f0c05087d9100a1c3c06780b9016701843d183570e7e11d45038265005a063c01d82d916aa1ecc3e18c5d125a1f9c40281d110fa32d409640b180ea1cdc02b87a306ae1cfc23a8549140e099432e802d039a01b401d82d9174226d4292812716c2266c3e18805013624ec05082d1024a1c3c0ab8969063608f411a8055040231944df8d4b03a22acc613887d016602c20abca07005a1e8c1ab873f08ea099401d87b30fce01d41738b2f017e04b428a898a824b27d418d8209012d026e0eb8c5480af281c03a81c100ae075c62b405780ea070402b809b0e6e0b9c49d81250f2e0c6c0ab4125838201d4491835705b2266c0fe8b55118a015c04d85b5140e00b401d886312d2)))) (q (q (q (ReplayFast.packedGroup 6 0x1e3c012402388f2008a0b2c32502c90106142804086330cdc11b416f8eea05ba01dc07900750c3e29f8128840b151c09440f797a202a410280f706420c3a137cbe313ed01d603a826e862f01d423f401f80ea007a010c07500410c4e03a8562861301d4431430780ea27d2182c07506650bde03a870485d301d449d42e380ea25f216ac075138d0af603a8334853f01d44e6429d80ea1e6214bc0750f3909c603a8724846f01d44e9422380ea1e7a108c0750a4507d603a895283cb01d44df41e380ea18ea0e4c237065a015208fc0fd0eb5040e03a899a819725542a6894a813f138416b8ae303a20584405804d032e06640f2408593822e8c49e4079819603ec35e8655013e0214081829d039201e45388c010c5a047c1084187876a03c44e0893d17462552078c09f0252138c50d80f11295047e01e8ce10edd021614b8ccd023e02140f183b5013e04a40c381f509c62f6c50d88cf126622bc4a541f5813e0af20c3c9c1127a26745d1872312a9032e04f868919e61bbc0658a7d0a51047e14b82c312e2333404f897503ea25fc3918bda8123027c2bd818704e2024414f87431a7e0f941114085999a1af434182c3010a1dcc38f809f023e25c4526899c8223044442042c185aa0b020f4c58903d10b860c180d480eb1c4403a8c0684ab027c0944241832e095206ac2410a9614d2019c0d5006506b625884a50bb905de0bb81ac85bb31ec4ea413d828e079a075c35f155a07f4075400b80c2294416f80bb001604f2092c2dd02490b565f5803c804f009c05c42c18eee2fac1604225841208941ce8a8e858f106c17942c38f02278401e86c916010b063b583a514da006215eca4d0e46047a15bc509144d0a8e0308ad08347068c1ff42a185ae16aa0e5c79703421d340e5886c82530a8c4a4812905410abe3c7874d0bc2069c34841298e362642035c783078a2efc094806a855b098c493814485530e1c08e42a799a604520dac1b505c20bf2151c72313210a8600389aa85371aec37d40bf8aca02fa14bc773052d04fe594813e852f1a1435e8084852721bc0b04291870e03741dd42858a26106c3158ac302fe024c27d428385ae0bbc4328bf116ee03e405a87bc84eb0b5c13a427d80ca01cc60786730986152c37385bf0b8e0a1c2c381990572022c40641f3865a2dc20d8c31509a213341ce864e834310742bb4121811a07cc05d40f38caa241c37e40ab834203cc0904033806602ac3b740338da61b54019801881572b84055415386b6054a0aac155036109ee1f8860083a70a7453941398272146203ec2d10c5a01f430b414d961e106c2d481d28237046c0a680c684f31064265844684ef1abc08e42738732314a137c77717d629bc4228ced0ed509b661e8b0f141a18ac362839084d31a6c3a642658d9a196a12dc7f7023909663eb80f881570e9c05542578f5e0ffc479801881ab035401e425583220712121c50b136d005e00b8242817b02f4074425182960512121c459138d090629b853502c2153c07c423d86be351202cc113015d002602c8008821b016423640a5814a0164086423b814a01641744235814a01642bf422980b20294114422f80b202942bc421580b209ba0f3c05903cd081e02c825083d3029402c81e884030164052891a82c70164052816283d7016430541e5814a09a20efc0590f4d077602c8bfa838b029402c8888838301640528284837701640528590833f01641c7419b80b202945c5418f80b202942404183814a01641f5417d814a306a0b5c0a500b214ea0b4c059014a19e20b0c0a50585057e02c80a5108d056e02c80a51775055e0528c3682a701640528bb6828b016462e413f814a0d0a09ec0a500b22e9a09cc0a50f6104b605287a4824f029402c8bc6824b02943d44123814a1e8208ec0a500b2277a08ac0a500b21f2a089c059014a1f1a088c0a500b21ed2087c0a500b21f02045c0a500b2022a085c0590f65042602c87c280cf016403340f980b21efa067c05913e102be02c87ba811f18cc05740378a3600dc20d80510b3a13da028c7230e0e106c179899e806f1c8c38e80cf006e0d2408f873f133900de20d8327011e0be401b80790e461c7428d80510e5a03e427b84fb0222042408587210fa618ac13d87990ebe2e3c01e410987ea110423b83e6811f00dc03c8051011e08540f5408f838a2c9c17b80cf0a360c9c084808f102e13d4077861e8213067c07a811c811f310c2d94037819e146c087808f08362c9c01b819f0b6604245ce40378836146c27d8b270836033c087808f0e46146c028832701ea16cc5ce84a3022210fc17c8037064e0be413987290795023e28d8723064e048c2d7803d0b620e8c09281a500f60b041e6878109b2023c20984f5026e044c08a84490e42102a089c2f903ca031a047c51b09f6044c0474125807a0e8c2d7851b0e46014419383cf07961e0416084d900f6035c08e82f909ea10fc01bc721006e07aa091c51b0e46014419384f7087a1f8c27c841700321c8450983a308161364224811307960b0414d876e821f1c1c08781a500f6048c59381a500f60c9c01e82c107460f343af841b05820c9c28d806101f213ec13680e1055207c45544123833e033c38e851b064e0184396862b02661e6459385810b661d5c20b837b01f209cc1e640f981f20be2087c71d0a36) (ReplayFast.packedGroup 6 0x38416b83170e1e040405e402f910a002c0708101062d00b603f8719008e321a015c02f005600b4682885e800b001442f404780c2083c38d879b0e362654345816d002e083c0ba895d0d621abc353886f0e6e05240a88983107e011c2cb86750ce61b7411a8059080a171c3a8814b077905261168c3903e21c740b340478d621abc353886f098a140c0a48abd0b2e24bc15a827704121a543ff861f122e103c0cc804715d213541b4855b0ea2052c5bb41758e36005c107816d0d621abc43780610712073c0a88983107e165c08983630dba06d40ba41cf858e083a0bac6b10d5e13142818149157a165c15a827701161f543fe88a103f2086a0b6c0171865049e55783db1a71005e03f8017024e05d40b6418d85b20d2c64f8a9e82eb1c6c38c89950e3a251c4b8841112dd049e38c8127138626040b68017046624fc5d181ce824f1c640b680170e3605d438e897100c221bc4cb8995128e179c1c1879b0d661ad45d48a9f0a1a074409341758f161c7419a823b066e03045e8834f053205d427f82ab01fa0afa0b6c07f002e063438e86850c7a0c1c3c5871b0d761954275823f0e3216b4316816d138624fc4c08ba312ad05b64b888e30db20cfc1a38321061229441a5816d022216ac4a042458b56066a0c6c4eb060e005c38d899f0e32063438d895d0db225c4190830914a2169c122870b0b56066c2f38994848b265c35a82df022a1c3c1498531048906363c5871d066a0cdc060834f04760a640c684f684770dcc134418d89fe145c06c403f88c60c3a00bc03f002e01b40c6803f06260b741838755060e1a9c0c9871d05ed063601f801700da06344ac8981058e00fa0c6c03f002e08ec036c18d050601b211dc23b007e005c030896d0afa2a7407081f1069a30e4141c6cf015101b60c6806d0699063620d8c93031908ee01f8061191e2b4210ac2070915059e4978c8917f1005e38d803f02ce0b741718017191e1d620b3c167133d064e20d8849031b02a4646416780c2323c1b8403f807e01fa0a0cad905d103de26084750dcd00fe2b58c8707061c6468c81410e3601844c1899502ce257401f8ad102da143438e8946807f1ac43578277022a1ee450780f7098219cc1c083ef15aa17a401f87cc81ef21bc10a8bc1031a24bc07b891682cf26544c1886f0d5e0b7c1798cb9081e09dc005850915d208ea0a0c1410c7a064c0308a5116163444141811102ce0eec38e8a82850701845858287160e1222088c1110d6d050638d8141132d08ee10a818c82831c6c345810300c2267c354879a81830cdc19a8356816b0b641aa814105dd01ce1be834b00c202d4148828309c2137c03980c10475049616d812486ef0dfc449421d85b205840c18803043a03e20cfc4e1024e067a076c4c5033234241bb8368816b0d2c0308291050603b45f0807305de2a9405a823a86d30e142e280cf06d10e162a78c48870319cc55b4379928a1424487412b825604e21bbc4b90b0617120c9c38313a106361dc83bb031a064a132cd3b04c90dc65688bb10ea5071627284ec8327064c0e243698b0e0472154c38505510a0e11e828284df106c28986c70c56134c1f68849171e111c13780528687192c32486b3089d0916122834685371bc437783cc82e30cac32940df980211145de829a806318b416880df154200c41ff81710b3e33520a7c517029d09de358827686771b3419d414f8152053a0bcc75302f216fa021c68d008613e215cc2d110da1e341a141db8d620ae202bc25f03be015c61183ef101217ac0ed860486cf131455f86e70d622bcc2ab855503be097c39e436586620d5a1a1c37103e50cee1988652865f0cc419d8356835b177426b849f035a195a05fc5850a9a02fa185c20706ad04a609480c6860b2fcc691830c857f00641ff8c9283431e5c3a685770b9a17240d082cf09620e741e842ab899a0cec2f0429987ca16da0e4c2c3060d064614c8d3101fa0a1204bc2d10392025a0c0c585027d04de1a1832f003104a60c0813681eb0d5c549812880b3065c0c880588037006c4cc40f1895e249206dc0f11296036c4a8877f0d860f7a06dcadf061603d4078894b06ca253c58481cd0b3a036c56586a7057d036e078894b0b3a03d41858c8d128e28cc28584f706ce1a9c36a80db0c2a1b8c02e82ab06090d9e078894b0b3a0afe2f9830b0db2329c15f895486cb0c2c4a180f11296024421b895481eb17cc36c80f1129633bc338895501231b2c3ba83f301222172077c0e101ea0c0407787aa81e3251c18585b50e3603c44aa4363995e0d8a120c4c50a06135412084050322044c1b1c1e715790d7e28184c509aa149c2e34241898a17145ec824086170b0c035894b12a22b7c12a82c110d6255215fc4e312050836106830a80af015c15f400385b6000a09bc525026d04a62a2812886af14f4094434f8a8204a21a2c377025104c60988128825f04bc09443438b5204a219dc59502510cde2c98128866b158409443338aba04a2198c45d02510cbe2d281288657117c094420788ae04a2001c003040d0c6618c84f08453276411441c195ea07020a9c35902a505360a68bd280631e5c01843298a0a1372193cce303c90c261848b2a854b1e3c152432580c213ca0f5c02d03d50c861848b2c84f318ac13c431f8c661682046c72b01190a1618a8850804b)) (q (ReplayFast.packedGroup 6 0x244047400d800a011c0f281f5008e0a7c01282e90be20b52002c025125e2654014800500ea1a140f7878f004a311401083750aee0b3c00683d507a21c9c02080050aee0b3c1ba878f0d0a00341e8803103420e7c2e882310395008600282d903ae1a143c7802080831ca40a782bc806300143c781a10bc613341ce4029805200c44cf4029804a24bc4ca802905f6238c03a8005008206a40128097128d016638781d70bce01643008b1d05e20fbc1aa82591701025e0eb851706a20bc44428b791a3d01064cb802500a61b6403a8917012e134c315809a805301d40128005008206a401480ef125500a603a8005008206a4012802901de258a014c075000a01040d48025005203bc4b24029808201d42f3800503521e3c08781d70c0217fc4ae831d05b20a94014410f800a06a4012894101df0c7415280a719450106012892f132e245c4ca86d900ea010404bc02b128e01642f38005076a075c300898315460fbc07740758e3a043c03a8096824f1624359825c821f011c018809681df0424025880d1161025e0128c7e811f009417b407580ea0012012c0ef004a001416881c90c5a08b402a40258e3a1c64012403185860012012c71b004a03bc316800505a21e3401880870836133c434808f07fe1bfc42484cb0031023e50a817b062d00c601280ef0c5a001416082d100aa040c4c9899f011e2572012c71b01de00c400282d10c5a009402a810f05821e344cf886f128e26544cb891706de257416b85e7089a2a8c65b8885011a03840f88097039a18040ad85ff0eba1974014858106d6174427c4031800a0ae4196803080ab0c6c34a805514d5043e002878d0d761a1411c40ef8e36011c08140678a3a1122023c0470582001200dc1ff0cbe2b040e8844d0bce0b5c0308be113fa1384033801a81db141c0308be104fa27f42708161024603e44088385098a0fc2023c0470ad503a626282d700c22afc3738b5b03be076412f82ec815b0e7418240478e321a2c38e804680e3039c056822704ca0782023c71b132a011c38d80711326018465a8069195a04743fb89971a662cf409340e38672332a038c071008e0184002822518fd01c6023807112ce26cc38d808f9316162c01740718e3a1c6c4ae804700c231fc02380710202238c047809504260184034802784e632e408e81150fca1fec013408f92c232e4039c393001627a2038c071008e1c7442b4027811a221416f8393004d01c638d807100e62662038c0470e3601c407480e30b02080c61d808f01b22a5c195820481c701c403080e281d301844c9858501c7236c3a940718e3a01c206ec32b156101c6023871b11c608440308070805f262c4f483930b0200ba060c633029901c61b78c2b12b9011e38c871b133e1c6c4ca80470e3601c400282250e3a018445d40bd811a02f409c4071933201c438e8a2b005601844ae894704e60b5c2e5811502260304384816103a20054176813d0bfd03064cc80710e3a28ac4ae89470b960184139811d05ae00ac3068ce902ae02f644280e3017501c6002833501820cdc0388207191a135c43482ae808f15ac023871d129a26f44dd80bd000a0184665837b151e013a023c71b0d1616d438e804681ab01843548ccb14060cf44fe404780c2265c6998047064634e46658ac7092214bc0b98395037502f62b5871b0d1601ce030899706de332a038c335065d011e4cb8913128d00a632e85fb00431eb43a6401b825a006c2c380dd0b81006e3ee811d01d209d200bc1f103d9001638c871b0206005c019871d0036005c38d8737008e00144ae80db05ae0544010850100c200a2033c5270a5a14ac493800301a900a620d80ef09f5001603c800500c2036c12a874f0d9600a44c9897112ba26544cc8067032e153c11e80710b81019e26f84e10e1a1c2431e80ed0442019c2618c0f0b7e161c0394067805a02bc06780670246057c15488370006074407280bd036903b601684df0e12149c296852b124e035407c800303a22054076827a817b18f432e86810caa088411f811303ee070a039cb5b040100a6002897112ba265406d82d700f2266403082550e1e18342f48028808f1c6c023895d00361c6c0108151017a25c2023c71d0036005c06d82550e3621bc4cb899312e2257416b8072805b07641ae8ae2803701fc00b802d003500a61a5837d00522a7200dc01701221c7447180db0eea095438d886f132e25c44ae89950696011c26f859d07be176464686a7003626644c186e115c606f425d81d1033d011e38d80170122011a05ec061104e15f2023c061132e2a9c4ca402d82de05645eb402985be0ddc454812b0681005e38c8047005a00a417181e5002e1c740fa834b05b210440a040178e3a0c1c01680470d0a005c35d8c030caa194c5318c7f0c5a071c58d86fb059a093a014c02d008e02f40308017082200a205ec10f008e00b400b803b0179043e38d80170e3a00b402386850c7a1b6435d8655047e13ac1908309021e16044ba89590b1600ba087c8e300c20c8408780c503362d6c1438b071281043e514894a808f1c6438d8103008e15aa02cc5e70cd6016205ec71d035d011e0238c8680b307542ff404785461c6c4b8871b132a0184585816d0b1616242c080170e361d4438e8061132e179c35a810f0fc2011c63f86951415011e4a386d112ba) (ReplayFast.packedGroup 6 0x1a241b089c90bfe2f840e880bc809700144e787970b6a0b443168039048618bc0bf886109da032417781c7069200640548a1509f100b600280490012009403a802d136e00144bf8061003900b600285b512fe273c316802d048601f44c6807f0b0213dc02184f9081e24940708509155a012c239846f085101fe002825d00be1a9c400896a80fb18b428e84d3032a080c05c8192805b0014335802d139210444b54075800a273c32e80b312d6019c037c095136d019e3168493154101260048049000a0102024c00900920014032c00713ad012600480070091016612981d900de15bc3e780c90106180a024c005009200244e7893d14ca0eac302870b06c2179c2f585e9150a20b40328005127a0d4c02c4065800a0fbc601898c80b300140a3888b021202bc4028123016e0c941a389ff0516091a024c009000e0014024800900af02144bf404b800a01842d3888b03ba02bc0b5838b0149012600480250092001c002802b00c2299463f800512d629fc571814704ce172c150893d076a003c3348b49033501260048025000e0014015806114ca31fc002893d139e0ed432e8049009626345bc8057001e09845ca8ca080af001402b82f502860adc6504057800a032406689250a3e125a025c7970c56014c2698c6f0add01260028797127a1974334847308de272435d807d131a2de440d8ca0801f00144e7806103ba042407c85e7101a180445883e90092003c4c68d010096049402c400f8c56134c0334009800a255442f894d12ae003c4a0805704260024338873d00ca0ed4271406580fe2bcc338873d02963474030806506ce1554592809b00ea098c4098b3280ff2bcc338873d029628ac2a8809b15e6154468e867100c2098c12f8b170bfe1b8c384870b0bd232e403a81150fee055c3fd845104560bf418087511759002602b800f12ae002403f83f7000a250c4a0894d10be255403088fb10aa27fc528808080ff2544316821305a200144a0894d10be255403f873b0e7a052c048894b0aaa029a048c00512aa1cf41a4873b12a2253442f85b50f2e023c385836d0bce32e42d586bb088a066c09a807b06f62d2a004c95100ae084c007894d004a025c00283f7128625044ab885f12aa0184048885500be27fc004850b0b021ff427c80e106060bfc14781bf03f1025e02b8213001e25044ab894d012e02aa05cca0d152e0ffa01cc03903460f1a055c00510be255439d85510aa6029e56e809b80c2033c3fc82df072602342d581b503f1025e00280570c5a003c4a0895712aa197400886bb154202544a54057801e25044a68057000a255457986710e7a217c4ab81691a3a018403285b518fd01960a58671011e1c2c2f385eb197201d43f287f10ffe15640328247072602e4442408198a2199c33d80af10721adc47185aa80af015c007894112ae018403f8c7f000a25544a6873d0e76217c2da808f0e16179c031407f800a25044a689550cce238c031c3931972091202bc00512a22534007895710be2554030802500ae250c1fb806310aa02442d3862f14a223ec1a8814f128a09fc0cd81130bce308c0574057800a25444a68929001e25044ab885f12aa00941da807f0e762d0c2a480cb0aa2154c029894515ba015a03fc005129a24a4007894112ae25540308025002219f433d807f0e7e31fc00289510d7619741da885f12aa16d43cb807d128a0d6c02bc06100ad01fe0028951076a24a44a0885f12aa01842a480cb0a9a154c029894500af048401ac0610a12012c03f400f800a255c4a68955001e19c4579873d006a0204271800512aa19c439e885f00c232b402b81e900d207043ab4057800a32b44aa8359076a084c0a5867110be0434373831f00ae2512040c00510be05a44aa403592ae003c0308c7f000a255442f894d125205a457986710e7a052c36c85b5010225140f1809700ca2fbc3578034812f2bcc0a5867104a2043423880f71732181410b86a7168a10b2040c00512aa217c0b48020806b098c15986050dce087c21383c2801f001401a894312a2255c4a6885f12aa018442a8081042610444a7836d0022028458b8ab3124e052c05781eb103e003c0dc81b70e1e0d0c295864a810301840408c7e81230014030894b018a25540658585167a28fc36f873f036604441db8c608103001401a895518a200142da895512ae253401a894310aa217c01286670cf60204048814517b502460028955070623ea040c94312ae01842d3850b0c5e027400c827f0706066a01ac9510166255c0308c7f000a24a44a8894d10be255401285b501021cec39e85490296014c4a28b79006a023c04b890f06f202443028b9507de097c0a240978f2e0c740d4851f020e0aac05580188123052c13185f9021a1d2a047c14b055a17fa01ac005128a052c2da83b510be2554030855115a6243c1bc804b006a01fa029c62b0a3a029c5da805307fe09e459a82c90031020600289510f2e24a44aa80250cba004435d807d16f22514285862f15a6027415f890f06f20064207804b0102286203fc0cf01f21fac3eb819d01a101f62698a0480eb047413b842b1731011e5428451016e163c29b4041800e2702018c6c30f0201f2014c33709f10096002827080430cdc646400d800a25dc4e0801113c90016002806100fd001638c871d0e3600140238075001a))) (q (q (ReplayFast.packedGroup 6 0x1411b400b800a2672004c0050d3d000e00280030012010406d40038012036c0038005001600ac36c800901b609540308025001a26dc00782130026000c67983fb0066088c4c6896b076a140c16b8015081e108c5748cd901d22d042a788cc802b1d0c4af81f1007a2c12001c0050d9618f44db86d904aa1974339867501f61954225823f07f600cc4c6896b09fa140c16b80170e12137c1af821d03a2005400181c3020a07c456b8430802f0b5c28180610c1a33a42f485f7117e17d453f8429028e0b840c18499019e063c1a34013800a084c36c825500c2214c1b089c90d2617fc5d4844d03a21c340768925010e1a544c6896b0a06006a007c005001a002c36c800901b609540308025127a29942f889c90d96003c1d5870b150a0324126896b00262de40f180390c320fb430b851100ba108c323820b0722046c0944013941a005c61c400f800a036c49e85f113921b2c36c865d0caa09340e986191872078a006c005001600ac36c800901b60184012800f001a07bc4bf8a33006603845bd8566801b001412a8361139217fc22681d117521c3426f81610c5e00344c6838101f200142ce825503060d545518341124a0dec3f7814e801f0014012885303de25fc519803301c215f44b5400d8b3a2c3a005c00b0012001c06d400b800a002406d8025139e01e41b0800b030a001400689cf00f2272403085fd0bfe11340e880050426273c361888b04aa2ea40b0880b03f600c44c6897f07de0d2c07c80b50099003600289b7000a273c32e800d12fe01e44e4866b0426222c12a806105b22ea41a58be1013e00cc4b5400d8d861e0411c400b800a00244e7807906c2036c012893d14ca0eac005800d06aa22aa006c0051116273c03c89c906c20eac334866b01f2205408587d90212203406d8a65127a180412a8061030e22c416c8ba9150a2f841fc8b808017001449e89cf00f227243358669111602144558355001d0026002800900ca01d4002800d00160024030803b0c7a00a44db80690026009c4bf8569018a022c402802c804f0014109806900c208944b582d7004d00e6002898d127a03c43e4831880530184005800d00761b640128039084a001419985b504860cdc0148357069e081c60681c50652028a01dc00513821b644e48693031634e45638ccb051212540d5817304b500e6002800d00422632016c00512fe299c0c64013800a002c36c89da801b002c0048025005a010c0068013135e15342c28ae50182261a009c67115e615345f4400d80c228ac01d801305ca011c33889d910d600340b180af007224ca023c03b00c221ec4d780cf0a9a161459e8b4304ee1b6c2e1400d90d60032021c005005a002c36c800900c2222c4e089b7167a28ac2c286a7187e1ac44e4885704261e1c4c68ae509aa09042a7854b19d625fc08981e7044a03a44b5402d8012001c016403b8cee154439d4039903e27640eb8c2f04323404384870b02fa011c089402d800a002c01c8a2b0b6a0024030802513822634016803b008625fc2ba85690b4e045408e87df048601241c4805f14722fc2024c005111625ac1048695013a249408c85090c3e03ac2078ae9019d010e002800b007600b42da8061004a090c112896b007f0e4c1468756807700144e08061139234e4563852f01a900e60168633004a1474317841b01fd00b600586d9009e0022006c2e5002628ac4f3867115e627642a88109019e03e44068825102a131c5998b990dce075c0ed400b800a002c03a89d6801701d4006821300160024002897f00c2299c16c834b16162b445838089050e08bc40388650575007632e80110d761954329801d0c56298c58980f2803b195409a86f9052a0b4a006c00b0012001c0028056801700140068009004a00b400589c1137a18b4168803904da01643d1400b8012001c0028009001a00b400e8213139e26dc059896b00160a8459280610726023452881b5054d002e002800d005a002400e89cf016625ac4db8005164a222c150806113d20e4c528819b0016044c2268669154602ba00ec007003900e601283330c5a02cc3cb83370c5e142c037817f0052010c2ed80d909a200fa00ec005004a0ccc4e7862d016600e44b58067066e142c037817f008613e43518861003900b60308c7f004a003419984610f2e014c19b850b09ee13e42ed826b0bbe108426881a7080e007617584ec801b00140048049003a27040168977001a120c4d7400d937a0094285806f001900b60028049003a26f431689c313820024030802505a200b44d78585029a261c281804a805b0014059896313820094016850b00de26ec00289c100c2004c39d83b10542172c2a88d290b1a1acc3a9401d800a012400e89d713a200ec008807d000a275c5a189b880fb0014004803b1396223c4eb80610b6a058a00ec01d00eb001c004406f8c5a05fc35d8c0119862c6c41480a9152e13e202cc65d01be0042025cb430a9a19740bc402d8c5a197400886bb154100760248009004a00b4025800512fe273c002806100b200744db4059800a01842d3862d0a1618bc03e807f131a16042c6804309f224940708509155a0164037811d04520d2c0fe406f800a09fc150801901fa25aa02cc35d00b1012e00289cf009202cc4b58009005a0094037800505420b5c4e7888b04260184033804b0ade) (ReplayFast.packedGroup 5 0x954009865d0e7615240148d0d01ba00640f1801b002a0c54018830d041a024a00cc00304aa197439d854900521cf41a48005044a011400c8337069e0c2c06181648027000c12a800f0092004c3918015003b16d412a895d005a267a00ac00900c2006c00c810112ba26540908393017600540da4013801e002403080290046004c2a4801680271024024833b04aa004c00c833700560d3c1858119003a195200cc0390035004e19d8013066e053c28b81a9069e0c2c367801d0359004e00182550026136c10a8281006e07cc0d280d7058a05740978018806f000c140807b02ca0b2c15880d280470374011840c801f00dc014800f0cba31f2007c029006e014400783370d760cec3298655040e00741a7854900a729344b8401d82e2007403d824904960d1400c401d82e204bc5c48130801f0954007801d18f9014601b825508220eb431686bb0c2e0fb40e38b1b105204dc54b834509f20624063834f022e17540aa4037806e00a436c8255009f18f4026c95d133e00fe16f806280732574108803e806f000c014825500c20c54024865d0d0e1cec1408549133e00c414d87af0609002601c8008805f197439c86710caa13a44b3823f05be0cfa004c029005e002400fc99518fa19c44cc400980720024019802904aa106c00f8037008300440358024806f09540f786cb0e86008601281d30d41007e12a86330276004404c80248013000c390802f003e002432e8077005200da004c01f005e008400187210011008601c8029008200bc00f80050cba018418f873b0a921cf41a4804d00060c7c18a80210036004c01880b102ee28da026c003062a01c407382f9066203d200fc061005e007c014801b0072012e48189951332265c0718cc0808f1f440b4401f8052007c020c02f0036106c179895c8057000c1a78357018604bc1038164803f000c0238029003e1c0c0248721005e0184036801b004a00ac020404980060c5419d80ac808f000c6128050808721bc01bc99f02d22662017c02f191a09bc054402f862200a40178c0300723212017c0030052010c01b899f12ba221448b80e5005d010e001862b062a083420d822d00061ebc0c8404180b626ca01ec15302d627fa01dc061001a0404039895c80731c84001403186f60e743ab858106c900b61c982df00c2262c2d58a51197206ea015c54d030100a63918002804f0b9c001400d872e0032012cb431325001e2a689928007000c38f8947000e000c38f800a800315342c280bf000204fa006c58f0ead000e00181f5000e0032002c0051a59006e0028132802f00144734015800a1212009c0050539003e0028296801b)) (q (ReplayFast.packedGroup 4 0x140148c84800b00041da8009000a004403b802901420034003854d001e245a003c0010052001c050400d81422de40088007004a2b4c01d899e800f004439e835906b601dc030899f132a265c2f3808f124e049c65a803d015d0016168862d00120154109802900020044004873d06b60d640088077132e25744cf899513062d641f7809a800300143658007000210040198327005e00a463e4005800e00140148042800f01e4014899f000a00040148c7d0db218f40308053001a25c439c879b07062b441dc849d050e0442000c00300120004002800703c6005400986cb03de1c8c010861880270004004800703c600540148012802b000c18a820d08aa28dc18280930d9a0fb2003c001000a0894014801303de001c00b4013800a18f40098047133d004e00989d080030b0c36c863d0052013400180150d0e0a0443c802905860ed4002831500021e5c0d3864f15720e7c3788256802b1b641618029009e000c01482c30d760ed4002831500021e5c0d8846b1432194c32a824f023e34ec5c4400f804e00242a985511306267c4ca800f125d0006004806102a2267c0008992801f2b7401a4005801e00140018723003d004e01f8966800b000c00780130cba001439d85490052005419b832f069e00743038284802b000c007800900c2) (ReplayFast.packedGroup 1 0x200a40814001800200a4005400180061c84014800500023212002c029000a09540008040800b018400280010052012c4cf40058002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2453610 : (runProg 6 (evenMask 217) (s2453610,get4 s2453610 0) p2453610).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h28 h29 h42 h52 h61 h64 h107 h115 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u93 := (R u29 Z1428 29)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2453610 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3519,(R u1 Z5 1),(R u1 Z5 1)⟩,Z926,Z1733,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 Z287 7),Z3930,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1113 7),(R u70 Z1946 70),Z2777⟩,⟨⟨Z527,Z4009,Z527,Z527⟩,(R (R Z1346 u28 28) u155 155),Z2223,Z2911⟩,⟨⟨(R u71 Z727 71),Z4101,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u29 Z1537 29),Z2382,Z3299⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3663,(R u65 Z32 65),(R u65 Z32 65)⟩,Z978,(R u115 (R u107 Z1786 107) 115),(R u115 Z2674 115)⟩,⟨⟨Z315,Z3948,Z315,Z315⟩,(R u71 Z1152 71),(R u71 Z1991 71),Z2801⟩,⟨⟨Z578,Z4028,Z578,Z578⟩,Z1409,Z2267,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z772,Z4132,Z772,Z772⟩,Z1567,Z2416,Z3317⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3825,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u29 Z1013 29),Z1847,Z2707⟩,⟨⟨(R u65 Z396 65),Z3971,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1191,Z2023,Z2836⟩,⟨⟨(R u6 Z644 6),Z4048,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R (R u29 Z1451 29) u61 61) u157 157),(R (R Z2325 u105 105) u125 125),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨⟨(R u1 Z811 1),Z4151,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R (R Z1613 u28 28) u64 64) u160 160),(R (R Z2458 u64 64) u176 176),Z3376⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3908,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u6 Z1073 6),(R Z1900 u69 69),Z2755⟩,⟨⟨Z474,Z3989,Z474,Z474⟩,(R u57 Z1231 57),(R u57 Z2083 57),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u7 Z688 7),Z4069,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1494,Z2358,Z3246⟩,⟨Z873,(R u65 Z1670 65),Z2485,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3546,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u115 Z933 115),Z1743,(R u122 Z2581 122)⟩,⟨⟨(R u7 Z296 7),Z3934,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1124 7),(R u70 Z1951 70),Z2783⟩,⟨⟨(R (R Z551 u28 28) u140 140),Z4013,(R (R Z551 u28 28) u140 140),(R (R Z551 u28 28) u140 140)⟩,Z1365,Z2243,(R u57 Z2926 57)⟩,⟨⟨Z735,Z4108,Z735,Z735⟩,Z1541,Z2390,Z3303⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3743,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z989,(R (R Z1820 u52 52) u164 164),(R u115 Z2678 115)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3954,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1158,(R u71 Z1999 71),Z2808⟩,⟨⟨(R u29 Z596 29),Z4032,(R u29 Z596 29),(R u29 Z596 29)⟩,Z1414,Z2280,(R u57 Z3003 57)⟩,⟨⟨Z784,Z4137,Z784,Z784⟩,Z1579,(R u107 Z2421 107),Z3321⟩⟩,⟨⟨⟨Z141,Z3895,Z141,Z141⟩,Z1034,Z1851,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z421,Z3975,Z421,Z421⟩,Z1198,Z2035,Z2841⟩,⟨⟨(R u6 Z651 6),Z4054,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1481,Z2329,Z3198⟩,⟨⟨(R u65 Z830 65),Z4160,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1623,Z2463,Z3384⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3914,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1079 u150 150),(R u6 Z1912 6),Z2759⟩,⟨⟨(R Z496 u43 43),(R Z3993 u42 42),(R Z496 u43 43),(R Z496 u43 43)⟩,Z1274,(R u122 Z2159 122),Z2887⟩,⟨⟨(R u7 Z697 7),Z4074,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1500,Z2362,(R (R Z3259 u123 123) u125 125)⟩,⟨Z886,Z1693,(R u57 Z2496 57),Z3469⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3632,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z945,(R (R Z1772 u43 43) u51 51),(R u115 Z2626 115)⟩,⟨⟨(R u71 Z303 71),Z3938,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1130 7),(R u7 Z1967 7),Z2787⟩,⟨⟨Z555,Z4017,Z555,Z555⟩,(R Z1373 u123 123),(R u107 Z2253 107),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z749,(R Z4114 u42 42),Z749,Z749⟩,(R u29 Z1546 29),(R Z2404 u43 43),Z3307⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3757,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z996,(R (R Z1824 u52 52) u164 164),(R u115 Z2682 115)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3961,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1174,(R u71 Z2004 71),Z2815⟩,⟨⟨Z613,Z4039,Z613,Z613⟩,Z1423,Z2289,(R u122 Z3092 122)⟩,⟨⟨Z791,Z4142,Z791,Z791⟩,(R Z1584 u93 93),(R u107 Z2427 107),Z3325⟩⟩,⟨⟨⟨Z187,Z3900,Z187,Z187⟩,(R (R Z1054 u69 69) u93 93),(R Z1875 u5 5),Z2736⟩,⟨⟨(R Z446 u42 42),Z3979,(R Z446 u42 42),(R Z446 u42 42)⟩,Z1207,Z2051,Z2847⟩,⟨⟨(R u70 Z667 70),Z4059,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u29 Z1485 29),Z2337,Z3231⟩,⟨⟨Z854,Z4164,Z854,Z854⟩,Z1637,Z2472,Z3390⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3918 u42 42),(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1093 70),(R u6 Z1923 6),Z2764⟩,⟨⟨(R u107 Z504 107),Z3999,(R u107 Z504 107),(R u107 Z504 107)⟩,(R (R (R Z1293 u28 28) u58 58) u154 154),(R u107 Z2203 107),Z2898⟩,⟨⟨(R u7 Z704 7),(R Z4091 u42 42),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1523,Z2367,Z3291⟩,⟨Z898,(R Z1715 u42 42),(R Z2511 u51 51),Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z973 u28 28) u52 52) u148 148),(R u115 Z1778 115),(R (R u115 (R Z2642 u113 113) 115) u123 123)⟩,⟨⟨(R u71 Z311 71),Z3944,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1144 71),(R u7 Z1976 7),Z2792⟩,⟨⟨Z574,Z4023,Z574,Z574⟩,Z1404,(R u107 Z2257 107),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z758,(R Z4119 u42 42),Z758,Z758⟩,Z1552,Z2412,Z3311⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3818,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1001,Z1835,Z2692⟩,⟨⟨(R u1 Z377 1),Z3965,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1184,Z2016,(R Z2832 u51 51)⟩,⟨⟨(R u6 Z635 6),Z4044,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u29 Z1430 29),Z2304,Z3178⟩,⟨⟨(R u1 Z800 1),Z4146,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R (R Z1609 u28 28) u64 64) u160 160),Z2437,Z3353⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3904,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1065 6),Z1889,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z463,Z3983,Z463,Z463⟩,(R u57 (R u29 Z1223 29) 57),Z2061,Z2859⟩,⟨⟨(R u70 Z676 70),Z4064,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u29 Z1490 29),(R Z2351 u42 42),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨Z863,(R u1 Z1644 1),Z2480,Z3417⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3924,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1102 70),(R u70 Z1938 70),Z2768⟩,⟨⟨(R u107 Z513 107),Z4005,(R u107 Z513 107),(R u107 Z513 107)⟩,(R Z1316 u89 89),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z2907⟩,⟨⟨(R u71 Z720 71),Z4097,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1532 u93 93),Z2377,Z3295⟩,⟨(R Z921 u51 51),Z1722,Z2551,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3521,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u115 Z928 115),Z1736,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u7 Z292 7),Z3931,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u7 Z1116 7),(R u70 Z1947 70),Z2780⟩,⟨⟨Z532,Z4010,Z532,Z532⟩,(R (R Z1347 u28 28) u155 155),Z2240,(R u57 Z2920 57)⟩,⟨⟨(R u71 Z729 71),(R Z4102 u42 42),(R u71 Z729 71),(R u71 Z729 71)⟩,(R u29 Z1538 29),Z2384,Z3300⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3670,(R u65 Z33 65),(R u65 Z33 65)⟩,Z981,(R u115 (R u107 Z1789 107) 115),(R u115 Z2675 115)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3949,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1153 71),(R u71 Z1993 71),Z2804⟩,⟨⟨Z579,Z4029,Z579,Z579⟩,Z1410,Z2275,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z775,Z4133,Z775,Z775⟩,Z1569,Z2418,Z3318⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u29 Z1019 29),Z1848,Z2710⟩,⟨⟨(R u65 Z399 65),Z3972,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1193,Z2025,(R u115 Z2837 115)⟩,⟨⟨(R u6 Z647 6),Z4050,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R (R u29 Z1452 29) u61 61) u157 157),(R Z2326 u125 125),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨(R Z814 u145 145),Z4152,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1614,(R (R Z2459 u64 64) u176 176),Z3378⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3909,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1074 6),(R Z1901 u69 69),Z2756⟩,⟨⟨Z477,Z3990,Z477,Z477⟩,(R u57 Z1232 57),Z2154,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u7 Z691 7),Z4070,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1496,Z2359,Z3247⟩,⟨Z875,(R u65 Z1673 65),Z2486,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3547,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u115 Z937 115),Z1744,Z2583⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3935,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1126 7),Z1952,Z2784⟩,⟨⟨(R (R Z552 u28 28) u140 140),Z4014,(R (R Z552 u28 28) u140 140),(R (R Z552 u28 28) u140 140)⟩,(R (R Z1370 u89 89) u123 123),(R u107 Z2250 107),(R u57 Z2927 57)⟩,⟨⟨Z739,Z4110,Z739,Z739⟩,Z1543,Z2392,Z3304⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3746,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z990,(R Z1821 u164 164),(R u115 Z2679 115)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3956,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1163,(R u71 Z2000 71),Z2809⟩,⟨⟨(R u29 Z599 29),Z4033,(R u29 Z599 29),(R u29 Z599 29)⟩,Z1415,Z2281,(R u57 Z3012 57)⟩,⟨⟨Z786,Z4138,Z786,Z786⟩,(R Z1581 u93 93),Z2422,Z3322⟩⟩,⟨⟨⟨Z161,Z3896,Z161,Z161⟩,Z1037,Z1852,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z424,Z3976,Z424,Z424⟩,Z1200,Z2043,(R u115 Z2843 115)⟩,⟨⟨(R u6 Z653 6),Z4055,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u29 Z1482 29),Z2331,(R u122 Z3201 122)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4161,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1634,Z2464,Z3385⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3915,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1086 70),(R u6 Z1914 6),Z2760⟩,⟨⟨(R Z500 u43 43),(R Z3994 u42 42),(R Z500 u43 43),(R Z500 u43 43)⟩,Z1286,(R u122 Z2160 122),Z2888⟩,⟨⟨(R u7 Z700 7),Z4075,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1518,Z2363,(R (R Z3260 u123 123) u125 125)⟩,⟨Z894,Z1696,(R u57 Z2497 57),Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R u65 Z21 65),(R u65 Z21 65)⟩,Z951,(R u107 Z1774 107),(R u115 Z2630 115)⟩,⟨⟨(R u71 Z308 71),Z3939,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1132 u151 151),(R u7 Z1968 7),Z2788⟩,⟨⟨Z558,Z4019,Z558,Z558⟩,(R (R Z1374 u89 89) u123 123),(R u107 Z2254 107),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z751,(R Z4115 u42 42),Z751,Z751⟩,(R u29 Z1547 29),(R u107 Z2409 107),Z3308⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3767,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z998,(R (R Z1825 u52 52) u164 164),(R u115 Z2683 115)⟩,⟨⟨Z368,Z3962,Z368,Z368⟩,Z1176,Z2005,Z2820⟩,⟨⟨Z619,Z4040,Z619,Z619⟩,Z1424,(R (R Z2299 u61 61) u173 173),Z3095⟩,⟨⟨Z792,Z4143,Z792,Z792⟩,(R Z1586 u93 93),Z2432,Z3327⟩⟩,⟨⟨⟨Z188,Z3901,Z188,Z188⟩,Z1057,Z1880,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z450,Z3980,Z450,Z450⟩,Z1210,Z2054,(R u115 Z2849 115)⟩,⟨⟨(R u70 Z668 70),Z4060,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u29 Z1486 29),Z2339,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨Z856,Z4165,Z856,Z856⟩,Z1638,Z2473,Z3412⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3921,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1095 70),(R u6 Z1924 6),Z2765⟩,⟨⟨Z506,Z4000,Z506,Z506⟩,(R (R Z1294 u58 58) u154 154),(R u107 Z2205 107),Z2903⟩,⟨⟨(R u7 Z706 7),Z4093,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1528 u93 93),Z2368,Z3292⟩,⟨Z900,(R Z1718 u42 42),Z2541,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3645,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R Z975 u28 28) u52 52) u148 148),(R u115 (R u107 Z1780 107) 115),(R (R u115 (R Z2644 u113 113) 115) u123 123)⟩,⟨⟨(R u71 Z312 71),Z3945,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1146 71),(R u7 Z1977 7),Z2793⟩,⟨⟨Z575,Z4024,Z575,Z575⟩,Z1406,(R u107 Z2258 107),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z760,(R Z4120 u42 42),Z760,Z760⟩,Z1553,(R u107 Z2413 107),Z3312⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3820,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1002,Z1837,Z2699⟩,⟨⟨(R u1 Z379 1),Z3966,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1186,Z2017,(R u115 Z2833 115)⟩,⟨⟨(R u6 Z638 6),Z4045,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u29 Z1431 29),Z2311,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨(R u1 Z802 1),Z4148,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R (R Z1610 u28 28) u64 64) u160 160),Z2439,Z3372⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3905,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1067 6),Z1890,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z468,Z3984,Z468,Z468⟩,(R u57 Z1225 57),Z2062,Z2862⟩,⟨⟨(R u70 Z679 70),Z4065,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u29 Z1491 29),(R Z2354 u42 42),(R (R Z3236 u64 64) u191 191)⟩,⟨Z866,(R u1 Z1647 1),Z2482,Z3422⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3925,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1103 70),(R u70 Z1940 70),Z2770⟩,⟨⟨(R u107 Z516 107),Z4006,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1322,(R (R u107 (R Z2220 u105 105) 107) u123 123),Z2908⟩,⟨⟨(R u71 Z721 71),Z4098,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1534,Z2379,Z3296⟩,⟨(R Z923 u51 51),Z1727,Z2560,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3524,(R u1 Z7 1),(R u1 Z7 1)⟩,Z929,Z1741,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 Z294 7),Z3932,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u7 Z1118 7),(R u70 Z1949 70),Z2781⟩,⟨⟨Z538,Z4011,Z538,Z538⟩,Z1353,Z2241,(R u57 Z2921 57)⟩,⟨⟨(R u71 Z730 71),Z4105,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1539,Z2385,Z3301⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3690,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z984,Z1799,(R u115 Z2676 115)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3950,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1155 71),(R u71 Z1994 71),Z2805⟩,⟨⟨Z580,Z4030,Z580,Z580⟩,Z1412,Z2276,(R u122 Z2998 122)⟩,⟨⟨Z777,Z4135,Z777,Z777⟩,Z1570,(R u107 Z2419 107),Z3319⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3866,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u29 Z1022 29),Z1849,Z2713⟩,⟨⟨(R u65 Z405 65),Z3973,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1194,Z2028,(R u115 Z2838 115)⟩,⟨⟨(R u6 Z648 6),Z4051,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R (R u29 Z1453 29) u61 61) u157 157),(R (R Z2327 u105 105) u125 125),(R u122 Z3195 122)⟩,⟨⟨(R u65 Z821 65),Z4158,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1617,(R (R Z2460 u64 64) u176 176),Z3380⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3910,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1076 6),(R Z1902 u69 69),Z2757⟩,⟨⟨Z480,Z3991,Z480,Z480⟩,(R u57 (R u29 Z1235 29) 57),(R u122 Z2155 122),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u7 Z694 7),Z4072,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1497,Z2360,Z3257⟩,⟨Z876,(R u65 Z1679 65),Z2487,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3550,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u115 Z939 115),Z1745,(R u122 Z2584 122)⟩,⟨⟨(R u71 Z301 71),Z3936,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1127 7),Z1958,Z2785⟩,⟨⟨(R (R Z553 u28 28) u140 140),Z4015,(R (R Z553 u28 28) u140 140),(R (R Z553 u28 28) u140 140)⟩,(R (R Z1371 u89 89) u123 123),(R u107 Z2251 107),(R u57 Z2928 57)⟩,⟨⟨Z745,Z4111,Z745,Z745⟩,Z1544,Z2396,Z3305⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3749,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z992,(R (R Z1822 u52 52) u164 164),(R u115 Z2680 115)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3957 u42 42),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1168,(R u71 Z2002 71),Z2810⟩,⟨⟨(R Z602 u5 5),Z4035,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1418,Z2283,Z3052⟩,⟨⟨Z787,Z4139,Z787,Z787⟩,(R Z1582 u93 93),Z2424,Z3323⟩⟩,⟨⟨⟨Z162,Z3898,Z162,Z162⟩,Z1043,Z1860,Z2729⟩,⟨⟨Z433,Z3977,Z433,Z433⟩,Z1202,Z2045,(R u115 Z2844 115)⟩,⟨⟨(R u70 Z661 70),Z4056,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u29 Z1483 29),Z2332,(R Z3208 u125 125)⟩,⟨⟨Z845,Z4162,Z845,Z845⟩,Z1635,Z2465,Z3386⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3916,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1089 70),(R u6 Z1920 6),Z2761⟩,⟨⟨Z501,Z3997,Z501,Z501⟩,(R (R (R Z1291 u28 28) u58 58) u154 154),(R Z2165 u105 105),Z2890⟩,⟨⟨(R u7 Z701 7),Z4076,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1519,Z2365,(R Z3262 u123 123)⟩,⟨Z896,Z1699,(R u57 Z2505 57),Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R u65 Z22 65),(R u65 Z22 65)⟩,Z957,(R u115 Z1775 115),(R u115 Z2639 115)⟩,⟨⟨(R u71 Z309 71),Z3940,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1139 71),(R u7 Z1973 7),Z2790⟩,⟨⟨Z564,Z4020,Z564,Z564⟩,Z1402,(R u107 Z2255 107),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z752,(R Z4116 u42 42),Z752,Z752⟩,(R u29 Z1549 29),Z2410,Z3309⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3816,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z999,Z1828,Z2685⟩,⟨⟨(R u1 Z370 1),Z3963,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1178,Z2011,Z2821⟩,⟨⟨(R (R Z627 u69 69) u93 93),Z4041,(R (R Z627 u69 69) u93 93),(R (R Z627 u69 69) u93 93)⟩,Z1425,(R (R Z2300 u61 61) u173 173),(R Z3103 u123 123)⟩,⟨⟨(R u1 Z795 1),Z4144,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1587,Z2435,Z3328⟩⟩,⟨⟨⟨Z189,Z3902,Z189,Z189⟩,(R u6 Z1060 6),Z1883,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z451,Z3981,Z451,Z451⟩,Z1212,Z2059,(R u115 Z2850 115)⟩,⟨⟨(R u70 Z670 70),Z4061,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u29 Z1487 29),Z2343,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨Z858,Z4166,Z858,Z858⟩,Z1639,Z2474,Z3413⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3922,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1097 70),(R u6 Z1925 6),Z2766⟩,⟨⟨(R u107 Z507 107),Z4001,(R u107 Z507 107),(R u107 Z507 107)⟩,(R (R (R Z1295 u28 28) u58 58) u154 154),(R u107 Z2214 107),Z2904⟩,⟨⟨(R u71 Z714 71),Z4094,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1529 u93 93),Z2369,Z3293⟩,⟨Z903,Z1720,Z2547,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3651,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R Z976 u28 28) u52 52) u148 148),(R u107 Z1783 107),(R (R u115 Z2645 115) u123 123)⟩,⟨⟨(R u71 Z313 71),Z3946,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1148 71),(R u7 Z1978 7),Z2794⟩,⟨⟨Z576,Z4025,Z576,Z576⟩,Z1407,Z2260,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z763,(R Z4121 u42 42),Z763,Z763⟩,Z1565,(R u107 Z2414 107),Z3313⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3823,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1003,Z1839,Z2700⟩,⟨⟨(R u1 Z383 1),Z3969,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1187,Z2019,Z2834⟩,⟨⟨(R u6 Z641 6),Z4046,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u29 Z1439 29),(R (R Z2323 u105 105) u125 125),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨(R u1 Z804 1),Z4149,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1611 u64 64) u160 160),Z2444,Z3373⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3906,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1069 6),Z1892,Z2753⟩,⟨⟨Z469,Z3985,Z469,Z469⟩,(R u57 Z1226 57),Z2063,Z2863⟩,⟨⟨Z682,(R Z4066 u42 42),Z682,Z682⟩,Z1492,Z2356,(R (R Z3237 u61 61) u191 191)⟩,⟨Z868,(R u1 Z1658 1),Z2483,Z3424⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3926,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1105,(R u70 Z1941 70),Z2771⟩,⟨⟨(R u107 Z519 107),Z4007,(R u107 Z519 107),(R u107 Z519 107)⟩,(R (R Z1344 u28 28) u155 155),(R (R u107 Z2221 107) u123 123),Z2909⟩,⟨⟨(R u71 Z723 71),Z4099,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u29 Z1535 29),Z2380,Z3297⟩,⟨(R Z924 u51 51),Z1730,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3545,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u115 Z931 115),Z1742,(R u122 Z2578 122)⟩,⟨⟨(R u7 Z295 7),Z3933,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1120 7),(R u70 Z1950 70),Z2782⟩,⟨⟨(R (R Z550 u28 28) u140 140),Z4012,(R (R Z550 u28 28) u140 140),(R (R Z550 u28 28) u140 140)⟩,Z1356,Z2242,(R u57 Z2922 57)⟩,⟨⟨(R u71 Z732 71),Z4106,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1540,Z2386,Z3302⟩⟩,⟨⟨⟨Z35,Z3692,Z35,Z35⟩,Z987,Z1812,(R u115 Z2677 115)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3953,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1156 71),(R u71 Z1997 71),Z2806⟩,⟨⟨(R u29 Z590 29),Z4031,(R u29 Z590 29),(R u29 Z590 29)⟩,Z1413,Z2277,(R u57 Z3000 57)⟩,⟨⟨Z781,Z4136,Z781,Z781⟩,Z1578,(R u107 Z2420 107),Z3320⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3868,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1027 u5 5),Z1850,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3974,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1196,Z2033,(R u115 Z2839 115)⟩,⟨⟨(R u6 Z650 6),(R Z4052 u42 42),(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R (R u29 Z1454 29) u61 61) u157 157),(R (R Z2328 u105 105) u125 125),(R u122 Z3196 122)⟩,⟨⟨(R u65 Z824 65),Z4159,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1620,(R (R Z2461 u64 64) u176 176),Z3382⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3913,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1077 6),(R Z1903 u69 69),Z2758⟩,⟨⟨Z486,Z3992,Z486,Z486⟩,Z1269,(R u122 Z2157 122),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u7 Z695 7),Z4073,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1499,Z2361,(R (R Z3258 u123 123) u125 125)⟩,⟨Z882,(R (R Z1687 u105 105) u113 113),(R u57 Z2493 57),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3613,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u115 Z942 115),Z1746,(R Z2590 u113 113)⟩,⟨⟨(R u71 Z302 71),Z3937,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1129 7),(R u7 Z1965 7),Z2786⟩,⟨⟨Z554,Z4016,Z554,Z554⟩,(R (R Z1372 u89 89) u123 123),(R u107 Z2252 107),(R (R (R (R u57 Z2929 57) u58 58) u61 61) u185 185)⟩,⟨⟨Z746,Z4112,Z746,Z746⟩,(R u29 Z1545 29),Z2398,Z3306⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3756,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z995,(R (R Z1823 u52 52) u164 164),(R u115 Z2681 115)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3958 u42 42),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1172,(R u71 Z2003 71),Z2814⟩,⟨⟨Z610,(R Z4037 u42 42),Z610,Z610⟩,Z1419,Z2287,(R u122 Z3090 122)⟩,⟨⟨Z789,Z4140,Z789,Z789⟩,(R Z1583 u93 93),(R u107 Z2425 107),Z3324⟩⟩,⟨⟨⟨Z163,Z3899,Z163,Z163⟩,(R (R Z1051 u69 69) u93 93),(R Z1874 u5 5),Z2730⟩,⟨⟨(R Z443 u42 42),Z3978,(R Z443 u42 42),(R Z443 u42 42)⟩,Z1204,Z2049,(R u115 Z2845 115)⟩,⟨⟨(R u70 Z664 70),Z4058,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u29 Z1484 29),Z2333,Z3211⟩,⟨⟨Z847,Z4163,Z847,Z847⟩,Z1636,Z2466,Z3388⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3917 u42 42),(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1091 70),(R u6 Z1921 6),Z2762⟩,⟨⟨Z503,Z3998,Z503,Z503⟩,(R (R (R Z1292 u28 28) u58 58) u154 154),(R u107 Z2201 107),Z2896⟩,⟨⟨(R u7 Z703 7),Z4090,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1522,Z2366,(R (R Z3263 u123 123) u125 125)⟩,⟨Z897,Z1705,(R u57 Z2506 57),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,(R u65 Z23 65),(R u65 Z23 65)⟩,Z963,(R u107 Z1777 107),(R (R u115 (R Z2641 u113 113) 115) u123 123)⟩,⟨⟨(R u71 Z310 71),Z3943,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1142 71),(R u7 Z1974 7),Z2791⟩,⟨⟨Z566,(R Z4021 u42 42),Z566,Z566⟩,Z1403,(R u107 Z2256 107),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z755,(R Z4118 u42 42),Z755,Z755⟩,(R u29 Z1550 29),Z2411,Z3310⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3817,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1000,Z1833,Z2691⟩,⟨⟨(R u1 Z373 1),Z3964,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1181,Z2013,(R Z2829 u51 51)⟩,⟨⟨(R (R Z630 u69 69) u93 93),Z4043,(R (R Z630 u69 69) u93 93),(R (R Z630 u69 69) u93 93)⟩,Z1427,(R (R Z2302 u61 61) u173 173),Z3158⟩,⟨⟨(R u1 Z798 1),Z4145,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1590,Z2436,Z3351⟩⟩,⟨⟨⟨Z190,Z3903,Z190,Z190⟩,(R u6 Z1063 6),Z1886,(R Z2750 u125 125)⟩,⟨⟨Z459,Z3982,Z459,Z459⟩,(R u57 Z1220 57),Z2060,Z2856⟩,⟨⟨(R u70 Z673 70),Z4062,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u29 Z1488 29),Z2345,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨Z860,Z4167,Z860,Z860⟩,Z1640,Z2476,Z3415⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3923,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1099 70),(R u70 Z1935 70),Z2767⟩,⟨⟨(R u107 Z510 107),Z4002,(R u107 Z510 107),(R u107 Z510 107)⟩,(R u122 Z1315 122),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z2906⟩,⟨⟨(R u71 Z717 71),Z4095,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1530 u93 93),Z2371,Z3294⟩,⟨Z909,Z1721,Z2548,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3661,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z977 u28 28) u52 52) u148 148),(R u115 Z1784 115),(R (R u115 (R Z2646 u113 113) 115) u123 123)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3947,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1150 71),(R u71 Z1988 71),Z2800⟩,⟨⟨Z577,Z4027,Z577,Z577⟩,Z1408,Z2262,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z771,(R Z4122 u42 42),Z771,Z771⟩,Z1566,(R u107 Z2415 107),Z3316⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3824,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1004,Z1846,Z2704⟩,⟨⟨(R u1 Z386 1),Z3970,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1189,Z2022,Z2835⟩,⟨⟨(R u6 Z642 6),Z4047,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R (R u29 Z1450 29) u61 61) u157 157),(R Z2324 u105 105),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨(R u1 Z806 1),Z4150,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R (R Z1612 u28 28) u64 64) u160 160),(R (R Z2456 u64 64) u176 176),Z3375⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3907,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u6 Z1071 6),Z1895,Z2754⟩,⟨⟨Z472,Z3986,Z472,Z472⟩,(R u57 (R u29 Z1229 29) 57),(R u57 Z2081 57),Z2869⟩,⟨⟨Z686,Z4068,Z686,Z686⟩,Z1493,Z2357,Z3245⟩,⟨Z870,(R Z1661 u161 161),Z2484,Z3425⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3929,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1110,(R u70 Z1944 70),Z2776⟩,⟨⟨Z521,Z4008,Z521,Z521⟩,(R (R Z1345 u28 28) u155 155),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z2910⟩,⟨⟨(R u71 Z726 71),Z4100,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u29 Z1536 29),Z2381,Z3298⟩,⟨Z925,Z1731,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3517⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2453610 ok2453610)
