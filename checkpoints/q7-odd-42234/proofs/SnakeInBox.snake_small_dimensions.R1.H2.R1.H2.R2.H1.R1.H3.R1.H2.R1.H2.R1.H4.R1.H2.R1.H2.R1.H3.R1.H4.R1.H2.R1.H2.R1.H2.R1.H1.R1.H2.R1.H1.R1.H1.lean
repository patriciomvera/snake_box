import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2446676 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3342667) (lf 548899) (lf 548899)) (lf 101716973625493) (lf 13893198023) (lf 59930564976683)) (node (node (lf 6241624093) (lf 3391859) (lf 6241624093) (lf 6241624093)) (lf 106115557187757) (lf 136904298930377) (lf 1080995317913600174)) (node (node (lf 1026915284316102818) (lf 128655746220096) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 5570617411) (lf 1576312652513886286) (lf 1794235)) (node (lf 11611234469) (lf 119311039013061) (lf 108203214782563847118798918) (lf 3277083))) (node (node (node (lf 13691617436) (lf 3424599) (lf 13691617436) (lf 13691617436)) (lf 66524816023605) (lf 12396644407632502292552) (lf 68726792478797)) (node (node (lf 14966841503) (lf 3391869) (lf 14966841503) (lf 14966841503)) (lf 9298023808194401632412) (lf 14967087323) (lf 132507192107185)) (node (node (lf 15503581351) (lf 126458065109076) (lf 15503581351) (lf 15503581351)) (lf 55531042086981) (lf 141302345474265) (lf 141304224751857)) (node (lf 91277957943850287122169894) (lf 12175328519692063703115) (lf 57731273498697) (lf 3522857))) (node (node (node (lf 117108525670547) (lf 3514795) (lf 117108525670547) (lf 117108525670547)) (lf 136901614280873) (lf 696403) (lf 130307900350637)) (node (node (lf 2885984291) (lf 131952670539816) (lf 2885984291) (lf 2885984291)) (lf 11806208975238779568176) (lf 53332555767885) (lf 9445818464106941382832)) (node (node (lf 128104984289445) (lf 128658162139236) (lf 128104984289445) (lf 128104984289445)) (lf 1026937276696404162) (lf 7181492323) (lf 3195139)) (node (lf 62125695672361) (lf 6241755211) (lf 62129453998121) (lf 3473717))) (node (node (node (lf 102815008792731) (lf 3391851) (lf 102815008792731) (lf 102815008792731)) (lf 68723839311931) (lf 121510599237829) (lf 62129856897103)) (node (node (lf 55528894308389) (lf 105565599039546) (lf 55528894308389) (lf 55528894308389)) (lf 106115557105825) (lf 139103053766861) (lf 1693419988264484920)) (node (node (lf 1053937981860438178) (lf 1966192) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 113263121064130) (lf 13134568226422340206628) (lf 3244301)) (node (lf 3959857203) (lf 15906611405) (lf 136904835899561) (lf 3547567)))) (node (node (node (node (lf 1597603) (lf 3178833) (lf 1597603) (lf 1597603)) (lf 101167217803412) (lf 16040714439) (lf 13355929156955920744490)) (node (node (lf 14832345243) (lf 3539315) (lf 14832345243) (lf 14832345243)) (lf 103916399665309) (lf 136354476007624) (lf 62129856946225)) (node (node (lf 25841275035683) (lf 116561655005256) (lf 25841275035683) (lf 25841275035683)) (lf 13356277955) (lf 122610177917086) (lf 208915598770268)) (node (lf 15906250925) (lf 8560262142083443769540) (lf 108203214782563297027211302) (lf 3178789))) (node (node (node (lf 1695903) (lf 3391835) (lf 1695903) (lf 1695903)) (lf 4362543145) (lf 132505178595533) (lf 62129722662957)) (node (node (lf 6509830173) (lf 3506557) (lf 6509830173) (lf 6509830173)) (lf 174826577149998) (lf 14967070875) (lf 141303419347177)) (node (node (lf 26940786663433) (lf 138552693194836) (lf 26940786663433) (lf 26940786663433)) (lf 112713432342723) (lf 141302345441489) (lf 141304224686273)) (node (lf 16040468655) (lf 120410282221763) (lf 62129454243881) (lf 3457325))) (node (node (node (lf 116558702747794) (lf 3391845) (lf 116558702747794) (lf 116558702747794)) (lf 34638710399003) (lf 680003) (lf 139104396091597)) (node (node (lf 87650737709102135901454371) (lf 102266661453876) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115691421873) (lf 68725987057693) (lf 811091)) (node (node (lf 8560118005452542083208) (lf 1867876) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 4899528771) (lf 7181459491) (lf 3293443)) (node (lf 11216124826914795126824) (lf 7315529805) (lf 128108608659657) (lf 3391803))) (node (node (node (lf 102815008776339) (lf 3342701) (lf 102815008776339) (lf 102815008776339)) (lf 68723570860077) (lf 120960776315076) (lf 13503521126143666798638)) (node (node (lf 10773348927599370608674) (lf 125356808634426) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 7121298999747529801888) (lf 123709890928797) (lf 141303956054201)) (node (lf 3288703019) (lf 44535120453701) (lf 130307766132933) (lf 3162383)) (node (lf 1482805) (lf 5436465223) (lf 132506789159081) (lf 3227973)))) (node (node (node (node (lf 1376393) (lf 3375445) (lf 1376393) (lf 1376393)) (lf 12752191654) (lf 53331750412365) (lf 1941613)) (node (node (lf 12684861589) (lf 3424633) (lf 12684861589) (lf 12684861589)) (lf 139101174472885) (lf 51133398278171) (lf 13577312605488510992464)) (node (node (lf 1324114368627269666) (lf 128656283091016) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 1613893) (lf 53332555735073) (lf 1711436585126035516)) (node (lf 8707709976289488486564) (lf 8560262142083443769480) (lf 130857454854342) (lf 3162407))) (node (node (node (lf 10335977619) (lf 3342685) (lf 10335977619) (lf 10335977619)) (lf 12953526453) (lf 132505178579145) (lf 68726792429613)) (node (node (lf 106113677910173) (lf 102265856147496) (lf 106113677910173) (lf 106113677910173)) (lf 12953575599) (lf 53332555817037) (lf 141303419347121)) (node (node (lf 89464347826474012186542088) (lf 1785946) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 125907840311491) (lf 9445746397716005191840) (lf 141303956119745)) (node (lf 12819226791) (lf 129207314800843) (lf 66528037642341) (lf 3178801))) (node (node (node (lf 466965) (lf 3539301) (lf 466965) (lf 466965)) (lf 34638576115739) (lf 51132995624981) (lf 9298240007368016167116)) (node (node (lf 93469629776035) (lf 123157382692916) (lf 93469629776035) (lf 93469629776035)) (lf 106115691389089) (lf 105181121517887267174711324) (lf 8121147495)) (node (node (lf 58827831877675) (lf 138553901154406) (lf 58827831877675) (lf 58827831877675)) (lf 6912811079) (lf 59930162520133) (lf 3449251)) (node (lf 106114751766697) (lf 100344827939109294114947140) (lf 132506789404841) (lf 3277117))) (node (node (node (lf 1286173) (lf 3342703) (lf 1286173) (lf 1286173)) (lf 68723839311925) (lf 120960574849172) (lf 132507192090831)) (node (node (lf 99517413499043) (lf 136351925076026) (lf 99517413499043) (lf 99517413499043)) (lf 9445602264933327044768) (lf 139103053717661) (lf 140754200232120)) (node (lf 3288703013) (lf 12101532526851584983048) (lf 129757943210180) (lf 3293455)) (node (lf 33538930286629) (lf 6375989323) (lf 8855486620552901755048) (lf 3375433)))) (node (node (node (node (lf 147339658756124) (lf 3490133) (lf 147339658756124) (lf 147339658756124)) (lf 1556646) (lf 53331750395977) (lf 62129722712109)) (node (node (lf 10805829787) (lf 3539321) (lf 10805829787) (lf 10805829787)) (lf 139100905971869) (lf 12765570287955625000986) (lf 13577312605488242360368)) (node (node (lf 127005338443943) (lf 1638472) (lf 127005338443943) (lf 127005338443943)) (lf 55531042021443) (lf 1585320401323032608) (lf 16980484285)) (node (lf 7449485359) (lf 58829979639883) (lf 130857387475110) (lf 3408169))) (node (node (node (lf 5704687637) (lf 3408225) (lf 5704687637) (lf 5704687637)) (lf 16711688377) (lf 1080978823360118984) (lf 132507057873101)) (node (node (lf 105563922088092) (lf 123156577386536) (lf 105563922088092) (lf 105563922088092)) (lf 864796144299262110) (lf 68725718605909) (lf 9445818464107210014928)) (node (node (lf 101716168335525) (lf 136354475212896) (lf 101716168335525) (lf 101716168335525)) (lf 125908377215173) (lf 6913040483) (lf 1157563658807279808)) (node (lf 35737416622121) (lf 1053962173398212802) (lf 66527500738601) (lf 3277107))) (node (node (node (lf 50031738724379) (lf 3457383) (lf 50031738724379) (lf 50031738724379)) (lf 855787295844155546) (lf 1531274456545771540) (lf 1957999)) (node (node (lf 29140078338083) (lf 131953475846196) (lf 29140078338083) (lf 29140078338083)) (lf 141300197744801) (lf 123709890977949) (lf 206716307161192)) (node (node (lf 10994736874783114616866) (lf 138554169589866) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 113812943986883) (lf 59930430971941) (lf 3383707)) (node (lf 864788446912544936) (lf 14027432133) (lf 136905372803301) (lf 3408193))) (node (node (node (lf 4093911069) (lf 3457393) (lf 4093911069) (lf 4093911069)) (lf 68723570810909) (lf 1540295950055653446) (lf 131407411994831)) (node (node (lf 125905692598437) (lf 116561118134336) (lf 125905692598437) (lf 125905692598437)) (lf 5033730115) (lf 6510338139) (lf 2072795)) (node (lf 7315234853) (lf 128106595147973) (lf 129757741613220) (lf 3424537)) (node (lf 11363446580124630417428) (lf 14027448523) (lf 1925227) (lf 3490121))))) (node (node (node (node (node (lf 17314627618) (lf 3440973) (lf 17314627618) (lf 17314627618)) (lf 103915996881045) (lf 14966972619) (lf 13355938164705535475786)) (node (node (lf 10805813403) (lf 3424627) (lf 10805813403) (lf 10805813403)) (lf 106115557187741) (lf 123159866671304) (lf 1076488969238724782)) (node (node (lf 1026919682362613922) (lf 131954281152576) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 6644359235) (lf 123710025195727) (lf 138554170359994)) (node (lf 12684992683) (lf 128107132035269) (lf 108203214782563847118798886) (lf 3211553))) (node (node (node (lf 647215) (lf 3473751) (lf 647215) (lf 647215)) (lf 3825639465) (lf 12396716465226540220488) (lf 68726792478765)) (node (node (lf 999903581619609754) (lf 3416479) (lf 999903581619609754) (lf 999903581619609754)) (lf 9298010295745849426076) (lf 14832853195) (lf 132507192074449)) (node (node (lf 1035923583082487970) (lf 128657088397396) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 11953868503918762827842) (lf 123709890961569) (lf 141304224751841)) (node (lf 11879702699) (lf 113813212455107) (lf 57731273498665) (lf 3162411))) (node (node (node (lf 117110136283283) (lf 3539297) (lf 117110136283283) (lf 117110136283283)) (lf 136902151184553) (lf 6107603027) (lf 139104396091621)) (node (node (lf 6644080675) (lf 136350717116456) (lf 6644080675) (lf 6644080675)) (lf 11806208975238779568160) (lf 68725987057749) (lf 9445818463007429755056)) (node (node (lf 6789194545579406164104) (lf 131956697071716) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1026937276964839618) (lf 6913024067) (lf 3219847)) (node (lf 62126769446957) (lf 7315497035) (lf 66527500509225) (lf 3506485))) (node (node (node (lf 120407194837147) (lf 3441003) (lf 120407194837147) (lf 120407194837147)) (lf 33539064504365) (lf 121510599237781) (lf 62129856897071)) (node (node (lf 55528894341157) (lf 109963645616186) (lf 55528894341157) (lf 55528894341157)) (lf 141300197728433) (lf 139103053766813) (lf 206716307046456)) (node (node (lf 1053944579064430763) (lf 138555109113976) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 126457260597442) (lf 13134550210374361710628) (lf 3260685)) (node (lf 3557187619) (lf 8707854109071898132676) (lf 128108474212521) (lf 3457347)))) (node (node (node (node (lf 13020446866) (lf 3211601) (lf 13020446866) (lf 13020446866)) (lf 103366241058964) (lf 16040845519) (lf 13355938164155175485482)) (node (node (lf 10805813397) (lf 3252619) (lf 10805813397) (lf 10805813397)) (lf 139100906021045) (lf 1794139) (lf 62129856913489)) (node (node (lf 56627600613411) (lf 123158724870216) (lf 56627600613411) (lf 56627600613411)) (lf 13624713411) (lf 1843297) (lf 208915598770236)) (node (lf 12684992677) (lf 7969930299079227113608) (lf 131407277777095) (lf 3227941))) (node (node (node (lf 1695919) (lf 3440987) (lf 1695919) (lf 1695919)) (lf 66524816023593) (lf 132505178595529) (lf 68727060930637)) (node (node (lf 53330676293661) (lf 3539325) (lf 53330676293661) (lf 53330676293661)) (lf 12953575611) (lf 999920078253801626) (lf 132507057856721)) (node (node (lf 57727649128485) (lf 1736788) (lf 57727649128485) (lf 57727649128485)) (lf 117111478853827) (lf 123709622460577) (lf 141304224555201)) (node (lf 11745452199) (lf 129206375243971) (lf 66527500755017) (lf 3522861))) (node (node (node (lf 116560313417877) (lf 3424613) (lf 116560313417877) (lf 116560313417877)) (lf 33539064487979) (lf 6107586627) (lf 139104396091565)) (node (node (lf 11208532131) (lf 105565196386356) (lf 11208532131) (lf 11208532131)) (lf 106115691421857) (lf 68725718556749) (lf 811059)) (node (node (lf 8560118009301034123400) (lf 128658296356966) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56629748359235) (lf 106993846205060452603936802) (lf 3326211)) (node (lf 11216124835161333678124) (lf 6241755205) (lf 128108608659625) (lf 3440955))) (node (node (node (lf 120407194820755) (lf 3162479) (lf 120407194820755) (lf 120407194820755)) (lf 68723570860061) (lf 990910679573102740) (lf 13503521126143398363182)) (node (node (lf 95119098552483) (lf 126456320278586) (lf 95119098552483) (lf 95119098552483)) (lf 9445602264933595545776) (lf 139103322218701) (lf 136904835801273)) (node (lf 3020251173) (lf 44535120437257) (lf 130307766132901) (lf 3211535)) (node (lf 33538661834789) (lf 6376005711) (lf 136904835670185) (lf 3342661)))) (node (node (node (node (lf 1638537) (lf 3391829) (lf 1638537) (lf 1638537)) (lf 1556664) (lf 53331750412361) (lf 62129722712165)) (node (node (lf 14832345237) (lf 3449251) (lf 14832345237) (lf 14832345237)) (lf 139101174472877) (lf 52232909905947) (lf 13577312605488510992432)) (node (node (lf 11342766243) (lf 131954818023496) (lf 11342766243) (lf 11342766243)) (lf 46734143692867) (lf 1585320401457348688) (lf 1711436585126035516)) (node (lf 3288719403) (lf 8560262142083443753096) (lf 130857454854310) (lf 3211559))) (node (node (node (lf 1220629) (lf 3162463) (lf 1220629) (lf 1220629)) (lf 12416622761) (lf 132506252353741) (lf 110016382146554406048989228)) (node (node (lf 123705863954589) (lf 105564391079976) (lf 123705863954589) (lf 123705863954589)) (lf 12953575583) (lf 68725987057755) (lf 132507057660081)) (node (node (lf 89464347826477860678582280) (lf 125359358771296) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 125908377182403) (lf 9445746397716005126304) (lf 141303419248833)) (node (lf 16040452263) (lf 981897982156300482) (lf 62129454227529) (lf 3211569))) (node (node (node (lf 466953) (lf 3359079) (lf 466953) (lf 466953)) (lf 11584834534455804051498) (lf 46734814781461) (lf 9298240007368016167084)) (node (node (lf 1351717) (lf 125356405981236) (lf 1351717) (lf 1351717)) (lf 141300197744825) (lf 123709890978005) (lf 991351)) (node (node (lf 58827831894059) (lf 1884262) (lf 58827831894059) (lf 58827831894059)) (lf 6912794691) (lf 59930162520101) (lf 3482023)) (node (lf 132503030833321) (lf 14027432139) (lf 136904835915977) (lf 3277119))) (node (node (node (lf 1946378261) (lf 3375473) (lf 1946378261) (lf 1946378261)) (lf 68723839311917) (lf 990910679573102740) (lf 132507192090799)) (node (node (lf 125905692565667) (lf 138550948364346) (lf 125905692565667) (lf 125905692565667)) (lf 9445602263833815416992) (lf 8265136760400524181660) (lf 136904768684216)) (node (lf 4094042157) (lf 12101532530700077023240) (lf 129757943210148) (lf 3326223)) (node (lf 33538661720085) (lf 7449731143) (lf 9150634525732254580904) (lf 3408201)))) (node (node (node (node (lf 1417373) (lf 3539285) (lf 1417373) (lf 1417373)) (lf 1515577) (lf 62127843418185) (lf 68726792478821)) (node (node (lf 12819112095) (lf 3187075) (lf 12819112095) (lf 12819112095)) (lf 7084401006900703232156) (lf 12765570287955624935450) (lf 13577312604388730732592)) (node (node (lf 15503532199) (lf 119860995244116) (lf 15503532199) (lf 15503532199)) (lf 46734412161093) (lf 123710025212121) (lf 141304224653533)) (node (lf 4228243499) (lf 58829979607107) (lf 1908841) (lf 3424553))) (node (node (node (lf 46732801187861) (lf 3440993) (lf 46732801187861) (lf 46732801187861)) (lf 16711622825) (lf 1080987069898670284) (lf 132507057873069)) (node (node (lf 123156108132508) (lf 125355600674856) (lf 123156108132508) (lf 123156108132508)) (lf 1581121) (lf 51133398294557) (lf 9445818464107210014896)) (node (node (lf 92919941079177) (lf 138553498501216) (lf 92919941079177) (lf 92919941079177)) (lf 125908377247941) (lf 7181475939) (lf 1157561459784024256)) (node (lf 62125695688745) (lf 1679437) (lf 57731139051561) (lf 3375413))) (node (node (node (lf 155035032059931) (lf 3506535) (lf 155035032059931) (lf 155035032059931)) (lf 1548349) (lf 1531270608053633044) (lf 62129856929895)) (node (node (lf 55528894275619) (lf 136351522422836) (lf 55528894275619) (lf 55528894275619)) (lf 106115557171377) (lf 121510733455565) (lf 1693419988264484920)) (node (node (lf 96218878664867) (lf 1917034) (lf 96218878664867) (lf 96218878664867)) (lf 127007083520195) (lf 57731139018789) (lf 3227913)) (node (lf 1080961229026328744) (lf 15906513101) (lf 132506789388489) (lf 3440961))) (node (node (node (lf 6241394717) (lf 3482023) (lf 6241394717) (lf 6241394717)) (lf 95507501207548606221221916) (lf 123709622493385) (lf 131407411994799)) (node (node (lf 125906229469349) (lf 123158187999296) (lf 125906229469349) (lf 125906229469349)) (lf 5570601027) (lf 53332690034767) (lf 2072763)) (node (lf 7315365933) (lf 110514274869385) (lf 1062977070777794724) (lf 3490073)) (node (lf 11363464594523139899412) (lf 14027448519) (lf 61030211084331) (lf 3539273))))) (node (node (node (node (node (lf 1335443) (lf 3490125) (lf 1335443) (lf 1335443)) (lf 103366442524836) (lf 16040714443) (lf 13355938164705535475754)) (node (node (lf 10537361557) (lf 3473779) (lf 10537361557) (lf 10537361557)) (lf 139101174472891) (lf 136354476007636) (lf 1974385)) (node (node (lf 1026919682631049378) (lf 138551351017536) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 6644392003) (lf 123710025195679) (lf 2072701)) (node (lf 11879686309) (lf 128107668906181) (lf 108203214755541699262988326) (lf 3277089))) (node (node (node (lf 18120032302) (lf 3490135) (lf 18120032302) (lf 18120032302)) (lf 66524279119913) (lf 12396716473473078771788) (lf 68727060930661)) (node (node (lf 1318945) (lf 3441021) (lf 1318945) (lf 1318945)) (lf 1564735) (lf 14832853147) (lf 141303419363505)) (node (node (lf 1384489) (lf 131955623329876) (lf 1384489) (lf 1384489)) (lf 11953940561512800755778) (lf 141302345474257) (lf 141304224751809)) (node (lf 11879702695) (lf 120410416455883) (lf 66528037642343) (lf 3244331))) (node (node (node (lf 117110136348821) (lf 3309923) (lf 117110136348821) (lf 117110136348821)) (lf 1116998273120764072) (lf 5704933443) (lf 132507057823949)) (node (node (lf 2886000675) (lf 138549740404776) (lf 2886000675) (lf 2886000675)) (lf 11806208975238511067168) (lf 53332555767837) (lf 974947)) (node (node (lf 8560118009301034123428) (lf 136354743648356) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1026937276964864197) (lf 6913024035) (lf 3227907)) (node (lf 62126769446953) (lf 5436448837) (lf 132506789404901) (lf 3522869))) (node (node (node (lf 102814874558611) (lf 3457387) (lf 102814874558611) (lf 102814874558611)) (lf 33539064504349) (lf 119311307415701) (lf 61030076833871)) (node (node (lf 10773132750418941878306) (lf 116560715481146) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 106115288670369) (lf 123709890928845) (lf 141303956185305)) (node (node (lf 1053944579064422562) (lf 2031736) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 126457663250626) (lf 13134568224772871192612) (lf 3293453)) (node (lf 3959840803) (lf 1695823) (lf 136905372803273) (lf 3490115)))) (node (node (node (node (lf 4899282953) (lf 3244369) (lf 4899282953) (lf 4899282953)) (lf 846777897163456660) (lf 8781650092566125297862) (lf 16040960235)) (node (node (lf 12684894365) (lf 3375481) (lf 12684894365) (lf 12684894365)) (lf 106115557138605) (lf 52233044189259) (lf 62129856716849)) (node (node (lf 56628003282983) (lf 125357748158536) (lf 56628003282983) (lf 56628003282983)) (lf 13624729795) (lf 53332690051153) (lf 208915598639164)) (node (lf 15906218149) (lf 8560226109437932765320) (lf 131407277777063) (lf 3309861))) (node (node (node (lf 13825851550) (lf 3490139) (lf 13825851550) (lf 13825851550)) (lf 8120705081) (lf 132506252353743) (lf 68727060930605)) (node (node (lf 6510092321) (lf 3383707) (lf 6510092321) (lf 6510092321)) (lf 106115691405487) (lf 1810525) (lf 132507057856689)) (node (node (lf 89462576903014139050622984) (lf 123159932829786) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 125907571876035) (lf 9445746397716005191888) (lf 141303956250849)) (node (lf 12819226795) (lf 129207314784459) (lf 66527500754985) (lf 3440943))) (node (node (node (lf 270357) (lf 3457381) (lf 270357) (lf 270357)) (lf 33539064487963) (lf 1744981) (lf 139104127590605)) (node (node (lf 11476967587) (lf 109963242962996) (lf 11476967587) (lf 11476967587)) (lf 141300197744829) (lf 68725718556701) (lf 679987)) (node (node (lf 8560118009301034107016) (lf 131956831289446) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5302198343) (lf 1876069) (lf 3350935)) (node (lf 106114751783081) (lf 7315497029) (lf 136905372803303) (lf 3522875))) (node (node (node (lf 837756402579759250) (lf 3285391) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738221977645) (lf 120960776315028) (lf 13503516619794991923246)) (node (node (lf 99517145063587) (lf 128655343566906) (lf 99517145063587) (lf 99517145063587)) (lf 9445602264933595545760) (lf 139103322218653) (lf 140754200363224)) (node (lf 4094009387) (lf 12101532530700077023300) (lf 128108474179749) (lf 3244303)) (node (lf 33538661834773) (lf 7449747535) (lf 9150666052579048063176) (lf 3162439)))) (node (node (node (node (lf 630813) (lf 3424597) (lf 630813) (lf 630813)) (lf 1507494) (lf 62127843434569) (lf 68727060930667)) (node (node (lf 14832607389) (lf 3473785) (lf 14832607389) (lf 14832607389)) (lf 139101174472861) (lf 50033349713947) (lf 111225344864161882050265136)) (node (node (lf 127004935774371) (lf 136352864600136) (lf 127004935774371) (lf 127004935774371)) (lf 55530236715075) (lf 1585320401457348640) (lf 17249050861)) (node (lf 3288719399) (lf 1663051) (lf 1071984270166769830) (lf 3227943))) (node (node (node (lf 3557007381) (lf 3318163) (lf 3557007381) (lf 3557007381)) (lf 16711622837) (lf 132506252353737) (lf 132507057873125)) (node (node (lf 123708011454623) (lf 109962437656616) (lf 123708011454623) (lf 123708011454623)) (lf 12819325103) (lf 53332555816989) (lf 141303419314385)) (node (node (lf 89464347826477860678565896) (lf 126458870415456) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 117111747322053) (lf 9445746397715736690848) (lf 1157563659344281792)) (node (lf 16040583343) (lf 1053955576194228418) (lf 62129454227497) (lf 3244337))) (node (node (node (lf 1261038684136964104) (lf 3408231) (lf 1261038684136964104) (lf 1261038684136964104)) (lf 11584834534455804051482) (lf 51132995510293) (lf 9298240007368015970476)) (node (node (lf 29139809902627) (lf 126455917625396) (lf 29139809902627) (lf 29139809902627)) (lf 106115691323553) (lf 123709890977997) (lf 974951)) (node (node (lf 58827831861283) (lf 131957099724906) (lf 58827831861283) (lf 58827831861283)) (lf 6912860231) (lf 55531981545509) (lf 3514795)) (node (lf 132504104607917) (lf 13758980293) (lf 136904835915945) (lf 3350935))) (node (node (node (lf 6241361947) (lf 3408241) (lf 6241361947) (lf 6241361947)) (lf 68723839311901) (lf 778311) (lf 132507192058063)) (node (node (lf 125906229436579) (lf 1523770) (lf 125906229436579) (lf 125906229436579)) (lf 1597507) (lf 9298167940976408625308) (lf 1153058409375531192)) (node (lf 7315267629) (lf 12101532530700077006856) (lf 1062977070777794724) (lf 3227925)) (node (lf 11363464596172608782372) (lf 7449862223) (lf 9150666052579047833768) (lf 3424585)))) (node (node (node (node (lf 1679517) (lf 3359063) (lf 1679517) (lf 1679517)) (lf 35737953542185) (lf 62128917192781) (lf 59930565189709)) (node (node (lf 14966595743) (lf 3219847) (lf 14966595743) (lf 14966595743)) (lf 9298023808194401697964) (lf 12765561280206010400794) (lf 141303419363565)) (node (node (lf 127005338427555) (lf 123159530176596) (lf 127005338427555) (lf 127005338427555)) (lf 55530505183301) (lf 123710025179297) (lf 141304224653501)) (node (lf 4228243495) (lf 12175256455500821782594) (lf 62129454243941) (lf 3457321))) (node (node (node (lf 1243039680132513813) (lf 3473761) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 106115288703145) (lf 1080987069898670280) (lf 139104127639781)) (node (node (lf 1335331) (lf 126455112319016) (lf 1335331) (lf 1335331)) (lf 35738356162593) (lf 68725718605901) (lf 8892402629997261095088)) (node (node (lf 128105521160359) (lf 1835104) (lf 128105521160359) (lf 128105521160359)) (lf 954875284611965122) (lf 6778806339) (lf 3162371)) (node (lf 62126769446959) (lf 5436448843) (lf 66528037642313) (lf 3391797))) (node (node (node (lf 155037179543579) (lf 3539303) (lf 155037179543579) (lf 155037179543579)) (lf 35738222026805) (lf 12544200348022960848916) (lf 62129856929871)) (node (node (lf 29140078370853) (lf 138550545711156) (lf 29140078370853) (lf 29140078370853)) (lf 106115557171361) (lf 139103053766869) (lf 206716307161144)) (node (node (lf 129204227498147) (lf 136355548954736) (lf 129204227498147) (lf 129204227498147)) (lf 127007486189767) (lf 59930162274341) (lf 3178765)) (node (lf 1080969475564880044) (lf 14832738501) (lf 132506789388457) (lf 3473729))) (node (node (node (lf 4093878293) (lf 3506545) (lf 4093878293) (lf 4093878293)) (lf 95509714830349899919622172) (lf 136904298930389) (lf 1080995317913796814)) (node (node (lf 125906229502117) (lf 125357211287616) (lf 125906229502117) (lf 125906229502117)) (lf 6644342851) (lf 6510338127) (lf 1925339)) (node (lf 90673421238059478307651620) (lf 119311039013063) (lf 1892455) (lf 3522841)) (node (lf 11363464596172608667668) (lf 14966989007) (lf 59930565173323) (lf 3162443))))) (node (node (node (node (node (lf 1597587) (lf 3408207) (lf 1597587) (lf 1597587)) (lf 103366442524820) (lf 14966972615) (lf 13355938164705535279146)) (node (node (lf 12684861595) (lf 3506547) (lf 12684861595) (lf 12684861595)) (lf 103916399665325) (lf 136354006204616) (lf 62129856946257)) (node (node (lf 1368103) (lf 1572928) (lf 1368103) (lf 1368103)) (lf 97322144410151951708749891) (lf 123160269275294) (lf 68726792364093)) (node (lf 12685025453) (lf 128107668971721) (lf 108203214782563847118569510) (lf 3457315))) (node (node (node (lf 1433759) (lf 3359067) (lf 1433759) (lf 1433759)) (lf 8120639541) (lf 114912858317001) (lf 62129722662989)) (node (node (lf 4362346525) (lf 3473789) (lf 4362346525) (lf 4362346525)) (lf 35738356244527) (lf 14967070923) (lf 132507191877809)) (node (node (lf 31339370061863) (lf 136353669906516) (lf 31339370061863) (lf 31339370061863)) (lf 11953940565911115702338) (lf 123709890896033) (lf 141304224686305)) (node (lf 12819243183) (lf 129206509478091) (lf 62129454243913) (lf 3309867))) (node (node (node (lf 98966516703378) (lf 3375461) (lf 98966516703378) (lf 98966516703378)) (lf 1531963) (lf 745555) (lf 132507057823917)) (node (node (lf 3422871587) (lf 1376296) (lf 3422871587) (lf 3422871587)) (lf 11806208974138999439392) (lf 68725987057741) (lf 974899)) (node (node (lf 8560081976655523119240) (lf 138553766936676) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1630279) (lf 7181459523) (lf 3260675)) (node (lf 11215908654132681343016) (lf 6241787981) (lf 136904835916005) (lf 3359035))) (node (node (node (lf 120407060603027) (lf 3309933) (lf 120407060603027) (lf 120407060603027)) (lf 68723570860085) (lf 121510330671253) (lf 61030076833839)) (node (node (lf 10773348923201055662114) (lf 123157785346106) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 141300197695665) (lf 139103322218709) (lf 141303956185273)) (node (node (lf 1417261) (lf 2064508) (lf 1417261) (lf 1417261)) (lf 1646665) (lf 13134568226422339960868) (lf 3326221)) (node (lf 1378133375302656034) (lf 5436465227) (lf 136905372803241) (lf 3178821)))) (node (node (node (node (lf 145140367032329) (lf 3342673) (lf 145140367032329) (lf 145140367032329)) (lf 12819308711) (lf 1712209) (lf 1071986469458493610)) (node (node (lf 14832378013) (lf 3408249) (lf 14832378013) (lf 14832378013)) (lf 106115557138589) (lf 51133398278219) (lf 62129722499121)) (node (node (lf 1324083581899038754) (lf 126457259802696) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 111063963566275) (lf 53332689952801) (lf 1711436585126035516)) (node (lf 15906349229) (lf 8560262138234951729288) (lf 128108608413863) (lf 3326245))) (node (node (node (lf 10403094675) (lf 3277149) (lf 10403094675) (lf 10403094675)) (lf 8120639529) (lf 123709085556937) (lf 68726792429645)) (node (node (lf 1297089473536073756) (lf 98967321215016) (lf 1297089473536073756) (lf 1297089473536073756)) (lf 106115691405471) (lf 53332555817045) (lf 141303419347153)) (node (node (lf 89464347826477860678582308) (lf 138553095848026) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 117111747289283) (lf 8302034753247350751392) (lf 141303956250817)) (node (lf 16040452267) (lf 120410416439491) (lf 57731273269289) (lf 3506479))) (node (node (node (lf 172041) (lf 3506533) (lf 172041) (lf 172041)) (lf 34638576115755) (lf 51132995625029) (lf 139104127590573)) (node (node (lf 11476983971) (lf 116560312827956) (lf 11476983971) (lf 11476983971)) (lf 106115691389105) (lf 105180088500219139439820828) (lf 1666396739890462770)) (node (node (lf 1400875) (lf 136354877866086) (lf 1400875) (lf 1400875)) (lf 56630151028807) (lf 57731139264549) (lf 3416479)) (node (lf 132504104607919) (lf 7315628109) (lf 132506789404873) (lf 3244349))) (node (node (node (lf 981886983818403986) (lf 3309935) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738221977629) (lf 118761551593620) (lf 132507192090855)) (node (node (lf 125905424130211) (lf 131953878499386) (lf 125905424130211) (lf 125905424130211)) (lf 9445602264933595480224) (lf 139103053717709) (lf 140754200363192)) (node (lf 7315234859) (lf 12101424440460528091144) (lf 130307497435301) (lf 3260687)) (node (lf 29140480991253) (lf 5302214727) (lf 9150666052579048063144) (lf 3342663)))) (node (node (node (node (lf 630829) (lf 3473749) (lf 630829) (lf 630829)) (lf 12752191654) (lf 62128917192783) (lf 62129722712141)) (node (node (lf 8117414157133615939732) (lf 3506553) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100905971885) (lf 12765570287955625001034) (lf 13577312605488510795824)) (node (node (lf 11745435815) (lf 138551887888456) (lf 11745435815) (lf 11745435815)) (lf 55530505150531) (lf 1585320401457250336) (lf 17249050845)) (node (lf 4228259887) (lf 58829979623499) (lf 127558852591782) (lf 3375401))) (node (node (node (lf 5704491029) (lf 3375457) (lf 5704491029) (lf 5704491029)) (lf 12953526441) (lf 1008921229322191048) (lf 139104396091627)) (node (node (lf 123708011454621) (lf 116559507521576) (lf 123708011454621) (lf 123708011454621)) (lf 12819325087) (lf 51133398294605) (lf 132506789224625)) (node (node (lf 97318121824421) (lf 128657893703776) (lf 97318121824421) (lf 97318121824421)) (lf 125907840344261) (lf 9445746396616225063072) (lf 1157563659344150720)) (node (lf 1450033) (lf 1053962173398221003) (lf 66527500738633) (lf 3309873))) (node (node (node (lf 1269787) (lf 3424615) (lf 1269787) (lf 1269787)) (lf 11584825526706189451290) (lf 1531274456545771588) (lf 9298226494919463764140)) (node (node (lf 55528088969251) (lf 128654940913716) (lf 55528088969251) (lf 55528088969251)) (lf 141300197744817) (lf 139103322218715) (lf 2039929)) (node (node (lf 10994520702001000833058) (lf 136355146301546) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12027736546106405347394) (lf 59930430971973) (lf 3547567)) (node (lf 132504104607913) (lf 15906480331) (lf 128108608430249) (lf 3375425))) (node (node (node (lf 2214830101) (lf 3441009) (lf 2214830101) (lf 2214830101)) (lf 68723570810925) (lf 974943) (lf 132507192058031)) (node (node (lf 99517413531813) (lf 109964048269376) (lf 99517413531813) (lf 99517413531813)) (lf 4765294659) (lf 1826911) (lf 2072811)) (node (lf 4094009381) (lf 114912455614661) (lf 127558718357668) (lf 3408153)) (node (lf 11363464596172608782356) (lf 100949364644900102929465414) (lf 9150666052578913616040) (lf 3457353)))) (node (node (node (node (lf 1679533) (lf 3408215) (lf 1679533) (lf 1679533)) (lf 4362543157) (lf 62128917192777) (lf 59930565189677)) (node (node (lf 12819095707) (lf 3375485) (lf 12819095707) (lf 12819095707)) (lf 9298023808194401697948) (lf 12765570287405265141786) (lf 132507192107217)) (node (node (lf 15503515811) (lf 125358553464916) (lf 15503515811) (lf 15503515811)) (lf 55531042054213) (lf 123709890961617) (lf 1153060608667254972)) (node (lf 7449468967) (lf 12175328513094859710530) (lf 66527500755045) (lf 3506473))) (node (node (node (lf 99516339626131) (lf 3490145) (lf 99516339626131) (lf 99516339626131)) (lf 136902151184565) (lf 1080987069898653896) (lf 130307900350669)) (node (node (lf 2617548835) (lf 128654135607336) (lf 2617548835) (lf 2617548835)) (lf 35738221944865) (lf 68725718605853) (lf 9445818464107209818288)) (node (node (lf 101716705222821) (lf 126459138850916) (lf 101716705222821) (lf 101716705222821)) (lf 1026932878649893058) (lf 6778806307) (lf 3187075)) (node (lf 35737416605737) (lf 5167996997) (lf 66528037642281) (lf 3424565))) (node (node (node (lf 87421711769747) (lf 3359083) (lf 87421711769747) (lf 87421711769747)) (lf 35738222026797) (lf 1531274456545656852) (lf 62129856929839)) (node (node (lf 55528357437477) (lf 1474612) (lf 55528357437477) (lf 55528357437477)) (lf 141300197728441) (lf 121510733455517) (lf 1693419988264484920)) (node (node (lf 837765199746654370) (lf 138554572243056) (lf 837765199746654370) (lf 837765199746654370)) (lf 127007486173379) (lf 13134568226422340206660) (lf 3195149)) (node (lf 1080969475564880040) (lf 15906480325) (lf 136904835899593) (lf 3522881))) (node (node (node (lf 6241361941) (lf 3359091) (lf 6241361941) (lf 6241361941)) (lf 106115557187765) (lf 136903762026697) (lf 1080995317913796782)) (node (node (lf 810742502202319010) (lf 126456722931776) (lf 810742502202319010) (lf 810742502202319010)) (lf 5033746499) (lf 6376087631) (lf 1925307)) (node (lf 11879686315) (lf 119310502125705) (lf 61029808136231) (lf 3162395)) (node (lf 103916265447573) (lf 16040730831) (lf 59930565173291) (lf 3244363))))))
set_option maxRecDepth 524288 in
private def p2446676 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b0a5a7c53b0ac11db63b68024969b2b2c36c49f393e61b625a5c5bd16862d2650e86d8968f17142b84b458b861b8a3a8c0ad0a2a1d44371483f908220fa5a1c6150e11162e19985710b160c3a5a0cb370a292cfe3088572967b096c3864b3b84ce1c3259cc6d316252cde5418836966b25b43128aca966722b44394b31943620e2597c6f304721ce2596c65b165715042c04b2980662ca23aac755107d2ca6188846e964f03844dc4b2581c2158a591c6110abd2c862de8b1b0ea21b6258fc0ad0a292c7601c81f89637107c28948579126215a58cc039156a1b7a3aacaf50eaa21f258bc81f1146220258ac8390a292c4e11680ad0dba14543a8c75111212c460e28132961f07143494b0d84b607d2585c44108ad2c2611d8a0c941f046c507476984821bba39fc73f0ed20092583ca8d0ac12c164d085609607047c4e24b01823e166257fc11f0b2d2bf622084588fbf1d3c0fe47578eae1f7a57dc0ad001a08a402a497592ea212a57cc23504092bde20f869095eb107c34d4af38da2167c36c4af184620bca577c22f0dc52bb618e855e95d711244c64ae98b1a0862573c4ad062211c2572c61b0e152b8e222898a95c314ec30e83210abd2b7e2e687210ddd2b76019820895b700dc4c54ad98a76184c2d8855e8ed71dac0124ad7806a07da517c039145d2b561a885848e87043c3c987418e861d02569c22103c209740fa4ad1820e278a567c03903f91d763ae8018959b089c51a4acb92ee2242564c441158f00e422c4ac58da61b62561c5b715830c7c2af4abf844e1b7255eca030abd2aee1a88478956b2ad444b4ab980722ade4548ab5940e1162559c2710e192ac618f8aaf8abe213422b4aad82a2055424c849700b22aae1cd839713152aa64fb85608ffb226c3fe429f86160f541a1429d853e006c14e4a69886629a2553c237141b046c0a54295852a2832552c3db07b215c208ec677023a164a551c3e1004213b432b4aa187ba0cf254fc3dd06852a5e54b8a9f116a16d44864a9f8b8216cc45d4a9d923216ec4a44a97952e250a54dc2231533003402a4a97922616ec46044e189c6138254ac291040d2a4e1ae85909523075c1754a8f844228d2546c9a10db12a2e52186d88fef21ec3fb4a898c2215c2543c4f90a292a164fd888e903b041c10a47598eb2207423c482191262082541c8ad10392a060e281348fa726f4423476f8ede21b43e94a7f8da615042d28a7d86a21602509c23d142520ce44d88328ee709fc102474d804a1d343b94a7b883e145a53cc2a51459204e40988a3107129de366845a94eb08d43794a738c8a0082538c89902621e863ab87a08f37224c3cd4a6f94ce1c32536ca03137529ae19c857094d319143614a4d8c922932533c9750f7d29964ba881494c714e42c24a618556084a52fc11b0b25297608d8a0894b706c401647518ea220ea52cc5cd0dd9295e11a86f094ab1ef43ec4a53820e2712528c23f0de11ef645187bc949f1fcc424c8a31091293632580209497225c3bdc8410ef529262f286ec948f0ce42bb4a45866a11a2521c75111211dfe44d877e9483224444987da947f17ac4fc4a3d8c4a16744dc4a3b86660e8c1874a398472084a3a7c7bd0e9e28de4478a358da61b72519c2030af128c619d8020945f110422d4a2d846a084a3cec2610e191d4e3a9879c94571b3c3dd88ad10fd28a61978468944f193c0104a258baa288e12186ee944303340b04a1f8e1a28764478a1b9146228250cc2330425285e11f86ee942b08c410949e793ce1e72509c1d705e528463de874f111e1b72507c23b04291f163ab87c4941b0a4c0104a0b911e228c3de81f8941308cc10a4a078eaa2062502c7250de1280e22d884d909a21ec40b4a0183f227fe40c89fd90821f0a4fdc8a3102527e612086f293ef265c3e049f581f608124f9c58113e326f444649ef9122224c43b49ed89661c324f5c34f0b0127a63fb89e790f622524f2c2390429278e15282188f2b222c3ca49e18e4a277e11c86ee8f8f1d643e349dd846208524edc2390de127663fc879e93af171c37649d5912e0dc43fcc7550ff1274e23f86ec93a30d5423c83f50b01273e11f89cd8e5e1bba4e5c6d5088e13fc1aa847893930d1c2cb49c78dbe267e4cf87bc938b08d410a49c38e5a1bb24e0c3550a8219942c049bf83c2099c0fa49bd915a214a4ddc31f0ac526e629c8560936f0cec23289b5841626ce14789b1851a00824d7c19302ad26b62bb857307be191c01049ab8aee15cc1ef833c935310244d149a78a76184c30249a58a76186c301485f915a217a4d1c1b50059182e29d860a8f2f214c4568796934321244cfc8a3111d267601c88d090b321ec42c489d913a000a4cdc03308b126660698578932f1d4c426498981b626223a0c741000526562bc85710bc203fa4c9c03903ed262600180e31311138627080208ed71dac4c8c0190ebf1d0c3af498f8cb6160a4c6c73f0e7a000a4c5c0031313006439e889b0eb9261e2d88560930b00942108769113620224c1c5a50db12606312897f84e21c2a4bec6d50b0125ee1d7830e913b00943a0889d0ed525e63b5802492ef1c244bac751114925ce2d289718da21b6a4b7c11b0b2d25b62d886da8dc31b4c370496b81f615da4b4c969128a253c2ce895c92d325a449f85a5128525a62cf85b11299) (ReplayFast.packedGroup 6 0xbfe60d893112ce0bfc46f476381be097c0df81510ec50bfe22381e1186a1eac3d787a9162e211c3dd87e3118e03846198c3d095a2ed424b8499155a059c1cc82ff072e01644c887610e8a25e408480c8987b210448380e104462e6412d82390e3e1bbc308859b0ac130761118c1d173130ee25a84b10eba098c1118b98987311fc61bc5d30dd930d629d8c338dee256a618c10d02162272614c22503c2110425786dd111e223444b89fb10062a0c41f84791852144a617c3250fd7000c3f54c258a923092614c30307d2115c1b483c51851308e61188f4985b07844014c2b8fc2217c55686048ec7187c3b14c2391be24ac611894898530c943f387ed131a15141ab4c27820e04ca611c931118e306c49e8443095e309c40f883908f2144c11183e901c2110c614853d0a7e308c408881b0fc21f1424c8497173201641de8c1c984714fc29e853908ae0c7c6114c29888607843d78a071591309e25789fb159130961f78c2386ae000c3f74c218982307e19084568fff0e7c3a287fe983b098c4c5484184ba210260dc93d09f224c260cc41d082e1daa60bca1d15c93056022828f040d304e117800d0269304649e84b31261303e4a485b9118d303604e80ba9817194c010833b0af130262e785908ea316e43a84365880e0d924fbc9f7180f256c30d8948980b256c4b08953170b196c30149f792b6228c4a44983973a186c2af48ad92b62524483826115c9228e29d855e910f221c4aa861b1285226e20f8b8491270cd41c5488b86560e2a444c5b50b7e2512443c6150c4a2502442c46f012611a243cc00510f1220e133862510f6299c3854881803a01b2413c0cd104d21fe2df86e090f703844df4879808621b6104820703160402422c47f0ba61bca420c1e1043a03840fa483588fe20b62ef86f2905302b411482c6904f060407f482581be26e2403c8790d3520162d189f68fab1b444c140198faa0062001c7d500051e3e3ea878e804b20d40124749906a1d223a5c86d0e951d1e43687468e8b222c3a2478b91161e2a3bac88b0ee91d6e445875a8f47226c3d1479191361e423d6c8930f59200e45188808fcb228c41447c991461f223d5c8ad0f551f86456882682fb1f840be47cd8fc21f323bec7e10ef90f4642083d08ee321043b847e3908220b23dcc84110490c1e43d83068ec721ec3b140c990f60322367c8890d9d1ebe44386ce8f5b220c36747ab90fe1b3a3d4c8850d9d152e422854a87ef201c1fb43d1900a0f423c3c80307a10c1e3f183068ee31f9418341e78f72079a0d0c7af03411d9e3d681a082fb1eac0be47638f5205f2064c787019100963b8802480331d9c00c47618ec200623a5c7630031000e3a580028e931d2400147478e8e000a3a2c74500052dee3128b7a8fa714e43e94ab18b422ac24e8c6d513a12dce2d38b729633089c58c4a7f8cb629fa5ebc5e114452c9e2d18b268ee708fc3b949af847a2f5a0b4c169135d2e6e1ea8b9a98072e944984c018bc21bca5ffc5390a86151439ec00301ce1cf444d878897fb02b410f82c297f7121c2964bf988160ff436043ff8d760ffc361486590f621925fbc8a10db92fd609d838c97e7290c36e49c9820e27223dfc8930f7d2186451886097e3020c1764bef866e15d2450c8a1111d18ee31c863b00412cae1a88b2a97db0dcc1ba82f7064d2fae2648be984f21c325f3c03504f207da5f2c07f03ed1d9600c88350ec92f8e223847897c31854385491b8966246a5efc31106d921e643c887b10791dbe3b780248ebf071c00c875f0f652f7600c83230ec21fa644587e897b712cc38448a1914622843854bd987ae19525ebc0fb0ee52f5604c8083017527c64f886d897a7103c1c54bd18bc21bba5e7c25b0e152cce34888539666214a5e6c23714c12f2e223891a97931ccc21a86c0978f1a4c3858bc5943621d2539c3370ae1194e3238a728ca3194400f86528fdb226c3f64bc38ac2159c29e83229783046c1084bbf8b6a2c3a5dec8a51076132438680790a292eee1b083fb08121af25dcc2b713512ede12c86ff035e05825dac4f109de00825d9c4eb09da00825d8c4fd0a2e2ebe1f48478975b007400f829a9757028415c4ba9883e196c2d386150d212e9e1048205012201225d2c70111e92e8e476826112012ac629c8ab09743179c3b44aaf88862aba440c8810d9d2e7e52783708af717642bd49f781c227dc5934b9d8a7214ec4a549f793ee07d25cdc30b07691f4e2c087d30abd2c5e3678b1708f121ae44d886a973307840fa4b9788ae21342b14b718daa2dc25cac6290ac12e4e22c804d0a292e4628a8b8f809a2bf25c6c61b0e112e2e41c8b1e92ef071434d484b8abe25dc4254b89914a1c225c3c59d0abd2e160068372970700e44548a0715f92e0608f821896ff189418f8b7d8e12299422b4815912620525bdc5b30e1225d42b04b799126212a3bcc8930ef12c9629c85a316491fd644987f496ef010c1034b7581f615e25b9c5390c4a2b025b8c4790b02208e42c882296df2d8c3ee4b6d815a0b0a5b5c0ad05892da652186e296cf0a941084b658b8e164a448c79d114a224c448822d0db52d8e43d887896c30d4420f836c96bf13e458d4b5d8b7a2d6e36c8b59950a115a5abc5c914d52d562ed8a6a93fb03ec2e58576903320644fe81f696a7184c5a74b518bb6)) (q (ReplayFast.packedGroup 6 0x9543e487d884cb07841328be495af07841328ad68dbb089436e899f190d2db61128ca682df05bc46f441388260d341b94a118c6220920d0c26116d905be0d0816f118e088c4638c11167622a441f88a514861efc49e887b12921b744b28c1b14222c7c4834a1193be177c2ec89191636258248dc4c31235155e0f082670972155a193c9910ec21fa41934557967622943df899282df231c1118c9f118e24f424581e10342099c2ab8c8314221eec3e287c7115609541298b3b02de1c2a508c92b1422259464181e104ce07dc43d8949105e229444f88a90fea1f1c41f8255199a32aa417c26703c207dc0198c83167612b4263846d08e211fc1888919001a32c42248349105e07846624a1194222fcc65ccccb16752fce13381e11906131c5f987cb1989155e64f88c7127a122c0f081a104ce0c044b28557114a227c45487bf0fea1f1c41f81f710f625246668cc7197133362638ccc997307843df88c7173203541318cab0eca32c412b87a7033605642a38cb8999b00cc4958ccd08fe246420c804d0a313196667837306a231944a94ccf8b3615da666c46f06220ce448c800d083233322abc92b118e0c044b2848b04ce2cec5f5870b098e18043e087bb0f86265c3a987f715061dec2ab8623164b1bf44ad4557925626443b087e9164a11fc48c800d064e0a9c0ce8197120e04cc2cd89de864f333c4bc8413069a0dbc23c83730aae0bec193436f88260d341b74ccf89fa25e2592c4ad08da11a45928033062224640068a9b0a2233361ba859b0dd92c962348311196630dc4a48b2512a532de29c85a30ac5180625681e11732098c0fb80d50eca00cc3d3846d08e211fc1888919001a32c422483490c0232ac12b882f8f961fd4410836f0a1a11e2300c19b02b232dc30087710f5d0c066658b3b17d612b42638a1104ce24ac4e3894903c207dc019847106220ce436e8919111e22542e187f7196200341b883030602200a267c4cf0e9620ba665cbf3114932a650881f682df131c0b78ca899931f2412a4c8383c2099c5f588a5113e1efc3e38c82998f2fac5338be6998b32ac12a4cc3915220fc28a4c57898e315a660c9750e1532fe2ec89de997b07543614cbb8826145a65cc4490f5932de2ff8158996b0ce42ba4cb3867211a2658cb9904c632be06a898a995b0ccc2344cab84c632a63a5878100b9329e5088c68993f068449e8c9f118d329637e8936994721643d44ca189862e0e5c18b3a993f088c2618b3b114a1efc0f08267132532763ae8c9b8632263264cc03700a9325e1f98478819f033c0af4c9590322bf2649c199033e04ba648c2fd1005323e1888578991b0c7c2b34c8b8d261a440dd8c189913087c4594c8783c2099401d81f6990b02741774c8383ee01cc12a4c538aee15c40658c529903017412b4c7f8c6a31e263ec6410af131ee006837498f317142b94c778dfa256263ac627083a1a424e3c0e10b72271c5cc4c7381c2159a0d0c1a110631be44b344d1803220c42684c718b9215da637cab50db931b6337859098d71314260899098d30894131c1e104c5114e0fc86c908a6158a633c0d501ba2b8a500c03914022b1a632c5c70aed1116222898c98c7170c4864c618a8e317e225880298bb1cfc3f34c5b81a62b4a62cc4b118af10642894c558aee15c4629c18d01fd30a6552843697270714160426384c603740fa4111826a04cc05f81108fdb1fb43f342ff889622720d0c2ff0342259c2a68c1b1726259449e88c7125624c461488de98a308bc51a4c4d8cb21642612c81308ad1d663ac888c9727306c49e892b1262237c257844103c2313437b895b184a150440187ab107220445c94c2583c224ac220893d095e1bb4241803906ce2bf44088a830fc21eac23c84970a8e3092627c31101a615da1f2cb3716350f4601c84af08b1068617f83e512ce306c49e88c71262237c0f08447189a06844a986f712b6150458b835113a624620d0c44703c231344ef8907043a0974376847f123202b437b895b189e1de43df88210f5a2a6c5cc84790a8e152401a80d301ba0d1c1a68741131a15dc2b9875d0e92165c4bc83110c2212c41cb84190cb2041c15381b902a60f440d04c4f815a09743ed883b17fa20a428a8517054e06fc25a84b108261daa626c5c70bbe254c48c8351162e15046194c4b8a8231261a88b70988f177c3764c45838a08741604c3b88120d823a4c5c70b21152e2ec857287cb0bfc4b388df0a9a306c0f08965127a231c4988225088e1b744478895111a225c3de880316c62a0c41f847906060f9456980d301aa1d2461d8c4312b6152c31e83510af230f619c8918987715cc2bb86110c860ce44b089190b7e1fbe0e28af487cb111c0f088c7044a24f436e888f10062234541847906060d1c44b883f112a2d8c3de890718661bdc2a0854912a6310c61e896112a60d1c2c8859703661a041f28003800626343f78357163612d42588c3b01ba1d72620c30307e6310261ec6430ae616442cb80cb1879310e2a089530606166c2e285c912c224641a68b1b083e12d42588c410d221a6430c81bb0ed531062a4865f113930fe199830e987b190c33a85730ae203fc19c833b03aa10dc3614c3587f610da17fc2ff1291308e12e8bfc85ff091c61182ff12ce237c61a893103c2111c3d5888d12ca231c3f1c2250db9) (ReplayFast.packedGroup 6 0xc544c54cbf8e5e32fa681c46d08de025451849b1982a26c24c7c541131d34062b5856d07c533fe2dc86da99fb19bc2c94cfb88fa276a67cc31108d133de1888b4699eb0cec5a34cf3886614da678c443093133be44786da99db075435f4ca9807232a24cfc99f03ed05ae060816b02b107ee02881fa99d316c445d4ce78186039a66dc89f0fc2125a3e6c7cd1155335e50387ae999f06f41604993843e264a661c441116d32e61bc8309067d32ae2da8b52991f14c429b83fd087131c639889da96a703845a949ff93fe116a635c731188f12046234c67932e1ea2632cb630d21289e3268a269883139c2364be788f6139c6594be5826a04c40ca81ca972315044014b8f893e125c02c84b713152dae309855e957f00e422d40038006237a523c5810d9211e2433c5cd0de520de300882f0eba131c3158708905f1324403c26b0e191f8e0e0869a8e3720ec5de8c570eb9180613484c18c5a1c2a20cc515102a2e3a1e1c815107e2e42193c199033e04ca182c1790e150c061148b6a84c71514085858282df0c2c1ea833e800705bc46380030446231c180896504c62524441887b12c21f1439788ab167622b437e8c1084c7231c180896504ce24f413187c10f761f143de87f7150622ac3ec8b3b17d61c2c256893d098624ac6698919098e099c463800d060a068441482a7037e0c9a182c8c7127a130c4958611095a241c3978961060a11fc37289190ae21704673430588d232cc67385c11231098e463826703c21f8c13188c7060225944df80d303c20c1448c893d0786241c27c84fd17ce02b426084c708322cec59885188983335c6558979054e2f921e1c30112ca26fc0698305123224f43978961083e170427c84fd001a0f0c59d88a50fea339c63243c383c22f9c4df80d304ce07dc01983051232170425684c708e2335c67389790fe61fe40dd8a1b10fa2bd4300882e84c7231c38283c3120e1ce434288c7060225944df80d304ce0784182891904c6153449e8be7015a130426387651962219c224834908f22c5c40f8547143618cc38544c199862cea1e1c30112ca1cbc4b0830112ca26fc069826703c207dc01983051232170449e841f19b612b426384c908e2339c3f88cb1150630f2182c5df148d0c0649e822519720c02001c8c7127a05bc4b380030e4a1c84483896104ba071438d893d118e1c94483872112c2071412e83c3118e1c94483821d04ba07840fb8033127a0c14390896109821f8e671892a8983231c49e8ce909810c164638725120e1c844b081c504ba0c1438dc94907862102182c8c70e4a241c3908961038a09741e183051256231c392890704ba07846714305918e1c94483872112c2071412e830507871ef43ec8828860b231c39289070e4225840e2821d04ba07840fb80330e36130425684dd12620c140558abf058e1d5c4214305843a098c0e2825d0fc60c1441b87d70a260b0420b841d054e1daa182cb9901a607843f084970f560c146588573083a0f0c2cd88070a251f8e10e825d038a112c658841d0a26210c3ab88288e371c94483825d03c2231c10e81f700661c844b0871b098307142388339123220a42e087db0fea339a001c8c703c22594112800312561f8c44787bd098225240708b1c8983259c463896500061f8c44787bd125607840b784c10e52241c12e8ce28983259c0018c41127a231c4b287e3112a2d8c44788610f7a27ec260892a96db10741e686908dbb034c64744c192ce231c4b085bf0dba2db411281e118ce00e40fc80d3191e1302633c8c703c2184431e803912b625840fc80d309820c4463584590d92319c18d83bf123231c46024c6b8a1a31ac34883f5198b197c4bc4c41988205ba645c44308ad310649e88c712ca24ac3f1888f13f61ef444b883f1881310e2a3874498831b7411281e10072338c0fc825d0982241c39489610b7e333c58c89c7895e33aa001c967198a24f4463896512ce05bc0018729138e241a61ec34919bd2afe055807f0a29271e112825d138e25240f08abf162602b45b6888f112a223444b88990f7a1fdc541883f0eae2b4c0fb8ad70a2e0b0c4148033078e0a9c0958c3d1962335c2258bb112f1000e4b38cc50005307601984708007231c4b2822512c216fc36d888f0f7a225c41f888d12ce24f40f08c1d129203840fc86f912622a0c0f0844708f21eac29e853f0a72000a60ec93d118e25844b285bf044a1b6c44787bd18d2259c676888f0f7a2b5c44a87f719ce22345418b63111e1ef40f086f712b63184223847918861eac0698549183a310430b8c8a97db00343b087e917d9310e44b883f111a2a0c44a8b63088e11e43d58c430aed33b64b38ceb8df224c2674c4dd1835339e188833919aa246261ec4ad089a13441e583c708e231ec61e4ce58ae615e42ef833c94cf299c59d4ce38446264a670ca6703ed337e224847899bb0704316869299b72cec598851299b3110423c4cd784462b5c1318990988b09746224c5998b21daa66ac41f18f5334e23f8cb299a318d42b84cb9898632e2667cc67089e107428944c188be116c2608c66999b17143218572994f12d4653404d92ae14ec4a24003809a2ec40014ccb883e2c6c03d8516998f106c30b8690998b1be460d4ca780b2126264fc00d06e1320e28b83c70a292fce042802f008d2f960f0825d17fa))) (q (q (ReplayFast.packedGroup 6 0x39ee11e82049cf3171c3794e77819a040273ac31f01a6117c019820c9a4309c469088a50e1539ce08982109ce30b0c1638197039139be16182c71322065c3d981c88fd71fac1914e6d800a032c5d34e6b863e39a6261884a9bf737ec3364e678b6214ec3098b069ccb29440234e638b76003411480ad038a107c28b883b107a1e6c3fa8b63026a31ec2ae8af482eb05d40bd82c69cc31ddc02a4e5f8a72160a6c6c21f1b19397608080cb1389396e30d853b15ca158472cc25b01a6081272bc0cb020133fe1158cfe9cab18a43ae4e5380f60b0a728c611179d393e2208b5a9c9b09d4725c4cd0e1937560de8dd49c93171c3774e4784e618b45fb4e458c5a1c2c0b986929c8708dc5e04c9787ea325a720c0f504152a062e0800d04522a0271fc32500b60be424e4b4d8c4a16c45a64a898e120c445444e3d94ca35a271dc0d3026138e6130870a9c6f01241054e3587d60fd43484e338b7a1b624b7c5cb12dd38c61118d289897169c6254ca98b6e0c7c53f4a77844e32a401c8a76827b086409e821294ff1b644d0856293e31b444f88a7e9c5f186c2b04e2d891211a2715c80b084538a625c8b42909718944254b7d8c2a2df2713c4c316852b062d98ac09c4b2ea4261887514362d0a711c41f063e1a44633855e9c430d443e94e1f89ee38765418aba9c370c7c4254e19914e1c2270bc5a7189138561138b9883cf1d1c0f34a2186c21642174c3110ae1068e15582310036384c042808b04b20ba437f81a314420812709c231040d38460eb86ba955316ec0708aa91081383e2f38e0d84761bba705c6130c05382610a8d810425381e0498aa11c0b001c0244dfd841208140488dfc9c070814700c287051200826ffc209040a15cc2bb809107be37f60c780209bf71d344384df98baa27e26fbc7090e1a18ac135875c948f26f45418a469beb09040084df380220e32560c613158137c61f08095004137be22587449bdb12ac3808099010601b26f5c71f08e237a62b7820a9bcf10d423d852c9bcb17446f1c1190b252bb63178aec9bc31cbc0ea82ea9bbf1ca40eb86c29bbb10d4399853690d3164c2c8835b023e002a319c01910d218ca6edc5531a3525b64b689a115b137661c28aa09baf0c7c55e4dd583861daa66fc2f719bd374e3f3832498cb319444a4dd18da6373e6ac8ac49b9b021c0364dcb82ca06426e1c18102bd0b4614882d11b85372604582ee9b8f023c05d4dc5820208126e1c08b040d0c060e283009b83081c1058241020126261908319131136fe4e8835307421dc26ddc9b9104a36ea649c10d1926160a6dec0df1b77035c4c54db9846e0aac5e04db781b6078c0fc4db58bca367a6d9c481186d36c6542845a93ff00e44ff4daf8bce1bd267dc73119f52cd63698b349b5b179c4e14a6794ce26fa6d5c80b1b53003463d8d7106e1369e2dc86e29b4b16c43714da38ba2297a4ffc5bb063e280c4ff4da18e46367e24086ec9b3b065c4bc426d84da038c0fe476f888e13e423c42a98ede0aa26cdc5a306a20c7c64f4d2d886a34b2402c25d03c220126ccc4bf0e19365e13c803503f936560d282f093ff03844ff86cb1375364e18a853d0ac5364608381489b1f10b435c4d8d898635743668ac69b17130c5854d898e4a1bba683c5d51a0d361e2a287449b0b130c5634d83914a290c51a4d818362048a6bfc1c504e22f1a6beca1b0fb135ee09082189af302d42974d77846608223c9c793021d35ce0ce8d729aeb031c05f81f49ae706541604d7187d210926b7c31f15861b2422d4d6d813602e26b5c4b90e1935a622184b908b129663968a589acf07146b2c41f0d31358e2618ab2995f1e2c07340dd81ba32ba520ca3514820b0a6b0c5d50de5357e1388ca89abb09c401c84c303ee1efc4528ab2997713f465d4c95807232524ffc0e10b7627fa670cce10e1531ce3178c7307961c22260c2770981156e3d786cf1006281c3e2888f08b607e42ad86de95231ca454847d189961c2213dc74b0fa209ea5a9c5b516a5356e36d8d598f5622326abc2271951355622184589aa70f141e38b0a80ef3544161807b00ee2bf26a8c08100fa2bf26a7c26717ed085e08b82b1042d3536071826d03e9352e26e84708aa3286c2a887089a9311540fc455193f6200c2a884569a8f07e42ae845e815302a428c4d458b72038458286da9a871cc45284d418a7a14fc4c64d3f829205340d281dc93ff0c7c4dd81f90d9227fa69ec351001a166c01c84410f821eec3e187f71506281c3bd83731576116454d840f09ee12b40528d3b8a661b942974d3986a225f62a0897c87cb11041f28aba9027204c28a4d378bd61bca64ec321193934d63d5889e9a6706341024abb8daa2aea4bec65b12f934c631882730e252d3e0718b4e9a5f190431f80208caf007400d86569047208c2c24d2d8bca0e4a695c29705320082694c4411a4f00e440cc81908b5349607d85729a4707142df86989a4309c410e80e11a39347e5df8c67909221d25a9c53b18ce2d4a68ecb790f7e158468dc6cb03e9027604e80b89a330efc1914d1798ce157a68ac6410c7e08141048d1381220082688c53f03c61eb2687c10716cd343613b86310e15342e29f81e31005342611a821090a7214c3494d07823608ec0a44d0584e2087c3df8b7903fa07d401a86cb03c615842b1862f0c62) (ReplayFast.packedGroup 6 0x3e3e014870100560ae41d88009000a0c442cd833f003a0f541ec806d09561bf437c850308163ba42018f75059e179c39786bf0de20b242328f8d840e3e0256acf6f12a62b5448c4f819ede312e00188f48807166c7bd43b18e0200ac01480090622166c7c0856d18960e941d883f90806339419e83850b92178c2ed82b91f2a1be47c5cf9705b314b416c852e9b6336c436c45838a82160a7c3c44112493e0e49185411241312e7c0856d0e0200ac014800905723e2c7c385d919ca08e47c684f70a061bf437c85df0bc217644b08f83040a3dbc00188e311d623b47c88c4a9f0f1c047c0802900563e2c15c856d0622166c7c38f8f0a061bf47c485e3066e3e5437c8f979ede3dcc0018f909f2b26cc7c9c23104093e4622088e49f13002419e8f071f113e3e7c58f8d8052002400286fd095619f4036801d067a0de41c1840c9f1715b401580090dfa172408f833d1f13034400f81629f0f1c047c0856d0012176c2ee85c5067a0f640148005003a01b401582b90df212ac281840b059e3e0c1028f6f1f0b000c5d24f839d320a8a7c0c701005600a400483110b360d041c282b91efe1bf437c89db0e62259c7b3cf671ee13da67b4891e9eff0c442cd86fd0df23dea7becb9d0ac6260c169c8d701c222fa167c2d3059e1afa7bdc96512ce1b4c36c89a113ed3db64b2896712563db449e4f7991be259446389490da6038453f4d458da635127bbc59b1eeb259c4b0893d1232256c4a989f718ce2ea25cecb9d1282150449f4f659eca25727b9c96712c23dbc7b286d9111e27ec7b8c93d1b1624aa7b2c957124e3d9449c4f6f8daa254a7b6c4c316b53dae56289649ed3130c4994f67902e265c4fb4f6589862df25a5c4c316953d8e26188fa9ec30e047afc3d906793d7676b852e9eb718443844f5986a211041b687f90f5d0a8e00e801f05453d5e07d8f55847a08327a9c6d3044e16ac36f4f51821a3d3e333858299e71ccc6794eb18a823ac2194c6d30c4a2c1a08ac329071a0f4c18740ed81da04527a6c47b1e813d2e2de822b038a3a3a7a4c7b1038d3a3e7478af49e8f172c2c9405980b2262a7a2c9fb08ad3d0e36280e10ac13d062e48ed89a3f32ac3098d1e8f9b099c73e87cd04a93cfe3bf805a9e7b099c5f04f3b88de22140234f3984e20b0a79bc0ad12793cd608d8f33846e085264cc0a7193127761598a5b13b93cc636086b903120762797c78b0ec12f061198bc09e5b07145e34d7186e235c41ba41dd829605240c281dc9e57008419d84689e532e9c024801b0201279e4f3812e94e308bc0068a710dc53c9e2c981211525076e0c281da9e4b0fec1b04f2381ea0822790c0fd1bfa15e278fc953118e237c4fe89489e3b06940ed4f1b8b861b7a78cc11b0429290611680ad148129561608a5503e93c5e11d80109e2b17ac23f8f1384761bca788c2331bf9027629b809d0a593096257831f184a3ada787c5d31b113c3607785769e1703b41024a2b908214e45154c3b8b2630ec2cb4eeb84961812368c6d10a823baa784c5990b2617241b04eed8da215047764f07823e044c2fa46b58d6a14c2140c28305020082782c5c915253c0e1cb876a9e030aac1084eff9dfe22ec2d6893e9dff167c2dc88bc9dfb251c2dc88c49df705ec13d4d598882356451a4ef98b3e038c4dc817b03e93bde2e7867506ba165277ac5390b3e157a779c4df09b60082778c44709f22aea777c22112e53bb60f082211dd735644b94e2f8a7638ba774c40708162c025a7c61b169d3b9e5da86549dcb03ec692857707be37f2771c09505413b860c7818d04193b7e2618b8c9be7174c6f94edd88da11c423d833e9db7139427480209db30ce465985710aee22141f0818d004136be121872f1b5d0ece200830d07653b5e04580b89dab17142c94ed389721c22768c5c90b253b3e3998e109d9b08b4465449d80b61272765c5e90d853b2629d8d5a9d8f07541794a85950a1b7a762c611081e1ae2761c44116fd3b0600188c89d7f05fc0ec4115822a052275ec1210b253aee2618b8d114e21944d38b63114a2de430d853b1096158434886930632030420b819311393ae6090823904211f4e18f83510b421f4a558c44115613ade27c85129d6b11044674eb388822e1e69a8708925b14e45c3491b9236247425c892c9d63328c5964813815a204c5634eaf940e2b1a756ca2b10813aae0708a009d5306cc0164e1b92361c225a7c5a11c351d461158750930717e44c1467f8c3e2d3a33ec67d005619fa5c7c443171d386e29c8e1a9c4716cc7114ea78c4a2f1a735c5b31cd5312e32d8c4a948f1b5452349f18b5627c26afc22d1abd35161128d449c1714ec7054805843a20126aec21f1ab933d63228cf4904b168c4124c138b86304a508c5a3142134e62d38d38958314ec5604de58cee379210bc237042d346617c8d18819f06ac0674dc3819a370a752c38f07f60e4a549ca9300593a8e50f86e29d4303fc2bc4e9f8efa206a131c2630e8a3a762a183530b013a6e19c84709d33001407a8ba69d2f1e6c40e81309d2b0d4464f4e938bba3492748c6911d1f27bc3714e8d8a8a2632745c6210ed53a26006822902692cce20f85a70cb62ccc69c4e87800a011a742cba7000a38221e1c8a5078622a2741c5d9139d3a0627c8b1e9cff360c3844ce184ce338273ec2670e15)) (q (ReplayFast.packedGroup 6 0x8124eac29f0b8a0b6419c81ad149e15b4152859b1eee17ea3e6c9651232231c46f895306a23d4c00689d48bf73ef44b286d9111e225450d87c910b223d44ad89671232237c4a981e104ce1c2c2a083510b0217ec12944a992b6259c495891912c2254c712893c887f23d425489668763259c4ad892b12ca24644b08b4b12790b660d682b1053e0ec416c85c70bc2048c4f242d9835a0a7c2b683110b360b647de843f0f9a25947c2c9670b1e1b623e6c59b06220a7c2b681ad05b210fc2ee8a4f05623edc7c2443f9f7a277411882050a06102c1fe820904b60b2416680330d7e3d9421f8929088236c221fc7cd0db10b660d682b1149e0a7c2b682a50b363ddc7da8fd31f1612ac02b82d90bc6259421f8faa85b30c442cd85f51f2e0e141c182d89f170c442cd8b9b07f23e8c1c285e31f153f4e2ed85dd1f0a3f1e3998bfb085a00b27dac59b0b8a17247d184ab00ae10fc4b34fa387aa0c2c19e4f779f2a08c41ea82091f1e12aa21fc43f0b1e1b1e36c89648b1f223c50d88f50953256c4b08f3d11bd10fe36986c712ae18544ae41ad8df2163c52782b90762069c0d6829f0ada10fc199833b00163dcc25480309ee7010c020829d0322008221fc58f09ee0a7c2cd843f0bb2171c2ef8e959256256c48c896112a60d4422085410cb62dc23e6c88f14363324385443f949e0ae40d881b500561f347e98599087d1f362c783b1053e293c15c81b5036200ac7e985990a0e12a4188859b042a086c11987cd070a0e0c2ed832d0e6a002c04e8d5f807e00c23e6cfbd12ca1b6c44a87f71232231c74a89528b1f293c15c802b17360ec40d381ad03620a7c2b682a50b36122c25586f91f1e163c236844d06660ce419d87cd0016019c10a80210436059c0c88fbd0912142c4b2896704b61b8c5fb888f1132286c3ab8b3d079e133c03d82c3120d33264ad861512c1293e0148b9b1e0d163e14f856d07620a9415c802b036a06c45cd84ab00ae3e3c2c7800700ce08547e98599149e33944e28f9f0dd61b9c1ec852c949f086c2b683110b3610fc105825b1f5e02e419e83850706176c2978f651ee61b8c3668f911992223a2c7c2b900562e6c2558f8f036206d42b6800b1bda01b4184832d0662021c2cc820b087e17647cf84391a7510fe7b7892b11ea256c483895311be25940f082210a823562167c92b11ea241c46f896503c2357a14fc7010df20a7c1d88fb5059e3e8c158843f1f6e163a2f6c58d0baa3dd22c7c311080608e42c78fc71eed163e2cd85d30baa163649e891912c2231c7d9841f149e31ea21fc43f19f616341c285f71e6a17b22c6cfa31fae2e6c1fc82d8887f3e8c188859b087e3dec11c858d070a3dd22c6cfd71f8e05ba21fc2b11f463f0c2e9816f1fae1f34016858f0b1a10341ec843e9faf12ac7c7846c9f6f140c01642cf853e3ed41678cfb1f853e36118886c859f3ed414f8fa307620c442cd8fb71fae1194283840b07fa0b3c7bd85e70b9a1cbc35f82c91f193f5e2018fcb8e5e276a7dbcfb70bce17343978d810f9a276a7dbcfa31f963e3c255830b02de002c0218fb69fab12242364fd386f23f327e8c23b0de13f3e5d2890711be24646038aa9118d3ed67d18fb505713e8e0148fa29f9b0c241b047cd8dd60852363c6c70da623c43e688da9f9711b41c284889f930e0c1ec8436853f1c0414f4103820606427bcc94912b614ec7bc4fc592b625847d9895312323eb642389bd1a710a7e37c8fb51f623eb414f83111f8a027c2548881005a103420185e50ba619f27e2cfb5053e0ec425580a105723f0c11c8fc50ba63f1e2f58e089f8b3ed414f84ab01420ae41d88fc3005a140c7e28e6b929224ac4ad891912ce258449e853b1cd53f1611c85e70b9a38227e1c31108053f0639486be9f7f25244ad896115b225927dec6d312c93e3e0178f8e8107020c05c4f65924e258c2208f6496d7251c4ac8b6b12bd221e443870a9f77009c01585069f7325d471c4fb585623ed27dbc5e91f093ed62cd8311115b1be44568fb393ee259a440c341068a001c4404fb187060f641a24faf803a007c1504fad86f20c241a04ee981e206421d8c3b11f4600b40d68a5b1dd215b40684fab922e25644a889f112bd3e8e050809f1f4612aa774c6fd07622e6c774859b01a61be45d2894912b6259c717861b132e229c71c82b1120d3ea6443894712b2184c4af4fa78a763e6a7d2c967129224ac6038abc94ff29fc4a44cff918e33fc4834fa38dfa2e6a7d0c8c712ce25244a988f512b6241c4b081c50cb609847534f9d8e661afa7cdc6d314fd22b637c8997114e2e9445689669e6738e44834ee99dd23c1e050809f09553ba60168a5b035a03421d8c70107623c1c1c2837906720cd4014802b057200a4002846d1f1e3ba47cc8f9b0a063dbc7998c4a9f3711b47cc8f6f1e663e747cd85ee9e67044c7994f9b8bd23e143998de69f333e5402280f100413ba65808ee9080a12aa7c7c08500d93c1e014870100560ae41d88f8f0ada0cec7ca8f991f36140c7838f9f9ede17846254f079e0e17747c24f9b805200ac7cc82b9000a3dbc7cd8f070bc23e7667d8c4a9e0f17d47838f329f3700ac01482b90bba17647c2842d0e6614cc6f682d5080a1afa7c2c9650da63e127ccc02b0052001437e811f01a23ba40b1801b00da12ac20084051601) (ReplayFast.packedGroup 6 0x163c7de804b0dfa3dfc2b681030e6a0cec6bd89b1149d35ee7bf81030ada1bf4025858f0e6a0cec2fa8fbd170235ec0ef81650016084c7b9821b048a082c12d8f6b92ca259c6648bf68e6b1cd450a8b4a8e6b3ef4188859b0e6a3dac7b28f890db13dae19e83d90bea35ec016850317f5163e37e8f7f0ada166c2f1833720163e544b3858f1ed5402e7de88f512ca259c48388c7199209841158bf680973dfc02586fd0b8a040c10c81070bb6166c804cfbd12ca256c4a986d90a82225442c8ad49adb35b4802c8f311ce130c4724f6d9af23db214fc733053d0b7e243852e8097040c09e86fd02063dfc025833b0ada401416f5007912a1fdc63d500593622d2a16fcf7f02061bf402583390bea00a419d80270d0215b40ef82de9f13223c50d8b0191ea259c4838cc91c710b7e0148361004e2c0416f816500d63dcc0184d79888224aa14fc505200a12aa025c13d004e15b414f8d79067a3e2400e800b00d600c450a804a9af315b41c28383066e35e47de8fdd9f2a312a14fc0291736009c2b6829f1f12002c03584ab0a0a0ec67de83b0853f1cd4188859b1fba3ef414f8f64a00b0264299500391be08844835001846608126bcc5051af10a7e36c888f13f60a7a7ffc8f9120a362c47d4ffd91c6239c5b088ea9ff723344688b6111a93fe648e8a2f11a1056612b8255033605627fbc3cf19613fd613888e097e3021c5f84ff3870a0e0c2974dc9812237227f8cf2f01c93fbe6d8807f16b5267e4cf86da9fdb130c49a4feb925228bc46e4fe981d603427f3c795021d3f964778b3b11b13f8e035800a9fc3189473e484b9f52212a5b5c0f70409212e7b2884b0db2223c4248b6b0abe3da27efc40517350b7e580800a85bb08241058faf05be0b7429b4fdd8a0a37627e8c0b51bb93e5e022804313660084774800a9f17099c12b4f859f1e082a7abc677039e3e72546c6d315193cf64a4895b1f16259a6ecc385070614b26e5c0e111b9338e4a2891f1ed2393a65cccb90e1a2e345d141038e02040a206c50308192f162ec85e5067d255e493895712ba2f144b14a85950a24aa250c65b1afd040e37e810288c311846ec41ad943e2b12081c1ad0942040a66bc8c719c6237a409c93d1256237c40989068bf71364010437993f62c2a081c103035a12b4188837906661be42fd89671256256c4b08bc588822df222ec45d12731c344b3445d914a2054495844108b917ee1bc81ad0df2040c199856d07ba0c442cd85dd0bb217ec26c8021000e12b449c8bc4929f249c4788957129e236c2208b0b0a82078466b4bc580123ef44b28b490cfa2f14386825b1b0207541588dca927325940248938978b393c49449398412082c10d8fbd0db6223c50d8b3d12cd17ee27a8a41094b024c7e84379820606b41ee837909a6118426e85fb094a171c2b68f9f13620b5a252c4dd09a6119c19c856d0b3612942fa8d771f0a24e2252c5cb09ba119c2b68b4b1de60824252820b041e00c40c180d1001517ee0d68379020615b42cd85dd0b8a17642698a4107ba26c42fd4a419f7a312a2fdcfbd09ba0ce423382a512ca17ec26e84d3095a0a94105825b148124e64ab8963127224544a7895d1e7a2f145d444a393663d5a1bcc1030ada06b41ee859b154237646728379070617242f185db0df2128a6b6c0030cfb23947c88b5a89470f74251809309ea19f47ca804a8cfb1cd429a809b1dad128e33e83dd06223e5c26c8d6d05620acc2514f859f7a3e12251c4a3081a00b26b6c7351ada14d27cbc4f51f2e3f4604a820a950b2a145854fcf84c223e2081c6fd02053ede04f8fb38062002a6c0c26704c2232a65cc8e90f3a23f24eac9b30419040e0d68fb709ba118423384d307ba12b4188859b1f66040c2f285eb0ba63dbc7e782d7047e26cc10342d78e72295a081cfb313aa06b41ee8cb91f6e118426e8ef308ce134c25683110b360cfc0048d811fa23dd40b285d513b63e3416b82cd02053f4615c873900521bc4340820f047616642f84d818b36179c2e68d811ede27147e7c00311da23a44798f8b8c363e2a7e4c9491f9e259a7d9c1ad1f6e13747e149d5835a0f7465c8fb708c2137477984d3095a0c442cd802b036a06c40d38fc913aa0024195859908063f447d9872f19d93f467ee85f10e723f427eec5e70d7e3f6e3738e0893ab06b47db84d300563f241ee8cb909ba12b4188859b067e27542f285eb0ba60ac47d049d58b363ef40d381b1036a0ac439b86bf109616645ce484b909627547ecc88f0db127567d489d494831b644478a1b0e1a24ec5208904909725144b1884b12b93ede37c8fb69fa71c944ed4fc183aa3f027dbc311035a0f741a284ad0b363edc256859b1f7a3ed42cd8c071f153ede2f28fb39f66259a7dac9291c9e258a7d9cfa91f171c244528b791f6527564248a1b0e122daa0d6c6fd0359214e700820a835b1c040d642d9838a196c30a8852853f3dc44b341ad8df206b414f856d05b20cec7c589d49f5711f47cf4f8b8b8e26c47bbccfb1f3d275614f82d9035a27547bb4f3d91e2255c4b1895d1e7a236a7bbc3391eee27c64b2895b123225844f889529eef15b419d89b11c4b172c5a5cfbd149f25944f2c8f512ce231c46f8cc9044a353a4eac29f1f7a177416c833b035a293c2b682b113aa26c447a802d0a06000a4d8c2311362)))) (q (q (q (ReplayFast.packedGroup 6 0x1b1e188859b0d8e175474a46c78be23ae473445f785be0cb42fb46b5847238222fbc4f70b36171c74a42df8a22009c01585070a2200ac195832f08720ccc01383110b360b7c39888ac85bf11f416f85368a2314442fb86b50d8e17ac73546c78d6a002473585d302463dbc6848c4a8d6b00242f085c7024634247cf45f78622166c1998a391159144628185050059100e42589368763073c177429f936608fc6f08dc48173012c08180b90e0217342f38f6f145a312a05ccba70206012c39685050bca1764003829f0a3a0b7c1a2801d13b602e216fc00708da022c73280b8853f1cb42ec829f1f62144429b429f8e5a1764188859b08fa11b429b86b7115a3724732404b974e040c188859b0d8e1bf437c829f05be0ec4196804a87631be437e831108060b7c37c86fd06660ec216fc007061637b47f982df027a17da16fc30b0dfa1c0425580071bda0ccc19888f10d6a00a421c82de8d6b15b435a86f91c4923c609e85f4853f2e9c3638103053e1be437e83110b3623c47bd49e58466081a478c30b0df2002438084ab000e166c2b683330b8a17741c28f650d6b37347c243859f7a0c440018d6d11e10a7e5d3800706161b1c6f686b5070a1b1c5d38007061637b46bd86fd02060c442cd8f751eee174445683110b360a7c4f283d913663de27bbc13d0be51ad635a852e9eeb12ac3808ded0622166c6e689e5115935ee0818ba7000e002418586c70dfa1c042b6832d066617142ee84ab1af63d960138ed7824608626bdcdcd1f1e35ea4f2c73305de1adc29946c78df21c045d386fd0d8e27947e1404b8656012a4f2c33106660cb42b686fd0622166c76b85cb20163ef44b2892b1af227946d8803313693b5e37e89f09b97034c7ca46c7974e1bf47e1859b065a0ccc2e28fbd09ee372c44686c69b972a0c48c89531af22aea151c8f512ce0a8c13089069af7082c6bd4ce3834a0642606c44115752fee1fe840b0d7d0a8e4a4895b0546259a16ecdcb1189012e7de82dd00952f56621876c979f1ccc5fd4bc584e22f825d3c701008d27563758ba69097130c49142dd9eca3ef442586d90a76223c4fd82dc8547260c4ba8ae48097338c4a340478df20b5c0258ed70546011a2c6c22311050a8e2e985cd0baa0c442cd82a286832f3c10242a38dfa1632023ced700960d0416b810313aa17942f38bc502de00741ee8c0d0546011c37286eb1eea2f541764f758dfa2e747e4404788da011c5f98005095608647dd8122981b2f1400f85e7181a1cbc11f86f108ca082472b8d08981b0c4473449d59dae0b5c18889d50b361bf47ba4bd5981a2f5425549d59dae012c2f58f8113aa0d0419a804b0bd60b5c11f89b310f23ddc2338ef3041a03c40054f7793aa0d0419a89b3009608fc1c2846d008a00841028181030a3e5a76bc04b06820b5c1888cfb1cd3166c4564aa182420842456c6fd1159201646388df100a241a4eac04b05ae17ac2cd86fd1f410d0616b804b0622166c1a085e50ba6129c02582d706820e14638804b05ae0d041c28343003a3ec454f81031f11129e4a4896712a62584495893d0a7239a2230ce571f5e081216bc6f9009617642b68aa10676129c230846705ae134c2e38f9e85af0b5c11f89d485af134c16b44a79542012c7bf8ed7094d3d76255852d07f22e6a76bc5c71eed129e7bf8aa10096129c2e38faa894f012c5508f7f0dfa040c2e38f9f08da0cec2ef85d917e6129c7eb84ab0a0a3b5c29b86e70425129e5cd84a700520fe47ae4fd7887200a41fe8fd69eff040c516804a9543012c2ef856d02063394550801d07b21bf47bf8a390a22171c7cf8f8984261b9c04e4f7f87b2177c55085e10b8e17642b68f7f047e3a127bfc01d1f5e081437386eb013a12a2402c62510093db643a86928f9b128c49045118dd6084a251cfed12a1012e37c89651efe128c02585c91542134c23385cb07ba15b43698f6d0b8a12b42cd86d312ce1b644478a1b0dfa1442251c04b07ba3dfc2b6859b0946176c2ee8aa108ce259426984ad1f7a1f347b6c9b518951f367de86d9111e286c7ee89668947259402583dd095a3dfc2b683110b363e2455085f508ce134c7de86d91fea223c44a84a314361fdc3e6870d1eda3f927facfbd0db2223c44a8a1b0fee1f347eecb3d04163dca7c4c4ad0622166c19c8fbd1f11393e72788f89f13393c4954f738e1a36044648ab311c13db67fd82671ff91f364a8895f12762d8448b458f9b023fd446445118e1a1c245d1861511de1e74481404b8df2012a094c00d0221013e027837080973dfc2c785c51f7a17742ed86fd0ada0c442cd804b06761f347ee89651f7a23d44b38953118e246449e9009120e0d4436c82610456223c44a889914361fdc3ab870d06da0dc42888129058d1f36245859b062215b42ed85c50bba0cec3e6850b089a3e547de88f512ca256c4b38953118e2464483835104c208ac80486d917ee223c44a88990c42188c50d87f70eae1c341b884cf02523c6e03d82c680973ef4188859b00963db216ec959126e362c491404b9efe163c2ed833d07b23e8c2e285dd00961bf42b6831105ba35ee7de88f512ca256c4a988c7123235e446f81e1044a2e444478f1a85bb0b740198f8f095613dc4a9892b123235e422d8e1d1021293e30a869285bb121c16e47359dae14c22c7c103027a) (ReplayFast.packedGroup 6 0x259c38088f5174e02e42f48dbf1aa226ca6dfce53047a075c2f4873316960bac1588fc695b702dc50940b9925625244a9853912ca3ef42cd88c7045e35e436f888f112a223444b884913f6200c42c8a830db628440f28cef01722bf418c8ada99df14e440181e510921b6c266875d0ffa393c4c689831b7d2e9e495870111ea049c4a489530a7225947de859b095a396c46f81e119de231c2f48ba71231396e256892b0e0223d44b38e53024e25244a9853912ca3ef42cd8e650db2223c4fd8a1b0e1a29fe12d89750bd208f472d4975927a24ac7de859b12ca1b644478a1b105e25244a9853910921b6c134875d0e1227ec463897514fe0c644c681e508821542732c92b1ca6049c4a489530a72166c26a830b136639942f4823d01ee2464106831f00661bf46bc8fa49ccb394c18581d509aa26cc39984ad1256049c4a489530a7225947de859b0be6231c21a8af10a46004411786df111e225442489fb10b2040c1c583470b0208c432c8f9d15fa00cc7704e5b923239d46544e538df2392a727c319089e200c0f2898c9c972a2c4528967120e049c38088f51c7238de37e8c06990303046404a8b92ca3ef42cd8a8a990b02846424e2583c21eaa6f0c2311b8b007c7ca80f11c1136560198afc99df0384112845319dd35ee32582930e3d35c614082ad05dd2e9e18f8ba688a721243de8453100535b60028048974f2e9c7a94d5188662f3a68ac03911ad338e12e82210581239e47381e111a1302e0f7845a900f13344034bf180ba0562509c73314252e9e44789fb0072117a5a5c733016a284a5a4ccdf06452c8e0ae8ee8950b0fa42c0499988620f8a4bac0d70aba117c5ad807d15c5255e1e7855e929f22643ab888f143609d4729870c92170f3438448f184f2392a16bc47b05ad040e2cd83111646040a448c1811ced22062668d510e191b6e190862f0abd02ae05585188d6f212450d8e5a87b308c410843878e4e1c7a1a2c4d31bcd02660708e2e8107026404141279f7a166c37e87010df225944b3895b07b225841a2812701f62d245f08b0104b639ea093c6fd12b6254c1ec89610cb63ef437c89650e020d144b38cc90a82122c60184290b36231c2fa84f5120e08c436386b71de632cc60a8387004208bc0938f6b10c2096c6028205072a340235bc65b0a8235e40938a1b10c2200c7758be08d6b277450a43d98bb624642ee88c70d0a1bf44ad86f912ce25942458c0308523ef42cd889111be1ad448382310d8e0f64197888087b3166c7de84290916300c4b286f912ce1774463889111be1bf42ed868512b6246435a8907046224ac36c888f14360f6449e84c30e121844425857887b325947de85db1232166c36c888d150610a42458c030df2259c2ee88c71122237c37e868512b61ad448382310d8e254c35b830b1af20f645e746b5918e224446f826104561b6c4478a1b0f3a1c2c25686110c4615e406980f511e21ad449548f184c2231c11586db111e286c385879d079e22543fb89531c9a130c00c8761101e00345388d7102160c4c3a24891844a1b6c252888e9103302c425c0f51c111ade399823108661adc21689b313ba0baa3a6c42d0dd7277410946c7803e3c8235ac4710402382233ec04308e117ee52187d4824f196c42a858310ea223c527812710fd0d1621f8a1b068917de26684cb0eb913d61308f2c895315ac68a44a58f7a286c73e89bf0c222662197c045065d11763a6880f06e20dcc1e28424885315a408143d989ee2aea1d8c9090986242a1c2c4290d7d0d162cd8fd8865f3bcc238430b89aa17ea16fc2ad07610b5e269846882cb1cfc3d881ca809733b401040478b360c4402584ad07ba040c02385c7065e13741ec4123847e21b2023c6f90206012c188859b0dfa1c040238f7b000e0f7425683110b3615b42e285cb06663ef45a58957094a11742fb41038df2012c08183110b361bf42568f3c82071be40b285e100960f741a2830b0e020b5c1968009000e15b408183110dfa0e1427a812305bd11764d98e3682471cc411c89db0422148c6ca8122870b136425442df895a008416f8e3704b608d4104803308b90b7e14e821905be048a0b2c6f90e020b5c19686fd13e21bf41a2870105ae15b402581030b36177418884ad0cfa3ef400483dd070a1364010816504b626cc35a88a514861b644a7416583aa1ccc17781910a4e05940d78cec870b0f741c284a509e91ad63868fb48bef17dc7da467d9f7a3ed44b285f78cfa2244727440d885a10322f6c53914f9129e2a08584868b012c26e84ad0622166c1a283d98dfa3cf21c1c26111e90d161998ba6865f171c2e98344861717642f2834485a725041698b9685bf06ac671429f92ea38ba05ccfbd150a2592025c1030622166c5d3800700120c2c02586fd0df202e414f82df065e0e0c73585d3094d0e0e19684a8865f37b469d838307b210e47d8802b0b8e178476b42df853e0c2c38080071bda0c442cd833306560cbc16f85ec8a2301b47c78dcd0036370216fc47d1fae14ba14fc30b00121c0425585d90bca179c2e6829f1eca220214fc5d90616002425580071bda0c442cd832f115a179c2ec872f053e2fcc23686eb17e20bb41788187004102e638080b9174e1bf4025810305bd12a62e384a885bf0b7c28884f700120c442fb86c70bd6174c2cd86b51159)) (q (ReplayFast.packedGroup 6 0x231a425c1e111e919f66518a7c85af02e40f6806d0cfa212c2f58f8105ae011c37e86509097259c0f688f500da1bf47d4895b11be39f4452885712c234e448c47d38daa1f4a33ec0b90cfa17ac0f6859b0dfa212a536c8f512c229b44a4467d83da01b440285f1017219f456ec48118e120164b0896711ea20144a4484b95f6252233ec06d1f01103632d895a80db2b7405c8235081a10a42f0832f0d8e01b4150884b040901b611a86c71de619f419780211aee03d42bc83d700d935de11a8e08881b02e456e81ed046a1bf432880471a76103423f8f1508d211bc52b84db0e723e64704440d8dfa166c20689669a77134c23e8468881b2e7411a8f6f1292256c4b089190cb6103256ec0b915ba1784684c23517e73a647044b73863e24620c3c185030e082a56ecadd12912d3e2408a5695bb1bf40f680b90b362b742f58afb9256246418f8fc495bb07b437e8add017217c4240859b1a863e82536c62512562464536890695bb259c05c81ed147129b67dc8b72947325244b0892b1af224f431284c30e1222945bc8815046a28f422c89d581a62b720f6c6fd03d91aa618f8207040a00cc0698a6c85a7032c00542a38bca120c4ed41ed92ce07b4354804701721cb439786e50bb2179c2f282a308d211bc2568033118e24644a4895b127a241c5c688a50ef22bea0f6c96703da02e42ec8b9d0bce17942cd894912b63dbc49e88f5118e312c11a86b713aa1f6442a890715aa08a416981a093ab08fc4d8c6b710aa1aae5298ad4881b29f41b1c6b710a901b64d884db095601b404f8a2c85a7041c1528d08854702e42ec85e50b3624ac48c8949063e3d9a0f6c0b903da134c23e852d08d21aac02341ed817217640f685e50b3624644a4892b063e0a8a0f6c0b90bb20b4c5ce85e50b363dbc51c81ed05aa23ac49f894b1242243c4a8842d063e186c22082391306345c55e884f03c200cc50388d5040e2c2c16584ad1a750b4e269847d08da350c2348bf31eb907b605c8a3905aa259c05c85e503da24644ed82391ede17645ce85e70b3624ac2208a7d10aa382410a80050196275416988e9185a234a0f6c42d0172179432c81ed09aa0e9469d8ded081a001c1b142d585620acc01642d39ede2e7453e8855109224ac18f89f683db3dbc05c8cfb085a17645ce85e70bca166c49584411292246418f82d3095a14cc05b82d500423e746f086111efa345c55e8997114e237c0f6870a85a70c7c5a78b971b960b4a6a8c18503160bba677c1e11d611f5e4de87d69953130c7594bbd837a198c7534ba781fa15e25c2c0ad126d2d2e07d8d769627062c043802092af0f2c4ab4aeb81ee4002545c54117092a16112887a94ff187c41240f188e221b410480f11de5287e2018958942702b473848cd921223342208e2492eb2bac40148fb997240147b484030c3638e447c8edf11f51b6605b85328bdf3604385432f80360cba1a0c85916c6198c72f81950d25085e313875d1b6e07e4222855d08b504f6331897881731be405c412790c2269a05cc127017217bc7de859b091625944a4896112ce1894725813d11be089c6a78c02827b25844a489670c4a254c29c8965047a2bcc194888f01a6286c1a04103845a241a046c08b011a081a05cc6f9017213dc093894912a614e44b28fbd0b36122c4b3813d0bd2246410b893d0db2223c44a888d148621244fd8a1b0f92216454181031c9625d44958a1311ea2ef453f88df03c2343438d877f15aa30f402e898d018a3e2a509cfbd12ca25244a985390db2225442c8ad5020e08dc780497589860c7c654870d08be034c12d803303e63d5446f46df895a38b210bc13d0172392c2818505042e00b21a2c22711bd04f64b380b9024e25244a9853912ca3ef42cd85f3118e0d9c38088f5027a1b7c4ba844d068925d649e88f512ca3ef42cd892b09861b644ba8a1e8dbf25244a985390b36140c2828435005a284c1178a850dbe223c424810305ad2a164a9848b125635e436f8539111e225444688971092286c42c8a8314221b6c77a8cef06321c441358dba827b1c0447a8967024e17cc1b380b909ee25244a9853912ca1a147de859b120e2a2c67f8261107622944478895111a225c386870b109221645418631020604f416b88f512a6122c4958d7919dd284e0e78611180e19cc7ce413d927a2c4c05684c70992145c4c8880b08460fb454240b98df2049c4b28fbd0b36259c38088f50db2223c50d80b911be38dc73e40b9824e25244a985390b36259409e8fbd142617a436c888f1092040c05c8e5314ff38b411e8ef3051a2daa509c13d0172113438088f512ce049c4a489530a7225947de859b0be6231c1b3834595e608bc447884914221bf449e8967143620bc4308965180e256c7bd8bf70e12131c3b087e91a320c8c30482fb0496200a09ec0b90e0223d44b38e53024e25244b28fbd0e660d142f98919027a237c0f089530a72166c11386df111e21243de880315da3be456b89bf0eba036c575413d8e66134c50989b3086614cc165813c94271ccc11e81d709a62d2c50982eb016e0ac45b58207005a00847c783a5095502e638088f512ce394c093894912a614e44b28fbd0b3624ac05c893d09861b6444789fb14362cec3868a7f11bd02e6380896712ca3ef405c88f511be07841338d57125502e6093848b1ca6) (ReplayFast.packedGroup 6 0x25242d989189dd706a40d28592835f24ac4b0895b12922b0448c41ab835606bc2c94ee992c2231c5df89489dcf2b244954edf9c5e3b7a5c9c9071726231a52dcea914b626a42c94ee186ba37ca4bdc35f12f53b7e6468910909724ac48c88df118e212c4a44ea98b2e3aa42c84ed78906275a762c4050802164275cc5930812165a75bc5410c093ace2d48b0e922f0ea41f148cd9252251c48b88dd119a231216bc00918a9012615186d70e020b5c0244eb181160bca755cea70ae20f5c0104ea78aee06342b84e9d81fa082a747c9611cf718944a443e187c2195273bc2430e5e179c3774e758d861ae40d481d8943f1c343858a1f0c363da269bc7211c1d2f4611d8d36942b08ec5e844e389c613845138a149cd33aac4634e6784722982732c2b71459397e3228a729cb7007400d86549ca7006c07e89ac9c9f17844024e4b8af2011c2b94d658b4e3592723cd6312cd38de36a8e9c91370d4444d4e338bb233425b7c69316de0b1a055c0ab132138ae3e28b1c9c4706f434942a38dae1c041514e218bc23492416c4811059012646f80490a0614140d8c235005a084c0d889c49bef130c4fd8a1b1512362a1dfc5e31dc90a8e4b28df711ea1be41518967077e24aa151c72f0546277a706cfbb175628b26fbcdf71c192cf64fd8a1b10062cf43674e0d80923eec5d58a2d11bd381e71c8f630e1137de16b896497b31ccc0e786350ce61aea16bcbd905ad32963988bd69943090c2f586f4981b252431e895a97b3254c56ec54116490b5e16b89528f9b09744c942d791ea1be40f08df70f9a3dbc27b8bd912560b5c22087af0f72303456e891685af13dc5ec892b194a3dbc16b85eb194132963988f6f09ee0b5c12186f5090232860f08ca085af099c0f081e91af20b5a650c441162e0d4448c4bd9925611040f08f6f12ce099c4a8c7ab0f7624864c989068f9b2f6437c8ca1124223ac3e689509943150437c8ca10dfa23b2650c54112563294650896697b323d44958f6f0df2259c5ec893c94cb29943844bd988822f626ffc5eb1c1910ee1ed843a9bef01244b24df18c0237da6f0c5a11bc129c62e18a708bdb16842f641a38512068a10bc629042d156e369855a8cfb1b5433e4c25888230926f6c5b91a41378636a8e209b971b4c6ad4bbd8b3a2ef21a0c59d068133fe3698cfe933f1b4c4cf4dbf8da63fba6ddc5bd1d1d36c63698db09ab31b4c6ac4d918da6391a583c6d3160d29de3698a769a9f1b4c6a74bf78da62fda637c6d318dd2d763698b5c96b71b4c5ad4b2b8daa2caa2f6c6d50bd936062a08f5094fb1b5453e43298b620ca26bdc6d31c6535de2578eb699c307846704d5d8da6399a4b6c6d312d92d363698b4c9aaf1b4c6ab4b218da62c8258cc6d3163134f63258fc09a6b07847c5476f8da61dba1e8c44307a125c62cf89709a5b0f847734cb98e5235ea654c2311529328e203836098ef119c7034bef831e37c25ecc1e1098634d459d432596da0c92262c03b098a2bf25d8c63d0ae52e1e3308978969f0d4c3a08e2a962703ec704471d8e3a2fbc6954a1581f215ca4ffc6131c45257e36183ff086d012637c8048810b07dc71287ba80db1cc450b404980da01244ff8085047e29b450a43bf927a130c4b0895308823dbc37e895f12b6332420686cb03ca2d0c5be88a5114e20544328afd0c06181401b83bf05f205444c54a1593be285470482cd15f703ec8004a6d81ea37fa51cc3dd0ae127fe4b388f5010a01b44ef873113fd1f363e68b8293ff24f44958ca111bd257e49e8cc912b61504654408592ce257c024806d010a27fc11a880d0de6108c240852109563e8c37e86c717b215c24ffc06d139b1cb440649bb807220543df8a2f189e07f2042c6fd12a6241c7b788f5125611046c088df03c2264c3dd80850f55266e07a89aa92bf01b40248429046a3a647728e08900b08d4772442991ea24ac214893c810b15044ad404992ce0124042873100da277a042c953100a0214536480d846a1bba402c95300921204042806d0de608ec11a8804810b203411c8049101a24ac396806d046a08ec04288e91f222324458884b1b3e238a042c80d1e2e08ec11a804912563604042893f11aa22f422081e1109638c44878311090234b2042c94900921cb403686ed101a012424082351256086c396806d0daa021446f48cd8882212e11189fe810b360429c81e10109208642b8d0514c6034c6c8480d809201b439686ee810b00e40fb87c10f76216404288cc8f53034c4dd4049927a254c7b7896700921ea447a892b12c2252446f86250a72078465447a992ce28e4024c0491ede08d411d8c4a8093012449e4423805e081c1048faf162501264b38049098624aa024cf6f00921a14036892b0de6120c1b386fd173a32e445288a9102a208441f8c071ee223d448389491af22e1c1908319015a07943a28bb10a322034211404984720122042c4410a721ea44cb831f0b4217b47ac855f0cb23b12024c06d139900be017808500911b3e366899b040d10a64b3890711be07846ae42d78d9e1f1466b406d8df201b20f6c723169d01b64a980b905ae10a403681ed1a763e7a0f6cf6f01720b5c2ef806d03da166c42588f312be24a448b88dd03c20d442208eb118ed212e03680b905ae17847c0892b11be212c47a85e10bbe099c66b89191a7a))) (q (q (ReplayFast.packedGroup 6 0x259c2e689cf000e219c0d8886d0906241c47a879d114a20542e689cf0dd2001c56f81b106c221b449e84f71b162bf44838311006602b416982090846081c28c8faf03163b8c2078f19095637cc77086fd076921b61b086e90ef31c0460d45118e0224c2283cb8512010d86374893d0b9a273c483800715be259c1698b1e861b047c10a42d380d6001c41c8a1b0f3a252447a8b8d0dfe256a0d8ca0f0dd224f42e689cf120e01ac3748007108a06c460d88c7153a246411480ad001a145441d87791d2e275402a41b190ce1734374806b03620b4c33a8677061a0024016886d08c62242186c84510f2002c08f8c3a85a721e4422830d0b2616441698ca306c2081401482090e02373423184aa861b00242c8830906be0c34283887901e2118c380851109550c36448846301e106c642285cd03623dac7628a20836301ac2e68adf0dd2273c337884502de03c4019891a800f1ba403585cd139e12b411a8adf000e211450781b100520c3437e889112362e6c60e491b927a241c4638949153a259c48c895b045202b400686b71cc122467838a2c861b08d40358007141e21e40d885cd15be28b410a82b7023e002c43680450e0631b4337863b061a183c44880cf03060812230cc1112cd06c611a806b000e283c43c85cd0362085433a811f1eb2002a003c6e9046a2b7c48d87010b9a273c70685cd0dd212b411a8adf12361c044e784231e3201ac25586fd042a047c79480071ff6007c23043838706241a4e6c00918750cfe390871f0c962934324804508e23704004833e8dd317344e6458b980e259a0bec4331ce901ae03585cd046a29b2035c5cd00d6001c0be872d0dd229d42c588690905162e0be872d00d61a742c54bcb88822f2a374c17d00d617347298cf5066600842b88885008a1ba46afc47117de081a0bec5cd1019021e0a8817c80d71734406800b010e357c04380290e4217340058e530ca600842b8833707aa0d846368e6500d61c0a043c5cd1c9e394c4e78ea9010e194c0108571066e3f345dd8fdf80560762754cdf10cea3aa2043c00b046a00fc0434289851209626afc05f1abd3a7e74f80548b1719bc2e685711fbe29d42c5832d090501ae0358a2d00623c1c01f83dd00412dae5b58020a053089c3704e558c4e395255fc81512560d9c5b98d79157d409e138825d12ce409637d88f4a0473bc449850219cee241a80fc7f1203b2a0c778501b8ea63a2280cc47d1eb9405e07e8020a02b1c84614895f0e3e1bbc0c2813f05b60762809c0092023032c61d500f8ae21b9438f4d1d8c862d52524c0e10b6a189468e49938ba6177c4a9894901c228f249dc7bf102a087c4958993007207840fe88f50e0224c41e8893d0902292446380e11292177c49d4a4989021c04498892b0bd624ee7ae8967069f12e47734035953606fc01a899086970d2c1a7889c925f1cbc524491b923624bc49d84af125140360fe898d04de1d72805c5d50ddd4026019886c9ffb275422d4ffb9d8a0ed20e8c14b0292074408249a994be25bc15989a894e70d6c196838c839b00845138a72823304640e6814a96970d74213838c822b0d6c08a470f909238bc06d867f143614ec5c68ae512ae07ac13c88030ec237bc26744738b9215c20d0c9491af224ac5b98abc812b0684022823514ea0824103856d012a11ca0d0cff5120e011400e847d127a02b45a58235118e081c38782291a5638044988c1b12ce23d4259851510861d5c53c81a08e1f1be41978f7708fa24f47fa86ef0e1e1ce27fac23f18291c3e2ec80450e1e15c42b9833301ea002c11a8087840e021c018470f9d06241c056850b008a184432189671fea15bc1978931183612cc28a8839046a286c103825b0e1d3fd600e82351bf930a67f98571005606a461486b89fe715c41ff86c318530e0461443e58a16306c1f24fef847635840244fed8bd620127f2c98908b53f7610f82711fb312e464a415782ae18221f3c3e70c052dce4958b7312913f5e07e85729f93172c6924fb98c2a2b847dc88a29f8f08bc45947d18c561f427e2c0d31d113f0e2ea87689be70d6c5078df29f4b191c35e4df18b8a16424f9c6d313e517de30085f71be1373e369853b0b62373a38ec0fb0e3a40020c0c18102c130860e186190d252136610884d15c13d1e08d8f469ef318640e0869299d316f42df88b492bb22244ae8fa5128522264448ce9118524564a185b7122516ce7bc85b312293de62d88f789f8326b407c80209f7730646914b178a762c5a754c5c71d5119ee2ea867a9f730c642da8dbd1c5d3ed61108d8315653ec62db893e98cf319c57a4f899c4a22324a6cf89121e16f44a64fab9dfe1b827d2c5b911813c362f18f0c9f4317247534f9f81ea15e27cbc3cb078a144a7c8c35b061d31f607e8c7c9f17041c5314f898b4a16ac4894f8583a603dc0a640f381e615ca7c0c59f0b5624327bfcaf313423bd27bec9b31d393dee7628b9b0ae2396c7554f798b7a24322d9c5b312893dde2b4804698cb184c6328ac49eeb16dc2dc88b49ed70c342c841dd823607727b3cb791479378e23f8a3e93a7177c4e9489b8b52226a33dc67b1bc53d961b08ea89ec726ac62a80ff003e0cf27aec7230dd93ca6794886c93ff14ec4ff4f5986be16427aac72f13bd3d4608e802c9e5b35e44254f21880e102c2c84ef992c2) (ReplayFast.packedGroup 6 0x24ac7db803101a2058c075801306fe0dec79d4253868e256c29d87c10f761efc43287c7114a09541298ae502aa05440a9896719d60bfc2258493092a0fdc02c83c90c05053e12e81e1054a1b4c3d687ab0f961eec1298ad303ee053c06988908f63086c48d46a5823628242e8811b0b2e0d6c48c859306120024815894911be1f5c48387b10ba2046c2c9859706b6383c11d86a50fb7004c50647b192ca3ef42db87b08faf046c2e88237002607423d8c95b0a760aec11088670dc2259c447888d0f7a1ec447a81e11c4a09746bc844703ee24c40198d4a8f632ee410c46b188fa270a0a5c5e719aa1a140928d371c1e3c5411d89670e5e1cb448c8013120e24f413880ad0d6225243eb89531ede0d442d0814b10421f6c41d88a517fa0b1c65d8d31032e1cfc3d88e709043168441047d7a05628344ad81b715ca35f416346b19c1e1cb439789071a6e179c11d8f1500263354358893d015a259c1388f1512322b5426484c70fad2b5649e870d114a22a43df883f0a2a341460d47d7927a02b44b38271182234143e187bd0f7e20fc3ec88a519762ff416381970e0223d473e873f02ea1d720a5ce0f0e5a24f469b89670992131c608872f120e02b413885e704763c5448c8cd50d0a1f5c6778d050f821ef442c87d9058e06dc0a58a0d020e254c56e8ad49a0b034c4df8ba499df383c11d85e70d63053435885728faf02b4138823b129233bc683814d0292254c7b781b7020e0d4416387d714c533be0568271024a07a40698d050fb62ff41528e73020a059c7374cd5844e087c81089649663259c49e893108c22f6c5988b5e981b29dc48c88f503c215342fc886d118e33bc3088c0d0c6a34bc320896712c222141338e7d0b820c4445287bf0fea41242368edb19aa24f2824c033044607da677ccef201f1bdc4b34cef91ea099c382857301a621b446386ed14ee24640f0822303ea299c3e0875317ae31ae37e846097af1cb439889611502241a53bc47f1db121a637986f10bca1ce201ec03d00a90b5e75c859718763f3416b46738ce219cc016426f84da36dc0fe826f19391a0637c893108861c94340893d0dee31ac37d895b123223d44ef859b0bb2171c4b08f6f12a60d4467788df047e0a446a182050ada15ac07e8bb3201d1a0637c893109f2142c22687250dee1a0448c8bd7118e3b5c4a985af197e3a52340c7250bbe277a314c00515fe21a42048680842f2b3444787bd13f600e411385b10c5241246d88a770d9a085a824c039044e36dc2ae81fd01023272823c09b0431175e2eb823b0dde1bcc822c4810e712da65b488a4959f09c45675043838a16d40974d679ace241a6ffc8c70df623d437c8248908700a401582b88493241c0e280ad0a1624c460d85151072210c3f2875719e220a412483008dbb07142e089770c221b725cac04907cb0f944e3c4af12611c7638e8f1512551c7611d86f9089a35e42f5871d1b42306c4e38d89120d1c766ff871d1bc624aa38ec723089a1c7460d8a5d05451c76391893d0882113439289070e4225842f58a5d0092254c49884af015a1c7428a89491076167440a8b9508ad271e22682bb138e01242f58da1126224f4257844d2085271e226900b0e4624f452e89c710252e56390857d12c214e4392872304763dbc2218319172a1eb43a281e520492e5640a8443089a1164019832116f2122c8218209006e034c5ca8760834325844a4895b0c260682821c9310886204a820c93d120e25846e0c41f1b8140fe26f8048a07b11f4795846d195a0106020800a962708d45368b129fd338f4769408d811a02ea66dc4b319b62f6a36cc7330db13c3637e83b30c1d317e2a18c5e9acb0ce478640eb81d635947f4438986b60cac1c44f2b9db63caa518c5730ae203f4518503b808a13a42365039831a040281bc5cb1dc90abe157802c828305041794bc18b263ae43404a178e4a285a4eec9dd1781245611e8f188b672b142d9891496d708f460a89b316d540d63848966a05b2dcc7b843d38cde007c31c86bd07a640b2819c4b9161540b637f902d0c1d40c631c84330d7140be14082af05dd40b60678cfc842f020410b502b8236174467e501f897224c233bc6770cea00b2298c5330a6210d42434ffb86ba30227b5c46908da0cd47acc04500413ca623d8cb29e0f07fc38f4ee38c863a4a759c5b7158917f62fe84969d2f178c5354e65888e19f24e4c5c10ea61fdc58889c906e1398639886f49c9f177c41a833913a637d41c9852519a51a2634482c68d471c8c351851f0dd9281611f8a049c1b0f7c2344df3846a081a599c96112b6254c59989189b9b18945ed46dd9d121b7463d4dc1815a14626cec00d08b9196e32d8eb29b17172c2cb4d6582fe051a651c4af08862802650c88f0dc130760eb85e9179128ae0f08a2a982f26446ce4b858b9a31b25a9c47f125d2b7e2238b52912710bc44944498892151c4014a218482001a4eac92b0986259a3f1c6190fc5246e10787c90f7a0a94569825d03c2034c12981f7029e224601980d11f6d21e649e846106c121b611d8c0090cf241c3708271182d15fe398848119410fc62dc86e1134238ba1cfc3f1073d108e80f889a86c307142d3841f001a02b428c883b107a1e6c3fa8b6316220dcc2bf8d6485a73ddc69d41b1846a001e3748361183606c44958adf0dd2)) (q (ReplayFast.packedGroup 6 0x14037436184520d82524ce3d1ad528ae43c85e1095228ac23e8a08945721e444286fd0c7a18d4308896712c2306c49e893109662f6c454883f0a26107c48c4a098dfe2482442c5e114ed21e631e86fd095218444b3895311be24c450488df1446246431e86350dfa34bc30888790ad22214512ca2512c121e646f8a23123218f431a89610dfa184443c86f3144b11f4598487991be288c48c88c70c7a18d44b086fd043608e437f8907124211f443c4a238dfa24c431e86110bbe288c23f86ff1819288e4b38a09925612e44ea49db927622924eaca651dcd273637e8c1a938f13a481e49c581ea0342254c63f046a12a45898dfc834f0bcc0d382ec9363401471c8e0711f1266e4ea893c92f723d449588c711be088c01c8ce080cf019c005493f94da00fc103475988821d6451a4921981a237a48bc5bf118d22b62338e9d1de522462208b59146919e601686791525076e36985b91d91069e0d381da90d301e404085148eef29bc0fa47698142296a2ddc4af063e16ec55742e38bd6258446f8993118d03c648380ad118e08a437c896712b6252402482350d6e1ddc14f8919001a015401980f1062222b214fc47f10d104162be8949173a012437c810508fe24642d0895b12ce0a7c12089b0853f15f402480ed0233052c46f4105847603b42f386f281ef224423e8dad01db03b444886f90ca203dc2f580470df234ec49e8fa9166503de11d86f911223ea407680f7127a1bcc23f8b3281ef224423e86f281db224437c85d5104211fc23e8013020a28843b4824101da194439c811905c6053406980f704b60a7a21eccc10acd0a7e4ad894912ce3be414f8ae481ef2ddc07b800b040e3bcc0228465004225ec21e891685c70b8c5e08137040907464e681d0820b2244410847f0026175408d89cd0baa08ec082491b920e237c2c5897e820b341c50681850209232e2408a589123283c02448679bfe24f2411c2f305d6026c6e347ef920e24f446387ef1231208611d8d60853702440c5820305351ebe2e081c50c26319c65547a992c2259c48c8b7f12911c8610e898104e2292445246c5944a212a1fbc9071572391a19fc039156e2aca149c9671256407c7b988a5102a2b1c46f416582ca088c6444165919608a44574139938e24aa075c3991e0500d6342872101d600d42cd85e70b9a179437c86c507ee0aec4ed81390df60a4c37b847d173a3dbc60d833f127e243c45e88eb11aa252c070800d044607846168e25162e1e64423834d026a04c433f819502c90cfe37c872107ee276c149847d183600d437d86f701d604e436285e5123217345ce88df11ea17347b787af0f722aea149c7a9125504e61fb82390e42276c37c80350bce03ac19f829102721c7c57c8293104239721fbc6fb0f5224ac01a85cd1ede0fda3d7c1e10f5d0fde07580350bce1734362886707ee1c8436286f9006a17342cd80eb14ae11f437b89c51ede306c5ce810712a60d444118aba90cf00d42f28918867f1c8401a85e501d608fc1488a95067e2942149c523052513ae27582948f5300d42f2891910ce224401a85cd0bce166c22688c712a6366c29c82350fe63a1442487a8912303ac4a44867889a1b1401a85e50bce03ac4254821803e006c2798cb88d8b1be428f433f88c60cfa28fc44712610fde46f894911ea241c4638a2b12a500d63908e0f0e421bbc11a87210dde08e439086ed07ee11f423f80eb0a3e1b144a486f70df6246446f893d12b623d448388c70b7600340568841155203843e087c30c3a1d4c3fb877b1d12104c0dc803512f1147e37b86fb19d6237c4a4895b11ea06d448388c7088e14ec75643f787ee1c84377821b0df61be40758bcb0a3e237c0da892b16e6212c6948a23204e241a28fc72110190fde39086ef046a1c846da86ef04361bec0758e0f19d6237c4a4893d036a231c1fb892a892b00a4013868287ef038465143819162078445741b591ea078446f413f9cd2237a075c5d90e421bb40da80eb0bb2190c2b987210dde04fc11c8494836b03ac2ec86430ae606142b8872108fa2ecc38f83f70dde04fc16d80ff1cea00247b040eb8c86176439086bb01d606d40d9821881d7190c39085d907fe1aec36186f70ae20fdc376868307023fcc23e851f01d512567f984950ae51f5e2ed8e5e8f97395c10a405794361f94386849904b6015c12c47c78d7a0b8c35c47b1844e22ba149cbb305263b1a136cdb704da403215ccbab057214bc0148438870f139c1c34755866e004a374c7551b811ab614886a58e561c7a351cfc30026120c398824101f63f240a6818901f634fa327c0091335152e60d8e94829f08fc7874139852229343568eb1040d03ae0a787210bb21bbc37686430ae215cc37d871f175a405419e80eb061204e46c544959852124e0c281d887ef3b8c3218e830e4217643768e5306f63fcc61481d886f71c9c5d98e750e3e10cc69542ff976603f42bc8c77041500fe01f800a854b193c7eb4253954a39d20b1c3771ebd053e2e6872113bd03ae2e686430ae615c43908db30dd20b5c08f8f6301fe0c240c581851be21c7c35186c2813f18d42a54031823608643528a5d1e3208dc483823b12ca086c4a488df2056256c29d811b0ba20a942cb85931d72379452d86591772027c47a81e104ba1ec40a7825315a607dc49080d30066) (q (ReplayFast.packedGroup 6 0x1c74463822912c2004449e895b108a08d446f8abb129232ac07088510f421d5c8218ad106010de666c8379103d2a5e23f8f4093b31cfc7dc8dd28fc708a400685c1015a107c3bd87f9107e015463d8dc100662b9a3d7c7e31ac22584143895b120e246449e841f152e231c2e080ad001a08a43d7880d0e721be44988c1b1996145c59489488f5f258448c88c70b82107c4ad8d61050e196446f87af12921d2416b8347020e276254bcd610cb221ea3f1c2870fc6090c48c8d8912ce33244b08d610cb22cc47a380ec8fc708e41438d610cb22a5c3a4834712c236244b3895b123224f4463865f0cba107c2e0800d06e61fcc3fb87f5143620f443b87e318b21cfc41b8c02952f24644638a971ac225841438659001a2dec4a4895b127a237c20f8a17047e259c2c8834706e61adc3f94b7b92920a1c4f0893d152e25844b380e112b6197c32e853b195635245bd4cd58072375a4ecc37313b22c42434c84913f63ff42b14287850e1be42cd896112b634642ea85c70ba6231c4a489190c2614ec66a8aa912562f2c5b9884b046a21a455e4aa98e4633ec23e890714ae1bec46f8aa911e933564ad89611a32171c4a485d31232175414386f91262166c49e8ccb89f22584463865f0cba003473189070e4a08e404688df19560384111884f10a220fc3d0813503823162046c21319aa0acc0464c5989f2332c62c4d7d88fa350a6b0c9611a3310344a9447598ba3462143c28712b6258420689530b8e174c48c89670c2a39ac23a8b30850f258420689530b8e174c2ea859b050e12b40ef4d3f92b614ec48c8961125635e456086a9132e096c453888683bf256c4a4853b12c210344a981df1e5a068411a8869960640220efc919118e00344a48961081a254c4b3895b0cb233ec23e89070e42071411488df046a11a435b83110f321fcc0ef428792b6258420689530b8e252432885d5118e174c4b386150b362e3479e88a506222dcc5bc886908fa026469f88df08d23b6c143870288eb258420689530ba624644a4895b01da231c37c89670ca2166c434893d083e00346b08b8d114a22a43fa883f06e611d458d4d6192c2256c32f865d129214ec07688c70df2259c7d484c9098e35242af85611ab70c546de4d49898e132420f884910ea1f8c3b54d3f8a76158404c80d315f2237a69bc5c70ae134c60198d049a0f410448c4aa185aa2a840164d0584b637ca681c54d181e167c815895299ff0aec2a68ac515e633fc2d8895319df00c44b0430584ee0c1468d4b918da616b45c88ca099ab0a440d3820495df170c5774209841203f4681820682e31a4434d817103321d7a027c34905fa013a660c4ff0ed92aee19c85df08fe2aea613c4c314011a360d58ebf0d79166632c868d184e166227dcbb5052e13ea40ec81d14e113ee5da80fd09f6082a651c3330af113ee5da80fd09e2289c2338578882313ec25884110a252f4e00f864d1d411c864b389071292258439088c6970f12fc3b042d985b234e2250c61509412c763318b868f771eec58e47ad8f5a345c43b831117a61a5252fc6251c71294e2a08e6490f7175452f43639cee2524463895b1eaa17345ce859b04722d4c7b7895312320d441b188df0132088c4238851137a1f142c2887b020e3c0447a43639eaa17345a9823912a624647b7859b14a60d441b18a6299131324751440988121a0a0cfc585033e1602434c0471a75093627c84b3111e225c50d883f0e1a05ec3f286d3088e21a440184990eba093479f4c678e66075c632c4351d952fa625f8be8989f1b4c2238d5a8d4f02d439986a7086640ba61bc6751ff530b67c08fb098531aec1ff8682870b1ccc33b8d8f0cee00b40e786ba859326cc1648384981b001c6e246878e6626cc17682eb016e075401041d38b9e10ac35c413d83a63b2a055c6610d0e02ac09e4bd58b9602e25e0cac5143a23c25d6cd411a892eae29c88491436200c51e81eb0e152dfe2aa8d4896ef1c8c6d94b2f8ba62cbc61b4b5d8472398237ac2390de92d663978ed694b311f452c4b419f423b6a596cdc11653272441e41d18236074258bc573146203f407a89c6962708d41048207031637e473c8b0302012b762e0897695ab032c07f4acf8a761aa2563c6fd01d92726114800d0ea627246278a8083bf04cc1b88107068e16620d2c0d3150106462ef8a6a81a305740c880d1034a077a4e1c5d913852aee1c9838f07f610ec5354ab9896613e45a08ef09547168c29c884915da364c5514ab786a21fcc40f89cb08b92a8e42487bd142328446cb898a8e6b2ca40fe43c389f212e41e18dcc887320fc740436996c6216434c836916590ff621c802907fa1cd2229c0db08a6342a1fac3f515452abe20f8af70d3638d4551c1990e7d2a562218b5c80b7110c02d8498934708dc175463783ae10d42f48c1d0d8618dc321864b149a2a8c36c80b7081632144d182ee921716dc75989a111451336266803718dd224651a888f1436132c4858890930308846d28a1d130129de2e589a99352390a229c6c90d9a114a304cd2f1461181e30386090cbe19745ea4a6f801611c2536c0f50015299602f8fb294b73a7c22c49b18e0a26c247dc70511f516ce36b85b2894316a425047598b623192037c6d30eb1010e10f8ace8017010c005406580ca002a02fc05f001501a6034800a800b) (ReplayFast.packedGroup 6 0x1bb47e98c4108d215a419d871f01220ff404e40bb849224ac000895b12c2259c05d82d991be2f1467d890681770924495800108fa05a405d85c714e905a61208c0081770004124892b08fa393c48c896112a6169c4b38d43120e256c16c88c680030924495893d011a000402380bb024e24644b088c70b82107c00681df12b6259c30a8af710ee1fd41b9834706ea0c4449581690b8e2cca0b4c95b12c2259c30a8b331ef615dc69b8ea7187e03d41f08a6e824f256c4b089670c2a24f42f082410dde2ccc062c9150e7102ee124808d12b625844b38615127a237c73e809b97b6300a023c9d3106a1ce41218011157500064ad8961049202344b38615127a24ac0ef89490ca237345c68931095a132426380ed118e16d404d891908fe11a418880471146211c424885f10ea26944d38cdd149e1a445df87650032105c48387a710020e740008169048e10fc11f86f2813716d430a83c115ee21dc43a8b791956237c11f86b6811b256c04689530a821be4495896103be02ec463809b03be258437c895b0a8202ec00888c7126224f421184f9088e246423f80c511be1bec50288f503be24f44b085a912b615045b883470daa241c11480ad14ea177c4a486130d262dbc3d688750496049a062c961118e16a44ad81df157625243098b2710923db205dc71d1232147c60d8e16813702344a986f9126224f44958961038a241c211891908fe3f4a046c6f9126224f4495895b12c2077c1f2859b0baa174c2e388c71232252420f86130b760034046886310ee269c705869507360e640db81bb0136237c1118cab01c221443d08131018a227204dc725047e0a4417582f301360b4405d408d8e4a231c4b08b791956237c11f808c8b7724f44b083e50ba624642e389490baa231c2cd86f91262256c0ef8d6710ea21f4430883f0df6269c70588f502a2054c1cc8c5887cb256c0ef89e107ca1c74009823b0a9721ec50681a903b90f9649e8961118e241c1e0891908fe3d0453a89491a3e237a1e0c9070b82359c136c7e310f909264ad826d0a9616ec3628073889a01cc38e8249129227844ad81df0df61bd447a424980e61c74463844d127a04e44b0868104924092039c07312a624f44b083e5123101ce226893d02722f2c4ad896103be0f044a48797123224f420f844d02722f2c4988c1b0d022d7c483883b107220f440a87e516c62c2c57e849709320c4418d839900e634dc3088dd50d2d1ebe1888d368f2f077c4b0895b089a2f2c49e8139078225243cb8681127a04e45e58c1b10250f0649e89ff12321c74463879711be0f0465547978e3a285c43346c5927a258471389668b7709b449e895b12c2389c418454b84da1134180854b0df201242e98e6a8a97256c136830112922584309893d089a077c70d89670b7611342cd85d50bd6152a2ddc44d127a04e45e58931129214ec4b08613118e16ec48c85d312a61b1446f86fb046a23d437a872501191bd6463893d02722f2c498853b12c2184c4838bbf10e6306c61546c5918e252459383c19d5e213a180c59b089a171c2ef80490a9509b6226895b12c2077c180883112ce24c45e585d7120e06842cd826d0df6171c2f085df12a6231c48c8541038a1b140da8e6484db166c4ad896103be2524309853b0782237c1368cd5123109b60ef89610bae0f0446f895b0c26241c2e985eb12a6231c593821d01c2211c428885f0f8a00e4705839b072e09b21e0c95b078207b448c43c18df623d4560831f108e213c42f8a07134e382c22b815102aa0f041cd84bb13151b1611a8e8501a63a243cb8b2a834311345e589311b42068437d88f50bae368448c89070e462584377821b0d16203450a88df118e097464a8e31038a170466b84bb096e0c4c3e080dd20351a2e11a81b48343256c4a4853b0e46113477c81a10072203446f45d78e4611344ad896103be1b1434089490c26175c48c868b0fa6254a362c44d12b625840ef859b0d02252430986c50baa17ac4a987d312311b164ad89490a7631c424081a1109600cc65445d789021bd2180c95b12c21854382844d0e1212e449880490e022c0421f873100da08fc6d9859b0b8e34fc4a4428780563f320efc301050e077c11c87310ddd077e18086c50e0a256c6b08961050e196448385d711be203453a847d09021484495891910f6231c2e081df1392229c5a18b010e9312e428845d7920e1c145e28271114a229c3a485d70e422a5c49d4749920e24643d7847d10421d2439047af92322afc7a387499392231a362c3011ac20a1c32c883112ce147c391901916ee203443d884b0e920b5c629811f06123d8a345c92b142e1a0436243018f5e3584143865906021c1434585d70236390c2ca835d05a91a2e1808cc9127a0a1c4b08d610f5e0c0456888c712b61c1432c8ae71af2241c4cd90351256229444f88a916fa2de440a87e1107e0c4457e80330d161c044ec897b160629d4091837d0e91276611c89d8965308e4289840f13b33b8416a82128d172df432e865f06ce24c460d8cdb1aee3e5c24c839b0d1601cc4ec4ae78e0a11fc5974ad185760c0438287af1ac20a1c568873918722034380842895a30c0415d87050f5e3584143851f1836304439c8c39101a204a180c8310f5e2584143893d12ce1c744f08301125604e46ff4301850e35844f089070f5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25fc56b8ff6847315e423480d3095a299a0d2c0730d0a00040b789490dee08e448389191256231c15085c7101a0b5c4e488df18a6205c0d242a19af224ac4b38049126212e419f8d0911bd08e649588c70d0a00040b789490dee259c4ef82390b8e012449881a117e6237a0d0c2390446155c0d0416f8d0a000480780730d0a2464000816f12563b0c0f6c4b903071bf4498416f83da23d403986851232231c2e086250e0a1534000847d06020c440b782e3120e1c8413084f511be29d411a843d0cb217c40698b13040a01147d782a1030637f430743019a7611f40f688f500e61a1448c88c70b821894382854d00020b8c48387211c7213d446f8a75046a295c45288a70cb217c43cd8b6317ae2b7423480d30452003476d84e5040a37f42cc83b30306183a171c47d03da23d44638d430b1a237a0f6c685024f1bfc00040738a16231c1b3807312a6049c4a481ed0e461cc43968967120e258400086ff038a18942d1853911ea098471c84f5177a2294453866116f22d8c2af869b078a26120f6c48103da295c46f41ed824e367c2f281ed05b31c84124c6f7000107b6093894903d2367c2f2800112c201cc37b896705c618944cb8cfb0472229c024892b126212e438882670343298447a4127988e01cc24087230e621cb44b38907000221e40c88049125624c425c85df14ea237c13880ed93b62aca039c48101da01cc4eb40ed919612042e98f5d01da2d7439040ed8902174c04640738902174c039808d94ea237a039c731120e232c00084810ba63d744b38a2308e606442b983111256034c02187c3140e28ba000c96112b600044528b79102a01b446f80ed0df224c403989190e3a231c65589490bbe3684046407381da1be4498806d11be0004452881516f2256c4b08073118e32ac4a481a10b8e049c046c93d07a202320d0c95b000222944b08857049101ce03980ed00da237c00088a516f2256c4b08949157e184c5608375011901ce07686f90bc201cc093c0ed0df2068480c892a81db01b446f8001114a215c40a895b12c2259c05d80ed1256049c55f8d3912a6171c0f68ca5120e09c410f89ba83db171c1b381df91be0b5c62981a5862228ba093c0bb00da237c00088a516f2256c4b08919024e15fc39888c7188e32ac4a44127923203b403688df12ce0004452890704e224ea076c0bb00da237c4ad8001114a2de423e80ed12322f444b3896108fa049c48388c70e42128419c8cd31682254a093c57f0e62231c4c986ec81db02ec23e8c7112c2256c00088a510ae34e44a980bb08fa259c30a88a716c6077c0768821118d03b64b085c105b102ee05d81df0002229c5b1895b12c2259c30a891905e61704463893d1752254c20f8697036e166c0098b08817702ec4638f1500da237c00088a5102a266c77340bb80da237c4ad8961000222945bc8cab1292011c4cd896712c218544ea406d8002229c4328b63114a2de44ad896103be02ec463806d1292184c4d38e0b0b6a03b44b382d91c5e27dc069877311ea054c093893d05e61a4420b81a5089a11d20d2c93d12ce3aec49541279afa350c2408b7281db256c03689490a76258430980bb118e00044528b7901da049c48c8ac1155224aa093c1ed01db1bec47a81df12b60004453886512c201b44a489a702a21be44988e0b07360e5c0aa8059113e1f8449e808d095e306c678406d8176231c00088a716c6229442b895b12c2077c07689190b82049c03681a5127a0c0450b8d66834b049c22681df12b600044528857114e2d8c05d88c701da246403686f917961e6c4b081a10bae171c4838235034a3a12036c9610b82259c30a82d905e601b459585c712a50bce1798960824f258405d88c701da24642e08001114e2d8c4ad81df1256049c4b3861505b235f4179caf712790b664b08b0f120d049e4958095011a289c23e872309ce310478386f081db03b4226847f1c9e023402340ed8bbe0004454883f114a24ac076804914ea120449e80731336306c20c40ed8176177c00088a9107e229440a80ed024e053c036896708c224f460d8f7106222ca2093ca75101a1204039873881db08d441886f90176177c00088a5102a20b43778f710e720c4469b8ea70caa0f6c4ec40bb81763fb405d816901da1be44ad8001114a215c16c812681db256c00088a510ae02ec0b482d90bc201cc07642d98bc2258423e84810d462464124cd3912a503b64b0893101760004454883f127a11845af8fed123102ee076893103be256c00088a710ca25844a489a70482227c3f088a510ae2de405d85d5201609244b3872300e701cc04642499bf225843098705049224645608a25125509266fc82412016147c4988de30902266c60d8739155a36e447a40bb92a634e448c8a3f1bc61c74240892b12ce0f0c49e400185b202ec179896712b6252429d82491256000423e81df1a860f846f182411bf2246477c86b712a6215453e43e185e6259c48389610176256c4a4861305b2077c4638ee90b6a21d411a86b685b30bcc4b3895b12c2092449582d900010bce4ad89610176252430982491256000417988df06eb11f439186ed0b36139c37886fb04361a2c47a8c4108d200cc18888a310a21f140fb81f904ba03844838243118d0bce124892b000211f43918a5681770924495800101761c8c4e984e708fa) (ReplayFast.packedGroup 6 0x6943ae800308ee315a095c09f000200d44b3895b118e088c48c8043127a1e643cf8753143620fc3ee8cbf120e02b4138897f17d632ec79c88290c42188c60b4057813e00042ec803512ce256c463822303d224640068043127a015c455885d0ff604ac4a98cf51a6e0b5c63c8311020e032c069836f01fe04b40b3818512be1cbc5f5890712fe06e4745412b800217644ad800d0b5e0d44595837306e2196465f840f0622241c35e857b036e3f1202bc09f000200d44b388c7044607a448c800d008624f43e28757197e241c056827100ae3ce441481970256254c7b785af0006104c0d2412b844602b479c82711052065c0f4800d1a6e09b4188812b06de26fc0d240578fe226f43f987c5013e00042ec803512ce231c11181e9008604c469b82d718f20ccc06580d3104e03fc4df818511ea2eec754870118060adc60d851f08c2015a098c757000200d44b3895b03d2231c48c8043127a254c7b785af165636040018cbf0cca0694483409fa01e04c4463822303d2246400680430396184404f87f30ff61ef43d0819512c2170413682939ede1bfc625426d8b8e0b5c2b981071c75027e021893d1232231c04f89610b82107c44d829d18f5027e4638919001a0a4c2ec809e83971c1409881e9118e2464006804304da1fe40e582930bb218d404fc09f1c66209c188833b06e216bc4a9866f1e1a31b214ec7af12a509b6382891900861f0c0ca81cb83be25820cac131118e088c04f80d3137e0b4a098c8c704462464006804312922a7407086f712ce09b4342829d109e1e7c3e18d93026a04c46cb8107032a2c9c4a985cd19f906560ca862f0c621d843b287b7039609c46ba8744853b2464463804312922a7437b826d052607a400687f90f720dcc207829d0c220a842e6866f1eaa31b435e8ebd0d1a0b8e0ec801f1e190a86021893d1232254c7b78ef10006300a14ec7b91232231c0218949153a1bdc136829312ce24f437e89311836147c5ed8479114a2de47a14293868e0d445c2895284db259c11189610c4a220c5d28b308453246449e88c7120e09b43f7420992c207b631281df8dfa2cc20d2c27105522ff20d0cd791256246449e89610002107c0d0896713361ea40b285c71bee20e44e68b1a82cb059449541a18d021be44a48c25126105be4a98049204505965ca895282bb07142e0893d12ce266c1b086e912a618944a485c71659034601a8967125627ec50d8d8d0f3a237c47a8701126235ac6988d68812324f453d896080e72cec46f404381222584396804308fa295c0398919118e024402188df12c229644a983511ede1ac42ec89490a72038401a89670b5e142c006822319f6241c13880d1062234ec498816503ea078c551885502b905961a887c10f7a21640aec19f156d03462d78b9f196d010e495809112c200d44b3872d00e6246428588c71af2010c4a980491ede16bc49884b901a2237c40682350bb23a144a48b7301a614e45cb40d192c200d44b384b906a216bc00681a11592241c40889fb1fba26f455b86cb033d010e463807312320034495809112c200d44b385cd0362237c796822305ae077c40d88150efa1f144528f55023e241c7b182711932010c17a80d301ba31e426586110e2102460398919118e1a14000816f12921bdc4b381650e62241c048847d0dca35e449582a11392205c0ef82e30ae20c440f684568123059439889070d0a00040b789490dee259c0398919118e17040d280090122237c068815d0c2221e431f85c7067a314c6bf865916c9057634280010dfe02440d2816f129201cc0ae85c70ae6032c16b415d81221a1400086f701a20594398804917960a4a068c685000205bc4a486f712ce059439889070122237c13888c7043a06940e2815d10f2034406980cb0dfe06d44908a550dce2d9a0aec9490b8e2822068c68500021bfc0d281650e6205bc4a48685000215cc37b8091053a06d447a86e712ce241c46f8271118e087403989190b82034476d846d20921f043de800d0ea61f645888d0f188902460d281650e62241c342800102de252437b80731232231c2e082e301ea15cc3738f23040a096c04882091e5605740068229138a041c58887530fba29e45c942098012339437f8fae834b0594342800102de25240d282e304121bf41804209812a2c5c79586e701fa08242bc833300150c064988685000205bc4a486f7034a0594398896712562f2c25c83010b8e0a861508906860324ac171816502de25240398919118e15c42b9831101a62f5c7a2879885c7059439889070d0a00040b789490dee259c0398919118e184443c8d2f0dfa171c04a8931125612e44e48e18834b231c0b28731120e0714342800102de252437b896700e624642e088df04e2069430888791a5e19042e389c71ec631545e3830918990696342800102de252437b896702ca1cc448388df118e08740398919034a15e40698bd70f321294169c6ff11e9069634280010dfe069211cc92b0e0200e45248930834b0c4434280010dee259c0b28731120e237c13888c7043a06d40d28d29125506960b28685000205bc4a489210b8e3f6a0b2c685000205bc4a486f712ce01cc48c88c70b82069423e89d712a621e47b7835118e2295c376890702ca237c1698271001a24c437f88f5036a08e418883710fe6286c3de8c5f1ee6)) (q (ReplayFast.packedGroup 6 0x21e07681e90df623d4483873b12ca258449e83670df203c44a486f712b604c44958139179604fc695815d09e601c4049816f12a6021c1888de916b63f2448b408792a62524043861108e505be36985a50faa15042068b5b112a22343d589f316c6079417b8b6d185d021e4a489531e3e17242df822b038a21fc2bb88951132034c5b18b0f12ee197c60c825f010d05766958949026224ac37b895b03d2241c38f861102ba16942df8f1f118e15bc788415d958a223c44a89fb16c61d4c22c8033040e082c10d80d301f6231c0e2865b161e04bc4a98659020e3b4209fc95b12920d9c36983bb0c9a0cdc23989531a3216943ea854113e62d6c44687ab05ee07946174131867213ec2388045144e28cc38f40f18df225944b085b102621bdc546854d1f7e256c4b289610b6224c41b386d3127a2b14078888f112a223444b8861150620fc09f857d18361dbc7cb8cdf029f0d5c3f68322827f256c29d89610c26254c602834108e904c64b289610b621be44988907127a2b142578439112d04ae29f812783ca1eaa078c4170cba1d62076c6fb11ea241c4b288df151e223c3de8ad301a61bdc4ad86fb127a237c5208965200606d4076892b11ea241c12e86d312c203c44a485b11b4a25b429d899f111e0c4440180331a96147a078c95b024a153437c893101e2172c2bb857306220ce43088a27123201c42de841f1b761b8474881bd0386290c32e80eb1baa12c43c340f192b6097436989531a3216947778eed111e225422587bd16c6216461085831aea1cf2076c8f5120e09746ab8964812b144c20b87ff092d01e6230893880e701e403e805480db01cc47a406b8316344a02bc3370725011e406904514e9010e03580010dee01b402b85df00d6000404a857301a6010c02388c712ce266c07688df0446299c16940ed80d6000437e804300ae01b40358001008e24ac2ef80950ae20cb419b857301fa008407a803f12ce266c1888bcb08ae20544528d050e190256021805700da01ac00080471256177c49e861110f218f437e896713362f2c70d88a51152306c40a883f1b0a3dc446f8311101a2ca439c40478bbe011c31e8a6a80d7015c03685df01da237c035847f067220d404a8df50ca60e4c2bd8431202d01ae021806d01da237c65f890700d600d449e899b009202b460d80d1162903b603680ed197e241a076c03512ce01b402b804304e203c44cd80ec81e320d419c89d308fe177c78b83930d5e0642036c043118e252403688df024e254c2d180f1120e04ac01a829312ce25242c58d20825701b446f82d901e3015c095847f125e0004807805700da237c095847f125e00044b0812712a6231c4a480e1008624f407881828257252409389530a72231c2d1806d11be0384021893d125601244988139179604ac4b38223184e0f440f18b97102e206c1908319132e1f14508412b918e01b446f822302561bec0da412b929201b4093892b00922f2c021893d027204fa078c0f11b99049e463894900da237c0708043127a049c483821d025600d44b38271026224ac4cd87770d9a0fda098c06d11be049c483812b006a259c13888c7043a015c4a480e108fe04c44ad858b123614ec4528b790f7e1cd42b241318256010c093803512ce01b446f88c7120e08744a480e10dfe23d46358a668257000437b812700da1c8446f4127918e252403688df01c2015c021893d0446049c01a8b5312ce24ac6bc8c271cce06d2093c0570ba627844b088c700da237c111894912ce220c09388f482470f0c498406d9292015c02188c700da174c095814f047e273c4b3884512c21894495899b0b6a1c2445288a7102a2d8c57e8f71006600dc09180bd1cda32742c9865919b904ae02b806d0ba6010c0d8880d00021bdc39c406d9ede01b4483894912a614e402b8043127a08d404f8967053e24ac6bc804902722cf460d8b8a81e33d9c452406d80ae28b411f82151c1239b4065847f15f20b3452840578086231c02b88df00da03c44a48a9d0256254c29c8131025a1fc2098c05711be231c48c804300da03c454e812b12a624f411f81311fea0d44006889b06e60dc44b0840f062200d43978fcb12ce28b41b182d50c7619c41648c0d1be6008423183a707c504c64a489530a7224644958d7916e605bc434881e825708fc0038001123225844a486f703da259a078c23f123224f4078806b0b8e39e4000812b090503c64a98cbf12c20004211818280db015c46f8043127a24644638907015a027c4b380f10262254c55c89310092025437e806d0bb2194c518413180d6171c4b0800102ba04ae04a860881e3010c04f896700ae237c4638949153a04ac07881b112c2189411440f18086015c46f809f118e2a744b38907127a02b448c8953157224c437e80f0825b26f4355412b92ce246449e892b1af240b44cd88110f522a0c0d8816e813f00d41244057918e24640068043127a07a41118057125635e47968039013e241c0568a5b02721be44cd409f9af224ac48c893d0d02259c6c28811150605bc5ac81a080af231c11189190086027c000895b006a259c02b8949153a301c070809910a21f146cb83630259015e04f8001006a2464021812b00ae18443298071197e04b64b388c7044607a449e8907015a09c44bf88a9115620fc3ab8cbb1e7220a40cb81bf0e7e) (ReplayFast.packedGroup 6 0x15425a8cea80ab16c45628897107e02a2007c96112ca16c4562888f1092261c2af8897107e22545b18087057624f40078017062e0f1463a8f97032238d40cc876d004a1edc0e380d70e89003e4b289610b622b1444788490abe261c44a8b630156021c15d893d0272038407181710ec2107c3ad800f00aa26244954055883e1d843f483110b622b144468a83089a0c8c17b813f006616c456288970ef6223454186d3044e015209fcd4b0ede24c209cc96112ca16c4562888f1092261c06980ab010e03c646f80cb85223e4a055c96112ce025431280ab111e286c065899b2069032e4b38961012a189405589650b62032c4478849027203c42af4139927a259c4b080950c4a02ac4478a1b17b624c429d8b248197259c4b080950c4a24f404380ab111e286c226888d150622545b1884912ca16c41b380cb03d204e429f853d169a1c2c26484c7027e2f0c6a087e6827f05dc6de8ff082730d9c312844d0b620aec36983290abe2d3438584c9098e05dc3ae8761027e1fa41918cdf1c6a143439f81bb0321032e4b08087012a02ac44b883f0ef622345418895111e24f44b389610c4a286c46f816f06ce113442489650b62032c0708139118d05be13c84c90e2504e62d88625089a0d9c06580e3024a2d8c15d86d30272157c09f871303e607c40b783c518ea3e5c0c883f503323d220b7c12506ce11345b182bb0ec205c43ad87e9001e0c8c02accdf0a1e015209fc4c70ec205c43f4850d169104e63128e7d11ea14e46dc895281972c1c2b387090e1614f426484c704ee2f72055c9650b622b1204ac96512c2252405586110272032c5ab89530bf61844535813f16ae254c230893112ce259449e8c1b0a3e1f54415883b0c2a18ac12685430a8a0252065c1391292259c05589610c5a18ac308808712ca1b4c49e892b1336032c43b88a50342223c44a89fb10b206940b785c9027e254c4988bcb00f235a422b807d0ec226443f48b1d032d05be308816e834b166c0b741a1958a28d43ea859b0b7e086c4a988c71dca36e403640cb9486032a0cbc36712920c44192847305fa0bdc2c08952832b286c478413992ca24f448c89610156259c66481390e0e2734590413992ce02ac664896112ca24646bd888f14361bf403c40cb958a1f542cd85bf12a626a446340ab9292032c055896712ca258438488a5148631443ea8acd1e3d032e4a480ab08c204e448c813f0ae21bf407684610dfa0f5c4ad80cb129202ac4cd84ad027224642308967127a131c259896512c22e940ca89530b4a1f542a0888f112a286c4308859106e180c71b897d0ffa0fbc1ce4195929204fc2bb870108e225942be8f91032a04945368a408197266c4a480ab095a118409c8919027e11c44b3896512c2196453585770dfa346420680ed07ae3e440ca8c51111e286c3808593087e032c00541959e3e089c6a78ba483232b144f7869a8273259c49e84c70992130c04382bb12ca25842de841f158a223c44a8a1b16c61fdc57a82f303321c2c0b98bed0ebd03b62b88ea70ca902ae4b28961127a0c44055846113363ddc19c89190b7a107c562889516c61fdc179836d068e196437e85911a3102ae4b3896512c22e241888a4301360ce46bd8918813720547b8408792ca2584483808701da246405581391292026c19c899b206a22945218a350faa086c11589531e32231a04dc96712ca24f40c8888f143638e404d4191946a1f54110822b1e3d04e604380ab12ce241c4b28cff111e286c71c809b127904be256846a815703b4043896112ce18944a4862d0c56184448c890712ca02ac4cd812f02722b1444789fb027e05be2b8815d86223dc209fc5c9017104e6483859b0b7e231c6928fb511bd04be4cd892b1292259c483893117963ed446f812f0b3616fc69288c6825f2b140d68b5b111e098413a87e50eba1d843bf87e91c7d02ae4b38625129218b4315861112ca24f419c8b571d2e29ac2bc8953118e166c05c80d30faa08ac0e28461112a225c7518b630ea620fc13a812f015604347dd40ed810e241c4b2896106ce16f45628897107e03b44a481390c2204fc46f815d1c961184683415d927a16f456288950fee1d4c5b1841f120e03ec36e88c6827f2594562888f0f7a286c1b38967044209c409f80d303fa2acc01984ad1faa266a09fc965158a223c50d896704e2392c03c413992ca021c4b085bd158a223c50d8967120e04e44bf88de827303b44a48965127a021c4b085bd158a22545b183670fde03ec4478a1b12ce2f6c4988bd515ea06dc0098233029903b649e8965010e25842de8ac512ce0d9c2a68907083e22545b1862505e63d2c57a81bd038603b45b980f186221b7c5a640ed8c4a16f456288950fee223c50d884915b20db42af892d0ace0fcc29f866d12fe03943c78870810f24f44b280871232258439d86fb01da03c47598897107e22545b1888f109215342de86f90dee24c44ad8fbf0c260c744838961123224f457a81c3015a341c04884b5155e1d72078c8f5120e252437b86f912b624c409c813f081a03c449584fb08e201141e08a2716ea231a078c5410b7a1b4c2218d7b01e227cc6e8889503ca0da40de834a827f252420f81e91e3e08ac5a2889516c61d4c3fb86dc82731be4498831101e224ac27d833b1a5604c638f8deb008a289a078c4af1529))) (q (q (ReplayFast.packedGroup 6 0x266c02a890707ee237c03c80491836011c58f80d1107101e60d887391f85015624180551292010c2f58f5500861c744b3893d12c2283c03ac92b0092048a02ac04309061c744b380551fda237a02ec93d126211845af4055890624f4382847f1256266c6bc8b8307ee3b9c47a8815114a40d465f80158dfe3322001c7bd002a031456b87bd04ce078400a80c503ee00cc03c8965118e2a144a4807501aa31a40f486d3000601743e48a1b00aa02ec3b287610f4e37bc40181390e2212e449581a51232170c37088950fee05ac0ac804f00b105ae0f08c6101b904e61068632817703140fb803303d205c425e87110c220f2405d88c7034a068448c80c1a00e2bba02ac7bd04ce078400a80c503ee00cc03c8965118e2a144a481e90da6000c02e896100ea034c50d893100aa05c4060871109960f1c49581a51232170c80386e0818318840b5895a8177335c49540558f7a01e44b28015118e2a144a4805d12c224c402a826700ea034c50d80bb167e1c4205dc0750f7a01e44b28015118e31a43a587810eca1e9c0f486d30006142c13381e1018a07dc06a87c9099e03045f8401580f225940f481250272066c00a90030175066e09c812500ea1f2450d826703c224f44f68e7d0e1a05e41e7874b0f02066a00ac07912ca089c02e896100f2259403a80d30f7a286c424826703c207dc0fd80151292004c11a401583c201e403a805d12c204e406d87bd04ce07dc07180151092286c069896503f6075c0e541fb8066319c60e86110e2212b401c892b034a11ec4a4846b1fa20c4433b8ef512a5072e0098228802b04944b286d31092166c00a85dd0bd2174449889491232254c5ff8c5f15da262a0dcc47b1bb904e63de8ad700f204e20cdcc8100ea286c73e817904ce1c341e787650f4e1d843c5874b0f021f240f080e715ca2fc20b5c6351c9502ee36981e100ea286c133870d1cfa0f3c05d880302f2142c3de81f708a2133c03a8a1b1cfa05e4133870d079e066c5c340c189961144124876080eb1ef40f0826700e901763de826703c2017403ac1fb1731017603c8fbd00ba1f2450d826700f22f84260870d1cfa0f3c25f87650f4e05ac248878d00ea18943de81e103d2200c0dc812512ca000c06289490b7e32c40fb887f0606065c0198895034a1fdc64f891880bb01d42268a1b04ce01e43868e7d079e13043de81e91f7a030402e8125044a000c132850b099d0176060821d143639f431282670e1a13045f087c900b9030603c896480eb01e44b281cb04aa24aa02ec05d00ea34d40b580c1195e1e9202eca1b1cfa099c38683cf09822f843e4874b0eca1e043d3805c84ab087450d826717c21f2447885f70efe1e8c02ec05d02d5087613387bd1c29072e50d82670395066e50d82670e1a12fc73e83cf0f92078410e825682d7099c0f082551a6a066c0b542578176200a124cc43100508362a48623041908fe2ee8e10846b17740eb8229846e0532106c7c918c217fc106421d892237bc0608d34841b016412b40bb82f23cbc0dc407980f202ec50d82671262072e6b5892a81770834024807980f2252450d80bb1fc2258205dc14b008501e638281cb00f2010c106804908fa1bf40a580ba841b283c02141f39e421da20f8c34f125501e60e58a1b04ce1c1449880791ad611f449541cb90da010a0dcc55319cd069619c847b08dd04be0978ab2832f0bec6484171879a0f2c3884169897e3a8a04dcb690e1101b60218007047601b42f3803100923bcc78a801302963e1446f406d800e2b1c02140078df2026c0038043142a21b4290806d01e31bf4000406d8e02010c65f880511be010c0f4814b0851001e07886f912ca001c2568967146a223c50d870100da1c3407d825b200103c600386f912ce25940b48a35111e286c04d84ad0e1a096c0b8892b0e022594369896711ea312c3ce89070462081c01980f082e31be44b38169095a001c4b28171146a223c50d870d04b61b4c04d8ef30e02065c62541a18b5a170c48c8b5712a505c637c896512ce001c2568d831eb505a626988c712ca1be44b3870111ea05a446f82670342026c37c8967000e12b40b88ea30b7e25820d0c9650da60b3a05cc2611d45026e37c8967000e12b404d85c70b8a172c4b289610156231c43f8169111e286c380806c813702e404d8042832f03f4456857482e3001c256830b09aa1ccc0ea86470d761b0c1ff8527146a223c50d806d0d4e35c4016416f8b5a231a0b4c007095a0c2c26b84d901fa259c72586110dfa194c0008e7f12c9053e73b804281e3259c4b28a35111e27ec50d8a8908bd026e2f080b8800f001c46f80c50436026c37e80f112ca0004329903f1c921a7443d409b800e237c06284ad1c9603e4270830b1de6259c04d8139844e259204dce4b01f203bc4ca8701062201b404d88a481e3001c1a240c58086231c1128964800f086c00380c501f6010c463822f12c90316078820c800f086c09c89650086178437781690a42118c151800709c6031209cc13901f604fe11788c68273086c10280f197de392a02ac5c5017100562e880b8801f25944b085b1158a223c42480ab010e24f44c3855f01a6003c02a841f082e03c44b285b1158a223c4fd893d098a33ac24580150b622b144468a83112a1b4c49e8c1b0ede337c0a783230682317202ac96512c2) (ReplayFast.packedGroup 6 0x2b5462a80551a5a396c0e840558b9201545354357842a0ce47d085c90aee29ac08d811f15aa00446af804500160454010434f847a3b921a5c66f0d790d0607b84650af10a7e0eb83d316d5031e3698a83192e26f4012886f0cd616ac1a885850da61eac063829f15de27a46ce433f80a6117219ecc9719890ca644787e5143612cc5ed85fd04990c9629c8a63033e0a7a190c3150abd0c7e3218ccd0b8a03f41bd41c7845a3f1a024c0490cde1a320ccc2751e35005e00b841118ea189c20e84b1032214640cc80ad038e0c7601287b6862f1bfc4a5430b8bb60ce423d843506060e4c07c8010860711ec76d8cb2860308c43a642fd9a7a2eca17dc9fb0d923e0c22b8459032e0c6c01d85490a8a252a0bec01f02f90ba6174845683cf01640f342f793ea27f419b89b285e7108400c880e8327064c07542078c8a28e2049c0211366024c10342d9863e280c646403b8076262a167c73f03950b3680e888c859325244ad896d12c10b1636581e30fd6158a151c22501c2282c6d342a186ba10ac1c8412f84e207f468d80330ac60c44097417584e605d45fb42578082095a14fcfe70ed9052668e8148853b40442b9429b8b8a0122149c5290a56069a136c01d067607445e94265852a1a920a4c6430e5233d42e28295020a052212fc64b070d095e0328fb284ab13dc2558c1a825b178c2788a2702590926005846c804f00ac0138f64848713bc324833513310906526871f176a075441141f79cea257c7ef8436830b0cec0fb401b80363e940c289ac847702f400542398bba08d61198ee48453405c7ca421f97de11c210ec045174e0082106c29b0af108262ed8cb483ff0634004810083f70f7c2b78f9483ef19142ba41ed8102133a0efceff01350776603870883a33a1c23841cb8c4618843ae41b1893e126c6f784b50ec1053610181ff029906962d78a7c834326c4384419b9eea318c45d4171980e39fa0b5cedb1eb23b720b2cedb08f63daa007c953129214e400741598dae1b8444488c11b4e250a0a7c8b70b7e24920a5cc850a6905264af871f03aa2ed209cc1d5176504de11e89f5047a177407d81d7029a26cc32287550ae904b665a80f91769048e2bb8309135504662658c1e820b190c14a838681ff14ec62740f789f611c419d8d2b041503c663386370c920a52077c88f12e1035611983be81a303ec06540bb8c9a1ab204fc5dd14d102362d686e080f3278c1624075865611a2036cd5101fd017601f847101123eca024c6350092334202ac60d0b25012633786fd0c1e0f541d98c6c808f340c2d889608087000c1128ca0806b00d425f84bd0ec900d6386870904ea18bc3b2400780423b6c52240018002010c02380070afe241c38e8967006a09c4240892b1fde24c44ed8d6a808f010c78a8000806b010c00080070bd612040464001800e010c02380350bc2015439680010092237c71084a90d4627e2024c00700aa1cc44838035013e259c13881e9008e24ac01c821f047223d40da855719c234a44988611062234dc0244055806a285402140358086283c0238049179624c44a489530a7224642d08b731256001c02183510daa017401a872d0bce2e844b3801311be12e402a8a2f172e204406989bd1f16052202ec9531232011c4958049126225244b08001201e12e43128ab0808f010c003847d1e26001c03a8731120e1c8c4b380430bc22524023806d12c2000452f82d2808f01b400380430bc22464023896100ea1c8c4b389490c4a166c28f85d512a63dbc02e88df0a7204b444f4075800e11f402a86f080db001c23e8dad0085017629c8351000e010c09287230e62259c4838bab12fe09c442a88a5177a298c5bc8d110abe0c543a140558476010a023c00708fa011c4a486fd13860002023c0070086153437e80f6800f010c023882100ea01540008961008e24f4021895300da25242f08a2b110a15cc2b8891901de03e418883330676169c0108b6100821fdc236883d000e2ed402e406d80aa000437b805512c201d402189670c4a01b45988f15123101b602a896112ce18944a9859d0a7201d4023893d00da11a4188855f109e1fe45b0891900863c5403ac043008e20840218047127a01544b0816512321c744b3807510da252202ac047127a010c01a8daf0bce01544958fef13362f2c1fb808c80ab010c08c80430bce29d4023c043008e02ec46f814b008608ec02a8043000219ec023847f00f2175400981dc817701e402180550baa011c23f8013048228842a540798086015403c891511bd01e602a804304861754023847f002607a40e8807900aa011c0a780010086258412185d51b1211fc48c80bb1a6e15cc1998137187502ee30881de80f3015402380430486175423f87da80ab010c02a8e7700aa011c00086f712ce2584021824308fe246403c88df017607b44a440bb8bc23b9203cc04700021bdc4b3895308fe24644b085a7127a107c1a8804300f225242f08a2b0ae20c441b686ff0fe6024600188f480f3011c00086f712ce11fc104891880ab254c023847f123224f40218907015a015446f814b00021bf449e893118363bc459b809080ab027c49e8047120e02b44a9847f1232259c55c893101e2011c49e847f1232241c056895312ce2ae449880430bce201437e81050085011e49e80431256120c2f5871d1af2)) (q (ReplayFast.packedGroup 6 0x2934324804502d6082c4f281fe890b040c1b7421587ea0584089821488eb0ea400544058b1625fc4b3432b814e37520a2c32b1f21050e0a181450bd2004a19ccf0b00150bd62218ac5095e2ad213ec6fb085105b62318f28825b07a4112843880830dbc2028be7010e11d46b28405025a3a6c74b8a2700820bd403883390bc615dc069861112d600cc02a87050576237c3ef8a35111e1ef443081f90d9607840f187450f9e09f40b6895b1ac2181223ac5e3067225ac1a2836e880b178c76c847b0155056e005903b138a056c795418b89762b2208dc4ad1aaa11d2015c42d00561c9c38f86fb1a560a5c4218a1902fa07641ed8bfb080a1afa034c48500d2121a035c6771b463af4016842d09261af2013c5c5041233d42588c79031601ac01090131876009c532811b03b200b433b842d0d79091610c821302360912093c12713190a7639986c307fe149c14e44d388d611dc01044059bb210141f144c5816a19da1fdc7330a6610741708b50853b0b5417741398e6610d42ed87d70d8604e41324259874a00b204fc733013d08fe2e2838483671ccc23e80b50855060621684790a65055621a8b50828f177439981d7016a29a4817406380c610ba085c7330bba075c11f8013185206cc0a340c982aa042c06440f3866e0cb44d9893f0451033663c85c501e603347a8802100c20962032c05519ea1714258828118f217141558027053a060412c806900ca19dc7b280211be20fec00d44b1866615c21eec6190c2e1d7202bc43100ad0ad62348b5507e9084606580fd01f608c4148871709f6024c1c883dd0ae20da410a85c51e3904866f282b50242091410844ab9bde1d821bcc35306320de2254cce91182170c4894109821203a20d8c4470da63acc447888d0fca2a0c0958ca7187a2aac0d844a589763272185c5411ae63d3a181c5410cca27aa104c30b0606191c10444a184e6264224dcac509722b2a194c447111e0ca43108370810b078404244918d260f2434c40498b8a0122245c6cb16fd12262458508890f122c3814005891600121dbc48b076d0ee624583b8890b3f8c498406780ce24c21d7c3af1261120e26d89308903137c498406380c624c223fc4dd12610ea61d4893088fb141449844798a0624c223bc4d9126111d626b893088d71354498446389a624c21d2c3a512610eb61d6893080b712e402d43bd898e0ef2024c63500910a76004829c88c316d47dc423d8e0a287a09dc23d027511760c78d32800f11ec00344598bba3f02228c22f153103062e180c08543173c15041d38cea074a078c72b01e1112e2e48a72887f11ec449443d86ce30b2023c04706dd10ee801836e87ef3bf41fb4309981e0dba0b1c30902c510e63d88410886f19dc6d1442f895624c2000c00112b9021e000808681570004055400f8002003a026c001009910ae0008530885300045204423800238b220ec001179d10660008fbc882f00047df4413800227c2122c0010489104600088c2881f000439d43fd800212121fcc0010e6d0fde000896287eb000424443f38002249a1f7c00111b50f9600085f487c300044a243db800217ca1eac00112d10f46447824d06e10ef6317837119b620e41de8512878b0d4c1e28e36878f13e459c403f807e025a1e2c19f0cd10f0e0008486878310bc1c6439788862d6a01bc45708b200dc64e41e787360e5c0f343bf946a2b3476643b3946a0dba1d3c25b01a63e4a1cec291026313ec098439190461c7a0d8c05903610dd605688fc836306c4258849a830303340c041418282069a1b8ca1b17b50dbe000896481c728d434280e301b60384463836f111a1b4c1b887ab0a72254a1b8c8990eae37bc3da88f5120e0974509436f8a9a00c2110c2211a990db632f8e2286d308547368e0886c71b242aa8db086c304ac64d4357844e25c2197c62302ee2fda17bc4c70c42026a165c62304d22fda158cdc318f109266038e3882531db43ca812880eb01d412442af800628da04fc1d7013d0ab621a85db0d710a266d385b901c22c1210fc2ad055d022604480ae841f075c11e82ea83a308f417b40bb80422ecc05d4073946a225c3bd8073191106ae35a8359147504ee5b584e506021ccc679852d02760b2c73981619452092209dcb6b03ae0bac16a8e0d17f504762d58ac480fb01f413d40958bc63b62044c7470f0901764468a83112a2d8c3698c971c6a2ebc748405580ba01542e48a6b0c1a3d1a02ec0551aca0ce42e48ed908fe3d347d08a6b0a9a01746968e9b011201040e68094816302c412c40898b920ce402a805d0aee0d6c1b0813b1b1501762e48a6b00aa194c6b28de500ba02241ad804114c9022602a85c9067215dc5358df11b161a7c5fa405d8cee3c1202ac5c914d6015431a86530c860ce47d0835700ba3154022832f08e21c0c04480b10512083c15b86771da902c60d5816080bb172453580550ca63b6423f83390aee03d408f811d048a3b5477b802d05aa02c434e86a11b92087c17740558b923b64008847f06723e842bb8a6b06c20154326863d144e2ed42388045008201ac04583570c52091438a8eeb05620bba02ac5c900220d8419c857700aa03d40e8805d0c110d867a683390b9229ac5398f9107f210ea0e8c5c9067215dc07a8fa114d634b472d84711d563e4400540558b920ce47d0857714d6) (q (ReplayFast.packedGroup 6 0x2d8c6bc8961120e106402383670a16256c0048d6112a615042d2898f0da2274471b8c2103ca01dc3a081bd038a1e4a004c95b0df600144958a35112a2d8c44789fb12c2241c052804706ce142c2e480c301aa0a944638bb3039a16fc0388299001219646918f79017a021a004c5c91d7a16440048a9306b602cc02f803e818723d451a888f0f7a241c0da87cd11bd021e6a982f280ef28d444c8757112a2d8c44789fb09221a64043842100ee20240ce873e817b0fa41f5806e810f124404340a9875a0f8a052c6f70df60014052836f12b625844a48d79036a373a052c6fb008e0d9c285800503d20dbc483895b125625844a48d7911ea184c2d8853b158a35746e7888f112a0794424886116c6105c5708319131a1e2440480a5084219741f340a5832225dc0e180e4814314ec4c3408785e61a62023c6f712b624641b786fb008e2584002892b1af622543a98b63111e1ef42de88f5120e15346bc84130afa021c6108cc70142071c46381c51a46105405282a70eda25e43ca899102220dac6df40a59af622545b18d23082a16f40e28cc7184222643ab8753111e27ec5218077188a26443b0878b12f2054c3b38109150102861b7896f0b9608d40918c5b11bd021e2be80051af20dbc6bd888d150622543a985bd0da6241c32c8c970cbe3d1c0e388c7038a04a2004c009023e3c244218b80808f00141b785b3111e21240d7402786260e6c1a48770800b0dbc4838047010e190c5aa86fb0142011c0438685014a001401390030da633ac49e891911ea10a40da89530b56097409285dd023a223c44a88990f7a317c42c875715a6034c5d8895b06160c0c3b680250e8a1edc05680d903920b1a053c1e30e8902960029003008e021c66680d301421bec47a874f15a5028600288de810f009c043409d854e333a045c4b50151011e37d8949000a06d421d88df11ea241c01383b3111e1ef41b7822115a622643ab8897107e021c3428429024a24f4071825d089a1c140568c2315ae011c73882a709fa0c7203cc43d0641011e28a8c8309a1009e20c80470df61bdc00280790116190c1c3802719d60dbc80188df11ea256c4a98a35088e15047c440798e4e139c23d807881170dbc00286fb0dee400c6758919129206d44ad85b701fd011e1b7800501161bec273847b08d20c44620803317ce237c483843b129206d447a80470591022e1b786fb083200141df888f112a22643de87f70eae33ac46f89070876258448c81b511ea16f4223825d15a603dc401899f0186013c3a08979037a0a9c6714079886a027429b808b08d9011e023825d133d00164838ceb00f2001469580a509de0834145825b06de121451a888f111a02843f286f70da6252447a895b010e24f429d8447048613e43d5839504a2127a052c079000a34ac277828b04b60dbc24283f502c233ac51a8907111a2a0c05e86d3014223d448c893d054e13e43b78c3d069a2272050c8990eae3cdc1614079800a0a6414b80070a16001469584ef041a0a2c12d836f090a01e437b872719d619242198a35111e223444c88610eae028448386850da6252447a891912b60a9c223853b018e04ac05285b71ba10296127860b07360e6444e40a1920e0b0416181b7014a1b0c35f85330816122424a80a115d101e60028d2b09de08341dd828b04b60dbc24281e9022a33ac03c85f9120e3be44b086e311321d5c44a885916c6223c424888d0da603dc4a488f512320a9c223873f0eda04ac3c480a7058e070c0e280e51b261d12053c73f057a029c3ae8e550d2637ec1a88825064904560028d2b09de083477c83bb04b60dbc24286e311321d5c675896101ee241c160832b058503de371888d15061b4c48c834d09fe2f8a03ccef91232241c1b688f4800b1bdc0d88bb508fe12b403c800501ee0454098836e836301e400280f7022a0dbc238820b0622034c4f2895b12920c247d3415b8b3e252207bc4e708f611b2002c07906de03dc08a8005095a11fc5da813195d624f44838949118e13e43a8411582623474207400581ee1bec03c836f090a021c6758a350d0a0d9c369888d112e2a0c41f8005127a241c4a488f512a613e405684470ede04ac4e5851719062d3a002ca83008a173c61b8a5d002204540a2800b000a2bfc12a834717c504561dc8115076d03de03c8be709ce01e423d8f6b04be01e4273847b090a0dbc2348311059101e637b8079176a13ec23f84e7095a0dbc2428aeb03361b8c44b883f02b60c44233820b01a603dc54380f70a0e3e9c1ba415b80f2139c0ad83f508dd056e03c84e709f62ed4575816708fe12b4242836f03361b8c44b883f111a2a0c44787e503d224f427c88c70a2a111c3b7850706ea125c24c834703b60e540f3830f047501e637b807881ef24dc7d3893280f333ac37d836f090a01e41fa842308da0c44019893d1232241c4ad88f5015a03dc4a48afb118e2d14525845081ef13e4485861f0c3a06c203ccceb0df60dbc242849309aa1b8c44a88990ea61d5c48c890712c223d41b68afb0262231c38a800d038a2a0458880d3020e03dc6518579068201e40ad833b014a0ae410c436d888e25844ad86e3112a2d8c44686d312920b24309812b00ba0c541b6889c89ab166c77c8235095112c64a48f7f12a50836695828b0c9a0cec106847089271c9c1c381310c96) (ReplayFast.packedGroup 6 0x377c39481d707fe08dc16a82eb154a0a52068c08b000a0344078823701d61bdc4a98b9d06de252448c859f19d6111c08a80fd025224aa068c08b000a075c11b836f129203ac4a9859f19d61ca422386f7173a04541488af101a2083c168892b05aa293409483ff0bd2246208ac08b022a111c1b781b511be200c44790288253001414886a8822b001411b828505562a4207ec0050522124a068c00503ae1ca41488b6b0c920e42045c00f06dd022605a82b305e1010610f82ee801f00140448961127a003c07e892b0082231c2df8ca90066022a020c041000a034400740fd8082001400780fd118e32a40658231008a034c07a881d0452002c0d589188083003c4b080411291022e17a8cea8083001406580d31aba30ca007c00f011209f2007cceb12c20014044893d11be003c53b89530b4a022c48c80411256110c2578b1880831bdc020408b92c20014044893d001e29dc4a982cd1af5005e1998066801f022446f8acd111e27ec00b892b0f7a089c4b08949000a1bec21481b5046e04a478c800e802f022449e88df159a225c41f889516c6223c424822712c225242d886d3000a113437b895b0592184c655867f1aba003c06d81150d9a33ac2d886d318c2005c6e78def131a1d843f3808b083e0c8a094c039042e351a075cf35000902864a089111a2a35ba044c6d30112028437b86fb19d603ac495896112b623d44a984430b4a150405d88df1c4a223481440bb817603f6068800481d700140508ceb011224ac22186fb11ea1bdc4ad89610da629dc46380bb0b7e237c0da80c50dc2223c4fd87bd0fca21842248803031631a42a480fd01d604a207ec15301f904a65c784ff113903f64c68aab07ba181a05dc0050e560a44065823101fa069c05b80ba81431bdc05083d501121b4c5ce8d791292254c6b0895b0252237c1ab888d1c4a4092094c0891256258430980050da60a446758ca9019608c401980d30df62af44dc88f5108e213c095885f0f56281c4d386cf02a21292050c089014235e437b812881c7038c2b0412992c225242d888df000a1b4c4ad9029022b14ec447888d1092389465588f5021336e44634101845e10e2071c6110aba2c3438f40a1811200143958291014232a406582311e6a069c05b8d6d1c0a004481c86ad0d6a148c2938a9f06ba0e2a050c0050dee0a440448ef91952032c118803301a60284495895b1af2252448c861305b1028677c8925128625547c38acf1225022600280a10e56038c5f38ceb0dee1bec0448a77129a30cc0da89531ac2294c48c4089800a028439580e317ce33ac27386fb0a160aec2548961186623d40da88df1232231c0628aef189e223c44b85470a921ef43bd8ad718d2022401984710e8a0c443b0841b018102260448450814333ac37b84e70df61b4c050810107aa2e744b0810908f630cc0da8949088e184c67c8d1682132e741ea81b512a6358473289188203028467580050df61b4c0808f35118e30cc0da894915be237a080c0a119d6001437b86fb0da6250c4aa88ef11b214ec0f084470f56223479a812d02b1028600284e70d5a032c30880d3031a05940808961186625244a989191f5a0282080c0050462032c48a830d020103fe000894312aa230429d855f1342369a071c39d0009037e22381da81b307bc6d840c398be361c40140bd807607e42a78362801308cc81b400586de33ac0048005120e24ac49e84af078d01fe424807f0cfe27ec29d86d308a611144018c9d08b607bc7d340a58a76187c06f856080ff2b84061400980120dba03bc84913f6200c6058564805700e413740098dee0022013c0391fca1f7a004c005125633ac22186fb11ea256c48386d3004e06d446f825d0012254c2a089508013002401586fb11ea241c01388df04ba06d421d80051256190c6758443168e0c446934027800a24ac004802b19d6256c36980771dc602944a981c7118e166c2ed86e11232225444b8859004d016618d8313024e1d72013c3030a82110c1a880271862129a015c94901c6254c483802b045a25c2015c005125600244ad894901c6254c37d80ff19d6110c47a859f0a76241c369888f112a223444b884913f61f9442c812b017a036401588c71b0229fc2cf8ae1088614ec02c856308b6115c03f853b1b7a2aac1a9877080b30c6464e874500b212ec6608cf08057002421a87270bd2319409e86b903522ecc015868281b314ec308871901b215843b180d32002231a05ec9fb10920014495800919d6110c4a489530b3e1c9c48c8b73158621a422b8611046612b438f80bd1a5503fe47a859f0a761b4c21d81b511be25c444788490f7a200c2298ae10cfe321c57140e5993a302c2b140e392b6252429d80051256241c36980090d0a142c0188309038e231c370888f112a223442489fb0f7a1fdc57086fb11ea1d8c42088df19d6110c09580d901c624645b98457097626446d540e38e4e10d42e786c302fa0dec69581870e3e00cc08d40d98c2229342af80711939031e07084430a761b840ed888f03c621244fd867f0ac6062c64e40a59dc6190c052408d84560232061c67f0eb902f61ed817c816700e42ad40a5854a0dea03bcee3063d011e491853b123d0026052804700120dbc80180d5038d00fe10d8f19038d00261b786f70df623d4002892b146a2234541889510b2))))) (q (q (q (ReplayFast.packedGroup 6 0x4433b82a1179200f60e7802c8073225c3bd89910ec21e0c3ba80af0079009e1b7892b004e2522015c4b91f69009e01380850116400c050802b0b62240c138803917ee15643ef402ba00600aa045c0852006001446e802711b218940428b351b4a12e44478a1b0bde14444644085804e021446f834512920f5401580a0810b237c113894911be009c51a888f014200ac00180010b6236e44774027804e0dba026c00d17c9009e1a2892b000a009c34288df009a251c7b48a35111e286c0ca870d03ba1c2413b85f9112218ca026c027009a28d444787bd143627ec46f80a11a1a028c0028a35111e27ec50d88f11a1a1b340f18c9d1ffe116c6b1899c809b009c46f808b146a223c4fd8a1b0f7a02846868085013201342cf8952809b28d444786d308a60132042c005146a223c50d88f11a1a27ec36986cb0d9a078c0428c9d0b3e128c22b408b91be28d444789fb14361ef404580a11a1a028e6ac80998d9214fc04c40a1800a259a04cc53d023202f2045c027146a223c50d89fb11be1b340f081e30116026468688f1193a115c22d84c3133902660028db911e5022e46f8309000a28d444786cd0d961b4c0428966804f009c1b74085909227ec50d84531006343447880e4804f009c495407f89722c62013c8df004e2b344478005128e000c474822700ef110401c874918dd009e46f8027000a259c4a9859f044e00ae562888f143634344fd8bc10da6114c02686c90d9604640158550809b2b144478a1b1a1a21245e086db0eba11146e88c9d01b23e6a015c02b0eb901061418040805728d444787bd13f600e46db844508b6122c0454027809a0dbc495807711be40ac8018a35111e1ef450d89fb005623c448389491af209c4013402b800a00ac4a34077a006237c01880848057001416e890500563faa026c04d06dd017e39981d7046e022421b404d809a40ac796902b0202004433787330b9e10d461b8c0919fa40c475e86c10d720b541ad8107023e19e40db86110c760d0c02f80b50726028c109851b08fa0b6c04b803300ee02647f4891f00fe22da04cc005128e231403fc5b901c2279c6d34077800a23747f488ce809b001415d850b00ee004c04988cd020201340cd8171158a223c424807f123e22dc04c892280ff066c6038ac5111e212444b877b13f604045fb827904ee0284265807f132222ec4868783007202bc228409383ae17445534077800a0aec20c8f350202013403b891f116e248c02389290c360a22042c00512ce2524463895b01c20fc203bc0051e6a040403b8959128222fc68a8c0705121b2c1514077800a3cd40428077128e00e46a78fe90a2223a203bc0050a760a244628cc3146a2fdc447827700ee022e05984cd03c63272042c005086a173c3998611180e074c7ab86c3128e0fdc462802d03aa031c23e80b509a610aa026c0050832237446988d7119e3ad4603800511ba04044578da7099a22445fb83f10b72223c446832f10921d7413d83611145003e1038092800b106400780c5009a02ec002804d05220314007864302720bfc356404d800a0314007804d010a04140454085818a003c02684e701a209b2026c08b06de003c06280050c8604e4675872b0df60344080804d1192239445888e3088600e42e18b451632223c25684bb096e27ec3de871f08b6096c18980dd03f9013600780c5000a190c068810119d61cac37d86f7009a22fc45788b70702110c01c808504b61c7c2568bb3163207542cd829c810b021440c854101bd013600780c5000a190c09c80d102021bdc02684ad09d62ecc0b381d5053a166c2e286e1111e27ec06589231a2a046a065cceb0196110c49540cb81a20404370888d111e1bdc46f81e11c4a2e4417d890e809b003c06280050c8604e4675872b0e3e099421983c307f633cc05a82e117f61222007c36f018a013400780eb01c6001465c80d1019608c43e540eb800a0a4406884e7070e32e45268649008a05ac0ff820a81c713b400280d1022a32a4118830105aa35b417e86751c1101361b7894911be034402688c701a20014062810109ce1cac2dc80e101fa1b2436680e301d503f606881010df630cc0da81da809b1bdc06880fd08220fbc1f983e1009a088c37d88f501a2104422080e103c238943dd40fd81fa33aa071c8490f7a038c2b140fd81a2252446380d111be04b4495895b0b72031c46f40eb911e369a06fccf7117903161b7808b018a0014148872901be190c108871e81bf022c00280c519d608c406f84470df632a401986f70522034407580fd033625244ad892b159e246208ac0050462032c148872901a20f6417581d51cad03f600280f1846230dc37540eb888e3bfc49e84f91292256c46388f51256254c257884d15fa0de440888170fc204ac4c68997194e02943ae40df800a0a443948c15048103161b786fb01a23b0404580c50dee001437d8ceb01a204b406f814912b6231c0da8953088e2e4206fc0d1025a022c06280eb0df633ac22380df199a034c0da892b095e280206fc6f70df633ac06880de81d71bdc00286430df633ac06888b911a2239c49b8225088e2e4449a8149199a2d1c48e80d306223fe4715881a81bf04b44ad88c7036a24ac4a984431721031637d8ceb0dee0dbc068894912b6237c06288c7036a037a068c419000a022c06886430bba) (ReplayFast.packedGroup 6 0x1a6048897280cb000c4b0405f88f60252020c0ab00070dbc46f8227000500ae1358d98805312cc48e401b86a2042a001c419003602cc00180a106de00ac46f40258cee3c9a001c01b00d2000c082807f00ca1ccc01282b3016a00a402f85c505ae047c0368c79135a048c02086a10b2101fe03481050006006c3998025016a017c032811b056600a42e287d7205e0a040ea802100c202c408f80cd0d423b42032c10500d2000c059813101dd00962e286771e4e3af46f883c3005a0d7c2038f250a5a14d435c808f0ca5006e012800300ca006c15b8244803700940348003020a019409085c519ea19dc01685931be210b408f835f0036095c010406580d2000c0598065205603ba032c11b01dd009603481050166000c01280b500521ccc02a8cf50b8a017c16b811b01de047c817806518aa1a847e68590804b04143998069000633d42e280d1004a0a04032865309d202dc16f8139005a1acc79086d8804b01a400181050166171406880ee80070dbc0598069000601fc050802511bd027e25c892a804b15343428953120e246413884470b560d4408e8ea317ee223c44a888d113212f425f8a1b0f7a216454187571396027c3b68979004a1cfc4c8886f03960c1406c409f84e20c2c0cf83050c6501fe00180b3020a01a446f8209014200ae483802b1255000e00180b3020a142c034868512a6237c04f8147118e16b403f80f992320d443708895111a1d4c3fb88591506272c085407f888e0284104807f1255027e0508953013e24642d586e1111e225444689fb0ea61fdc42c8a83139607c44a9891906a2142c34280f9118e042e6ce800d021a0c9c2c3409f888e02843998209125612e458c85ad118e027c0eb82810556268a07cc733013e1bfc0eb80f909d202dc6b8813c81f3027c329802101f2042a09ec1d70bba027c399802d08b210b45fc86d882730aac177400386de02cc082806912a6028446f88f5036a000c133888f02723d4c48c4139814208247ec892a816702cc1b7406780ce3eca098c5c5053618d45ec82b0825f16ac370412d8b5a16ac45a41298e66060416a82f081a318d406840b38142237c0598a3482370a6c4138c7e820b04141b74115859e2f6a082c10511bd042616582f71321041605080fd0dfe28d43bc893d12b60ca428840fd855e23d2048c091111d012e23d843503723f446f380b700221224203863b11161ccc23d8de7086a06e47e88365016e19cc008843f009501a6013836e800b001403440ef800a121a055c005015503b600280ec81d700144cd40e5800a3dea071c0051cb503860028b0081b7001432b40c7800a0fe2061c0050ca102ee71b80a70185009e4a48005004e1b4c05080bb0b3e14e4370888f1092286c06f88df000624f447a8beb01461d7437f858b0ac21c2c06d80c681b3200c4e883c5014d028e31784c70135009e2858031004e113405080a307aa237c4a989610a721b844478a1b1a1a21243698625166a2eac51e870b12ae036c04084ab03d9028e00280a1014603642cf86e1111e286c46f890700060b4c20240d98146028451b803111aa23fc1388a1b00062b9418b88ea814703640c188df0176036405180ef12e22234541889510b214e42cf81d70e66049436984471a162744192823706a2022448c86731839037e318870b02ee158206cc0a10a161b4c013844d0176167c370888f11be1c3c4ad40bb8062254a051c8df0176028401880271f56223c4a988c71dfe000c47a888d1506225442c87530bf21134288884901c228f436985391926286c6398d0d088e2fa4401875d014621ac4e5866881a31ccc33986b90d7610b401e40c584ea05a205dc0a10062142c013844d0176237a05ec75d15561e8c0ab40bb980e2e7477f86d31f563514447870f117d028e29c81a51c6e0b12042c47b0b9e10d404280bb1db6063c0c486c10cee02d40a54031800a237c0188967129226042d886251b4a241c44788491436000c38588f504f2028c6398108814700144b38da5111e000c47a8a1b0982260448386250eba2eb4084404d8c5612f404d4031800a237c4b389611292028c49e80bd12323acc44788951092286c3de875317d600c40028967129234342db88c701c231cc6c987650ec2029c3db81f504e2013205ec96106ce00c400280a3127a25244b380bd11be009c22688c7061203846d3888f1092286c6868beb18e61d843f480c51785028e002894912ce02f446f80a3123216dc37080b3911e000c60140a3800a009c05e846312c2259c068902b0166028a068c005004e02f4231894912c2259c46f88c7010a241c0628dec8107118c2978083085e060c7628b9b08d1032e1e580c0818f07ac4ba40c58306301a05eccef1292001446f8027089a259c463830901c2369c44788951092286c3a98be91a1a31cc3b287610f6e1fa405e8d21009a2f0a05ec00512ce231c6d3888f143634344248c7317d21d843de80e1017a241c138812f1566376c0fa84b30ac6029c49e831508f6246205ec00512ce231c6d3888f109225843088a1b18e634345f487650f6e1d7444a875301c20aec5f2800d123202ec49e8d41049902ee39985cf010a10d465e8eda816706e42628c1c808302dc0204039801a00e2051cc0717ee14442c74099886a173c346408b810215844ab8177099d02162e7847b1fa2)) (q (ReplayFast.packedGroup 6 0x1dc51a888f13f6286c0d08611012a23ec0ae8b46812b173c337902b18da3af435d86b903b210c40bf8f0c80ef015c063801d00aa28d44478a1b00ee023e603808d9e6623d203bc0030b9e19bc8158cfd18da3af408f835b1e62002c1be837708dd01c600183fd00de004415086b480df29740014057803a03c400140418dc22874443403588860ba2019c08f00ad008e1818d8102290076050801d004600cc4a988f5120e258413085a512e602e4026888f111a226425f8a1b15061d5c300809d0eba272c39f40338046007401a895311ea241c13080331256360c6b5403380060984342854d0da608e446385ad011a02e44478895113212cc25e84bf14361d4c42c8757127a38e41048919001a00cc319899106160c0c4bc4033837e05e409a4023803a00d4369802312a623d4483896104c216944b980b9111e2254446889914361fdc42c87571c72180431580411c6e00cc4958d790bee3a34093403392c218ac30880ab0a16254c226816d099e2464038819906a202543478bde8047007403b803311ea241c130892b12a6142c369818312b615046bc8a351ab2223c44a888d17ee079450d88591506201c0e587911066049c1a9806f0a02008c64b89d10b1216b408740a7846a000a03bc0030d0a00d436980330a1605b451a8895111a1d4c3fb885912a624642d583510472231c006837302160fb41f58a468067007401a8953000623d4483893d0da608e446385ad011a02e444a888d099221640c1895b1b0204244bc835509fa1994523401d814200d44a988f500ee00744b08973111e27ec50d8033014724ac6b5825b000612e46ca8e12806700cc055807d800608c460a80a3045100ce4a9896112e6223c4308a1b0b4a33244ad8d610e121c2c75b8a8b0a82092c2478dca803b000c03b807d12a600d409b88c70b5a1a1447a854d0da600cc285801d01f101f60018953006a04dc46385ad00ee00f449e808f0dc213e422389191c3a223203bc07700fa0d9c03d407d806a01dc03e892b0156254c4b085a511ea25cc4478a1b100e18046bc889516c627ec285818319923584348805d010d01f6055816d00f7060c2094077800600d409b88c70d0a23d44a9854d00ee00cc03e830100fe35e448c8229025e11ac4468e1f083900ce001892b046216b436980eb0dc23a8c04d888f112a096c135826913f6384c10286cf0066034c22f8c6f079a065c364875d0c6603244c6407780f601da051c33b003e18fc0038094812f096c5fb4095800628c42bc80fb07c902467c7842e803b000c1808231026e176c0088091003a0a3c49f8687065a0b541ac838c8123000c09b80110bb60c04399865304520ab40aa8337039e0e346688408807b000c3998231060230543298229067613947cf847107c6002c1d1857905aa080c17682eb016a00f2047c003046230543298b5480fb01fc03e403780060cec199856d006d005e0018463016e0a3c022809708e2390400b407f80061ccc118801d016e11dc343818105a901f600181370022060c2ed83010e66194c1148155055a11ac19b81cf07820f8c200868280f7000c1808231182a118c329822906763e7c1f1847508e1015e2ed83fd0022015c00180110bb608c44d98229127e0cb475286b480ef000c1188c150ca608a419d8483056901d6096890f0b8622f2025c01501d22f9201bc00b136900d60508949006e254c2cf86e1111e212429c8a1b01be23d4483826115ca092452f80b912ae2234541889510b21b4c0c18035088e272c25f886f02560f144c54037806e0282021c00308f601d201bc94912a623d436985390b3e1b844478895111a21244fd8a1b10b22a0c06f80431af224ac09586db100e1d7464e89d10ffa049c4c1803707420d4c18340438006167c370888f10922234541889510b21fdc3a98a1b0a7208c435b895b00da01dc02189610c4a28f41d3870a8087000c1188c150da61ccc180863b1396012c044804280971ccc342850b03ae07544638edb0096006e00d891880ef000c370888f04621adc0c1895a80db000c370888f04621adc4ad893d01460f440c14065802a35ac03e8d68806f1b4c22184b9025600da027c00306021ccc11880890c22301c021c6730d7d009e0ad8952802b07a4001c36f11be02840218271004e400c001804f002a2fda027c027200603f2021c027120d01063448b1d00f62642013c02706dd00c625e898a804f028401881011e6a009a018c00300da237c4b088c70b7e010c47a803100ee24aa018c00312c2237c51a888f1436130444b877b112a1fdc3a9806d118e16fc02188f5004e00c4020850b0576015448c80650a2203dc5f489910f0625e405781bb1536304c0f780dd009e313a036c02714ee00c2034c62d03821c2c0bb8c1280cb18ac20d80cb0135016e1cf805a80772f6c38484b91239009e05088df044e237c4a98065004e25cc4478a1b17d213042d2804d0ec22644223889510b21b4c58e80ba804f00ec463806512e6223c50d84c1112a21642d28069004e1b4c03f892b11e21f440368761163a098a01dc065004e01a40928973111e286c260889510b21ef44fd85a50a9a01fc49587d1011e38dc44087650ec21e340538d590a8a00ec07381f8811f060c206407f8082000c2318f290dfe104a036c4c10fa223c44c8406991be019403482af11d5) (ReplayFast.packedGroup 6 0x60c00b800f01c100e604b820a802f000c00e80130b8a026467a8021008a12042388333146a223c50d806701ea39047288c78801f005c51a888f143600ec3088709013e00ec00186110072005c007801d00260004118800903f612a436386e109a6223c50d870b04b6384c102802f0ad6060c07280b68077000c000800f002600747e484a90dc2223c50d8017046200dc0c18083001e332201bc88f143627ec0514017806e004c00b80030462305469780ee806f005c077800300ee004c01c801d0002003c48a84a90dc2223c50d803701361c2c256825b0076384a03bc003002600e400e8001001e245425486e11992000c01b833b00ee3b6c63b8f7c80ef000c19d8311112a1d4c01d89b512c2034c463891901821a3c609403b80060cec4d98333008a1194005802101ea2c8c10282e705ca323a01bc0031f3e15c42bc8c7d1db611c4234800b043a080410183ab0075005e0018013006e07ec001800f0002004c00e8915095200dc308809b0dc2223c50d870b04b600e400b8d2f112a1d4c285844d00ee15ac7c940778aee03b406983bb03da09a40b988e3182622c201bc0030072118c009801d001e245400b8a31006e000c238846d0ada26da01bc0371f3e0cec7cc40378006118c0058037194632b410e820104060ea401dc2931a0100e6055800f8026000400e80930072023c00780770076184451a888f14363b4c48485c3116d00ee00e8013015e003a014c8c70b862462007c01d002617140478a35111e27ec0078029007624ac01ac6110069003e0478a35111e286c00780eb0e1101de2e2809909a601da01cc0150dc2223c50d808f003a004c0498001057602e405a809b0e162f6c25f84b9097a242447288b704d200e205ac01d002602e42e2808f0c2215c418880bb015f1ccc11f80b5000608c405782b305d902ee0148397125502e6000801d011e003c04d84ad00ee03aa007c08f003a000400986110006171404c8231001e000c2e285711f4602bc709802f016f10bc79086b4815f000c2e289b3154a1f1c33a86b48127000c2e2834e811f000c009801d19ea26cc2e28099011e008202bc0ef0063171404c866f053631fc66880cf1b860a1c2ca4013806200040098ef90dc2223c50d80e10002004c77c80310dc2223c424804104b6007479a806c8027004c0188c070002024c02b8bf68127004c0188c07011b0234370405780ae098447b85b711f901de00182310602107423e84791541004e0098001033600c460386e1111e21245fb825b00db000c0cd82311f26034c0368e2f121a207445d406d9222207445f40138002004c049801c80af238c2db88e8806300c40008ef90dc2223c50d806d00ae23d2018c06d03060004369807703361b844478895111a286c54188f5120e252448c80b91c72111c318812b006214f418a8349187a12341834031897e00c2036c00300da00040578ef90dc2223c50d823112c239ec041c70b04b608140698082815f3cd400e406d8006060c000806d0c2218e431d89b3016e02ec0cd80ae8177000c56d803a816f000c0368639136618ec047c0451c2501b600e8183000201b4047819b0dc2223c4fd892b16e640ca047c66f0ba2075c76783d30d7a30d4636406d803a023c05b8001003a023c0cd81830dc2223c5218a1b127a2f6c27c8949123218c438d8d4100d902de0018231182a19bc3998301061a3d5c6768f8d02be008400583ab0c1d023e00185d1053d00a625c80288107246440e88c680af241c4b08a5f1291000602b8001146a025400e808300aa00040c18447146a223c50d809f0e1218442398311011d02564478a1b01c1020e0008095010502364478a1b0119025602b8e8e8087060c0704001803a000402a80b7012a184451a888f1436027c3844001803a015c04a80b70c223cd4000809b0972010c49540b7812a015c00e81830006030c0e885c901c607ec114801116961ad204ac003003a08c405d8003003a015c05b80c9146a223c50d888d0462212460381dd110e0204037809504d203344a488c712b6118449540cd8da6250c4928f8701fe032e0958c9c819302dc0778003003a0154118830d01923e340058145075e1ad2064c00313ba2dac1d28335084e120c1f140b7800600741188f350086060c05b80bb8b9203cc23940b780ae000405b89608087000c00e8f35002208c402b8055015611ec05d830d00863e3476d84e50016119c1468f9506b60e2c2928527028102ee001847b00aa08c418680431f1a002c233835b071d02de73d80af813e026a04cce530005023e51a888f13f6286c22b870d1f9e2392041c38317ed01de815801c80af000c02b8077086a00742e7806f0106004451a888f13f6286c04780491ca61f5c2258025186e00841da8063088e027c3848611168e0c4422b892a80c7134c23e8062811f015c00e8077146a223c50d808f010601bc21a85cf0cde31b475e8183013e1c24308834b01320b8a041c06f08f602bc00882a101de020a059c47b086a173c021811f1ea2411c29781f31701020e23d84350b9e118c041804308fa3d42057c003086a173c23d838919fa009408f80430016299476d863b030e0d2a016c5cf0cee0e145e480db039e0754010802d07be2d2a042c003122a021204ac00311da22c447485b90d6d00ee51a8a1d007501de02b80c7003a))) (q (q (ReplayFast.packedGroup 6 0x412386d3038e1b8404d8041111e225444684bf097a21245b18a83002209cc4c888c712b625840028b0e801700040218a60800f01dc0038ac5111e286c0ee809f0025001e03b8c07000e003c0e386e10136223c4248a1b0e16020400984bd0016231c4a4891912b627dc6ad8e2e802322cc47e802b1201002e00a8077180e001c00781c7013612b4008800b08f60a84059401580ee301c003800f038e026c00984b31279003e037800a800f000412382bb001e2b1444788491436006460381dd000e020403c8015003a12f448f8923005622da00ac00f003201e4008800b180e001c562888f1436077404084ad109222543a982bb0002091c00b850b0366007c265801502e605dc0168edf1176304c4864017801e00640058ac5111e286c42482bb0002091c03880168033003c00085f90a220064495400f800200dc00580771e6a01ec0078ac5111e2124036407b801601dc79a8c07057600041238ac5000e223c4248a1b03ba02040098bdb097a231c4a489370057029400a400b802601dc5ce8c070016000412386d30056071c4a4807b0dc2077c5fb8b07111e225425e84bf04e6218442c88c712a6256c06b8d81017900ae00982bb00ee2e746038001048e2b14003888f1092286c0ee84bd097e00aa03dc00b038e23f4370888f1092286c5ce8c070016000412381df000e037c4ab805b8102005200cc443097200041238ac5003a06b45ad888f04ea09cc50d87e50e120f3400c874b10021e0424e82f900b501e65e68000803b2b144478a1b09720074384402b802a037c4a4401d888612e40008247158a06b45ad888f02f60f3400e400b80f201dc5ce802b0016252203ccc0700ef1bfc0004075929e1daa035c611000d000e749800280cf2bec001406586d2000a031d0370005017e709800280b339040014015802a09ea02bc8530005014e74c800280a3005477d404f9c02000a025c1a30005011e7018002808b26bc00140438462000a01fc045000500ee00a80e88073082c001403784fe000a018c0fb000500ae1198002803f247c023808a803b27ec50d8064802f00540ee823d1ed20ec404084030a76037c576827a80271444000400b8006001c72c8b068003005c0098f350142000c00e800101aa002c4a68ac5006e01ea00ec001003a002c02f807d0825001e4508ac48003049400588f5000224ac050801508820f54562888f143627ec424888d0da622044a9894912c228f429c811901be04ac7f840018142000c00583d516d60074000821b182a007c00388f5158a223c44a885914360eec4a98413129224644b081830bda1804331866100561daa00ec0ab0017002c000803f0016000479a813e8017002c00bc1030001002e050800b002704fc000400b800604dc0eb80170002013c005895311ea25242cf8013093624aa009c00312a604dc4a4859f088e14e4180850b0d0a086c09d8c1516d611ec1dd891906a2004c2f68de1189219f442d831509fe07943fc87411016014c21283728027000c4a98351026e25242cf844703ae142c34286591f3a18ec4ad86650cce004c3f9833e802714e43698849100601e40f2889c8017000c09b801703ae013c0008953129214e42cf800b1af224ac009891900a2375a009c0030002086c00b8c670026117426940138006005c0eb8137009e01fc180801d0002086c009400b8006167c29c80010436075c399808906021b4c231813b00162dac094851d12320d440188847137a160432c8f9d07be0f5c04884708063000410d859f1dea26e418880d308e2050c7c7811704b210ba009c00312a625242cf84b1158a0c4444780130d6e256a00ec07f000626cc5758020802f005c00e8031006601d4562888d150624644a98ef1127900c677f8ac5111e225c41f893d09f212cc1b8851312a625241e4853907a100760018017026e254c49e89490a7213e42238af3077a0f4200bc001027e24f400181370002086c3698953129223d429c8af30b3e223c446884913f6286c41780df002e35e449580cb1ee1005e0018b6b09060854005c00316d6120c0eb85e9066a11c42348017040605340a1837f0226002c1d4830e802f000c5b58483066a11c419c83a9061e0d6435a40138c7602a2000c0010141003e3998084800b111c19e4001801e005c51a888f1436000449583831ad500060008a35111e286c0078042800300740008013006203bc0098017003a00140048bf7146a223c50d87090102225c3bd88950fee1d4c00e8001002600c40078ba3111a00e428586850a9a1b4c01d8e39059623dc45988f90b86003426589910ec21ecc405878b1b52012c227854900b100ee04085c50d0a238447188e5116209cc26585c30032203c6d4831108aa15dc22880d3057e3a2201cc00f1b060682002c0030026000400b801d0b8a193c0188099001e18447e48b471f4600e42e2809909a631e45a3806b08fa018c21780210662001201cc0c704a607da00bc00f0026000400e803b002e002425480950dc100260048002802f000400780170076007400980390952023201cc0030b9603ec30480450071005e00783830006000401d8013003a18447e484a90dc222643ab88950ea6223c50d8017001e15f438683cf097e258447a862d0ec2231c48c89070f2a00340e2809d022100ee00b80130002015c00e40179b06) (ReplayFast.packedGroup 4 0x165c33b8bb900c22eda007c01300ee1b844478a1b0576005400c800f12b638a4495400f801e249200cc015000e001403b85c50132000401b80430556017c029802f016100560038001000a29dc15d801300ee1b8444a8753111e286c123805512b6231c48c801512c2005e0268be1168601a402d40158002171467a809900960082008c0090b8a19bc0248cd102c61642003c0070dc222545b1888f143627ec0088077110211042098cc9015625846b083671d2201742858e45010d004600386e1112a2d8c44788611436001403b892b12a6104c66480ab12b625846b0809b1d6e1a4c545816d1c8a12fc0c9400780ee0044370888f000e22643ab889510b2286c00286d312a6256c4838e4d138200546c0830b118e096c03340158e7e25e40e5809b17ee132c250401192560004002800300ee001c34286e1112a21643fb87530da6254c463895b120e2704008893d0412006a008c6d30dc2225442c89c11b0222643ab8001048e02b417b8175055201d2001c0310bba000c0c28653007e015a003c0010576001c288800f8dc2223c50d89fb0002091c25c84431ad6026c64584cd079a0142003c001000a011403b892b0a2200f401988c7127a246400686e1112a21644478a1b0da601cc4a9802312b50016050800b001e004c03b8c07000e)) (q (ReplayFast.packedGroup 3 0x12003c16f12a50016013800381420014001821b000e018c09f4007800e000c0028103043600040228064800f000c10d80050002001c0e3803100ce011c12d833b00d615e2003c003000a0004022813e80071b844478a1b00ee004c001800712b624ac7148960800f000c00986e1000a001c44789fb125612e404d8c8b0c2233da001c00f002601dc3708005000e22543a9854d00aa000c0048015018a231c4b08919038a2a040268d91001a04cc05f87610f1600ea00ac6e1112a1d4c4478a1b0002091c48088b311ee005c481400380aa00042e2800319ea02640278021007e016401c80d3118e246453881071daa) (q (ReplayFast.packedGroup 2 0x284001859b000e0024000800b038e28d444789fb1436004c25c80350e110006000800d000e053c00140018006001c0148009000a003400580010022000c2cd80990fae00940278021056e01845c080b0801b00140048003000e01540144009800e0c24001400780de0016002800700050016001859b014e) (ReplayFast.packedGroup 0 0x6de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446676 : (runProg 6 (evenMask 217) (s2446676,get4 s2446676 0) p2446676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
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
  intro h11 h12 h43 h44 h58 h63 h64 h125 h127
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u75 := (R u11 Z474 11)
  have u9 := (R u43 (R u12 (R u11 Z478 11) 12) 43)
  have u15 := (R u43 (R u12 (R u11 Z481 11) 12) 43)
  have u27 := (R u43 (R u12 (R u11 Z484 11) 12) 43)
  have u76 := (R u12 Z527 12)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have u91 := (R (R (R Z4076 u27 27) u63 63) u127 127)
  have good : Claims4 f s2446676 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3670,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1309,(R u71 Z1997 71),Z2710⟩,⟨⟨(R u6 Z653 6),Z3835,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1509,Z2266,(R Z2856 u127 127)⟩,⟨⟨(R Z894 u66 66),Z4097,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u1 Z1655 1),(R (R Z2406 u15 15) u63 63),(R u125 (R u121 Z3150 121) 125)⟩,⟨(R u70 Z1089 70),Z1836,Z2615,Z3446⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3719,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1388,(R Z2033 u8 8),Z2761⟩,⟨⟨(R u71 Z732 71),Z3874,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1531,(R u125 Z2305 125),Z2889⟩,⟨⟨(R u91 Z942 91),Z4117,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1710,Z2473,Z3301⟩,⟨Z1132,(R Z1876 u5 5),Z2650,Z3515⟩⟩,⟨⟨⟨Z454,Z3763,Z454,Z454⟩,Z1416,(R u57 (R u43 Z2067 43) 57),Z2786⟩,⟨⟨(R u1 Z798 1),Z4044,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1609 u64 64),Z2340,Z2910⟩,⟨⟨Z990,Z4148,Z990,Z990⟩,(R Z1743 u66 66),(R u57 Z2499 57),Z3319⟩,⟨Z1176,(R u6 Z1914 6),Z2666,Z3568⟩⟩,⟨⟨⟨Z609,Z3803,Z609,Z609⟩,Z1485,Z2154,Z2812⟩,⟨⟨Z860,Z4077,Z860,Z860⟩,Z1627,Z2363,(R (R Z3077 u44 44) u64 64)⟩,⟨⟨(R Z1053 u69 69),(R (R Z4164 u63 63) u127 127),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1794 u67 67) u107 107),(R Z2563 u58 58),Z3375⟩,⟨(R u57 Z1223 57),(R u70 Z1951 70),Z2688,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3689,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z2003 71),(R Z2725 u61 61)⟩,⟨⟨(R u70 Z668 70),Z3841,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1513,(R (R Z2274 u76 76) u107 107),Z2863⟩,⟨⟨Z899,Z4102,Z899,Z899⟩,(R u65 Z1670 65),(R (R Z2434 u107 107) u127 127),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z1099 70),Z1846,Z2620,Z3488⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3735,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u12 Z1392 12),Z2040,Z2766⟩,⟨⟨(R u12 Z752 12),Z3878,(R u12 Z752 12),(R u12 Z752 12)⟩,(R (R (R Z1560 u15 15) u27 27) u63 63),(R u125 Z2318 125),Z2896⟩,⟨⟨Z957,Z4121,Z957,Z957⟩,Z1720,Z2478,Z3305⟩,⟨(R u71 Z1146 71),Z1883,Z2654,Z3531⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u76 76),Z3776,(R (R Z469 u66 66) u76 76),(R (R Z469 u66 66) u76 76)⟩,Z1431,(R u57 (R u43 Z2078 43) 57),Z2793⟩,⟨⟨Z814,Z4049,Z814,Z814⟩,Z1615,Z2345,(R u57 Z2926 57)⟩,⟨⟨Z1001,(R (R Z4152 u63 63) u127 127),Z1001,Z1001⟩,(R u43 Z1748 43),(R u57 Z2506 57),Z3325⟩,⟨(R Z1186 u8 8),(R u6 Z1921 6),Z2676,Z3591⟩⟩,⟨⟨⟨Z618,Z3817,Z618,Z618⟩,Z1490,(R (R Z2164 u105 105) u122 122),(R Z2830 u63 63)⟩,⟨⟨(R Z870 u2 2),Z4083,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1634,Z2368,Z3097⟩,⟨(R u6 Z1060 6),Z1800,Z2579,Z3382⟩,⟨Z1269,(R u7 Z1965 7),Z2692,Z3635⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z3707,(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),Z2013,Z2753⟩,⟨⟨(R u70 Z676 70),Z3860,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1520,Z2283,(R Z2880 u64 64)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4108,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1693,Z2450,(R (R Z3183 u58 58) u61 61)⟩,⟨Z1105,Z1850,(R (R Z2641 u113 113) u123 123),Z3498⟩⟩,⟨⟨⟨(R (R (R Z417 u75 75) u89 89) u105 105),Z3749,(R (R (R Z417 u75 75) u89 89) u105 105),(R (R (R Z417 u75 75) u89 89) u105 105)⟩,(R u91 Z1402 91),Z2049,Z2771⟩,⟨⟨Z768,Z4034,Z768,Z768⟩,(R u91 Z1565 91),Z2331,Z2900⟩,⟨⟨Z975,(R (R Z4139 u63 63) u127 127),Z975,Z975⟩,Z1725,Z2484,Z3309⟩,⟨(R u71 Z1153 71),Z1892,Z2658,Z3545⟩⟩,⟨⟨⟨(R u12 (R u11 Z530 11) 12),Z3783,(R u12 (R u11 Z530 11) 12),(R u12 (R u11 Z530 11) 12)⟩,Z1440,Z2124,Z2800⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4055,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1619,Z2354,(R u57 Z3001 57)⟩,⟨⟨Z1013,Z4156,Z1013,Z1013⟩,(R u43 Z1754 43),Z2547,Z3333⟩,⟨Z1200,Z1926,Z2680,Z3602⟩⟩,⟨⟨⟨Z633,Z3825,Z633,Z633⟩,Z1494,(R (R Z2168 u105 105) u122 122),Z2835⟩,⟨⟨Z876,Z4087,Z876,Z876⟩,Z1638,Z2374,(R (R Z3101 u122 122) u123 123)⟩,⟨(R u6 Z1069 6),(R Z1823 u44 44),(R (R Z2588 u113 113) u122 122),Z3388⟩,⟨Z1280,(R u7 Z1973 7),Z2696,Z3652⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3713,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R (R u91 (R (R Z1374 u75 75) u89 89) 91) u123 123),Z2022,Z2757⟩,⟨⟨(R u71 Z714 71),Z3864,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1526,(R Z2299 u61 61),(R Z2884 u64 64)⟩,⟨⟨Z931,(R (R Z4112 u63 63) u127 127),Z931,Z931⟩,Z1701,(R (R Z2461 u44 44) u64 64),(R u125 Z3193 125)⟩,⟨(R u7 Z1120 7),Z1866,(R (R Z2646 u113 113) u123 123),Z3509⟩⟩,⟨⟨⟨(R u12 Z437 12),Z3759,(R u12 Z437 12),(R u12 Z437 12)⟩,(R u91 Z1408 91),(R Z2060 u72 72),Z2782⟩,⟨⟨(R (R Z786 u72 72) u76 76),Z4040,(R (R Z786 u72 72) u76 76),(R (R Z786 u72 72) u76 76)⟩,(R Z1584 u127 127),Z2335,Z2906⟩,⟨⟨Z979,Z4144,Z979,Z979⟩,Z1733,(R u57 Z2490 57),(R Z3314 u127 127)⟩,⟨Z1168,(R Z1904 u69 69),Z2662,Z3559⟩⟩,⟨⟨⟨Z590,Z3789,Z590,Z590⟩,(R Z1475 u89 89),(R (R Z2140 u44 44) u58 58),Z2806⟩,⟨⟨Z850,Z4059,Z850,Z850⟩,Z1623,Z2359,(R (R (R Z3073 u44 44) u58 58) u64 64)⟩,⟨⟨(R Z1027 u5 5),Z4160,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1773,Z2554,Z3341⟩,⟨(R Z1210 u72 72),(R u70 Z1944 70),Z2684,Z3615⟩⟩,⟨⟨⟨(R u6 Z647 6),Z3829,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1500,(R (R u43 Z2191 43) u44 44),Z2844⟩,⟨⟨Z884,Z4091,Z884,Z884⟩,(R u1 Z1647 1),(R u43 Z2383 43),(R u125 (R u121 Z3137 121) 125)⟩,⟨(R u6 Z1076 6),Z1828,(R (R Z2592 u113 113) u122 122),Z3434⟩,⟨(R Z1293 u58 58),(R u71 Z1988 71),Z2700,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),Z3674,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9)⟩,Z1312,(R u71 Z1999 71),(R Z2721 u61 61)⟩,⟨⟨(R u70 Z661 70),Z3837,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1510,(R (R Z2271 u76 76) u107 107),(R Z2858 u127 127)⟩,⟨⟨(R Z895 u66 66),Z4098,(R Z895 u66 66),(R Z895 u66 66)⟩,(R u1 Z1656 1),Z2410,(R (R u125 Z3155 125) u127 127)⟩,⟨(R u70 Z1091 70),Z1837,Z2616,Z3470⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3721,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u12 Z1389 12),(R Z2034 u8 8),Z2762⟩,⟨⟨(R Z735 u75 75),Z3875,(R Z735 u75 75),(R Z735 u75 75)⟩,Z1532,(R u125 Z2310 125),Z2891⟩,⟨⟨(R Z947 u67 67),Z4118,(R Z947 u67 67),(R Z947 u67 67)⟩,(R Z1715 u2 2),Z2474,Z3302⟩,⟨(R u71 Z1139 71),Z1879,Z2651,Z3517⟩⟩,⟨⟨⟨Z457,Z3764,Z457,Z457⟩,Z1419,(R u57 Z2070 57),Z2790⟩,⟨⟨(R u1 Z802 1),Z4045,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1610 u64 64),Z2341,Z2911⟩,⟨⟨Z998,Z4149,Z998,Z998⟩,(R Z1744 u66 66),(R u57 Z2502 57),Z3320⟩,⟨Z1178,(R u6 Z1915 6),Z2667,Z3569⟩⟩,⟨⟨⟨Z610,Z3805,Z610,Z610⟩,Z1486,Z2156,Z2813⟩,⟨⟨Z863,Z4078,Z863,Z863⟩,Z1628,Z2365,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R Z1054 u69 69),Z4165,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R (R Z1796 u67 67) u107 107),(R Z2565 u58 58),Z3376⟩,⟨(R u57 Z1225 57),Z1952,Z2689,Z3627⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3690,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z2004 71),(R Z2726 u61 61)⟩,⟨⟨(R u70 Z670 70),Z3854,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1514,Z2276,Z2865⟩,⟨⟨Z902,Z4105,Z902,Z902⟩,(R u65 Z1673 65),Z2435,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z1100 70),Z1847,Z2626,Z3491⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3737,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1393,Z2043,Z2767⟩,⟨⟨Z755,Z3879,Z755,Z755⟩,(R u91 Z1561 91),(R Z2324 u105 105),Z2897⟩,⟨⟨Z964,(R (R Z4122 u63 63) u127 127),Z964,Z964⟩,Z1721,Z2479,Z3306⟩,⟨(R u71 Z1148 71),Z1884,Z2655,Z3534⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u76 76),Z3778,(R (R Z473 u66 66) u76 76),(R (R Z473 u66 66) u76 76)⟩,Z1433,(R u57 Z2081 57),Z2794⟩,⟨⟨(R u65 Z821 65),Z4050,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1616,Z2346,(R u57 Z2927 57)⟩,⟨⟨Z1002,Z4153,Z1002,Z1002⟩,Z1749,Z2511,Z3327⟩,⟨(R Z1187 u8 8),(R u6 Z1923 6),Z2677,Z3593⟩⟩,⟨⟨⟨Z619,Z3818,Z619,Z619⟩,Z1491,(R Z2165 u105 105),(R Z2831 u63 63)⟩,⟨⟨Z872,Z4084,Z872,Z872⟩,Z1635,Z2369,Z3098⟩,⟨(R u6 Z1063 6),Z1812,Z2580,Z3384⟩,⟨Z1274,(R u7 Z1967 7),Z2693,Z3641⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z3708,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,(R (R u91 (R (R Z1371 u75 75) u89 89) 91) u123 123),Z2016,Z2754⟩,⟨⟨(R u70 Z677 70),Z3861,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1522,Z2289,(R Z2881 u64 64)⟩,⟨⟨(R u91 Z926 91),Z4109,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1695,(R (R Z2456 u44 44) u64 64),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u7 Z1113 7),Z1851,(R (R Z2642 u113 113) u123 123),Z3500⟩⟩,⟨⟨⟨Z421,Z3750,Z421,Z421⟩,(R u91 Z1403 91),Z2051,Z2776⟩,⟨⟨Z769,Z4035,Z769,Z769⟩,(R u91 Z1566 91),Z2332,Z2901⟩,⟨⟨Z976,Z4140,Z976,Z976⟩,Z1727,Z2485,Z3310⟩,⟨(R u71 Z1155 71),(R Z1900 u69 69),Z2659,Z3546⟩⟩,⟨⟨⟨(R u12 (R u11 Z535 11) 12),Z3784,(R u12 (R u11 Z535 11) 12),(R u12 (R u11 Z535 11) 12)⟩,(R Z1450 u61 61),Z2126,Z2801⟩,⟨⟨Z845,Z4056,Z845,Z845⟩,Z1620,Z2356,(R u57 (R u43 Z3002 43) 57)⟩,⟨⟨Z1019,(R (R Z4157 u63 63) u127 127),Z1019,Z1019⟩,(R u43 Z1760 43),Z2548,Z3335⟩,⟨Z1202,(R u70 Z1935 70),Z2681,Z3610⟩⟩,⟨⟨⟨(R u6 Z638 6),Z3826,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1496,(R Z2169 u122 122),Z2836⟩,⟨⟨Z878,Z4088,Z878,Z878⟩,Z1639,Z2377,(R (R Z3102 u122 122) u123 123)⟩,⟨(R u6 Z1071 6),(R Z1824 u44 44),(R (R Z2589 u113 113) u122 122),Z3390⟩,⟨Z1286,(R u7 Z1977 7),Z2697,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3715,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1375,Z2023,Z2758⟩,⟨⟨(R u71 Z720 71),Z3866,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1528,(R Z2300 u61 61),(R Z2885 u64 64)⟩,⟨⟨(R u91 Z933 91),Z4114,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1704,Z2462,Z3198⟩,⟨(R u7 Z1124 7),Z1869,Z2647,Z3510⟩⟩,⟨⟨⟨Z440,Z3760,Z440,Z440⟩,(R u91 Z1410 91),(R Z2061 u72 72),Z2783⟩,⟨⟨(R (R Z787 u72 72) u76 76),Z4041,(R (R Z787 u72 72) u76 76),(R (R Z787 u72 72) u76 76)⟩,Z1587,Z2336,Z2907⟩,⟨⟨Z980,Z4145,Z980,Z980⟩,Z1736,(R u57 Z2493 57),(R Z3315 u127 127)⟩,⟨Z1170,Z1905,Z2663,Z3563⟩⟩,⟨⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3791,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,Z1481,(R (R Z2141 u44 44) u58 58),Z2807⟩,⟨⟨Z854,Z4060,Z854,Z854⟩,Z1624,Z2360,(R (R Z3074 u58 58) u64 64)⟩,⟨⟨Z1031,(R (R Z4161 u63 63) u127 127),Z1031,Z1031⟩,Z1775,Z2557,Z3353⟩,⟨(R Z1212 u72 72),(R u70 Z1947 70),Z2685,Z3616⟩⟩,⟨⟨⟨(R u6 Z648 6),Z3830,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1502,Z2260,Z2845⟩,⟨⟨Z886,Z4094,Z886,Z886⟩,(R u1 Z1649 1),Z2384,(R u125 (R u121 Z3138 121) 125)⟩,⟨(R u6 Z1077 6),Z1829,(R Z2593 u122 122),Z3437⟩,⟨(R Z1294 u58 58),(R u71 Z1991 71),Z2704,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3677,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z2000 71),(R Z2722 u61 61)⟩,⟨⟨(R u70 Z664 70),Z3839,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1511,(R (R Z2272 u76 76) u107 107),Z2859⟩,⟨⟨(R Z896 u66 66),Z4100,(R Z896 u66 66),(R Z896 u66 66)⟩,(R u1 Z1659 1),Z2412,Z3158⟩,⟨(R u70 Z1095 70),Z1839,Z2618,Z3472⟩⟩,⟨⟨⟨(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15),Z3722,(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15),(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15)⟩,Z1390,(R Z2035 u8 8),Z2764⟩,⟨⟨Z739,Z3876,Z739,Z739⟩,Z1534,(R u125 Z2312 125),Z2894⟩,⟨⟨Z951,Z4119,Z951,Z951⟩,(R Z1716 u2 2),Z2475,Z3303⟩,⟨(R u71 Z1142 71),Z1880,Z2652,Z3521⟩⟩,⟨⟨⟨Z466,Z3773,Z466,Z466⟩,(R Z1427 u76 76),(R u57 Z2072 57),Z2791⟩,⟨⟨(R u1 Z804 1),Z4046,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1612 u64 64),Z2342,(R u57 Z2920 57)⟩,⟨⟨Z999,Z4150,Z999,Z999⟩,(R Z1745 u66 66),(R u57 Z2503 57),Z3321⟩,⟨Z1181,(R u6 Z1918 6),Z2674,Z3570⟩⟩,⟨⟨⟨Z612,Z3806,Z612,Z612⟩,Z1487,Z2158,Z2818⟩,⟨⟨(R Z866 u2 2),Z4079,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1630,Z2366,Z3095⟩,⟨⟨(R Z1056 u69 69),(R (R Z4166 u63 63) u127 127),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R (R Z1798 u67 67) u107 107),(R Z2566 u58 58),Z3378⟩,⟨(R u57 Z1234 57),Z1958,Z2690,Z3629⟩⟩⟩,⟨⟨⟨⟨(R u12 Z161 12),Z3691,(R u12 Z161 12),(R u12 Z161 12)⟩,(R Z1321 u122 122),Z2005,(R u125 Z2728 125)⟩,⟨⟨(R u70 Z673 70),Z3858,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1518,Z2278,Z2869⟩,⟨⟨Z905,Z4106,Z905,Z905⟩,(R u65 Z1679 65),Z2437,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z1102 70),Z1848,Z2627,Z3495⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3739,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u12 Z1394 12),Z2045,Z2768⟩,⟨⟨(R u12 Z758 12),Z3881,(R u12 Z758 12),(R u12 Z758 12)⟩,Z1562,Z2329,Z2898⟩,⟨⟨Z972,Z4132,Z972,Z972⟩,Z1722,Z2482,Z3307⟩,⟨(R u71 Z1150 71),Z1886,Z2656,Z3539⟩⟩,⟨⟨⟨(R u12 (R u11 Z528 11) 12),Z3780,(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,Z1434,Z2117,Z2796⟩,⟨⟨(R u65 Z824 65),Z4051,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1617,Z2348,(R u57 Z2928 57)⟩,⟨⟨Z1003,Z4154,Z1003,Z1003⟩,(R u43 Z1751 43),Z2541,Z3328⟩,⟨Z1194,(R u6 Z1924 6),Z2678,Z3596⟩⟩,⟨⟨⟨(R Z627 u69 69),Z3823,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1492,(R (R Z2166 u105 105) u122 122),(R Z2832 u63 63)⟩,⟨⟨Z873,Z4085,Z873,Z873⟩,Z1636,Z2371,(R (R Z3099 u122 122) u123 123)⟩,⟨(R u6 Z1065 6),(R Z1820 u44 44),Z2583,Z3385⟩,⟨Z1275,(R u7 Z1968 7),Z2694,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3710,(R u6 Z262 6),(R u6 Z262 6)⟩,(R (R u91 (R (R Z1372 u75 75) u89 89) 91) u123 123),Z2017,Z2755⟩,⟨⟨(R u70 Z679 70),Z3862,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1523,Z2294,Z2882⟩,⟨⟨Z928,Z4110,Z928,Z928⟩,Z1696,(R (R Z2458 u44 44) u64 64),(R u125 Z3186 125)⟩,⟨(R u7 Z1116 7),Z1852,(R Z2643 u113 113),Z3501⟩⟩,⟨⟨⟨(R u12 Z433 12),Z3756,(R u12 Z433 12),(R u12 Z433 12)⟩,(R u91 Z1405 91),Z2054,Z2780⟩,⟨⟨Z775,Z4036,Z775,Z775⟩,(R u91 Z1571 91),Z2333,Z2902⟩,⟨⟨Z977,Z4141,Z977,Z977⟩,Z1730,Z2486,(R Z3312 u127 127)⟩,⟨(R u71 Z1156 71),(R Z1901 u69 69),Z2660,Z3547⟩⟩,⟨⟨⟨(R (R u12 Z553 12) u44 44),Z3786,(R (R u12 Z553 12) u44 44),(R (R u12 Z553 12) u44 44)⟩,(R Z1451 u61 61),Z2135,Z2803⟩,⟨⟨Z847,Z4057,Z847,Z847⟩,Z1621,Z2357,(R u57 (R u43 Z3013 43) 57)⟩,⟨⟨Z1022,Z4158,Z1022,Z1022⟩,(R u43 Z1763 43),Z2551,Z3337⟩,⟨Z1204,(R u70 Z1938 70),Z2682,Z3613⟩⟩,⟨⟨⟨(R u6 Z642 6),Z3827,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1497,(R u43 (R u11 Z2188 11) 43),Z2838⟩,⟨⟨Z880,(R (R Z4089 u63 63) u127 127),Z880,Z880⟩,Z1640,Z2381,(R Z3103 u123 123)⟩,⟨(R u6 Z1073 6),(R Z1825 u44 44),(R Z2590 u113 113),Z3415⟩,⟨(R Z1291 u58 58),(R u7 Z1978 7),Z2698,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3716,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1386,Z2025,Z2759⟩,⟨⟨(R u71 Z721 71),Z3868,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1529,(R Z2301 u61 61),Z2887⟩,⟨⟨Z937,Z4115,Z937,Z937⟩,Z1705,Z2468,Z3199⟩,⟨(R u7 Z1127 7),(R Z1874 u5 5),Z2648,Z3512⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u9 9),Z3761,(R (R Z446 u2 2) u9 9),(R (R Z446 u2 2) u9 9)⟩,Z1412,(R Z2062 u72 72),Z2784⟩,⟨⟨Z792,Z4042,Z792,Z792⟩,Z1595,Z2337,Z2908⟩,⟨⟨Z986,(R (R Z4146 u63 63) u127 127),Z986,Z986⟩,(R Z1741 u66 66),(R u57 Z2496 57),Z3317⟩,⟨Z1172,(R u6 Z1909 6),Z2664,Z3564⟩⟩,⟨⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z3792,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,Z1482,(R Z2142 u58 58),Z2809⟩,⟨⟨Z856,Z4061,Z856,Z856⟩,Z1625,Z2361,(R (R (R Z3075 u44 44) u58 58) u64 64)⟩,⟨⟨Z1037,Z4162,Z1037,Z1037⟩,Z1778,Z2560,Z3372⟩,⟨(R Z1213 u72 72),(R u70 Z1949 70),Z2686,Z3617⟩⟩,⟨⟨⟨(R u6 Z650 6),Z3831,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1505,Z2261,(R Z2853 u127 127)⟩,⟨⟨Z889,Z4095,Z889,Z889⟩,(R u1 Z1650 1),(R u43 Z2387 43),(R u125 (R u121 Z3148 121) 125)⟩,⟨Z1079,Z1830,Z2594,Z3439⟩,⟨(R Z1295 u58 58),(R u71 Z1993 71),Z2706,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3682,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z2002 71),(R Z2724 u61 61)⟩,⟨⟨(R u70 Z667 70),Z3840,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1512,(R (R Z2273 u76 76) u107 107),Z2862⟩,⟨⟨Z898,(R (R Z4101 u63 63) u127 127),Z898,Z898⟩,Z1661,(R (R Z2433 u107 107) u127 127),Z3178⟩,⟨(R u70 Z1097 70),Z1842,Z2619,Z3483⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3733,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u12 Z1391 12),Z2038,Z2765⟩,⟨⟨(R u12 Z751 12),Z3877,(R u12 Z751 12),(R u12 Z751 12)⟩,Z1536,(R u125 Z2316 125),Z2895⟩,⟨⟨Z956,Z4120,Z956,Z956⟩,(R Z1718 u2 2),Z2476,Z3304⟩,⟨(R u71 Z1144 71),Z1881,Z2653,Z3524⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u76 76),Z3775,(R (R Z468 u66 66) u76 76),(R (R Z468 u66 66) u76 76)⟩,Z1428,(R u57 (R u43 Z2076 43) 57),Z2792⟩,⟨⟨(R u1 Z806 1),(R (R Z4047 u63 63) u127 127),(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1613 u64 64),Z2343,(R u57 Z2922 57)⟩,⟨⟨Z1000,Z4151,Z1000,Z1000⟩,Z1746,(R u57 Z2505 57),Z3323⟩,⟨(R Z1184 u8 8),(R u6 Z1920 6),Z2675,Z3589⟩⟩,⟨⟨⟨Z613,Z3816,Z613,Z613⟩,Z1488,Z2161,Z2819⟩,⟨⟨(R Z868 u2 2),Z4082,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1631,Z2367,Z3096⟩,⟨⟨Z1057,(R (R Z4167 u63 63) u127 127),Z1057,Z1057⟩,Z1799,(R Z2567 u58 58),Z3380⟩,⟨(R (R Z1237 u9 9) u27 27),(R u7 Z1962 7),Z2691,Z3632⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3696,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u91 Z1353 91),Z2011,(R Z2749 u113 113)⟩,⟨⟨(R u70 Z674 70),Z3859,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1519,Z2281,Z2875⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4107,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R (R Z1687 u105 105) u113 113),Z2444,(R (R Z3182 u61 61) u64 64)⟩,⟨(R u70 Z1103 70),Z1849,Z2630,Z3496⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3746,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u12 Z1395 12),Z2048,Z2770⟩,⟨⟨(R (R Z763 u8 8) u15 15),Z4032,(R (R Z763 u8 8) u15 15),(R (R Z763 u8 8) u15 15)⟩,Z1563,Z2330,Z2899⟩,⟨⟨Z973,Z4138,Z973,Z973⟩,Z1724,Z2483,Z3308⟩,⟨(R u71 Z1152 71),Z1889,Z2657,Z3542⟩⟩,⟨⟨⟨(R u12 (R u11 Z529 11) 12),Z3782,(R u12 (R u11 Z529 11) 12),(R u12 (R u11 Z529 11) 12)⟩,Z1439,Z2122,Z2797⟩,⟨⟨(R u65 Z830 65),Z4052,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1618,Z2351,(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨Z1004,Z4155,Z1004,Z1004⟩,Z1752,Z2545,Z3331⟩,⟨Z1198,(R u6 Z1925 6),Z2679,Z3601⟩⟩,⟨⟨⟨(R Z631 u69 69),Z3824,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1493,(R (R Z2167 u105 105) u122 122),Z2833⟩,⟨⟨Z875,Z4086,Z875,Z875⟩,Z1637,Z2372,(R (R Z3100 u122 122) u123 123)⟩,⟨(R u6 Z1067 6),(R Z1821 u44 44),Z2586,Z3386⟩,⟨Z1277,(R u7 Z1971 7),Z2695,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3712,(R u6 Z263 6),(R u6 Z263 6)⟩,(R (R u91 (R Z1373 u75 75) 91) u123 123),Z2019,Z2756⟩,⟨⟨Z682,Z3863,Z682,Z682⟩,Z1525,(R Z2297 u61 61),(R Z2883 u64 64)⟩,⟨⟨(R u91 Z929 91),Z4111,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1699,(R (R Z2460 u44 44) u64 64),(R u125 Z3187 125)⟩,⟨(R u7 Z1118 7),Z1860,(R (R Z2644 u113 113) u123 123),Z3508⟩⟩,⟨⟨⟨(R u12 Z434 12),Z3758,(R u12 Z434 12),(R u12 Z434 12)⟩,(R u91 Z1406 91),(R Z2059 u72 72),Z2781⟩,⟨⟨Z781,Z4037,Z781,Z781⟩,(R u91 Z1572 91),Z2334,Z2904⟩,⟨⟨Z978,Z4142,Z978,Z978⟩,Z1731,Z2487,(R Z3313 u127 127)⟩,⟨Z1163,(R Z1902 u69 69),Z2661,Z3550⟩⟩,⟨⟨⟨Z580,Z3787,Z580,Z580⟩,(R Z1453 u61 61),(R (R Z2138 u44 44) u58 58),Z2804⟩,⟨⟨Z849,Z4058,Z849,Z849⟩,Z1622,Z2358,Z3052⟩,⟨⟨(R Z1025 u5 5),Z4159,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1769 u3 3),Z2553,Z3339⟩,⟨Z1207,(R u70 Z1941 70),Z2683,Z3614⟩⟩,⟨⟨⟨(R u6 Z644 6),Z3828,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1499,(R u43 (R u11 Z2189 11) 43),Z2839⟩,⟨⟨Z882,Z4090,Z882,Z882⟩,(R u1 Z1644 1),Z2382,(R u125 (R u121 Z3136 121) 125)⟩,⟨(R u6 Z1074 6),Z1826,(R (R Z2591 u113 113) u122 122),Z3433⟩,⟨(R Z1292 u58 58),Z1979,Z2699,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3718,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u12 Z1387 12),Z2028,Z2760⟩,⟨⟨(R u71 Z726 71),Z3873,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1530,(R Z2302 u61 61),Z2888⟩,⟨⟨(R u91 Z939 91),Z4116,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1707,Z2472,(R Z3210 u122 122)⟩,⟨(R u7 Z1129 7),(R Z1875 u5 5),Z2649,Z3514⟩⟩,⟨⟨⟨Z453,Z3762,Z453,Z453⟩,Z1414,(R Z2063 u72 72),Z2785⟩,⟨⟨(R u1 Z795 1),Z4043,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1601,Z2339,Z2909⟩,⟨⟨Z988,Z4147,Z988,Z988⟩,(R Z1742 u66 66),(R u57 Z2497 57),Z3318⟩,⟨Z1174,(R u6 Z1912 6),Z2665,Z3566⟩⟩,⟨⟨⟨Z607,Z3801,Z607,Z607⟩,Z1483,(R (R Z2143 u44 44) u58 58),Z2810⟩,⟨⟨Z858,(R (R Z4062 u63 63) u127 127),Z858,Z858⟩,Z1626,Z2362,(R (R Z3076 u44 44) u58 58)⟩,⟨⟨(R Z1051 u69 69),Z4163,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1784,(R Z2562 u58 58),Z3373⟩,⟨(R Z1214 u72 72),(R u70 Z1950 70),Z2687,Z3619⟩⟩,⟨⟨⟨(R u6 Z651 6),Z3833,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1508,Z2263,(R Z2854 u127 127)⟩,⟨⟨(R Z892 u66 66),Z4096,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u1 Z1653 1),(R u43 Z2393 43),(R u125 (R u121 Z3149 121) 125)⟩,⟨(R u70 Z1086 70),Z1834,Z2613,Z3441⟩,⟨Z1307,(R u71 Z1994 71),Z2707,Z3665⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446676 ok2446676)
