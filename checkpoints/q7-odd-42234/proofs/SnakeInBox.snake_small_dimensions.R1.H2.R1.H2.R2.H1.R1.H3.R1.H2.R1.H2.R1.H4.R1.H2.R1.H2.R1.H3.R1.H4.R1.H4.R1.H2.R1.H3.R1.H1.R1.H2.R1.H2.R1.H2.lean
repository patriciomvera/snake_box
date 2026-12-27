import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16040943791) (lf 155653) (lf 155653)) (node (lf 99517145063587) (lf 3490133) (lf 99517145063587) (lf 99517145063587)) (node (lf 7084401006900703232156) (lf 139651399532616) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 66526426882133)) (node (node (lf 1433735) (lf 1925339) (lf 1433735) (lf 1433735)) (node (lf 129204361732267) (lf 11275378728) (lf 129204361732267) (lf 129204361732267)) (lf 9445602264933327044768) (lf 139103053766813)) (node (node (lf 6715326495144419672198) (lf 141304358969537) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132503030849705) (lf 16912449543) (lf 132503030849705) (lf 132503030849705)) (lf 110514274869385) (lf 123709622460577)) (node (node (lf 14832345237) (lf 3277083) (lf 14832345237) (lf 14832345237)) (node (lf 101717107974297) (lf 128654135607336) (lf 101717107974297) (lf 101717107974297)) (lf 13893198023) (lf 9150666052578913616040))) (node (node (node (lf 73733) (lf 111225898279995991730552880) (lf 73733) (lf 73733)) (node (lf 96218610196643) (lf 3506533) (lf 96218610196643) (lf 96218610196643)) (node (lf 69823216705591) (lf 138552827412566) (lf 69823216705591) (lf 69823216705591)) (lf 66526426767385)) (node (node (lf 1543675923) (lf 141304224653533) (lf 1543675923) (lf 1543675923)) (node (lf 7315267629) (lf 1785989) (lf 7315267629) (lf 7315267629)) (lf 46734412161093) (lf 69825498701911)) (node (node (lf 101715631349911) (lf 9482770506747171569856) (lf 101715631349911) (lf 101715631349911)) (node (lf 1387141674136010772) (lf 13422362641) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 8560262142083443769480) (lf 130307766132901)) (node (node (lf 10671579287) (lf 3522857) (lf 10671579287) (lf 10671579287)) (node (lf 136902151184537) (lf 136351522422836) (lf 136902151184537) (lf 136902151184537)) (lf 101553901350691461298487312) (lf 59930565189709))) (node (node (node (lf 1122313) (lf 8892402629997261095088) (lf 1122313) (lf 1122313)) (node (lf 89464347826477860678582308) (lf 3408249) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 9371810785588751548574) (lf 131956697071716) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 136903762026649)) (node (node (lf 83418980732527781374738436) (lf 17114718399) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719399) (lf 1105937) (lf 3288719399) (lf 3288719399)) (lf 125908377247941) (lf 122610245099679)) (node (node (lf 1269787) (lf 3383707) (lf 1269787) (lf 1269787)) (node (lf 105015777091735) (lf 16643981329) (lf 105015777091735) (lf 105015777091735)) (lf 6241755211) (lf 15973531814)) (node (node (lf 87046201075363972919820304) (lf 3359035) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1548349) (lf 105565599039546) (lf 1548349) (lf 1548349)) (lf 1531274456747122756) (lf 132507057873069))) (node (node (node (lf 1417349) (lf 141303956185273) (lf 1417349) (lf 1417349)) (node (lf 128105521160357) (lf 3383707) (lf 128105521160357) (lf 128105521160357)) (lf 106115691389105) (lf 53332555767885)) (node (node (lf 7822230220957885309060) (lf 70926889590881) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040452263) (lf 14227767303) (lf 16040452263) (lf 16040452263)) (lf 14430036163) (lf 106390194929471084095471648)) (node (node (lf 4093878299) (lf 3178773) (lf 4093878299) (lf 4093878299)) (node (lf 31339772715033) (lf 125354526933016) (lf 31339772715033) (lf 31339772715033)) (lf 15906480325) (lf 16712081641)) (node (node (lf 1306066984232058915) (lf 3211591) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 95507501207548606221221916) (lf 123158187999296) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 52232641372183) (lf 1957999)))) (node (node (node (node (lf 9518817198302440767492) (lf 1974385) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229436579) (lf 3318163) (lf 125906229436579) (lf 125906229436579)) (node (lf 9298010295745849426076) (lf 125358553464916) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 53332287348761)) (node (node (lf 1695919) (lf 2072701) (lf 1695919) (lf 1695919)) (node (lf 129204361715875) (lf 12214902838) (lf 129204361715875) (lf 129204361715875)) (lf 5033730115) (lf 139103322218701)) (node (node (lf 1253401) (lf 141304224751857) (lf 1253401) (lf 1253401)) (node (lf 132504104607917) (lf 10200743953) (lf 132504104607917) (lf 132504104607917)) (lf 119310502125705) (lf 9445746397716005126304)) (node (node (lf 2214846491) (lf 3391779) (lf 2214846491) (lf 2214846491)) (node (lf 136902151184567) (lf 139649252048936) (lf 136902151184567) (lf 136902151184567)) (lf 16040714439) (lf 1630363545496281162))) (node (node (node (lf 1122437) (lf 132507192107185) (lf 1122437) (lf 1122437)) (node (lf 11745435815) (lf 3457387) (lf 11745435815) (lf 11745435815)) (node (lf 106115691372719) (lf 15705260138) (lf 106115691372719) (lf 106115691372719)) (lf 119311441764505)) (node (node (lf 10134659219) (lf 8658083935) (lf 10134659219) (lf 10134659219)) (node (lf 11879686315) (lf 15301910628) (lf 11879686315) (lf 11879686315)) (lf 97926090784102505085681668) (lf 12913288357382309134366)) (node (node (lf 88520954912905) (lf 3187075) (lf 88520954912905) (lf 88520954912905)) (node (lf 101716973625493) (lf 14362001425) (lf 101716973625493) (lf 101716973625493)) (lf 1486230763086635074) (lf 129757943210148)) (node (node (lf 14966579351) (lf 3211569) (lf 14966579351) (lf 14966579351)) (node (lf 9150449853405433495704) (lf 105565330604086) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 123709085573321) (lf 68727060930661))) (node (node (node (lf 6198790635083801870468) (lf 1040505) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347826477860678565896) (lf 3506553) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 35738356162593) (lf 131957099724906) (lf 35738356162593) (lf 35738356162593)) (lf 136903761928345)) (node (node (lf 117108257235091) (lf 2105473) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243499) (lf 11274616839) (lf 4228243499) (lf 4228243499)) (lf 8412670172895966150788) (lf 9371954918371161194702)) (node (node (lf 87421711769747) (lf 3244301) (lf 87421711769747) (lf 87421711769747)) (node (lf 104465954168982) (lf 17046683665) (lf 104465954168982) (lf 104465954168982)) (lf 7315529805) (lf 62129454227497)) (node (node (lf 123708011454623) (lf 3277117) (lf 123708011454623) (lf 123708011454623)) (node (lf 33539064504365) (lf 14631256122) (lf 33539064504365) (lf 33539064504365)) (lf 121510599237829) (lf 139104396091621))) (node (node (node (lf 1679533) (lf 140754200363192) (lf 1679533) (lf 1679533)) (node (lf 8560081976655523119240) (lf 3309953) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744801) (lf 68725987057693)) (node (node (lf 47832447000599) (lf 70926889394241) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737416622121) (lf 1785863) (lf 35737416622121) (lf 35737416622121)) (lf 48933703852101) (lf 141302345490653)) (node (node (lf 6241394717) (lf 3162391) (lf 6241394717) (lf 6241394717)) (node (lf 35737953542169) (lf 138548666662936) (lf 35737953542169) (lf 35737953542169)) (lf 5436465227) (lf 16712016041)) (node (node (lf 93469629776035) (lf 3424585) (lf 93469629776035) (lf 93469629776035)) (node (lf 106115557187741) (lf 136352327729216) (lf 106115557187741) (lf 106115557187741)) (lf 122610110881991) (lf 69826572574799)))) (node (node (node (node (lf 1204359) (lf 62129856946225) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 3473761) (lf 125906229502117) (lf 125906229502117)) (node (lf 35738356244527) (lf 138552693194836) (lf 35738356244527) (lf 35738356244527)) (lf 66526963769429)) (node (node (lf 270353) (lf 1711438235534458940) (lf 270353) (lf 270353)) (node (lf 1053944579064430763) (lf 12885991488) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13624729795) (lf 9298167940976811344076)) (node (node (lf 48930482233365) (lf 141304224686273) (lf 48930482233365) (lf 48930482233365)) (node (lf 8855301943827497320592) (lf 12080021521) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128107668906181) (lf 57731139018789)) (node (node (lf 4228112411) (lf 3211559) (lf 4228112411) (lf 4228112411)) (node (lf 106115288703145) (lf 109963242962996) (lf 106115288703145) (lf 106115288703145)) (lf 53331750412361) (lf 131407546245291))) (node (node (node (lf 73735) (lf 132507191877809) (lf 73735) (lf 73735)) (node (lf 12282290339) (lf 3408241) (lf 12282290339) (lf 12282290339)) (node (lf 140200686117023) (lf 17047437438) (lf 140200686117023) (lf 140200686117023)) (lf 136903762043081)) (node (node (lf 1220629) (lf 69826438225983) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 16107217008) (lf 12685025453) (lf 12685025453)) (lf 117111478853827) (lf 123710025195679)) (node (node (lf 119307280490633) (lf 3252619) (lf 119307280490633) (lf 119307280490633)) (node (lf 101167217803412) (lf 15033171985) (lf 101167217803412) (lf 101167217803412)) (lf 120410416439491) (lf 16040927431)) (node (node (lf 35736342749209) (lf 3424565) (lf 35736342749209) (lf 35736342749209)) (node (lf 34638710399003) (lf 14631223350) (lf 34638710399003) (lf 34638710399003)) (lf 132506252353741) (lf 68727060930605))) (node (node (node (lf 368657) (lf 1040439) (lf 368657) (lf 368657)) (node (lf 128104447402149) (lf 3375485) (lf 128104447402149) (lf 128104447402149)) (node (lf 96718788228421268288241712) (lf 136355548954736) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 9150593986187843141784)) (node (node (lf 99516339658901) (lf 70927023841345) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702699) (lf 12214255623) (lf 11879702699) (lf 11879702699)) (lf 47834058006599) (lf 9371954918370892693662)) (node (node (lf 102815008776339) (lf 3162383) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515577) (lf 100065759117336) (lf 1515577) (lf 1515577)) (lf 14027432139) (lf 66528037642313)) (node (node (lf 123708011454617) (lf 3473729) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723570860061) (lf 131953878499386) (lf 68723570860061) (lf 68723570860061)) (lf 120960776315076) (lf 139104396091565))) (node (node (node (lf 647185) (lf 1153058409375531192) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 1106053) (lf 1400875) (lf 1400875)) (lf 141300197728433) (lf 123709890978005)) (node (node (lf 118207768879251) (lf 70926084087873) (lf 118207768879251) (lf 118207768879251)) (node (lf 62125695672361) (lf 15301640199) (lf 62125695672361) (lf 62125695672361)) (lf 99135164195684672269221896) (lf 141302345490641)) (node (node (lf 10805813403) (lf 3408153) (lf 10805813403) (lf 10805813403)) (node (lf 66524279119897) (lf 102265856147496) (lf 66524279119897) (lf 66524279119897)) (lf 6375989319) (lf 132506789388457)) (node (node (lf 55528894275619) (lf 3162443) (lf 55528894275619) (lf 55528894275619)) (node (lf 139100906021045) (lf 117661166649416) (lf 139100906021045) (lf 139100906021045)) (lf 122060287959238) (lf 132507192090799)))) (node (node (node (node (lf 1597587) (lf 111225898279995991999184976) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 3375461) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738356211743) (lf 125358687682646) (lf 35738356211743) (lf 35738356211743)) (lf 66526426865689)) (node (node (lf 1319057) (lf 14020102025498287898684) (lf 1319057) (lf 1319057)) (node (lf 3020251173) (lf 14228168788) (lf 3020251173) (lf 3020251173)) (lf 55530236715075) (lf 9298154428528259072156)) (node (node (lf 84628054252200188107210760) (lf 141303956119745) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 33538661720085) (lf 12482723857) (lf 33538661720085) (lf 33538661720085)) (lf 8560262142083443769540) (lf 1603338648727093284)) (node (node (lf 10805829787) (lf 3408169) (lf 10805829787) (lf 10805829787)) (node (lf 136901614280873) (lf 123157382692916) (lf 136901614280873) (lf 136901614280873)) (lf 62127843418185) (lf 68727060930667))) (node (node (node (lf 1122439) (lf 141303419314353) (lf 1122439) (lf 1122439)) (node (lf 57728185999399) (lf 3506545) (lf 57728185999399) (lf 57728185999399)) (node (lf 140200551833775) (lf 136354475212896) (lf 140200551833775) (lf 140200551833775)) (lf 136904298930389)) (node (node (lf 29139004497941) (lf 17249067199) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906349229) (lf 16912523388) (lf 15906349229) (lf 15906349229)) (lf 125908377182403) (lf 140202833862863)) (node (node (lf 7969822190145161576596) (lf 3449251) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3825655831) (lf 15704342545) (lf 3825655831) (lf 3825655831)) (lf 1053962173398221003) (lf 15973810374)) (node (node (lf 53328528777241) (lf 3359031) (lf 53328528777241) (lf 53328528777241)) (node (lf 1414164371814563866) (lf 131953610063926) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 8855446076609906966672) (lf 110016824868412175078228012))) (node (node (node (lf 1286289) (lf 8658034777) (lf 1286289) (lf 1286289)) (node (lf 128105521160359) (lf 3473789) (lf 128105521160359) (lf 128105521160359)) (node (lf 96718788228420168508112928) (lf 139654620758136) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 14832853195)) (node (node (lf 6641530511650192507012) (lf 70927023743073) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11745452199) (lf 12885426183) (lf 11745452199) (lf 11745452199)) (lf 13893181639) (lf 53332555800609)) (node (node (lf 981871590655615122) (lf 3293455) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524279136309) (lf 116558433779736) (lf 66524279136309) (lf 66524279136309)) (lf 14027432133) (lf 16175145189)) (node (node (lf 8265006124671490523280) (lf 3490115) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 68723839311917) (lf 109964048269376) (lf 68723839311917) (lf 68723839311917)) (lf 120960574849172) (lf 9298240007368016167084))) (node (node (node (lf 1302673) (lf 2072763) (lf 1302673) (lf 1302673)) (node (lf 58827831861283) (lf 1187973) (lf 58827831861283) (lf 58827831861283)) (lf 7121298999747529801888) (lf 121510733455565)) (node (node (lf 100615985488019) (lf 141304359002337) (lf 100615985488019) (lf 100615985488019)) (node (lf 91882494582086001678942224) (lf 16107044871) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 99135754527527676485861384) (lf 141302345474265)) (node (node (lf 10805813397) (lf 3522841) (lf 10805813397) (lf 10805813397)) (node (lf 66524279021593) (lf 117659019165736) (lf 66524279021593) (lf 66524279021593)) (lf 14027448523) (lf 136905372803273)) (node (node (lf 55528894341157) (lf 3342673) (lf 55528894341157) (lf 55528894341157)) (node (lf 139101174472877) (lf 128656283091016) (lf 139101174472877) (lf 139101174472877)) (lf 122060220711062) (lf 140203907735759))))) (node (node (node (node (node (lf 286725) (lf 17114718415) (lf 286725) (lf 286725)) (node (lf 125905424130211) (lf 3539285) (lf 125905424130211) (lf 125905424130211)) (node (lf 9298023808194401697964) (lf 117661971955796) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 48934106603545)) (node (node (lf 1695879) (lf 1925307) (lf 1695879) (lf 1695879)) (node (lf 102815948431523) (lf 12080021509) (lf 102815948431523) (lf 102815948431523)) (lf 9445602263833815416992) (lf 123709890928845)) (node (node (lf 7895918115861830975622) (lf 141304358904033) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132504104607919) (lf 16912539772) (lf 132504104607919) (lf 132504104607919)) (lf 119311039013063) (lf 9445746397716005191888)) (node (node (lf 14832607389) (lf 3211553) (lf 14832607389) (lf 14832607389)) (node (lf 136901614297269) (lf 131952670539816) (lf 136901614297269) (lf 136901614297269)) (lf 14966972619) (lf 1925227))) (node (node (node (lf 172037) (lf 111225898279994892218925104) (lf 172037) (lf 172037)) (node (lf 100616656707747) (lf 3539301) (lf 100616656707747) (lf 100616656707747)) (node (lf 106115691405495) (lf 139652339056726) (lf 106115691405495) (lf 106115691405495)) (lf 123709622509781)) (node (node (lf 1812111379) (lf 141304224522429) (lf 1812111379) (lf 1812111379)) (node (lf 4094009381) (lf 15033171973) (lf 4094009381) (lf 4094009381)) (lf 55530505183301) (lf 53332690001951)) (node (node (lf 119307817394327) (lf 9482770506746634698944) (lf 119307817394327) (lf 119307817394327)) (node (lf 11363464596172608667668) (lf 13422960712) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 8560262142083443753096) (lf 128108474179749)) (node (node (lf 12819095707) (lf 3162411) (lf 12819095707) (lf 12819095707)) (node (lf 136901614182553) (lf 138550545711156) (lf 136901614182553) (lf 136901614182553)) (lf 114912858317001) (lf 59930565189677))) (node (node (node (lf 40134926082057) (lf 9445818464107209818288) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347790445215167578120) (lf 3424633) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 9371810785588751483038) (lf 136354743648356) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 136904298930377)) (node (node (lf 83418980840616371454885892) (lf 17114587327) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4228259887) (lf 1187975) (lf 4228259887) (lf 4228259887)) (lf 7822338331541218279556) (lf 140202699612367)) (node (node (lf 32437673615379) (lf 3211529) (lf 32437673615379) (lf 32437673615379)) (node (lf 101717107859607) (lf 16644186232) (lf 101717107859607) (lf 101717107859607)) (lf 7315497035) (lf 1908841)) (node (node (lf 88521357631641) (lf 3391803) (lf 88521357631641) (lf 88521357631641)) (node (lf 35738222026805) (lf 109963645616186) (lf 35738222026805) (lf 35738222026805)) (lf 1531274456747122708) (lf 139104127639781))) (node (node (node (lf 1679493) (lf 141303956054201) (lf 1679493) (lf 1679493)) (node (lf 128105521225897) (lf 3408255) (lf 128105521225897) (lf 128105521225897)) (lf 106115691389089) (lf 68725987057749)) (node (node (lf 1237015) (lf 70926889590849) (lf 1237015) (lf 1237015)) (node (lf 16040583343) (lf 14228185172) (lf 16040583343) (lf 16040583343)) (lf 14430101703) (lf 106390194929471083827036192)) (node (node (lf 6241361947) (lf 3195157) (lf 6241361947) (lf 6241361947)) (node (lf 66524279136297) (lf 128653061865496) (lf 66524279136297) (lf 66524279136297)) (lf 15906611405) (lf 16175145161)) (node (node (lf 11208532131) (lf 3227975) (lf 11208532131) (lf 11208532131)) (node (lf 95509714816837451367415836) (lf 125357211287616) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 6376054807) (lf 69826572574827)))) (node (node (node (node (lf 1204357) (lf 62129856946281) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 3342687) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298023808193998979228) (lf 128657088397396) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 48934106505241)) (node (node (lf 927837191354318982) (lf 70926889492541) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167055019) (lf 12482723845) (lf 129205167055019) (lf 129205167055019)) (lf 1450199766641705027) (lf 139103322218653)) (node (node (lf 31338296188951) (lf 141304224751841) (lf 31338296188951) (lf 31338296188951)) (node (lf 132504104607913) (lf 10201735192) (lf 132504104607913) (lf 132504104607913)) (lf 128106595147913) (lf 9445746397715736690848)) (node (node (lf 2214846487) (lf 3227941) (lf 2214846487) (lf 2214846487)) (node (lf 101717107875993) (lf 100067638165556) (lf 101717107875993) (lf 101717107875993)) (lf 16040845519) (lf 1630363545496281130))) (node (node (node (lf 1220741) (lf 132507192074449) (lf 1220741) (lf 1220741)) (node (lf 12282306727) (lf 3309933) (lf 12282306727) (lf 12282306727)) (node (lf 106115691372703) (lf 16107913328) (lf 106115691372703) (lf 106115691372703)) (lf 123709622509769)) (node (node (lf 10403094675) (lf 8523735135) (lf 10403094675) (lf 10403094675)) (node (lf 11611234469) (lf 15704342533) (lf 11611234469) (lf 11611234469)) (lf 97926681079912863791333380) (lf 123710025195735)) (node (node (lf 101715631349909) (lf 3195139) (lf 101715631349909) (lf 101715631349909)) (node (lf 103915996881045) (lf 14362484822) (lf 103915996881045) (lf 103915996881045)) (lf 113813212455107) (lf 127558718357668)) (node (node (lf 14966841503) (lf 3309873) (lf 14966841503) (lf 14966841503)) (node (lf 9150449853405299277976) (lf 109963377180726) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 132505178595529) (lf 62129722662989))) (node (node (node (lf 7379382255801213173892) (lf 991319) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318121824421) (lf 3539321) (lf 97318121824421) (lf 97318121824421)) (node (lf 35738221944865) (lf 136355146301546) (lf 35738221944865) (lf 35738221944865)) (lf 9150593986187843240136)) (node (node (lf 99516339626131) (lf 70927023841401) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468971) (lf 11275395112) (lf 7449468971) (lf 7449468971)) (lf 8412670172896167501956) (lf 8265145767599913156766)) (node (node (lf 120407194837147) (lf 3260685) (lf 120407194837147) (lf 120407194837147)) (node (lf 101167352037526) (lf 17046839422) (lf 101167352037526) (lf 101167352037526)) (lf 6241755205) (lf 66527500738633)) (node (node (lf 106113677893785) (lf 3350935) (lf 106113677893785) (lf 106113677893785)) (node (lf 33539064504349) (lf 123157785346106) (lf 33539064504349) (lf 33539064504349)) (lf 121510599237781) (lf 132507057823949))) (node (node (node (lf 918828892453732484) (lf 140754200232120) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118005452542083208) (lf 57349) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115557171377) (lf 68725718556749)) (node (node (lf 84023517546408279781031942) (lf 70926621089889) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 62125695688745) (lf 1785991) (lf 62125695688745) (lf 62125695688745)) (lf 44535120437257) (lf 123710025212065)) (node (node (lf 4093878293) (lf 3211543) (lf 4093878293) (lf 4093878293)) (node (lf 66524816023605) (lf 139648178307096) (lf 66524816023605) (lf 66524816023605)) (lf 5436465223) (lf 15638012073)) (node (node (lf 1351717) (lf 3457353) (lf 1351717) (lf 1351717)) (node (lf 139101174472891) (lf 138551351017536) (lf 139101174472891) (lf 139101174472891)) (lf 122610110881943) (lf 69826572574767)))) (node (node (node (node (lf 1335431) (lf 70926084202577) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 3490145) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738356244511) (lf 139652204838996) (lf 35738356244511) (lf 35738356244511)) (lf 53332287332377)) (node (node (lf 401425) (lf 1711438235534327868) (lf 401425) (lf 401425)) (node (lf 1053944579064422562) (lf 13422362629) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 111063963566275) (lf 8265136760400524181660)) (node (node (lf 84628054144109948558278664) (lf 141304224555201) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 8855301943827497287824) (lf 12080783412) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 119310502109321) (lf 59930162274341)) (node (node (lf 4228112407) (lf 3227943) (lf 4228112407) (lf 4228112407)) (node (lf 106115288703129) (lf 116560312827956) (lf 106115288703129) (lf 106115288703129)) (lf 62127843434569) (lf 1071986469458493610))) (node (node (node (lf 188423) (lf 132507057856689) (lf 188423) (lf 188423)) (node (lf 12282355879) (lf 3441009) (lf 12282355879) (lf 12282355879)) (node (lf 105015911309487) (lf 125359358771296) (lf 105015911309487) (lf 105015911309487)) (lf 119311441666201)) (node (node (lf 29138736029715) (lf 14093889002892771967038) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906250925) (lf 16643981317) (lf 15906250925) (lf 15906250925)) (lf 125907571876035) (lf 123710025162959)) (node (node (lf 119309428007061) (lf 3285391) (lf 119309428007061) (lf 119309428007061)) (node (lf 103366241058964) (lf 15033573472) (lf 103366241058964) (lf 103366241058964)) (lf 129206509461699) (lf 16040927399)) (node (node (lf 53328528793625) (lf 3473717) (lf 53328528793625) (lf 53328528793625)) (node (lf 1414164371881812010) (lf 123157516910646) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 132506252353737) (lf 68726792429645))) (node (node (node (lf 630801) (lf 712759) (lf 630801) (lf 630801)) (node (lf 101716705222823) (lf 3391869) (lf 101716705222823) (lf 101716705222823)) (node (lf 96718788228421268288241696) (lf 138554572243056) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 9150593986187708924056)) (node (node (lf 117108525703317) (lf 70927023808625) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702695) (lf 12214919222) (lf 11879702695) (lf 11879702695)) (lf 12027664488512300269574) (lf 9371950412022486253726)) (node (node (lf 120407194820755) (lf 3211535) (lf 120407194820755) (lf 120407194820755)) (node (lf 35737953558581) (lf 102264782405656) (lf 35737953558581) (lf 35737953558581)) (lf 13758980293) (lf 66528037642281)) (node (node (lf 7084274890716363292816) (lf 3506497) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 35738221977645) (lf 136351925076026) (lf 35738221977645) (lf 35738221977645)) (lf 990910679573102740) (lf 139104127590605))) (node (node (node (lf 385055) (lf 2089213) (lf 385055) (lf 385055)) (node (lf 32438747504683) (lf 139269) (lf 32438747504683) (lf 32438747504683)) (lf 141300197728417) (lf 123709890977997)) (node (node (lf 100615985504407) (lf 116061638510497148122693696) (lf 100615985504407) (lf 100615985504407)) (node (lf 62126769446957) (lf 15301927012) (lf 62126769446957) (lf 62126769446957)) (lf 99135754491495030974873608) (lf 123710025113761)) (node (node (lf 10537361557) (lf 3424537) (lf 10537361557) (lf 10537361557)) (node (lf 35737953443865) (lf 105564391079976) (lf 35737953443865) (lf 35737953443865)) (lf 7449731143) (lf 136904835899593)) (node (node (lf 29140078370853) (lf 3195211) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557138605) (lf 14631370824) (lf 106115557138605) (lf 106115557138605)) (lf 122060287959190) (lf 17114734831)))) (node (node (node (node (lf 1597603) (lf 111225898279995991999184944) (lf 1597603) (lf 1597603)) (node (lf 8412526040113757855876) (lf 3391845) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 69823350956087) (lf 128657222615126) (lf 69823350956087) (lf 69823350956087)) (lf 66526963769417)) (node (node (lf 1450129) (lf 17249050861) (lf 1450129) (lf 1450129)) (node (lf 7315234859) (lf 14362001413) (lf 7315234859) (lf 7315234859)) (lf 46734412128323) (lf 9298167940976408625308)) (node (node (lf 84628054252200188107194376) (lf 141303419248833) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1387141674337476644) (lf 12483436602) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 7969930299079227113608) (lf 1603340847750348836)) (node (node (lf 10805829783) (lf 3424553) (lf 10805829783) (lf 10805829783)) (node (lf 136901614280857) (lf 125356405981236) (lf 136901614280857) (lf 136901614280857)) (lf 62128917192781) (lf 62129722712141))) (node (node (node (lf 1237127) (lf 132506789224625) (lf 1237127) (lf 1237127)) (node (lf 31339370061861) (lf 3539313) (lf 31339370061861) (lf 31339370061861)) (node (lf 140200551833759) (lf 138553498501216) (lf 140200551833759) (lf 140200551833759)) (lf 123709622493337)) (node (node (lf 46731190542357) (lf 141304358887647) (lf 46731190542357) (lf 46731190542357)) (node (lf 8707709976289488486564) (lf 17046683653) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 117111747322053) (lf 140202833862815)) (node (node (lf 7969822186296669536392) (lf 3482023) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3691307031) (lf 15704662122) (lf 3691307031) (lf 3691307031)) (lf 1679437) (lf 15973810342)) (node (node (lf 53330676293661) (lf 3424567) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819341499) (lf 136351656640566) (lf 12819341499) (lf 12819341499)) (lf 8855446076609772716176) (lf 110016824881924623227781164))) (node (node (node (lf 1417361) (lf 8658034745) (lf 1417361) (lf 1417361)) (node (lf 128104447402121) (lf 3506557) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115691421881) (lf 139654889193596) (lf 106115691421881) (lf 106115691421881)) (lf 14967070875)) (node (node (lf 7822122132367603810436) (lf 70927023743041) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226795) (lf 12886007872) (lf 12819226795) (lf 12819226795)) (lf 14430052551) (lf 53332555735073)) (node (node (lf 981886983952629915) (lf 3326223) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 35737953558569) (lf 117657945423896) (lf 35737953558569) (lf 35737953558569)) (lf 14832771277) (lf 16712016101)) (node (node (lf 1335331) (lf 3178821) (lf 1335331) (lf 1335331)) (node (lf 68723839311901) (lf 116561118134336) (lf 68723839311901) (lf 68723839311901)) (lf 990910679573102740) (lf 9298240007368015970476))) (node (node (node (lf 1433745) (lf 2089195) (lf 1433745) (lf 1433745)) (node (lf 10994520702001000833058) (lf 10200743941) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933595545776) (lf 139103053766869)) (node (node (lf 118208171532435) (lf 141304359002305) (lf 118208171532435) (lf 118208171532435)) (node (lf 91882494649641645491191824) (lf 16107233392) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 114912455614661) (lf 141302345474257)) (node (node (lf 12684894365) (lf 3162395) (lf 12684894365) (lf 12684894365)) (node (lf 94300641436780481776779288) (lf 14631108648) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 14027448519) (lf 136905372803241)) (node (node (lf 88255274378863047984037892) (lf 3391829) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139101174472861) (lf 131954818023496) (lf 139101174472861) (lf 139101174472861)) (lf 1777753) (lf 140203907735727))))) (node (node (node (node (node (lf 286739) (lf 17114718383) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 3424599) (lf 99517413499043) (lf 99517413499043)) (node (lf 9298023808194401697948) (lf 14631469140) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 53332287348809)) (node (node (lf 1433759) (lf 1794235) (lf 1433759) (lf 1433759)) (node (lf 129204227498147) (lf 12080685108) (lf 129204227498147) (lf 129204227498147)) (lf 1597507) (lf 139103322218709)) (node (node (lf 7896026205551489900678) (lf 141304358904001) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106114751766697) (lf 17046683655) (lf 106114751766697) (lf 106114751766697)) (lf 114912455614601) (lf 8302034753247350751392)) (node (node (lf 8117414157133615939732) (lf 3277089) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115288719529) (lf 136350717116456) (lf 106115288719529) (lf 106115288719529)) (lf 16040714443) (lf 61030211084331))) (node (node (node (lf 303109) (lf 141303419363565) (lf 303109) (lf 303109)) (node (lf 11342766243) (lf 3359083) (lf 11342766243) (lf 11342766243)) (node (lf 106115691405487) (lf 15034171488) (lf 106115691405487) (lf 106115691405487)) (lf 119311441764553)) (node (node (lf 1812127763) (lf 1153060608667254972) (lf 1812127763) (lf 1812127763)) (node (lf 7315234853) (lf 15033475168) (lf 7315234853) (lf 7315234853)) (lf 55531042054213) (lf 69825498701903)) (node (node (lf 101715094462601) (lf 9482761497348356702400) (lf 101715094462601) (lf 101715094462601)) (node (lf 103916265447589) (lf 14227767313) (lf 103916265447589) (lf 103916265447589)) (lf 1663051) (lf 130307497435301)) (node (node (lf 14966579355) (lf 3309867) (lf 14966579355) (lf 14966579355)) (node (lf 7084382990303170461848) (lf 139650057355316) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 123709085573325) (lf 68726792478797))) (node (node (node (lf 79791760605864921497911300) (lf 9445818464106941382832) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 89464347826474012186542088) (lf 3449251) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 9371806279240076607646) (lf 138553766936676) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 123709622395033)) (node (node (lf 86321931657363) (lf 140203773386943) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449485359) (lf 10200743943) (lf 7449485359) (lf 7449485359)) (lf 8412634141899923931268) (lf 140202699579599)) (node (node (lf 10404224882845128286226) (lf 3178765) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 105015642742935) (lf 16912449553) (lf 105015642742935) (lf 105015642742935)) (lf 5436448837) (lf 66528037642341)) (node (node (lf 106113677910173) (lf 3440955) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738222026797) (lf 116560715481146) (lf 35738222026797) (lf 35738222026797)) (lf 1531272257522401300) (lf 130307900350669))) (node (node (node (lf 1417373) (lf 136904835801273) (lf 1417373) (lf 1417373)) (node (lf 6789194545579406164104) (lf 3441023) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744825) (lf 53332555767837)) (node (node (lf 47830433718291) (lf 70926889525345) (lf 47830433718291) (lf 47830433718291)) (node (lf 8781505959783715651750) (lf 14362001415) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7896134315035445444742) (lf 106390194929469984315408416)) (node (node (lf 2214830101) (lf 3227925) (lf 2214830101) (lf 2214830101)) (node (lf 66524279136281) (lf 131951596797976) (lf 66524279136281) (lf 66524279136281)) (lf 8707854109071898132676) (lf 16175145129)) (node (node (lf 11476967587) (lf 3375433) (lf 11476967587) (lf 11476967587)) (node (lf 106115557187765) (lf 128655746220096) (lf 106115557187765) (lf 106115557187765)) (lf 5839052823) (lf 62129856929871)))) (node (node (node (node (lf 1335429) (lf 70926084202605) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 3408225) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564735) (lf 131955623329876) (lf 1564735) (lf 1564735)) (lf 66526426882073)) (node (node (lf 1187857) (lf 68726792364093) (lf 1187857) (lf 1187857)) (node (lf 837765199746654370) (lf 12483338298) (lf 837765199746654370) (lf 837765199746654370)) (lf 13356277955) (lf 139103053717709)) (node (node (lf 48930482233367) (lf 141304224751809) (lf 48930482233367) (lf 48930482233367)) (node (lf 7084346957107568115856) (lf 11274616849) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 119311039013061) (lf 9445746396616225063072)) (node (node (lf 6375612447) (lf 3309861) (lf 6375612447) (lf 6375612447)) (node (lf 136901614297257) (lf 102266661453876) (lf 136901614297257) (lf 136901614297257)) (lf 8781650092566125297862) (lf 1630363545428901930))) (node (node (node (lf 1351813) (lf 141303419363537) (lf 1351813) (lf 1351813)) (node (lf 100617059360931) (lf 3342701) (lf 100617059360931) (lf 100617059360931)) (node (lf 140200686117047) (lf 16644784248) (lf 140200686117047) (lf 140200686117047)) (lf 136904298930391)) (node (node (lf 10403111059) (lf 8523735103) (lf 10403111059) (lf 10403111059)) (node (lf 12684992683) (lf 15704563818) (lf 12684992683) (lf 12684992683)) (lf 97926681115943859833552900) (lf 123710025195727)) (node (node (lf 119307817394325) (lf 3219847) (lf 119307817394325) (lf 119307817394325)) (node (lf 103366442524836) (lf 1785873) (lf 103366442524836) (lf 103366442524836)) (lf 120410416455883) (lf 129757741613220)) (node (node (lf 8191210140627843104918) (lf 3375413) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1531963) (lf 116560447045686) (lf 1531963) (lf 1531963)) (lf 132506252353743) (lf 62129722662957))) (node (node (node (lf 7379454313395251101828) (lf 991287) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716168335525) (lf 3187075) (lf 101716168335525) (lf 101716168335525)) (node (lf 70922862567457) (lf 138554169589866) (lf 70922862567457) (lf 70922862567457)) (lf 8265118743802991411352)) (node (node (lf 117108525670547) (lf 70927023841393) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243495) (lf 12080021511) (lf 4228243495) (lf 4228243495)) (lf 1630279) (lf 9371954918371161194654)) (node (node (lf 102814874558611) (lf 3293453) (lf 102814874558611) (lf 102814874558611)) (node (lf 855785096552431766) (lf 92369177608216) (lf 855785096552431766) (lf 855785096552431766)) (lf 7315497029) (lf 66527500738601)) (node (node (lf 123705863938201) (lf 3408193) (lf 123705863938201) (lf 123705863938201)) (node (lf 68723570860085) (lf 125356808634426) (lf 68723570860085) (lf 68723570860085)) (lf 119311307415701) (lf 132507057823917))) (node (node (node (lf 253969) (lf 136904768684216) (lf 253969) (lf 253969)) (node (lf 8560118009301034123400) (lf 1105925) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115557171361) (lf 68725718556701)) (node (node (lf 87421443301523) (lf 70926621089857) (lf 87421443301523) (lf 87421443301523)) (node (lf 62126769446959) (lf 15033171975) (lf 62126769446959) (lf 62126769446959)) (lf 57729796874249) (lf 123710025179345)) (node (node (lf 6241361941) (lf 3227927) (lf 6241361941) (lf 6241361941)) (node (lf 31339638497305) (lf 98967321215016) (lf 31339638497305) (lf 31339638497305)) (lf 6376005711) (lf 136905372803301)) (node (node (lf 29139809902627) (lf 3490121) (lf 29139809902627) (lf 29139809902627)) (node (lf 103916399665325) (lf 139650862661696) (lf 103916399665325) (lf 103916399665325)) (lf 119311441649815) (lf 16175194347)))) (node (node (node (node (lf 1597575) (lf 70926084202545) (lf 1597575) (lf 1597575)) (node (lf 8412490009117514285188) (lf 3514795) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823350956091) (lf 14631485526) (lf 69823350956091) (lf 69823350956091)) (lf 66526426865737)) (node (node (lf 663569) (lf 14020102025498287898684) (lf 663569) (lf 663569)) (node (lf 1417261) (lf 13422862408) (lf 1417261) (lf 1417261)) (lf 1613893) (lf 9298167940976811344028)) (node (node (lf 84628054252200188107210772) (lf 141303956250849) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8855301943827363070096) (lf 12214255633) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 128106595131529) (lf 1603340847951945796)) (node (node (lf 6375596055) (lf 3260711) (lf 6375596055) (lf 6375596055)) (node (lf 136902151184565) (lf 117659824472116) (lf 136902151184565) (lf 136902151184565)) (lf 62128917192783) (lf 1941613))) (node (node (node (lf 319495) (lf 141303419347153) (lf 319495) (lf 319495)) (node (lf 6715398561535624495238) (lf 3457393) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 105015911309471) (lf 128657893703776) (lf 105015911309471) (lf 105015911309471)) (lf 136903762043033)) (node (node (lf 46730922074131) (lf 17249067247) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992677) (lf 16644087928) (lf 12684992677) (lf 12684992677)) (lf 117111747289283) (lf 140202833862871)) (node (node (lf 6789122479188201341064) (lf 3350935) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 846777897163456660) (lf 15301640209) (lf 846777897163456660) (lf 846777897163456660)) (lf 981897982156300482) (lf 15637995687)) (node (node (lf 53330676293663) (lf 3506485) (lf 53330676293663) (lf 53330676293663)) (node (lf 1414164371881811994) (lf 125356540198966) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 8265082710607389065360) (lf 68726792429613))) (node (node (node (lf 237573) (lf 2039929) (lf 237573) (lf 237573)) (node (lf 128104984289447) (lf 3416479) (lf 128104984289447) (lf 128104984289447)) (node (lf 96718788228421268288176160) (lf 139654083887216) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 122610379350219)) (node (node (lf 117110136316053) (lf 70927023808609) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819243183) (lf 12482723847) (lf 12819243183) (lf 12819243183)) (lf 13490512067) (lf 1843297)) (node (node (lf 120409073901723) (lf 3244303) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339772813353) (lf 105563317338136) (lf 31339772813353) (lf 31339772813353)) (lf 14832738507) (lf 62129453998121)) (node (node (lf 8264866511433774596240) (lf 3522881) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 35738221977629) (lf 138550948364346) (lf 35738221977629) (lf 35738221977629)) (lf 120960776315028) (lf 139104127590573))) (node (node (node (lf 647199) (lf 2072811) (lf 647199) (lf 647199)) (node (lf 58827831877675) (lf 1187845) (lf 58827831877675) (lf 58827831877675)) (lf 106115288670369) (lf 139103322218715)) (node (node (lf 118208171548823) (lf 141304359002361) (lf 118208171548823) (lf 118208171548823)) (node (lf 62126769446953) (lf 15704342535) (lf 62126769446953) (lf 62126769446953)) (lf 99135754527523827993837576) (lf 141302345490593)) (node (node (lf 12684861595) (lf 3473689) (lf 12684861595) (lf 12684861595)) (node (lf 66524816023593) (lf 109962437656616) (lf 66524816023593) (lf 66524816023593)) (lf 7449862223) (lf 136904835899561)) (node (node (lf 55528357437477) (lf 3342667) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557138589) (lf 123158724870216) (lf 106115557138589) (lf 106115557138589)) (lf 118761685827734) (lf 16175194319)))) (node (node (node (node (lf 873787397950718084) (lf 111225344864161882050265136) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 3424613) (lf 1368103) (lf 1368103)) (node (lf 69823350956079) (lf 131955757547606) (lf 69823350956079) (lf 69823350956079)) (lf 53332287234073)) (node (node (lf 1712273) (lf 17249050845) (lf 1712273) (lf 1712273)) (node (lf 3288703013) (lf 14362386518) (lf 3288703013) (lf 3288703013)) (lf 55530505150531) (lf 1826911)) (node (node (lf 101715094462613) (lf 9482770506747171700960) (lf 101715094462613) (lf 101715094462613)) (node (lf 1387141674337476628) (lf 12885426193) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 8560226109437932765320) (lf 13134568226422339960868)) (node (node (lf 12819112095) (lf 3457321) (lf 12819112095) (lf 12819112095)) (node (lf 106115288604825) (lf 128654940913716) (lf 106115288604825) (lf 106115288604825)) (lf 62128917192777) (lf 62129722712109))) (node (node (node (lf 1368199) (lf 9445818464107210014928) (lf 1368199) (lf 1368199)) (node (lf 26940786647049) (lf 3252619) (lf 26940786647049) (lf 26940786647049)) (node (lf 7084410014100092207262) (lf 139653010145376) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 136903762026697)) (node (node (lf 46732801155093) (lf 141304358756543) (lf 46732801155093) (lf 46732801155093)) (node (lf 1433647) (lf 17046741118) (lf 1433647) (lf 1433647)) (lf 125907840344261) (lf 122610245099727)) (node (node (lf 7969822190145161576584) (lf 3514795) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11437260579666835849238) (lf 16107044881) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5436448843) (lf 15570878630)) (node (node (lf 53330676293657) (lf 3473719) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325083) (lf 138550679928886) (lf 12819325083) (lf 12819325083)) (lf 1744981) (lf 132507057873125))) (node (node (node (lf 1679505) (lf 13872528070709319761976) (lf 1679505) (lf 1679505)) (node (lf 101716705222821) (lf 3539325) (lf 101716705222821) (lf 101716705222821)) (lf 106115691421857) (lf 999920078253801626)) (node (node (lf 7822230218758660702340) (lf 70927023611969) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040452267) (lf 13422362631) (lf 16040452267) (lf 16040452267)) (lf 118211393151171) (lf 106390194929471084095537232)) (node (node (lf 1286173) (lf 3358995) (lf 1286173) (lf 1286173)) (node (lf 35737953558553) (lf 14630977560) (lf 35737953558553) (lf 35737953558553)) (lf 15906513101) (lf 15638241481)) (node (node (lf 2617548835) (lf 3227973) (lf 2617548835) (lf 2617548835)) (node (lf 68723570810925) (lf 117660629778496) (lf 68723570810925) (lf 68723570810925)) (lf 1761367) (lf 9298226494919463764140))) (node (node (node (lf 1695889) (lf 2089179) (lf 1695889) (lf 1695889)) (node (lf 10994736874783114616866) (lf 10201636888) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933595545760) (lf 121510733455517)) (node (node (lf 118209782145171) (lf 141304358969585) (lf 118209782145171) (lf 118209782145171)) (node (lf 106114751783085) (lf 16643981319) (lf 106114751783085) (lf 106114751783085)) (lf 119310502125765) (lf 141302345474209)) (node (node (lf 14832378013) (lf 3195163) (lf 14832378013) (lf 14832378013)) (node (lf 106115288719541) (lf 123156577386536) (lf 106115288719541) (lf 106115288719541)) (lf 14966989007) (lf 132506789159081)) (node (node (lf 88255274414894044026257412) (lf 3424597) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139100905971885) (lf 136352864600136) (lf 139100905971885) (lf 139100905971885)) (lf 53332287348821) (lf 17114718443))))) (node (node (node (node (node (lf 548899) (lf 9372026984762365821102) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 3277149) (lf 125905692565667) (lf 125905692565667)) (node (lf 9298023808194401632412) (lf 123159530176596) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 66526963769431)) (node (node (lf 1695903) (lf 1144052859522465978) (lf 1695903) (lf 1695903)) (node (lf 102816082649251) (lf 12214255621) (lf 102816082649251) (lf 102816082649251)) (lf 4765294659) (lf 123709890928797)) (node (node (lf 7896026205551422750854) (lf 141304358772929) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132503030833321) (lf 17046757502) (lf 132503030833321) (lf 132503030833321)) (lf 128107668906183) (lf 9445746397716005191840)) (node (node (lf 1302559) (lf 3293473) (lf 1302559) (lf 1302559)) (node (lf 106115288719513) (lf 138549740404776) (lf 106115288719513) (lf 106115288719513)) (lf 14966972615) (lf 59930564976683))) (node (node (node (lf 565253) (lf 132507192107217) (lf 565253) (lf 565253)) (node (lf 100617059377319) (lf 3391851) (lf 100617059377319) (lf 100617059377319)) (node (lf 140200686117051) (lf 15302606948) (lf 140200686117051) (lf 140200686117051)) (lf 136903762043093)) (node (node (lf 1234000593027235859) (lf 2089087) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 7315365933) (lf 15301640197) (lf 7315365933) (lf 7315365933)) (lf 55531042086981) (lf 69825498701855)) (node (node (lf 119309428007063) (lf 3162371) (lf 119309428007063) (lf 119309428007063)) (node (lf 103916265447573) (lf 14228267092) (lf 103916265447573) (lf 103916265447573)) (lf 58829174317131) (lf 129757943210180)) (node (node (lf 12819095703) (lf 3178801) (lf 12819095703) (lf 12819095703)) (node (lf 9150418326558640242840) (lf 102266795671606) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 132505178595533) (lf 68726792478765))) (node (node (node (lf 110512261243017) (lf 9445818463007429755056) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347826477860678582280) (lf 3473785) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1581121) (lf 139653278580836) (lf 1581121) (lf 1581121)) (lf 136904298930329)) (node (node (lf 99516071190675) (lf 1153061708313116862) (lf 99516071190675) (lf 99516071190675)) (node (lf 3154468903) (lf 10201653272) (lf 3154468903) (lf 3154468903)) (lf 8412670170696942895236) (lf 140202699579551)) (node (node (lf 1270031589472165906) (lf 3195149) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 104465954168998) (lf 16912621692) (lf 104465954168998) (lf 104465954168998)) (lf 6241787981) (lf 62129454227529)) (node (node (lf 123705863954585) (lf 3522875) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723839311931) (lf 117660227125306) (lf 68723839311931) (lf 68723839311931)) (lf 12544200349672429617172) (lf 130307900350637))) (node (node (node (lf 1679517) (lf 140754200363224) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123428) (lf 3539327) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197744817) (lf 68725987057741)) (node (node (lf 47830836387863) (lf 70926889525313) (lf 47830836387863) (lf 47830836387863)) (node (lf 1450033) (lf 14362402902) (lf 1450033) (lf 1450033)) (lf 1646665) (lf 123710025212121)) (node (node (lf 4093911069) (lf 3277077) (lf 4093911069) (lf 4093911069)) (node (lf 35737953542185) (lf 136349643374616) (lf 35737953542185) (lf 35737953542185)) (lf 1695823) (lf 16712016073)) (node (node (lf 11476983971) (lf 3408201) (lf 11476983971) (lf 11476983971)) (node (lf 106115557187757) (lf 131954281152576) (lf 106115557187757) (lf 106115557187757)) (lf 12617996333166656798742) (lf 62129856929839)))) (node (node (node (node (lf 1597573) (lf 62129856946257) (lf 1597573) (lf 1597573)) (node (lf 125906229469349) (lf 3440993) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738356244535) (lf 136353669906516) (lf 35738356244535) (lf 35738356244535)) (lf 53332287332425)) (node (node (lf 139273) (lf 1711438235534458972) (lf 139273) (lf 139273)) (node (lf 1053937981860438178) (lf 12885426181) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13624713411) (lf 139103053717661)) (node (node (lf 48932092846103) (lf 141304224686305) (lf 48932092846103) (lf 48932092846103)) (node (lf 8855234388183685070992) (lf 11275477032) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128107132035269) (lf 1876069)) (node (node (lf 2080595991) (lf 3162407) (lf 2080595991) (lf 2080595991)) (node (lf 136901614297241) (lf 105565196386356) (lf 136901614297241) (lf 136901614297241)) (lf 1712209) (lf 16040960235))) (node (node (node (lf 1613957) (lf 141303419363505) (lf 1613957) (lf 1613957)) (node (lf 11745419427) (lf 3285391) (lf 11745419427) (lf 11745419427)) (node (lf 140200686117039) (lf 16913219708) (lf 140200686117039) (lf 140200686117039)) (lf 123709622509721)) (node (node (lf 84672462880915) (lf 8523604031) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879686309) (lf 16107044869) (lf 11879686309) (lf 11879686309)) (lf 112713432342723) (lf 140202833862875)) (node (node (lf 101715094446217) (lf 3227907) (lf 101715094446217) (lf 101715094446217)) (node (lf 103366442524820) (lf 1786001) (lf 103366442524820) (lf 103366442524820)) (lf 120410282221763) (lf 1062977070777794724)) (node (node (lf 1318945) (lf 3391797) (lf 1318945) (lf 1318945)) (node (lf 34638710399019) (lf 117659958689846) (lf 34638710399019) (lf 34638710399019)) (lf 132505178579145) (lf 68727060930637))) (node (node (node (lf 237585) (lf 1040471) (lf 237585) (lf 237585)) (node (lf 92919941079177) (lf 3219847) (lf 92919941079177) (lf 92919941079177)) (node (lf 70922862469153) (lf 139653681234026) (lf 70922862469153) (lf 70922862469153)) (lf 9150562459341049888920)) (node (node (lf 117110136283283) (lf 70927023841377) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449600047) (lf 12080701492) (lf 7449600047) (lf 7449600047)) (lf 47833655337027) (lf 9371954918371161129118)) (node (node (lf 120407060603027) (lf 3326221) (lf 120407060603027) (lf 120407060603027)) (node (lf 104465886920854) (lf 98966247473176) (lf 104465886920854) (lf 104465886920854)) (lf 7315628109) (lf 57731139051561)) (node (node (lf 123708011454621) (lf 3440961) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723570860077) (lf 128655343566906) (lf 68723570860077) (lf 68723570860077)) (lf 121510330671253) (lf 139104396091597))) (node (node (node (lf 385041) (lf 1153058409375531192) (lf 385041) (lf 385041)) (node (lf 8560118009301034107016) (lf 1089543) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115557105825) (lf 12839366271999003951132)) (node (node (lf 100615582834835) (lf 70926620958785) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737416605737) (lf 15033491552) (lf 35737416605737) (lf 35737416605737)) (lf 99135754527527676485877828) (lf 141302345490649)) (node (node (lf 6241624093) (lf 3277079) (lf 6241624093) (lf 6241624093)) (node (lf 66524279119913) (lf 100066832859176) (lf 66524279119913) (lf 66524279119913)) (lf 6375989323) (lf 132506789388489)) (node (node (lf 55528088969251) (lf 3539273) (lf 55528088969251) (lf 55528088969251)) (node (lf 103916399665309) (lf 116561655005256) (lf 103916399665309) (lf 103916399665309)) (lf 122609976533143) (lf 132507192090831)))) (node (node (node (node (lf 1335443) (lf 62129722499121) (lf 1335443) (lf 1335443)) (node (lf 8412526037914533249156) (lf 3539297) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738356211759) (lf 123159664394326) (lf 35738356211759) (lf 35738356211759)) (lf 48933972287513)) (node (node (lf 1187977) (lf 1711436585126035516) (lf 1187977) (lf 1187977)) (node (lf 3288703019) (lf 14227767301) (lf 3288703019) (lf 3288703019)) (lf 46734143692867) (lf 9298167940976811278492)) (node (node (lf 84628054252196339615170568) (lf 141303956250817) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1482805) (lf 12215001142) (lf 1482805) (lf 1482805)) (lf 128107132035209) (lf 1603340847951945764)) (node (node (lf 6375858207) (lf 3309863) (lf 6375858207) (lf 6375858207)) (node (lf 101716973658265) (lf 14631206964) (lf 101716973658265) (lf 101716973658265)) (lf 53331750395977) (lf 62129722712165))) (node (node (node (lf 581639) (lf 141303419347121) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 3482023) (lf 1384489) (lf 1384489)) (node (lf 140200551866551) (lf 131956428636256) (lf 140200551866551) (lf 140200551866551)) (lf 123709622493385)) (node (node (lf 46732801122323) (lf 17249067231) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218149) (lf 16912449541) (lf 15906218149) (lf 15906218149)) (lf 125907840311491) (lf 123710025162911)) (node (node (lf 7969714099905612644488) (lf 3416479) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1499191) (lf 15302008932) (lf 1499191) (lf 1499191)) (lf 1053955576194228418) (lf 16040648871)) (node (node (lf 35736342732825) (lf 3522869) (lf 35736342732825) (lf 35736342732825)) (node (lf 1414163272302936090) (lf 128655075131446) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 8855378520966094717072) (lf 110016382146554406048989228))) (node (node (node (lf 9887797121271134814212) (lf 8658034793) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168335497) (lf 3441021) (lf 101716168335497) (lf 101716168335497)) (node (lf 96718788228421268019740704) (lf 138555109113976) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 14967087323)) (node (node (lf 117110136348821) (lf 70927023808577) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040468655) (lf 12483354682) (lf 16040468655) (lf 16040468655)) (lf 118211393167559) (lf 53332690018337)) (node (node (lf 837756402579759250) (lf 3260687) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 31339772813337) (lf 109961363914776) (lf 31339772813337) (lf 31339772813337)) (lf 15906480331) (lf 66527500509225)) (node (node (lf 8265006124671624773776) (lf 3547567) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 68723839311925) (lf 139650460008506) (lf 68723839311925) (lf 68723839311925)) (lf 118761551593620) (lf 9298240007368016167116))) (node (node (node (lf 9961593105864873607174) (lf 2072795) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831894059) (lf 1089553) (lf 58827831894059) (lf 58827831894059)) (lf 141300197695649) (lf 123709890977949)) (node (node (lf 118209782161559) (lf 141304359002353) (lf 118209782161559) (lf 118209782161559)) (node (lf 91880723694654925561987088) (lf 15704580202) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 99135754527527676485877768) (lf 123709890961617)) (node (node (lf 14832345243) (lf 3490073) (lf 14832345243) (lf 14832345243)) (node (lf 66524816023577) (lf 116559507521576) (lf 66524816023577) (lf 66524816023577)) (lf 100949364644900102929465414) (lf 128108474212521)) (node (node (lf 55528894308389) (lf 3440975) (lf 55528894308389) (lf 55528894308389)) (node (lf 139101174472885) (lf 125357748158536) (lf 139101174472885) (lf 139101174472885)) (lf 999917878962077846) (lf 16175194287)))) (node (node (node (node (lf 1089541) (lf 111225898279995991998988336) (lf 1089541) (lf 1089541)) (node (lf 10846928735012479320070) (lf 3457381) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 69823350956063) (lf 136353804124246) (lf 69823350956063) (lf 69823350956063)) (lf 66526963769369)) (node (node (lf 1204243) (lf 17249050813) (lf 1204243) (lf 1204243)) (node (lf 4094042157) (lf 1785861) (lf 4094042157) (lf 4094042157)) (lf 55531042021443) (lf 53332690001999)) (node (node (lf 119307280507029) (lf 9482770506747171700928) (lf 119307280507029) (lf 119307280507029)) (node (lf 1387139475112755220) (lf 12886089792) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 8560262138234951729288) (lf 130307766132933)) (node (node (lf 14966595743) (lf 3506473) (lf 14966595743) (lf 14966595743)) (node (lf 136902151184553) (lf 131953475846196) (lf 136902151184553) (lf 136902151184553)) (lf 101553310987325458780586000) (lf 68726792478821))) (node (node (node (lf 1630343) (lf 9445818464107210014896) (lf 1630343) (lf 1630343)) (node (lf 89462576903014139050622984) (lf 3375481) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 9371810785588751548590) (lf 128658162139236) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 119311307448473)) (node (node (lf 46732801187861) (lf 17114718431) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719403) (lf 1187847) (lf 3288719403) (lf 3288719403)) (lf 125908377215173) (lf 140202699612375)) (node (node (lf 7969822190145161560200) (lf 3547567) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105015777091751) (lf 16107315312) (lf 105015777091751) (lf 105015777091751)) (lf 5167996997) (lf 130857454583974)) (node (node (lf 87045020344130017658339344) (lf 3211577) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 855787295844155546) (lf 139650191573046) (lf 855787295844155546) (lf 855787295844155546)) (lf 51132995510293) (lf 132507057873101))) (node (node (node (lf 1286277) (lf 141303956185305) (lf 1286277) (lf 1286277)) (node (lf 128104984289445) (lf 3359103) (lf 128104984289445) (lf 128104984289445)) (lf 141300197744829) (lf 1810525)) (node (node (lf 7822230220957683957892) (lf 70926889590897) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226791) (lf 13422878792) (lf 12819226791) (lf 12819226791)) (lf 13893165251) (lf 106390194929471084095537184)) (node (node (lf 1946378261) (lf 3391763) (lf 1946378261) (lf 1946378261)) (node (lf 66524816023607) (lf 123155503644696) (lf 66524816023607) (lf 66524816023607)) (lf 14832738501) (lf 15638241449)) (node (node (lf 2885984291) (lf 3342661) (lf 2885984291) (lf 2885984291)) (node (lf 68723570810909) (lf 14631305280) (lf 68723570810909) (lf 68723570810909)) (lf 5973401623) (lf 9298240007367613317292))) (node (node (node (lf 1302663) (lf 2089147) (lf 1302663) (lf 1302663)) (node (lf 96218878664867) (lf 11274616837) (lf 96218878664867) (lf 96218878664867)) (lf 9445602264933595480224) (lf 139103053766861)) (node (node (lf 118209782210711) (lf 141304358969569) (lf 118209782210711) (lf 118209782210711)) (node (lf 106114751783081) (lf 16644104312) (lf 106114751783081) (lf 106114751783081)) (lf 128106595147973) (lf 141302345441489)) (node (node (lf 12684861589) (lf 3244315) (lf 12684861589) (lf 12684861589)) (node (lf 101717107974313) (lf 125355600674856) (lf 101717107974313) (lf 101717107974313)) (lf 16040730831) (lf 136904835670185)) (node (node (lf 95119098552483) (lf 3473749) (lf 95119098552483) (lf 95119098552483)) (node (lf 139100905971869) (lf 138551887888456) (lf 139100905971869) (lf 139100905971869)) (lf 48934106603593) (lf 16040943823))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x27ec18f85c515062a5c6cac3951a6d361e2fd8d950bf6347c2fa8aa309b6361a6cbc9e71b27295450d4d8f8fa201aa6bcc84d10a22acc4808aba9aeb292419dca1512ed05165438a9b058e038c6ba833b1b1e05142078d791575363e2fd8a8706ba2a6c6c788511576364c6caca970c26185c5518a930d6a362a6c9cd77156617ec01280211a3e219c55187430c3a2a4c3bc877f155e29fc478824505ea357e4ce8d5f08ad36463bc88669b1f2a1c54d884d10a22acc6c4cd89157536365518cdf8c3a184c66f4d8b89b617da6c4c8ff1546184c54b8d71194d0cee19d8a869b0f18745494cb1843a32c26c2c939148525ee526897a9b07290c6c0ca45139d35fe34e85f29afb1dfc67e4d778c32187c54b8d1f154535d6543835d058e008c010811b01c635dc55b8d7512e624e44e78d7b1afa114c2078d789afb238c4748ab31a3a2a8a6bdc3c71af321fc5454d7790e635d64288aba9ae718b42f94d718d7e2a7a6b7c42d19e935b6012802110d21d0c1228d6b9a8629fa6b4ccd909f1359e1fb837d08f9359618584809ac7091453f4d59804e00940118021197a0e0c6ac4d5d9aba2a8a6b0c99d08a2357e49d89d09abb23fc67a4d5b804e008c2e24d5990d621a431c8743152e17144fd89371332355e1228d55845629fa6a9c4c100d50b1e1638d4919e935461c183489a9f0f1c4494d4d936609146a5c93b1339352643e8a9e9a8f12d42e84d458faa01aa6a1c7691a830e7c434497d8cc6171a0a2c18f00aa0004535841508360514075897d149e25aa69fc385069934f627085f89a672904692ca5514a532ee1d681af14ea00940108447037a32ec551823f1a4a34cc4cc8a83126e26bc6724d238c5a332e48c8866858f2a6c6918ab3058e0434085818f01c601540008a6b1996333269dc62710d934e61c68d349a6718b465e8383069208cc6994d378c4e21aa69ac22b069534ce2218d2f8d6e17ca665c1af14ea009c01280230042214455d8ccb14fe349455181bd151e24046978a83063e26bc4da8937127a266450082450b8a1d0c54b8d318c4e219a697c3951a5e1d0c4344d258c5a23fc35a870b0bee1c1c2bd84db0ab6219c3b085b69997009c01280230ed2332c541831f136a24f450085c5152e189c68f886d15460e7c6924d2f804e00940118021048a266449b89fb1436171438c8a97154e34b63138d2b8eb621b2694c39510d1349e318886699970e6467e88690c5a24046654d25837a2a3a68ec62d1a39348e0c78055000229ac4268ccc9a430df41a44d1f8c46347635a85f29a37241424044498892267268cc6c10bf1345e18584829a2b188c2f94ce790962aca163c0e3058e339c0748a8714fe08744258ab3071a0d2a4dbc93f136d344e1cf830b04d90fe61fc806a9a2329544d7831e9a1f0dfc1a54d0d927a2802685c90d10d534262e28d07943e28dc4ff4d05863e2804681ca15136934064f38cff94aa27ea67ec39910d933ee64489b299ef1aac54f4a3f947e33ce5308a5e889328dc52342c78216038c16384490e86339c0748a8710962acc10e8cf7197a2a0c67989ad1282270467e8a8f078633ea67eccbd15060e241a6840d10d20ecc48683cd156d33ee1d9840d069d264e539800314d601dc10f8955147a264a67cc38910d133b666b886888930b1c10e810b031e038c012802119ce03a45438ced156611241248999126e26bc6794cf795160d3c21b8cf5909e2aea679ccbd125b33945414449843a2a1c22482c1197a2a0c02a80250046000c0008a6b063e087c4d68991128224b44e0897d028a33841d94cf192822702675cceb069d33be53a8a6d07120d342158429011533b64258ce699d729d453684350866022a674c7f30e7d339e0c78055000229ac19d8ccc99cb0094011831e99c70e244354449881a11241a68389151d338617381af0782112c1e68a8f156e0e24486848299bf2a5c5498cdd89b6330266dc4bf0a453366668899e99af0e5466ac31f1505334e3ad886699a324f44f64ccf8c7a219a666c0eb12d624b44be814699972a3c0de8aa299930e54663c91710d1331626d873c93c728f44f142c7831e015400082c7028d330e1be8cae998318942fa4cbf8fe62112659c027004232ca657c3f709050b1e163897d125a26446574cbd87060d2a65dc1bd05ea2a8c5578cb98c5a32de3b08cb5922a219a657c33b195d32ce27a856b09f132c626d87670e7932be0018a6b043d32b61e6831a9957129438c4ca991fe191c4354ca78c4e17ca652c2bf04f5328e4f88a4d13b5328639587290ac21f340354c9f8e561ca42b084c2992716246494c9d900a16240454c9b8f2e1e2a64cc2250ed21cf264bc79f0f1132565288a2594c22892649c2e3011532461eb88d11121323e50d8a55148132365af80bd173131ce6398008991702c42e14c899276287a643c72d0e4e1dd4109467f8cfe01aa642c1eb03d1254e4a98c8380ae251e49689469903249c0044c7f8012015c4938a4d128926e653089b898fb1ea463dc3d7112131e626d85f098ef12945fa4c758a62124a639c0771256293c4a94c7192a601da637c141016202ba636c93914ad31ae07b85f498d3136c633c22b0e793196100833098c703542eb4c6186d62ea262fc35906be2e3a62ecc5d18be300c3038c0698bf18443008c1698bb303c60f85fd1871) (ReplayFast.packedGroup 6 0x13343a187671526167427a86e31b5a27a22efca7514da0d741b48373150e2a0c53f8d51197a089c2fa85f30b0e06ac04540019536043400085df0c622a4c3138a970c5a2a8c52f8a8f004e008c4f285c713f6280449b893d136a33b44f38d9e8bbf000454d810d01c6177c4ca8a8e94d726d449e8a010b8926564ca893b136636622efc0e3021a2a6c00085df152e25bc5498a5f1546219c3a18d5b004e00844fd893713ce13d42668cf70bed297e0138023004206f408d8971126e27ec2e389e58cc62adc43b8a9e8bbf008c01085f5132a24ec4ba811b037a2a8c68f85df1575265643387430bea13340138021133a27ac27a8a931962358a2efc4cd10ce1d0c4358027004a008c010896f152613d44f38937135e214418f85df150d25be3b3886680032a6c08680e3004e008c01088c912de000431686270c62218c5518a9715262794547890d122e2adc4ca8aae93cb10340138023004206f408d8971126e27ec2e38663156e23d455d841b06922a1a000c96f081a232454d810d01c6009c0128023004200045478919121a245c5518ab7155e279454b86630b8e27ec4fe8a01126e24e449e89711332295c4da811b1126223c0d783c10f522a9c52f886d08f21d0c3ba82e7049229fa52fc0250046335a4f2ca7514da329c2fa8587153e1b040458d79150e08cc6774001953604340718027004600840008abb11fe23d45518ab7037a046c4b8893713f635c4653897d152d25be4648a9b021a038c0138023004225bc5478919121a240448b8aa3156e2aec55789e50c4e18c454b8a93132b198c2ce85c713f624dc4f38a0d09e2265436e49e5804e008c0108a6b152616744f28a970cc6171c4fd893713ce283427886dd099a1a742fb49e58b3a009c0108ca70bea1a7426684f113ca250452f88b30fc62aac4408a9e94d7009c012802319ba2a5c33185c713fa280449c893d14ae26d444787a9154e1dcc66b886c92df232454d810d01c6009c011802112de18b4313863115462a5c54981bd023625c44b98975126e24e449d89fb141e27ac2e38663156e2424557859d0dc613c44cac69d099a17e24b7c8c9021a009c011802100022aec47f88f511fa2a8c55b8aaf037a046c4b98975127224ec4e789eb08ae114c17a83d714fe2a0c67e8d7d0e862a4c2ce84f880032a6c08680e3004a00840008a9712de2a4c4ca8aa3122a2abc6ad89fb126e26644288a871a7229fc17a8755049126564648027004600840de811b12e225cc49b893913f6283c2e38663156e242455785f30b3a1a74371496f804a008c6ad8a01127a26d4428831f150e2a0c3b38933870621b2001c4db0be9000654d810d01c629d453680230042000c0008a6b194e17d4266858709b62a4c66f811b031606f455186b701160af44288a8701d634e4697896f14fe33ac4998a8b132a087c65d4cdf804e0094011802112e225d449b893b135e27ac27a88510e860c7c543886d0bbf0e0c541410d8bbe0432539c7cb00d526864d08a4a821b043455980e3153635dc4248aba9343091419cc93f1341043e3de8840821b2a6c2fd80e3021e2a3c5398ce3150e038c539810d067129ce48c8d8c821f2a6c087810d0bf6038c539800114d6371c5438cdf1b122a8c6c38abb19ce10340c9841d01d625b4498834f12aa01dc2b38d2f94ea29b41198d2e99cf17ec67388db1b522aba673c5fb10d60e3453f85fb10ce009401087430ec22abc17a845719ce09224cdca45133536262fd861d199a2a4a66fcdc7150e2a6c087810d01c600045358dcd032603ac4b6893112aa36242fd8a7514da29cc535841d082a01dc545856719d6337c1198aa31a5f34bc0454dcd919200940118dcd15060c7c4d78d3919be24dc53f8aa3139a245422b82f5155d373e0d582df088537362fd8dcb997a0e0c43687350be9371e54d80e310a2361c55d4d819b92224a673cd8113350b1e6848caa80ab01541638ce69b1f009c01287189af712fc39347cf8f9e363a1d8c42d1a410b1e16380550bbe03a454380e31af610346a88a831b8e2a3c1c48dbf069a2a2c1d88db306da35526e4cc6d1361371e1b48db307620f5c6e0ca8b10f22ada6bdc05501d22a1c16385df01c635ec1a88dc11576371c6e28a8f085a3544541836d10d21da453f4dc79af624045478dc586d20dcc5418a7f045632f26d5c6631b56356a6e1cc6d13f9370642780549af70084011811b12ea24ec4ce89731272273c6bd8d57150625c449b89af004a0c7a6dfc423069136f6115873a9aaf00940108cbd0706087443487431aad356665e821d1ab135ee6bd8dbb951e240467a4d7b9192114c4278abb11ea35ec55b4ccd804e0094010886b10ce0e341c487430ef21dcc53f8a8f155e2a9c17a8249028b1c646c9899880ab063c02a800114d6051419b8ccc9b7316244224db789b61ce26dac22b1a1d36ce01280230042046c1918da312e136c616f808a9b5f27f43728dad9272283a6d5ca01112624f452d4da98ec2219a6d3c38310d536866d189cc828b2a6c54381451b422a3a6b1c02500421d0c3bf8d629b4b0e544354d99804a008c6cc4da394aa26ba6d0c2c71af20ce2676c025004633b26cfc02700421d0c6cec76109f216745574d9b8d5617ca6ccccd710d50ce60718027004a008c0108339109a21445598abb1b0e046c4b88937135e)) (q (ReplayFast.packedGroup 6 0x2cac38783f1167e385e4278b4b0ec223da70ac09d013624243b0884687e31c4458784a5164e3844595871303ee2c4c52981eb07e2383e4298b1687e318e4599864100f22b0c1c18331065a033c1e081031aa20fc45a388e511210fc603d807907e20fdc43984429c1b202443e8d388e2307ac59d809b012e1c445a1876904d209bc115839907462c5c5898b0b1c1a2cfc3cb8e0f1c22384e4298b2a9c2318c43138b23094a2c9a707ca1b13f617ec38a8747164618f46fc8b269c1b1c3c6f0c8f71a9b21445a54711943607ac59d809b012e1c446a68de09c1324445a34df38f2e1d1438a4d4d8e861d9438a8797167d1c4650d81eb167617ec04d8097092a1c443898d4d1be62cfc4268b17045609a4132876b06a20e141bf838b1646217458f8b131bae12645218a4903e22c9c49c893d141e28cc4bb8e091b75382e0db80b90229382658585fb157e29d4046805914f2188c599859d037a208c40c86e50dc60bb43f2865f0bb202c406c8115013e0654639499180122644495ca4f1255381e26d851c9c0b06f422c495392a601da6f9c1eb0136025c3b28de19bc209a247bc09d0136017402d87f311ee1f744204d4d8e1e026c4648e05167e1d946f98d4c9c0b237c4698b471c0721cc5a54e01836a106422b4dff873209ba6fec67b165d37ee05c831c9bf302f42e24df78786114a6fac36b07860c6a6f9cdab11ef027404d88f7197d37c659187971bad37be35f8b2e9bdb251402b4deb9b562d0a6f4c1f71955379e4498de594ae24e44d8831c9bc7109c23f4de18456377e4268b169bbb10b46edc22b1ae1376605e85c29baf1d2c6eac4a50e29374e1eb831c9ba3212c5a14dcd8e8e371e05e8dc59a121c52640c929190137063558b2e9b77212c5954db38f2a1e646d7c847167d36ae4248b4a9b3f10b42404d9d817a0c726cccd070b81363e0fb8d871b1b33ec38b4d8991b610544594d87817a07dc1b6831e93e329344f84405891e154c2644403880a01942014d7f870a0fee115826c87f30fec1fc4d798aba15643934d778fee08bc39d4d71870a0d1a659c4e3196535be0a5865c9adb157c2614d6b89c2358c39c85f90fee1fd407f808a9ac7006c27087390e7a1fdc11a4d5d986618b460c4d5b9ab62fd43168bf09ab718c43218c169ab3157c2644cf799ee35645ba874917ed35663aa874716fd355e3fb88449aab026404e8b2b166618b43854d4d80b6017404e87dd108d3526600874f188d33de67b8c409a732cfc46c8b4a9a5f1d0c016802f152a1d3c3958aa89a3f0db4021811a9a2f308c3138c1299ef2fec3a78b828cff1a0433f4cf591ca236462b887318b133be2c28579108933b6322870a99d70fdc1974ce789b21ce2670c7f30e71337e6a6831e99af18a42fa4cd58d661c0a666c7630e7532ee42382d7107927ae51b89ea99671fd439c4aa38f2a1c9a54bc23106952a4e2668740940b21744f6ccff1481279610e824293830e6c43449af843a0d2a4ceca1f127626cc18f4993948a28124bec39b10d5256e17a8248800300046a48aba926b24dc4fd85c4800300044248ab284a30e4468b410d804e008c4be410b87ca0cb202ac077126a256a000c00101d22a1c08680e300aa042c1288dc5151e264c541836d1ad5264e071800101d22a1c02a8dc5151e35bc6a845df879a0ed2128c351004a008c46482510bbe2a0c1b48a8f1232243448089171b7e2a8c55b8abb155e2a2c35083cd1b560c8454b89af0c7a24dc5498a0d1283167437145df997a36ec1b98d5484a30d44436876914fe0dcc6dd40558042008c08680e3000203a4543805501ce09444c985df151e267408d89e515060e246df8a8b10d21d0c012802300420c7c4d689af128224dc4e089991ada350c10e8a7f069a09242068ce10769279600080e9150e038c08680e704a2264c2ef8a8f1ade34824cec025004625c44ba8937127626bc4ce8d5719a9177e01280230bbe06f45518639152e35645418d051ab5177e0118021023625d449d899d1aae2a0c6d985df078637024c9ca87132627940de8aa3035e369c5418027004a008c010886b10ce33341c68743152629fc65982491332267c49b893d135e27ec4f6832309f20f5c2c78ab70e1a197c34285c7152d32ce3a180250046112c17a8323155e26cc3b6893b154e287c6c74993950e264c4f2cce3151d264e0108023023625d449d89eb133a2a1c012886b10ce33341c68743152629fc659824504920ba44c9425184a235722efc3d71b650946543825110c6177c6dd80210046046c4b98939139e0d24464840d08a6213c55d88f5086e2adc1e38a8a84a309442efc1bd1b7509466dd80210046046c4ba893b133a25cc49c89cf11922a1c1288a831b660f5c55b88f519e9094601280211aa232f41c1840d043a21b4229874307820914196825114fd000654d810d01c6000408585df06a221a43a18a5f0c622a4c3138a970c5a2a8c0138023004227942e389fb126e279c6ce4cb19b2e13e252fc35110d5177e2ef862d0c4e18c45518a971526297c6588a8e94bf23240138023121a245c52f4cb186ba0dcc5438d3914fd297e55b8aaf0cc616746d785c6932b27ec52a8a0c8bbf232401380230bbe2a3c48c890d122e2a8c55b8aaf132a2a5c33185c713f624dc5068d7f0dbd26561a880270042329c2fa869d10da) (ReplayFast.packedGroup 6 0x23ee04d809911f6367a731c8eb0b3a186c36e4e5f8162397a099c1331425398607b8cd69cbf12542eb4e5d83ee1c5a72dc6351615396631a897c9caf027404d89091b5b1d84422469380ba01646d686570d25395604e80971ca7136c3b386310a413946318886c9c9f184c726c1bd0dbd392e05e831e9c93183c6e0c59d0db936b66e08dac937729144dd4e4783ee0c6c67d8caa9c8b026404b8e4381ee0e1c09e4e4181ee2c2a49ec09b013201ec03c893d088a11fa661c05914f203dc07e80da927b026c04c8cc28267387c49e8a38824f04cc09380ae9b5b01f403c805d00b2195c34c88730da5290e6d68a429c7f010c0fb895a9c7b07dc38c4e3b85ea091a70bc6cb10fa1b426d7c0b1017a0cbc5894c6d85ea206a50fc8e5111d286e3578708927712942e0419383262cec2fd8c6d0c7a190c5938b331c2e286c3bc8b3f0f2e1c5c50f893b13fe38ec70c4a1b9c2e2cec70c8daf119223d45a3879f143536be70c8e1718da18f459386431666064c59d85fb1b5e1c5c50f893b13fe38ee2e1866310e62d1a71cc09b012e383270bc7430e1e026c04b88531c2e2c5c59f8749161e38361c683fa98db2c8c59d85fb032638e45938c6d1c5e2cfc70c8b3b0f2e18e47068873143538365998e0d165d38e625285c513fe24ec50f871b19561e7c3cb8743168e2cfc4848dae9c6f36ec5a14e35927227f42e14e33873221a2636c7471c5e2cfa50dc19318da2ccc5a387171436287449b89391462295c4478663164e2cbc31e862716462cac59d8e2f167e167440c87e31c6321f45a54e2f8e1e385a716c2310e8138ae118873c9c5306f44a04e2790922d0a712c977168d27565978877168d24fe49f89d49c4723d470cc84f169538465a58de190fa2cba636c5fb0c8618e45918b27094a342438d48f7837a010c1b9811a87e31674472882283270fc45a181eb1676026c04b88f703262c7c6368b1303ee2c3c1cf876904dd31b61ca84cf165618b43138e1116660cb459383c107ee2d1c3cf86630e2a225c4a2cc6d1439133e04d809910a6213c58b8b4b085a2404240419391ee0fc45a18193126e28c44f389cd12e207ac59d8de1167e1e5c70c8945161e07dc17a84cf16262c8c32186310c922ccc5958b0b11e206f4429837308b22c5c1e08dc787060cb24a2c5fb0136025c137894507320e8c58b8b131616214c59586271c22371c5934e198f2e1d9c59184cf0ed22c3a2f2c59d1031133e0fa81ef05ea17ec70f8b330c5a18e43238b2b164e2c2c252804309ea13e426785e50b3238641b981169c3f23c42ce88229bc30fc45a18193126e25c40f5870f0bf6385c595862d0c6218d45998b23161606f46f0877b10ca2c3c0fb804306e62c4c70e811a9bc30fc45a1870f1c2e2cac31a8b0b0c5a2ccc0de86311646064c49b897103d617ec6f08b17128a2c3c0fb804306e62c4c08d83831c39251604d8097071a09ba47bc3f1168607ac387809b012e1d0c4a28b3f1c2e2cac3188b230e9e2c3c13788f7071a38565a58df190a22c5a4a2c7430136025c3a48747161e2c8c1378631071a383c59543f1832624dc52081eb0e1e17ec1f88b1f12ee2d1c471884912da25145a549779092380a4a2c85d0e861d144a2496d909a2c5c1a88375161e026c04b822b04c90fc60f5809b0132212c59583f1161e07dc3a68b13109221345a58b17085a0ec41be848101ee2324585837910b90fc604d8097109a2c5c115838504c9064e1f88b431096064a4b0c4a30e29133e24c84cf09e91c46471892883271c4458783f1168607dc5898b2b1be2064c1c08dde83272cac6f883f116861c4458781f714a6286c0f58b3b03262c9c4aa8b470f3e375c591862b1666198c470888e92ab21dc597419396162cac5878b430e9a2c4c2fd85bd0c4a188c5918b331c2a290c5248939127a273c50789770326377a498c65f092a1762494c79f1121064e021835116262afc53a808d066e0df458f81bd11de046c08c80b101420ccc1e0845308b2064c17480eb12d225b4494893112c22554061807702da16443724e1586a22174477884d163e0df458b4df18e222c3c1f88b4303ee2c4c5298a1b03d62cec6f88b470f3e38543118b3311c222441e0832c9c2b2c9c1968dd707822c8c44b862b0cc62cca6f8c3f1168627ec2fd8df1161618cc3148b23164e129470a8e1b8162171270ac099012e04d407b8dde9be31c4458783f116861d340fb8b13143627ec0f585fb167637c43118b33065a38741e083f71c2a2c7a6f8c74d03ee2c4c0f585fb164e0cb41e083f7163e387470a8e1b16662cfc3158df08f431e8425387149c371d342fd809d01323854599890f0c562c8c25285c70cbe37043844e1586f206f4477885d1486292449c893d139e25dc22c823d02350fc63888b0f03ee2c4c50d89fb03d60fc470d85fb1c3e2c9c31e8b230e9e3852710c761121221a270acb3b0e2a1e543cf8797168e385459f4e1f8b8a387605883309c372cec431886507062c5c6d787150e9e2c8c3188e129b5f027404d87950f2e36ba4a2c8f7167d249e4738b3e87e31c4458781f7162607bc0fa89fb03d617ec55f8a75011a016453c8e1116560fc4591863d0c8619245938b331616129c24f8e190b86199402b89451252249c004809f01b60cc41c18e0e9c332afc53a808d016a02ec63f43f19c22))) (q (q (ReplayFast.packedGroup 6 0x29144d84a2794aa289a3e0c7bf0f8201aa4a8c95100ed3cc60d786e4895b13dc27c848709593cbe33483df11253cb605c83df0639253602b8a0912993cae3cc88909e531c044234a35946a28dc5084f119e222062495c92b00110bde17b894780ae251c4d449dd947a2772793c0b106393c96055817301bd3c8e4298bac9e431e646054f1f841e042a78ec19902e2075278dc77510d13c663bf886e9e2f13742f84f15923616cc4224f1390363c464488f0f9a4a28c2539c4bd0e4d1f663e68a728faf1f5c03487d89e1b08ac1a34f0b8e9231b2784c42107693c1678288511e0f214c6114f05975e3c0e4278bbe9e032e9c4298bc69dff212c4268bae9dfb08c41a74441834e06ac653443f8882021421f4efb85ea10542284ef9822e04540de8b7d00862fd277bc4e50af616244204ef5886a324a779c68f0d1a01aa345c6890d1601aa778c06700d21002777c1ab08853bb647e88669dd717f42e04ee986620cb40bf80da9dcf10ac07983489dcb21f44428bd69dc730c443f8bc89dc32f3c1e38be4993f327c017872a9dbf15742da4edd91d23a3a76dc77b1c653b66101872893f729544fd85c09a03170468084f49daf1c546cb84f49b6300f46d84ed5805600bc2eb4ed387862f7a768c6311b213b3e575808a9d9b189c2ea4ecb834e17e24a8ca4d12a13b260fb871519f60c6a763c48f0a6d3b16616863d17e53b0e015802f0bb123ee47d8b169a0f170468387189d8334042e04ebf879a3af652b88969d771e7c4474eb985ea208a087c09d01361fb40874cdb8c7a336a75bc7a9094a3ad64478e819b8617024feca4513f938c640c8e81146135564728747111e251438b4973965e21f44b94a1d948a28724b9ce190d272cbc43b8692927329144b946939b562d0c5978693168e24e44648d55119e38c2759cb171d5f3abc5974eb1920221aa757c8511c6139d648b8da892732cbc49c8df11c61330e48b8da492732cac6d58b43165e1a4c32f89390daa19c43168d55164e17cc733891919862c2c58f8b4700b6016473a8b1307060cbc44284069ceb0f5c05e83691bca3a3a49ccb47165636ac5a18b2f0d26016402e865f16661a6c3138ca70be203f473a89391c61294e3b6886c92732d1c3138e6716162ccc58f81bd114e2c7c03d807914f22b0c270801d0462221458d84431a9e0f1c20a834714a60d4452a89389ceb189c7338b0b099a0e24435886d122e39d459f8e551d5e18745914eaf9caa1d6c3b48b23166e2c3c2ce87a90086223c27b8a5713d329144f44ead8c4a31e2755cb330ce22c9a754c09d01361e5442188470fda1d6459d879f166d3a9e4408b2e9b572cbc43e8daa9d4b006427081010bf13a8e25285c69d4307dc18f4e9f9d1627426e0c6051b813a7604e809b0f2a1e7c42087ed16753a663108e989d37089439d4e999a66217274bc75b0e753a56310885c9d27212c4278b4311fe2d2a66dc77319b53a3e1eb889299b7027404b8cda9d1728dc51a4e8392161c2a4f6c9ed0b8123e647c870a9cfb1db44234d03841e1d7c3954a019402340c18e4e7b892a1702657c09b01320e546574e2f8eb21c9a707c7f31b3f10b44634a43837a23bc36f8a4310b9284e50a8a12997f1e644474939939a114a49bc7970e2d249e64a878a8da712e4393873109251b2e4268b428d27197c03c8ac30d3a1a4c6cf8b2b0da6249c65f8b3f1c5e2d0c7078b1f1d062c5c49c83831d222c2c36586e9117a2ccc6a886091d1e040c50680cf126e0cbc5298e8a8d973a0c58b89391c5e2d0c36986931b3e01f403c8da70c7221f436549398da62c4c49c887f163524e673e8b471c1e2c7c1eb8e83162e38bc5a18693197e2cfc4938d9f16561a7432f8d4f14a6295c49b8939141a26c473d8099012e3a5436e86df0b3a06f45918b0b0c7a3a4a74ac099012e17ec304860516162c8c749c38f10da04fc3bf80b1161e0d9c18e4e918132025c1cd86411bdd3a3e04c80970dba1b7c2ce81bd16462c2c31e839b1bdd383e6cf8b2b0da638bc5a18e891c1d3a363ca87289d170f044938e7d168e197c4494e899202026c04c842d07121202743cd7f161d3a161e688929c5f367c6dd4cbf8da6367c5958cbf11fa374265fc6d31b3e2cac4258b43197e1db459b887b1c5d32fe04e809b197d3a0e6cf8e129d0324dc529888e924f39f45a38693124e2d0c4708e7b9cf62cca493c8c91cfa2d1c6cf8b2b0d26249c4358639166623a473fc4cf163d249e73e8b471b3e2cac34989270c722ccc4748b1f0712383a73ecd9f0d2601f403c867b0d0a1b2a493c8c910ce367c5958853162e0e243b08927163d39ee3388b2e8da7367c349807d00f21b4433886d29cf301e4561811d0152040273bc89303ee29744db831a9ceb1d0c4368917073e2cfc58787551cd739545914def81aa04fa6cfcdef1b3e2d1c5a586930d3a197c424885116862c5c3138e551646399c5858e6b0dd2369c435886716260d441c4838d0e861d843ad8b1f161e2cfc59b88d105ea010c63e81f714ba0ce41244e6b968e2d2c59988cf0c3a39ac3b0886710da245c1c18b1f162606f4739c3d71ce31b7c737c8931cdb34945064e6b96962d1c59988cf167e167436e8a0d126e294c44787a9166e1d6c4338e6990da0e244914e678132025c07b8e65871e04f26cfc69300fa01e433d86850d9d) (ReplayFast.packedGroup 6 0x16743f18818a003364c6d187191cbe0c7a7ffc6291ffb03dc2f94ffb81623fe61e1831c9fef163c4214ff583d637d27f9c0f701b13fc62cb86dc9fdf12547f6c72b0e4e0adc1094feb8fc630aa7f4cd790b693f9e17a84509fcb03dc1a44fe387923f860f9831a9fbf092412381dd043d3f7617a8ac098e706246394fdb97b20e245d54fd9989216745fc4fd7892a07ac3954fd5846a3f4e00d81e3193d3f467e88c070bfe2fd27e8c5fd0c0a2fba7e7c2f506ce1142438c3a110e13f360a380c112ca25fa7e5c58909c93f263ad87389f8f0bd470f4fc58972124a7e1c57b0b693f0617588209f7f251c17d4fbd8ec221a27ddc86b07120e3c5aa4fb98c823ede1c7886a9f6b038c1a44fb38c823ea27d8c96512913ebe43a8c4e9f5b167427b4fab812a02443714ecf965e3b3a7d4c3a110d53e9e4278b949f4b304c7d1c84f18053e864278c149f3f311c7cec84f18313e6e1c788689f3321cc6104f978ffa306a7cac3c315a53e4e6188c250d4230527c8c5d7091a17d27c7c6c50d8e00527c6c57d0b0e14827c5c40f078e11427c4c59b0b2a254a7c3c50d0a2221027c2c0d707ea0cba7c1cbb70f3e2ed27c0c849109a2efa7bfc379008609227becc470e9a2e227bdc19f03a93de616e82e103d13dde11787409eeb1d8c39c4f738b0e160c2494f71807e00ec2fa4f6f90a22d427b6c1bd0dc13dae20a842117513da67b28f67989e1e7c6234f658e2a311a7b1c79f0e293d864288ba69ebf1c544ec4f4d9e9a31243cf8c409ebb167402184f68d931b242c586cf03521cc42fa4f5b810a1b42366c02d00560cc2364c6cd010e1b227acc08300fe1b427abc1a902053d567aa8f570c3618845af4f5797ea187c5ab4f5598722d9c30e8bfc9ea712c428d4f518e921d4c621404d812e01327a7cf4f16de0d745a64f4f86e60d6c5a84f4d8f321ea461f4f4b976a2bbc5c54f49960e2f227a1c5d70302174263ec0fd06912c1e44883cd172d2b9e00b8ae696073a1444787a91735141e39d87410a0e1e0257fc3cd0f522bbc6e4889095f7019c0ab4af7807e00f43a04ab983ca2ae2579cb4f071e2e2a577c1f719592bae5da838f16c12b9e0678ae386620cbc15a821495bf13142e84adb8c7a2b5e3b3886c95a70d9c567c1f706352b2e207835b08a12b1e31e8ac38ee621b2560c1bd06e6116255cc2ab042529e64738c7c803b2ac400e4a71953a2b02536ca9914d929865488a6094ab2a2452a4a4f9572293a526caa5149928f655a8a3c945f2af45174a15955a2852504ca95141127de54289f693e729f44f949d9955227624ebca8113ad272e54689ca938f2a844e3408b94f2022a4e1ca791385268e53b89a2807300a401c498f803e263a168c2d11e850136014804c809300a4024404b8052012a022c08f00620112045ca710115005600a808a8027004c04540118022022a00ecafb00392b06573801c94db2b8c00e4a6195b6007252acad30039293e581801c949b2bbc00e4a3d95fe0072517cb070039285657b801c94132b7c00e49f7959e00724f9cac700392766579801c93af2b2c00e49cb95ae00724e3caeb0039270e561801c93472b0400e40818102007203fc07f003900fe01f801c807b00f400e4039807200724c7ca6d0039020e041801c807700ec00e40579396015a03bca0900ed261e5048986929728bc4a5492f945e24ba004ca3d0011262e51e898a92cb28f44b24989949e27ca4b1ca4f12c525e652689a292d329344c7495f949a25a20f0ca5503c1029e52a80a692bb29544e1494f94c2253a4acc9d7138d255e4eb897889172854245457793ee15da245c9d9091507864c481e0814f257c053494f92ba029a03bc95900ed252e4ab807680af253c02b49499292015a497c94b00ad002649780089c8f1d3c7234d558f5235526b5c0151ad5358e00a8d629def00fc77b4ea5802a3a9249ec3f71279382e1b48e0a9deb00fc77a4ee7870e3b9a64ec03f19390bee04982fa85f3024c17c41bf812206fa0e0c0910381030601180c08187008c06141fd804a07f20fdc02503f503ae01980ea843f00d410f44d3806e134a255c027095512a601384a88b3f02542cf45a1812a1682022c02100893d1e3b98e509e87026c7a14f1f87223c7a657c90d195d3b7e04e8ede9ccf18d4733410f8eb2043a6b6c02f1ad938e63b48e389ab300bc6ac4cf591d633d2272c03f09c9131e01784c6809b00e402645bb813a16ea2dac09d0b6916e604e85b88b6f02742db40d98056036206ec02b01b9036e01580da81bf00ac06f430f81360c3a186c09b06190c4e04d8312862b026c18a41d38132074a024c0390091076604c81d8809700e40254ca5852e32920eac09903a9324e01f8c92820300ec08041038076040a082c03b020908d601e8234820f00ec08344c3805e130a070c02b01c10c4604d8310843700b410d41d78132075a264c02f0991131601784c4899700bc2654219805a086210ac02d0429085e0168216842700b41094f1d81323c72792c02b1e493b1e2a98ec69dc73b947714405805e10127a2c77510d93d0e15483109e8306f41b48452881701a42054f3f89c61d0279ec7090e0607443274f3b8b1615f44224f39907e15fc4234a37891a1cf2514ca371451093e127851c9e6f0874266873c9e6b08341374f33873e3c6a522c31b1363)) (q (ReplayFast.packedGroup 6 0x1ce48ddc73d0fee08d28dcc851157946de07a81d68db707dc36d831ea36b0184014802d236709ac13782d30621280650085c6a36318d48d7c3a310d546b64648743001e00340058919122a2a4400e87a918f6295c3b491aba2e6275a836c02b005241b28d4c70910be1c12835d06b063d465e3b6919715512b2e17a8acaa34f12946e251a5827e04ec0cd81d6a34700bc01480630a3e42e429151a1837a37644ca86dea33f0f5c3728e6d113146762528d06a3371ea400e51998efe21b28cbc00f001a002c3bd877913ae391c54a51959462349444c5193894e127c63f5191909e2af28c7c6230ba946360fc87168f8f1f1c3e2806aa3170e6c8c4c0d5065d1f7603380650fb9461e3bc8522a30b0ff41ff806aa307180c6fc51818c0602f48bfca010b8945f62d98520a2f7180c6ec51798bae304a8bbc20f0e5145d617a8753104145ce0fb9166a2e31d243f1871522df3c2c8b6cd93146145ae1ed81b708b145a62a39080a2cf287438b5165833e074a8b1c53f0951458610787c70f8a0cb4198817f00d529365998013002229328afc3dd0f6a22428aec383068d15c601b8c830ae1456e480901ca2b3068408045718ae2065e0cb8c70a2af08ac1c6826aa2ab02cc18e4a4587ae0da45225153893231fa83cc91720f1354e2ea85d70306354a390c7210e4615928a8c013002a00ea8a7c1d1027d4536261872ea2971fb439d514983d632b28a3c02b005e176a66ac5ad19a9451631c8ce2a28713047174aa18cea2cbc5505141812a023c27c8b2095432a84345513f8b621c3289ec1d1070e04fa89dc0a901b144e618488428533077c14c827ca26f1d145bf513586e22d32746c1eb1d1944ce48c8fb2a2632464671512f8f522062805c1d1201525664ac8a5ca25b3364279500b870e402a895c1d10e0d44a61b48d9ca24f3b342eb8683224b13fc891c48d0989448633885d4a0334064812511d8e92447288fcd9b184d44760fb8936a2370db472550378c8640da88cc6b70d661e3288bc031006a2bc488ac1f70489444e05e8d1ea223025404988209a8b1f4c6a2510fa08a07dc59a510d83160702885c02b005e2a6434285daa2131a142ea510783a218bc721510594622062881c249048a0b0417d505f90ee30aa2cfc59f00ae27e21e5c3cb20bd44061b7836717d143fe1e18fe6a1fb3e5461350fb8c6e19c48344c798c5631e287cc76110d943de1b9908ea00b187480250f3a1e643dc6f686670f5e223a87bc66907a2224a85dc59d0c3a40347f886e30cd242ea87ac2f1104543ce1e790f18f622242877ce6d111d43b63ad8728a1d70dcc0de8456a1d31744873c48f0aa61312844c415211143963ae8d7aa1c71dcc25f872aa08707ac82150e190ee30c286fc1bb02da1b7a86ec0b10bb1436e31285d0a1b325244ee84aca1af18a42ea50d58cf61752869c649158543463d78818a19f372474250cd86da3672865c2f10f62206a864c75509ed42d66538ecd015242d2863c61d09dd43167428e6d0db93e2604a8f88a0670da481950c38ece36da860c64915ad399607b86351cc942fe3188c78a17b10547e7c3c31f9d42ee0d98952a17315ec2dc50b78c7a41a285ac6271d9a174484d80d9091a197403388810b0214da859c7bd0e4d42c64b280c0a15f1d643e48728a15b1054855c3c31e8142a62cc879b1031429e3aa9024a14b069405750a3837e252c4c250a18dc6151c36f509f84661d0284ec0e3022d426e0b980ab01b142664ae89cca00b010c27b900509f13eb601b80311f5a2b7284bc877184942563ae8db6a12707b418f4dfb879637ea848c3cf11220a6c1d94fc18fd63f02268c59109a213da847c4152115423624b85c0a1170f1c844c1bd08a5421e5898011002a004c4fb50858cc63012278c59109a213c2841c3b5063a26c44e250818cde24bc503507f8026275a83ec013147941ce5dd907316cd41ee52d8a130dbd3fc63338ff0a0f31db467c50778612211a83ac5910dc541ce34e86a11ffe307a838c0b11d990086313864116b5000601180210002045a837c4bf0e5d41b607b813aa0d726d419d8116a0d312fc2e8506786363f8c832c1ed18fd418e25c85d0a0c33c9c2ea505f817e0c8224dc951093631c282ecb9d0fc62e7a82dc0bb023541663b18db6893737b424d892a931314a44c48c70a0af30dc3f18c34814b029407546db936a0cec68689b313d602f43098043094a24ec68f86db09f1415624a872a851b3f242708c9e83cf079c1465033878640ca829c649206d41465f6840f177d413e50085c2a09b18d47db504b81ee000a824d047046217e435e878c800718cc00150478462138c3c65045811e024c124449b89361702821c4950e59399e58b8b0b1cce2caa820c4a50e3940fe318896ea07b31043f18c3ea0772f943f18be6a0730e841c48b50a06f1dcc433501d8742407281ac64912dd40ce05e8f412063368418e502f878606d4229502d879640ae05f831ca0530e1c5b45027833e11fa3c6c015002200f22a1c78b0a861e32812c04309f1408e3ac8728a04307dc38e501f8fda1ce280ec63510d5406e24a85c48cc319943308c82a03327ac4ba5017894a27f42e05015817a341480450138eb61caa808c6611fe1403e3a78caaa01b167430e86dca01703dc09c50098c263762803c0bd1699401624384d2a007) (ReplayFast.packedGroup 6 0x442c007800d001638fc51e802f005216ac28e84d72391465e885800f001a002c71f8a3d1ce62a64914806315522a24014802d0e9621745208d93232e2a04115826aa413038c4d751e78b5a20f28f2c1bd0229475e007800d001638fc51e887f239546e6079808aa21700b4015910b23570cc4542510ba452003c006800b1c7e28f43a1885d1482364c7398a9922162ac48d58765150146ae3a1800f001a002c8cb87631411465e0318de91551442e914800f001a002c71f8a3d0e8621745238d4b1482368c0318aa915222a2488589d703ee0bd47ca8241139608741a384372395442e4048a8900c200a401692489c7f018c5548e7315322a44914800f001a002c36689f722162a948cb8a4f121621ac43486470c861d0c4f98a95017a12942e289ff1a9638fa8cbd10b154a0034005800f0d9a27dc54880631552465c48a91ad003a46d48d5874913ad465e9148a911ce62a648858aa5001a002c00786cd13ee0f5c0318aa923ca0034005800f0d9a27dc1eb886f0e8646ac8cb8ab0a357018c554800f001a002c3d48a7914ae49548d5510b801a002c00786cd13ee018c5548e7315321b548858abd23ae29f493291b90c922a7454a84a510e6293c3318eeb13fa295c90451d7a2162af4006800b001e1b344fb8e7315322a44914920310e6293a8dcc05f005600a48d2510b80160034007910b228f479c527510b801a002c00786cd13ee39cc54c8a912452213c5389265240627ca739ca91001e003400586cd13ee451c8fe9259153a27cc8eb8abd24be442c55281bd0d4246e44848a4f23a239ca885c00d0016003c36689f70b7a018c554910b0c72293c8d6886ca373003c006800b1522451c8eb8abd24be1b548dc8922a4bf003c005800d24b227cc8fe8a9d0d9a27dc914886b10d218e431e8aa5152a06f43508761003a16743718a0f0e86018c554800f001a002c4cd8e3fa4aa1d844eb8e3f003948267429216a39b18e447f886aa28f0034005800f228e497c8e69208a4bf003c006800b240f472451e51e9883e254a8a3c00f0016003451e914713e62a445529207001a002c00786cd13ee48a40318aa915120d241a5840d23d2293c1eb8f41139e361442e874d04562a02903caa5001e002c006914713e61b344fb8a912452018c5548a89005200b492f840d068a47a452783d71e82273c6c2885d0e861d34903525f8016003c00686cd24d2487c006800b001e27dc548925f138d49a6914806315522a2442e874d1e1a2a0292fc3d700c62aa4007800d001629046928929110228528a3d1470c5247228a3c00d0016003c02f802b005204fc09d9147033647340eb52598c823b52914d229156a49a492f925924cd497e1a89265153a2a2492f9191885a4642932d265151149a6006800b001e0d449148ab50d9a27dc4f9836d24cf495454052658c6a41b292fc00d0016003c1a886cd13ee2a2402f802b00522a441b38a8124be0184014802d04ca09ac3bd9242a4c724044345261894a198c2e0525f868a04d409d819d0c8e075a92ec84f1539496e4868868a46b23f491a525986a22a241a4800d0016003c36689f706da29f407b8a9d24af213c8eb8abca4ab2a24014802d22af1da48ab522986a22a240308029005a49549148a810456099413582d50eca4944188525595120d44007800d00163c341a489d706f229f442580f714e1494e54092519512212455e924f885a3c32926ca89249710b48e5524984563c349218264a48f1d04922c3450bf1490e16a8310a4830e1c07b8dbea47f03dc3178d9aa47b10e421d808aa477234c8ff406380c62ad4017802d2025048e09181030c5a075291cc2f507ae3c4a91bc383066148d648091b4a4670bd4918c451245f2244916cd251399018e031922b90e6472a031c02f005a1cb4395875900c2018c3ed884910f62af2914c35106de47622b5c56b0b41489e32f8702a44b24246d4522385ea16744104fe187a63f82910c29d08a1487e8dc8a4ea43b23a43318e84a4371d9439d5219990625aa90bc87f139548564e68d251d1d484e32f8706a4230f5c4688450a0cb07cc832502b87aa40aa907c1af026d37de1a9840f1bed48360cd8106a4171da44365209805e00ac31185d2a40f09ac540520583ba31fa901c3d7017a198c309904ea3a3474455252018d3e41d28ffc873157947f63138ed4a3f721ac4338775074947ae3bc91eaa3f3239c3d488989d47185c75151f783ee363418f46db817a1b6a8fac64310cd453e323914ea3e7245c3bc886ea01f07dc8074de59bca22428f8c7e3193547be11a87409ebf2aa4007800d00162ab43cf8f5ea3db1d0c39550f187ba43c28f5c02f005216cc3158522a3d3003c006800b2373271c017802b0cf617624e4c92f13912a2654491d72371479e43b89c6a29f0e848a751e5801e0034005862d0c8e190c54e89f3152a12948c0510b801e00340058a6d0c72442a8a7c02b0052453a8f1c647229d4786198845b0665477e244852887c324bc4e483e0a3bb011408b51db805600b41fb8332a3b31b3454251d7801e0034005887d138d40be16b830e8827104c81751d588ae059c22851d382ca170a8e8c00f001a002c32f86631d8629b28e7c7ed20b1473633889c6a397212455e51c990962a728e3c84914794716185826ea38718b48e0c9191b4946fe66889d2a37b)))) (q (q (q (ReplayFast.packedGroup 6 0x275c0fb838715220e3c51e92290e9a21745208da31bea485a00fc08b1512007c542800f001a002c1c18a3d239621cc00f8a85005600b454689ca9a5f010c812856b09e9272e007800d0016293c0458a89003e2a141be8a9124520e0c51e806315520dfc4eb874d10ba29046928711142a018402f802b005a0ccc441840687a71ed41ec8890803f002c007800d003e29b408483d31396487a688c1a10205341641387089397111c18b808b1396341452b8c7a9a0b022c18b84471396018c5549229001e00340058d851a0a28f442e884b0e9629c450486251da934160318aa9001e0034005925513ae45cc697863d1da92a063a491728e8b1d1442e49cb80c62aa4544800f001a002c3ca87a90f3e2ac450a87ed139629de3b28dbc93971fb45448061001e0eac8fe8761203e1cec119830d10823bdc2818ed487a7003c006800b003e29b4007800d001629841e9800b001e003490f43d3a452003c006800b01162a241c48a3d00c62aa41c289d70e9a21745208da31b2607dc4e58716803f018c554808b24522a24007800d0016007c5308389070a28f44eb874d008b21745208da31b0d007e05e806315520c5c084808b245200bc014800f001a002c223801f07a63b0c4d98da31d16352c4e68a41008a275c1d582ef158233a45528a090c861d9c291858f0b6629dc00e401f817a018c5549229003e07dc68280bd15021712674c4a51a12403a540c0631552007c223808b062e042411b83ab001e003400584a514123764540864323a2451a540c0bd00c62aa4914801f03ee111c0458317021208dc1d5800f001600342528a090ece34445188999005e00a4291858f14ee2ac42d98aa5240648945274a7780c62aa40fb922905ea1d2441082410fc2087439d4a6f8ece00bc01484db0c62147a4a1c90b23e9007e9148a81008a2904524833b003d0116007800d00162a24045838d147a08ac91480631552217442587430e8a1d2c53888491562282426d8ce91579007e54080bd00c62aa453b802f0052003c006801f0016368c18f902b03e224d425384a5093e320c5048a6f12861dac538804509b6046c28f81bd0c562a92537ca7714de007c6f68c831902250c07291dc9d870f4c0fc83229c7f03fc6f4c6c10be52a765238e8b1e152a361e083329397018c554800f001a002c577879f1396220c50a425581fe0d3a091c3df01720c8a045ce3f2452018c5548a89001e0034005808b04aa048c55e842d153a275c6f48a3d24d229046d1887f0d9a2a3457789f69bd3003c006800b13ae018c55486cd13ee498c3bc801d15fe485a54ece3f02462af40458a9d156a1dfc91a8d40953b494471f4123801e0034005812324aa471a091c25500c62aa40458e3f24522a24030800f001a002c4eb8de9003a212455a86cd0ece27dc57f89cb084636fc1a38233061e048c48c8a9d234537a60458e3f001e003400591c723e62a76318925c84ab38fc007800d0016293c4398abd04aa496c8e34255811648ac3b38ab48117018c5548a9504aa2a64252922901161d0c007800d00162a7451e885d1482364c4248abd10e621ec7af8a4e84ab48a40458743001e00340058a9d147a21745208da31a4a38fc5448de924963b54311800f0016003488586cd1512017c1a480ff03aa095490f8889229e0f04449865f1d85453e23e84791072247212aca89068e0034005800f13ee018c554806100be21fc43982551519442e8858a889bd3003c006800b153a481a12aca4f08122bbc23c825515012a760458a951c7e2a24007800d00162ab46eb8a6d23fa496476a8a9d10be49546f4914f23220d228a7ca8900c2002c0818345010a066c2408761061d37a6544800b068e0d2c21581029baf2a940318aa9001a002c00786cd13ee129492a89d71bae288468685c10cc6451a6ebc063201e2aa2556c06315520034005800f0d9a27dc54a8a89229e24644f991451532129405e8d09001e002c00686cd13ee2a2448c91451532018c554900f24cd022e54a8e3f01162ad4663800b001a003c71f925b149e2a2436689f700c62aa492a89d72452007457f89cb1b7e108c030834704660c3c0918919154a07dc8e88d548247017c005886f0902066c091408b9c7e494c8ec8a951bae48a40318aa90e9621745238d4b1482364c71f81f71bd21c5c0318aa903ee2a543a58a89001e00340058795232e2ab43cf8a4f122249341a48347043a08cc12082e71e7212040cd808aa32f002c007800d00c62aa454a84a514da1d2c54a8a89001e1fb480f873b043a090412282e700863bdc53e910b8c5241b26f4c0631c7a2aa26ebc0631552003c006800b003a375c5368de90f52487a739c4990e3137a6007800d0016018c554874b245221745208d930d9a39744fb4dd7a452018c554874b10ba29046c98e3f1bae018c554800f001a002c3d48a4f23b637a44fb4e3f805600b471f8a95232e46aa71fca91001e00340058e3f147a442c739801d236a275c914806315521d1442e8a471d164724007800d0016007417a806315521d14017802909b614742c788230f2e1ea450a8875149d39ce8eb8a8d15220034005800f0d9a27dc1e18e3f147a018c5548e73153248a454491971412492491e926906920d1c5208da31f2a0c7454080bd044e46e453e523d801a002c0078e3f147a472c91e8a88a493) (ReplayFast.packedGroup 6 0x1a4c599807b00f201f46a8834f210e08740fb86db048a2c9c4cc86272001480e1b49202a5231a4c59988dd088e229c03d80791636110c856915d16253a763d48b3f0ec23a72947c79f12521c5c1e081eb06594a360f182148f5b1eb46f6528b9caa2caa73cc97300ba468c3138ecd098a12342fa8e7924154a26058831d01aa2c4a943c94705f14a167938ecca50701ec03c807d25032214767527f802e055a93ec753161d0f6e1ed866d112549ee33584a10b8149e604c809700b204fc09e80a901bd3b561c7886c9d270bb476a4dad92ae045a50dc09d01361fcc6d6469380f601e403e8e930d26286c5a552778eb621a2349c84f0d253a4e7498692a4eb02f41914e878136025c3a187531d0d49ce1048332a4e31d54937c04306e6256a928c4950e4d1a4e04e809900f601e403e8b2b0d2636ac5a1862d24a149b65328a6313fa34942e0926b911e2a8e24a8aa2a4d30f1c4485267841e0cb2932c3d908a1497e2b685751031319e3af8c66a4bb38645955251a4a21c1247dc849109a0d4458f88fb1695496607b8134a4af0cc40548aaca4ab06cc36f4eab8542114212cc34f04b20d22597c09d012e12fc28e4607965e1a4c30386011d55494e3cf8716a4a31aac767524d8f5248ac38a524b8cc63ad63cc8eb4a49348b4229523d8cc632fa91dc7471ba948d62ce84a5103245b438a522b991229644474de3813602646f14a1b92e6286a213c481084e1022914c84f1655487e04d809704560e2c136521787ae3792903c0d50ba947fe1be832ea3fb0f1c5d351eb861620fa6c6c74f03ee36347ca51dd8ef6476e1c68868a3b31e5c3c451d7830235b400c80daa3a3239c7c551c786620cb40bf91c6a3970fb41f7806aa3930cc419687290e5605fc2b091c7857201aa8dcc76919f946d61cc839b009146b61718445010e201a8d5c8e71e2537563cb8dd4a347189c2e851978ac6060c035519191ca2bfa8c2c65d110a06640b88156a2c31fd4359858ca2a322942ec87250665453e50e8718a28f16cc31b8702a28b1d9488cc2290e7525863d9896082cf3fc436e86df0b22059c4a9510b9202350a52acb170026004400a8a54a19f3ab466e81a9020141b6338918ea093411c5f588d718b5411e46588e317d93dc62d9891b0e19009e01380250e393d7e39d873909aa08c401f4f5980ae28b43db49f39616004c00a801113e53bce0bf80d89dd314446b64ed585e6254a005c00b2309383e00591189baf002c8a84d45801635123e3c00b0f8d354e00591609943002c6a94c878016411a3c6c00b0f1931fe00590488103002c0404af780163d6203fc00b00fd00ee005803a8107002c041403d801600f255ec00b1ee100fe005803e956b002c57b4ab180163bca3ecc00b0fb11a2e005868a8f83002c3e04aad80163ba23e7c00b0f9d0fe600583f88cff002c33f4aa980163282552c00b190d01ae005806a8d7f1afc7674a1b9d9e027404c8a1a953315842624a9582ea055a548c7a90e2d2a361fb846315092a260bc847e950b05e419741978ada065a537c7fd0e8127de1978333073208524ebce8b1c3d226635086dc8d9b0f5c44c41ef8b661d8c28e406383ea07bc63f4061870a108c786405f83e20c7a017c42d1a7d00b6074811480531de48fa400ba4ae002a00fc64312dd003e05e8ce8801b190c8f9400b803e2324544806100be003c006800b14e200bc5528029149e238447488cf156a298455e8389085a1b3493289d703aa11f443f84088053002c007800d14e200bc552801f00522a4446e91fe8053002c007800d14e200bc552801f005228f446a91fe80530034005800f14e200a4558802f005a007c4648a8923fa0e2454c8ed11bae2a52014c02f154a007c007800d0016239446c8028805f0034005800f1512007c4648063003a27dc55a862d19c600bc54849f7803e003c006800b11be48ec52749d7951210ac07f834880c7003c005800d13ae28f48e5800d001e002c0318a61003e232454486b51c1d275e007800b001a2a240318a61005a47ac1c48aac80c72a2400f88c900c62aa4007800d001629bc52788e3156a47f431691eb1532369c54a89f707ae2a144eb83671c8d2a1600f88c915120e3453ec77b10dd29be00f88c910e62af446b8ab50c5a36a24e5c1f7133900b600f8a89001e003400585fb005a29f45378a3d139629c483683871522238c46b80289397003c006800b14de28f430089ca94df00b453e85fb003e23247db8a88805b17ec00f88c91512003c006800b005a2a6430186170c32184c5388a09156a2a948f5802f19c62982017c00f001a002c00e801f11ce236c014d1ff149d007e544800f001a002c00f85fb00522a140178383070228f44f986191daa29b2017c02923b100ae48c91448053007c2fd8a89005e00ac014800f001a002c5468a6f147a185430c86110c02282453e8aa514e203dc09b84db0bee1bcc28d4a6f951a007c7af8a6f15493d7e544800f001a002c30985fd14fa29c41c7926494df007c2fd8a6f00c62aa4007800d001621b4435890b235a293a537ca8d003e2a24007800d00160e3c4f986170c0628245378a70951b007c007800d0016272e0168a6c8117433c656402d8bf63b5200fca89001e0034005808b003e29f41c78a3d2396002c007800d00c62aa4544808b003e29f41c089f70716)) (q (ReplayFast.packedGroup 6 0x64c59b805b00ba4b3c5a1902d1636109c8048b0b1bc6295c4d89067163e0f5c18d81eb202649e41c78b1710a2214c5a58b2b0eb6286c72a828d0ffa1f6c394501383262cdc2fd85c1092a404a833c3a124f2133c31a8b2a9bc70b3459386931666198c3668e89111e225c58f8b4b11924ab2213c07d00f601e484382cd164e1a4c59986631112280c4fe89b714ae1b347448b1f16964a044808b0f1bc6109c1e083a1219a2c2a744c8cf111d34e61668b270d262ccc3318193166e3a2483c8d39111d40b69678b4300fa01ec03c9087059a2c9c3498b330cc60f3444b8a5713fa26c43498b33205a183c2fe928b164540b61e6831d016e32b40f5902d0d262ccc3318193166e2afc0468a750b82125439587730eea2c8c587927b092e419a967c07d00f601e484382cd164e1a4c599866303262cdc4708611259e2c6c9148a5713fa26c46c285c1195a217424a91ed83d647b2967c2cd164e1a4c599861111c201f403d8079210e198c0c98b37111e295c4fe8d85109a212c42e8b1710922cac3a190090b822d2c5858495086e487c07b8efd1fd94b3682a85c0a5970f346f252c9817a0d5c18e52c1878e2b2a944c193166e1a4c59988c911ca23a459f8b1f0eda34a2366c8e90d994a066f88901073e109a6ffc775165d37c60c98b370eea026c04b8dfe9bc30e5c19842cd9bc22d2c1668849168638e46f84dff841e37fa914c3cd1121333676680a9194d2cbe3208973874621b2166c193166e2c3c166874312e62d0c3ab8b23199a2cba4b9cb0f059a1d0c0c98b3719b62c8c3aa8b3f14362d2c9408b17245234ac1c78972a5032c3c1668193166e336c5918755167e286c6a64e9185460a7c1204e15a5022c6a166c2cd1b562d0a166cb0f03262cdc444807b00b6017470a862716561d6c94484cd0e7a1ce4166823503c61ca43c792c10fb50b360c98b3719b62c8c7488b0b1c32286c7448b3f163e0dcc16652899c2a189c5959289167e4b0650d8e18a55302c419d811aa5132c3c70a8193166e1d6c3138b2b0d262ccc66d8b231d222c2c30e804300f601f4472859d09ee27a45198eb910322c7c3f08fc90e76139400d82351d12386270ac193166e34ac0c98b370eb63852166c69316661674472861d0086023453a82cc9c2b0d443498b3303262cdc66d8b23161e3a44585861d0086023453a8973167e23942ce8e15163e0b360de82f51d7228cc51c8a3b133627a4509893f048e092481284f70dca1b8c22c845722d60b34151854b0ae1385670a890110cd38561c48e1492e7064c59b8eed12e62c7c48b8cd292e72d2c4b98b13070637c24b9cb0b0d262ccc0de835103262cdc66d8b230c3a2c3c02189731922295c49c92a902353a464b98193166e01ec03c807d1d22190484392c1167e1db47768b4b258e2c7c64883d706ce295c4d892890ba94b1e48b8870a58301f403d80791d22421c3208193166e336c5918693166616749608b1f258b0e8469552c392023eca960c6931666239475c8a311a4a31ea95fc74f234d3b261aa8ec89393079410a43e393920f8a95ec6931666197c3318b2701aa1762303c693166617ec3088607240e2c9a95dc22b257303dc1a552b787ae4ad68b992b394ae2242213c09b0132016c02c842709054ac61118346a55f005c06f42f988a6116416182f8a55b0f046f152ab802e078c55652a981621752953c4a50cc649320c9c1931c214a9643d8b3aa5431a4c599808d14ea199c334924f925e259c0614a1b91fa286a74ec87f169539e62168d709c8702c41e0832e9c4f0d441bc8377161e493c58f4ccd89b636ea634c61f11d61d1256fc7f31999064e0c98e26927b21e444d893c933b21dc7674193a5422c8c0c98b2712e631a458f870f00b201749528adf0baa4a8c4868917254e2d1c59f8e9d0e8e213c03e807b00f2421c02e870f12e62b7c04c809700b22cac76691a30162036424a81091c86399c73c8b0f03ee40841aa899ca54f4a845918c69163e245c59f87470d262ccc2ce890d168e3a7402e870f12e6064c59392a5072a3a444368b0b0ed218745878043109e2cac76691a301621254262902509c2279c4f789e90bea364c4ab8a3301c61c741f8823b022d4a960c98b272453189c91452a39f66369406c4adf80322b7a72bc01901b1064e3498b3303262d1c4678e9d0cc6223c52b89fd1cae2c8c950ce552451395e3498b3307d7183c49d419398d22c7c03d807900fa24346578d43210e2c3c1f587611cae489443487ed07424a84585874f017a2c8c0c9928a87d731a458f890d1a862c3c03e807b00f232bc84388a70136026459f874925421204241925b07820fac3b3844516460cdc4278e4706da399a950c69316660d441c483a1162e2c2c36d8b231caa384a94fcb27253b198c447529b90c60d2294cc74f00860dcc0de82f50b3a1b8c5078a11133627a47458249204a1c4c70f52978c8243e294acb3b11023b3a948c2a1054e1162941c54f0a921b9283ac6a520e931a66f89283245231a45a18e391caa2c3c3a78b2298d31d0c3a6874b161e31a45915283888e229c03d80791092213c5a192912506110a949c97102354a463498b331be20cdc7338b2b1caa2c8c30e8e39161e010c1b981bd11ba1c3c02d929301c6046449c89cf25062c6c94890ad21120d0c1188b130782085419652938086) (ReplayFast.packedGroup 6 0x181e0468b2303262cdc3498b330c0e2d0c66d8b270bfa184c5958b0b07363d1a4aac08d1646064c59b89550bf6181c5a183831585181e3498b330c3e181c585495583262cdc0468b230d262ccc6a68b4311de255425f8deb168e01643ca87270e861ddc3b7885d161e2cfc5208a4b05ea2afc692893f1676220c58d83c71a9e2b0495e8b0a9bd72d0c0c98b37011a2c8c25f8dfd21b636ea4aac955168e01643ca8b270d262ccc3318d4d168623bc0c98b37011a2c8c6f58e0322ee2c3c7038a4110ba21243a98b4b167e1fcc84a4e078d262ccc331807b00f201f46928d4f1c29380e3498b3311de02345918193166e1d0c3b7885d167e290455f8d251676353c4418b1a9bd7353471b4db383262cdc046875d164535360c98b37011a2c8c3498b3319b61dcc1c18b2710d23d1c86988c916562c2c0de8d4d141e27f46d98e23168d36ce0c98b370d262ccc02c86630f2a49447754dab802e08245564d4d8d262ccc03d807900fa36ac36f86631a9936ae3498b330d4238424b6c93913360464904824491f70f5c087c3530635023603d807900fa38544aa8b4700b2064c59b8db31b562d0c589896d11fa2d2c0878b3b0f4e213c4288e67162e38e45878043011a2c7c1b98693166606f430e876d0e5207ac47483c72112273c4e689391362349408d8119195a224c05086632541109e3b89176859b227c491408d811a139c0c98b3700b6017421388fb059a130c6f58b1314ea1c7c3ed890d1a6249726f5c42703262cdc04e809b1b661db448b88469b6701ec03c807d167e3a9c59d8abf1a9b26745a34abf8f320162166c2cd011a123447d842703262cdc03d807d162629d455f42cd884e01ec03c807d1a9a245c4868b3f168e0b3402c4d4d8036064c59b842700b61d6c4348729072a350c1094abf900e3f224b6c193166e027404d8e7c91f7109c480809d013623ec439887b168e2cec6d9805891f725b4213cb431c4a01646f58427167e2414754442780b21e6495240998f4a254a046c193166e02643938b13167e2afc5a187510d262ccc475859d00b6017453a87db16761e542138a471d16023440c44278ea21a4c59988eb0c36109c47d885c957f016c02e8193166e02643938b1314ea1f6c55f8e031c722c5c4398d4c9c07016c02e8193166e1c9c5898a750fb61cac03d807d1fda078c39d8caf90e6201a55fc05b00ba064c59b80990e4e2c4c53a87db167e1e5439581eb157e2cac3498b331a0632bc5878b1f0eaa0bd470f8a33133634e45858dd18c6a0e6c4364d3980860dcc1244abf8132386402d805d03262cdc3938b1314ea21cc3ed409983262cdc55f80991b7529d60c98b370f2a1f0c53a409981322cfc0c98759166d346e07b83810695322e00b80d89627064c59b87950f9229d204cc193166e026455fc75b168525b60c9875b166d02663a18193166e1a4c599807b00f201f4475861b0132361442e896d210e0dbc3af8b0e94eb01645a3496d8d262ccc475861b084e2c7c42e8849109a2d2c58b8e271c820ec2213c85d03262cdc1b5837512da2c4a04cc09900f601e403e8977168e0b363cc9294858b00640ab409994661a4c59988eb0b3a1d0c02c8819168e21d459d808d8fc6380a02cc08d165637440468b2b00b2109c1ca84ce811b0164213869316660b34593866303262cdc55f8099012e02346458b431be20e545878f471646183c69c92891a36295c52c8a5b13d23a2c5098de3167e1d542ce83f11c921b9440c82f1058a1a7492f818d18e229d40218b0b0c6a04fa53ac6931666183c0468a7509ee13e426684a1190617c40dc8e5a9bc71db46644daf8eaa400a69cc2cd164e1a4c5998193166e322c5a1842700b20e547a38b230c1e198c444807b00f2016c03e805d016234e49448d1b14ae27f42e38ecf092a2204395872d0eda1f6a69cc6931666064c59b8c8b1686109c02c83951e8e2c8c6f88b0f0136026403d807900fa0cac24188c91202245c68d8b4b167e29643aa859d1d1620643f192949917016421382cd164e1a4c599866311c2184468d8a5713fa36143fe8c8b06a2064c59b8099012e0cc41078b0f06f20d8c5859259162d346e1668b270d264a7459947fd8d262ccc30888e10136026442e884d10922c5c5a5837d1d0e10b468d8b3e80b3109c1668b270d262ccc3318193166e027404b8b1f11d234e46f18a5713fa361402c8b430c22217442587431656170424a8d03161e1d5c7038b2280b3378c52b893913fa34e43498b33084e0b3459386631112016c02c8eaf162e0e0c6d787fd165536be58b83831be22c3c58f8193166e1a4c599805b00b217747a38e671646184c0de8043023604646d780e3080e0eec6a84de38d262ccc58f88e9059a4a7a69cc69316662c7c4748427059a2c9c3318889111e2c7c0c98b371a722d0c1ba896d961e083c4b64d3994ae27f41a88b1f0d262ccc02d80591be22c3c1b9835b1cce1ff62fe85c301620cbc203884f1d39109e3fe84269437064c59b809b012e286a3fec07d00f601e48438193166e026c04b87fd16860dbc1ac836b161e2c5c58f8a1b8ebe35fa3fec07d00f601e484382cd164e1a4c59986630ffa2c2c804836906ae27f458f8b1714ae34e23fec07d00f601e48439067163e0d9c1a98b0f1c722c5a213c07d00f601e484382cd164e1a4c59986631112))) (q (q (ReplayFast.packedGroup 6 0xa8c91051978b6618ac2fa852101e2012202cc059232d46d602c91b4a38f01648e351c980b24722005c0590015383e02c8e0e9baf01646eb4d4580b235123e3c0590f8d354e02c8d52994301646504c8780b2321a63fc05918fd004e02c801280230164008401580b200527c7c0591f1d2ac602c8ab08fb301643ec4ef580b23bd23e0c0590f8135ae02c8d6a8f9f01643e743f980b20fe233fc0590cfd327602c8c9c95530164554404980b20122025c0590095324e02c8c9280d7016403552ad86360c7c38c816b0a9a2522953c7630fea4a9626c873ea5431fcc56f873909b2026a165c2ed0596207a348c6e90d214a7e02c867d0cf201aa94ec6290bad4a560bd9188a517212c73f8c20a51321cc870421f909a087a940c2b5043149f60548103007617c424985cd0996019c06d527980b20994662804aa4bf0e2c7f2525d856e0cca83ec059002a41f292cc5870b1638b2928c05915621f6a91cc059041e45dc3958561238d48d6383870b0ab616da90fc9151da1472e02c91caa413060c203520185720adc19a51e5963646869169268a31b198c75d517580b21d9c28e85190c9201228b8d2690f322dec4408b808e8b1d1442e8b7f0ea242545ba5163909245865c4915990fa2dea682c8251a094516467929ca0ff016400a907e99b701641a5873d19b61cea8a1c799197e3c3c40c4e5b9cb62c5a87fd0ff11be238461b50ff9872239462850f791be238c5f350f38be6436e0548100a15b1d0c3ab875317fe314c3f98db6a1470b8411a508f80b21a0c343806aa117005c65e838301522b8a844d04918ad42165e088d717a5419e02c84bf20d21c9c3958f430ac60adc0354a7d873e245c53e502d8b02124429a50158ed21cea662c76b1989404e07e834ea023080c7bc5003810a02242728fe18032040a703c1a11c0d3dfe38388350e093d2e27185ad22c13b3e0bc81d29d671a9c6384eaf8eb21cea754c36517153a9e2cc84a309dd3a760e8870a9d0f0b9c1364e7f89c6491a73ec77d108d39ae0d587088d17016441f883d061216c434583f91149399e07d807e9cb748b46a74e558bfe3ada722c5b70e05390e4288ba49c8321445c54e39919a1d1c9264e37844a09aa4c4c62d0be11e86119873a893f23943318ebb14b228a464d8c971d16295c50e879f249a1e8440c881b093e165415f89889c4f08cc1c483469c4b213c5d24e23979a07dc5b84e199e962dba70ac35306ce2dba709c0650d3538465e887a91799382605e92ca9c0f02b40ab4e03971e2e2c5a78b8d1bfb0d742078b169be301640088dd69bd707dc0874ddfa10a30926ddc5790aa216e26d9c0f50be536c630991a09a9b02f41b491e49a233e546d090fe99cf147c29085590991336e0d38c928d871b0c60a4b4b83ee40525a3c2e101192cce07f85f2811b01640464a1fa10a287a593c8e516651b6e1b686da94871e5c593428d8eb60a323d1c61f14851a563d1918c8d231a44033869496871d1c91a4b3f91ca43ca59bc7a923552cce3a392a68db71d3c36d4063804a018a595c8e724712c9e46d91709647237487b4b1f91ba422258dc8e9211d2c5e474908a96270244851428da12a0a32521c37714852c3e47392c0961718149004a7586ce3f82530c7cb228528fe47691749437237485649ed8c1e4042268c60509a113c630284f093ab1d5c7bf49c38fee45120cbc095032d25de4688e8e92ab188c884418f8912458a052c18f0149079e16c81e6927b02b48ac47fd80b2004c008801514c11e3667386928d9702b4688469380b2004400a80131569133e1158b8483270e3c1c58b7910962e1204ec0c9015d026e02c8db0811b004c3c6407d8c22198c4f6885c80f7316c02ec84f184101660c98b37011a2c8c3ae805913a9016e4ab8a0280b33acc02c879501362c9c02e8b0b00f62d0c02d921f161d01ee0468b2303262cdc03cc38f21a5017604e807d00f601e402e90870d26480c599409d899e2d0c58f809d07123aca04ecb1f099e2d0c0c98b37011a027459146078cc64052267cb1f099e2c3c4268a1b162d133e6d98977168e016e02c879500ba08dc0c98b3700b61ca410981e310961ff4595409b811a2c8c0c98d7b166d025e25f85d880bb01742678b43012e2c3c04d8375163d026e2678b43012e2c3c3038dba812f01741a8808d1646064c59b809b012e083c3bb826e8c0f133c5a1805d011a2c8c1b18379162e2c2c3198e44899f064c59b808d164601741a88f47165637c458790c116160dcc73f405d83262cdc0468b230d962c7c02e8395013b3d1c2678b2a80bb064c59b808d16461d745a18dbb0d962c7c0c98b37011a2c8c02e87271636064c59b86cb163e01743948209011a2c8c39384b3138602743038dde8ffb02346628b228c0f1b2c58f8607011a2c8c0c98b370d262ccc1be80fd18fa0ec42068b4b09b6425446a85f90fc2217434e8a3f116502763658b1f00ba027404d8cdb1d0e255459f8a41108e1ff4704405d80b601745898a750fb621cc49e4cdb83262cdc0468b2300f645dc3948209046a33124aacd2519fe255424a86070d262ccc04e809b1d0e0df459f8b13108e23244888b470cc6224c72185c6957f02c4197495583262cdc393872b1626083c93e8b3e8d97255458b8abf0d952cee3318eea963712fc5934abf92aa2c5c709808d1cd5) (ReplayFast.packedGroup 6 0x17e46148bf30ca6138439a87571d2a268403f8a4103d6033c69280af06661c440ba8aa9184d1b0e3f98905118d19be43f8bc68b530dfc78644498082212c22483b10d86103421b84391a1e4c7c5ad8a9b16522b945ee8bc714e236d41bb856716f216a44398c21078e4c849928451139a34944ae8d4f24d242441da854f02c624bc503866f09b22fc45028e948cdf200c33787430e7119be36a885d0c3219ba992c80306ee0b9c17a8c1d120616b442287430ec64c8e74a8bf0a6430f1c5208a4b1a4a257449f8d4f24d242441d9845108a605a42a782bf0362254a98fcd0f0d8610e422486b51f1e4c2c2fc5319878e1e648d5c2f523554c2e27084e3002200fa7c7c2310026200c79f4d8382f6074a687c84b1a1e4b9a538c0150022004c5384d0f909611241d886c308723e3c206804126360d2c687835126324c7464988030fe64c2c52680110ffa41fc00989f31b06007298cc6c308721afe36286be9f1f4c6498f931d0d8a3e3c52688ef0ff94c7e64988030fe64c2c5268011002623ac00e531d8bf2138c349531b81361b1498b531997ba23bc60b46c388920d3c42593190466023436286c2a63311241a7884b10fa305498bc233190e17e298ac0a101d54c4e295858d0ab2124a988c5cd0661360e30f87531b064b62987c18101b515ae27a856b09f10cd6476875106ee3a54525893f148e352c02182f51aea092422880b103d60f0419a51718092148241cc65f0ba90c46136826b055e0c42224c12901fa038c02088550a2e112439d87410bda138427184db0bde00ec6f8887f25c210e41a8837f06fa231c439883904121d640f4892504fe45c4199930f0302423c06d530fa2c6036c986c06b098217428b1c06702f2458a8b8c40700ce05ec0c191638b6e1c1241cc8c910f621f4439874310aa1e0441c890305ca3d5413f81e510ba45c45208a490162349419d83330782101c0c185d5261a458c5ae804302324c3c61d81bd17d54c3e6ef8892a61b2fdc5ff8bf90e222f62224c517025203f40718041043a0d0c1a28233045608c46eb8c8700761b1439c887310fe21f446385f10bf6112457180b122e23ab4984caad260f036c0328214a2e323243a18b7b16ba2fcc6bac379008621746ba81168a37255c52e44498d8a17c42fd88c90e721d0c42a90950eb22fcc28d890708922dcc5a68b71170e2e0c1bb87451a6645c2224c623155a07ac2fd88c9089226845b2451b924a194c7c28fc5097214ac28d806a889317ec4648623120e2ab40f589a116aa0dd417a885d089209024d0c3790086268442e53038e7608cc3c6528b855e0c3a6afcd331e5528163a1874b0eae30645bc837f247123e63b5873e8e4315ec2724699861a3bda325c1eb066116a64718f988a2f200c4028df080834c1c02080f702511456198832f15c61c8497c412990964b9a020d309260e4c0c1c0884b07620d2c1a48d35043a08cc118840d087600f404d84df10061ce49858129008246241988ae3056a21cc391840703061762020c855008214549608ae28a2b0134325813a80832de45ee8041009a21cc09a81cd06620cbc15a840680830dd439c87431eea191460e813b02720bd44768041035e357c123412d809a04f2094c84b260e0e041a58233261208c401e83490876026c26f930b0d86212c06a930707020d2c1199309046200f41a4843b0136137c98580d101620ec45ee8d3510061ce4094812d0a2a14442498531182914562fd884b18062de41ba874310aa192c28a85790a62123c295806b0a361e0443989030d321c2228ac84b0b1a124c2d68495183a17144768a0482534c1c1c08d3506960874119834908764c24118803d0136137c985884b26062f1c1d88bdd01aa04a460180d101622de440187390e86215409e81d70a2a2fc430a85170b1a124c2c785ad092a21cc60e85c510f64a2c17a88ed13fe306c3cc8e8b1045145e2bc8531091e14ac03585170f02146e10891c70e59145e43989030d321c0a28ad2c10b521634202851a8253212c5bc83751006137c39c874310aa010402681310252145428b8f752582124c60e8c190a660bd44768c1b048e1e5c4cc8d4b1a4a291c934885d184223e462e530b9f1e17e26c1cd8310b94c269839303070203bc1a583490876026c11580c7015e4c2498584d900994c2e06380ef015e0e041a583490876026c401822b002e4c2402687390eba2b8a984c13502e221f40ad5307a6060e04424884b18463f9468d80f7046608ac1189305007a031c82580af009a068c09a8c7f0886072e0e5815aa60b2124119884b184603dc27085f903564c02981c3811092212c43f8c231fca346c07b8233086a4c0663f8c30a5ff0b4c18752fd870e36fa542cd6706fa2a1297dc0d1065d4be61fa83f300d5484e0d79212a5ef114497acda106354bce48b8ed0a5e30e3c1c68048a5df189c2f852ed8efe18f41b2c38d10d90d7e1b28b5506be2d421b2c37706ca2ea28b2c70d22ca1c0a975c63d0ef23bb2974d11d19f62bba973c87d18294b961568290a5c7387c7879268a5c310e496fc233068d4b763b3925aa5b323c496c52db84061caa96cc2f521d54b5e39d8fcb0e794b563ca85e4a5a70a2400952d184e207a2967c9c507650fa60f582011bea2e521f3c3e907ce01aa960c75d0f194af6494879f124d3aae1538eaaa443)) (q (ReplayFast.packedGroup 6 0x2aec4268855145e027c07e8db50be62e243ab804310ba29045238a49149625746a589eb0676284c49f84f509ee12542a284231826194c24b86d501d601d46ba8119016202bc0a081a3077a4c2c5eb82bd076a0f142258ded12d23f7a075c1b720b501d6021807508a2091c69c82a3240901d617a82ef1bda015c4af89f901d601d42d0442380862c145a48abb0c46033c61e85d9037a43ac2c8865f0232046c36f845305de0ba40ca816b12a50cd650281dd081a2124094884b184601045b5921308462fb41bb8507145e17e42f880e3034e0d041a285490bf61d0439e8c5505c607f43a183351be2313c42e8c4719d7161452084931b2612546f94507909204a44258c230bf2212409482310e821f84715874300822dac2118bed06ee28140ee840d1096308c07181a7068215240fe8c55189e0cd46238f7f0f2e28c45208f0b1d2a2e246628c00866b1d7c3ae8b891802188419a4423909621240948c23242628140ee804116d6108c1be842b08522a744ad8c5519d61d4c92285070eba300493e8a2f046208241a5874103d20cb40fe83f3052149f631092450bf2038c1a28d750e8202c42c283310e46124a922d24519b5141e0948849188e212c61181dd06fa10ac4ad8c5519d61d4c0208b6b06f208dc54e9213140a21543c08ead1826186442e8a411efe020c2fc85f1068a141c28885850925484e07e85f89eff289c6c9823106961d043f081fd189e1e5c64d871704e23212675c1291092212c61181dd06fa10ac4ad8c5508462f5c54e8429140a10340208b89045636d407e8cc519b61d043a1875f0fc207f42c28c4f19d6020c100927903d20c141484ceb9092311c3cb8c01088e2d2455d801b092649f424a8ceb1be6316c50c8c891b2628946788a591462326c84888912152206c13b83d105ed2a762158a9c940b212c0948849184607748708a04953b026c1be84291be20d2a502cc5b2092237c215842918aa256c271898b80264c2a4adc5490bf11c061188a2e8a930d1454287408893316c2d48f7d188e2e241a3874106fa1f8454281fd17da412462a8f4d153a21720eec849008204a45b585a917120de44258c2308921c044c581dd09c6138426d873718020d3c80983470eae010c74a8a851be228bc1be8a4718aa3de45f68d4b03d6256a0eec7e116d616a45c48379062e17e42f880e301fa2a142fd8c550ea621745238e8b140a0df41a18bed0e7a0bd451f881b0a9207f4627879703ba311c609875d0c46300467ac59d187907f640087ff1be1077617a83790ea621745238d4b16922aec3ce8797188e1d7460080431aea34e412380bb03ba07f2502cb6b0b522e241bc8a8518aa1d4c42e8a411b260d1c10e8b470462020c3ff8585189e124c24a8df3188e12cc7e28c0124ae07ac4d0498b96d6112442a88c9140a17e42f880fd150a315447688df19ea2fb462d8c3d06fa262a542c7f50fee37c2502c4e30e6e0d3c1a38df106fa1fdc5f688ed18a91c06424812900822dac4258c23089216a45c483790e020d3c1a387410e76038c1be84cd0bda136c3a18bed180218840218a051192412447788ed187a31543ac8c47150a304c4aa8685064e3b3c7bf88a4950b129427a89e713de33fc4ab85c124260462502c0430c422fb43a1837910aa21746ba8a47149202c44f5833b09ee13d408c858f092a06bc0de85d7187a304c382870b094a227448f8759188d1c065b584490b522e2410e9317068608cc11880fd190e1ce42f887430bf61c045028ae3066242540f589a1180128162fd80e317122dac0588d7518021894960930724ad1c065b58449262e08cc6f88c87046203f451793130be20d0c10e85a917120de442a88c90e02315447688df19ea2fb462d8c3d13170fdc6758623150a036a380c5f10bf61ce43a180e317122dac82c875918022b8c02180b124fa045c2bc89751a96091c12282e703d6471c42144498b522e2404280ff1a420d3c77e85f30bf22fb410e84cd09c2136c39a8737145e300422488c9209223bc4768c3d18aa238c37b87010b6206b400581490f9e2292471c845107a0acc186444980861d5c2fd8bed06f221544d08e9503d6291c6a589eb048e13dc27a82e705ea163c24a8c55108a1cac4208c47113612944908623182504a60208449087604a407f86c707620d3c1a4821d06a20dfc4718ad9163a2d545b98efd1a1e21fc4638bc1119221cc43d85f30bf22fac5f285fb099a138426d8735156a2f6404f87570086268474a81eb1482291c69289eb09ee13d424a85450e562f8c494849907a2018a471c449087604a407f834906fe0d441a783b10082281443988e283fb07f44c5894891c703fc36385f30bf617e443d887d10fe4c9c471821d1a1e136c6afcb5d18564c945b88b810e8a0f1c6af53258ea60bd442e932517e54c9e21d86c711c6087407f885518a62da45c3875305ea343c46389250be617ec315885d17fe4c9652380431a96091a687c6c701fe1cdc2fc48e391da238c4398c52940b112409486c7087628144648d0e940b112421d812901fe0d241bf8a0522b14c7e3ec8840940b112421d812901fe1b1c98f8a050bf617ca98fc9031a1f1fcc4634a0590fe2814503c87d17912816020887d16ba1124094887d008210ec363887301fe0d241a8834f043a21546178efd0fe60f1c43d85f320b2) (ReplayFast.packedGroup 6 0x21e413c8bd6843f23244b88999048a090402182e71802077460980bd022a06bc227848117d9077675686250afa3d4a0e6c8491096308c03a80f716d603f407f80e310b6216442b8b0500822e9455d81cd18aa2a143a0873b20b2133427184e10bda1d646008df1145e311c02182bd03b607dc0078c1320d602cc800899913ce091427a821f093226420e6c84911be316c42490e0814b1e5c6c74075846e21244258c230082215403a80a5039a2fb41d588ef069630f411982311c1e34f451741cd9092212c61181cd04623bf421584290026138c0ee85f8839b212411b8075014a01045d2884b184628bc27085f90bea07341a7821d0466383c61e88eb18aa11243b18cb3077111264248c3d11c2316c4258c2309c22dac42d885710aa3004329804310ea21dc0ad8f73092617642aa853882b7125425c815a839b212c4248c2309c22dac42d885700822e9442a842b08520ddc00a87390e823dcc3598583043a1254288865318023f14021815b988e07dc0a28244814b21244258c2320960134052838706920d2c094d3050e0102964648bed209223b44778c55187a18bc2f985f5026e1acc35b84e1039a1bcc51787cf1dfa004c0b082d5108501d611b88491096308c00b80af00ea412c02680a517da23bc61e862f247e17cc2fa8137034a4c2c0e6823302b610cc80940a5870e04a41a54075802e08dc424884b1846010403a80a52026068c214930b0846484a052c8490082212c6118237002e01d4094833f014a4c5c0a98c30853b07ac64f8c46814b08cc00b88c9034a383c63f8011190e30f478e858b11d6238462a8c5b014a21e40ad40a582ee05d445280a508fd04a611988c9069236fc0d1809b18fe4c5c643858b02b6383c032817702ea05c461e848311c24bfc62d88a5014b20cc39c407590aa2fb41d588ef06920d2c61e81a30466383c98b40419092212c020812916d6308c03a869d014a0a7426684e30bd217bc26d8db518022e243ab804306f2112454e8bed089630f435588491861112e31088ef037a1e8c74a865f148e29244f5833b09ea046c24a80b10b7e174c60944498bde36d45c4837909b6300402187570c4213842f48abd069e34841198e0f17da321c61e88ef037a069474a80af2552292214ec8490252212c61180a500ea112c14e8a2f202608cc2a2850700210a7609488491096308c052844b0b522e2403a804116d6213414e80e303521124600895f1be21acc2c1858b1ee61d0439c834312d22b8c61e875716d618840588d75119223bc4708bed18b6359c0bc81d492d33f14391925692bf16a45c480430eae1884071837916922aec15e8233068e1d041be87e1150a07f45f68c55189e0bd44768e95148e29247458d4b067642a440d8fdf02321e744b481b71bd9112603a829d03522124094884b1846112c2d48b8908921acc00a8233068e1d0439e837d0fc22a140fe875d17da31546278c4711da1e5c7858a33146228745138df323b2168624a85250925112603a884902520a740d4804116d6112c2d48b8906f230f430f85a1002a1b3c119873d0eba21dc22445a19092212c61185458d7a30c214ec8490252212c61180a5089616a45c4807500820c5c1a785f51a4208cc5f68e0f053a1ce42c583b98a0e005214ecb6b187a06f447785fb043a0de434e87430e6621745238a491a960cec2a28c0100862684123811b02320a7405083b88a8b14447b986930a0f1b04618444b909204a44258c2300ea06ac225834504664c02225c849025201d4052842386ee1d021dccc0116d63a545248a13067617ec5a48abb10aa30f432981bd0f4616f408d90a102da493a1bbc1ab0b160b8c19ac011002a28ba052c075109204a44258c23046202946da85a90bde07760b08740814b2124094823100ea212c611804116d621545c480a503ba30043108043066a133427185e90bde0d3c1a581ab00260b6c0f481eb04120ca462383771442334427a8495094a45e21bbc719195612548bc4335846238ac3a0858b02c23bf40d48df1150a3de4104878083bb2124094884b18460294118807509b638ac3a0875d0ec61f842c58c4718aa058477e8347035237c40fe837d1ef2313c5f681eb0f2e23b48b7871682c3162c0d582e3002502963a187571c56136c6004075909204a44258c230082077419a84e309b6300403a844b17121d5c09488491096308c19a84db180201045b581dd09c601d42258b89008608c40ed8a9d17da0ddc31084cd140a10345a48abb109a21745208a471496364c4ae8d4b13d624fc21184f509ee0ef407185450b1e0d2c2838187086a2f5c2d081e904e20ee41d980a502c248622d0c62110ba291c6a5804303b621245828b491096308c0f582091342092462382c1043e12944cb8c1300ee34542c88c3c8a0f1254424884b1846136c60084e310aa324c009873b05aa0b6c0f481eb041208141948c470f02129438b8c130f2a34542ec884315622482225c23106fe36d410081a71be20b5493c442386ee188442e8a4b127e292419d8a4713d6352c5828b491576308c18b80431aea13d427b8119016212542a281b7037a30f41de8ded125e259c21180b51826188c2eb44239902125c06143bda4420bbc1244075909201040948b6b03ba212c611833509c62a745f6837709b6300431084e1099a28142068b051692))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bce2e184498cc60ee68708c5a814f02c44248c1300ea212c611804101ba037c07b904b070e057460087510b3a029c2fc818989c22a5c51740a79092212c61180f725fa2f5c0848611088e2c145a48041174a2aec34e83b917120dbc42e8a41149233fc6d18a130b8617148498fe313da1b8c33084971bda260c64081bf0316062405343b9870e4aea0e6c4e10e81056e4248c5500ea212c61180410892244c62d815b0de603720adcc13174a03f41dc845b16d62e241b886190ea621745208da3219a0f3477140759092212c6118041119201d40ad81cd18aa23ac4768c3d17da1126224801701fa0ee422d80e100ca05e40bf8701061e11fc215801126161acc9094701846610a4809444981ba037c07b904b0c5e074403381810be61c3435985b6839b056c03a8859119221244258c230082073462d904911c230f422480dd01be412c1c381d1220e05fc241830b009911260588017003203f41dc80e100ca116c22484db0ec6465a22dc3851a6911266008c13174a2e241098ce903c2311a1dcc0fd08910736424815b182601d4058885b10b201045d2884b1846073432f81810b86037c0708a03003203f482589b7063e07ac0f08c4703ee2e241c58d3483c31d6464f41cd9092056c60980750162216c42c8857119201045d2884b184607345c487cf114a0f040bf831d01be03844d989b5002e412c6448d0d1802403c2e28c47092a1d647f641cd9092056c60980751192212c611804104561d940e681e1145e14cc809838b070a03845f6817902fe23bc4528c3d0e760ddc682415b80ea02c442d8857119201044248ba51096308c0ad8bed209223b44778c55187a188c34288790ba22f5c24a83c3063a26cc64483b9171208ac22d88a50f2a1f247b2445b8eca05fc20082b1056a09a41338cc5025e012a1dccba501622fb45eb83c3063a26cc64487cf114a05fc20082b5204638f4623415b80ea02c442d8857119201044248ba51096308c1dc8c3d11d6238462a8c5b089a2e243d1838702b61c043e788a51de6116c80947cf8f2a1f248fb8c468e0306042e580d9002e03f480985f5085610a4985415b8f460e1c5b5844d171221dc43a80b1174a0874118870106863374600804302b603343e78833114a172c55885f306123dec23f483387820fe418e8a611366311c6a5911482b72dac66e8c0100862e9406c8a2f00ce13840ad85f909263dcc29c47a3889a2e240588ba50a921c047f28c7d1de603640bc847c8e0308cc10e8345085633740468c87180232cc66b875916d6311c02181f719bd15261a5834701fe10a42a484e31be11136115838508990ee6424884b18460ee4379c0f70893412c1c391071a6a01321dcc84b1092308c3118075119201041dc844904560e1437985331bb60d2c00b81a708520364009817903021acc38346f38032138406c85f10e7a019c0bc81810d661d942db870c8a670d2c07e8a2e889321245b580411096308c4648075077230045c480430c4602c442d885910ae2e9422485330eb2311c0fb831f20d640044d980e31332279c64485f513aa1c5c266873105ce1e547fb84f68a6720245c488c9077230045b5862301622e9465985330e7a1cec26686f30fda316c38087a30ba23fb43958207211d1e8e6238f6723ed1c063f68043016212542e784f513ce27bc6c98da312ae3da418f8d1f03d606bc81188270e191bce02186d5088e2224342887911e617445eb8a69092a261c27a89e713de368c4ab8dfb1a3e174e88681168a6708cc118808d1c1e2cca224c84916d601044258c23119201d41dc8c011712010c31180b110b6216442b8ba510aa315446f8c5b10ea1a142e88495089214cc10e82330462056c7078a2f0b0703f42f945338e7a1cec26684e309ea201c4f7842912ae113e84e834e88931e0438f84c107f222921dcc4db19ba3ab407f80fd0d6637c477980d9046610a4662873d0e8201940bc847f0ec640ba03ac8491096308c03a8b8904560ee4224844f18b6238446f8c3d18aa188c3b2830b1afe402c662804a889f11241c2822b12aa30f44758c55089b1d94225ccdb1bb511265f6904911de255461e43b9909201d45c4822b10b601045d2884b1846304c0e681e1145e03f405790131a6a0504206838b070a2dac5f69049017a21e45eb83c3210507864248c130456212c6118cc503c2311c120c75f0406327a0f0c8491096308c1158cc51802216c42c88c900822e9425281e101c603dc07f8b6b017a17145018957136e045418e81af078211345f683851bb6120c214830b1be23154271821f82d61d020f0c84910b621640208ba51a6a3bf41c5838516d62fb405e88ed0b8a31545018765136e38ac6de831d1dea0f0c5eb41cd909208ac42c8041174a212c611801b09c233143a0873d18021d7c3b28c4718aa23b45f6816b0bf20ddc69f416b894a03dc07f81fd16d6313c05e8d09247501d642d885910ae01044248ba51096308c11b807501c603dc07f80fd16d601240e6821d068a0d0c1198231011a321c517816b188e078460980bd0482087a15ec8df18a9090624a84b30b8a300450180431b59087e42484930a6230c20f0c4b91fda175c3ac862318aa23ac61e416b890a2c145a48abb03ee087c6c98da30e321c5c18d831f092a153444582a702d602cc2498ded18b614cc6408c4f03c2) (ReplayFast.packedGroup 6 0x4a45c4822b198a319c39e87411802311c3a187650fc207f442e8c55189e291c0b587971d16304c40c862319e904a62fd836b10962124611812918021d5c021885d1aea292405e833b1826046431181bd187904a62fd836b1092212c6118ead0c56304c61e80bd1a9a25c419d8cff1b4629242e28d871c96217424a91ed188d01162fd804110922e940538bed06d601d44258c230bf204a462381b9180218cc66e8b6b1826072c5c48f7d0089072e3b581ca837321242fd8129188e06e45c4884b184617e4115834f043f1d040eec16106ed072e1158e2b0e7e0ddc1a741b9808221245d280a717da0dac03a874b10ba29046c9884b1846215411b81f7039632ac10e8c1319ae0eac1a541299096212461185f90d3a17ec0208ba5014e2fb41b58075160a2d2455d870f18ce2e24094904b19ae18bc6008c13187a1d5c42e8a41148e29246d18e8b142629d481589ed1bda253451581b918aa1d6465987390a0e07065a3873c837327b43ab82f50b3a398c70f8a3f0dc6198c3dc87e50fce06d44a841299092319c5c4884b184617e42fd8041174a029c5f6836b00ea21545b5812918aa1d4c42e8a41148e33fc6d18d4b0372300466e875d182602f42e28fd71c9506e65b58bed17120eac17a8043135e091a094c7590e7a38ac39c82330456383c1bb83ab18fa28bc7f684b30972194a053c0751092212c61180a7025206e411981c1109206e41158b89043a01d405381291096308c3a187630eb2300462381cb0bf618842fa80f716d5072e0208849174a07dc1b7884b184621744d08a4116d6364c07b8cd71956304a0e0ccb3011a03fc28385f8837301d405381291092212c6118189031606e419a87f70e8106e609487f50e81062e3a087f50fee004a0c4c0ff08560d3a094c849160a2d240208ba51576212c61184e309c2136c600815b1bb62e241b78757025215241a79013070e038c07f8dd7145e2dac542830303b635dc3108e9505ca1d646ba8a410512311c0598d931b46313c0fb8e730d2a1c5c00492ac82b7138c2158429131504a6424884b1846136c600875700822e941b784cd043a08cc64387351dce2dac3108e950086268452381eb03ee27ac623905509e9029e03a804110922e944258c2318aa029c094801701fa1c0466e845b18022e243a8836f02b613349858ee708562dac1a786211d2a010c10e8735148e26844f581f709ea3fbc623415b808221245d28b8906de31544258c2301fa337460087510b7a01d45a48abb2426335c2fa869d16d617ec3118e95008630f45208a47149216746d189eb142613e437186dd092a06e432f854b0316437418f4129808221245d2884b1846029c0948b6b06e216f462a8075160a2d2455d815b031233742fa85f908b630042fd86230d3a2e243a88e95008630f45208a47149216746d18d4b13d6284c81284f70dc61b7424381b90a96062c4d0831b063e275410e829f01660d3c6f6842303b632020c5c1f303ee43620c4c15b008221245d2884b1846029c0948b6b06e2315403a8b0516922aec07180ff031228bc242818b043a08cc115808d171201242b381dd0ea630043108d751d2a010c4d080b90166291c0f681f3190224ac4f58ded13c2166426984f6831703fc071812916d6315439e874103fa062c02481c11d5a189425881dd1ea6124c6dd85510d5614e20e0cb890e86215460087810c4235d425c8fc5016217642aa86590b0a14e20c5c0ff0e8207f4627873d0e86376c662875f085230046238dd719d63a520c4c8491096308c07f815b00822e94053812916d60dc462a8075046238ac3a18189070a33143af8c01188e3a547bf8a40831321243a081fd189e1f843a180e3174a0dc462a8b491576212c6118b8903123de40f48dd704e2159c2c585f11d5a17ec3118c0110ba30f46ba8a41148e167405c8a271d1627ac410878b0a86401415089e3129106264248b890e862e941b88c5516922aec0f5818909ce1d74623821b223a1e5c14a8a19144632246c98a25136e291c51891d9063e31a440c8569017214f42cf418997121d0c62a885518021e043108d751d2a081c39180b114821764692865f156232fc62d415b808221245d2884b1846029c0948b6b06e2315403a84cd09c6138426d8a2f180208c4310875110ba291c4f5815b1ae20d3c5c480e30bda010c6ba8e5f09e9056e215842919261a4a094c0f719ae0e1c0c440a79092315403a8c13014e056c223804110922e944258c23025203dc07f8b6b0c32062c5c4822b070a376c662842919b630046eb875f09c6087c623418b8ea6062a094c4471092212c611845b17121d4c0c58b6b070e0d2c0948fe4831701044248ba506de2d2455d884b184602f430c885d1482292467f8da30676170c2e290cd1b0e392c2a5816f0546252464189dd1306072c6008d751a3e062c22481c08397311c27384db0eba12ac7158485145d056e03a8849160a2d240208ba51576212c611809f01fa116c5c4836f0ea6056c5b58049017a186442e8a4119fe368c2e185c50de643346c38e4b2126152c0b78495187a0a8c6238ded1902125c60084db0c561d7428f415b81fa116c38080af0032005c825838725fa3b9c0268533026a31fc0e540a79092304c62a807500822e944258c230162056c61e8611014e03f422d8b8906de1d4c42e8a4119fe)) (q (ReplayFast.packedGroup 6 0x2f74206843708762d6c5e38a710ace200c99087410e7613643a1932287d30104022816b089209fc4258873184208ac10f8c1d0942103421b842d06822f1c5ee8cdb07861d7c60c8a7914ae29444d88cf107d24b441d944a1808201140b5844904fe212c4398c210456087c60e81e11bb62f742698e2b18ce29bc3a087431832306c3f084a089a7005c020804502d6112413f82371e1a064c08180871096376c5ee8873184208ac10f8c1d00360784272876b1b7a1f847cb879918f6295c52c887f136228a45e3878b07d24b42250c79707ae29e495e8a5704e232148b34289802e021421c92e11dfa064c081427f8456215414e80750942005c7c7821f011210e440292e11dfa376c92f87410e760d4413085ed0bde1d0c3af81e910fe231c144827f10e6232449284ab17b630445f78c0916b2302c5e283c31d321c42255d08f0baa458c06c44a184560772224c041008a212c5ca829d172208ac03a887b173a087c43f8873173e2e345d187510f32237c0ee8f8f08724b846ed925f06a22e3c5a78e951a6649a20eec075024e10e4460844882d70114425804103ba2e542508351045601d46ee8b8f053a2e4430a821f173e23b43a8816b10ba3e3c52088051b2636f43af8b9b10f637545ce44a1845601d469a92e1036e3e3c224d30b0e810776022884b03ba0d441b583710456112473c8bdc889308ac6ee92b916a90776022884b045607743b5829d054611244028a7108760d3c022884b03ba0a74115876b054611244028a7108761fcc60e8f9703c203cc5ad80bd1ae22f742118f98890f1e646f24449845607743b5873a88471e6490b4377887603e41a742a390064a9214ec22b1989077611580451096077446481e1053a0a8c46387410bde0d3a151c22b036e0d3a14ec22b087210b421d8f8f261604a410f8741100600543fe88ed0039078611581e1043e30720f0c8df1f3107761158045109607745f8861503c22f7414e843b069e03cc151429d83ba212c5f881e117ba18541158237008a0a741a3819305472d6c05e821f183a1d4442e8a411b460c741e1866e853b212c0f08bdd04560114206843708722f1c53883c310061854425821f0e821cec60e84cd0e861d7c42e8c191482291c52584a51b2627ac49f871509de205c2284263887603cc1a6421f8fe6486a0f0cddd00890776115804502d601d47c784391bb601140b5822b00ea3e3c21c880510fa21cc39d92e104c207a4144875f24be270c4248c2718523b8c5ef8c2b185e2d743cb83c3017a37920e5c4e1007d06de07f851682d708ac0228075024e10e49858c6714de04a439e87410e861d944018517118a00542fb8a0913b2285400e85fb1baa323c42e4129a4261b14008412780ea0d3c8098517039a00ea053c6190c2a2d5a03ac43b04a90116424884b1846011409380ff00ea08cc643808d0a8a17c203ac1271092212c61180f7008a029c020885500ea300426d8cc50be21d041d581dd068d01d609388491096308c07e80f716d603fc071804500822e940538bed06d601d442a8621025205ac27184e11be228bc1a383ab138631543a8885d1482291c5248d931b4627ac19d8e0b036e1cec0fe8f792022313c0f58937188d06de3a881db099a18841b58b0516922aec39882630ebe0b94623828705123a9c5eb8c4f07861a546f9915522a505ae424884b184601045d28075014e2fb4022812702520dac39e874310ba29046c98a271092212c611812701fe03f43a08a8518aa01142f8858b1be207f462787e10e7a03dc053804110aa0d1c1d58c6704c2311c7bc8df323b21684517412981fa03fc1b5834119b61d0c42e8a411b4604a410f85f08253138c270816b145d049e022804110922e940538bed06d601d44258c230bea17cc26d8c01024e0d3c0ee81291b4629040db885d1d2a186c5b58c3d247e30c20dcc3d708a506de3a1873a8253212c4248c23008a17cc2fa84e1024e0d3c0d5840d0696136c60084e300822e940538bed06d601d442a816b261628bc21982d502522f5c4e2895d078637d46c289cd063a07ac22980b1035e06dc5b5804b07563a543a18268836f0e2c026813682d7004c21982db17ae3fd40f44129881a00442198bd707860c7463783b4824f21244258c23008a17d426d8c0109c217cc0208ba5014e2fb41b5807510aa08cc1158231190e383c5c48a2f0356069461e8757069202bc30d885d075602c452080c919fe1bcc6094045808221245d280a717da0dac03a884b184621542fd804509c2136c2f68c0102d62e243ab885d1482368c0db82330462321c39a8a2f02520d241d58629024e05445eb8f95053a37d2094c12903462f5c7fd80ae836f17ec5d28bed06d6136c6008b890eae2174525893f1482368c27085ed10aa0d2c1a783ab081a04a43148bd71f2a3f3c6fa8c4718aa07ac0f0416b9092212c611804509b6300427085ed0bf601045d280a717da0dac03a8b49157608dc1158d35069e0e2c2068b6b02522f5c1e1816b08a242ac2298c3d036e188c60980bd063a26b44da8da319e2343452083b30b8a217414b82bf09421d44943416b87860dac42489cf139a26c44ae8df5063a0ed41d981eb0162050413880af03d228ba094c4e31dea10cc21a8692808b17ec0208849174a029c5f6836b00ea212c611804501c603dc07f85eb16d6) (ReplayFast.packedGroup 6 0x3154929859d008632c630e8cb084c321dc16f8d750f0209841a58d5e9aeb0b541718843124210a46afc61b1a6700bc68ac8511775342614381e899eb23344d04ced989a1e5c6294ceb94862fa2670ca0b19c21c8c66b8ce991023b1a670ca0b19c213fc2028cdf00260b8c7bb4ce18036131c26187230aa6335e66b8cdf8356068c32e4cd78026026c51fc2db03d1282e4428a3f10fa282c28884ff010e02242228087002e17546478e2d24b2161432e4c8f82e6055a505c087110a022443e844514161c8c1484c85a16a4bba520c9ed18b2290462d42918112021c00b8881046207a492c829100ca055c32e85810b0a38b2505c087110a022443e84450036005c26280670aa6055c5054c7398922f446208c5317062ee43cf8c6f879a3b22634c70308d21c1206fc13b027a05e406f4a4997a22f9c5cf8c3720662d9251fc885147e021c044887d1492111254bd2f914eb0df41964a478036291a534c01b002e19740ab80670986292e28884ff0be129263918089003622043ae8a478462130c0f48069052129064708c3c92d325a46044a3f910a02240438405002e006c264806702ae21f42228a0ba4b219724f6ca0b13da315a505c8cb11aa30ea502c711211127b64678c3893c70e6419649e198b630843508c3a930f261c60c49dd98aa30743508c36935f26bc62a88cf186d26be46689ae93ab30f460985fd184526be4728c3c934331544688be6932f265c6114991932231424cbcc3d1676304a4c8cc4b181e492c61c498b983e1a8461c49878d4230ca4b4c6631865257e1188f04926f316c4248c56924b304c4248c0e92073ad462548f991ce23945f048f391e623e45ac8609180d23e62fe860316bd23ce60b8c030c262d6a462cc17180630749258c1a918743fc6298c5711d630ea460c02f18ad222e0178bbb10a6307a42ec02f1741216e28688598ab2130a42bc08100fe020c426c02f20f9212e14f908090671d84670481780ce01a420447cf827e3d1402647b992363a720d9c76f1af506560d986df032a04623d1c6b70d660cd600983348eaf246c89f47518ab2157c386474b885212023a2c30b0eca09b230dcc59005f00bc426861a8e23411c5f488d118b11c06257851d0aa2124a379c06b25f24bea354c2011c6d19be2d98cec8c5318dc0db461b909218561bb8bbe8b432c9c5d5459f8e721d043af82348a9303ec2fc4545892a340a2a1c05514161aa229ec0d5253914ce3af873a8a0f136c47c44e985be08d2269c4050a3912a636386c5011912862528e8086ef21f45d841dd8f322caa0dbc75d20cd011688e879722dd00be425802f25ce0112093d22d1f9d00be022802f0082049c094c4390876230498e8f8f068a0772093c8c7036e0d3c687931680831b1c36288c3117e0ddc349402f808a0104017887d10e6212442a88c9117222dc45a8129024e08cc84f92e10f420d3c26684db0bda0d443a180f707561b0c4838f5510ba2fcc5208a471a4a368c4f584a107d22e1a250c87d1dc6112474283cd0cbe41846ef444990fa2e5a1f4cb6918a63d7461d4129808a010401788b71172232443e887f10e603fc03a8efd0be60d242fc821d0e6a17ec1a884cd09c2136c5cb8129170e42b45ea8bff10ba29045238da313d60fa46fa89a120522faa1f4cbff170e07ac0fb8c451fda327c24a8fff09ea010c5b4412980820114017887f10fa232445c88b701fe17cc2fd834906a217e426d8b971dfa072c03a8735116a04a452b89b11b0a21741f483cd195a0c740f580b1015e0524224874516ea2e0c3a58aa916fd11263a687530eae2fec5548bf687d32dc43ab8bc2825321247718041008a00bc43e887b119222e445b80ff06922e5c42a83cd1d0a04a46148f2b185504a6361890307563ffc6ef41278082011445a88b7117221f47c786932616049c2b381290bf217c439c821d007a038c07b8b97005e0fa41b7913487d30114017887d16f623242fd804510fa21cc1f48903120e18ac2248c5317d64c945b44449808a00bc43f88c9116a21ec43e8d5f17bd0fa63a188c90bf621745208da319ca291c4f58d4b1a4a364c242804510fa21fc4398849109621541f4875d0eb22fcc32984b90942112477144a19602314c61d8b690b3a40144d08d7513c207b4059892a88930f34742831d0cbe43721f4d10f184e33940fb831b048a1c6438b8e910a9a4ab44ee83e916a62bbc5b443e99b0e010c254437784660d3c09385ef1eed0dae008823320250b2e1e6922912b20ed2144c0f7070e0d3213fc3cd1e55098e0de83d714f20be210fc5d71e8603620f0c1eb011505ae377816a83270e2c131416b8dd21742017c84b02d60104022844904fe08ac73c8bdd008201140b5844904fe212c4398c210456087c60e802f03c208dc1b583d705123c340c98b5b05961cf46de8f97193a3cac1bb807f14ae13546c28bf10ea23a52165c36b0e861d7c3b58c1917e23a6453c428988920f5c1b58041008a05ac13f884b0456087c60e81e115ca2ca454d840d086e10e421d8bc714e2159c40187410e76137c26c87430ebe2ad45f88c19013e1ea453c8a5714b2294452e8a1d1b0a459c7458cf1127e1c5442e81f107660ed422984e909320b2c639402f909605ac0208045089209fc0f08ae516522a6c1158237051221cc61083e9069600bc1a783510326))) (q (q (ReplayFast.packedGroup 6 0x3bd606580ae9aff10fc3558d1b1efa24844218d7f1de7495c1a54d7f887e12541a08a0b0a2213fc2fa4a0b940a3d544c8445b98c221f422180891d8e098416a82db05be10fc04e8723081a197443b8141191e282c2ea84b909823fbc04080ad029e0d2c035835105760f04201838108b639e2000c00114f5116e836845a9aeb2f3c3cc8bd099c3313c3cc8c5488b700bc22d8c5898c3021c7638cde941721f421f809d04c2110c04482e305be3b1c32e8c8f14160064056834b18c240aa660c3c30769318639184950bf217cc27f85fb10ca130c50284070eb21d7c19983ab247e264601789909417110c16f82e3010212343a0443d811210f204ec8850139256e4288a5490af318452a45bb9d8e123c041409d90ee027222dc02f17a62fa461c8b67076a426458f409d90ae3384130887d1416256c22d84451f023bcc670845b088a022436885bb1d9a330422280890da20b7c8d684951d9a323c3138e6319da1d0c3b4874108d217bc0e5809d1aea35fc711c8510e2a2ed26bacc47171235d40fb8ba48b77116c6af4469a40e175486d80cf039617d222dcce10852116c234802b0d5a3bd2234c45b19c212543a185bb08d2144473c86410ed232c2234c45b19c216ec36885870b16125473c838919c611a43a187670ed21d040268345027a32c26cbce23171932c66cb884f17e230645bc8c21183a305c5ad80431e9a1c542ce8cb09b2f308c61e8c0116d631545c48dfb0b3a1814634cd97204916ee2149061208d116e2148ce10b7600ac7bf8c690a2218ec3c090e70cba3f8c22d4c6999c24124763857918d13dfe3118f8e8b77398c2148ce11efe39e43b390e70cba41246478fef011a1cd4399858d0ab216ea824d0830cb93dfe2148ce1081a3e3c756930b0c4e1e0487385f9070a197470381411f0a00bc5e98c571efe2e824adc87d19c241244ad84451de63e02841cc8f0ba941ae1be8ae2a093282c43e8ce112b6111404482e305aa3df442189171abd330627f84b1198202a4040495b941621f442b8ce104c210a44ad904920c21d8473c506188521af4313884ca0b7245c67150498ec239e4823c6bd261637c42fa495b8ec2338473c842912b53e3e2f985f11be203f426e803e92b74c2c4ad4a0b90fa215c6708261081a110c21f808905c60b7c7c08f8f14161aac815c74109fe3fd2505c08914161b42802c0fd0101282e73189230d3a12543a190051d9a189c4358da70ed202c41a88a0b188a31345f58c5b170e290c6294a0b94163d34814902b0e2a2f349658b9aa05728646448cf314b222cc71e87e31dc140a65e892cb173d401680285e90e81401649b8f4d1cc61d042ea848d007e17bc05880cf06960d447fdc02f1fef2f4c9658ba09f1f1d84670887d08860b8c16a8f8101123e3c7efc6ab1cf13e3e7be88430ec22482670c08719c13e0643e885704c21034044808505c60b7c763865d191e17542888f8f1fbe10a47fb8ec70cba323c2ea8f811d9a3c127c0ce630a22050424a87430f0223047a68f9907220cbc19883c103d63d3471e8a57143a1c747c08c429fbf1444647840d087e3fbc7ef8ff78e82188c7fac48d09c93fbe766864110ca0d2c7f1c0ad02053f7e0a087810e82123401f80ad1b6a23047318f4d1f3300bc5e982cb17413e3e42b8085191e175416a82e3011221f47c784291f323df4421885f1abd3e3e42b8085191e175416a82e3011221f47c78f998c723e5e3118e789f1f3df4421885f124123e647c8be711d230da705cf4d18922f446208be71c16494a7bfcf4d05953df628785590b692bde2638af70a222af27bdc21705753d963b491ee9ebb004400e4f538c1e305a77ac3350022212483e484d80222132630c85314e1215e442885698bf317c5dd835317d1317e62f8c609de71aac7824ec991aa30da475cc55187a23ac62c4e998ece3a6242bc8771bae215c0d18afb0a221d9c32d8ea78be23a0643e8e7890af3a0420282610cba215c3b38e8110fa101432e81ab0886111413088571bae125426380150d7a1ab43b08e631d3a01ec75385fb11893a9e43e865d0d7a1ab403d8e9d1cc6162c1c48ce30ed21d04234804d068a04f447988c5909e231274ecc471826300462d8c55164e30f242bc87d03563a6400a801110ad3a6635e8e78922324444214e79805e3a5462c42bd857a31644668c5088cb119473c4c8f8156323a74ac84f183d3a466298beb11e230ea62ecc5d118626464c88c569d030b7c1718dd70e8139e6231870c9cc726bc62d8c5311b230ea71ecf4d112138de43b887d1dca316c5f68f671bf6382e4a292689bf73da462d4afb898e132c00c8afa9beb143c2ac84ca9be74614382440780ce01a42034dd789fe12342634261910a09826eacc5b18a6236c5f54a0b988e2e9462a8bed1ed2251453c42619416338400982db0136098439181e8857b232c15e4dad9842363e4298bbc99d317a42724ce18356068c674865c84c322041304cd785ea2f8a130c2e304c213fc7bb426194163b1c43e82df05c60214670801b002e12543a184c500ce01a42ac8cd702ae07ac32e88771eee139435585ef0bd2175413087610ed2086c65e80d5065221ac4648d751b1e33b67a68ced1889363e6bf871d1b0b21445da4d7f9b2628c44288bab176e2ecc5dc8daf16dd35d66238c4f1802316c61e8b8916d6) (ReplayFast.packedGroup 6 0x2514914407d8316027424a874300fa21f415e84ff149621f412c876b04593176105832c95ef1aac2f8422d898a15647cb90e7045909663b58a4b10fa131457b82591abe3c3490d838b0ca109662ea8e7900ce1b0435e8d5f0b5209641b58ff295ef21f48f74a4b8ed6131a03ec18b013a21f403e44ff8cbe3a9a116cfdf240901f6116807d0f0213fc2888e79149617d436086bd0cae37c42ea80a9249e3ddc7bc821b00ca03648258d5e8a2b1614763422d80fa1e0427f85112552195c2ea9207019e08b420287330b160d3c1a3880700760ca47bc422da19e08b430d44059c5a2ad2116ceff1a2901f6264806924fa01f410d8e790e661e0427f8511149617d436086bd1fde3de401d90131abd01f62028d590f0201f47ef850f0a22486432e87051be6247c23b80170156145203ed27d0e6613246ac878109fe144462e858b100e021416e86d10bea01f400b80a9250d01f624a8937057a1d0c57b81e903d6357c116837d06a238dc03e8e0b005e310c6758b8498bb019c2028781092a19745258e0718ba0d3c77f52a98f024a965258e78a4fb1e0427f87410a2249f473c85f501fa357a943c069042a0ccc203906b1abd49f655a82311abd497e5e0841b174d49660e48f70a49f17d40548abca497323c1995245909e306a116c349068e00ec1168df0a35b08cc1a7418b90fa46b404e818aa44330e45b38613181d062e6af818b1cf2486e35e86c10bd60dac1a78efd0079062e73c86bd0d820dac55e82311dfa17bc0c5520d827e2b9c906813a9bf7311c6278c5b1bf6251475d51efa3de357a90cc5110a1e1c0a909c8511779481632e8705033241228fbcbcd082a2f8a8f7d0e7098a197403385591c0e0d3c77e87350e6608cc01e858d02a600428d6c87d235a39e28f6cbd5082a2faa8f0cbcf082a2f928d6c87d013a357c52590e7098a019c2af865d1c0e17e439a834ea32f07dc5d151798ce2356203ecc4b181601f461a516fa112224c75d8ee09c07380c5cc409d910a02728a9c395065d44fe977913f0be9108e21185f0a27f1af46f85135834e37c288acbb70f322ee204ec88101393ba62e48ee8a21f213c5e35099a12642627bec9011b4937565e98e85174135d66ba8dd5186e236c5f04dd591b223745f34d75987a31544788bec947f314446c8c388b7719dc035442383561af404d85bb002902762118657013911165008d75111d108e211809d147e006400d848d096612e4887875b088926864d08dd4888b21dc43e87230abe44542224a019d0a2e7c65f8b9c888b1d7c73c85f9034e28048d6844501361d02500c65f1cf223047be84950be248fc2fd802f17a62e841e68a009efb39e47be85f8a22b43fc34d9135222a10fa89ace79247e17e41a08aaca22b478497c80db07260cb2500cc0f170a2d9c5d080bd06da280287fc18103060cca51fc423013a43fc43e875b147d11160438444947f357c2e487231cf217c42f984e30e6a069c07e803b147e37c2887c759084544365e380e916a543fe211809d21ef1d746b646018c3218045ad50d9981a301c4788bda91db23b487b8c5111ce2fa2476cbeb18ae23b462950b5970a31445d081dd17d142b61c083308847220421150a1834e068c057807ea13b0f3484cce8512b20eca849c3cd078e2e3a844cbcd1a9e2f8a841d0830a2217c2841c55f099617242f84423813a195c2114f7ba5f20cba753c02f1fc5108e7538767084531864918da688473a9c630809d0abe449421185c910fa19ec94f85cf0ce2131400d876121060a4c3b48f7b235a3d927bdcce320d6119c22f8f7aa107110c21f8923010e21ac403833f0e8141b68368c3b11ba2faa836c8d1119e2f82753c09d0abe449421185c91d4d318604e855f224a3182222c08908893f8e6218c57249a314274cc90d19c5375e486901c92230c244884423813a157c2658d591bae21f421181ab18c23a6400a4c6185be16ee1718740884702742af8dd7099614443b38ea6813b220404e4261a3960cca04ec88510ee02743ad809d0b7621f4211826120da31846af427f97a6312c62b8c5104fe2e82630cc611fc610a425c8c611fde020c73c930b242541b63ac809c8b7702743ad85baa0c3224c3318c0b1e56303282ec5f90be218d449e45bb90fa16ec6af502b97ae316c802cba519c248a22ddc09d0eb6108c43e8c610b763f8e7f18e789fdf201c3494fe388521af442645bb90fa16ec73c4f998cb6304a15ec2bd18b6315c4698c529f0341745d245bb813a108c13084290b753dfe2a9848f09853df607b80fd0076194c24685f09aff381c32e45bb8eba3184391840d0eb24c2c90985f90be216ec6f88345068203dc32e91850e823bcc32981410afe1c2446488c1005e3e64625879918a1116e97c8332884721dc22d8c6110fa110c044826105aa0b6c16f82e3013a1c8c21184b9097e13040408a0b0baa33a43a04a0b819e033420182bb00d5108e04e875b084526864d08cf511ce2fb232dcc010bfe308a211c87d1cf235fc43e845b04c2318422182d505c6022421f809d0d563df449088430cb6108c460465b8a2213fc25990050be9108e3558c6108860b7c171843f092a108c95c8a0a8847281421f83510682196c3a081cb015e02c40178c4b17d22e842118c509aff21f422d8c6108860b5416f82e3011202743918d7f1cf1)) (q (ReplayFast.packedGroup 6 0x123c00d8019092a12e42588fdf123e1da44918f630e863d947dc8cb0923f3f7c7b187431eca0e2448f834910be45e4903807b1fc733b47318f9f0e2a322452c9005109e2f1c9148b949fbf1b04313913e9ec7162c4034e818d5a1ac400a4e238ece0132684cd851baa38f261fcbb30cc62eb24c8cc4d17fe30446229321187524de7118c34918b3a7422d88c4924b33b45328a63143a349438a8c45188230fc5cd8f9717c5247e67183891f72189c7ab834891df41b462d8c3d11d22fb241dc76104591abe00c85d510d605e4951812b03a5167e2878bf10c2e2d6a287c5ff0c062d5a116d2fd013a1abc43e822d254a21f443b82bd1102221424a8743260a143c43e8877057a220424a84b911dd143e00c848f230a143c44088850b3e1d0c24a887710fa0af4982459f891e21dc43e801b1102221432e8019230a123425c84b71076021c0428a0b0b6e201c68c87090e0a167c48f8ee70c9d20ee3af88770e4621f415e893711823a042f8862f005e2f4c6078b85174209fc5b383cd14ae26c4866422da5fa123c357887710fa221432e8019230a123404e822d1482281441d8925152908b697e86af091e21dc43e801b1102221432e8019091a1d0c3ac8765124a12540ab8065042a24dc0178bd318ae312c6218ba10f3e08b249bca95249524965058d191cf1235e8fb8f6323d920ee48d847f10761c22357c8770d5e21f47ef46af910a4bf404e84950e8621f444088d7132224dc3579325096224940178d091fc54c9624a8743260b1e04676802f1abe310c2d48715128a09fa4c8c881092a12cc25c86af11df00bc4c88bfd181e183c61c48d7a5fa21f42468e790d7a1b0400a87f7260a1d0246ac8d518b22fa446e8c3891ab23bc46b88d517c123be61e88ef17d94c8e3cb93218fc62d0a98ec2d905ba1d02989cb9303ee2dda7efcfdf14814c1e0fb8b84a60b08cc6af530190a22eda97ec88500f94bee2c3858b0e814b462799287845e004a93ec28303d1249e3cc89271e5543de3ad90f6a32f465c5c34fef92363cf2148c29118193e5e1eb8f2a9ea72f8c3cf8be4955b21943238aac9c47198c6054d098cc630e2279cd09002501f643b8f9710fa01f404e84950e8649f47a987670ec21da487384c500ce157c2798e230c82189c24a8743110232c2711ce630baa22046768c731fde062e94388511c462ef45c5818b174d4ab61b691909fdf0e241a483470462382a639c5d51102398c4918e3710d60d444288fef18e62dbc5de8bb517162e9c9748bb69fdf3ee406c909b1962197436086bd06d513ce3b390e7098a019c2af80690ec21da424a874309e61734313886506624a348ae8f0489e7175490380cf110233b49568e950d821af455e8fef045e457408085f5099a4ae47b78e2310a228845b78bab17722ecc668859d008613ca95ecdaf187d4ae66768c4718aa2e2461e8c0116d6167430e8c690e294ab6440920719614aa63f18bcea2f3282c0814f5b81123d6a7a9c07d24fa3e5c43e809d22f218e43b3876121ce13140338559110248147a986ad0d623fbc774802b1e0931ce6398b9e9dd33c1477492de9c6f220471b5287988e2f5c62d8c5517122e946378bbea4fb3e5c03e90f78ece131a839d28d080e0cb27e8c9fd0b893e5e3ad807c9ea71aac902457d8b6e021c2be90489dd321841c791649d2b35fc2f94e918c8e4702637c7a918dd37564a287149a0f17f46834a3d91f23a4222dcfd117e23d4c60142ad9d4e3082148cc530cc630da144c333065a0e6c06d407d80fa0a44144867b21ed0a261488ee90abe197c03e8723013a12543a187590eba1d7c6b685cf253e19c4461887d005e2f4c62b8c5918a22ff45c28c390b3a0ab422d8dd5174234cc73c885114ae27a451e8f55070e0a2251ed0c5204a41ca156cc5118b22f4c5c28c571186197c5f484151d2a0ab46ea812717410ab61998331055a357c32b85f301fa0d0c0f48a3c85130a2463e8f96a437224c8498bd7171a25dc5e052199126424c5e58b8d1dba2f028f7d0930a222e32770c893111e3b843cc8bd11a9e2f9a148c87700fa1d641484a69978610545ec429190fa0a446af42938f32206a148c293110221f403e8e810e4602748f780fd00760a447638fef1ef22ad42f785ed209229a28f7d1ad18fe0d3a425c7991e5632fc3f1881b103205bc2a3884a815b02b401d505199a228e2802d00517ad0a4e03e875905253fce8288bd6948f2f545e5866317890a4e03e875f0525282e0d48ff2852721f41498d5f1cf2062436080ff0e6a17e2149c07d013a21f44408a47097e021c2608085100e1c8c18982931abd262e4c58c58880b2f5c62d8bed19c249a2149c0870526139439a82548527021471684050526054c07c8a0b015d3fce0d0865c948f357c0438ec7010a1c8c3ae8a4700fe054c32e86c11cf13e5e118803c9eef0dfc196460d90420a8440c460196b22ddc7ee8bda85930b2460f8c0f0c062d9a164c601180618345ac427d876e0ed4164827c8a230f5c5e0450f8a22143c3824a8982fe2a2277fcfab16613a9e60b8663180537ce6f98bac99af335c5bf4ab58d263ddc55a407d90ee01f2705c0a9007537ce2078bda8d5f1abc7ef407d910201f21acc35906e22d42110c22103d133ae0ff81e894972f447428b9e89ff054c03f42598f5248a2116c7150317) (ReplayFast.packedGroup 6 0x233c609539b9a9e48b458d5369a6d2304a238c47104dd4da65f68ba526d2316a9ccc9191a513dde1078f76a72f08248e453958abe1c9a9c9ce851b8645ea9c6c64727194e461078399239137e605e860313fa26c46fc8fd706454e3e3238ed4a71b0e8c437538ba6ee0d745a75389867228ea9c3c209193d4e161d18868a7070e6c869538196aa103c5a8537f8746434a438c9190c8e21c29becdd524d14dee1c18868a6f318b443352818336074a794c30b04da09bc0f192810432120c15b8f28a6ef0d4c1ab8b54a6eb30245c98c0d15fe2dda9b9d2c916bd4dc652e893f1bf94d965ed8df326ca2eb29b7c6a318e14d9e5f6936717494c169b5832f0662101c982536d856a01aa9b5c0ab02e6036a9b4cc3d26cf480c5b5536586ba2c5a9aecbc71806305c5ee935d16b54d8e5c788f117314d865e68b71171a2f040228bcea6bf30645ca8bdd16f2011460d4a49949230329aec8f120654d6e5d28c0117121b6c5b5535997c62f345cd8c47181230cc5b0841520654d5e8b68716a6ab3d845eb5353987a48164288bb28afb15f4902533b86aa0db45a84f219e424cea06fcdf10022037a9a8d05109ed4d3e03e934d91021f5a9a5cbd51822316c61d8b6917d62e8c9a4d1ed20654d1e6c28c46a68b19c431c85d09ebb004c7ae53438aa216da9a0ce0b15c54cfe2528c00a67b239c934533b96ee389c5ed53398c86470270ec1eb1c39483606a839b0c8248327dbc6471f6d386e67f8e1a858f1294197832d016207ac163533783c600f299ac84f16f129165228a56a66706f408d53319baa4632997c1eb24a54cb600c8100a6570abc15a847ea32b0f1c8ca8c6ca653103c819532797b62e3c7258b54a64b161429b532190a6306a21ec08708794c1615a817500d54bf65d98bad171640245a850058a96401295ec5890b0a124c04152b9a112223c4498e110f520f1c5f3519b8022004c8cd89d89ef70e447bd52a58bb22b8c1988205253d4a8e49b8c4ca51f45bc5238969126e1e7c9348bdb231a2f82849c1cf0e1141fe849889095f7019457d4d0997fe342483f52658dbe187a925cc21055a2f746a78bc6a40303c401d461f97c2353c5e546198c3e186460351f7a4024a7a8f4c17902f60cba8f0cb5316aa353c5b451ab8e3233ec08750278356409a526c015149910961f3842508fd461600b80daa2e72fc43508bf4928b025404886e48d2b1a544a2915ea28f199c3d9888ea27f2e741e68bce8f6b1ed41e78890a107223c9148a4684a3246c0e48250a0ff2f0c6a78bd8a0fb0dcc58f43db883a0f6a4d3c4350866269a824c0910126115a814c01120fd40162a787149fc719cc2b24fdf85de49924e4c2ab13910f6e1ed91e8894f129c3d987148cdf364c692928e833307443374171833205c40e94f6b8ce2451a310c1f724a5029e0538b590c422fba774ca9d06913b2691f8b7c9d03033c2ec4e3790a22ee2713c3c7235503be077803a95f7035c57d4e13879a0eca6fac36f06f22d3a684cbff19632fbc3318bf498e710d4219801295f74a7c2ec46f387261bca4d3c01120f916ee33985ba920717442ec80d50ca1062e4a889a705f502760348e1280fb1d0c24a809d0cbe157c0c5807d0eb61d9c3b087690996449426285c90b9e19ec33892ef003621f444088851cc6240c5568fe300ba37ea556c39515c5240e43e8e63110a220471b89031fc60172481c92312fa32c203ec87d10ee062c04e8881110a01f42468903210639e2481ce790eb20af425c848d0cbe12542f885fb005e303c628890318ad282e5f483d7174126463508c02925b066c91a49259ed63fca48fcc070b3a2fba46bc9b111f5132e3ad8767099523165bf8bf7257a30ca41dcb8318a631045e88b9f16ca07dc1b6808a8da3214c5da448f88fe218423c446991a63b221d7c94524a508b68b98a568317195c04ec09d25fa006400d848f091a08b44408877031619744428761075e11a43ad876710fa398c24a8afb1d3a021c0428a0b1096201c68c87431fc635447b24469a30a46a43ad8df4875f1d84247887d0036221400c9185091a125425c84b1096a0ebc3b4846882af055c6478a9500ca27da234d2ef0cba1d0c2348087010a052c50588071eca0d246a88865071231ca234c7432092190465843af8c7215f438242898c82481a0c5c87d110a20ec34e92fd110208b4246801b0032027446284690da21d6c3b3849509961da47318e9d109601a40338ced0e86085448f84070512062c49282330e821f8445991e111ae28646448a2514b21e2c90d8e3d075e291a48fce631d3a212c6768e2703160a241e08d08909733b44c88c528da311a4462801b00321aac3ad87671bea1254265876900d2085436889a11c4e3c12368c0670e861b4420382891dd2062c43292de8da31d0c713818b155a4702357c395065911a6462808501121a74246801b092a12e425886af0da21da476680b10c4e17d47318ced0b7a02143a1846901ee08cc96f92b90e8245741a883890fc2249445991ed23c229a481488d7144632246c989b714b228c4496911110321674425446988d2062e676818a8d5f231404484b1096a16dc04280190c7217543578861123218e43558ee901a63d5c1a48f048d5f18e4357870c918b3a0448f8fdf0eb61d9c24a807b1cc623127efc6bd0d82005248fce81091a)))) (q (q (q (ReplayFast.packedGroup 6 0x53466258c430f3e315aa67c2290a65533603e88770fad532e114873e837706ec22954c989221ce2a63c4e50e71531647e8fbca98708ac1884d1197d62e1c6228bd51a222e8aa60c1f707864bdaa5fc367169950e61eb9438a97b075c0bc817d0ba94f362ce8a0d14622c2c37186e507e21a8c9e654bb8f522ed2a5cc7492499500e2e4943aa7df500c5a393eea96f03242eb51f78c82481c06a839b23ee19041cd8c6300fa21b2a59c63d1af9380e52b8a5d136224fca598e02a96b19048d754b387ae0c6a9f8c63d27e144166c9859d2209333e3b98ccea9631f5c03e54af89723fb288cc801223152b6272944ca957327c7f6821300d2130a2c1c62d0b0552a6115838d294f336c78654a59216219a0eecbc117a22dc45e78bd503ba2e32a51cbc317a21d545b854a18b021244a26549f8ed208ac1c690150e7a324c78644cb899601f2984d30915c5527643486ef10d9526e3ca872719d952661cd90c0a8a30e64a28549794623ae2a4ad1e903ad524e401949189be1ce2a47c91719f1523674e884b10a22eb45d98bb91756522e5938bb4a91333e478253e7a7ce21a2a43cd77002526564ca8dc0a90b3bf478254838f2a408aa40c5870b161ce2a3fcc55188e1d1c60044cb8ac2132aa3ec2d705a61cea16ec6ed0de2219a16cc2d905ba1cea373c6e70dd2219aa3cd479173d51ee4278c5aa7ff4ffc6225479981a51de6208b651706003c5fd5453a8a63032a3ac4e31311143e28785c0a8e731545c48f0b188d4eee60993bb184551c69df8c08a8df1bdc433545ba4a6516aa36cbfb0fc62fe2a35d03d188d102e033840aa8d30e848605467909e0ab2a32cbed1fce2e22a31d44d0136324c39d546185c6201aa2fc03d007e1cf2a2ec4d922e931d626f8c74a8b741045fc5459982630045d28b8916d6003c62354578e7a1ce41708806a8ab1da4114873c956b070455a54538fc6302a82bd05718795146436850904d9513e1c68f0ca89b1cf45a387388b0316142c08738a8971cec2c4873c99530e6c6545449922a1dec9c6544797ba214c5d44f29922a1dec794938d009551166088c4517fe2e8c5c3800f16d1510e15b8218a883006c7f64425a772308a17ec2fd084950fe025826ea87b50ec393855700d550ee39582b70e4d50e61a98de6a86f0e8c7a254359606292aa19c0bd064150c65558af51672254aa17caa715e22cd44a9542d8ac61f6aa15c3571c9550a61cf89170ef621a2a13c63123314fb607b838f27da3f92113c301044e09b2932c66323c206f493254258ef6504aa11c847107a0b5c186542190a22eaaa0fc79f1739507607f8df0a837224c44892a30f3e25a2a0cc30104d9505e48491dca82b50545f7861316ad5056307861d16b1504e1d193a6a823148428f85590b71503e5eb8ff318264e9461e540d9796301c5f08b5f17320f0c8944b1f963e2d3aa05cbdb16b20d745d64a6994d22f0aa04cc33186e2fd491d8c34a80b501465e54079786488c5b8540581363542a01c08d062150061c69198a6b7304c9ad8c3c9e370e3478d53ff989a2e8c5f58c53008a2e1a823c6bd0d82004c82353fd8f2e3c2a9fdc35306b62db29d4cbe727522f8a9fccbb5176e1e5c5dc53f7841a1cba340c6810cfe35149fac20d0e514fce31893f18efe219a9f7c2d704d94fb604d834aa7d700ec01e834aa7d3219c9f3c3a10c99434e1d090d2a7cb083c4f153e391fa3b6a9f0c43501f235429efd21318b503b606380ed015d4f763e58a72a7b7019c03287daa7b301941088aa8a7231dd49c8469f8e5a01f439440558d3e1a8c02a89f523be1e229ebc3d71fb94f5620b82ed08ad4f4e2ce8e9310414f466008079177d4f3e4278b6aa79b19a43338e92a797206c74f8458a79306d437149738c921dfc4b94e439c862e2a712ce2517294f1e324877910d92b0e3218ac2a4d7198c67f8d2524d62cea9e2c853176d41ee0de907a9e330e7c78c53c39846233460e4f29873e3ca453e53c197da44a45b54cbb922a1de42d98cbaa77f2f8c8948b60a77b211476fcedf107d47ce1d0864923e54eee8bd8b6aa773214c5df4a09802200540098a08a76f0e8c78d53b59b423e528edc77f23b54ece1e191291f2a2d329c2c9090ef64e129d8c7790c923bb2950c55d0b7115d65ed88e9180d15b62ba856d103d199605f86650b850f6e46883da84c723a41315099862e426294cc61d25313e5e4738f96a08f1b0482350bd91b642f27d5c8d107a5108e270842282cf3eac0b3426386d2098a85dc8e521753ca648d8f28a32b239c8ca4405934210128f2c8cf23c94a6647892988317024c0c551638302458a3e7d0d30f9d02963a480a49b5f23646d7519b802a466a007c617001d090600d82409a9b184c6a6468b92361a2a63fc763254124461198c7e8fa31f44488500b8c5e402a928c56324a1321e1198c86924b0eb4492538b888e4e2a62fc31718bd33d64538cf499d3161c67447a38d6a1e8a8efc53f23bd475e2e791d680b30ae402c53af8122024c22c427d814609f2759c6611d6529a65348bf517b22e448198b56a75b2fd45ec8b9114362d5a9d5c3c3021d4d7620a935ca7532f845f293a117b1292620a8a48a74f18d443653a596d62e948198beca74738dc62a535ba6b6311a9d0c79716854e7e4238f390b694d8e9b18b9ea6bb4d745ca539d980e) (ReplayFast.packedGroup 6 0x1ca2450cab111424fd29fbc76921aa468c55888a127ed40c61e190311bed55865d98b8b16a22ea450d8ba6aabb197c8d154b797be106c5d84c5d98ba01aa9f8cbcb178640345e850d58ed234c2346d0db0202175400c868d09892a463bd89091a61141e62a8797005e31641c6870f143a1c543a1947f27e218f44858f0504af433c66e8ead015203ec86a86cf1f1a162c12b8506874f0cdc18b8a1d17120e941d38e7518aa44743a481f71f5e2a4462d53859cda37026f5c641296d1eb66f5861a8f571eac3d64deb89ce4cfc6098c4713fa37acab0955d187a55940fb9384aacb27f46238c1309ce4cfc6f595612aba30f450e8cab1a924e165c485c50b8202f43318b6b270a316aaaed56109ce0c5caae8bed1e521d844389458aac3139c99f8c47143a3154a3f956118b61ea438a556390ea316aab0ca1d1826311c91d8fae9bd7139c50e95631bd651fcab08c5a9bd7304c30b8b6b0c1e30f42738f990bf6311c4d8890b1bd64074aadd55b17d9558e609861716d6183c61e955d17da1d8443855618bf6139c99f8c4718aa1ea48108b892abf1da42994deb92163edc80e91af177e2fb46f58b88aabb556c2738c13188e111c50e955d28922e240fb8d49195555764d893c0aab70f5c1e18c5b2ab321e45eb55578fb2537403555558c725292aa9c21100d5554648489b9273e229443482af04ba11ac186554f803655360f192d6aa971c9c42f88a4aa9307dc3a487a922cd551e4d8912918255516a998bd6aa87347c17780b91905364648b8d90aa8350545fa861716bd142e285804caa7f32041ea8decaa7b1da4434553b81622b8a451d18b01aa228c00584bb0bb554e63b494a89adf13f426184e50b9a463a349c65d1ade053c349822f28bd54de2c08536aa6b36f4633842b1925147626a84b30a3929ce0358d4514e54f968a885c2a68708a417f826c8b4713642d1851ca38f00bc61651519bbe30ba380c4d50e0143ae786822b19b51046174841121d528be3ae87268cb7311c609933f0cb63712391c7230c7a12fc7a1472381ae0194600934316d6541c5f691c72a6a2efc1ae953706664f941048b890086175432f8ab1211e4a7c0bb8c3d22a218740de8f4309721c8c3928a2f10ce02bc49180e3023224e450786df0dca1a747c9858f0be203ec542930b28fa2102a9bd1c701ae0194650553581ae0e0c4998331065e1c8c0c185daa38f54d45df8383238e30c28a8c0d700ca019c46488ef00162ac48a855358b7a214c68b51c790ee2bec38f86390b7a345ca838869238e248aa83c3951f09471e2ee876d01ae471c39387290972082451793b90eda45dc6f1806507060cbc0ba80af01f252b454280890d323f228e3d1c70e4a2bec61851c780ce471ca07c38327714d0e6ff804d252b035c1cd8641252a04fa4dcd2250e4e022416b89b9107948963938f39108e26e62868fe88a67482c08ac3a3073e0e341cc8c31110a48941c6839f186222147f98bed07322e945df8c1307462dac5eb83c3225226b46788853184633040a089b5067634344dc80bd06a21aac6cd947518f2038c60095070c2e08742e185c5022a197c24a933f035e19748fd85330e0a1c9c4129342a44b503c9b492251ae954ce4428c30a42b0f5c17a88e7242a1142a98c8e9088e0c5c503921aaa5f2e9c9148b8a88d311a4475552d90fa1af42f49456a67f304c99f8c46aa5753fc607552997aa2f444738bc0aa4f49a47138a5717022dfc5ba9525943a48ea790cf211819548e1ae8b66aa4308443944f5d802a3d72a8fc75f22ed5476745858f1d71546e5a992c91719546633b85bb2a2f08345544a15802a00440098a14aa2b2f14a05808b17254dd69ba8bc491af235c52b551398222f145d68c0d16ee54461e38b0f245a2252a87c015295954363b48e32aa171d9c26a94a922e93c867908c10aa1308c47158861068d541e2078353067954166088c0d181253c45f787471c6153ee05e8de6a6e34dc46a746198eb21ce2308c61916b218445af4c9d993a31c26f9cdf32157301c5ed8b9321562d624bfc727287650b21e4cbff27423112004cc81001237b44bf82750792051c1db51d580224faa155c2ab051d32768ea94fa8327319c115950303263272a81c22b0a6553f6a7e8be4aa030894a25474da26e31443a68c40a26f3d4489b8b84a9ff2ff42528c4298ef301c63b8c32a9fb2f6491d8be29b772aa4106806a89a736ec26954fba0923a4c64183c508a144663ad944c88131da488c43e788f612041f392f9057205ec20454f98cc64862a7bc38f218145b68b68e1ea9eb0e0c97054cb8ed6532aa79cc3518662e6488e8b7ca9e3247c6065409a812301aa77c2af108153b611582a2a9d708cc56f54e986d24b2a3a6c74d17054b6e5c387a9170549766208c3316c22dfc66b8ac117c538165e58b531c0a2f02754c05924b91dde3bb92da86b30d647548b4ea9cf1d74a1d4c95992a325a016c1bd06ba00b2651cc53173e0f345e8418f831e328c8ef54e589aa124aa71cb9d173e3cac5d1533397662d449998ba8a9c33fa4420512b8c7644aa79ac3051e69537e0268134a9bb081c3944397872e48e2a6dc5811d8e1c9c9ed943ca9b300bc5fe8c510e8e310a38fc71f00f9535e1e68f1095972f645d58acb16e953566e0879921dd40be8178478a9a72e645cf8e1f1721)) (q (ReplayFast.packedGroup 6 0x4f843b08cc90a2a3c146e888852ace4f7c9b89354aacb21445eb537191de55945f68bbf26e22daaab2ca9111de3d3c4289564aad32f6c5ac8c1328164e6c5e255678ec2332444293e10a2a23bc0828f051ba2291c9ef866326ca2f6c4e683c71a4a543e440941aa9c3214462d53658cc64d945ac53e18a2a4d4a98fcc0718ee55042e052bf98123aec605525f910a30928fec45b184230647538c0317e212849254dc391de4cfc5f68bd7132e370c6a741c38162070a28ac76126f224549bd8e330a2a006c78289150ec21fcc39d823505be355c16e88c69fe72ea48fe8bbc8a2b1d8448a8e3319924de443386431fe6139439080890a2941f62528dd49fe71d8448a937b26f241f439c49259fe6249492f51bb978223445ea4f839f062ef287fc0b11ecf396c0e14ef59ece316a72dcc27185e1e7c6144df797fe129462241c3984e30145bd92bf17e504160e186190fe61d8408293970706006c1049023104a3c146988ed1193d070e0e18761020a082439593911aee006c664886709fa327c698872109ca14563fa88e28387041410490230ec24e5c1c18aa921fe23f44128f05051a035c76641058ec2041400c8ef5122a46ec6fb8933070652a428a8fc91d5e3d7c270848d09be08cc326804d0e4e543c0e187d88a2b3bd448a8105104a14526fbc1051bee138498f4df78ec218646fb8e5aa63f3bd447e8f04a3773bd4082876127b2298425c806b0e4e3d0c06b88631fd3176402c832e9deb04143b08cc926f638cc4338d631cb6135426f8ef50c723fa46ab907d11c539365ad8c171c9a2f7277ac1050ec238cc9bd8d631dea1cec83ec7f31e093bd608287611c664dec72d84d51382219c6b1864d046a1cdc16f8d5705ba231c7824adf982a1a4e4298bb0820b1d849c88693020a4dec4338e5b1dea18f43218ade9deb1c842728d57046a512a56fc761272204149bd8e5b10ce2704349864d0a06355c11a8adf1e09355ea3e8d569cb746ec30c4b4796d22e1c5f5907d17a9054e1c18f04820b23f4349876128be04140a98ef501f23c120a9c105010a021c47e89090d261d84a2f939127b21f640358727097a154c272901f0e7a08d49f08153110d0416349876128be4e449ec8cc90da62d1c08287d900d61c9c25e8ff51dee3336044830c968f1ceca2587f700211b4e30c87f5223104163b0945f0196019c47e89090d264e4439b86d307060e6c11a810501120b64057814d029e14d444387bd0f251b4e39b80cb00ce23f448493910ec24f646648d2b065e472c0ba9209015e1b4c9c1878d020a0b7c96f46d389ca33a404485810cba0c3444387bd1ded1a4e3b0945f19663334369944d0022518c5a384db28fa0b6498f87c90fb21ef43e580cb2a6e4de49de88c911fa1a4c43185ed065e05d405746938ec24de40658b47190e374466490f906a2538449e85ef07de221c349865f2aca214472d4895878e225272dcc5b17da3b9461e8b6b1fe6396aab2cbb317522efc5de8b5127362e9a1f7c3ef077d538605785f3029e1b3a9bcc91526f14c7e420883f122a3fa2369c76119664e449ec8cc9010a03ec18686d31ae63bd484a8fe9263d33363b0945f19921cec39e87f30fee4c2c07d8cbd1ae63bd43ec94e119993bd60a48ef49ae71adc6b94ccd8ec21c9c26d8cb31ba24e449ec8cc91fd2508c4849565199a43e2ab2c0fb0c4e218c2f484c300ce07640d681512609538621f888517620eb44288ee2a1ab016c08d46d381f61cdc11a94e10a9114563f687610e4e14543fb87f522ee4f6424684b3096e005439e804d00d608d4499838323d243543698d6b01fe53860d58d50a1ab03cc86a41c381e6070c86ac0d1026942964278c168da71b4c259864c82a703e40a98d51015e337c065855f00d53e464278c3c9bef3b6c4129176999b408c65982090652517c533944d0022136c3fb947d29c1299e07d90a50be5276e3bd8cfc928f2e449658bc28c1b276c4ef895100ae15cc3064511a59614446f2468d8c4e1a3405885d50cbe4864450d56714b9098e31382630baa175c2af84c5003212347c88101035217c2131c62704c61a749778ca70152087c06c848d00ce1312131cd311192189c436839f06a2095c666826318b630ec5b48bbd17462fac0de841b14ce114a131c8a11362295c4da8a1304ae189c4368351073e34c44648ccd04c62aec5828b4917da30f46238c0116d62e945df83d70c3a06f47a08ff10dc61b7c20c84170b2219a44a883d31bd9098e69888c90c4e21b41cf82371c823614548915f10a232447478a87162a2d445d987b30cd2251c13148a184ae189c4368351073e02c44508a9104ae189c4368351073e02c44508e4114ce0c72666c0b1139e26c44508e410162273c4d888a1063a299c548c8511751299e1eb921291432fb45d28dd318b51a36ab289cf10a226c45c58ba91ff22e9a12bd0d5113a095a283c8511761095e45087692826435447a862710da0e34485825719fa24344648a9123463b3424a868d091a131403380d9199a1a7443c887514ce2fb461e8c4716d62e945df8c4f17ae06f46fb8507139d299e6c48a672acf24fcab2c8512ac13626980885117722ea45d387e31b111a362fa85f103521a329fbc06700d2036400b821891431da486a862727ee130425c88a11d9a4fd4106820300d6033455e53f59136) (ReplayFast.packedGroup 6 0x41471080ed0ec221a4464803d1a9e297449f8a5713fa0f1c20a8cc9298a192c28a90f90c3e3744318804b132217ec0de8b231bfa115417389e1176a24ec5d549e187f62dd449d8b7e93232f6c6098c11178a55a45ac8d4f082a0f1c9cd81bd14ba0dcc49f8b7708aa25b61158e868a4b1d8466481050a2a00f487c94c51c4203b4488864b0c3e14944c88c128a4b53143258e210a2a24444f087611992041401e90f901da187c43488c90a4a52646e186a123f9149671094c50a2a24444f087611992041401e90f901da192c30f8869119219344b686a117da2f5c6a78a5713fa14924b6c51521f203b471094c5122227843b08cc9020a00f4325861f10d223246118bdd178e2d6c9cd835d06e62ebca548b788a4b1d8466481050a2a00f487c94c51c4203b4488864b0c3e1a7443488c90bf61a8459d85c317da2dac24a80b1037a214c5df852506624c1419786e5080e0ad4904858f21d61974a85945d110214da30fc869119230f461d861f14ae42944fe8dd10c624c7a325c91101da1d8443488c91c42531487c803d0a2a04144428f931ba218c44418e5b185e223c52b8a1d13fa30145f98c2716ba3a8c25280b10c961c6a488c1051c4203b43b08869119243e42fd803d0a2a3324488896d180e2f6c6088c031ba22d640de86df141a34946a792bf11062f124b6c911020a38843b08869119243e42fd803d0a2a33244b68a951866356c57384a10c3d2b9e28a925e952b1d8466481050a2a00f487c94c51c4221a4464891112da17ec54a8bed184637445b581bd0dbe28346928d4f2a892a563b08cc9020a145401e90f91c4221a446480ed122225b42fd8a9519fe27f45068a571d12224c573924b211245bc6e8901f24ca47844288ff321d634045b94ae7820a388444288831cb52a563b08cc9020a145401e90f91c4221a446480ed122225b42fd8a9518322b9c44285c127ca12940588bf1065e52641e08e6f1c992b9e9258a5b142647f4a4c8e4c952b1d8466481050a2a00f487c8e2110d22324076891112da17ec6e886310b822a544428bf3094a309a54aca95094a2f645ab907b1a112a565f18b6120f642224b6c5fb18762fac6228c211ba218c45b48bff037a1b7c4afd017141d244671094c528f62444a4c85dd020a38840768761298a00f428a8cc9109e54cc6e14911a98a14547c8876119925314488884f17d924463b0803d298a388487c85fb10d22324a3d85250dbe06f49e745eba54e37c2292c1050ec221a446494c5007a28346928d4f109e311c156cbd71d76220c62740eda98a43e43138f05055a14540768c250ec233240828515007a43e4a62886911924a5c56d862701da2b7c7c985fb0bd630645ee8b7900422fc47268373008606f43a785248bd71d8466480ed17be1d840828515007a43e4a62886911924a5c56d862701da2b7c7c985fb109e2e246a48b6b18020dcc0de80430dbe1496507893912da387408d40eda1f24a5c3b094c50a2a041407685250fea1fdc2f5801b002a2b9c3138ae30b96244478245eb95b6189c573945f12be4b5a292cae70c4e2b6c292873b0e724cdc67484e5065a021c1988885152a172c32e45258c4e006c39c873b091a137c2928e1715ce4a942e5888502ae1972292cae70c4e021411a89110b964a92076d0f90c4e2b6c3b080ed29921604a6340ed820a43e494b876110d2232471094c50a2a33243f68adb21ce4a940588885192900f628a81050ec2332432f90cf12660e0c9bd94c51c422324076929715b6189c2928ae7007a021c2f588851102244464a8ec721b932562fd8c95187a2fb45c48c471a92316c5b58c01189e0dcc0de80430cde4a4a64ac6271f3e213c60b8bdd16f200846108c1b178e0dcc3cf91e491ef2da45c38c3b17d623dc5ff4911a2f2337c6a845eba19e0e0c07687611266189ca62811f823e305201ed0cf07060414076852515ce1d844998627252e040ca02834b0fea08c4a48803c8a4b433c156c7612951047e4278c3081db433c1c18e21298a1d8428a8105199217aca549151110a0e0c49982ad023e0d2c6a880ed0466068c22142ada93224cc31a83830662553c57140ed926618d41569151110a4dec46483830cbe0d2c6a8823304623bbc221865d01da2204292803d09221ce43f0947b254625a464a928e8bd7145486783831c42454444294c50ec224cc0828cc921d641cc7ad85eb0d8224441a550738ec2145432f90cf070638848a8888519924c1487581050cba22042c09365069608c498480192a6e01a48395365870604143b09341290e08c40d3915ca6832b8c05493089eb70e0c7ad8eef22ba35441188f57a68200647ab50cf8a2a04143b08cc9219e0e6476d93e319fa388446495732826189c8a8956d110a291cabb936511024a3a9b2ca5d127e21449b28c3caaef145486783991c421d8467e95730c4e55b49f194e0aae7433c9f18f04aadb30fc5de50cf8ec255b486788fd1a624f8643e8adea19f3c1432f956d2ae643e41cd8761020a358c76691a3019e035c55e90cf21ce32cca43957727c155e64288c30aaef22143608e94aaeb214461e5573aada55c63138f04a37b12348de556f90a63052ab6c5152ace21f44399150aad721f4612456b80ae27e42b55567a6e221dc9f05371a6e24f862838c309a03133426d8bd900861d3c2528d00a6e3))) (q (q (ReplayFast.packedGroup 6 0x44a49648ba8931f10ec00a495b862e0f0c18d947127664c4a42bcbdf21fa2dea426c90b105651ba3fec5610ba11de62528b568ae30e0c197450b881a22ca1a6c62709b61d9c75683359f1a5042167cbb724762ed2154cd392086409212dc1bd0c3a1b92046cdd10c6a3c6468d80f704b6142c2fb403f8f4e0f7444840398ebe1cf200ec2a904d10056008884c80272204a6640118026004400a801d14e2271c43e895a803b004c00880150ef2007401f808d10ae29b455a86310c6a18b450489f3149a00e452a91e122321da44ec90291f1628545378ce680732ad43168a4d0026004400a8779003a37c4046803911e223643fe8335071210b41a640398026005400893eb156a18d44f98013002a004442b8a6d1be2023465e9087017a18b45268779003a18c4504859d0072268c4c78389071a1ff481481bd05ea010c3aa8d1f12ea24e474589eb139e283c70f922309ee2b0496c86e325060a9c16783d50ae12ad600a91fc949f1dec689499d8c7a36424adc84f0669215e3138abc8ef3004c00a8011007e1d8455a40df8c861de201cc01500260044426803913e6037c1c793ea81bf004400980150bf62af442b403981be3d740088013002a17ec4268abd14e200fc01c860b0c1228243bc8a4c81bf004400980150bf6213406f8abd14e245f4504899d0c0a29348e6833512b6005400991d4933b0054009801123362674527519ba412037c426917d1412004400980150bf62af4538860b13e63ecc3fe83a320520e6c8438809236e00fc47383d7223227648cd92b4a413213443091e0a2fb21340098015002245f4904886128bd482642685fb12dd45f64268adb01bd339e428833481bf21342fd8013002a004401c8a6d241229c42ff8603141227cc673949901bd339e0098011002a2134536920914e217fc5048767109a004c00a801114da4824538860313e60e3c1d18039007e17ec2ff8a091b86339a3bcc77922f9482600a85fb23fb00440098abca3c30054008801328bd46de008808d0026005401f87430e7919562e88655092545be8b7886aa3430e640764eb3a0ea106c2298457053e4f542ce86e31d661b928bcc3a3235e45be436877b1245459e2eb90f58abe3b3286eceed27bd433e43e8c2e9b1718ac6c548f79826198c62d48e3a77a23dc47140f181ea03c4a43803a9dbf355ca3e87f71dbd428e2f781a92899422660086d514d222145f9507b90fa2fca839c79d21e9405e1ca915d1a42404611893409f2303b41c195669f1712943a786130b3a3dbe634923a9eb7189c1cd929501aa278409d813f121a46da78cc39b1cca3f940ce9494916316743a49299204a27bc4f4893f14664b6445892229cdf54e45d88e6f2af13a1e6028c25164e30ba737c769073221a4a138bf301da30ac436862d0c4e17ec46488f51c9b301461791511d6d387626d8e53218615fca2b4e17a3423e2a6e1cfc9150b428c39e40038006416407a8a849a9f319c270822b0ebe512ca81901328be3bf4808941c9a130e347a24d019232190c78c4c9587424a5a5a3cb2d10fa2d22573c6a10c291c7e38f934493c3190494a91f70a7a481c2af86969323459c95946e19f92138484a875b051a078c12694aa88ab18e489042ad8a2a1154156956b18790ab622a80ed07061b8434e899127720ab24c8c0ed07320e0c28a8761199223f477687f3118e20cc43f843d28c602144718503277a23de2da806906190ab64f086e10d3a115444480ed07320e0c1a8803d020a1d84664937117da311c5c48c23037a3ab46538c0101c618740218119055a25c2370c45501da46d401e81050ec2332447b89e113222fb46238c23037a1b8450682ad9a4a353c15646e18dbe1b8430e858f1ca630024c8c9e1007a04143b08cc910fa2644613887b152b3aec61449919dda17ec43e8a5b14261b7c0de8bde91ef1154076839b11ee26424f0c0ed073611544c8cb6b10fa2d7247bc4550ec2332447b896d97da244643e8bde91ef182422a80ed070600f40de86df141a34946a78853177e21fc5d3464b9dea187e43e8e5a88ab03b41c184550a4b2214283445581da0e0c1cd83510a2a1d846648455240a187c2928f608c3f00f40828761199222048b7452594ba24fc7b788a7124a2c5c548445581da0e0c3b08cc907360d4401e8515240a2d745ef939b179103b628a87611992531471089110c9603b47c98c2f1ba230c45ae8bdf13c22f22076c7611992041428a803d21f2531471080ed0c96187c43488c90a4a3744318804b1322220422a8ef517da311c62d8b6b18024cfc5eb889514ae28744fe871b1c3a3a8a22ac5250ec2332401e94c51c4221a446480ed020a192c28a90f90c3e3744318804b13222a545f58c4516d22ffc6fb91ed037a23dc4b68a0308aa24fc5a3496d8bf624ea22aca03127e214422a896d177923de2fd83c1065e02c42e38a0312ae214447b90eb17792a56710864b0a4a22043b08cc9007a531443488c901da041428a90f90c3e3744318804b132217ec8b78a5713fa2a545f1893b17b12a560828e2101da1d84664803d10d223243258525110245bc52b89fd298a145487c861f1ba218c402589910bf62a545e1893b17992a56710864b0ec233240828515007a43e4a6280ed0c3e21a446485251ba218c402589910bf6353c52b89fd13c22d8449d8b5693c3) (ReplayFast.packedGroup 6 0xcd42f84d638c621dcc72984db212a15fca0849b980364e1a487c4b700d521663ba8e328d770e5496e468b8d1624243b6886910ce1f24393872910f22294778955109861aec246824d00711a2e484876d10d2219c3e4872719f21a2c6a093e7244a358c2358d6d114921364dc8427855e0c32005c4270f92378c484876d10ce4f64005922513720c32068c0d11099002e4878aa1284622942d8800a909b0e0419740cb819601fa3eac7d52a4113ee27d88588d171d843e48729121233e466494290d164de400f87f7157a4cda35dc7610f921ca4393917d1212007c9bc85151c420e9499b82312956084c24682b5055e1864452884d108d1ae635c86baab073fb443483a5206a370ca5584df1fe9488e3aa9222ab030e6c3238d2aaaff1db49bd557d921a3ccaabdc48d1b8549be491887d18093586466875506e60bd41e384151ac249ba2dcc51d09aa16e42bf8fc8861f11f424182d5061d55de3b494129b731dcc53946bb8d760052390c4e50e4236e2ab9c58703520052ab4d4a7071a186aa53c22b0eca529aa85c37f19b616a2a0bc01b25ad20de3bd950b0212505c8ee92ed071a316c4648917122a012c5f68c3d07ae06f441b8c4723aa0fec62782e71252559e9168458906f477448a891717da505c2de877b071a21b468b86270bf60424976804b1192542cab3826f106e1ca2ab3cc3d037a316c1eb92ed1802559c33486672ad1559e61e889314ae296c4d88a130dbe559c7c95569987a06f462d83d716922c1455d8c312ace26d46d189b11426273452b8b0b1e821164161888517ae104c9148951252237b2ab3c1eb195a3b92a85c37106ae0da462c8bbf17da245c8ee5441922a246462a927117d9030e1c48f048143046408d80a101854cdea25873d25ae3fd4a204dcf8036005c99b87330e511fc63f787f1002902361c78fe51a36373c04654ed92163eda9f3c75b27ce334a7afc0171c563d7c2c48806a99b06740cd834ea98f1dac1c6886910da24ae3218922893b24ac24e8c82a92b16ec6165491984a233c6184f3f8ffe3cfa93ac3d724e951ee320839b01aa04eaa38c4e329024bbaa37c64128bf0e8443654518742342a9f7c8090daa2fb46ba9222a7d7021c044844285530bd43aa8eb90f2a0aa29f1c6311e094f3e07694990efe36d42d4822b24ae069c105844324860b8ca28873ea767218c08a465b98aa311c62787970cb54dc661593659d0e309a9b1cb9717be30946d88b5c946b28d436e530d91e24c329a1cb9f169e2e649b18b8f261a2e4298fcc3d17da35d462a930d8b3a096a849c6392526175483180cd819a01fa6c1d1e903a933ae48d90928eef2204816879288bb11746c14311862202149f741ff897e1dda00ec1ff003a33aa95fc4d50962146295ac015045e4b4c40082e49ef308bc7bc873aa56713848e5c5f10d664a92141c0690506472c1df52a58bea428c2f85293a11e4c32941c01524cb1adc2f9925f83361c12754c5d51d524942910c7290e4e0844260806aa413035c34385d4a38b3de47b188070b1217c26a9cb6b0fc62d8a164c6110592354c2fd85f10d56471a308c61124414056a40944c9cdf1d7c91c4d538592136c053c0a716ce303c30b8bfc98bb22043b48d29120231743e28c27186239bc7d04c5da02a31741c8832d1aa60adc3ef501587ea1f1c44087691a52117c2d489011e0a39bc6134ecb83961ce495e94569d03072c3a08791013539ae39d944b100d317643b8471238d240e2fc85f309b6194a3c8c1ab1d9511c63b4891281030e4404185610aae15742b18e8101020fdc1969189040201fca7284930096137c0e58471268600543c8890312272434694479192260724735847c88e31da443b91c684a31f8c6284081810615842b18e811a060e440408225040207a408f87d70f224054128411f8eca0c2c13340818102020c2b08d030aae0e4403f94e524120354195804b023e11c43b291c488e31f5c128c881238d047e1c8876908e234a2040c0830ac2340c2ab8391065e0cb4067820100fe124c08f81cb0eca1da43eb887b1cf101fe03f8080823f0e441968201065e033c8c480830ac2340c2b1855729ca124c2e8804b09be072c9a1801504a21f5c43d8881023d09461c880ed04a21942041c3911f0a4be462e40818106020400a524b911e30ba904c391065e3dec02c85610bb147864478c5a8f7f1fb403487bf1082154444191e10f2547f64408c30a3c3079c8a551d584561d948a551b783ee0d547258cfb201d46d61d0863510dd466e3b083a110d145f63238cb6a1fb1fdc3fa80148c9f1c2438385b30c9d433e8678c5aa10f33b47a44f7589b23dd2821d2e7184540a65ad8b7917e2300c0078c189f1b240467c4f5d8e8636f443e8d9118553cde6228749170d37c643e8c2a9b23309c3a48b7a8d8f21f461646c58d8a1b1c26d94cb002935961c08fe49a2752048514ce7a3d2074a213c7c9084d2af60f18234956b10e421d94ed002929c6a818d4f0456319c64981a706951afe36386be94df0e343ba90ea94db0e746b24a558eea498a231c6b5062e23fc31694751312219c43592350e621da41d28463118d29363aa8d4b13d638ec79b84f4942b0e54504c91910dd1bee3b98ac7097e333c8da85230df642da4f9c8ff10cd27665c0838d176d2036406881108b1271e31694a49347)) (q (ReplayFast.packedGroup 6 0xe648dc87691c66468444288770dde190c37c891900961aa403f89e3260a19724f1c87d0a5e4c92054c39923721da471991a110fa221443b801901521bbc32186f9123218b4982865d0b021394a2b40a9802e278c43b91a1073221f4ad089f7015236d49918bbf1d3a509c783532393c6005cad089f7015236d442887691c6623241cc91a110fa566c99155a190ee21f48d087691c66248c464839908be16a478294272919278e1cc91b90ed238cc8d0887d10ee01a410589e325f20ac4491826f2b3f190c0254a698fc629a49d0923b19f65032524cd7517ce31545248bd0a6474c8c5db4fc797da30f45c48fc71801567643e8f04a6472ed45d68bb917664c8c5d5559ba84e3c12167cbb9059e2eaaaccc38d2415561660688d9180d054e428815317695326a3e826898cb0e646325325a64a5324a9b557d89c21ce2992c585100e4c9404294a0880305fc15a832b080155e67669592aaeb21445b7554b874654f28b6c75505ea1e5c8b6911ca41f02c4907519d83ee183c8ce548b90a22eac5dc948b1779552662a8c5b1802311c3078eb6a6c31db477652a9a5524d82a5fca792a92295aa05cb7d001e30ca9d5cbc516a62f0c5b8800f17994ea6a0a90090b821de45b053a5810e072435b92349a23344462941d383a6067491a538b939a42f29bbd32916aa52fc5a75329a6520db41b48b72a6532e3c1b98b6ca64f2e8c5c3800f1889074e91a8e4503a548966298beb16d230ec9868bfea1132fac5b48bbd174630ec608932917a90f2607093a92112314c62683c9187542267018ee09d672e7cac28b9a9d4b42245f74df3a7164ddc5c74549a7e623d48704241844a3312000c879000102beacb8807010e3a92000d57d0eea504c4e382570016000439e8fc928aa319c64c9589009621d471095970bf202bc03f8c9f0a9207ac28b88772af2368cacd940b01c102be752808710e6515a000c0af0eea138c74b941309b6012c0058311071a271c0008bb32ad655d2000c00b04ae1dd44e3941309b6138464f81eb041e02bc2718e9700960c441a8838d01c2090400093271be6392c5c68b8b081e3acc43e885127493ace7258b969be72d445a793ab16a509060058775138e35d443e891111e230aa000d59909b650544da833b0002368c4e68a13001603841208bd116322b545e18ba716a62f240de887d1d662f5a120c00b01c221cc6d189cd124a4e94428922481c32f6c5c990d9178a0f0c97a8df2815f136c12b877509c2327c10781eb048201fca0989c7045608a4126930b2a7a496c7a280fb11ea21dc43c889f113a226c49295952a9655e42618da312ba019c0708bc9015e566c0a08cc11725566e5ae8b9728562ec2abcc9cd2af24892accc9112b29565e2548f62ab2b2a445f654f997d62f6c5f088ef29f15646ac98becab1f2d4c30e8bcaaab72d845a68b551f2a2d3a6cac87718091a2634483f880171d840054d5d8c8e25f2484d0db0bad143660a8d95172d054e5c58b6f175a2d440078baa818714345d8400b921221cc43381530c4e03e443b890910ce054c313886900160e0c56f400b9212219c0a9862710e621a4061890910ce054c32086390c4e002c43c88731f3e4a244278bc7182e2d6c5ca8bdd1b422de2345d54318e1054e484886710d221cc0a986352b1d054e484887302a63b6c7c841539212219c0a9862d2b2a21a443c887710e6002c6ae95912ab60e24345555b984e40a46128bf316f62e5c36d8b5ca0532e4c5ed8c0716ee2f145ac8da19f2a368450d4d5d9a8247746188b5d124a2e5c6028c2517be35745e44153ab2a2424434835110e6002c0a99029174a308c5b58c13267e51648c08d412ab540a6484887301f2054caca800b109e40a45ca4153921221a44398152ab2b2424433863110ee3e849445593909e2f72ac8c00b0c5a21cc9ad558f871e3c12ac6cb55171e003c5ed556197be10545e44acf93622b3a58fcb99171a2c7c5c7551b815e01faa6fc62d1e094896ab08bbea0732e9ca8d8bc481f34774782403b81f200ea6aec8dd2065216e31885dd17322df45fa8d5d17c236345e5468b88d614366028b97184e2d745f991b716f511ae5c58bb516de2ecc81c8bab0db62eb212ed4df0c99002e3b6890910ce1a2c286876d0f921ca41578727121221cc005886904ba084c426801b071211ac45285c927c635b2345c50d0eda1f2439482af0e4e242431c8aa1114a002c434825d08d6084ca11801b10b514363e489090eda211c393800b10ce143491286390dee1a2aac5c2e105a620fa426d225109a1ca2ac4c6310ece136c85f858b2549534e17a880917221d54a695585972248ec5c9553f8ea24492722d23500ce05f472244639706232481f953f16fa18b4ac28b8711ce23345b98b892386456c5b6913108c5561e3599474ab0b21dc5bd553f91b223945c48873170d4f760e8891b090538063b793dc9acf0d246b3819b1b0532765c0879f16fd04b60e88f7102591d2e181874a950b0744322870c80bf017c761953f06451de63bc8b58937b2a1439c413382664c323cdc40f137a26ec74589cf1c3e38043cd8c9caaa3311ca90c87d184d50465ca8b970d4221f45d25387aa1a012c32689191c4124f649e94db0b761972710c399041e547c13782b31c4146ce31689f29de321b4434862d1245388610791b29bc7) (ReplayFast.packedGroup 6 0x21445dc8f07005e314431685ed186e3bf46a881cb173e31f45258865295651da0b0cc55109e307427080d910a22ee4783802f18a2125426390f71a9e327c0f581610bda3bf46a894aa82c303646068f0717f6185c62a8851177200bc6288d2b12660d445cf80bd14d6392a06ccc5510a22ee44278c1d005e314431381610eb60dac32b8fff25de1cd410d915d043e4494033855f01b2175210dcc55109e30740178c510cae4bbc27188511772329c07f801502c20dac0e587351ffe189c1a0815b05b621ac0f4821b2346087c44e8205211e248a10dc16118aa00bc628884f183a195c977873510a22ee41b581cb09c6329c07f801505b607a40f5815b17ce31cc1a0876917063ffc5b2901301c61384398875b18821d0c3138f0717f6125489290e71532086c38c855f0ab21e4c03e8ce7144217544438e83067602c461b861d1df1404e1a88373068e056c5f3465798aa213c60e86570d7a30aa533c1f706da40044cc82448caf31540b0836b005e31443ad8769109e3074313885117723c1c5338e810bea03fc0178c5118aa213c60e81610eb631043b48b8310a22ee4783836b14ce0054119915d173e07dc7408e6116ca0db43a18627043e125438c8a23136e0c7c0588ecd06364b7c32b83890d9e2f9c4aa83d718a53a060e585ef1df9299e31381ab0136005417182db0e823a0427085ef280a07a49f6821b043d0dae0178c510eb631043b48b830e86213c60e862710a22ee407e8ca70bea161c39a908b20260d2c5cf815b03560d441c781f720022f9c00a8b65139a10cc5e88a1b186e1aac615416198aa213c60e802f18a2189c4288bb902c203f42fa8ca70b0e21b41c68b831e0e2fec1c78b6500860e245f3835112662e7c43384ab06d61adc5338c37124602c430e81bd10f2469408d44ab8356518a0b0cc55109e30740178c510c4e21445dc9471254a072c118873b0956329c0b08efc895731544288bb9109e30740178c510c4e51c495281cb04621cec270886d071e24cc10f838d17063c1c5fd8b6500860e245f38351173e219c07180ff0bde07f48e2821b040e12ac61b89230c3a06f443c8119234b2f4449c89cf1435086e262806904353c1e6f88f0718a93dee1eb8edd1b922b4a783c02f18a2213c60e8ea58ece036a525cea50ed2292a752cc2b1c4b18d4a1b8df39102098a525ce25062e303436a8b65017a37cc92d8c531cc60a44752804b185622146518a4b14ae379c4d8835728662ee4765c1eb22ad3a9671294269be70c5c36a8df29c4b0e349d14df3949237a64428c2a9b9b095c5344c9981aa4692632c87d1192398c4d08639268a0e7c03e886e95cf19c431c86ab282633f46424a698c4e34c443689f7873e248a131c0af10ee21f43b486a904c6189c31e8639009603ec8d08e330732248c2338f04875f313c6238c5b28fe0ebc494446787f6119c2d448a196be0d5c5d940fb815e1aa4131863d0096189c3b488a1282e03ecace49e3a1fa1cfa10cd443043201a49cf40fb8ed20e3407d48a184c602bc11588a0928f37cc5a88b8b06d22ea2183c26d04d6505c18382189143189cace480797662b9c5d746ef97da2e9477a8c7a84c7482c1c6876904c6036cace4263815e1bbc905838d23721aa43b4887d04c61aac3388c848ddf21f407046a98c820e8c90545838c6a03d46f440af815255dc05740dbab1236da057c87d1e0a02a41d1876921d502a6057942910fa221405480db2a7202bc3b4887726f223bc9b4934b11424a3a07dd15701f60fea06dc0a90ed221f406d804b1e0a0e34115915707f6505c07dc2af0431036e43e887701b6232400f88ee81b721dc05480db015e21f444280fb0203190c65b40fba6961aa47d2884f182e2f749018b9481b71da443e85330c864da2057c87d10ee040405780db298e3c1206dc0af0202036c43b8ced015221f444280fb1c4a3e7c7d286ef0b0602f45f394e917a11bbe5b586a9909e2d6a2c1c0bd0b06180e25286171b99160e5ec8369128d03ee6768c4518222da46298c2117462ffc6fb86031b9902be08080db015e006400b887701521da443e8885079218b43558c791b3614cca3a8583009603ec00a822928fa09a40f5821900d2019429b8e950cbe484c90d951510a2295c5dc8bb7176a54945d543c990ee33b443e8885124629249b49359269640fc9478a5714b2287474594091d4a16743a3881928a63e046a992032075055e48c8d4282030e7c6a1891901b621f4a9c8f05284e21f443b948c81b721f443b88c91a862682057c87d01b602bc782876910fa527c6de8087010a201a057c01b0ed2072cabe94550e7a08ac05740e1ab323c1206dc76910fa01fca80822519321cec40382d728c2021408080e109b6036a070c87710fa398c3b49501044a1cec40382d70fc202a44428e9d0096212c136826929520d441cf81eb01c20f24524935914d224da080c07f044a1da40ab862d198a366c0258101071a09b20abc07f10fa036e081948481531da443e91a123720e6405486ef01b65204a9694570c9a142426a86a900fd036e05480db10ee21f48d087691c661bbc491839902ae197498789f7003643ac7bd855f1d963c1206dd1a10ed221f499289e300ce036c4fb415781524dac0ab89f798ca01fa0abc0a90ed20e648d0887d110a006c8758157010e3c140e594568ddf)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f1a92ac6a724a94ede2529182a7372f0484291bb940e2f5a842c4472376421446d913780162f4224ec7170e2a07c424e50eb8f8e488228bd3cf00d50ef61de85170e72533c9854959a452256470946258c4a419a73bc5610fb516262c486c718b1346603f85d89a2b02048bb458998a2229c2c494d9226e39e414e8d148f23136c31591ca8b131d0c453858918a22e143aa8bfd1a3239e46af84db1b6e412c39e8e2b05c201243c8959728ae17e42bf851d01b91e4626d873d1b6e0b847158e770f1e03fc3c887290e4e17e41a4832909660694a8d4d199cf2357c26d8e2b1fda12cc06e85f9202a346461645898b12319c68a4589a76e229c2c484db1cf1162645387432736229c68a82371b7a133c87585891cd60e2ca309003a0060d3a9e7d4dd01914e6e6998c5117fa1d545c294d90e8636f49cd8d4f0b1251821dec087077a399a9e6c1a903f94ede4408c2ca74700ec0a4c1492a354e6e3a18755099e1cf2375c5b70af61acc2f842fd8d06423c37486eb05f94d663178ffca69721f4439915110f633b444b8a5713fa17ec2e150d5a1aa170a992cc3b0b3a314a991d271261a2df298dc60527994c3e47893d2a613239ca934e03928e380a95ed2ed279d4a3e2de93e492b7111c4ad48b191b222c293ac8f1280d488e444928ea33f23a48cf5215919e4e6a8dec367242940c61a990309f23006c8de4c5da34231722fbc36924e911a643e8532805b1824016415991e2488a0a8d1a11f21033e42a846880ff033c03f414d829a01fa0a4c14900fd03f60a8807e81bb03f403f40c5818a01fa064c0c900fd031e063807e815702ac03f409f813e01fa00cc01902b1005e00b80dc89bb005c0ac4103802e040a254c4dd25c212a226ec4dd0bee0d2407f92e1002917de21d809a89bb021c2fb8dab10fa4af407e807f09ba145c7e491c6a57b021c98b45f79aca03dc68d843b2635135e26b86330bed2d965b28b55169a3f3c5a9521781a61a1c25f85daa41b30ac61788cd1861235ea0a9541180d1b365cb8c2f17622f7c46b86cca34b3c3c1f850f798762fac0de8b68a15b17946368bd8a117034c3208136a0e31a1c849505faa262f6a7a7cf4f16aa2dcc1b08ba895972b2c5e15013841207a27e9c70510c61c227add44116d53c1e6158b7b18622d745e48bdf1ac22fca6f4c4831bd211f277cc8f718793bce914914517253a0e33190089c132f5c6098b6b17122e941b68e0893ef482c4fb8cd28a132f2c5cc8c3b16be301c91483cd017a295c96589b106a20db41ab94331a562df45d981eb14e2319c8ab85090c990c46a2583109d03563c5e1414f829e01fa110c203044139de00a87ff0f19392e36a8deb9be227726f4c2d52515360602691e29a27034c33e85d4820f03541cd804d252a041c2b5920d098246249b683308ad715ac72c4107a8f60e6c3208def033637ac29e810699cf03548564c7d8c8221b249ac35b126931ae6f88c5497071d6c7cd8aaf99a64edc3ad90530c822704ac18fd3266d292e324876710dd2586320886a926b0f5c73b46579be203622b5c39b0c6a481c7ad86fd1bdd12866c0831a877b1384952421f8cbe41c20e5c01b09c2370a06cc02f18a231544278851183a2ee406c8161871e18d47fe8c6b02c206ae63e8e8082c318d463584e31ffa06ac9f640d981b231544288bb9109e30740178c5102c2072c10f875b059a0dac07f84351ae629221b5d463289652041b542cd82b610ac1de41cb98aa21445dc8161039610ac4278c1d02b600bc62880d9181a3c1c5fd8b650c2e0b343ad83bd8e7a40541b5c345262d0b360178c5118aa213c60e91c310a22ee4a9c838301b230347838bfb188233dc16383c107ee314c731829109420daa0e5cb651e0e2fec62a8851177200bc62895391706010c1c1816101b2303430b8be706e60ef461b82cd037a0224042823305c6501477980e303d604644b88e971b26072a1decc5510a22ee44278c1d005e3144a9c8b830706058420680d9181a3c1c5fd8b650c2e1b5431689331b4e34ac3a188c91216310462982c707820dac7838bfb094a0dcc0218617167a2abc52b8a5d143a24e44cd89e9127e258407583bd0ad50dae71e888118550b3662a88511772213c60e802f18a205846f4844301fe32f43c8873526f6417c49141cb9e0e2fec6208cf71955058606c8c0d1e0e2fec5b2861718aa21445dc884f183a00bc6288161039618b461b836b070654e46a8915d18fa495c96f8b8301c603fc118807f2516010c00a8d8326123f243ad8211257a4dec24a84b700d6131c5f382cd06e606f41978119016224d44b844c787ea11e21b5cc55109e30740178c51039618b461b816101b230347838bfb16ca185c4288bb9173e087c05e8a4b1f921d6c5c18e2b0e7a010c1b68fed046612542e28a0312ae26dc08b8d1f219a038c0de85f917ce3d8c1c48dbf10ea328a0e5c16101b231544288bb9109e30740178c510396087c2f885f50eb6344a0e5d1b91266369c1c1875b18fa5424984416198aa21445dc802f18a2072c0b0893304371cd48ae416183962d940b080d9181a31540178c51173e02f410f875b0435087e0178c5118aa3c1c5cf80d9181a21445dc953928ed086e5cf8851177200bc6288d2b19a61c9c1a8838911921e5444d8be7242e314a0e5cc55109e307427080d9181a) (ReplayFast.packedGroup 6 0x4fc445585e483d34d148478887040a0a140f44319870634ac6d385d1126622745ea88c9028a03b4708888f14ae266c7a18b5315b62f0c8dc8b710086528c5e88319043a1cd424986590aaa1a5c0158bc106e638ea18ccda712660e0c1a38cbd1172069c7f084e108464bbc3a086e90d9107761a38cbd0207069c0814145863205145e286390a8e07746d389330eb62f3465b8bd111fe2f5cacc8b7100562f0432f85d1092a0f6a0eec145178a0c6431c85472b322dc463481dc9c37321c1a74c69828a2f1418c86390a8e56640158bc1196e2f44439890b17ae334c43a9085255107760a28bc50632151c0158bd50c7232dc5c68bc117a208dca5f8bcd0eb627cc5eb8bc921f62204a518bcf0fc60772523c60b1fad151e18c8ba70a8e23fcab24547974e05145e283190c7232dc32f801f10ce21ac5e187430ed20d445b88547020e47045a98a37178e443430585d1092a010c90485d522ca02c42c79019022d28de31c91c1234648248b287ab8ab21baa2a3c145178a0c6431c88670ed22dc4435835119a62f343a18cb717a2197c5c68d970a8e463c8d180b1092a0c7c4d98c89223a40845e787a92881151e8dd8145178a0c6431c8cd3171a219c3b48d972a262f1c0a28bc5063218e4433876916e2334c5e68743003e2f0c65b8bd10daa2a2c58c8e11297e23344c88bc107ba05bc8998b530c1642042a5854718d2408218cd48d06322f445e4803d0ec205145e2865f0b26189c0b08c850d82411c87e87a08c1b443c5eb43199796281c5eb860d0632199ca89460d8cd2544a2dfc7551d7113be31e896e8633544c18c8bc11ec205145e28bc91112202432f8389221e189c8d18d2b269e21b218cc145178a0c645e184ef0b322dc49768f608b33202411b8049069a443a277c145178a166456d43e383c6084a18cc4e7179620240a28bc506321aa4a5184ef24ea1f8c5e78447114e3d847dc887512450c662778145178a291c5e584e7114e20245a98e81146e167427388d910122a2c58c8ad516e2528c93a8eb900861fac18c8a1713de1eac27b85bf0c1a12b218cc37300860bd40de8957067224fc08d927115824a4418c888d07c513be0a28bc51796167427388d91012197c5198a39147627a4509893f1d26386c5a981bd0dc61a743508bc9178e189c8d18c8525de12548dc84cd294613ba749c4e7088e2f2c46c88a7028a2f1474086d90c0a1aa45e38b71009a05842b582f5174e24949fd8456948f139c4048bcb0fd2291c74994a324ea2f3451c8a1310a22e9c74a85fb1d020e3c6954e9590a22e9c46c884f20ea2f1c0de816116a53a4e5b886a525322d4c70dc851174e05848874a47914e202451bc7691b9a443a0a2c5bd028a1b54a808a468f571a9c9e445bf8e8e1674749930f10461fac4a887aa8b330e3c7b0414597963a540a287670c8624cc4f99354828b2f2c0a28e952386164e9e98bc6828b2f2c74a81450c5a164c5e6875b236624cc9aa45939d2a2f2c0a2862d23722dc45e08bc30a2a2f442528bc910fa22045eb8a43179d0f6e5219541179d05165e58e950a2a16f40a291b90ed2191c9c38df3179105165e18bc70bfe16f45e08bcb1d2a14545e88b7129460bd40a2875b2b0226e45a9804306e63f5c4ff85bf0b8a02c41ed9271048e07ac10e8c9f146e1caa1edc51517a22dc43ad958116a63f5c52c89d106e6010c17a8a8b16322b544cf899b19a228cc81284f50b2616642668fc91b861f841c1937b065e232448588ff078231b45ea8bd708a21ec41ed45bf9d2a2f2c28a8bd1178217fc5b8875b2b022d4c7eb897506e6010c2df811701d22e9c70d937a9faf0dcc0218d4b149a3f5c9384145978e2f045e581451c3723fcad04a93848e13d410e8a92828b2f342528bcb1d2a14545e88b7105ea2f1c2ff8d5d16a6010c1b9814501c603a45d38383197a0874118824715c6386c4cc41459d2a2f1c2ff84a5179635745a9804306e614545e8805b016248dc0a29270a46f07ac91b8f00ab37039405a805b8b8a016c08b4e95979616f45c6959b0ec21d6c3b4876717a22f345b88e9527563ea45e094bf17aa53b47804fa98c8e24647d44e95ab361d9c5e1875b179a12943b08bd10ed22f2c32f862d2b4624645e486ab28ea1c0c72285b70aa23a52ad1cb71171a2f04a5f8bd510e62f5c5218875179d566e5e5959b27a62f1c31691b3138e4acc5eb8bc90d56366ca3a8d231ec2037407f8231290e52a439d94a30fc207f40ee55a1909e2f5aacdc643179221f45eb8af7221d565e5c689fd1362460c2fb849503d61cac6cb4af789b62bdaac7c1eb285556263b98d7aab070a1415d81e905a60c4a65ac76d196915ee291851f0af64a846bd52c78c824b1aaa0c8811791549e47e91dcaa4b4c345e1513791d223c489b516f871a45ba346c627284a276ca14877b128e4de434655159b2e50aaa28c64928a144de89b8bd4aa272f54a80c877179153a63ba8728a93f2f0c5c68bd5005e2f4c1eb876901f62f442ce87471e221f846de948d974e521642891ba81f700bc5e9870f179221f407d8bd723aa3d82a3dc1d1070e12026ccc5ff1b3151de115834ea8ab138c2f8544190ea2f52a0bc6311afa012481f8e530ece136c6f186f11311362e35b80f51b15501e118803aa7cb2f5c5e88e11119a223a9e9c84f23754f3e34e86a11ffe)) (q (ReplayFast.packedGroup 6 0xe34538489da90a2e9c464908519f22f02364c38914111a2ea428ba701f604445c693ab0c8e05847db91310d910c4607d8bd10e922364a428ba702222f140a284a50b3a183c2e089ff19fe27ac506902511322d4c0b08bc6850b18c481f84db1232378c02481d7873e482a0cbcf471ac60e7c02440fb8ec2075c1428bc101f632d4776819717ae2d4c428868a81f70a140058bd5273603ec1568b8c81f70a141888b530d164e6c5e68bc100162f540a28317126a03ec5b8468b83ae1d8476a8ba686230a145e081d7196e065a142c1d70ec204445e281451992245c53e8b8d10de334c5b88d9707420e245e68b53174e50ac8db89b51786343481f917b178d075e142811103ae05143248b530c862f2c5e28761032e2f046648b8d2012280c4db948f285254545d3428583ae18c43248b530c86065c1428bc083af04445e181d70c8e18d45e38311179a18345c188fd2b41183648b93e686232f2c0058bd50ec204445e284a5167627f452b83110742331a188cbcb00162f540a28bc1226e0ab490c41d780162f540888bc5028a2d4c02581d70a2a18b45c68bc722f6280c4db831127563ca45e091ef0bee3b2c81c431183ae14545c6814516a604445e2862d178e45ec4fe8a57140626dc0058bd506222f048f785f7112e07aca41431183ae18b4142d0791e01075e5a98bc30bf6002c5ea8bcb03ae233c8dd425b8dc23a5a0ebc1971782096c52b8111178a1d846648b8d017a245c5e5800b17aa420c3ca828513fe280c64489b703ae2f348c68bcf0fda47ac8078b7083af1d846648b8d02222f1483c81d70e510a160888bc5028a171c75184950e4e2f3212dc111178a1d846648b8d017a05144fe89b10b8e3a8c24a8bcd20f21cac0ebd58f174d065e5e5800b17aa04445e29137055a480c5c64111828a2a2c58c8ad503ae2e3444e8b530c1a2f041b4831116e204440058bd523de16645e59137037a54c452b8a5b14ba24e4509893f1c0a3d04174825b0bf618f437286df1786165caa1819684b718345e0831116e222745a981d7171a0da40888599179644dc0058bd523de0514a988a5d127e38141748f4114b6284c52b8939037a0124142875b15162c6456a8eed17ae107c5228bc31d02096c83a85970d1529166d484bf21ca20d48c345998c7232da088c2850b322f2c0888659897e42dca73908e82230c445b8860d17822f4417a82850eb616645e595552a5222745a981d7171a0da45ea91ef028a18e44f98bd712ee297449f845914ae26c452c8bc31fae044418e459997a22274188804916e20a143ad860d17822d4c0a286d51d262f0c7408547a61a3f5c5084311850a1d6c306889d0a8e002ca428ba725da08aca81838d00960c422a3c2850eb618345e0889d16a6075c5c6814517aa47bc2a38bcb226e06f4a988a5b14ba284c49f8f410b322f4432c85fb0c4e1b7c5e386a123751966acc8eed124916665ea81450c1a2f040eb8b8d0a8e2f2ca988a5b14260a143ad889d16a6318c98690671785151e142875b0b310a162a38769050a166631c89f32b324d52142c60d03ae16645ea91ef0a8e2e3444e8b53178205145e591372a62297449f8f410cb24bb4142465997aa2f34a4f80fb1c2116662a39485174e0e342a38257178e1964a9e454796e22f345e4859914ba21dc2a3459983ae365c44e8b71179a2d4c5c6860d178216645ea8a450a8d318e3068bc1113a2d4c0a286390c7a54945e545478c1a2f040eb8b8d028a2f542a389772a622f445eb8bcb0ec218e47764599867222745a9860d1782002c5e8927117861d9c31e84ef294a23d42cc8bd68c1b5404631875b18d20e7c8858d3b0c1931a66348c630eb6332c44e80491d2637ba74ac49509f13a4e3ad863d0af712fc2bd4ccb8c72332a6f7cc6918c62f548dd8bc317a22f2c2ce88e5113a3a045a98b710086528c3ad81d7028a443c3139471254a133427b89e71a4a55042224c6998c61d6c48b907918d1318e6318bd10ec2245ca478c699a623c02631cc63073e482c88586270c19318e5e68bd516e2318c46691ba98c71d240eb8b8d17aa1ea40a2889f845a223a44ec1d7028a1aa4320948d071e3ee40b0929715b634ac4648bc717a22f0c36492c30056342c5eb8bcb17aa4f3c9c293e48d932e345e68bd1178e2dc45e085470cb323d4ad04547a97e2f52211c4a103d6438a1edc63906520844392908f0bb50ade3949221042208248384285940e249210ac4190362115a0ebca0726aa05141c180ed17a20a1424a81d70b9a46e46d38d2b16e223245e682151b8e227ca5c8bd4842b0a140eb85cd12660f6c15b821487b70a140eb85cd1266035c0358561042b01f45e441d787062b6c09d804b16a60a140768145065e0cc415a81d70bf618e431381dd042a1da4a8685a907f6119c921421597862f445e5859d03d60ad424a8b712946085481284c113de27ac97c833914224c8c5e041d787060cc419782b515b646e469582150036077487a84c482770e0c56d86a90c823ee406a8ce72316013409d82b5252a37bc079806b08e6075c4858406850b0a143208c62850b0a14313859286330e0c1a38cbd034e3f820eec38304620772142cb5307062b6c5e180ed17a205148dc8da71a56528c46485d10bae22745ea8e11111e296452d8e8b14260c6403f8231068e22e45eb81e91796) (ReplayFast.packedGroup 6 0x2f2c65dc761291d2f2e5da8bb719762f2a72fc495268a2ec265dc9170ec2350c7de84ef1a5234c45b7835117562e2c5d7874f0c42288c4db8aef022221fc7814bcb95e62ea45e58cbb074a16645d988e9055937be34e92ee9bc7364c6928715111e365e24a955c9ab3245431c886e9797037c5da8bcb19762ea46ac8b6f256e03b45c54d5991d223445d991cd177d2f2e5da8bcb19762dbc3a78adb17552f2e5da8af3179632ee1318bb097971d0c1d28b6f0e9e2eac31e886711920ab2579c0df021219045e58bb519764bac8f98bbf17524a5c1a883a307362dbc57983d7192207dc663ca57143a26c4191c71b1cbe0c8a661c10907460e6c5b792b715e532ee5e58bb50212037c5d5929707420e8c1cd8ba916de2bcc3a792b7119203ea5e5c38f252d2f1e5fb8b7517b24adc5c84bc5910a0442599c6b716652f061c09188967749244494ad580fa4d124b0c6271985192e6808f2889bb21f4614436592360c2c2d98e7c81bf222406f8f831d9637ba07dc6411b51037e4448f0101be192c7a6888901f6321c1a7896118d103ee07f8f4d111232ec7348d7317822f2c1b28de30221037e59d864b02b622242718ad5002a10ec21a84dd01be139c7a68bc504562f1c5e588e301f624825e3c0ff1b2d2f1626e873a96773d34444896095ab22242198f4d15aa2f2c65c8bc495ab3d34444802f29a203ee73480fb06ca2f02525c3450e81212635986b70029192e7a684dd1112192ca6887610e71192e44488490c9525863b08bc489bb22247a687f31dea137442494d089bb3d3487e84dd167603fc0b08e6915aa2f046b98bcb06ca044421a8349069e0e2439b8f530bea480c3138bc689bb22247408f4c899322247a689151789037e65d8f4d09921fd44b085ab09b21e5426e8ed50ec639a406f891729ee2f045e58f5315aa012490185210c7a2f1a264c961198e2cec7a687631112132426a8f6081bf037c5258048899325846ac84c881fb03f41df4a4b922a0e3c5254d59a9ee32ee4448bc48993258444484c9178a2f2c7a68e6917820d9408888891bc5132676a80491e9a1e5444485b31ab200bca688cbb0c8624542cc8015230e067c3a884c89ab33d3476a804911122f142d98643122a16648c38d590e053d8639c8e818fe63a02663cf4d0ec6136c7158f6101fe331a7b0c88909b617d43188bc49dab22243ca8f4d0a0a0e345e2450584564a9c3b18f0d1a6a069c00a90fd05aa089ca6585051081187e025874486f31b0435e801486cb3d343b088890c3e0d9476a8f531ec22b547a6891711120de41e68ef5119e213c59d8d31178e3dc633194fa9ec33d3448b8889236a3c0659d8ecb1d013b564448e5b1e9a222443e8ef5109e214459d8f831e021d8476a4f01978e480c0b08ad49dab222477a836510a23e0c4278b3b06f20f34313886d071e2b5450d9215139e197c4d8928486cb3d3444483ad0ef63b2c77a88cf109e2cec72d80af0c4e0d943464ecb9112187a740c84f1de939a61c180ec9c231d0c9bd4e058d063b326f7c8511de9327648d90fd23ce32726f1c8851cb5365e4448d731789331e87e957d01b9327687e8015060620fa634c4e118c7138c07f948701b92f56100811e97a30e2c95d4bcf8bea17c407a901481e3138427180f097972f2c6194bcd8f4e1e7ca174bcb8f3e30d21bcc37917892f263228f709677306c3cf8c1886f30de41a880ed19d90de61bc8c9d16760d446768bc106de2dc4a684bc798161e7c604496197f21e7c5fb437996760de41a88ced188a2e1c5e38ba3232e0dbca6891f3122e01345ff89610e9e30446fb8cab1442343480e8c1106a230842ff85c10b8a02c48f19151109e21f462d4bc786a233b40768bc5805e53425a9c4290856005259dc35119da2d4c5c38beb06ea0d9c59d4b5386a233b464e8bc516a62f8a5e2cc9d06a233b43cf8be516a70dd41b394d101da2f021bccb53193a2b541b98f5316a6327456a837929a233b45e1c91706a23ef25e0d41f17352dc648b8fbc96a70d446768b8716d20db41bc8b3b974603b4a684ad596c61e7c5b04a8b92364be423e847b039e0c240354a098d72231a26ec7630b5620f2056c7f30eb2408c4828eaf2b162af200cc0190342137200cc0ad0342006244ec62328a9164e2af84c48623336c1a341458f2a2292088cbc902222824a808bd5028a164c07d8e11111e295ca428ba7062253dc5a98767178a21f444e8643003e2464a00893315ee2f04acb8bc6913b2f5ca8080fb290a2e9c44e8310948b242c00f4593aa02164a504c3110ece52145d388c9003e33e45e591371781164e1888767290a2e9c07d8593119233e4a9445938b2646ea503d26b1419164e1889485174e03ec4538593113b1a2c318910e8d171d9c734896e8b272f541889485174e01e45a9876702222f140a28643158624cc8988351171a47bca7d4311a90a2e9c07d8bd102222f140a28bc3140e2f5c2c9816116a6185c188862d2b322dc4345875b1a4622744e3893317822f547eb8a5924351a2e5e180fb17a22f343a38111178a1294a428ba70b260c443169599140e2f5c0a29131178242149268bd51216369c3454311a90a2e9ca9c8bc314122f345038bd717960c445b84a09aa2603eca428ba70b2624d4a518bc317a22f2c2ce8a0717ae23640a28bc911022f3c3f19142926b))) (q (q (ReplayFast.packedGroup 6 0x15642b0918f15aa01fc292869d0d661adc2f78015280a1da43988735062a10fc441828709e633b417281eb081a447c38e8a19144633cc19c86b90d22036235cc1d318023d6c5c44691916614f63f19300887f10fc95a88868a4b18b490491c1194e4a048d4445d8c5a04844be839b1ba21174903853d01aa1bf437486830f9e4494977445d824256040e9845d110a30c40b0852508bb0444316812112fa242c6e8845d0cae074c3b481610d221ad662d8bed188e2efc5c4843d245a2c3a348c1211ba20584316897d08ba2a440b0890b02221d0c32b8851176a2eac5de8bad087a1ea483e444985ea55d2090c45d0cae18b408e81210e86112448594ed10d646c41a886910d6a21e4720811115220f0c4288b6f176a2eb47238baa8d6b242c8d8845d03a62fb46238c01174a2e240fb8c130d6a410451189b71f2a556235ac1d30f2e3eba348c90b0c5a2554342812b0e1a1eac8d14449824211743b4844888bb246480e444983a62684090811d02c21d0c32b93df089221445da8ba916de2e2c3d492b68893074c08e816127be195c5f68c47174a0c4ea5f8b888243074c4e3938f27be074c3168109023a348c4e3886d271e2684a09812108920c4c67b845d10a2330c5d4445d93422fb45d28b8907ae07dc44183ae8893220c676412186a2268432b8109022224949ef91ef024241fc3d48313988e2144575412194ae29744d8893f1c322144a32411d8cae18b40e994370eb6348c4e38867271e26848e592b309c62e3408e81210cbe1ba484785f301ea480400a94dd040e08bc3ca92d11d2e04443f083132b2a1124aba8b88889324948de93de86272e445c78b6d17461d548ca4121938e074c316886d2566472c2718351271e348c76681210162034c06486b725265374103879525a2390c28893de823b1d6c316886d286e4acc8e584e3171a047443389c71a4601340e994ab193e2ae410381e3062a3a5c189926528c64ad444381210dea17bc09b92af1e4a05fc1df41218c5a17cc0908fd28627327c10386911ada17cc6d987270ff64ad4a16411d8c5a1aac6cd8121023a3f4c89085bb1ada50ea0e9c1d308ba23fc66941d388ba23fc43e952103a61f8435a86ed089247046d389f310d61d0c1cc887b10fe1454402880302220c4c35c887319da1f5c496882b19da04447908bdf02224c24615482b9c8a25fc034882b0b6e489a496c8ff089211744398da70d6a36b2415c82b125925fe035908f0e0615642e8492d97522ee48ca8b6e905720ac44b83c717bd20ae52b8a59143a28a438b871503d612542eb8327057609c43c593208ff70b8c89a46b58d6a1d9c8d946b591fe11740e991b30ff61ad440288031a3a24b400a47fb8d6a1fec3fc882b002a1c2c0cd85f283a7117447f887f089247046548da70dda25fc35a851503a525fe47f845d0892369c9f046ed88ba1d9c4f9443d8f524cf20e9c8c7087a074a368d58d17b11126224845d13e61da48ac444988ba23fc439886b196e0d44224887d2a4221ec43f8111185e30ac9748c28824f239c0938f9688bb21cc376863916062a0c2168f2311fe1bb4541842f0d7210c400a8d57072a10b44bf887b0a2a33b458186432a1a33dc31686471b1e02c419783310782117497c81eb0b4a1c2432f8dad112e295c50e945b0da1363e6ab864311fe54344bf887b0c7217ec43e8f669507355c32188ff2a1a25fc43d862d0c72191c2fd887d15060e0c0ee90ff15c52a0e43e88ff0c5a18e432386430dda103443f887b1aae1454a86897f1e9e511c67681111b5a0f1c61588e715062dec4e68fe692ff355c28a887b10fe1bb432186390c5a23fc93b875b10e60e0c1ca8ef3087a518c2558b8d1fea06744bf8fd29aaf21ec43f81110dda190c323863911fe21f46ab842d087210ec00a880310e636f45ef8d8f24ee0cfc74b4d8f90fa51147658b7b17e6309c6c68b969aaf21945814b8d9af216da541cd251b264cf4a7e8bda8ddb21fc58186ed10c9282699d8b4f06c22e2a432c87d0d251cce99b87330112021411794ad223212347f647339faa4cda376ca830dda044443d864311fe21f4399886507122f7c5c68a090fc22fcc3aa9319185128263d08a088e6723fc434834725c21ccc5044a838dda2c0c31c86430c8e23fc4398bff1506231c6ab8d8e9de754344dc89bc9aaf355c4348733068d355e5b48c11022217ec43e835110ca0e341c18389171a4c9c5d18bdf017a0f0c7eb89b306392a0e4398b030c5a190c35c88bf10a62ef454192de8ddb21f461588ff0fe6282446387610dda355a642cb5d017a30125c6c38d16f52c0e31692e695070e3c1199003213d0f865c691a3092a220c3a487a910122c4454188a71f022e745218de307c228c4865485d97362e7c3d483ad190a217458188512a5d32165cd8a5713fa32142fd802f1742189c318862d17262e449308b98990b21747208a5d127e0eb45cf8b6d02c22d3c642913123de2e3c9bb8efa990b296c5098a591d16295c50e8b9b173e2db43a487a9114e2c445668a8317321a2c5c887170bca07d43f587e9115642ea581c16117361ea4088907f16060e2432f8ed517323bcc5cb8c850c4e1af48238b5325bd3b56316913095033a0408888a700f63e747d387a92452213c52b8a8116f136f63b48dbc9d03229c06c43079cd20e3411583069cfb) (ReplayFast.packedGroup 6 0x15dc06c94f128a61d543cc8f108aef41e45ed8a1b23ca273c3ca89b10a4f452481145258cc62ddc5ac8b9306da22248a88885119e25a49ba8cbb205113ce065951a89931f8c8ec44758ed60fea158c42d070e0744a3d847d05624bfc1a3446d87ee37a419643bd84fa23b2168c87d01b10a0e313888905060b448318e0b0ba90a0e31385f30bea161c1de84bf09721304025875b19a612ac23685d5019a01ac45b89231ae600548d6828288db1d6c3738697124601949ed86bf11761ca4a678212877b189c2f985d11e861d6c373869700d2158c55242d185a2175c7a18e571c150b463ad84b901ba47ec444886d074a0b441de892285a312e425f908f0dce0b44977446386620844650832e85831a844b6427d911226840e988f8800b0304002827c849340940c5c4f7092a13347a183270bad059e18b88a72b2221445d4953916e607dc0b0804926ee2d5456c8a8f163a2024005876117d6118c464891517c2181c5ed862721f211945ec874f0086400453389711332283410e824922960b045f281670d2a19a43338fbe82cf187425083dd032a062c352816688cb337426d8521068620b439f4463a07e34c4368403f807e2444490403f97d62f843ad82fb020a00fc24a84499fda1cac39381e3104a3a5a17dc911124500fe3ad88c90c3a2dcc021810511fa2e3c9948bed0892133427a89e713de27a46928339007e3a5c10e824503d61ca43ca907f022222145ef403f91923cbc4048ad9151e2c743f090fd0fda20940c38be50e5200fc0f5824504920b0417d818b1352164435285770a4e320a224c8fd17da04145c7875b16e6186439e86d30fea1fdc412821d1b9e08d439481eb048a26646d18cad109e04445ee843501fe4a6c95243fd95620ff4558821106662ac4108868f1a8a173c39643e196de2eac0ac8ba8865318d466988b70be50c4e31a8cb702390b963ad8a612116555c06442db80961d6c69583a5044a0072168c04b1cce0374141c75b1a564c2ca3e83a50452085e106826883d311743168019042e07a437486830d0e329c977913b2246175a0f4c019042e242c48c88c908ba012c31681d32346463c058909b03d21234262806700d24fdc2058c8b1c16329c6b9869d26160a0c3b49599081208a44a38ced04d2490c16883bf02220b6c6c48a6514c626c4692907f17463fe45f542db98b64b2c5d24283a34607a4246918f08ba006426280671916382c6b9930b042e242c0e9853b1532439c48c8cf705060aee1408ba48507468c24a890b123223241418b8f173e2e6c5b68ba310ba290c088888317390a0e48c93771ae618b46cd918f0162242c46481d305060b6c15d93de85b7463c05891a3092a0eb444183e08577044421f92ca8507246448588c9190e0d3c206843319260b6c68881110f26132496541e988ba00648c782171216246431681d3131217d419386b30d6e05fc00a90db03d24a92140cc5b17da311c1898c5483d323243b4909b01624ddc84f931d0fc22004a3083bf27fe33b40f48110842f11743168281131217d435b82170506436c70242178502262435b86b3002a18b4698874310d6006422e81d31daa0e34172865f0d06423c343868513420c9c2eb8495098a006c84f931d042e1f8440082d727fe33b43eb8dfb178e0aec1e080d91c72335c78943279cae322c92742e588ba18b48d1918f1d9e1c343a886ea850318b443583511a62006422e81d305ca02c41408ed5071a2ccc76784e30e6a48d400a85ef069e10342198111064e54fc8d143278cbe1a144d08d11223e20ec3d481e885cb18b489342818c5a21ac1a88d310e86006422e81d301620a0424a848d23ae449454c806700d214ec3a885590ed2138c398873515aa25fc8b286b708ca11d4236801505ca22941388327075a220c676832907c2118c2248c45119a3102224c7151432288c51289b7089223347508b9e8893314c8f88c4c87c333b4aba9213184e1c545118c89136e29644478e3d02de3a841f08b9e8653316c6238ba51712272c7b4432782220ca49ef8327087e0bf45c4443f9d022144a5d43298222118c17e8329119a484a194cc4117722e7c651842103ee453c96742fd98b6311c5df8ba518de3152140c0b10c5a21ac1a88d31003211740e993450ba23d0c3b484e30e62138432f8683211e1a1464583a50a6a382c9d28ca7002a0bf4088888705021e4c3ca832708c60ca462d8c47177e2e941d38ebe8653484c4668c41173e328c5678ebc864f4f7c0f4d2cb10ba2e9200cc45d0c5a074c00c8d3110d628dc6d38683211e1a14141912509c21cd42eb807f065249f40f442838c5a26242fa86b702d7436c99684c50bad0066316845d003226242fa86b30d6e1ba400a918f21b60e0c11992df0ff61d0200cc62d02d621b495984e30032468c8c784c5065201fc2ac8f792505006631692b319fa21b41a889331216232490491c108ba074c33886e90d06423c65384c50032175c193832900fe43cc22082830222249444395830f2a0c545488e37089221445de8ff324610c5635a8c5482d7242c316920908ba074c18a816b0bae4d142e88ca7003213cc599889d09c21cd400a843f00fe10cc0f444f3a68a18b49048ca7003243cc220843fa11e242c0e984e10e6a01fc14181e8862b1d0c48588c90c5a470422e81d3092a449424680690d06)) (q (ReplayFast.packedGroup 6 0x12665ef82f509322d740998bf289330bd402683af143e29647458e1f17e50ebe1cd8641252a3262072c4dd189d018e072875b0ece3a740318c3081cb31543b38c010eb651ac3b48b8918b6313c3a180e5119209f44098fb70d363b545b58c13267e3e647b740e58eb651ac3b3876918b61d0c072865f062a050c1c78fb712320a047c083ed1782339c1e081eb075d0fb66278c0118aa304c7cc923b058e32241e08a591c790c566008c4f18aa3b540f48c13247632240facc3114b2221420241438286516432d838303ba54ea0a1cb6b1802308c3058b89008651ac62a8c5b189e1f84015863917da0a0417a83731f020e0c2e8866f092a26644f38a9281cb313c62a875b28d61f5c3b48b890ece316c3cc87431d7637ec52b8495267e287456a86390c42143c7c085d1211e0fb4443406387e60c5443e8c550ece3004a358c4f04c62e2443b8c5b0fae01f43a18ced15aa468c2ec85d11cc6415c61180b10bf619042ce8b6b0086018c75d8d5514ae296452d893913d23a2c50984f707e2370411d85e1022d018e43e8c55189e1f9c3f2946b04c62e2443b8c5b16922aec5828ced0cd2199c35a87150e2e143c24c81f500c60f0464180e51c7a31c47718a510286253a35ac6670cd216745108d93142628c48398c8326de42ea287c7170c4207ac6e38f8087e70c5443e876710ee1f5c03e874305fa468c782431590fa31543b38c0128d6313c1318b8910ee316c3a18ced0fae197c28782fd15aa4a7c73190571d76355452c81eb03ee3a2c7c08fc707e61aba17ec87d04c62e2443b8885267e3a740888f0505fa470c18a450f8cbe21f462a87671802313c43b8c5b0e8651ac67687d704c61ad4609933f1d3a48ec6fd8a21119209f46868fb71daa143c9e146b58cbe21f462a87671802313c5c4887718b61d0c56a86791cc6415c75d8d5514b207ac0fb8e8b1f022a5c7e3469b935e00ac15e46918c5a26242fa86b72659072e3ad81ca8bdf005c31386310c6a22246098b6b1802338474e8bbf111e1d6c52b8a5b1362284c98f85ef073e1a3c91c8ba48d1f0f3496445ef8c62189c4448e9d1862061601e887d002e18d43ad952d0bf63a9443b94db1cc60614263949b287650b4447865d14ae296482e89e91d16195c26693530bde2dac6008b890b3a010c86445ef90a22edc5b78daf175506163ad803d039621f400b86352a5a3a9443b94db1cc6221424a8d6d0cba4dac32b85ef030a4d4a2f7c11111263b841e091531401061643e80170c6a17ec7528a5714b227f44f48e8b0bde1a3a01ec87d002e18d42fd8ea510ee398c49a803d030a164452b8a5913fa27a474586910bde195a0c2c017014a189c2c88a5b142629647458a5713d227f4316803d111218d431885fb0cae1a6c3ad952d0eb6221426394db28764f6ca1681850cba3fb47038efd19be49fa0c2c75b07060614778469b928a222474e8cf701be23147d6868f0ef2495434d94532a091a6e2528bf90fc6127a348c4950cae1a3e34786910b822fba348c6910b822dda348c59d0eaa36bc8128b6a8d1f2e047ec8bf9214e2d8a2f7c8890f2a1e646768b811fb22fe45b1875b00861d5474a87268b23189c44281110c5a222431a86311126223c1e0879511023b845008ced030a15c43ad91d70e4d029600b8627180a30ac2c88cbf014a30a22c8c63117e630c46158627180a2dec01e8a591d16029461485258f3236ba263c75b0e4d029600b86350c622d742fd803d16f630ac5f987550b3a02947609024814b18b43188bf31112189c9b88495002e1d6c39388830f2a223c2fd86310c4e005c01e8a5713fa301431a8b5d098e0e0c2e185c1016212542b8833103d602947834509a63e3002052c75b0149131e8048b96807b18b461b803d0f32131c61a403d8c5a00f42639056807b18b401e84c791023092052c72707ea1f1a01ec62d186e189c00b888f14b23a2c2ee8d5b16fa1d5440d82e718da2f8452b8a1d111218c4a048c25071218b431a8627110a1d6c2849397059a47240c28d51042250b407f80dd0e4e360c25b84c70d35005e44486270c5a18d4318865f19623be46ef88850222164400b8e63052200f449b87990fc617bc2928c0716be2df43aa8e2717c206145cc8509014a25a20c2c389030a021c07f8ee8830b0e246c181850b0b2d4c96f8014830b0e2444280890d7a138c2fc92572516061452585850cba4dac70383f50ae106161c48885202e131c3ad94db1afd00f631686271102377a00bc62d0c4e377c440862d0c4e377c3b0803d0c6218d42c88885022232c400b873b2afa17bc2928231180e2d7c5be8b9929560db41e68e4712d1005e313862d0c6218d400b85ef0c4e18b46ef80df0ec200f42c888850a4a523c42d40178b22377c3b087f706f235ac87e803d110a197c44494ab193e005c0f185ef299a0954a4781a319be100c7bf8185287916464448ef92a721642054d391110202a22f7c8891df216464288c3e8a4b198c444862d0c4e3be44678ddf0c6232c431a953916ee14947348383181a1d542c889690f52220449b866f146236ba2c8c6630c4e18d43168ddf2a722ddc3188cb11cd230343aa94f1119e197c44488810eb654b449b94db28a61e6432e8f1126d615de1e085708a4b198c5bb8b5911123be44678ddf110a04446588b930a4a0f341b68881126e) (ReplayFast.packedGroup 6 0x296c52e899b142624fc9918aca85b71ae407a80e500c61f84abe8499030a316c5b585090c5a0c546988db703d23f2439d9471171a1b9c65383430dd644848c7908f05b60a0c75482b685b7537475482da8dd70d0c70590db03c6066c39585cf1fa51b9e37486b70f46463c6438229045e01fc1d2431580c61f846db8063030a1ae424c80e501ea2dac284862d022a2e246098c5b19c22fb44d08c010c2e0c547eb8a5924d23b8a18ac499030a018c07286b901ea2dac284862d022a2e24600875528d60c5417e8c308a13268462d8923207e34c477c8cbf1cda142235cc873030a4382287c4f70627336471d40f581ca018c3f0957d093206140b090c307460e6c31a80f510ee271c29e886720ae2e945f68c01171245b46238fc90e76138c3708313010a2af49fa43138d9e0054653822f240103d631a839b07461f84861818501ea2e9414083130653248c66940f58fc2430c1d1839b01ca018cabe849910fa074c51e832917d62f845ec8b730f321d5407a850e8653074c3f090c307460e6c07280632afa126435c8c3b17fe2e8c5c3916d188a03d67e4873b09c60ca407a928724011ae60e98a3d07460584072835109321e6435c8bb316fa0bd470b887f02211ae607284990f32074c51e887d07360e8c3f090c302c20d4443f811123de1ae45bd879905ea049c2288e9f29a51ae6088840f16de54bc5d582f514b21d544eb40e5830a039229ec8f510cd14367cb8c2889330614635446d872a498a1d8c8c91a5233d20c2c8a701b21f8c92287e3030a0584980418580c61f8c0c28c35076214f4499862d24890ec61d894530fc6061461a88a71aa611b462684990fd21fac0318f8118522214088913f0a1a40ec48c88a70b23348ca44450d817a0da489492cb1b4627342c843b180c61f8c0c28c350c7221b41d8838326010ec603187e3030a30d431c886d06a2332c81d88a71aa611b462684990fd21fac7c083d70a1a297449f85910d720ec20d8c41f036206e235cc45501624b2c5e2459190221ebc3d8880d22d606c4a18450d8fc611b462683d70932018c3f08c911c7a1e54407880b1f92439426384cd1d2e1ca4a368495049a07ac5c09271008644b20c2c8a71aa61f8c2368c4d09321b540c28f810a1a283c50689e91a4a164435c92290dcd1ae63f1846d189a1f843ca80df101e202c2638fc921ca125426690c728d9164662692a318522214222450d8fc611b462688a7030a3e046a986d509321fa43f5859128a64a8c30980bd24aa1434a9c8bb706ae379c35c83df07ba1ebca18450d80c61f843f1846d189a12644538d530b22514c0c28f810daa213c60d957d017a143481d8b8106da1ae406f8197051a3a5c0f194aa8d734b2c3734591914e06147c08d530fc611b462684990b222e04024836d0d7251ac57f86e78222221461446b9914e3e043f18b8106da11b462686d509322ce45558af50fd21fac3f08fc91d26133474b946d1fb2087430e8755008613dc4f389ef1a4a0ce479790f1048e42ec40886a7111e199ca184591914e1b543f180631b9a306ca5493c4830b229c6a9850d20761f8c03187e10b2206145c08c2904c6340c7e4820f091a345464f459180c6143481d839510da1f8c3189244830b08dc03188a71aa6143481d839510da1f8c2368c4d16722aac57a87e90fd651b43aa80430d72279c4f589e91a4a28cc1788a1121761a846148c1b1a760612178c75505e21ec41f84185a8da1b543f1846d189a12644539453254619345938591030a4d1a35cc7e31fb251b403188a71aa6143481d839510da17ec3f084f7099a1ce2286c6d50fc611b44538063088e248c2868f8126f64c02286c7e30a1a2e04453846d0daa111c4918c4d093252fc9eb9203207a273c4e8945319a6333c4cd89e91d1617eca368fd905511436453846d0daa111c49187e300c608dc434885113b111b643b83b188da30aa031c06310ee30a41d8806310ee3faa236c7e31851032632094bd019204da1d8c3b110e6018a1f9cd6708da10ac6c143b1a1c2018e3ad83b110fa143403183f28a1b14343f186568a1b1d6c1d8887d28d633b43eb87670ed21d0c627850d186a2b54a2986b916c6491443e8c4f247e4c0235ccbf9094a21f46278b810086185c4278c1b0d5626242668ed68a1b0ec443e8c4f0eb651ac62687690ece2fe43eb807d19da1d0c36a850d0cbe24dc8d192448a1b312443e8c4f0932223c52d8a130a1a354c455900c8a1b312424c8b271816223c52b8a1d170247dc72e8b9c87630ec4614449991ca233461a81d3189d0ec6617876916f61d9c5f984990d721d6c1d88657085b074c6128c2716ba2c9c9618c0487631f8443f81111202074c3ad8769021230ac3738c25184e23942168e4d172e14342ee8693072a24041d846e783a617ec30e8f7d186610b45cc46d181622ab2216c36d25d10ec621683b103ba3d5c46346b99fd630c234dc63923811266615849903a630a43f18c30893330a451e875b19da1da43b38743185612642f08c3b16fa30cc5f094bf173117865bd850f97be143c5e38c2722da2e5a287cc4517fe45b45d144dda34a32fa24cc75b0ece1da43a18c2507a72dec51e8ced185e028618b804d0932377c33486670cc60ebc5968a9f17be2fcc6138b5d0b3a16fc1b981bd008618745198a31127234941e98fb10141)))) (q (q (q (ReplayFast.packedGroup 6 0x2f745ec8beb058253521e4cbf3185245445bd82f50eaa30bc19ac79909b90c56072887d17e6039443e8c2500c6039417d887d066a0c545ae43358142244407243158fc236f443e8b7b093218742ce80630fc2010c1b980f483b30dcc0218755037a18742ce833b19a2284c08d9025261a02c449840f58eaa1ce418a873a81cb02840c2806317da300482b80e503b22e2407a82fb16d6010c1b98335067b0b6c9bd4335893206146008b890eaa00fc61186050b3a313c03187e11f0245b46238fc9266e0c56266821d0a1d0bee1c78c7c81eb061460081d9171203940508bed00c62efc07a8b6b0c82219c16dd0e1124503d61ad84990eaa0bd482b803f030a308c30281bd008603a4618811910ee25d462d8e8b19c20fc2072c18521c20394050803f030a3a744fb892317061932072d057030a3004050803f0932018c5c48c3110ee3a74611860517da23dc491854717062daa050c03f0932061403187e1088e028422d80f505b6313c582905718262e2461187e70fca0394600859d0eaa43847e488f71cc6316c93584cd197e279c5068a5709ee392437289fd00861a8c8e98b1281cb0614031803f0142039416dc90127d2498a07ac0a1030a018c1cf925b01ea0e7c01f87e12a06295478240a18142442c0ec424d84c630c20ecc185007e1f8461882632a063c12050c06328de00fc24c80a103b20e24782887d184a21f4a37824d16b90a3639581e31fd909364808cd310fa0e541c4835110aa3b144808cd30bf61f8443f81111f9221f45bd859d10fa1f8439d821d099a1d5402184f713ce27bc6928339048e20544088873160e36b20ecc0630fc251bc0508fc9099a00fc24c818524b634ac9318e6318b617ec6278b0515762d24600905716d62e2461187e70fca16743aa804309ee279c4f589e91a4a2844519907321761a8c4a88b3f1dc502860ec8499030a02845b5887d10e610b45b440a183b20614050916083b3061483d8c00814333dc24c818500c61f8402180a103b209346279057174a167430e8913072a398c62d8739099a13dc33789e6849b21f42368b9683b3311c2368b9a81430614aa88185031a4a24050418daad6415a050ccf7007e12640c28b47219e07dc1b688e52322044443f8c4f160a2aec61187e70fca447435a8d54807f12640c28063007e02840c68351072a0e7c0ec824d1a622404486946b20ae316c5d28b8923223b8a126c03f031a0e840318389050a02841cf8cf7072a061417e80c283b300fc0c683a100c60e24142839f072a02840c281d3199651ac6008b6b18262efc5d291b71711063601f80630fc236dc0c689190c5a21ba0c6c0631a7600fc92d80a1030a03d69318e9c814300fc03180a107424e9a050c7e100c600fc0508fc9099a348c84a8499030a03d46988d3b119224041ca839f1802415c5b58b890c3a16743aa804309ee30c44f38d25110a40aa07ac7e100c600fc050873b1a4642542ee8499030a235c07a9263189e2c145a48e631802415c62d8ef918261f9c3f2859d197e296c5098e490dca06342a140f5872a1b82050c73b121a496c4898d310dc100fe0c29289007e0284695862d24ee248c43e8c2f00c61f84abe803f014249dc695862d124621fc0888d3b10fa454439d828d03c607ac46493a7212a012c24c8ee114b6284c07a82fb0f320934a5584a903b10936a818e211c05076652e893f14b23a2c4648e03078e48e418a8acb16be2d342ce85be81eb2f945fc8c35261a2d8a050c063007e21b403187e10e7217b431a862d007e34ec43488c901420f2407a8185186103d60318869119221cc43f88b919da2e5c1a489472112321428840a1807e018c43487e10e7217b4861957d19d218d431685fb0e7634ec95580f510e621fc982951b0162032c0ec80a081eb18b4031803f1a760614072d0e11d390286464887d10e621fc45c915119da0d240d68509261608a42e1905e807f00fc03187e101420394370873a81cb028416d81d30d7221f401f9151147a03d407284990fc233b41268335067a3acc284940927520f4a284ca3d19fe27f45068a57111e48921e9c8d718222d645ed891f037a467a19ec6c5217d0cd607a86b905b621f40e98a3d007e0284676824d01ca126403187e100920e947ae94f30bc2136c3188335217d09368a88c8914b2492a050c2db03a61ae443e803f22a228f407a849901ca1f943f380630fc20e641268ced282e028467b8c8907a629644478c3a849b0e641c181d310fa45447e4828d0e7607ac55e82df049a22dc2f48866849b1cec10e887f022242541cc838303a60d444638863062a17cc071850881430e6401f82db03a621f435c80f50932505ca048cf707a500fe0318d3105b600fc45b8ca6807f0b6c03187e12afa21fc088873b043a430c69886b903a628f443e80f5093203943f287e706a2038c1a1824d1c1608941d28509067a2fac5f08bd916e600fc3cc875501410cf65bd8bb105ea103c19e89bb139e474496c8c3a8a132d7c5848b5514f62b145ab8b51169a4e0417a87550f360cf2126c62705b6018c3f0957d10fe0444861873b1a621ae40e98a3d10fa03d407284991d9a175c32f855f0d2e13149ed872903d6093418a8b6916aa2d445a687992a210c5601f831518762ffc5c3861d0a8d0c563cc8314807f2f645b98755007d0c561e3889514ae) (ReplayFast.packedGroup 6 0x43841e4431f98623a94611940f1d4a0f4c43b81d50ee6069452b89fd158621a44cb8923092a131ca1d87db0aba09862888f0483ab09341448859119230c443b81a514ae09844918f1f022207541e989fd086e15144cb42618eea18e432186470c5a4e1a0eacc5b2a7217ba0d2c1a51826075431c8261063e1f5c21d848308aa101450a448384c2093222ac31f18b62fb462a8261189e0ef479583d9188e1e5c447816f03aa1b540d28b491576018c5c494730e9228cc50e9005210110ee130831f0fae069460981d50c722e9462d8c55189e3e5c5f6891910ce101656a8c30863f313c62a8261188e1e5c0d28c1303aa10145d286391216219c3a1868510d621e41a881112212174405884950e2a288c4db831d063e0f0c0fb8bed073e2e22202c1d512160694609863912fa069460981d50c72242c6d3826123821a14a5292090ba229148b285590b6e449426280890afe006c7b24261834a304c0ea863904c2242c6694261834a304c0ea8639189e315462d8261174a3e5c5f6891910ce1c7c6184261989e315462d8799034a304c0ea863900c61c8c37d8c0123822fb41de828917121d54636875b1a5656045198a3b244224cc1a88b6b133624fc1ed8bbf00862c3c3958e3b022212e4260821d0fb6098493e807e85130e647a241d5834a304c61e90e11cc607545b582890792101421b8c0118aa2e243aa859d008618740318c4f18b61e642f28a3313d213dc26684f9092a304c3ad94db0e56131ca1d8fc5041250b468c44378eea0e644348d15124510168708c4f18aa316c3cc8e63174a0fb69148ee28793333c5638923073e0124749428983aa2dac6278c55034a438462d87991cc630f46098b491576018c62387d71d7630c432f86690cce098c5c487490512300431e85d1092a01f438a8a191b2628945188c971936432c14988191e16253402b859517da26944fa8529000e32941d6902b072a21b2144c7490f320f242f28a331462287488e8ba5072a19ba0eacc4f18aa06948708c5b0f32398c61e8c1300c607545c483ed18021d542f28a33143a10146238ebb223a197c1448ba4880b018c62a90e118b6313c3cc81d517120fb46008755080a0e841cd8bed16562e92202c1a51826190469543ed834a438460983ed199e1dcca37892287db06946098641189e438462d8e63188e1f5c75d8c310cbe0a242e886ef00fa517a0eac1a50d52304a097c773097e34ec097929c833b24341ca83f708f6120c0ce8a8d03a90b5e6de83fb05ae530a1e4cbed0eaa4fbc1dcc1d914710bf60ec89d28547526408341a5834a30c20fac5c1037f125426341a5834a30f46278c5510ee0f4c731923c834b0ee40d2827d119206fc3ad8590837f30c400f8c5504c62e2462387490b7a0bf40df8fa928b106fe62a8b89188e1d2474891c303ba1b4432d41a5911216f46188885080a40ac48c939923860e5400f87430eb60fb4623414383a63c12050c4551861018e01f81850142074c61188530142074c0c28063177e050c0c6c389123221a20a1c0a103a606145df83f11112313c01f849900c61f845f683bd031a2e949c7937b12662dac2fd86430df230046de8b890eaa050c7eb81f4831b074c5f68bbf11123e5c1eb8a5714b2063427394c705024f4418a954716d506360e98bed184630040c6863905f656645b58281148e2e220c6c1d318023e643d69503271e2e247eb8b6a814300fc0c29043034a1f8403180a107e222240c683c9298e08ac6ed873f09b22d4a0d2c0630142063443e8693156a513a0c6c3f10142069415181bf03190a8e4448499030a018c3f0879519c21e646768be51f9228bc48084fd10cd06fe0318185093200fc05083f1034a10dc0df8c4f1f1a2f920dfc8e511121f843f387e50a1210ec5828b4917da3be48f08c1313aa295c52d8eb513fa264c50984950b8602c415188850a1e1a8c4a589850a22163c3728165037e042470481dd12662ab42818fc88a230e248ba945d09aa2d4c96f83470692501c00a450f87121b742c7917528ba13345a98fb50bcd0a8e47282a28877239421d450991ca222431e868b087721f41514437807e567424c83f111ca0694050818500c60a8e6188bdf10fe2404236811109de40d45cb8ddf180a4e4c5ae41a5830a45840d288650791069622383f1111202840c28063034a21f449184ef10ce4dec3249368834b061461883f10932239c22388890142018c3f094f70092069421b84390876005496084d905463d74676833f15b621a491184d3117a2964a8e858c834b02843f0806329ee0fc424c88e7088e222443f87390e761e843c6811109aa08c401d83c71aa24ddc0d288c70a120c548438a5714ba28744d8893f29e63f74aad450987e204441e380630fc21cec24c88e7088e222401f8ddf11e611149378c2914ae297475a89b1127e1254a068fdd051a556a0d2c4d510fe22dc0d284ef10ce546c27e80b1051a4d2c9ba43f1830a0f4c1f884dd90e630ba216cab50b510fc60c283b887a721f443b8c5a879300fc78243158c7a06da072cbf11842300c75b8c18814300fc072887d182a039443280e510e61f84031803f01420c546de845b01ca21f424c8a3d22a20f2461d8c3517c22fd46038b7d0f3232fc75a82f50eaa295c52c849518ee266c74585bf0e561cec27581eb13c90f268a883c917ca)) (q (ReplayFast.packedGroup 6 0x3a461e83d72a6604ac6238d4903ee3dec6cb91aa8257111c49288890c6a34b43ad8cd30396248ca3892a501e20f4c32f8ecd02560b921e9c3d70a12483c59d41e1aa6612645f68b89022e03a42de8161177e0d6c12683d309063be462d81110eb6072c6e88c9f03c22e9224cc11707a618d496244839192407447743d381d2093462d811707a6232447789af0ec246d21e9cb891a9216f4074824d1df24cfc8fe8dfa82d71eb452b4117a1c205ac6098c0116d603a461e861d18b63be408b8bbf09320c5c05e935b07a626bc3b6953302221a3c1e689b51362343452b85c71546225a1e9c16b093203a408b8bbf18262dac05e8b8906c23be462d95330a11045e0b580e91df20f4c6098b89022e4cfc83c80551cc6120c62d8b6b06da02f444185098222135e1e68de6822f0f4c0b580e918b6304c61e8c0116d62e2408b89af20f2311c36d848389062e9208bc16b01d23be462d83d318262e246008b6b008630f430e89fb12e2045c24cc4991749045e1c4836d017a045c2e380e313fa36fc52b8e85022112660b58483986222040a8818e87a705ac0748b8907a6002c62d8c3d182605449b343d396d62fb46008c5500aa21d4099c2f50eaa30f430e8c5b1df204cc3d48c470eb6151a0b5cb8918022dac02180e9187a1874313816b07a617d497780e301fe1a742418bed037a108c4b889391a4a283c24c800b11de002c62d86d31cd21d8480f86ee893330f462a8d751281120e313905b050111567428ba4884706f41b9811887a705ac31384e305021d8463485f309560d3c1199047186105ae0b5862705020c7e6958105084505ae313816b063e4bbc2fa81a921b6459a18fc16b171235245b58bbf06c2300402180e9063e0f4c8d18679186110ee3138e7487a713343138c3d18022dac30e84950abe13d476689ef13d602c44ab8a11022e046c07181bd0be62fb434e8e7518aa0f4c02a431f899a189c61e8c0116d6187432f91a31d9a125405884f513de255c08d81bd17da39d4140416b82d60c7c32f9123234505ae31392ef0bea06a40b5431f971235245b58bbf06c2189c600804301d230f430e84cd063e315402a859d09ee27bc4f589571422138426285d70162045c07185f30d3a0f4e80688751cc50c7e313831f07a6108e73a83a487a7189c87c431f8016316c074896111de0ab2074c3d318aa16641e98c55122a36a45c4831f1802191c5b580430c5a308c2fd8c1307a631540058c5b16922aec582876102a22e94a2c80bd06da4cdc211828d140627f424a8957136e295cacd805b01d22efca47823117da52ac1eb80eb0bee12140f59065204619ac21bc795112d108e6118ba5266e460c24a828c880b117478243d390120a021d3d53302210c7e0808281a3fa0152126c00b034b21d402a41258c9232d48f986490ee63bb45f6800b00f223bc0929383174904963b98eed10ce0f5c1a98c3d0016047447b84a103d63c1484a88252045047608e865f216d04761eb83530845028603c86490ee634ac78284db1c3a515c092948109ad0156870818f174a069452c8e8b14ae26c44fe8c4f18aa018c62d879900aa047461180a118260a043d6875b049a0afc5f683d7063e4ecc695864716d60da46fc431fa71a4f0215fc9191e6509363ad84e718462e945c49337049a0a34438849523062daa140c055031e2e940d28a57143a313c62a8c010502340448c8b89206e447462342819802028408e8c23031e2e9462d81a514ae2fb41eb954716d60afc140885327a10afe05080550507190c3bf8532814301540c78ba518b6313c62a87990c720a0c60082bf17da26841eb831f28022efc1a98de50162028218fc639057e196414042bf923225ba141c0550c72063c5d281a514ae0a0c48c9133226221ac6698d43177e0e9c6234283823a315462781a500aa18e462d879914b23a2c031824d01c22e22126c2bf18a9047602a8c4f18aa316c3cc818f034a29647458063023a3a9460081e90242012c126828317120afe3aa83d285071d6c5738283044a080ca648e6a849b18b448c8cd2803f246400f411d80aa316c0c781a514ae30c4609862d174a26c44428af7022230041e687ad023a1d6c69193c080ab313c62a8c5b0f32063c5d281a514b6284c52c8a291d16295c4fe8063187a398c1268c01080a1674a3f8755103e2e244fb831f18263be472480552a7217bcaa24055987a2d245828c23132e3e4c442805502220afc1618958863f093403181a514b23a2c6278c5518b61e6460084050eaa2e2461e8e630b3a207c17387431b9a1aa40258e0d1e09093618f8b89086e07541264437863e2e240c78ba5034a295c4fe8ef9049a1dfc9bf93bb284e4ecc9f9431f831e2e946278c55034a295c4fe8a1d223a311c0ea8ef9182630f462d831f17da248c901905316d50c7e86981972775075666783c921a6248a0c7c1a514b6284c52c8a291d16295c49c8a1d189e315403181d517120c7c623879723b21d248708c5b07a6494c7b48395086e30f4731840505262064600823d0476165421d85bd031d10ee61e8c5b16922c146098ef9093e2b5c2fd8649032a2daa21bc69b2382190c99f431f80c6313c0d28a591d1607545c4831f1802438462a875518b61e641e984050eb64e62202cc55187a398c2f243d398aa2fb44d08c6c863f4e0c18f863d0df6) (ReplayFast.packedGroup 6 0x49dc24a811111920f340998a5713fa26c44cb94332aee2daa15dc09917120dbc62c426186a221f40ed8c5901321dd443482890df203b4a8f868100aa317449141db90aa070643e861a833f1c9ca1d87da832f26340fd414981ee0d3c11980150c5e2cca099c45517ad048e15a817f00d502ee05d87672932048ca0b8f0481971ecc91584a681774ce43b3839510da192472880bb0142032c3ff8f05024f2d4c80b40cb872a21b4728873909fa140c13040bb81320284489839528d234a402480bb01961a74428880703ba405c835934116a6117c9b58cbd09b20cb494684d3013a1972065c099030a398c0658a6300ba34946769467111d032e04c88b31e0a103480b40bb814251a44798ced1cc645446178fa5111e295c4fe85c301623c140ee8aac8143049405083951e8e02ec0998f050ee60e548e48211019628bc288855d0fb5028605d8133014201240928099024e22140a4801f0222398c03d8e81109e3e945ca8b7916b6306c1e6836d017a121a099c881024d032e3b98395272e12f425992f900d6032c2b841278ee6026406d8fa0824b1dcc06d8117024a4ddc05d87730266049c4428c2f172e30546158bdf180a0f5c2868a571bf22d72093c099022201ec7409593082a213c5ca8b79024e306a099c8811f420262092c125022e012409981498ee63872099c0bb0ee6048c78241258ee602ec09180991102141a091d37b125624ca08bc07901763c140508773023a248c86184db1b161ffc0e040bb90f203a43b98875014202ec4868cf9022d04763b98d26822f065c78240bb8176044443a80a1009203a404c8a49109e358c9ae959281d31dcc4a140bb90ee1dcc3ea8db907fe02ec6e3872911364f8c43340bb8ee61f546dc8067017612cc39387732706012444d91f50b7102ee3b987d5041236e41ff9383019615c44a18adf0092358a05ace670291026614080b5013204145d24099816a026405d8bed20f24bcc21240bb8016316c05a809909ce03a461e83d701763be476e8a572a8e2dac09293d08177002c62d8c3d11d202ec08e8bbe81772b1c25f8ccf0c7a1dcc9788523106a562205acb89188e02d45d280e9187a02ec5f681170016316c0918ef91ef5048e05a8ba501762fb408b800b18b60f5c07488ef17120d9c04c8c4703ee18f48fe8ef5198e1bba08bc05510ea02ec05a82ba817702643b38b89188e02d45d280e9017647cca28946f18aa316c7318ef90e921ea444f40bb9712311c05a8ba503ee02640748c3d16d60db405d800b133a316c3038c1281772dac8708c55171202d45d2836d188e03a462d8e6305c902d6623809901d230f45c48b4915762c143b3949916d6048c61181170c121aec1ca8cc918b6398c56d8c550f52304c77c8749111e295c52c89fd1d16170c4cb80b1017602d455681db2556464c39d87e12195048ea4c903f282e232400582ad18b5045e04c876701d21094734833c81cf220402a409981322e94073839501da0a02073c099174a067c5b580e918022e245f6824d01ce04143ad8c5500aa04cc39190ea81cf03a412688ef18b602645d2819f16d62e246238d4901ce0ab462a87a90a85039e61e8c131df20544aa44099971230040cf8b6b008603a461e81171846181418b836d0132304ca2c80bd01ce2fb40de90d5186221dc77c40e7a1c21834731849881332e240cf8b6b06da30040748117184647f402a8c4f0016316c04c8c471a92037c0fb8621144626dc09180e710a639f204cd1fd00aa002c0cf8b6b180203a408b8c2305d202643ca87d902ba039c0dcd0791e09039e62d8b8906da010c61e860516922aec5828bed11de06f41eb8c7b14ae296c52e8939142624fc2118b0b03722b0407382c305de25446f685e31fe10ba68fe80550016316c6278b89033e2dac1b68c01008603a461e8117184618145a48abb160a26644cf8d4b1a4a0cec50989d10b1e41e45f688ef037a0f5c63d84231e5e2c2c0dc8ac10f4a1e9c07382c312a502668fe80550eda002c62d8c4f1712067c5b5836d062e300402180e9187a045c6118b4915762c142bf8a5d13de298426393372046125425c821d03c607ac2788213047e0a54157939f1dee232448b86d31e5e2fb40c38c7b05d202622c7c1171e0915fe4db91fd00aa002c62d8b89033e2dac1b6902303d632b477145458f5207dc51087168a87300461e8b8917da0ee47e3448383b2267a0cfc117033e3c120f0cc3d18263be44918aaf2a91067e08b80e9033e078424184990a1f245c8cd44999826308c6008c3d18aa01548708c5b1df255243ad926b141a39244408f928907078407488c92336118e8708e6283c303a40f083d387a623ba0f0c0e9187a30040cf8bed03c2015408b838f184618145c49563187a300462a859d0eaa2fb460988890cc6248c93b8c47267e1ea44fd949683c303a40058c5b1df21d847348ba507ae078452b889283c32e9408b8c0101d227f43d68997092a06961469336833f0e3c94b80e91f72067c0d28922833f3ee448b8280825703542314117809a03a408b863503c2304c241812b1cc239947fe819f0b0e4fb2241c8c9090640741e9c00b1ae904ae09583a7849a316a095c04d022e0784609856b174a2e245df83550c6a04ac5f683a1192a34ac62a8c4705cb2bfc1d3412b809a045c0f08c130ad62e945df8b8906aa))) (q (q (ReplayFast.packedGroup 6 0x65c692870f073a077c21f88cf1f7a50a41a88aef16f910fe1e688892a1d10961ce8197114e34941e68889273a1094387950e884b34941e6889324521e546d18c090eb61ca40f5831b06a234ac00b8fa4873b077c18b8919073a1094604801f1a861d6c67c8d230e6510961ce81df1b46349418b870f04b230343b088710c962d64169836d16ed0e760ef8d25084a09646d1839d123221a43b08656884b077c48c81971b460e7493b8d25079a10943b0876918822dfc46690cd24523e745b0923f087d109648c9277079a21c44378b610c861a3ca1990cd00962ed40f5915716fd0e761e68351073e0e841c48cad063a0b4c0f580bd16c21d6c395801f0739077e0cb8073114e34944448317075a077ca7c43ff8c8618b43238bd917ba4edc5aa41df97b6368c69283cd03be09f45f383c99e5622045f241df922a3ef48be83511b3a2d520cbc07317be229c6928197114e077a1cecc9f003655ea169c3cd063a32b418b8aef200e4c4a12cc8cd04b1077e48c8da31a4a22240ef83a110e249dc3b08c271856483412c41df980a0f345ae8c85219a0c745bd83512a79065e444915129223a12039c95d1a4a324420a89770f2a384c1388073032e1c3c0ef80de858721b42ea829986a23c9a0fdcda310ad077e468844711120eb43b087ed2296407c3c9888109221ddc2c080690f7e1544169883d061a24548ea825322a21a3456d84e4832f01cc4048d2512ee257420a85df02c632442a7879511a2424408b8da3032e3394656894d03d628ac3db87832046037a0cbc0731a4a32443ca8977088e0c5c1a88367032e077c5bb937716fe190452941df9a4a25dc648879500e6065c1b4835306a21dec0fd81df18fa2eb20efd3a712e631f40ef8c0883f72d445ac8b611a12213c010419786d20d4c1a884471b4634941e688890b7a48740cb81fb16a24efc5af89151e3507eea248c332ada01e453881df98ce540c263848d1f95065e1b38447062e4ddc5bf8b7d0c8e32d2039cd2512ee257420a85df02c632442a78e1311a2424422388a7022e368c1e68317032e008c051894d129237b44d2896512f6077c32b8a7900e60c6c1a8836706d2030490e884f03f62dec70a93771d922de20fdc1fb1d4e3c147cf8b5b0c8e34220fdc0171e8a2d847128c2680e725dc0b18e811f2e0a64039814683bf349464889770a9e257420a85df02c623448488117079a368c7098197004625244b2894d131a028c058865f0f2a229c2de8ecd01820da465681eb03be07ec7ca90ed1f3907ee0fd87a901b1065e18e832106ce00940ef8657129a29e40cb41179b4634941e68117164a00bc5a082c3163a2d1c6488977073a1e5432f8b3d14f22cd41e480b1063a0c841b381eb29d22c321cec2c3163a045c592802f168202446d18d25079a222445388d1192225dc3ca865f073a2c343bd83c901620c74818835106d22c546ac8b090c8245ba1e4cecd03b50e767ca83670a4e2cd219ec1eb20450b0e08b8b25005e2d046d182c3122e2f0c65681eb05b62c340fb8b350eda41e46988b1510a62ca216dca7d0ef60e7c18586410c7a50fa161c02f1682045c5928d25167a0b0c58a82db05d3239446682e485b72cf408b8b25005e2d046d18d2524521e543d48b3505b632b40f5869f16590b965a481d316610b6e1aa8357161a37fc58442c3879a00ac59888e51e562cb44408b3883b7213c594412181620c840f5869e822f349408b8e8502422d044658b468243349408b8e851b462d1c4bb88cf119a2c745988b3d03b61d8405e88711611045e2de8da3062e198c5988b2d10fa00bc5a081db016202f4584864705862cd4669875b196a50dc48c938f022e048478242c38c8e368c692831705862c345778f9506a20d5458e8b1523c6388c36442c38ed24e34a2488711192195c3d4907e83b701c4037806d00a602440278051079a0c74190835103b62c243238d2b285e07dc58687692a724e344388b15119240c458e41db86da1a3c58695391629070643e8ae882af15342a5889682670b6ca8640e790fa02646f9865f10fa076c0ab88770586070404c8f1b1a121be4073887d110a2f5c04c8f1b11920e3462d907905d22e94099808b05ca295c0f5941318fa27f482a899685d30e3491c42e596d6026418b883726d10b0e43e875b0c35055e43e81571abe21f404c87750586546407342c390fa2fb404c87750d02316c1728ba507ae076c32f8c3d11de0ba419e839d182611a49d993670942192416181eb193e2094395848d0e710e7694f867d2a2d0cf643e82e501321dd43408c5b10ce552c9b38c1328064a7a174c87d01cd0b9643e80990eea1a04172950d020a248a0abc87d02ae07049c8809885cb21f42dd867704221a7c44087d900aa186a0abc87d02ae357c130d4290131055e43e826102ae0b9433d929f0c360f2404c8775073e012c79a42e590fa2e941308b6b02ae076c32f8c13017a21dc15dc87d18b6186c73188850a11055e43e802f18b2055c04c426190fa098404c8d5e84c321f413086a90c3509860e0875f073a21f4438946924ee504ca1488c90931076e43e8261174a0aec1a881db110200bc62c805524ee50a44128bed1b7a0d4c5df41db90fa09845d282bb06a2197c34f820d0cfe16ec94f8c5b0586076c62c42c390fa304c34f820d040607ac5d28aa5110a) (ReplayFast.packedGroup 6 0x364c0118b8506da2d9c0e8874b027203cc00a85ad04ea05b43a1865f24a6225c62587950fe244e4a4a4139826a04e4322804c84eb07540fd8da3079a22240028a410e220c6c16d802f1886008c5c2836d16ce23241a885ad01820c24a4a816d83a21c240abc6ad185903060e8816d27b9008e0fd81d5079a368c18d832105b60014017888914821b5438888c900460d4408b895d1a4a364c18b83ad061603045b380bd01721d940c885ad1e7221143ca82990fde225c38d840d1896055c7098275210106461858b5309020a640e48365002a012c11340c183aa07ec002871105b60c2c11b8337079a368c18d8321005e111c4448a4111920d444ae8d93021210940e893dd06f610345a989bf0bbe05b44b1815f01461d0c3be80c119562ff20b6c5ad1e72211479d80591a09001601781fb03aa316469981d51a4a0f349148da3064200143ca82db06360d440b68be905362d9c05e836d181e2e1426790e50c3d05b60fd81d518b22bf408b827f1a4a0f3444992290a9e368c1908023000a1c3c0b681911eb237b43ca82db06360d444ae841506ce384c2ef8b8504f2028c267877119021414538848525ad0a6e0fd81d5079a368c00282db06360d445f48e790eb232cc5a98fe48323368c1e68d25112607ec0ea895d212206443319433005e31646168c3916ce10845dd923f1cf106466d183cd06422574692922905360edc05190910322224c0b6831b07ce0dc47e644258616246ca3d43e79b460f344ae8d252122103418d835103f6075462c842117760f9c5b38fe51cf10f9e16d8d25245207543d38c4b12ba42440fd8c5908422eec6d183cd06360db48ea8b84800b349491480df0f06368c1e68321112605b42a782db00460c6c0fd81d5022e25746c9802f1cf2357c62191d5239e457c5c28bfd125e25341b6874f12ce2694655800485b709fc0fd80d884ff34940ea81fb1112202418b83ad057a00bc616888104fd0a6623d881707cd07ee43e91c703ab124403e8d25079a10941e4849103a60b6c0cb807d05b6124461384a7087e368c0fd8e7d258650a419b81d515de2dea0fdc49105b60f346d1843f0792232432f8299182a129c03e81fb2a4e214c5e542998c4e3b3414c886a83f70b6c03e81fa894f21ec24843c9892201f469283c92451124616d8073186110fe16d8073087e30c2243c11510dd10fe16d807d1a4a0f3444481d322a2109644b83c990f6037a16dc07d00e621f46f98098824320dc9dc407d80fa21f403982db0242005c61180990eea4ee443e94a901310486039807d10fa026407382db1b4634941e68889112e3a143ca88c90242304caa58d4327810486464877510fa18e431e812118ca23bc2ec830b09824e7a03ec0731a4a0f3403e8c3103a630941e488971d0a3b743ca88c911ca2f7c79980ad18550f2603e8bb100e60b6c61881d311124544313956e85235204255407d80e630c41e683c903a6349403e829087930f2483c8c2a8793074c615876d11fa21a41a88c2517be0e766d18cad03d63494474948324510b6e6d18d250eb6219c43688c906a248a47468cac85233cac13ec87b1851065e615807d91ca3092039c19700fa01cc48c863919a609f403e80731232065c01586391b460c5c435839f10a2386213ec07d00e624640cb863914bd01ce148819700fa18e40398da31a4a0f3413e8be72452224c3d4865f17c60b6c1a88d2a85b70f3418e80b12af10a460cb807d00e60b6c1ce829117c50e7603e819700e60b6c48a86391b460f341ce8b7315de0db41aa8fbb17510e7648a8639062e51248ee8947063a02c48908bde85b701f40cb89150c72368c1e6802b14fa3ecc0ea831d016244845bd8aef184e0a4631c8cb483ab0c5c5048b6f06ae2d3203ec19700e6368c1e681d500fa2f8448b829118660b6c18d839d16fa1dec8ee92c711410e761b6835516be3ee45d942db83d607dc16d8b7c85230754039807d17c2245c0cb88a70eda41e46988f0480fb075469288cf24521e5403e833d03aa01f469283cd119e224c32f81971b460c6c19080b10eda0d4469d83170baa1904148937714de251a148c8a7037101f669283cd119e224c32f92290a9e1e5479781d51012065c039811712ba368c06f878305222f8c6138aa7122e3d641529091064210840588bb50bb201f467c42919a4a233c91480df0f060f34449854f1e5e07540cb8073022e457c1488a9f17be25344978917134a259c1ce81eb03ee0b6c5bd439d8b7a25746d183cd06360c84002835706da2ec48ee8b7a85233494467922903bf220406f41d59a4a075412c865683ab349444488a71cc60f3403981d517ce0f245ef41d59a4a0f3444488a71cc6065c0ef81d5184e220471e41d58cae065c1e68da31a4a22244538e6324521e543ad872903d60c6c1a88d2d0642008c0ea88930cd2153c2de811712ba3cac8788b3f125e25e44b3800506da0d5c148911529522e02148c75b098e12e496b88a71e0a08ac4408b7a83bf349491487951b460f34619875b0e5251bc0f58b5f06360db41ab8b7d2a722eca0cbc8a71b4634941e68889032e077c1ce84250522115421f8c371cc63cac234c8811869115633188cf1d0910fe48b8c3320f249dc5d983a126e50a461ce81df114e349412c8291122e3494453839d04b210fc148c8890522398c742443f9b46)) (q (ReplayFast.packedGroup 6 0x23a458e4113805e2d040c7811305362cf400582ad16890a6e028807100a601bc027806d28622024031829a82270a6458480b1005e2d04028807100a601bc027806d031e50c40478091146628c449c8d250236044c1a8836106e6038c1968b15163a34841e083f708be2d1493b8929285d0a6e0498095103e44443ca87970e861ca459a4299831e00bc5a0805100e2014c037804f00da50c404980950736430406a80ed065a2c845928b3d00c60f043aa829b168a0fdc58e8299104228cc50e923b166a1d6c8e44299919223c414c429b812a1e6478888c911ca0a666ae8b3085070f041fb93af16390a0624a914084eb17ec5988b491dfe25143508017165109861308b1884cf229c5a34261910a2cb2126c1f70126023c11f824306ce0dbc1b6874f163a2d0458491f3164108663de8199216507863c7873a837f214458a41998fda22043c98553205a407a0c8c8771659063e4408b2c8303371c58a41639662183c30e8605164a2c244f08b28824321fc5a4411589c21d042f893cd0be9039e0178b4081530e4c9ee4099822a0264073828301510456054809901ce04543ba824d02424ecc48a89191de2058c5d28cfd2b024e1a0b1c0a901ce02640b18b6b0c8e557a0b1c0a9024224645f68115049a316c1eb80e701321dd448a93b31de2308c4648c13017a0da4a998bd7259646040abc795037d048608a80991e3602a43ba80e729be055a08ac0e7182602a404c933f0ed204841a88399074604541cf8ba516d618b45f68c2323020f5c1d3412181321da4073933f182602a40b58c5b02c6315448a94491db60484ab48b6b174a3ca43168bbf06ae2fb461183d7230105ae485886882c705ac0b18ba482d702a404c953929be46e20b1c0e71826300462d8c470f52058c3018b6a82c702643b480e7180202a4323938d10e246e44648bed174a05ac63d4157890e0262099c7270e521304101820d20e201aa073cc3100ab02a431c80e7188e220465a805481cf02643878df281530a0407380a9024302643bd853281cf02640548a7d001645e404c80a913b630f404c80a914fa2fb45b581bd07a62e9461880e70baa02c47728099106e40c45df40a9813202a42de86411a2e2dac0998ba5024202a42de8d170132055c1c693b882af026402a8409015218f432081570ed2012c31394c31e0904ce0ab8099234204ca0abc261050103060a889232a1902a605486310132308ca9c93b88153030431a80a90a1e118c24c40c1a1c2012c04c80a91826316c0ab8775018250a45d2805518ba45da0abcc5b180230f404c8c47025a2c9c62a412d873e245c185877b149e3b6c13781e3043102a605483d317da04b452b90e118b63be4747412d980202643d680c1074d02a60549539013102a65d280a90c6a0f4c0a8818f10ea0782054cba5013202a461840c1818204b42fd8c3d11121dd46098ef914de2efc0ab816317da0f5c76e835314ae12844fe81eb2599058e130849882af2efc4448ef9182630f418b877528262dac9b380bd06ae50a415d8c30825b222431e86310c92304c77c8c2316d64e4caa240c18182232478d877529be219a060c889135e50a447740238c562bda002c1d503f6186c017812d03aa09fc6288d2503f6008c38892290f2a00144448d5f21fa03045c2950323aa5342096c0051a4a07540fd80230e2248a41e688930a9e25745f48415054a045c01285df02c624bc4c08da3030e04b45b3836922aa051a096c27f000a34940ea81fb00461c449148c510f2a21440608bbb170a2f4473c4023805e055c44481fb03aa05b4520827f005e3144011800503d608dc0fb8c431cf2357c07b900b0c5e0e1c3ac812d03022aa20b6c1d504fe00bc628800503d63494914879502d9055e00281d504fe31440f581fb02ad008e13f81fb01b200bc69281d51112008c4f69229000a1e540f5816d83f603040abcb85023f357c1c2822b023d03060f581f72046310a011c00503d607ec0ea8da3079a00bc5b3802303ee0db48668c43063a303c0588e79231e408c34387d88047075401780c10046222418b83ad170a055c48d83850321055e0ea8d32818300bc00281d50181008e00281d5004600bc060c7590eca4c1c6214023805e00140f581d51b460f345b38023181e02f4866868f063a2e145dd8351061608ac133402383aa2d9c2d6891b000a07ac4ae8da31a4a0f340118bbb1e120d5c0a081570182310c5778b85061633bc4238795112e197c32e8c2c804707ac0118b8503ee310c0ab80c18b5a246c0b68f390e5e0c24260908f19d601aa011c91b06160e141378f3b00963dac616400583f607546d183cd11120c5c1d6831b06420d4416d800511921c44520802f004603045b38357017a0db45dd8c0f170a0c2c3b881911e723cec2d6816d8f9a1f648478cea8183008c0fd81d5079a368c18d832101620b6c002802f1112290438888c906a207440b68b8502720d545dd900b0e9603cc00a82750eb216b469280c1061206640ab94951e7906662d68199150a162c32f8437107909d62d6863b227a1ee40268587097e1dbc28c416d911207ec0ea800514821c440e88023079a368c18d82db005e3164464835106161dc453680c116a634ca011c1fb03aa00bc62c8d3303aa07ec1e68da306360c8405882db000a00bc621888914821c4446483511a4a) (ReplayFast.packedGroup 6 0x24e3ad8d3b15d2221443e8b051a5618b457693a7158a2b8493b88c9017a21445688935159221dc1b68b010cc61422048c6b326b1023e0e08b0480e308aca85406fa8222e62036cc2b001630b2029cf2902590146395848d193d013e0178b41011e2c343b4804f119238cc0288191168a06041748b1d167a0afc3254051809e2d1c453808f161a00bc5a0876916620f4c467839f24b62d12027cb4703b62d1c0178b41011e2c340278b310c5a56640df404f968e013c5a288a7011e2c340178b410ed21b540288b1d073e54e469d8b15164a014c13a86350c62283c5068b09164226c469291450f2a50a459e8b27166a45dc394958f1621014e0178b41011e2c3402881d7163901465a3804f168a023c586802f16821da404880512b3233f458a8b1108360d4c08b83d7139e2cec4d8865f0cc60b0c5924051888e1b545a28b47114e00bc5a0808f161a18d43138b09164a03049018b10809f2d1c0478b0d005e2d043b4809300e201bc03680530122013c028800b167a08fc92d920b163a17ec1218b2510f22c6420a884f16520004a1395392aee50bc5908b15161212943a3835d228246fc22b4243968e023c586802f16821da43548adb0096214416b8b14847f2d1c0478b0d005e2d041c681be84731a0c3ab418f87ee29d20b1c04d0c820ebc083890d1b4d048605e86171a3d045e1eb93ae82270e0c8e440e78962174204ac4e10d21023e073818f00a2014c036806f00e2013c090942f022607aca18808f0122045c04a87490e9e2cf4590810100162cc45a28bcd047e25c40b18da91da240d427785fb16522c24592811b053602f411c416380162d144648917055a2c740b18b10847f002c5a28cff1a4a08fc4648917055a224458e83d7162108fe0058b451da240d42778b2916122c9414d8e8304730aec588409580a201c4029806f009e01b4a188093012a41144cc899b1b2628cc9298b4500162cf403187971039045e028807100a601bc027806d031e50c4090942f022607ac049809504721d0c3b08b3d00c61e5c40e8a33143a045a11cc35100a2014c036806f00e2013c090942f022607ac0c7943110d208e44cc8d93047e045e9298116847f0d4411b87490e9e2cf459080ed122e4f1c9bb423986a20144029806d00de01c40278121285e08fc3a48239167a09340768b10847f044c0f58093011e090c10e835110da17ec43488c900a2014c036806f00e2013c090942f022607ac0c79431046e023c04a873d0e76512c26687e1047e13dc5908adb21822c241b6836106e62c4458a8127163908fe049809513ce27a46c98a3324a620845a2800b1679048608981eb031e024c047809502422c840178b410eb608fc59e80630eaa0984822824306a2087493b886d0e7a23242fd84cd26a24442130c75b012602544cf899b19a228cc410881d11921e5466987270bf60a0211fc02f16821d6c0058105168a2c4414c82db047e0a0c8be859926f22c745848b2516520f5c6fc89cf275d08fe0178b4105b6044c0f58267020a2c440908261047d0b6e0828b1106a20d9c93b8917163908fe13381051622002c5a282990eb62c8411b8093011e024411f821d266e0b6c2fd82750c4e18d45078b25161224e488942db820a2c440058b451cea2c741eb92f5275d09865a4800b168a2664039826085330a640c08b1c8243044c19b812105b6039a1abd32b04250b6e3ae8fc905b6036c594412183d608dc0908b41062a0d8a090cb3d0eba1d4c0908093011e1cf439c821d0fc2090c9c49110866f08dc19b835701ce0d8e13380a086af0cdc3ae818f097e4394a1d925106ae42dc5a04357a1ca1e5419b8b3d09b2044c0f58093012a1d4c1ab899b1466208c090c8df11a604845a243578126023c822824306a20d8c1ba821d162a2c745a98346866f136c59484d50eba044c11b802f1682041418a82db0e760a340f1872509f653bc10942db8fe60b6a172c0e32a35044e08980e6824321cc5a441138226045e0c88b448227063c0898b1100a201c4029806f009e01b4a18808f012204840b18b1d05320b9419b8b3106ae045c3b08917236a34c481f8b09164a235c05e86630236146c4474117831e058c58e82990126025459e8063103e045c51843579652213c5a3433780a201c4029806f009e01b40c7943102420b940b18b1d0532024c04a8283167a018c40f8a33143a27f488e8b350eb61cac4388ccb1a4612545848b2523062ca2172c163163a0a641aa836d162a2c240b08b2905ca2cc448c8fb685cb0a6c59292c305b7213c5a4429b8bfa198c877894485330ba459e8bc305d22cf41418b31119e2d1a141c761011e024443881010b322c245908b25017a185c08d8971022f045c130416387ae0d9c0b1818191d223441724163a45e4eba090c07100de01b4029804f0f2a43b45e64113831e00bc5a0833702260cc41998351072a0e6c1e08b1d16124ebc0c089d1168a3a2c156829b1679044e0178b41066e08dc14c8b090092044c2fd818102420e548e0886d02c61d9c5904121831e2d141568b3d053628ec49f8b1d06e64ebc82483c1078e371c58c8b15083604820c0c02f16820cdc0c7800b10f20b6c59e8b19163a0a6c1b98a3b127e4124141840f03010cde15d8b3d05d22d1416d8b1d11b623c417242db87ee1aba15dc00b0ec214546648b451662))))) (q (q (q (q (ReplayFast.packedGroup 6 0x480c12f8b9685df02b45ef811d001630bc25383c703a630942108b5d037a1db4434835111d23bb42fd887b1852215454f885317623c6c12f8b7b172e480c1ce8c0512e227345068ec51a3e2b042098411161602e4177829b04ce0dc43338597233d129e4538ee2884302b408e876d08423bb208ec0ad023a334c210c63517050476615887b185221cc6178799114e3b8c43f80ad17be074c61288f100c62d742538bb110a637f460a89cd13a204746928e8b17e63d242f2927707321082253c1d3184a02b45ef81bd114e3b8c4398c2f078e30ac43d8c290f3223c40318f1b16f60bd41b981fb279638445cb41fb984a23c445388731dc630bc0fd89cd27ad02b62558bf3094e074c7998b7b0eb649dc2368f8d172e12c4617887b097a21fc08881fb1462134c36180ad0fe620cc23087cb1f862112269cc29184a30ac0cb80630eaa1e642f244bd8eb611b46698f33117e3f2474b8ce9091a0a32258c873094d12ae253811d0ee630547c68692894f02644288bb1071249da24fc7550f2e441488e40cf91d6033c51f449daa9a1ca210cc759043111de64585d887e741647568cdd0ec61fd4851411b837a0dcc21193150235097e47e957e833b239423b418f80160e0c0c7890d033a097c1f9443391022eda143d471044a08a470780151cce329a0bfc0150866426c19380cd02fe0a1c1df4327864e44ec70d449b80ae277a24cc9f123bd04ae320839b025503a612b800b01d23a4c0978048890f01fc2ea44859342074c51e447b81120214a5644778b3a28d42f2446396b62f747148bf088bf0e9469d44578222105450d8b64825f04bc749443989c23f1221bd423273e33342da44258be6458c89d442190fa1d545bd42178566085a20dc20f23720e649888d028813554c54b43e78872263a1eac0590bb10ede65990fd0f4200521d7c76f20dd0e9e33883a70a6e15e404387030e0a11dc76743a78ce215f2128c06304a105be0b782da872f037c447425184a2312a1c9cc571252310a1bdc9051b3d0dd69d18c8686e31e9c3d2826686df1b1c4c541bb87aa06ea1b2c3951a02003405d43638536099a027c04f1eb10d8602791688063013c018849c80bf013c018805e86bb013c01890648013013c018800886ab013c018931a85ef013c17b4337809e00c424f43138062013c85d42e9809e198216dc04f21010b5e0188b12858300c4027849a857700c47c4429b809e00c44a842998062013c4a540778062013c03b4283809e253202bc04f00ad0a06027894884eb013c6414267809e37b2130cbe105822f72126c93f163d090e43b8bb0847f494c6228c111bee1c620edc7930aaa1dda081c34b02060d1a0ebd08f231d075665e915d1f6e040a0dfc8e917bd06465d98ba911e223a45dc800b17790606063832e812707445e4408fa04e1c2a02dc38514e100fe7738037a1fa4c0a018c031005e2bf201ac76b09b618cc5e7403180622b94427808e80671d6c1cb4031806a00c4019803701262bc401f903f15ba0604562819115b2016c564874f06e606fc5708617094a13d44f789570672108c71d8aed19722be20dfc19115b20604562805b15920dcc01f903f15ba024c578874f006a00c43138da915f207a471d848315d9016e0c88181158a00fc81f8add01262bc401880332a1a1da4a9c8acd1a62251c5708617094a02f402d4191807e350c0c08ac5007e40fc56e809315e200c401b8ac90e9e06442fd862d0c4e2bb457084a50db613d456689e7072a03b46c98af924762bd44408ae8832300fc81f8add01262bc43a78181158a3694566836d222e26646c9819115a20e2469b900f15c10646049803f207e2b74578874f03022b141b69117133207dc8db900115c1060601f903f15ba024c57881610c6a39645688acd235e2b240c083550e9e445c0fb8ad913323ecc6c98cab15c1060601f8e59159a05845688353207e2b740498af115921d3c88b81f71332368c47d8f951602045e43c8110807f00fc43b8ae8807f0644576809315e200fc31386350c622b1456e8b0115c223245938af9122e0ab456c9203159900fe580803f15f223f45828181022e2b220c0c09315e206043a78ea515b9060648b8ad91192024c57882ad159a2ba40ef92b6807f0644404803f15922ba443e81d7124500fe404809315e21d240df8ad9038200fc562816115a224040c0403f95ba2c040498af10f5220240c88aed119218745748fad13d228cc2f28881007d07063b39469050906fe4048191088e0704491419181262bc401a8031006e074c48a890b123218b45828af916022b6408b8ac90e9252fc0c88acd0ece006422e8add15c22b1430b84a506e60c4c27a4117ab32045a0c8c09315e252fc5668933022d024e3ad80930322036c49a838307122b745648acd15b206fc43181d515da24544858b3323962be4580836b190e1d5439d834f0fc207f4595879915e90756049819107122b641c18acd02c22b1449a8ac90eb6036c56e803100661874211897112ea3f5c57c800b16020754088888515d106fe049819107122b641c18acd02c22b1449a8ac90eb6036c56e803319a634c42fd862d15c22bb46a689751fae480c57c800b160106465748ad110fa06064288b0481272ba443e8b050126045e4288ad08127024c56681050eb634ec5748d2b0c5a220401e88771601) (ReplayFast.packedGroup 6 0x52dc9ea86e503760aea08bc77f017a170c087ca0313fa26dc52b80ad28522f7c4bb83d701324b24a938bb0815b22240008c2718561ea444788c91a821212000c0ad00022f7c4808099021e0e7c08b94271f41045e0008bdf021e045c0568901013224d4283410f815a00045ef8901122e043c0508117121a30bc04c88c910a22ec43ad8389014a21b208ec3951e8e245c4868775041e504c025826f060a340c8bb8c5d1ced045e056800117be240448c8f93182a24340879151180a309448b8c2b185e23245f98e490eb6281a087c75b015a00045ef8901021e189c1b8410f815a00045ef8901013221b41c48506800302b442a80010132074c47e8033172e043c5f987732706045c024811d1d8a15ea08ec0ad0002026447e811700662e5c0878bf3270601243b981d311ea0474431812f092a04aa097ca9f015a2324000809911ea30bc0e98c2511fa30ac0198b97021e2fcc9c18b5d022e2dec8a88c050c2604741c18bb10b820dcc17a81bd140633fc49f8a0d1fba45ac10a93d50dca0f6415d412ba8761c9c291812b1af21f6a095c7270a46147c3e290b8823b0474000887b013104760878bf30ee6394460a80010132074c6128033172e4e0c5ae8c050c2602b447a9151022e2dec47e8c2b185e2324614926b197e273452b8fdd13fa0f0455f928e822f00cc5cb810f17e61dcc0008099015a23f42238d7d041e097c289872a821f000404c81d3184a00cc5cb810f02562d7430e84e7009602b447e8c2b0b3a111c3ad8e2116f6010c1b988b501e9043e0568001013223f4615844711ea00cc5cb84e701d22dec17a88c9185e074c8a88c250eaa0cd413e40e9841e0a2412f804b02623782019c0ad0002026447a8c2f11fa30ac0e980e916ba043c60a8635286e2dec0198117025e29645f98e8b10f6134a019c11d015a000404c88fd185603a45ae810f182a18d4a1b8b7b05ea00cc5d8835311ea30bc1eb81d3184a232454f8c0522a23a3c2509439237a295c52c8a5b14ba07ac0f681f3016202fc05b8417083227f47458a13127e0b0415d84590dba06bc2b687cf0f2a2184394411d800202640e98c25015a23d447e80e916ba043c60a8033176230bc4648c2b06a618d4a1b8b7b05ea04748de840f1dc504761eb86d92ace045a087c0330d2503a60198bb12ade000404c81d3184a02b447a8c2f00662ec49018c0506a60f5c47e8c2b1192189c0748a13022e295c4d88dd3021e02c40f585d521c6197c9868bf2822f21ec28640e986a60f5c52d89b51126087c6e94033800202640e98c25015a23d46178033182a05845ae80e924063012074c0010132074c0b08b5d015a23f46158c2511ea30bc46486271a122dec02493d71d2601e64e981d917e500ce0198c050eb601e417d8b5c80f302b4000809911fa30ac0e9875b295207ec5bd40338bba02b4000809911ea30bc18b88fd1856074c61288c90cc617f47478a5714b627f450992031dd64a3c5ae8495016201e41c78bf30b3a1b940d787cf10be01e40c981a4800300044288bb102c23e82000c507015a229c00080e9122a30ac08b8c05185e1d6c0198b7b16ba02845f986171fae29640a68795192204720a6c0ad114e000407489151856045c6028c2f0eb600cc5bd8b5d01422fcc30b8fd713661ca40f585f7023b2e5c499862d1f41045e3ad80ad01d224546158033000230bc45384470c7234ac08e872921ca0adc0f583a51e0e045c4418799185104763ca8507022f03a431c8d2b00662dec056891518560bd40008c2f07062e5c6488a5914ba3a2c49f90bd02221d6c61580ad1192419c4418bf31852018c3aa829281d300cc5bd8b5d06e6000461788a7088e02b46128923037a1db40748105062a2e5c2248bf30a0e12e4021861d01fa1e543de87d9104a3244443873b14ae08c449c80cd029a0b9408c40fd8eda0c5408290231572086444380fd093a08c4a3883b718e6095207ec10520462ae410982b5055e045c21a80fc822f1db436983b71ded03a65ae8c25088e02b400088a712463014617920302a22e5a019c8a7088e03a408b811d172e00cc025815104bf1dd47104033823a00cc5cb411d8eea0474a098fa0823b045c6028775000230bc4538447015a2d749018851184a2ec448a838d1de23e8208bc7750a0e0e3469d8fa081d3141c0748b9712e62d740008c2f071a4bb45618c0524063092074c97316ba1dd40008c2f114e02b44648399051252cc5618e5124ce17ec61291511f260f040de8e7080033e8422380e910f25584056890b10aa01b4453800116f6045c5f9811d184a056451d8851127e2ec496c812582c22d7208bc001001604941fe90b681d302b44858c2510aa01b44538447172e3e840008b7b023a03a45f98159147624fc85e811681d3000400580e902490476005887500c502b608e809910a2047404c8fa1176202b41c19276815b2ec48268b5d023a097c6178099015a2f7c42a806d11b62e5c3ad8879138e34c40889561184a40cc602425f97623c6c08e8099015a2f7c468825f073a0294669439d823a0dc660a82ef909e026212fc11d01321db47cd937b16ba2e5c12f8c2526f23e8212fc76d023a02640568bdf240630146988fa0823b02b45ef81d3184a0474005876d185e21a4474835108422d740de84a7078e0bbc60a8d31180a454459d840f1762)) (q (ReplayFast.packedGroup 6 0x4920a6c14d00f3026403b8c0500f230ac21d8fa082c7233c8a3414d8132215403c806d185e233c0008c2700ee301401a8b7b17be045c5cb81f706ce0f5c4418c291cb624a495b8a570e9e28744d88ec50645045e42a807900da30bc6158099119e0ab203cc077180a1b5401a8b7b0002309c4048079185e045c5ef8923297e13bc0a68b96822f00046138079185e1ea404c88d9006a36445bd8163172e045c1168f48822f0264404811703823e8208bc09900f230bc03b8c0517e6220c08b416380ee30141ca8adb029b2fcc01a804d013201e46178077180a3e840008c270f52236401a8d9116f62a7c2b58b5d1bc604c630e80430b3a23644f38a0d146213dc2f282f11f8213342b98def0625045e0008c270f52236401a8d9110121b545bd84d3109e28c46f18c1480f3202403b8c05013201e448688751852018c08b8da50c4e3e8208bc09911b201dc602803516f600046138b97093e13bc5f9407980ee301436a8bdf029a2ec408b887900f104be17a84831a71045e01a8b7b06e60d9c5ae8b970c823ee4451816280f305345d880992ac2044401a8b7b17be0bd446c8001184e01e4a608b9680f301dc602803516f604ec1c18b5d15b601e496c4077813201dc28340c3922e00d4000903f0ec246d406140778daa16f41b88077185e0264467811707122dc46178035000202949b8886d0ece2fca08bc6d50b7a0dc403b8c2f02c22d743098099119e454401a8117172e0e0c076808d814a318203bc3710daa026403b8879025e375c046412f8706002c42a806d0daa04bc5ef818f24b504be5ae803516f6000461380ad282e2fca056c613094a22c203bc371172e01dc7528bf280ef00d45bd8001184e1b6c0924035832600d403b813117e501de0978bdf10aa00d4036816b184a23c40058077180a0004613819310f602b40318b4283271da4a548507013105ae3b4803503a6529431683708263229c47a854923b62b7a097c12f006b01dc60280350002309c61791510ed205ac61587a9026234049cc887117e62e5c3018b5c826330bc03b803522a2074c04c8131172e46e400b8fa082632f7c03b803522a2074c04c813102d630ac0008c27185e01dc53c8a5713620f5c602912916b905ae3b48077006a45440e98c2f000251240b580170c86305402583070d2505ae03b80350326454203bc0770d522d72056c001184e1ea426e407780ee1da40564077821201dc5cb83992966012c0b591a10ed216a423383fb05aa530a0b5cbb100ee2e5c1cc87691a7655ba0a6c851013101dea9c807715bd043e48082ee80ef00d432f82570c4e3b3461780b12b32482c5d88351073e2f7c4288dd3013226c447e887b14ae143461540358ed200d46028077015b34c44348c15071a1a4a03bc10f172e00d460288c900ee002c3bd891711fa24546178bdf013230941eb897714b62974509893f165e2d740de8f41296e0e348b78d3b0bf63e4c36f4077806a301403b8c2f04ae23d41b84077806a301403b8c2503a618e40a64077806a30143b480ad14b6284c3548b5d1856232436a807717be0e7c480816b1a763e4c80640778daa00d4602810f172e00043b480ad14ba24fc52d8a1314b228a452b89b10d522d746158c270f5222244648a9f088e0f5c1b481bd261a248c7a0845917e621ec17682f325da30a40318bb10d9a249c64b8dfd083207c413d8f2d057626947b6856f00ed05ae42a8bf31d8a4662087c035180a0e6408786272415043e8d08399006a301408786392415043e60a950d021e30bc47a82ee821f30ac01a8c0529662fcc612859d0c0a54344648001184e1ea40878bdf1202026444c8e6d1d11043e6158001184e1ea44448035180a1aa45ae8c2529662fcc3a3950d11922a7c22381bd12460d5443d8d25152900d60d2810f16ba06ec61588fd02d62fcc324803501c105ae0d78c2f037630ac48b8bdf11fa02648d08b9712ee295c4fe816b184a00041f58c26837706bc617816b184a043c5ae8001184e06ec60a8035164e2fca0ddc10f16ba06ec5f986492b321a4a0ddc16b035e16f40009364835f05ac612810f16ba0004613885500da25cc5f9860f094a069446488f52aee30542e08f9313290696087954b16b905ae0878b5d03a60264098c6470261043e0878b97073206bc61781a5184a1da40b541a5821e2e5c0d78c2f10f2215403681a507320004613950d08e223d45ef809903762fcc95e85068377257c98641af821e2e5c0d78bf31afa1dfc0dd8631182a10b434941bb821e2e5c0d78bf31afa18c41b841af821e2e5c0d791a1185506be4448809035e065c0e9920c835f000461381af111216f47438001184e18b472a8c14835f043c8dc8b96834b17ec30b8d7d17e5043e08785fb0c2630940c9c1d3029b0264098c8512b322ec208bc0bd17be38d452b89770132074c76e8c24821f02f40008c2710aa045c5f98ea313fe32240988bdf021e30bc036923b10ea30a2087c9fd14ae0004613810f07ae1dec8fc8c2a8263000461380bd022e2fcc751812f185e1da4087412f921a350a08bc77f022e30bc097839f24b504be08b8c2f017a0c5c0848001184e2f7c1b48dd9140633fc4db893f141a3b0c0978c1510a62ec48ed88f512163e4c4649362825f2f7c1b4885500da1dfc54f89c727e61524a138c25119249541c681bd1762) (ReplayFast.packedGroup 6 0x1bc000887d00aa45cc10f823b034a0084426879523ca2f1211dc87d214a015210fc117130e037c3a792b6842b06549bd81fb000205960f98261022e21f44428099022247bc20a884f1f4a2a6c60b8b951d4e115435386a507920d9c2848b3b2132295c4e68fdf02ca02dc36b827704f227f416041fb837e4774ace8000837f05340df41f396fa06945bc41bf84c207b408883c7037e065408b809903e621a41a8926914ba213c782893f182e2e0c9bd838d08ae2c7a0f9c9dd01323e4c0f8878300c6065408b8263109e3c149bd935e83e306bc0e141ed910a00020eac87d214a02620e1cc35034a306a0dfc1bf186e1e640d78c34837f392c3cc81a5183606be440887b1f2506963508197829a02620cac193029a02643b08e4b032a1ea43ad8986832b392c04c86a10e86098408b819502221da43b38b7917e20bd49714195910a3e4a0c9cc1702d705341774117822e05ac454809882d7045c0a6c87d00010496361842f086200543b0883318fe2dc4a4984610e41045e444836f14822384ab540c3a15a17945ba406d8b3a179482884f8806b0e14115844a805b13642d58520805309ac157826c801b471c000c00709ba001c43d80291856000461387a9000e074c0cb800d184a00d45bd8c2900c601b45cb80c317be0bd46368f13146628c41e08a1d127234943379253143e0e6c1c181eb1bc62d745d88333182a02c401640c380da2e5c0148063185230ac0008c270f52001c0e9819711120034612803516f63df42fd80c3180a454450f93a1066e295c52c8a5b17e6287449c8e8b14261924929829316ba08ec11e81948187001c0368b9710fe04447be8395120200046138c290052018c61587a903a6065c0068c25006a2dec42a8a9f1f663b1469b8b5d0b3a134c0218c151e2238c45198a3107a20f3c3338a1d13d2289c133871509a212643c4406d805230a46158001184e1ea400381d3032e229c01a8b7b223a322452c83ec805300d45bd8029172e01b45ef836700522e5c0058c2f001a001c453803501862dea036c029172e00d45bd806d16ba0db40058c2f000e003445380c38002309c43d8ee318522bbc67d862080db001c8ad8001184e47cc5f980072586301425281d30016454401a8b7b00522e5c0fb800d184a341c60a4029801630bc00381d3184a1d84014400d800e074c6128035000221543a18d91185601b4617800d172e00a623681bf0559003600080351b2230ac0038b7b184e1d3c5f993b116ba53141a892eb03a621540369151180a2d2c6124007806a000403c8c25000e364408b8c2a800f001c0888079184a026401a8b7b0002309c42a800d185601b448a8c2f0052030c5ef9561078e04945cb81f7256e0d9c97b879501be0b9c0c94125801a05ac61540c3801a30ac03c8c25018614545cb40c3801a030c6028c2b00f2309401a8b7b0002309c092810113662fcc644900e81870754615402998560754014885500da30bc04c88d117be30ac03c8c2506e218b43b086c9018500a642a806d185e02644688bdf00f200a4612400d800e044403c8c250132213c4288c15176218b40068b97038630bc74c8ed3035d003604c884f182a21445d8816116ba01e4612862d101200340038111006a2dec8e18da71b8e505c5ef890b03d62fcc6b08c2e801b01e46128099029a0034014d1c31f4100360d28c2f00f230940a68919006a2dec0008c27172e070c615800d136632240ea8c05201e00a45f941d580f21664612400d834a30bc0e18c2b000e044401a8b7b0002309c0fb814d078201e46128cad06420d441b680b1001a36045ae41c3800e044404c803516f600046138d9103771ea41168258834b05341e08079184a00d45bd8001184e215403683f710ea2e5c61481f7223a288c4db831b06a20db4685864716b9053604c85070782001c01a8001035e100c0d2814d22ba0ad494641af800e0264ab08bdf00f2309401a8b7b0002309c42a888900da002ca7682f511b62d741b9845113a23a2c43a8c2907e24ff20d2c00727d62f7c1e0811100f2309401a80010806101c1c1814d1392100415a8ae3251a006c65e85350ff6069448a8da70c5a07520d2c001184e30bc01a8b7b18561f7c6c887a90f26018c713414d87062f7c04c8c2f11a2001cab08079184a00d45bd8001184e0cc405885151856063c1b98b5d01aa05320c9c7610fda20fa0c7c7a9246505ae03c85151849001e4418006829b30140008c27185e01e461280351aba245461580bb08ba1ea45f98c15112212942ff8fd114ad001e43c8079184a00d40008e5b000e2e5c0a68bdf072a0f9434d91c1065e0d942fd81c2829b001c5cb8001184e30a443c8e5b185e01e46128099006a2dec46885151856018c6c88f0b146219bc1c18506800f21e40008e5b185230bc03c8c25013200d45bd8c27000e30ac08b8621191229640a68c9117bd05360008c2710f230bc01a8b7b00f230940038c2b022e188451189b7024b00d45bd8001184e07dc2cc8761180a21c488d8b5c822f00d45bd8001184e1d3c0808bf2800f00046138879185e0eb404c803516f62a7c6c888cd0fc6447434a8a191912364c5128a591462326c2648cbf1e560a4c897854107be0bac2b4826712f227c413d80070a5101e604c803516f60004613814d0222045c5cb8079109e2f7c2838c151b42))) (q (q (ReplayFast.packedGroup 6 0x53402f8c1100f2311462d806f174602745c391970e9e2204626823f144626dc02e816122362da204ec881015d01be0b2953900de017c0b28e6918a601e46088df7188a053462d8b8700f6470c4408beb14863132037c16500be39a40a6807918b6398c440884a80bf0274037804900f231145c3805f0e9e2ffc08a87610c7a4374277814d18b62b6c232805c80df54e40b2405f822a166461d8761013a2da403c8c45156e08dc024816d177a523c7348beb21ee2e8c994919700f6189c6988d3b08ca2ffc30e806f1ce61c6424a84a30bae3d0c0588e571916347c04f89711b46017a037c09d16d204542cc8c3b02da2ef403d86270ec234ec11b80491a6211945ff861d008639a403c8c45291e2fac5108a2306760ce4068806f01c608742f98291069d045603c814d00f604543b48a69025f3a940f4411580f602740a68049022a060409793de83030d347568e530ece0b72097cbeb18a601e479b8b870c4e02745b48c45029a2ffc0f48c3b124604bc6d39196822b01ec0b283891a7604540ad8735068d04560a68079013a01ec0b28195071234ec3138ce316d201240c08bff03d230ec30e932518a63cdc62285f10bea06a40cf950901ba069400a86cf0466195408a94b0834b2e1c02192fb1ee6087424a8d6900dd067e2148a4b034a2d4a0cac389009206040f486271b9603fc6c181950be2067c2148a4b153a06963ff8f62833f189c07f81950be2541c1c48d3b19c64b7ca84801501ba3dcc25a8a9725f201ac157848e832b056c643915c8303007c1a6417f80ae27e204ec165029a316c0b0805c80f3053462d805d029a316c04e807920f2484a03cc09d020a01e45b48ba30eda4de461d814d11de065408b862721ba38fc1db411797d6053462d8117182101e604e818102fe1db49bc8c3b029a01e4064c161039618d473a876d1966041402693790b064a94a4380f1019252aa0cac09d0eda4de461d814d00f1027604e817f926a059204ec195029a1d6c04e8635274e334c1d08922813b314c0c08bff170e1d540bf8c11032a30ec3079325029a398c5b48043013a3a2c4f583e909f2133424a8fc9098e1f8496a409d98a605fc0ca8b8716d2067c3ad8c2f110a05b45de82cd11020274a6d865f034902760c08bff18a605fc0ca8c2f110a27fc5c38b69033e1d6c6088c3b0c1e0b3444094db034a0274a1681f4834b1d6c1c4886d110254b432e8f1d069217b47038fc900ca05d4817419f8eb606045ff8c111876183c0a68c5b17d63f5c2a389d122a24b6444291ec832b05340bf8c1118a606045ff8c5b08ba18b45b486170eb6348c5f58195170e3f5c4ba819f1266484a0cfcb6903022ffc316875b1a464acc64f8195170e010c69583511822185c5d194ab074a02f459981e306d6113a0cac14d18b63424909417f82fe1d6c69d838902c905fe313814d06521d6c0c0845d090a2fac3138c53029a316c69d8d31032a006c0b28b33071a0e0c5c38ba3033e1ba43598ecd02fe04448f683c31f9e273c4d882c2833f34ec1c18627166611746538343113a1cec21281fd238a081c0eb41979a761acc35b801505b208bc8098221074906560c0845d1a6234ec0258627032a1ba435986b71d9a418c849801500fe0334a3e8291064e0e94106828704d1065669d8ca702ca0e341c194af01b9060603d877301b505b60a694e082cb05349ef4117910a4d24088407b829a01ea068c043084502ae47e81d30ec21fcca628cb30e763b7c9de825311c501be5c38ba3232e0db412240218f964e52004c8890d3a00840d78195001205940a68f93110a1d6ca6d811700de0e54694939710da4e44050864d01a2131c395819f27b6158c32e8e070156381c63a82c51dd2021455e8e6a81a31d6c1ca886d0c9a4e5c694888502da02746b6855f091a4be403580d11b8505b632693970cba472410886f300ce12dc70380ab81560604239825c822f053404c8851100e54e4010814d0132045c0ca8f93110a04440b68a3102ca06bc0e180091bd61e640f980a1109e45cc6d78c1682cb00240b28196801306540d781c30042045c4448197114e3e4c44282ad022201bc1e681b92836037c057898714ae296452881f3109e22bc4558fa503ee28744d88a2919e22a6c60b82cb12b21e241e5871b06421a9c05182790a7e12240044195804206541ca8b71032a06bc010869d029a3e4c04c8165110a0e543ad886d272e106c8fb9507244206942e585cd287a19743658c8f010e021477482351cd506961ca91530662016439285d882cb06bc0b2416f9466295c14990a9197e3cac14f816e832b000443e8099032a2144a9c8806832b21f40ca8bc482cb05944c3419583e6026403781af0386008408b816d1462213c7828c1707122b6c5b891730a4a37aa0b2c8a71f262f141d68deb114e3e4c13181f30e92018c0e187a90042045c444884f1e0a305c1c48a810d4e19bc19b8a311f4a36bc56d9172825712fc31e812a8043008400040fb841e1da467e8e210e56144c074402190fa3c14010888103850086a9c81f304c221f404c88850222105401088891246045c3b08e6900de05941e4836705f627344278c17162e2d6a010c1f1000206fc08b8021055a01ba010c02103f606fc0ca831702ca21a407d83a4804307ec0f98783037e0654130937b042a3ee443393770c7a) (ReplayFast.packedGroup 6 0x2862de875b1112008c44094db110a00cc0e9809901923a049c7811123de02844e680d10c5a366c35585f125663bc4a3a805101ba2e3410385bb0cba05c47e940d1909e56445ca90bd16f103263ad888100660afc05d95390066074c04c8851110a04447828b8b222a38940648dc920fd02ee0e9891526f203e2050c5bd1112349421f94e2804716f401981d30c8602ec65a80a1280200040118f04819321445d48b5107ae268a05dc033020200cc06888890b7a00cc0e98643017607b4064809919ea038406140db83a60362064c8890b7a00cc0e98643017607b404c8d010186233432b40c39502026205dcd7d0175029632181d31afa487c05d4033829a00ca051c7690eb6018c1cb8f0f11ca1d0c3ad80df018501d64018805002a343c03a4077a9ea1afc09483832a7235448ae84a9202101c673f83e68067054405180330cc6026406480711976233c2de8761014a05849bb80db021a039434e8d6b00ee327c44281eb022248648f7808b049a2972086c0c9014a058405180330cc602640388cbb119e16f4a0a810d14ae27f42e193a9034a24ec5cd410da432220c1cb40e5819202940b080710ec2054405180330cc6026465d88cf0b7a0edc65980db010a03fca0a926d01ca12542e089fd14ae07b490c40e58ec211247f688e31dfa1f8428540a580e21d840a880a30066198c04c80c91976213c46785bd001256445ca8b7912ee36c47bd8a5716b63e7c4fe94f71f36112422d8e7a81470324734807080f31d3c8ce40718066026446780c9014601c4072888900f21d6c0c040798b7a00cc04c88cf0192028c0728889014a248c4338f9b00f21932052c0c9111216f40198099119e028c07280a500f3028403c8000814b032401980a300120e2443685fb01490396444838d045654f44918d710ed208aca258b5280e30324072876900e1039605185bd111202ec22d80090066029606c8099119e22242de8663109e03945f88e49141e28344fe8d250b82055c74440a38146000406481610b7a22240b688d72a7200cc04c88cf0cc62204031803d072e33dc06f8a5914b603640ce8e8b142623145ab8bf924aa0cda051c0c902c216f4444816d11ae0294a9c80330132233c3318077110200f41cb8a5713fa028a01ec03d035d028e08685bd1102221408886a70d4a233c33185c3016215c41e0906114a233c445783b3076a057c0518147130225ec14c827704e62fe493d8266814b03240198099119e198c2de888902a2029452b8a5b13fa284c0b0816d11ae000444281111d02170c0d28e49115e056442e819f2685056606481610b7a22240b688d70066198c2e193a9017a05640cf8b54834b2e4405e8b56814b054406480330132233c2de8663034a02940d78397110650d408841af9112067c19441a5910a22042224151aa7203260198099119e16f4331811d034a01dc3ad888110a23c145d58bb70c1e032406c8063222a167491e8eb51c62295c24a875513fa1cac5b7820f28264bf2064cf05013221442de803300ee221408881a5023a198c0a88b8b08aa295c4fe92fd284a03220d2c11d006602642de81af034a054471b88510b4106960d285bd023a00cc04c888929160264a148b7110a211aa0d7cd850131069608e8099035e06946c241afa84202620d2c0330cc602644678077034a295c4fe83ea834b16f4449888523de054495c418183da2a02096c1ed022104767528f04806700cc75281928067000401981d510fa06bc04c405faa1a04741314033800222040968c37006630cc3d48bf50e8e16f4000888910fa398c02f8b9911ae502464491a714b202c49a98577112100ce2de8001025a21f461b803300be2e641ca8d2b0c9a06049a9412d8066017c5cc80fb872a03b202fc03301f6053404c8851176641e402f40fbaad630dc5af8bf5013221445d9953916fa003c4278c330302305a02fc04b16be2fd4096940a806716f402f80fb11ae32340008885281a26d4686803318ee171207dc14d037d00ce02f8033186e03ec0d281bf813242940d7c1612409069647e80ab170503ee02f8033186e16f446b80fb015619349b040fb83da22244778b9917c22d7c1b48c8d0b7a0444a0692cb136a1e5468680c1a036131a02fcbe117ea16f444480c1020a03ec3ad8c3716fa000443e88850132248c08889c100be2d7c02881eb1ac103060a685bd18ee30cc5f08889013205440608c3716fa290c234800080672f845fa85bd173200cc6198c770e8e29e43d48dd480672e645f08809111200cc43e88850132248c088927704fe273485e8b7d071a48120c0c181126a2df20c0cbf50b7a235c5af8809046e1d6c0cf8be11fae2964ab581811112248c433937b014a005c4429218833f1d6c0c083891f1a34ac05288810079060644488c919f20ef20accb4d16ae23c42238809237a2d9402e89d110ea3a2c0318158822f074c7d24115857e1d6c665873280f72fc41638c0280df074c04c88511f4a3b545d6405fa6f63bca003c05d03a621dc003405d80de01ec080814d18b6017402f8b69029a316c0b0921280bf04540a68c5b20da30ec03d805f02a22e8c08b8006822b053403d806f18b6245c81f805c80f701bc0a6807b022a05b60e08923207d059604e8006822b01bc03d80d1829a008c0034079910a027405d8a8080df0534003816517fe)) (q (ReplayFast.packedGroup 6 0x10c44481d317520bd47a79345092a22145268ff3124a27442284147800e008c5d6863903a62efc5d48bb90116049c5b78adb074a1bec5da8001268a12545218432828721d49fc41259f1602b40928bb68257041405d80f881eb049c05d8bbd10ea018c5dc808b00923a4c5d4808b16a22ecc0938b6f02862eaa05dcbb3024e022c7a78ba9177201245b78b511112008c5d680bb0eb604ac5d580430c3a167407a87e102870ee41f040bb80462eb44448bb317722ed405d8377124613ba082c1270116002c3b090fd177a008c5d68599020a2f2c0a382ad029a0e9469d8143175d053673a887b2ae1051e5d988cf024b21ec5df410580162ef40118bad0ec2049c0458105063e0c547e48eaf051a3e44674800b177a008c5d6812701160c7c3138baf020a050c48b81250371050e093808b074a5314781413d975e000443e8f02824f049c099c3771e09049e09981270c2904ce08a88c91a860642093c1271772002c5de8023175a1a34094c8851761049e45381150ed220246e680f2822b001c0118bad0b3204540938ea50285049e0038023175a074c0f48f04822b001c0118bad0c7246e43b48ccb0b32022c0db804b0266050c04a9587050e085c84781d72126065c212410780462eb2045c0f30c82041c04588612416041c0938b8b022a2ea448b8bb901e6022c43086411a162ef43a188c916de1d6c5da87a90252220c116952e8253022c3ad8bb5024e2e2c08a8ba901e651a45d58b6f22662ecc0838917177223245db8063093d049e07991f717610456083808b10c203cc320920b020e022c43080f30c8234ac5b7808b176a090c5de94bf0ec22ee2045c0f30c82022c436410781f203cc320897d171652d45b78fb31752219c3b086570eb652fc5da41019752064400381d311a22efa07cc243177903ce5d88bad004621dc5de408b87462dbc1d08ba907362e2c32088671192090c5de8bb110fa040449180f90cbe022c0798bb481170e6c5c586411a260d443ec8bc5067a022a080c87d177e24545dc94bf176a00cc5e240f98c82219c1d0887d1a2617542e88877177a248c07c90630fb2130428b40f991022bca079cbb100162ef40118bad0e1e22045e540bb97561d1c3d488090daa2ea40118bad11122a1c000887d124602ec5a881bd01ca2dbca8687691716373463d8baf1a4a0d52072c59d03b228e475c40bb80462eb4354810716de52fc5c540af8d8e2352050c62b09b61d8c71592b301ba17d204ec76f097e18dc2d9807d0a460834024407d8c6e423c834407b86fa16c42d68b53151501463e88aa0806701f49c5402380f600cc0e9809900a2234405d809d01422e3c5f180e100462f6406f8b73021a288468683ff144626dc67a88c90ec221bc1a88aef025901ee07080bb0066074c04c8051119a008c2de80e5015e01ec7948c2a81cb00cc07986470bf6039407080bb01be074c04c8051119a232401185bd02860e240c68fbd0e862fec6209479094a0774a9d8dc481e700cc0e980990046014446680bb2382195c3b088710d9216f40a940e58066074c04c8051119a18b473a8656817700cc02888c9017618b466940bb8066074c04c805111a2564401180330eb60324028803303a6026428a83b0814300cc02881d30132145467a409d8066074c04c805111921da46a180bb19e901ee02888c92a190146050803300a20e5448c92770066028402891c303a63e7c0008051110216f405080331232350c9cc84cb0e863a441ca80e50046074c04c888901be1f5c03d8a1d28b607ac19692f9013a049c29685a51fc502764288e37176e48ec5d5407b8b7a028401993990e86008c8e18e910b3e03940e9809914ae38f41e08395109e01ea028c0e50142008c44485bd0066074c04c8051013a18b422e8001110a366c35591b9022217c4a3a8cf7110213840c280f301f2295c71e885107823fcc06e857122c6461207cc0df01ca0284011803303a602642de8a1d28b607ac92b838310a20b3a079c0df19ee2f8c9848c40813b03940798c1d17ba000402880e5004600cc0e980990b7a221404e8111110233dc06f8185261103ce01981d305dd03a65ee8c19175e2de41e3835b031d0146050802301e61d6c2de888901ca03a44dc8dc300a20844019958101f20004316875b1102366c355893c81f303cc0a1803281e70284019958101420e0c07988890b7a0394019875b1a56527437c80010eb60e0c4428881260a536c32e40f38eb600cc05081d310ce4deca6f40e58142145401940d1838e03cc09e40a1800203e40688033122a477407280a1004622143b08fbd022206341a8888123de037c83f8a57143a26c40808b9b16da2e44086c4a50e9e1c52080c5bd05a64efa07cc0e501a20284011803303a6026444480f919ee0004442811115023a0476a885d26ee220406f818525964c2405e8b5481f3028401981d30b7a0592072c0a10b7a00cc0e98165004600cc0688fb7122a117405081d3013222240c040d181a20386440800081a30344011803303a61014019917d01a30284011803303a602642de8001015e054a050c0a1000103263ad8d23031a0452050c0c90eb6008c01981d3111202847828d2326f211741d28ef0814300cc0e98099109e03243ad888500464e3c0c691ef014232d49bc85fb266e2e545ad8b79051a02f4866849514d5) (ReplayFast.packedGroup 6 0x49627189e282370df41a3410781fe17e2073c0e7090d041641f86f1108104061be8b5308f2360c0cd8ee881f305a416d40f59a8e121a079c04d220d006686f8018812f21f4006403981e600e405d875d1af61e3ca8140398eba419c31e8625007221fc73c403981761d746bd84bf29ce00e4928809703fe03d4080875d0522419c31f84bf0176340c6bd94e70072494404b909b016218f431486250f2a50f4539865d1186221c55a80f91b59040605d875d1af612fca73803924a2025c0ff810101eb019c9ed80cd10ee03d4a7241018eba419c31f84bf0176340c6bd94e70072494404b863d0c4a44eca3b888a81f33fec1ac8c2c80731d746bd80bb0fb2419c31e81ff0c4a270c07c803909aa03349d1888a807302ec3ae84bf0e5635ec30c8039104e093a07cd0fd258103d62c0853881771d74833863d0c4a222c3ae8d7b01ea1f6425f80bb020203e43f994eb1fda18647ba801501ae13549d141018eba35ec07a87bd0fb21f2425f94e7017603e47f680d715f61764443817702020fbc19f843521fa3aba080c2d9051d03e63ae8d7b01ea1f64833863f0c7a12fc3958209046235dc1d58eaf254e00545a981c5104a20a454483d508fd03d63ae90670c7e012431e84bf29ce1cac6bd810101ea1f4c3e18d451562176406b80cd024605e443980f301763d7c1d5889b28fa10a423f40f38eba1894079906681eb1d74833863f0092040431e8629097e539c3958d7b01ea082407c887b21d61e3c48e80d70bb201640be8177065e546c39d834309d24bfc23f83a8820318a425f875d1af61474a728579254103e63ae84bf0e560824a738d7b24a24f6c2ec943d29ca01fa07ac75d20ce18fc25f94e70e5635ec1f18fed01ea49449ed847681eb1d740f08d7a81e718f444540e5a72e01fc7f440bb8eba0c4425f94e70eba1cac6bd822b04620f8c833863f00923fa406b807f0e0201aa056c34519b502563ae84db01fe037425994a10925022e1c8923880db06a492f401985761b8a000c12716de022c5a88001175201b45d580f3177200643ad8bb5012a2eb40118007024a2eca04ac0190eb601b45d5812716de03cc5dc8755000204045d4813301162d440f48bb3017603940a18bbc803303cc0368133012a021c07c80ad020a2eb431380f517661adc00c8d7324120adc5c6819b21d64a4c7548fd30b9e50ea07ac133020a2eb4313806d1756049c5b780f317721d5400081011752022c5a886d503b2039405d80f513a64fe45de92d9110614f4492410581e62ee40938b6f01162d440368bab008600040808ba90266177404a8187150e008c30b8bbd000e21e45d98ba7020a25d44e88a1102363f74986896b078a0ba2082c06d175603cc5dc8023000e2ecc2ce808b16a2185c0008ba9024e2dbc17a875500863a2c6a589eb1fae387c93884f90e262ed2056c0f3177201b45d58001175204cc0938b6f01162d4469d886910da2eb42fd862d00462ecc5de88f510f22efc49280ad25b22ed47eb89d081f303cc5dc812716de022c5a8806d1756010c0008f4f175204cc5c583a51a7621b45d685fb0c5a02f45d993330db625d47eb8bb481e700040808133024e022c0058761177a008c156845f175901b600081010266049c04587671ca20e94036800b055a2ef2036c08b0002049c3b381331ca2505c1d240018266022c000876725e60a12000c095026603e45d9812716de022c5a88bab0086187403688c9121a240448b8bbd1772008c3aa859d175a189c0008b8b01e6062c27c40f393ce1244096406d826601b40058761177a34c4083406d82660254042808700da2ed43ad92771a6234a412d8bad00462ef443a8cae80db04cc04a80f917662ee40798bab024e2dbc0458b5100da00045d680231f162ef443a8bb681e7239446c8bbd10e62efa036c095026603e45d98bab024e2dbc0458b5117161b6c5d68a09177201b48c880f281f3348c3168919003e1d849d240f38252044204ac1051772025407c88cd11ca2efc0e98bb2812b03cc04a8105011604ac3b3828509de2ebc4808f02825716f404a810517722eac0958b8b00da04c45da813d176607a472f812716de1d540fb87a913220f7c1ee808b16a22ebc3058a87204228846448cd114b240941b0888e827b041404a8bab025601b40938b6f01162e2c5dc8131176a1d545a880430c3a16742a28cd1204a13dc24a84cd027a189c48485f48263041404a8bab025601b45c58bb9024e2dbc3aa808b16a2010c3ad80c9176618742ce81310c4e51c495284cd09ee279c002812c826304145dc8bab025602540648bb30b3a022c5a8861d0eb601b40938b6f14122e2c3aa8043150e201c99b821d051a125425c84f9295a279c4f789eb0ace349419c8a1121e2091c175831280db2e2c5dc812716de2eac3aa808b16a2010c5de8007121a21d45d98bb700c6187424f8bb50eb6334c6989337051a12542e484c100da0fe40a2412b820a2ee404a813d00031a6c5d98395024e2dbc3aa808b16a22a1c3138d2d1d62342c5da8bbf177a1ea409880010cde10ca04ac105024e022c095800700462eb431c8147029a02540f495870eb634ac00a83a524120adc87583db1d523de403f414d828e2eac0038023175a22245dc814d0eb62ec49a68ad4829b022c5a88baf0c162ec40458127000e008c5d68b6f16a2)))) (q (q (q (ReplayFast.packedGroup 6 0x7b4088808d014a2e4c86c8bdb07860584a9c8ea516b250549bb860116ee2fbca7889cf13a2266c4d889e91d160aa44ad40a5812e023400883d3013201dc3138041001200cc0f681112a7205849bb815100ba248c8f78cd302d200144e6925d08ae46445b9408d808203640208df080ef01dc006887d01323e8c011887700b901dea9c8041001200cc00881ed012e02641e98077011a1d6c17d82ef172a2d6c5f88bdd16f2307417e8456811b07b40888097013201040048657109e2e545ee8b7918324ed485e4077812e0264004803303da0444a7b80bb05de2e545ad8bdd16f2368460c4041812e00441e9809900160174011800903da0444428800100822e4c5ed8fa5000a10540b089cd2155010604c8851000203343b0800b00ba002401981ed02220bec9bb8041011a01dc5c78b4f014701148f240778012033404c8851000207b40888033001601743b082fb008202343138d31009234ec2328011000a27349d6807702ce2f8a03bc005139a286c03b8b4c811b189c3b08d31001607b422483b702a612e404280ff194e3bf482380b501fa1f04443407796c23634022c1df001901064279591172a2de45ad8005139a2c8a004c15102d600cc00881ed0222017401180a500822fc46018bdd001201d402288e9078e2d6c60e861d08c6283450b8d25127e10f47ee8c1908362de2020c0a5002203043b4804d01b60e0c78c808d00ee01043138d370be222e410d408d814a02ac06087690022036c1c1848500ba008c019808d1246369c69b8017181a220405140db812e03a2060c0ab0022036c06081472a19036e6e880ab00220e0c9bd8d3b00ee248a060cdd101563d3c04b805d004600cc00881ed0222026449188671a62005c5ed921516b102ae052805d002202ac1e982ac814b5264052903f282e232408a40a580ba008c0b580330022300c5ee84ef008a051a03ac13b0d520a8a022c00b022a23a402e40338022064c06d80e100222e645be8be1006630dc0f68111008a026485e89cd000a01c60a8805c808b030406d80a5021203841d280330022010403a807110e6231c43d848510c617cc031804506863a5a070c85502b205e4060403383da04440088be101b6002c02e8023180e00cc0708099082a0f4c06080a516fa0dcc0848761022a2e641d2800514c6045c459869d1ad64bbc6318ca6822f1d84005805d03da04441e387e12afa045c4d88f95063a32b461980b103d63abc30c8aa904620dd208bc76103da044420a800b00ba008c60383c7138a295c1d98c9112ee09c43c287950cbe30d40cc91a2822b002c156805c81c34bac05540c18022025c04c90a503da04440088be1012e026420a83d3014a036c5be8373021203847a38bf51a5a1d6c93b8c0711ae008c02e800b186e0bd47eb89ff13662744a06845126a60f042b8889b01620302070c011186607b40888be1012e026420a83d3014a036c5be837301c22e641e181f725ee0bd461b800b0ec2017469d8023180d038600880ed186e029408494171866025c04c80db16fa2f840708c0718ee008c521805d10ea30d2070c01101da025c69b90971245037e3ad92d706324cda06dc097019b0264061d5390285029604b8011037e2d7a039c881001900ce0c98011800e2224011801102be12142cc8bda8023001c01181d3002200cc0398b93237218b47d240738066001c011801117b6074c04c807316b2191cacc814280e7001c0f6811103a6026403989cd0ed20f1c20a810906d211441738851022a5664acf8e0c8067001c011801103da04445ed8b7700662e4c0e9809900e6273485e8c0d19723e92019c011000e008c5bb81ed02222f6c1e381d3013210544448033014a030c5ac8373019a303417a8451139a349479580e118150336008800700460532061c45d122a3572019c011000e008c08b40118b3200440198df3001900ce00886391a1205da008c1d30132213c06686390022003438f893302ed004606680c303a6026406c8033028618e4003888903a607b45bc80db16661d6c8e59471190e004439d8801110d00ce0f68111000e037c1e381d30132105406680c300660bd45c88b9508ba4ddc5a784511ac227340f58d2524d21e5487640df801a033406181d32b22036e31c871f10da4d14260867120c644840f6845d0d5622041d340cd818633dc06d80cd000e2f8c3d48bd9151e008c36a800d268a12544408be500c61c5450e816e819b00340f6811103a6001c04c817d01b60f1c20a80c303d218e444491210162220406f87d725962b540b48933019a00020bec657018607a40e99591018607a40e98099266a07b40888007078e074c04c8cf703d2222442a835b06e60bd40008a8102762d8459b80e104a1030e56d80c303a602640bcc383028505de0e980e982860262066c85301d1030e01c80071112074c0f680cd018505a65b68b8f173610540c7416583ca0aaa0afc1d3000e234404c4159812e04b20abc67d0019054ea38844128c504beace800c819b166409740b5819a02d20a8c8770019053615685150ae9051e04b8922828b158c3fe414390a2000209ec88500190236046805c808b30dc5f08c33173230d40228b7c826706d420f8452826304445e9412d81323162095c23115c634f4063412984563cfc5a98dda824f166c868410b8412404c196810b25c9) (ReplayFast.packedGroup 6 0x1d64108843680af015c51687ba828717ec0a19069019901e603c80fc83d316f406081430c1e000c03741cb8b5236d43b2822b27d603fc3fd9487039a0372095c3811aca072c68d80f71dde04aa08ec70f0b7a01040a180bd0b8a361c08e81e5853a030a03ccbd12096030c03c806e823f07ac0fb811f018507861b6804083bf1c3c0eec151022d062e427805e81f7014c07d80db14ee030a04ec0990f3202d203ec07d03161f640d9407d813a01f43e683ae83b31fe41bd41d58ec60c420e9c231062104963b2822b0249072e68d82df1ac9071e4249358832f23440cb40ad868202b20e2c6b31139003627f800c829f053c00641c38a6200320e0c6790019052e0a5800c82ab055400641bf8a5e00320ddc6c1001906e6358800c836f1ab400641b58d5600320d8c677001906be33a800c834b19cc006419f8ce200320cec6bd001900c6296800c8037006c27089bc804f009c018419b81123b7a0ccc749037500fe3b1803e832f0da40d84195891a35ba0c9c79f266106463b88dba82672374099412791ca049a0c7c90705610096012835c805b1d8c01640358ed600d20c6c37d1dd1062e31f9216830f1fd47ba41858ebe54d20c0c8e5247905f601780ba82f3123427d4047805e030a014c0470c8a03440144177a1fa29da014c22b008e00a20b7c65d001900a63b58d350052089c2f5416d8bf205ae1bc800c805308ac23a802924863c32057c841107a0c0c03a4001800202ba0b4c0010e99059e0008392823f000408f41618002240a0afc0010b11054e000864e829b0004a6c414780020b22053c001014d050e0008610827700047fb412f800254aa08ec00129fd045e00094d0822b00044d341138002282a088c00111d9043e0008fee8203000469940fd8002357a07dc00118bd03b600082bc81d3000473c40e580022902067c001019d038600084ce81bf000450240db8002440206cc0011ea103360008f54819300041d540c380022e12060c001187102ee0008ab2814b00045f440998002312a046c001177501de000891c80eb000449040718002315a037c00117f9018e000865080bf000460f405d8002194a02ac001181d014e0008ba0808300045b3403d8002310a019c0010f0100ae44181308047000404b8e78803f01fc24385930bad004e0219102802300041af8bbb2a462fa2005c001118100262ac8f870b69001e00090b518950006006800b000e004c004869b10fa0154852801105a2002443e8007003e139c02a800b03da01d4009869b0002008ca9c80411f39008e003887d02860152000c881000221f4003805500264912000c00910ee01743d4801f0e8e1674008800b000e1a6c43e8e6300aa1f8c4288f11014a00041e081eb14e9005e87487928027001c005862700120e5469681ed00ea3df400891b9032a03a2008c00b01f60022003c0110012002c1ca80ed10aa05640038d9500b9001e00680072b0a229c00f84e729e23034603800900160e547d1888100be018c6058b7710a21e643aa80011b5e38c401e8a310cde25a2005c0130016001e003802300de0022005c151012e004c02e80231f4a025c04c80c30016004c02e8023181a2e4c04b8099003e00240f6811116ee21443aa80010376067c604400b801a004c005805d004600243b080170056300c429818d000100ae65c801790fa0264009800b00ba008c3b08009122e00ac43780170c6a0bbc60140178026002c02e80230012245c5c98099005649dc604876110de4e740f68111079a007c273804b16b2014c326801726262ddc1b684a0805702340044013801201c403b800d10fa21dc02a805d119e004c2cc8761291e00cc60b40138012003443b805d10fa01dc01589af1996004c9a2407780e2002403b910b2a723c1203bc071001201dc3b0948f025d02d674081588157126c25640a5a6ae179203bc15100e200ac0f6885515020562038c071012e00ac444801f09ce00243138e7503d207b40888099135e01dc06c885d10a200040b080a516be30cc5be836d15fd029604c802b03da044400f84e70012189c73a81e9135e222403b88510002058442e800513ce33dc06c859d014a06ec5b0861d0c4e007c0218248814b007c2ce81ed022200145188a0d09ce33dc4448a7f169a2dfc89792db0fd622ac45687e912b2208c14b831280ef00243138e750ed229a2015c0090056240404c80771a5a02361c4814280ef002401589010132007c27380c9214a00243ad801f0056243402e890101322144000891703da044403b8b95183a00145188c15110252a460d8525266901de004810f00570034004875b19f234c4ace401f803e00ac0088bee8057025c00f811d00120e2496e805d00463a947d2401f8056025c03b8009133a002400f903f121a05b203bc097013200244ce81ed007213bc56d88c9121a0e7c1ca8a808057025c0b58bf10012026401583951a76258442880010eb654e40b08194805700ac5fa816b17e200240f68111172201dc486891700ba2fec0468d3b10a200043ad81612a722fdc5ab92ad16e90236004844710a23f6a03bc16b17e2189c0048ce3028500ae004802b0285010600483891f0a2dc43ad80df0812044c910823309824a2c7f4855701ca0cac7e284df020100ce42980008013025c07480090023008c038400980ee010400480330022)) (q (ReplayFast.packedGroup 6 0x39ba0ecc7ed1d5d075e0018bd100de043406141af8186069e0208bd101d1068e3ae8790834318ac26d8197836a17c20cad3eb28c1059626d94cb109231e20a4c02f00410506017809882471d7ca818d4f05c607c208bc3012779040e27684eb0e29033e07a806a8123080404840ad9e1a34d43b580ac813b06fc03f409184464ac41a58265034e0b54221408583a218ec11c407d8462040a036c091022a052202bc02100de00f402a812f1b320432028c097019d008e96f941d0691008604e802102a2045c09180510eb20abc034879500ae027c09b808502ca01b40118141010e1d647178195091a2ccc27285b300fa21020a0c151022e048c3ac879500ae027c010813703721e5402b809f0042008c0a881170eb2048c09b805127b2083430c87f3014a01c40438e2f1d8e04b4061805301b607ac09e8131082a32b40b789ad028233c466040518f2a015c04f802102a2045c3ac8123026e021c036808502ca01447178ec7004601f4715814b837205bc0a5890f001901f60438ec70e6e065c21a807d077d065e0dc816f0296381c0d1834e82f706e40a940518eb204dc042808714ee0c3441f88410b661bfc5998050826f43f453b87a1002a16b4213884082470544a41811680fb06841a7406d82a2045c3ca902302a2045c04f80230042015c3ca87591c5e01b465980b701fe1adc59985f9035e0652036ce2f056a065c0438ec700da12dc0358175037205ba036c2b51c5e065c043807d0eb2075c2d98e01024601ac0bd93a3041238ac76c81d3032a1404064806d026d075e043954f098600ec0d7c407081604541928348832f1d6487e8a770c321e843c68ff509be1a6203ec75900fa29840cb9023056a048c03581d72a9e4b5c23d93a304560c3400a90fd0b5a21020c4c01521fa427a011c057031206d4011418982b2062c02b8189035e045a0c4c09f0312015c3ca8183016e03fc59985f90df21bdc315875909c2211c6b682af0e5d06260cf8056816f1d641db40519c5e3fd430c40218042015402b819f02a21e5402b8117016e008402a818900ae246c38487070b5a188c0ef40218312015c48d809f0b7a008402881d90e1216c42d68b5308fe11f41848303070e01ac00a815301fe052c0d641d980421e5402b891b00a2229408b80b7839202da028c057035e008402b891b013e1e5408b80510eb232745a981c908fe0c240c1c1a5036201aa010c18300ae1a2408b87950041060e04f81830b7a062402b891b0f2a07740ec80a1076e10ac0e480ff1a9e1c246908efd1ad616c41ab914c83b31d640ee41838312077c04f81d901d1014602b85ad12361e543fa8051107a1d6408b402183061d64811802126d9077e04f8b5303121b0c074418980ae062408b8873036a03a20c4c759031106ae0dc81b7002906263ca8057037232720bcc30305c2210a05bc759193902be2d681b70e11027e04b80fc804b214c02f40018182183c05280010226036c76e904f0942295c05f80b713fa4234012405782b2077c01e879500ae014c04f8209015d027e0ef805700a61e5401e809f042202be811809c813f02740ef809f00ae014c3ca803d03c6229c0a881ab0eb21c9c6598ec7003606240f984db02f235b405781bb001a05ba0f9c9bd289a03fc0c641898eb232cc3938075284621340bc92a480af015c0c8401b803635ac0dd83b680af229c0d9809f00aa030402b86630211015e0ef803d00ae1d6404e405783c6027c0ef809900ae0272005c1510015015e45380e9007a03f40c480c300aa030405d8809076e07a407f81bb1ad617cc2fc81610c661334773806f014a036c20a83c3209e02fc05b81f300ae3b74250909d14b600943c38497091507ce01e87950a76130c3934189862e0a5415082a50f4e0a9c3ce8071016a42bc3ac83b704260f8c07f81d31dfa06241a8840d25ee02920f1c1e3013b027408441f1845639aa0f1c1df007a229c0f181858ebe03a407e818504560edc07f8d3e83c7077c3ca809f114e078c01e951f00a6015445387f501fa07b600080a5114e03040f68131022a353c07441ed882a40cc427804117a2017a0f1ca7701f906ce0a880e4813f077c01e8795013e0544038809d20461d6445381b303c603a407e944b0312521a0d9c8a701d21d640cb872701fa0edc0068759076e0374042951b0b9a05ac2f940afa1fa02bc98541ab914e03a20cbc4b90e4d0576428808c828703f407483871cc23ffc0ad81aa813f027c084c15100e1027e0ef803d114e030404c80bb0f2a222404e87a70f4a01d404f865f111a19a4133815d021207b402941098212050c05280c100020da40d980b10bb212fc0378197067a0c6a0cbc1bd136a368c50989cd20ea065c7a0841d053506ce052836901820c746d189cd1636064609e813082bb00f402081b3114e222403a8a610eb2408c393939f09720abc21b806b0496034c86b92d6813f02643d287a7013a000405281df007a16f406080bb0f2a07c40f9805302263b7452b89b103ea030c3b88a612046064439381eb0406057425c8321013e42c414041f581b60cf425041f3914e222403a81ec83e3229c444807501321e943d3809d0002077c01e80c10f2a07c40f981ed8072547c0f641f3814a06f405d805302260da47388b3b1bce1a9c352841d01720d8a0f8c109036603320f6d02314c2) (ReplayFast.packedGroup 6 0xf43d4800f01820144009809f00a600d4037814d0b3a050c02780c300c204a4098825129ad00d6009809f005e0a748258027809e030a009c097027a00bc00980e901fa00d400d804100b6030c36a800101da02d402980bb0212111c098800512e2009c02a80bf017a135c09d866b0f62068413a806f014e260c02185d30241009e00980e901fa00d400d8026806b03f40748013000203b4017812d016a014c084800f007a050c31181c50f522ccc5a98015006a04c403080c302d207dc72e8991143232241e08a2514b2223c32f804504e20a2c8f88098806b08cc01e80b50212066412c80c314ae04a401a838505fe49e450e8099029a4cba009c00101da00bc05a80530026064407480fd00b603040848005079a283402380550cc63dc426b804101620e1c07b904b00de01342ce860f1e6204d2023c109000a28c450689e701d203f402d80c30e1e030409680bb0b7a050c01c8041019a01bc06c859d0eaa010c1788fc1008e049c055404791561fa41894027836a00040cf81e3231d006e02d80f28003000404f801b004e00bc02980a501f60da43f987f70082071c07440278036000404f8177008e009c027cdf503c2014a013c001013e006c0bb891b06a202cc0e8800f0e9601e431d8085009a04fc06880d321fa005403585ad061244e4386805927b9006e000809f003600bc05280fb00a60d9c1b487f3035d006e04b806d005e000404f844d008e014c1b680410286003a000c097004e000401780e901fa0424029812d016e03fc00d80df014a044c3ac80bb02121c3c404813d034601c409885fb0c460104002841500aa02f44e680bf259645fc010854d1d561e0c027401b800203a4013801b01f902ce0bb891b03a20e1c3a58ee70eb243f400a873b0c3216b411884df107a03bc3ec80c502710286114941880e318bc050401b8eb232cc0da8177016e2d4c00d81c901fe3bf403840a181e2472a000c0fd01d2009c05b80ff010e00bc060812d00a604240d981bb0bf217cc26d85fb00de01b405280a100aa198c0f68e8f0186295c00089fd24f502860848fff008201cc09e802123ca04c2036c0fd01d202dc07f81bb0bf2136c2f981851dce01743ac80b7059a006c07f81bb1dfa17cc7f6800d0b9a546a013c097005e00f402980bb0212006436a800f0b7a03a407e812d014201bc01380a50226037c0368131000a10544e6921108a60b9c05980c303ee36347ef84a10f6603e2059c00f0c462ccc87e81c5002a08cc0e680a10eca2f4474d804b01ba09a42f994430209009e00c802701d101b631181c500da2ccc08a8023002a270c0644045877e426c8c740279236003c311819f036a06840cb80e50345006604b8013805e0304029803d021202ec007812d0366004c0528113004e02d43d48a79297e295c52d8a5d018626c4509893f026603f40748de506362f4405881f9008206f47a080b9115e107415d80191eda17ec41c4027802601d40178109022602940d9812d0182014c01e800f004e03f40748045004231ec52b8a5d136224fc56980c317a2010458d813107e6045a022c743229607ec070815c804f03a44048013005e042408980a503660304029803d023e273407e8045046e47545e880210132010463d8de50d2a06f40598a5701720be450e802713510116052803d0212030c02292b6823f0424692800502a204c44418098802703a4009811f02d2053414e80fc823f00bc01e8013036603040298191021202d43d4812d000a464451880c301fa04a414e82510bca01ba009c02f007a003c009811f03f6030a08fc44d01f9004e0d9802f025a0304029803d021202ec00780730042026434a816501fa047c9298991144632241ef833914b2058c14189ab07e601bc4048447005e113492080c3002601020b2c1b3005e014c01e810902620f3408f899082a305440b3411182a20442076c15101d9037e0a880de823b05443ee407782a201da03ac15100e903661e686690172379a047c19f0bb501e631b87630b6601e406c908f05720acc42290fd0392023a08bc7650456047487e8125022e00520aac19f0e0a05c40b780730b023b1c2e8411d82aa03fc0dd8435299a06b2072c70322561c1c27085b1039e131489d85da81271d9431b85b3257e0904049816481b3246c3b180790b6641dc847409399ba399c87e40798ec618dc0499259009243f40168f1506060052038c00d0359003e04b800f005e02d40388169029a036407e80e901c23312038c0fd02a200bc01e8053001e02d403c8a57143a01c43d4803d01d2397438a80c3053a04ba03cc12d02a201c412c8190801f00bc0078055012e014c07e815101ca01c40608663007a01cc1cb8a5713fa26c40748079023907fe48d81d10e96071a065c66b019502fe1ef866d017e379a007c097001e03a407e81fd8c5e03dc0d140f181e2068e0da85f280530e2c01a8028801f025c074802f00aa010409681a302ba473c0378053007a475400741a3805e008407e802f0082015402980e903460da41b680a502ee030a0d1c151014201bc02980bd007a068c06f8177001f003c06141a382a201c409e813a82ef246c185838503ea05da079c1a301e507ee3a783f300dd07d60e4842b090107ce1c28bd100960fea0f8c03900c610e429581eb96a6008a0f1c1c50c463ab421241df86fe))) (q (q (ReplayFast.packedGroup 6 0x4340658a2119120cec6688a5901d634bc7d5817e802300bc05480a7007603fc0928114801f025c074802f0012025c09681fd02b90026005802f012e001c06f80a5007a001402a80c100e6198c010839714ae296c50e8939142603a400481e9008206f472786e50d3a0584071800f00de043408180c302320d44a538010801f002c01780c1000a025c00380a501be01cc02a8663072e03a40048041025a297449f800f01862c8c0c8400f806a03f2004c00b005e001c0028073012e037c02a80c10cc60e5c52b8a1d004200f40eb80fc800f025c07e802f000a023c004891b004e001c03d806d00be113403e8031018601240fa80370056015c32f80508013002c0178005001204bc03780970366030401e8055089a030c3a7819300e60262004c09701d2023c3b181d3007e001403581eb00ce4a9c0ce80af262d001604b80fd000a00e409e8028800b025c09e802f025a0404074802f007a001406180090032003c037874f01be029409880170c46008400f8495033e174200cc0fd000a002403b808f000e01f4055807f00f6067c00c842916a606ac3fa84df0386163200cc08f000e024405a86cb1fc206a400c4005805e002400d808d004a01dc049804b00090026017800b026204b403b804101820024061804f014a0dcc051404f81fa00bc004812d0316023c0f580870fea138c71680ab191e01fc0ce805b0386172c0b74009801600bc0608131025a01dc0208009014a006c00891e500e6077200dc081294d00263b28083009e006c02580a10e8a0024031807080ef025c09e80fd00ee02cc06280e8816702cc05c80fc816701dc017812d109e017c01d810080ef025c0a1401fa6fa002a00ec623016601da002c7650c464acc059801f000a089474d8d77003a09a4424908f105e20c438140b981720eec053400183be0002062c12b0001007e00f8000817f042c000407b80f6000205ec409000102ee8ff800081732f0400040b59516000203fc07f000102ce9048000816326e400040afa6820002056c66f000102ae8358000815336d400040a78b52000204fcdab0001027692b800081373e1400040919a420002047c37d0001022e06a8000810b0844000408387220002040c37f000100ce00081eb0d660684019805903a64d0203cc00100fa3e1420484c10bb201fc0df8fc509be2d4c0c692df0d9655cc0b740778c464a4a038c00100e2070407a407181060002030c4f30001006e000804f0102020c00085af0976070400d400980ee0004040830b00c21d9404180710012005439b8e67096a06fc24940778002020418580610eca020c004873702d9002600080712afa210403f801f0ab600242ec40718fea169c420404f800208945ea404781ee34f4027403b83960002015c0010056011c043842b031a2a2c01d84af09aa07ba003c00103fe001c03581eb010e1fd427186b3016e38b49a0805880d71d9414e830b03e500de3f887c1108500c6000806d004e246c18183090356060c0358153006e11bc00a803102de4dac197406d800201ec48d81d10e9606ac38481a503064be418480a880b7067478b405380020dfc1158db517a20734025809101b900a6000805b0eb200a4530806b01ae055c2ec84b900a608c49398d7725ca404a033c4db0376041a032c0010eb226e47178f7f0eb200a40c190231c5e052c09b4053829e546ca9b816f2902428c0d494ac8027000404b807706fa004c20481c101ea176406a81f100fd01460288052804700041be8cb3059a008a030c0010eb2022a02dc759005208640f381d880b300041be834b1a4217e42158c8680a700041be807b021e06e40db858480a300040da891b06fa01ec38481c921fa01440118a8b00623d2a028c15b248d005e00087ed0c4607149048b330f820624270801f25a6076c00b404f8002359468d82310136031c850404d80020dfc056402d8ed61e42014d3d90001003e01a86370052012401686370b661d8c0cf8155001e06e4a434035800208ac1bf81d48053000401c8763005200d2023c76321fa327478a811d06060c2403580150ac2168a01bc91b039205ea01ac0d50702074c571402b80021d8c1be81d3203e061c01b84d500760632013c00112360df403381cf03622a2c0578b528037159404e85d8803306fc0b7401380020df403283f523d23ddc187400f800218dc07340079236000431192091666001c5a984290d6633547c7897f0d06081454b4007800201ec1be86232412046c5458069028a25fc0bc8848800b00041058201211e033a000c097005e014c009800101b6030c04f80a506d2069a000c02f02b2229c074802f0002057c080802f001e006406180070056000401780b5002602940298109000a4e2a00cc001114e01cc0914007805e0424009800104a2001a007c001005e02d40848013022602940298111001e006401e86230f5229e46f28a570162287438a8495011d004e000802f0026027c01a801b1bba030c0c7804e803703a401a8013013e00bc023801b00b6009a023c013013e00d41a8800f008b07140f54035812e03a4017812d006a030400080510026027c05a80530212111c02d80c3009e0db48259241028601bc09880550b3a183c3aa800508aa198c5068a3114ae43143728fc113fa1a9c352866505ad00d604b80e9005e04b40848001016a) (ReplayFast.packedGroup 4 0x1cc0058003001200140178131025a0944076803d001a0154074800f014a10f452b8a59143a3a2c91d93fd03ca01ba007c073005e001c001800b000a00240be808f088e015401e812d04a203b40f5819d09c601642f880f7001e01bc0a6805d025e48ec065924d143232246c9866d144a2964518878b00661ed41498277046e0bda007c073005e000c00280090016023c0f5819d00b203dc02084e30be217ec01e812d04a203b40d0829d018205a419b81810cc639b492a400d80160024002802f000601cc01e8131025a0944076800d014a10f452c80e91d164ff406180a7009a0654029400d81d201cc0178003000a0024005808f007a04b412880ed008a07ac060819d1d5a01bc0a6859d225e02b4518400980e60502003c0730291001632b8003812e03a407e8005000e1d6400180b1001e002400080b701fe1adc6b58065001a01843ec4003801e001c3ac85b3000618ac26d802d22e1003e04b8009000e1d6403a80e9001e066c07e816b000e1d64002800901d232cc03a800f0336005407f804702c1003e003875901d232cc26d944d00ce03f2004c09701d2001c3ac802301f9001e04b80e9012e03f4017800b02fa001400481a1025e01bc007814700821b5404b800701be0294096803d00aa202403980210022030c1b980430e9e)) (q (ReplayFast.packedGroup 2 0x57c713400d805e04c4004800d01d2023c0f5819d09c601642f880f7013e027404a80dd010a01740e1818302de381c0b98175017500360018073005e001400580070002030c0968251007201bc3aa800d1c4e0292006c00300e6023c04d80bd00d2070426085d9011601e400e81eb0026022411880be8013) (ReplayFast.packedGroup 1 0x12e03f409e8073000a001c005802f000604c4096825100120004061800d014a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h45 h58 h59 h115 h122 h125
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u115 Z2845 115),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z873,Z3713,Z873,Z873⟩,⟨Z1528,Z4112,Z1528,Z1528⟩,Z2226⟩,⟨⟨(R u71 Z309 71),(R u125 (R u121 Z3148 121) 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1034,Z3906,Z1034,Z1034⟩,Z1638,Z2365⟩,⟨⟨Z521,Z3297,Z521,Z521⟩,⟨Z1196,Z3975,Z1196,Z1196⟩,Z1829,Z2479⟩,⟨⟨(R u70 Z677 70),Z3446,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1404,Z4043,Z1404,Z1404⟩,(R u71 Z1997 71),Z2699⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2884,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z925,Z3782,Z925,Z925⟩,⟨Z1547,Z4130,Z1547,Z1547⟩,Z2243⟩,⟨⟨(R u1 Z370 1),Z3198,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1073 6),(R Z3922 u45 45),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1704,Z2388⟩,⟨⟨Z559,Z3313,Z559,Z559⟩,⟨(R (R Z1294 u25 25) u58 58),Z3991,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z1850,Z2580⟩,⟨⟨(R u71 Z723 71),Z3515,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1420,Z4060,Z1420,Z1420⟩,Z2035,Z2759⟩⟩,⟨⟨⟨Z141,Z2908,Z141,Z141⟩,⟨Z973,Z3859,Z973,Z973⟩,⟨Z1583,Z4149,Z1583,Z1583⟩,Z2265⟩,⟨⟨Z443,(R u125 Z3252 125),Z443,Z443⟩,⟨(R u7 Z1116 7),Z3941,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1736,Z2421⟩,⟨⟨Z580,Z3341,Z580,Z580⟩,⟨Z1354,Z4009,Z1354,Z1354⟩,(R u6 Z1914 6),(R (R u115 (R Z2646 u113 113) 115) u123 123)⟩,⟨⟨Z763,Z3589,Z763,Z763⟩,⟨Z1481,Z4077,Z1481,Z1481⟩,(R (R Z2138 u41 41) u58 58),Z2783⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3096,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z992,Z3881,Z992,Z992⟩,Z1618,Z2340⟩,⟨⟨Z473,Z3276,Z473,Z473⟩,⟨(R u71 Z1155 71),Z3957,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u115 Z1786 115),Z2459⟩,⟨⟨(R u6 Z641 6),Z3412,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1383,Z4025,Z1383,Z1383⟩,(R u70 Z1950 70),(R u115 Z2678 115)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3644,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1502,Z4094,Z1502,Z1502⟩,Z2188,Z2806⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2859,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z880,Z3756,Z880,Z880⟩,⟨Z1532,Z4116,Z1532,Z1532⟩,Z2230⟩,⟨⟨(R u71 Z313 71),Z3158,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1043,Z3910,Z1043,Z1043⟩,(R u1 Z1647 1),Z2369⟩,⟨⟨Z527,Z3301,Z527,Z527⟩,⟨Z1204,Z3979,Z1204,Z1204⟩,Z1834,Z2485⟩,⟨⟨(R u7 Z688 7),Z3479,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1408,Z4047,Z1408,Z1408⟩,(R u71 Z2003 71),(R (R Z2721 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2889,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u115 Z931 115),Z3806,(R u115 Z931 115),(R u115 Z931 115)⟩,⟨Z1565,(R Z4135 u45 45),Z1565,Z1565⟩,Z2253⟩,⟨⟨(R u65 Z396 65),(R u59 Z3217 59),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1086 70),Z3926,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1715,(R Z2408 u45 45)⟩,⟨⟨Z564,Z3318,Z564,Z564⟩,⟨Z1309,Z3995,Z1309,Z1309⟩,(R (R Z1874 u5 5) u45 45),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 Z730 71),Z3546,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1426,Z4064,Z1426,Z1426⟩,Z2042,Z2764⟩⟩,⟨⟨⟨Z188,(R u59 (R u57 Z3000 57) 59),Z188,Z188⟩,⟨Z977,Z3863,Z977,Z977⟩,⟨Z1595,Z4158,Z1595,Z1595⟩,Z2269⟩,⟨⟨Z451,Z3264,Z451,Z451⟩,⟨(R u7 Z1124 7),Z3945,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1744,Z2429⟩,⟨⟨Z607,Z3375,Z607,Z607⟩,⟨(R (R Z1371 u89 89) u123 123),Z4013,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u6 Z1921 6),Z2660⟩,⟨⟨Z775,Z3602,Z775,Z775⟩,⟨Z1486,(R Z4081 u45 45),Z1486,Z1486⟩,Z2154,Z2790⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3100 u122 122) u123 123),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1000,Z3891,Z1000,Z1000⟩,Z1623,Z2345⟩,⟨⟨Z484,Z3280,Z484,Z484⟩,⟨Z1168,(R Z3961 u45 45),Z1168,Z1168⟩,Z1810,Z2464⟩,⟨⟨(R u6 Z648 6),Z3422,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1387,Z4030,Z1387,Z1387⟩,(R u7 Z1962 7),(R u115 Z2682 115)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3654,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1510,Z4099,Z1510,Z1510⟩,Z2201,Z2814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2863,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z889,Z3761,Z889,Z889⟩,⟨Z1536,Z4121,Z1536,Z1536⟩,Z2235⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3180 u58 58) u61 61),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1054 u69 69),Z3914,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1679 65),Z2376⟩,⟨⟨Z540,Z3305,Z540,Z540⟩,⟨Z1213,Z3983,Z1213,Z1213⟩,Z1839,Z2557⟩,⟨⟨(R u7 Z700 7),Z3500,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1412,Z4051,Z1412,Z1412⟩,Z2016,Z2730⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2895,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u115 Z939 115),Z3827,(R u115 Z939 115),(R u115 Z939 115)⟩,⟨Z1570,(R Z4139 u45 45),Z1570,Z1570⟩,Z2257⟩,⟨⟨Z421,Z3231,Z421,Z421⟩,⟨(R u70 Z1097 70),Z3932,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1721,Z2412⟩,⟨⟨Z568,Z3322,Z568,Z568⟩,⟨(R (R Z1319 u89 89) u122 122),Z3999,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1889,(R u115 Z2626 115)⟩,⟨⟨Z745,Z3566,Z745,Z745⟩,⟨Z1431,(R Z4068 u45 45),Z1431,Z1431⟩,Z2051,Z2768⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u59 (R u57 Z3012 57) 59),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z981,Z3873,Z981,Z981⟩,⟨Z1609,Z4162,Z1609,Z1609⟩,Z2274⟩,⟨⟨Z459,Z3268,Z459,Z459⟩,⟨(R u71 Z1139 71),Z3949,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1751,Z2433⟩,⟨⟨Z618,Z3382,Z618,Z618⟩,⟨Z1375,Z4017,Z1375,Z1375⟩,(R u70 Z1935 70),Z2664⟩,⟨⟨Z784,Z3617,Z784,Z784⟩,⟨Z1491,Z4086,Z1491,Z1491⟩,(R (R Z2164 u105 105) u122 122),Z2794⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3104 u122 122),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1004,Z3898,Z1004,Z1004⟩,Z1628,Z2356⟩,⟨⟨Z504,Z3284,Z504,Z504⟩,⟨Z1176,Z3965,Z1176,Z1176⟩,Z1821,Z2469⟩,⟨⟨(R u70 Z661 70),Z3433,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1391,Z4034,Z1391,Z1391⟩,(R u7 Z1976 7),Z2686⟩,⟨⟨Z854,Z3661,Z854,Z854⟩,⟨Z1514,Z4103,Z1514,Z1514⟩,(R (R Z2217 u105 105) u123 123),Z2836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2880,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z896,Z3775,Z896,Z896⟩,⟨Z1540,Z4125,Z1540,Z1540⟩,Z2239⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3184 u58 58),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1063 6),Z3918,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1696,Z2380⟩,⟨⟨Z552,Z3309,Z552,Z552⟩,⟨Z1286,Z3987,Z1286,Z1286⟩,Z1846,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R u71 Z714 71),Z3509,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1416,Z4055,Z1416,Z1416⟩,Z2023,Z2755⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2903,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z960,Z3831,Z960,Z960⟩,⟨Z1578,Z4144,Z1578,Z1578⟩,Z2261⟩,⟨⟨Z433,(R u125 Z3241 125),Z433,Z433⟩,⟨(R u70 Z1103 70),Z3936,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1727,Z2416⟩,⟨⟨Z576,Z3333,Z576,Z576⟩,⟨(R u59 Z1332 59),Z4005,(R u59 Z1332 59),(R u59 Z1332 59)⟩,(R Z1902 u69 69),(R (R u115 (R Z2641 u113 113) 115) u123 123)⟩,⟨⟨Z752,Z3572,Z752,Z752⟩,⟨(R (R Z1454 u25 25) u61 61),Z4073,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2061,Z2778⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u59 Z3058 59),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z986,Z3877,Z986,Z986⟩,⟨Z1613,Z4166,Z1613,Z1613⟩,(R u125 Z2310 125)⟩,⟨⟨Z468,Z3272,Z468,Z468⟩,⟨(R u71 Z1148 71),Z3953,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u115 Z1778 115),Z2448⟩,⟨⟨(R Z628 u69 69),Z3388,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1379,Z4021,Z1379,Z1379⟩,(R u70 Z1944 70),(R u115 Z2674 115)⟩,⟨⟨Z791,Z3629,Z791,Z791⟩,⟨Z1496,Z4090,Z1496,Z1496⟩,(R (R Z2168 u105 105) u122 122),Z2801⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u125 (R u121 Z3138 121) 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1022,Z3902,Z1022,Z1022⟩,Z1634,Z2360⟩,⟨⟨Z512,Z3293,Z512,Z512⟩,⟨Z1186,Z3971,Z1186,Z1186⟩,Z1825,Z2473⟩,⟨⟨(R u70 Z670 70),Z3439,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1395,Z4038,Z1395,Z1395⟩,(R u71 Z1988 71),Z2690⟩,⟨⟨Z863,Z3696,Z863,Z863⟩,⟨Z1522,Z4108,Z1522,Z1522⟩,(R (R Z2222 u105 105) u123 123),Z2840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u115 Z2849 115),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z875,Z3715,Z875,Z875⟩,⟨Z1529,Z4113,Z1529,Z1529⟩,Z2227⟩,⟨⟨(R u71 Z310 71),(R u125 (R u121 Z3149 121) 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1035,Z3907,Z1035,Z1035⟩,Z1639,Z2366⟩,⟨⟨Z522,Z3298,Z522,Z522⟩,⟨Z1198,Z3976,Z1198,Z1198⟩,Z1830,Z2482⟩,⟨⟨(R u70 Z679 70),Z3470,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1405,Z4044,Z1405,Z1405⟩,(R u71 Z1999 71),Z2700⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2885,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z926,Z3783,Z926,Z926⟩,⟨Z1561,Z4131,Z1561,Z1561⟩,Z2250⟩,⟨⟨(R u1 Z373 1),Z3200,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1074 6),Z3923,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1705,Z2389⟩,⟨⟨Z560,Z3314,Z560,Z560⟩,⟨(R Z1295 u58 58),Z3992,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1851,Z2583⟩,⟨⟨(R u71 Z726 71),Z3517,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1421,Z4061,Z1421,Z1421⟩,Z2038,Z2760⟩⟩,⟨⟨⟨Z161,Z2909,Z161,Z161⟩,⟨Z974,Z3860,Z974,Z974⟩,⟨Z1584,Z4150,Z1584,Z1584⟩,Z2266⟩,⟨⟨Z446,(R u125 Z3253 125),Z446,Z446⟩,⟨(R u7 Z1118 7),Z3942,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1741,Z2422⟩,⟨⟨Z592,Z3352,Z592,Z592⟩,⟨Z1356,Z4010,Z1356,Z1356⟩,(R u6 Z1915 6),Z2647⟩,⟨⟨Z766,Z3591,Z766,Z766⟩,⟨Z1482,Z4078,Z1482,Z1482⟩,(R (R Z2140 u41 41) u58 58),Z2784⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3097,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z995,Z3882,Z995,Z995⟩,Z1619,Z2341⟩,⟨⟨Z474,Z3277,Z474,Z474⟩,⟨(R u71 Z1156 71),Z3958,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u115 Z1789 115),Z2460⟩,⟨⟨(R u6 Z642 6),Z3413,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1384,Z4027,Z1384,Z1384⟩,(R u70 Z1951 70),(R u115 Z2679 115)⟩,⟨⟨(R u65 Z821 65),Z3645,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1506,Z4095,Z1506,Z1506⟩,(R u59 Z2189 59),Z2808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,Z3757,Z882,Z882⟩,⟨Z1533,Z4118,Z1533,Z1533⟩,Z2232⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3173,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1045,Z3911,Z1045,Z1045⟩,(R (R Z1661 u41 41) u49 49),Z2371⟩,⟨⟨Z533,Z3302,Z533,Z533⟩,⟨Z1207,Z3980,Z1207,Z1207⟩,Z1835,Z2486⟩,⟨⟨(R u7 Z691 7),Z3491,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1409,Z4048,Z1409,Z1409⟩,(R u71 Z2004 71),(R (R Z2722 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2891,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u115 Z933 115),Z3816,(R u115 Z933 115),(R u115 Z933 115)⟩,⟨Z1566,(R Z4136 u45 45),Z1566,Z1566⟩,Z2254⟩,⟨⟨(R u65 Z399 65),(R u59 Z3228 59),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1089 70),Z3929,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1716,Z2409⟩,⟨⟨Z565,Z3319,Z565,Z565⟩,⟨Z1312,Z3996,Z1312,Z1312⟩,Z1879,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z732 71),Z3550,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1427,Z4065,Z1427,Z1427⟩,Z2043,Z2765⟩⟩,⟨⟨⟨Z189,(R u59 (R u57 Z3002 57) 59),Z189,Z189⟩,⟨Z978,Z3864,Z978,Z978⟩,⟨Z1601,Z4159,Z1601,Z1601⟩,Z2270⟩,⟨⟨Z453,Z3265,Z453,Z453⟩,⟨(R u7 Z1126 7),Z3946,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1745,Z2430⟩,⟨⟨Z610,Z3376,Z610,Z610⟩,⟨(R (R Z1372 u89 89) u123 123),Z4014,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u6 Z1923 6),Z2661⟩,⟨⟨Z777,Z3613,Z777,Z777⟩,⟨Z1487,Z4082,Z1487,Z1487⟩,Z2156,Z2791⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3101 u122 122) u123 123),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1001,Z3895,Z1001,Z1001⟩,Z1624,Z2346⟩,⟨⟨Z500,Z3281,Z500,Z500⟩,⟨Z1170,(R Z3962 u45 45),Z1170,Z1170⟩,Z1812,Z2465⟩,⟨⟨(R u6 Z650 6),Z3424,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1388,Z4031,Z1388,Z1388⟩,(R u7 Z1965 7),(R u115 Z2683 115)⟩,⟨⟨Z845,Z3656,Z845,Z845⟩,⟨Z1511,Z4100,Z1511,Z1511⟩,Z2203,Z2815⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2867,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z892,Z3762,Z892,Z892⟩,⟨Z1537,Z4122,Z1537,Z1537⟩,Z2236⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3181 u58 58) u61 61),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1056 u69 69),Z3915,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R (R Z1687 u105 105) u113 113),Z2377⟩,⟨⟨Z549,Z3306,Z549,Z549⟩,⟨Z1214,Z3984,Z1214,Z1214⟩,Z1840,Z2560⟩,⟨⟨(R u7 Z703 7),Z3501,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1413,Z4052,Z1413,Z1413⟩,Z2017,(R Z2749 u113 113)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2898,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u115 Z942 115),Z3828,(R u115 Z942 115),(R u115 Z942 115)⟩,⟨Z1571,Z4140,Z1571,Z1571⟩,Z2258⟩,⟨⟨Z424,(R Z3235 u61 61),Z424,Z424⟩,⟨(R u70 Z1099 70),Z3933,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1722,Z2413⟩,⟨⟨Z569,Z3324,Z569,Z569⟩,⟨(R (R Z1320 u89 89) u122 122),Z4000,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1890,(R u115 Z2627 115)⟩,⟨⟨Z746,Z3568,Z746,Z746⟩,⟨(R (R Z1450 u25 25) u61 61),Z4069,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2054,Z2770⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u59 (R u57 Z3015 57) 59),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z982,Z3874,Z982,Z982⟩,⟨Z1610,Z4163,Z1610,Z1610⟩,Z2275⟩,⟨⟨Z460,Z3269,Z460,Z460⟩,⟨(R u71 Z1142 71),Z3950,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1772 u51 51),Z2434⟩,⟨⟨Z619,Z3384,Z619,Z619⟩,⟨Z1376,Z4018,Z1376,Z1376⟩,(R u70 Z1938 70),Z2665⟩,⟨⟨Z786,Z3618,Z786,Z786⟩,⟨Z1492,Z4087,Z1492,Z1492⟩,(R Z2165 u105 105),Z2796⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u125 (R u121 Z3132 121) 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1006,Z3899,Z1006,Z1006⟩,Z1629,Z2357⟩,⟨⟨Z506,Z3288,Z506,Z506⟩,⟨Z1178,Z3966,Z1178,Z1178⟩,Z1822,Z2470⟩,⟨⟨(R u70 Z664 70),Z3434,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1392,Z4035,Z1392,Z1392⟩,(R u7 Z1977 7),Z2687⟩,⟨⟨Z856,Z3663,Z856,Z856⟩,⟨Z1518,(R Z4104 u45 45),Z1518,Z1518⟩,(R (R Z2219 u105 105) u123 123),(R u115 Z2837 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2881,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,Z3776,Z897,Z897⟩,⟨Z1541,Z4127,Z1541,Z1541⟩,Z2240⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u125 Z3186 125),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1067 6),Z3919,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1698,Z2381⟩,⟨⟨Z553,Z3310,Z553,Z553⟩,⟨(R (R Z1291 u25 25) u58 58),Z3988,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1847,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R u71 Z717 71),Z3510,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1417,Z4056,Z1417,Z1417⟩,Z2025,Z2756⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2904,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z962,Z3832,Z962,Z962⟩,⟨Z1579,Z4145,Z1579,Z1579⟩,Z2262⟩,⟨⟨Z434,Z3245,Z434,Z434⟩,⟨Z1105,Z3937,Z1105,Z1105⟩,Z1730,Z2418⟩,⟨⟨Z577,Z3335,Z577,Z577⟩,⟨(R u59 Z1342 59),Z4006,(R u59 Z1342 59),(R u59 Z1342 59)⟩,Z1905,(R (R u115 (R Z2642 u113 113) 115) u123 123)⟩,⟨⟨Z755,Z3575,Z755,Z755⟩,⟨(R u125 Z1458 125),Z4074,(R u125 Z1458 125),(R u125 Z1458 125)⟩,Z2063,Z2779⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u59 Z3059 59),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z987,Z3878,Z987,Z987⟩,⟨Z1614,Z4167,Z1614,Z1614⟩,(R u125 Z2318 125)⟩,⟨⟨Z469,Z3273,Z469,Z469⟩,⟨(R u71 Z1150 71),Z3954,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u115 Z1780 115),Z2450⟩,⟨⟨(R Z630 u69 69),Z3390,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1380,Z4022,Z1380,Z1380⟩,(R u70 Z1946 70),(R u115 Z2675 115)⟩,⟨⟨Z792,Z3632,Z792,Z792⟩,⟨Z1497,Z4091,Z1497,Z1497⟩,(R Z2169 u122 122),Z2803⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u125 (R u121 Z3142 121) 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1025 u5 5),Z3903,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1635,Z2361⟩,⟨⟨Z513,Z3294,Z513,Z513⟩,⟨Z1187,Z3972,Z1187,Z1187⟩,Z1826,Z2475⟩,⟨⟨(R u70 Z673 70),Z3441,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1400,(R Z4039 u45 45),Z1400,Z1400⟩,(R u71 Z1991 71),Z2691⟩,⟨⟨Z868,Z3708,Z868,Z868⟩,⟨Z1523,Z4109,Z1523,Z1523⟩,Z2223,Z2841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u115 Z2850 115),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z876,Z3719,Z876,Z876⟩,⟨Z1530,(R Z4114 u45 45),Z1530,Z1530⟩,Z2228⟩,⟨⟨(R u71 Z311 71),(R u125 (R u121 Z3150 121) 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1037,Z3908,Z1037,Z1037⟩,Z1640,Z2367⟩,⟨⟨Z525,Z3299,Z525,Z525⟩,⟨Z1200,Z3977,Z1200,Z1200⟩,Z1832,Z2483⟩,⟨⟨Z682,Z3472,Z682,Z682⟩,⟨Z1406,Z4045,Z1406,Z1406⟩,(R u71 Z2000 71),Z2704⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2887,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u115 Z928 115),Z3801,(R u115 Z928 115),(R u115 Z928 115)⟩,⟨Z1562,(R Z4132 u45 45),Z1562,Z1562⟩,Z2251⟩,⟨⟨(R u1 Z379 1),(R Z3210 u122 122),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1076 6),Z3924,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1707,Z2390⟩,⟨⟨Z561,Z3316,Z561,Z561⟩,⟨Z1306,Z3993,Z1306,Z1306⟩,Z1852,Z2586⟩,⟨⟨(R u71 Z727 71),Z3524,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1422,Z4062,Z1422,Z1422⟩,Z2039,Z2761⟩⟩,⟨⟨⟨Z164,Z2910,Z164,Z164⟩,⟨Z975,Z3861,Z975,Z975⟩,⟨Z1586,Z4151,Z1586,Z1586⟩,Z2267⟩,⟨⟨Z448,Z3257,Z448,Z448⟩,⟨(R u7 Z1120 7),Z3943,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1742,Z2425⟩,⟨⟨(R Z601 u5 5),Z3372,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1365,Z4011,Z1365,Z1365⟩,(R u6 Z1918 6),Z2658⟩,⟨⟨Z768,Z3593,Z768,Z768⟩,⟨Z1483,Z4079,Z1483,Z1483⟩,(R (R Z2141 u41 41) u58 58),Z2785⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3098,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z998,Z3883,Z998,Z998⟩,Z1620,Z2342⟩,⟨⟨Z478,Z3278,Z478,Z478⟩,⟨Z1158,Z3959,Z1158,Z1158⟩,Z1794,Z2461⟩,⟨⟨(R u6 Z644 6),Z3415,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1385,Z4028,Z1385,Z1385⟩,Z1952,(R u115 Z2680 115)⟩,⟨⟨(R u65 Z824 65),Z3652,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1508,Z4097,Z1508,Z1508⟩,(R u59 Z2190 59),Z2809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z884,Z3759,Z884,Z884⟩,⟨Z1534,Z4119,Z1534,Z1534⟩,Z2233⟩,⟨⟨Z315,Z3178,Z315,Z315⟩,⟨(R Z1051 u69 69),Z3912,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1670 65),Z2372⟩,⟨⟨Z534,Z3303,Z534,Z534⟩,⟨Z1210,Z3981,Z1210,Z1210⟩,Z1836,Z2487⟩,⟨⟨(R u7 Z695 7),Z3495,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1410,Z4049,Z1410,Z1410⟩,Z2005,(R (R Z2726 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2893,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z935,Z3817,Z935,Z935⟩,⟨Z1567,(R Z4137 u45 45),Z1567,Z1567⟩,Z2255⟩,⟨⟨(R u65 Z405 65),(R u59 Z3229 59),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1091 70),Z3930,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1718,Z2410⟩,⟨⟨Z566,Z3320,Z566,Z566⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z3997 u45 45),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1880,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z735,Z3563,Z735,Z735⟩,⟨Z1428,Z4066,Z1428,Z1428⟩,Z2045,Z2766⟩⟩,⟨⟨⟨Z190,(R u59 (R u57 Z3003 57) 59),Z190,Z190⟩,⟨Z979,Z3866,Z979,Z979⟩,⟨Z1603,Z4160,Z1603,Z1603⟩,Z2271⟩,⟨⟨Z454,Z3266,Z454,Z454⟩,⟨(R u7 Z1127 7),Z3947,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1746,Z2431⟩,⟨⟨Z612,Z3378,Z612,Z612⟩,⟨(R Z1373 u123 123),Z4015,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u6 Z1924 6),Z2662⟩,⟨⟨Z778,Z3615,Z778,Z778⟩,⟨Z1488,Z4083,Z1488,Z1488⟩,Z2158,Z2792⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3102 u122 122) u123 123),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1002,Z3896,Z1002,Z1002⟩,Z1625,Z2348⟩,⟨⟨Z501,Z3282,Z501,Z501⟩,⟨Z1172,Z3963,Z1172,Z1172⟩,Z1818,Z2466⟩,⟨⟨(R u6 Z651 6),Z3425,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1389,Z4032,Z1389,Z1389⟩,(R u7 Z1967 7),Z2684⟩,⟨⟨Z847,Z3658,Z847,Z847⟩,⟨Z1512,Z4101,Z1512,Z1512⟩,Z2205,(R u115 Z2833 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,Z3763,Z894,Z894⟩,⟨Z1538,(R Z4123 u45 45),Z1538,Z1538⟩,Z2237⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3182 u61 61),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1057,Z3916,Z1057,Z1057⟩,Z1693,Z2378⟩,⟨⟨Z550,Z3307,Z550,Z550⟩,⟨Z1215,Z3985,Z1215,Z1215⟩,Z1841,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨(R u7 Z704 7),Z3503,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1414,Z4053,Z1414,Z1414⟩,Z2019,Z2753⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2899,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z945,Z3829,Z945,Z945⟩,⟨Z1572,Z4142,Z1572,Z1572⟩,Z2259⟩,⟨⟨Z425,(R u125 Z3239 125),Z425,Z425⟩,⟨(R u70 Z1100 70),Z3934,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1724,Z2414⟩,⟨⟨Z574,Z3328,Z574,Z574⟩,⟨(R Z1321 u122 122),Z4001,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z1900 u69 69),(R u115 Z2630 115)⟩,⟨⟨Z749,Z3569,Z749,Z749⟩,⟨(R (R Z1451 u25 25) u61 61),Z4070,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2059,Z2771⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3052,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z984,Z3875,Z984,Z984⟩,⟨Z1611,Z4164,Z1611,Z1611⟩,Z2304⟩,⟨⟨Z463,Z3270,Z463,Z463⟩,⟨(R u71 Z1144 71),Z3951,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u115 Z1775 115),Z2435⟩,⟨⟨Z622,Z3385,Z622,Z622⟩,⟨Z1377,Z4019,Z1377,Z1377⟩,(R u70 Z1940 70),Z2666⟩,⟨⟨Z787,Z3619,Z787,Z787⟩,⟨Z1493,Z4088,Z1493,Z1493⟩,(R (R Z2166 u105 105) u122 122),Z2797⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u125 (R u121 Z3136 121) 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1013,Z3900,Z1013,Z1013⟩,Z1630,Z2358⟩,⟨⟨Z507,Z3291,Z507,Z507⟩,⟨Z1181,Z3969,Z1181,Z1181⟩,Z1823,Z2471⟩,⟨⟨(R u70 Z667 70),Z3436,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1393,Z4036,Z1393,Z1393⟩,(R u7 Z1978 7),Z2688⟩,⟨⟨Z858,Z3670,Z858,Z858⟩,⟨Z1519,Z4105,Z1519,Z1519⟩,(R (R Z2220 u105 105) u123 123),(R u115 Z2838 115)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2882,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z898,Z3778,Z898,Z898⟩,⟨Z1543,Z4128,Z1543,Z1543⟩,Z2241⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u125 Z3187 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1069 6),Z3920,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1699,Z2382⟩,⟨⟨Z556,Z3311,Z556,Z556⟩,⟨(R (R Z1292 u25 25) u58 58),Z3989,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1848,(R Z2567 u58 58)⟩,⟨⟨(R u71 Z720 71),Z3512,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1418,Z4058,Z1418,Z1418⟩,Z2028,Z2757⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2906,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z963,Z3854,Z963,Z963⟩,⟨Z1581,Z4146,Z1581,Z1581⟩,Z2263⟩,⟨⟨Z437,Z3247,Z437,Z437⟩,⟨Z1110,Z3938,Z1110,Z1110⟩,Z1731,Z2419⟩,⟨⟨Z578,Z3337,Z578,Z578⟩,⟨(R Z1343 u25 25),Z4007,(R Z1343 u25 25),(R Z1343 u25 25)⟩,(R u6 Z1909 6),(R (R u115 (R Z2644 u113 113) 115) u123 123)⟩,⟨⟨Z758,Z3577,Z758,Z758⟩,⟨(R u125 Z1470 125),Z4075,(R u125 Z1470 125),(R u125 Z1470 125)⟩,Z2117,Z2780⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3078 u58 58),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z988,Z3879,Z988,Z988⟩,Z1616,(R Z2324 u105 105)⟩,⟨⟨Z471,Z3274,Z471,Z471⟩,⟨(R u71 Z1152 71),Z3955,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1783,Z2456⟩,⟨⟨Z633,Z3401,Z633,Z633⟩,⟨Z1381,(R Z4023 u45 45),Z1381,Z1381⟩,(R u70 Z1947 70),(R u115 Z2676 115)⟩,⟨⟨(R u1 Z795 1),Z3635,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1499,Z4092,Z1499,Z1499⟩,Z2170,Z2804⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u125 (R u121 Z3143 121) 125),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1027 u5 5),Z3904,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1636,Z2362⟩,⟨⟨Z516,Z3295,Z516,Z516⟩,⟨Z1191,Z3973,Z1191,Z1191⟩,Z1827,Z2477⟩,⟨⟨(R u70 Z674 70),Z3443,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1402,Z4040,Z1402,Z1402⟩,(R u71 Z1993 71),Z2692⟩,⟨⟨Z870,Z3710,Z870,Z870⟩,⟨Z1525,Z4110,Z1525,Z1525⟩,Z2224,(R u115 Z2843 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2856,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z878,Z3746,Z878,Z878⟩,⟨Z1531,Z4115,Z1531,Z1531⟩,Z2229⟩,⟨⟨(R u71 Z312 71),(R u125 Z3155 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1041,Z3909,Z1041,Z1041⟩,(R u1 Z1644 1),Z2368⟩,⟨⟨Z526,Z3300,Z526,Z526⟩,⟨Z1202,Z3978,Z1202,Z1202⟩,Z1833,Z2484⟩,⟨⟨Z686,Z3473,Z686,Z686⟩,⟨Z1407,Z4046,Z1407,Z1407⟩,(R u71 Z2002 71),Z2710⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2888,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z929,Z3803,Z929,Z929⟩,⟨Z1564,(R Z4133 u45 45),Z1564,Z1564⟩,Z2252⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3211,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u6 Z1077 6),Z3925,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1710,Z2392⟩,⟨⟨Z563,Z3317,Z563,Z563⟩,⟨Z1307,Z3994,Z1307,Z1307⟩,Z1855,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z729 71),Z3545,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1425,Z4063,Z1425,Z1425⟩,Z2040,Z2762⟩⟩,⟨⟨⟨Z187,Z2911,Z187,Z187⟩,⟨Z976,Z3862,Z976,Z976⟩,⟨Z1587,Z4152,Z1587,Z1587⟩,Z2268⟩,⟨⟨Z450,(R Z3262 u123 123),Z450,Z450⟩,⟨(R u7 Z1122 7),Z3944,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1743,Z2427⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3373,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4012,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u6 Z1920 6),Z2659⟩,⟨⟨Z772,Z3596,Z772,Z772⟩,⟨Z1485,Z4080,Z1485,Z1485⟩,(R Z2143 u58 58),Z2786⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3099 u122 122) u123 123),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z999,Z3886,Z999,Z999⟩,Z1622,Z2343⟩,⟨⟨Z481,Z3279,Z481,Z481⟩,⟨Z1163,Z3960,Z1163,Z1163⟩,Z1799,Z2462⟩,⟨⟨(R u6 Z647 6),Z3417,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1386,Z4029,Z1386,Z1386⟩,Z1958,(R u115 Z2681 115)⟩,⟨⟨(R u65 Z830 65),Z3653,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1509,Z4098,Z1509,Z1509⟩,(R Z2192 u41 41),Z2810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2862,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z886,Z3760,Z886,Z886⟩,⟨Z1535,Z4120,Z1535,Z1535⟩,Z2234⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3179 u58 58) u61 61),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1053 u69 69),Z3913,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1673 65),Z2374⟩,⟨⟨Z537,Z3304,Z537,Z537⟩,⟨Z1212,Z3982,Z1212,Z1212⟩,Z1837,Z2541⟩,⟨⟨(R u7 Z697 7),Z3498,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1411,Z4050,Z1411,Z1411⟩,Z2011,(R u125 Z2728 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2894,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u115 Z937 115),Z3823,(R u115 Z937 115),(R u115 Z937 115)⟩,⟨Z1569,(R Z4138 u45 45),Z1569,Z1569⟩,Z2256⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u59 Z3230 59),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1095 70),Z3931,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1720,Z2411⟩,⟨⟨Z567,Z3321,Z567,Z567⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z3998 u45 45),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1883,(R Z2593 u122 122)⟩,⟨⟨Z739,Z3564,Z739,Z739⟩,⟨Z1430,Z4067,Z1430,Z1430⟩,Z2049,Z2767⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u59 (R u57 Z3011 57) 59),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z980,Z3868,Z980,Z980⟩,⟨Z1607,Z4161,Z1607,Z1607⟩,Z2273⟩,⟨⟨Z457,Z3267,Z457,Z457⟩,⟨(R u7 Z1130 7),Z3948,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1748,Z2432⟩,⟨⟨Z613,Z3380,Z613,Z613⟩,⟨(R (R Z1374 u89 89) u123 123),Z4016,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u6 Z1925 6),Z2663⟩,⟨⟨Z781,Z3616,Z781,Z781⟩,⟨Z1490,Z4085,Z1490,Z1490⟩,Z2161,Z2793⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3103 u123 123),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1003,Z3897,Z1003,Z1003⟩,Z1627,(R Z2351 u45 45)⟩,⟨⟨Z503,Z3283,Z503,Z503⟩,⟨Z1174,Z3964,Z1174,Z1174⟩,Z1820,Z2467⟩,⟨⟨(R u6 Z653 6),Z3427,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1390,Z4033,Z1390,Z1390⟩,(R u7 Z1973 7),Z2685⟩,⟨⟨Z849,Z3660,Z849,Z849⟩,⟨Z1513,Z4102,Z1513,Z1513⟩,Z2214,Z2835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z895,Z3764,Z895,Z895⟩,⟨Z1539,Z4124,Z1539,Z1539⟩,Z2238⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3183 u58 58) u61 61),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1060 6),Z3917,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1695,Z2379⟩,⟨⟨Z551,Z3308,Z551,Z551⟩,⟨Z1269,Z3986,Z1269,Z1269⟩,Z1844,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨(R u7 Z706 7),Z3505,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1415,(R Z4054 u45 45),Z1415,Z1415⟩,Z2022,Z2754⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2900,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z951,Z3830,Z951,Z951⟩,⟨Z1573,Z4143,Z1573,Z1573⟩,Z2260⟩,⟨⟨Z431,(R u125 Z3240 125),Z431,Z431⟩,⟨(R u70 Z1102 70),Z3935,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1725,Z2415⟩,⟨⟨Z575,Z3331,Z575,Z575⟩,⟨Z1322,Z4002,Z1322,Z1322⟩,(R Z1901 u69 69),(R u115 Z2639 115)⟩,⟨⟨Z751,Z3570,Z751,Z751⟩,⟨(R (R Z1453 u25 25) u61 61),Z4072,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2060,Z2776⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u59 Z3057 59),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z985,Z3876,Z985,Z985⟩,⟨Z1612,Z4165,Z1612,Z1612⟩,(R u125 Z2305 125)⟩,⟨⟨Z466,Z3271,Z466,Z466⟩,⟨(R u71 Z1146 71),Z3952,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1777,Z2442⟩,⟨⟨(R Z627 u69 69),Z3386,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1378,Z4020,Z1378,Z1378⟩,(R u70 Z1941 70),Z2667⟩,⟨⟨Z789,Z3620,Z789,Z789⟩,⟨Z1494,Z4089,Z1494,Z1494⟩,(R (R Z2167 u105 105) u122 122),Z2800⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u125 (R u121 Z3137 121) 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1019,Z3901,Z1019,Z1019⟩,Z1632,Z2359⟩,⟨⟨Z510,Z3292,Z510,Z510⟩,⟨Z1184,Z3970,Z1184,Z1184⟩,Z1824,Z2472⟩,⟨⟨(R u70 Z668 70),Z3437,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1394,Z4037,Z1394,Z1394⟩,Z1979,Z2689⟩,⟨⟨Z860,Z3683,Z860,Z860⟩,⟨Z1520,Z4106,Z1520,Z1520⟩,(R Z2221 u123 123),(R u115 Z2839 115)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2883,Z35,Z35⟩,⟨(R Z924 u51 51),Z3780,(R Z924 u51 51),(R Z924 u51 51)⟩,⟨Z1544,Z4129,Z1544,Z1544⟩,Z2242⟩,⟨⟨Z368,(R u125 Z3188 125),Z368,Z368⟩,⟨(R u6 Z1071 6),(R Z3921 u45 45),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1701,Z2387⟩,⟨⟨Z557,Z3312,Z557,Z557⟩,⟨(R (R Z1293 u25 25) u58 58),Z3990,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1849,Z2579⟩,⟨⟨(R u71 Z721 71),Z3514,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1419,Z4059,Z1419,Z1419⟩,Z2033,Z2758⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2907,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z972,Z3858,Z972,Z972⟩,⟨Z1582,Z4148,Z1582,Z1582⟩,Z2264⟩,⟨⟨Z440,(R u125 Z3251 125),Z440,Z440⟩,⟨(R u7 Z1113 7),Z3940,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1733,Z2420⟩,⟨⟨Z579,Z3339,Z579,Z579⟩,⟨Z1353,Z4008,Z1353,Z1353⟩,(R u6 Z1912 6),(R (R u115 Z2645 115) u123 123)⟩,⟨⟨Z760,Z3582,Z760,Z760⟩,⟨(R Z1475 u89 89),Z4076,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2135,Z2782⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3095,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z990,Z3880,Z990,Z990⟩,Z1617,Z2329⟩,⟨⟨Z472,Z3275,Z472,Z472⟩,⟨(R u71 Z1153 71),Z3956,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u115 Z1784 115),Z2458⟩,⟨⟨(R u6 Z638 6),Z3403,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1382,Z4024,Z1382,Z1382⟩,(R u70 Z1949 70),(R u115 Z2677 115)⟩,⟨⟨(R u1 Z798 1),Z3641,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1500,(R Z4093 u45 45),Z1500,Z1500⟩,(R u59 Z2180 59),Z2805⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u125 (R u121 Z3144 121) 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1031,Z3905,Z1031,Z1031⟩,Z1637,Z2363⟩,⟨⟨Z519,Z3296,Z519,Z519⟩,⟨Z1194,Z3974,Z1194,Z1194⟩,Z1828,Z2478⟩,⟨⟨(R u70 Z676 70),Z3445,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1403,Z4041,Z1403,Z1403⟩,(R u71 Z1994 71),Z2693⟩,⟨⟨Z872,Z3712,Z872,Z872⟩,⟨Z1526,Z4111,Z1526,Z1526⟩,Z2225,(R u115 Z2844 115)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
