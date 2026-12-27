import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2261538 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 11274616837) (lf 155653) (lf 155653)) (lf 11879686309) (lf 1053962173398221003) (lf 132507192090855)) (node (node (lf 927837191354318982) (lf 10201735192) (lf 927837191354318982) (lf 927837191354318982)) (lf 30239992635415) (lf 103367511432038939215052822) (lf 2089195)) (node (node (lf 119307280507029) (lf 138549740404776) (lf 119307280507029) (lf 119307280507029)) (lf 68723570860077) (lf 69825498701915) (lf 3490067)) (node (node (lf 55528357437477) (lf 14227865684) (lf 55528357437477) (lf 55528357437477)) (lf 13624713411) (lf 66527500755045) (lf 3178833))) (node (node (node (lf 172037) (lf 14630469637) (lf 172037) (lf 172037)) (lf 12819243183) (lf 7449731143) (lf 62129856946225)) (node (node (lf 1220629) (lf 14362484822) (lf 1220629) (lf 1220629)) (lf 35737953558581) (lf 66526963769431) (lf 17114718399)) (node (node (lf 4093878293) (lf 102266795671606) (lf 4093878293) (lf 4093878293)) (lf 1564735) (lf 1144036915530023070) (lf 3227941)) (node (node (lf 30239724216359) (lf 139652339056726) (lf 30239724216359) (lf 30239724216359)) (lf 7822338331541218279556) (lf 132506789404901) (lf 3318163))) (node (node (node (lf 7379454313395251101828) (lf 17046683653) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7084346957107568115856) (lf 62128917192777) (lf 974931)) (node (node (lf 6641530511650192507012) (lf 16912621692) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 101717107974313) (lf 136903762043081) (lf 8389533793)) (node (node (lf 12819112095) (lf 117660227125306) (lf 12819112095) (lf 12819112095)) (lf 140200686117039) (lf 1876069) (lf 3375413)) (node (node (lf 8486285992611741450374) (lf 126459138850916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 127007486173379) (lf 136905372803273) (lf 3342701))) (node (node (node (lf 1679533) (lf 14630838362) (lf 1679533) (lf 1679533)) (lf 11363464596172608782356) (lf 12544200349672429731860) (lf 2039929)) (node (node (lf 118208171532435) (lf 131951596797976) (lf 118208171532435) (lf 118208171532435)) (lf 1531963) (lf 53332555816989) (lf 3416479)) (node (node (lf 106113677893785) (lf 131954281152576) (lf 106113677893785) (lf 106113677893785)) (lf 4362477601) (lf 61029942616103) (lf 3277119)) (node (node (lf 101716705222821) (lf 139654620758136) (lf 101716705222821) (lf 101716705222821)) (lf 128106595147973) (lf 132507057873101) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 12214255621) (lf 1204357) (lf 1204357)) (lf 15906349229) (lf 7315529805) (lf 132507192058063)) (node (node (lf 663569) (lf 12080783412) (lf 663569) (lf 663569)) (lf 93696104730989123407855638) (lf 122609976533143) (lf 1925307)) (node (node (lf 7969822186296669536392) (lf 105565196386356) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 95509714830349899516968988) (lf 52232909938767) (lf 3227927)) (node (node (lf 125905424130211) (lf 131955623329876) (lf 125905424130211) (lf 125905424130211)) (lf 46734143692867) (lf 62129454243913) (lf 3473749))) (node (node (node (lf 1220741) (lf 15301640197) (lf 1220741) (lf 1220741)) (lf 16040452267) (lf 14966989007) (lf 111225344864161882050265136)) (node (node (lf 29139004497941) (lf 1187936) (lf 29139004497941) (lf 29139004497941)) (lf 35737953558553) (lf 53332287332425) (lf 8523849841)) (node (node (lf 14832345243) (lf 117659958689846) (lf 14832345243) (lf 14832345243)) (lf 69823350956087) (lf 6510338081) (lf 3260711)) (node (node (lf 56628540203047) (lf 15705260122) (lf 56628540203047) (lf 56628540203047)) (lf 1630279) (lf 136905372803303) (lf 3375461))) (node (node (node (lf 237573) (lf 1187975) (lf 237573) (lf 237573)) (lf 3557187619) (lf 1080978823360118928) (lf 679987)) (node (node (lf 1237015) (lf 98966247473176) (lf 1237015) (lf 1237015)) (lf 106115288719513) (lf 136903762026649) (lf 8121098305)) (node (node (lf 14966579355) (lf 15704997946) (lf 14966579355) (lf 14966579355)) (lf 140200551866551) (lf 13134568226422340206628) (lf 3506485)) (node (node (lf 57727649128487) (lf 15705358438) (lf 57727649128487) (lf 57727649128487)) (lf 8486430125394151096454) (lf 9150666052578913616040) (lf 3359091))) (node (node (node (lf 647185) (lf 15301927012) (lf 647185) (lf 647185)) (lf 103916265447573) (lf 121510599237781) (lf 8120901689)) (node (node (lf 7895918115861830975622) (lf 100066832859176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 34638576050203) (lf 53332555767885) (lf 3383707)) (node (node (lf 2617548835) (lf 116561655005256) (lf 2617548835) (lf 2617548835)) (lf 106115691389105) (lf 108203214782563847118798886) (lf 3547567)) (node (lf 8560118005452542083208) (lf 7969930299079227113608) (lf 130307900350637) (lf 3441021)))) (node (node (node (node (lf 1335431) (lf 12885426181) (lf 1335431) (lf 1335431)) (lf 7449485359) (lf 15906513101) (lf 140203773485287)) (node (node (lf 1712273) (lf 12483436602) (lf 1712273) (lf 1712273)) (lf 101717107859607) (lf 999917878962077846) (lf 8389501021)) (node (node (lf 50031738724379) (lf 119858847760436) (lf 50031738724379) (lf 50031738724379)) (lf 106115557138605) (lf 122610245099727) (lf 3473689)) (node (node (lf 6641602578041397330052) (lf 119861129461846) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 55531042054213) (lf 57731273269289) (lf 3408215))) (node (node (node (lf 319495) (lf 1916933) (lf 319495) (lf 319495)) (lf 1450033) (lf 14966972615) (lf 132506789224625)) (node (node (lf 83417800140907063963435012) (lf 15436226662) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 35737953542169) (lf 48933972287513) (lf 8523817057)) (node (node (lf 12684861589) (lf 126456051843126) (lf 12684861589) (lf 12684861589)) (lf 69823216705591) (lf 6510223393) (lf 3506473)) (node (node (lf 100617059377319) (lf 139652607492186) (lf 100617059377319) (lf 100617059377319)) (lf 56630151028807) (lf 136904835915945) (lf 3506533))) (node (node (node (lf 1286289) (lf 12214919222) (lf 1286289) (lf 1286289)) (lf 3691405331) (lf 5704933395) (lf 8121147479)) (node (node (lf 47830836387863) (lf 109961363914776) (lf 47830836387863) (lf 47830836387863)) (lf 136901614297241) (lf 1794139) (lf 3187075)) (node (node (lf 1318945) (lf 109964048269376) (lf 1318945) (lf 1318945)) (lf 9371810785588751483038) (lf 130307497435301) (lf 3473719)) (node (node (lf 89464347826474012186542088) (lf 16108044400) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 40136939708425) (lf 62129722662989) (lf 3506547))) (node (node (node (lf 1433745) (lf 1917063) (lf 1433745) (lf 1433745)) (lf 103366442524820) (lf 118761551593620) (lf 16712007864)) (node (node (lf 31338296188951) (lf 116559507521576) (lf 31338296188951) (lf 31338296188951)) (lf 11584825526706189451290) (lf 139103053717709) (lf 3260685)) (node (node (lf 11208532131) (lf 125357748158536) (lf 11208532131) (lf 11208532131)) (lf 869299194305118368) (lf 131407143297191) (lf 3375433)) (node (lf 1342097980676988962) (lf 1663051) (lf 139104396091597) (lf 57349)))) (node (node (node (node (lf 1597603) (lf 14227767301) (lf 1597603) (lf 1597603)) (lf 7449468967) (lf 1695823) (lf 140203773452463)) (node (node (lf 82814444134824463330082835) (lf 13422960712) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 101167352037526) (lf 48934106603593) (lf 139104060407996)) (node (node (lf 87421711769747) (lf 15704948788) (lf 87421711769747) (lf 87421711769747)) (lf 139101174472861) (lf 140202699579551) (lf 3195163)) (node (node (lf 8412526040113757855876) (lf 15705227350) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 125907571876035) (lf 66528037642313) (lf 3539287))) (node (node (node (lf 1630343) (lf 16643981317) (lf 1630343) (lf 1630343)) (lf 91882494649641645491191824) (lf 1712209) (lf 1085498367919390896)) (node (node (lf 117108525670547) (lf 16107315312) (lf 117108525670547) (lf 117108525670547)) (lf 35737953443865) (lf 66526426767385) (lf 8523620417)) (node (node (lf 6375596059) (lf 139650191573046) (lf 6375596059) (lf 6375596059)) (lf 106115691405495) (lf 6778806307) (lf 3260715)) (node (node (lf 127005338427555) (lf 16107044960) (lf 127005338427555) (lf 127005338427555)) (lf 98531217821735768159698950) (lf 132506789388457) (lf 3457383))) (node (node (node (lf 1417349) (lf 13422878792) (lf 1417349) (lf 1417349)) (lf 31339638579237) (lf 6107586627) (lf 8523800631)) (node (node (lf 84022336846697872777953286) (lf 10201333784) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 136901614280857) (lf 999920078253801626) (lf 3252619)) (node (node (lf 53330676293657) (lf 12885688384) (lf 53330676293657) (lf 53330676293657)) (lf 35738356162593) (lf 129757741613220) (lf 3391803)) (node (node (lf 128104447402149) (lf 136355548954736) (lf 128104447402149) (lf 128104447402149)) (lf 99135754527523827993837576) (lf 13429734148748914294828) (lf 3408249))) (node (node (node (lf 1695879) (lf 16912539772) (lf 1695879) (lf 1695879)) (lf 34638441930775) (lf 47834326425623) (lf 2089213)) (node (node (lf 84628054252196339615170568) (lf 125355600674856) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 68723839311931) (lf 1135028616763703452) (lf 3211535)) (node (node (lf 1351717) (lf 138551887888456) (lf 1351717) (lf 1351717)) (lf 1597507) (lf 1071984270166769830) (lf 3539273)) (node (lf 7315234853) (lf 129206509478091) (lf 62129856897103) (lf 1187845))))) (node (node (node (node (node (lf 286725) (lf 11275378728) (lf 286725) (lf 286725)) (lf 15906250925) (lf 1053962173398212802) (lf 140203907735787)) (node (node (lf 139273) (lf 11274616849) (lf 139273) (lf 139273)) (lf 34638307581975) (lf 122610110881991) (lf 2089179)) (node (node (lf 119307817394327) (lf 139649252048936) (lf 119307817394327) (lf 119307817394327)) (lf 68723839311925) (lf 53332690001999) (lf 3178773)) (node (node (lf 55528894308389) (lf 125358553464916) (lf 55528894308389) (lf 55528894308389)) (lf 13624729795) (lf 57731273498697) (lf 3375445))) (node (node (node (lf 303109) (lf 14630821978) (lf 303109) (lf 303109)) (lf 16040468655) (lf 100949364644900102929465414) (lf 62129856913457)) (node (node (lf 29138736029715) (lf 14630469649) (lf 29138736029715) (lf 29138736029715)) (lf 31339772813353) (lf 53332287348761) (lf 17114587327)) (node (node (lf 10805813403) (lf 105565330604086) (lf 10805813403) (lf 10805813403)) (lf 35738356244535) (lf 1144036915261587614) (lf 3162407)) (node (node (lf 56628003282983) (lf 14630518874) (lf 56628003282983) (lf 56628003282983)) (lf 8412634141899923931268) (lf 136904835916005) (lf 3408225))) (node (node (node (lf 237585) (lf 17046741118) (lf 237585) (lf 237585)) (lf 8855234388183685070992) (lf 101553901350691461298487312) (lf 974899)) (node (node (lf 7822122132367603810436) (lf 17046683665) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 101717107974297) (lf 119311441666201) (lf 8389533761)) (node (node (lf 14966595743) (lf 119859250413626) (lf 14966595743) (lf 14966595743)) (lf 140200686117023) (lf 59930162520133) (lf 3391797)) (node (node (lf 8486322024707295297670) (lf 15705342052) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 127008023044291) (lf 136905372803241) (lf 3285391))) (node (node (node (lf 918828892453732484) (lf 786439) (lf 918828892453732484) (lf 918828892453732484)) (lf 11363446580124630417428) (lf 12544182333624451366932) (lf 8121147497)) (node (node (lf 118209782145171) (lf 138548666662936) (lf 118209782145171) (lf 118209782145171)) (lf 34638710399003) (lf 51133398294605) (lf 3482023)) (node (node (lf 725166411895472272) (lf 136352327729216) (lf 725166411895472272) (lf 725166411895472272)) (lf 96716463925156082222497824) (lf 65427989127207) (lf 3350935)) (node (node (lf 6789194545579406164104) (lf 139654889193596) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 119311039013063) (lf 132507057873069) (lf 3375485)))) (node (node (node (node (lf 1335429) (lf 12214902838) (lf 1335429) (lf 1335429)) (lf 1433647) (lf 13758980293) (lf 132507192058031)) (node (node (lf 1187977) (lf 12214255633) (lf 1187977) (lf 1187977)) (lf 93696104703966975552176150) (lf 122060287959238) (lf 1794235)) (node (node (lf 7969822190145161576584) (lf 109963242962996) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115557187765) (lf 69825364451415) (lf 3277079)) (node (node (lf 125906229436579) (lf 136353669906516) (lf 125906229436579) (lf 125906229436579)) (lf 55530236715075) (lf 62129454243881) (lf 3490133))) (node (node (node (lf 1351813) (lf 15301910628) (lf 1351813) (lf 1351813)) (lf 12819226791) (lf 16040730831) (lf 132507192074449)) (node (node (lf 46731190542357) (lf 15301640209) (lf 46731190542357) (lf 46731190542357)) (lf 31339772715033) (lf 66526963769429) (lf 8523849825)) (node (node (lf 10805813397) (lf 119858981978166) (lf 10805813397) (lf 10805813397)) (lf 69823350956063) (lf 6510321745) (lf 3375401)) (node (node (lf 88858040197222780681601030) (lf 131956025983066) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 47833655337027) (lf 132506789404873) (lf 3391845))) (node (node (node (lf 368645) (lf 10201653272) (lf 368645) (lf 368645)) (lf 3557187603) (lf 5839167571) (lf 1666396739890462770)) (node (node (lf 30238247673875) (lf 100065759117336) (lf 30238247673875) (lf 30238247673875)) (lf 136902151184567) (lf 136903761928345) (lf 8120967233)) (node (node (lf 12819095703) (lf 131953878499386) (lf 12819095703) (lf 12819095703)) (lf 140200551833775) (lf 13134550210374361710628) (lf 3522869)) (node (node (lf 89462576903014139050622984) (lf 131956831289446) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 8486466154191170060422) (lf 1071986469458493610) (lf 3391859))) (node (node (node (lf 647215) (lf 15435874311) (lf 647215) (lf 647215)) (lf 101716973625493) (lf 119311307415701) (lf 13872496543862660726840)) (node (node (lf 7896026205551422750854) (lf 102265856147496) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 32439015923739) (lf 68725987057749) (lf 3178765)) (node (node (lf 2885984291) (lf 117661166649416) (lf 2885984291) (lf 2885984291)) (lf 106115557171377) (lf 108203214755541699262988326) (lf 3342661)) (node (lf 8560118009301034123400) (lf 8560262138234951729288) (lf 139104396091621) (lf 3359103)))) (node (node (node (node (lf 1597575) (lf 12885991488) (lf 1597575) (lf 1597575)) (lf 3154468903) (lf 14832738501) (lf 131407411994831)) (node (node (lf 1543675923) (lf 12885426193) (lf 1543675923) (lf 1543675923)) (lf 105015642742935) (lf 122060220711062) (lf 8389500989)) (node (node (lf 50031738707987) (lf 12080382004) (lf 50031738707987) (lf 50031738707987)) (lf 106115557138589) (lf 140202699612375) (lf 3490073)) (node (node (lf 8412490009117514285188) (lf 14362083414) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 55531042086981) (lf 62129454227497) (lf 3424599))) (node (node (node (lf 1122439) (lf 1917061) (lf 1122439) (lf 1122439)) (lf 35737416622121) (lf 16040714439) (lf 1085498367919587536)) (node (node (lf 99516071190675) (lf 1916945) (lf 99516071190675) (lf 99516071190675)) (lf 31339638497305) (lf 66526963769417) (lf 8523817025)) (node (node (lf 14832345237) (lf 15704965174) (lf 14832345237) (lf 14832345237)) (lf 69823216672815) (lf 106389051217826615441096736) (lf 3522857)) (node (node (lf 127005338443943) (lf 15301640288) (lf 127005338443943) (lf 127005338443943)) (lf 56630687899719) (lf 128108608430249) (lf 3539301))) (node (node (node (lf 1417361) (lf 12483354682) (lf 1417361) (lf 1417361)) (lf 3959840803) (lf 6107619411) (lf 8121147447)) (node (node (lf 47832447000599) (lf 116558433779736) (lf 47832447000599) (lf 47832447000599)) (lf 106115288703145) (lf 12765570287955625001034) (lf 3195139)) (node (node (lf 35736342749209) (lf 116561118134336) (lf 35736342749209) (lf 35736342749209)) (lf 9371806279240076607646) (lf 129757943210180) (lf 3506487)) (node (node (lf 89464347826477860678582280) (lf 16644915320) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 48933166948361) (lf 62129722662957) (lf 3539315))) (node (node (node (lf 1695889) (lf 16107233392) (lf 1695889) (lf 1695889)) (lf 101167217803412) (lf 120960574849172) (lf 16711876792)) (node (node (lf 48930482233367) (lf 117659019165736) (lf 48930482233367) (lf 48930482233367)) (lf 855787295844155546) (lf 139103053717661) (lf 3293453)) (node (node (lf 11476967587) (lf 126457259802696) (lf 11476967587) (lf 11476967587)) (lf 869299194305052832) (lf 130857454854342) (lf 3408201)) (node (lf 1053937981860438178) (lf 1486230763086635074) (lf 139104396091565) (lf 1105925)))) (node (node (node (node (lf 873787397950718084) (lf 14228168788) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449600047) (lf 5436465227) (lf 8855513644349823500462)) (node (node (lf 10134659219) (lf 14227767313) (lf 10134659219) (lf 10134659219)) (lf 855785096552431766) (lf 66526426882133) (lf 2089087)) (node (node (lf 837756402579759250) (lf 131953475846196) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100905971885) (lf 1144036915530088654) (lf 3244315)) (node (node (lf 1368103) (lf 131955757547606) (lf 1368103) (lf 1368103)) (lf 125908377182403) (lf 66528037642281) (lf 3359067))) (node (node (node (lf 40134926082057) (lf 16644087928) (lf 40134926082057) (lf 40134926082057)) (lf 132504104607919) (lf 53331750412361) (lf 1085498367650955440)) (node (node (lf 117110136283283) (lf 16643981329) (lf 117110136283283) (lf 117110136283283)) (lf 66524816023577) (lf 119311441764553) (lf 8389599345)) (node (node (lf 4228112407) (lf 105565599039546) (lf 4228112407) (lf 4228112407)) (lf 106115691372719) (lf 6913024067) (lf 3178801)) (node (node (lf 127005875298467) (lf 16643981408) (lf 127005875298467) (lf 127005875298467)) (lf 127007083520195) (lf 136904835899593) (lf 3506535))) (node (node (node (lf 1679493) (lf 14228185172) (lf 1679493) (lf 1679493)) (lf 33538661834789) (lf 1744981) (lf 7986798679)) (node (node (lf 84023517546408279781031942) (lf 125354526933016) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 136902151184553) (lf 1810525) (lf 3260675)) (node (node (lf 87046201075363972919820304) (lf 125357211287616) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 4362592289) (lf 1062977070777794724) (lf 3178813)) (node (node (lf 101716705222823) (lf 138554572243056) (lf 101716705222823) (lf 101716705222823)) (lf 99135754527527676485877768) (lf 13429788193594314162220) (lf 3449251))) (node (node (node (lf 1433759) (lf 17046683655) (lf 1433759) (lf 1433759)) (lf 31339772698647) (lf 103367511432038939215151174) (lf 2072811)) (node (node (lf 84628054252200188107210760) (lf 126455112319016) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 33539064504365) (lf 1135028616763637916) (lf 3244303)) (node (node (lf 29139809902627) (lf 139651399532616) (lf 29139809902627) (lf 29139809902627)) (lf 5033730115) (lf 130857387475110) (lf 3195211)) (node (lf 7315365933) (lf 120410416439491) (lf 62129856897071) (lf 1089553))))) (node (node (node (node (node (lf 548869) (lf 12080021509) (lf 548869) (lf 548869)) (lf 12684992677) (lf 1679437) (lf 132507192090831)) (node (node (lf 270353) (lf 11275477032) (lf 270353) (lf 270353)) (lf 65424633159703) (lf 122610110881943) (lf 2089147)) (node (node (lf 119307817394325) (lf 100067638165556) (lf 119307817394325) (lf 119307817394325)) (lf 68723570810909) (lf 69825498701911) (lf 3162391)) (node (node (lf 55528894341157) (lf 126458065109076) (lf 55528894341157) (lf 55528894341157)) (lf 111063963566275) (lf 57731273498665) (lf 3391829))) (node (node (node (lf 565253) (lf 786437) (lf 565253) (lf 565253)) (lf 11745452199) (lf 14027448523) (lf 7584210993)) (node (node (lf 46730922074131) (lf 14630920282) (lf 46730922074131) (lf 46730922074131)) (lf 31339772813337) (lf 48934106505241) (lf 140203706269886)) (node (node (lf 10537361557) (lf 109963377180726) (lf 10537361557) (lf 10537361557)) (lf 69823350956091) (lf 6510338141) (lf 3211559)) (node (node (lf 56628540153895) (lf 125358956118106) (lf 56628540153895) (lf 56628540153895)) (lf 8412670170696942895236) (lf 128108608659657) (lf 3514795))) (node (node (node (lf 368657) (lf 139271) (lf 368657) (lf 368657)) (lf 3691421747) (lf 132505178595533) (lf 811091)) (node (node (lf 7822230220957683957892) (lf 17046839422) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 136901614297269) (lf 136903762043033) (lf 8389402689)) (node (node (lf 10671579287) (lf 12483035194) (lf 10671579287) (lf 10671579287)) (lf 105015911309487) (lf 59930162520101) (lf 3424565)) (node (node (lf 1384489) (lf 138553766936676) (lf 1384489) (lf 1384489)) (lf 127008023109831) (lf 136904835670185) (lf 3408241))) (node (node (node (lf 253969) (lf 1106016) (lf 253969) (lf 253969)) (lf 11363464594523139899412) (lf 12544200349672429617172) (lf 8121147481)) (node (node (lf 118209782210711) (lf 139648178307096) (lf 118209782210711) (lf 118209782210711)) (lf 33539064487963) (lf 68725718605909) (lf 3514795)) (node (node (lf 864779649745649808) (lf 138551351017536) (lf 864779649745649808) (lf 864779649745649808)) (lf 106115691421881) (lf 57731273252903) (lf 3408193)) (node (lf 8560118009301034123428) (lf 119311039013061) (lf 139104127639781) (lf 3391869)))) (node (node (node (node (lf 1597573) (lf 12482723845) (lf 1597573) (lf 1597573)) (lf 3288719403) (lf 14832738507) (lf 140203907735759)) (node (node (lf 1319057) (lf 12215001142) (lf 1319057) (lf 1319057)) (lf 93696104730989123407757334) (lf 122060287959190) (lf 1144052859522465978)) (node (node (lf 7969822190145161560200) (lf 116560312827956) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 139101174472891) (lf 52232909938719) (lf 3375385)) (node (node (lf 125906229469349) (lf 138552693194836) (lf 125906229469349) (lf 125906229469349)) (lf 55531042021443) (lf 66527500755017) (lf 3539285))) (node (node (node (lf 1613957) (lf 15435874309) (lf 1613957) (lf 1613957)) (lf 16040452263) (lf 13893198023) (lf 132507192074417)) (node (node (lf 46732801155093) (lf 15302008932) (lf 46732801155093) (lf 46732801155093)) (lf 66524279136281) (lf 53332287332377) (lf 8523849793)) (node (node (lf 12684894365) (lf 12214599734) (lf 12684894365) (lf 12684894365)) (lf 34638576148527) (lf 53332555735073) (lf 3408169)) (node (node (lf 88859811120682653817520134) (lf 136354072559706) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 56629748359235) (lf 132506789404841) (lf 3424613))) (node (node (node (lf 630789) (lf 11275395112) (lf 630789) (lf 630789)) (lf 3959873587) (lf 6107603027) (lf 8523817079)) (node (node (lf 47830433718291) (lf 102264782405656) (lf 47830433718291) (lf 47830433718291)) (lf 101717107875993) (lf 977398781112287384) (lf 7584096321)) (node (node (lf 14966579351) (lf 138550948364346) (lf 14966579351) (lf 14966579351)) (lf 140200551833759) (lf 13134568226422339960868) (lf 3359031)) (node (node (lf 89464347826477860678582308) (lf 138553901154406) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 8486466157489704943750) (lf 1941613) (lf 3424627))) (node (node (node (lf 9961593105864873607174) (lf 15436144742) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 103915996881045) (lf 120960776315076) (lf 136904835801273)) (node (node (lf 1253401) (lf 105564391079976) (lf 1253401) (lf 1253401)) (lf 11584834534455804051498) (lf 53332555767837) (lf 3195149)) (node (node (lf 6644080675) (lf 119860189937736) (lf 6644080675) (lf 6644080675)) (lf 7121298999747529801888) (lf 131407277777095) (lf 3227975)) (node (lf 8560118009301034107016) (lf 8560262142083443769480) (lf 132507057823949) (lf 3383707)))) (node (node (node (node (lf 1335443) (lf 13422362629) (lf 1335443) (lf 1335443)) (lf 4228243499) (lf 15906480325) (lf 131407411994799)) (node (node (lf 1812111379) (lf 12886089792) (lf 1812111379) (lf 1812111379)) (lf 104465954168998) (lf 1777753) (lf 1711436585126035516)) (node (node (lf 10404224882845128286226) (lf 125356405981236) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 139101174472885) (lf 122610245099679) (lf 3522841)) (node (node (lf 8412526037914533249156) (lf 125358687682646) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 97926681079912863791333380) (lf 66527500738633) (lf 3473751))) (node (node (node (lf 1237127) (lf 16107044869) (lf 1237127) (lf 1237127)) (lf 62126769446953) (lf 16040845519) (lf 1085498367919587504)) (node (node (lf 117108257235091) (lf 1917073) (lf 117108257235091) (lf 117108257235091)) (lf 66524279119913) (lf 53332287234073) (lf 8523751521)) (node (node (lf 2214846491) (lf 131953610063926) (lf 2214846491) (lf 2214846491)) (lf 96114251527134608856825886) (lf 6913040483) (lf 3162411)) (node (node (lf 127005875314855) (lf 15435874400) (lf 127005875314855) (lf 127005875314855)) (lf 56630687883331) (lf 136905372803301) (lf 3359079))) (node (node (node (lf 1679505) (lf 12885426183) (lf 1679505) (lf 1679505)) (lf 3959840787) (lf 5839151171) (lf 8523800679)) (node (node (lf 47832446984211) (lf 117657945423896) (lf 47832446984211) (lf 47832446984211)) (lf 136902151184565) (lf 12765570287955625000986) (lf 3219847)) (node (node (lf 53328528793625) (lf 117660629778496) (lf 53328528793625) (lf 53328528793625)) (lf 1581121) (lf 129757943210148) (lf 3522871)) (node (node (lf 89464347826477860678565896) (lf 16913350780) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 99135754527527676485877828) (lf 68726792429645) (lf 3252619))) (node (node (node (lf 1302663) (lf 16644104312) (lf 1302663) (lf 1302663)) (lf 103366241058964) (lf 1761367) (lf 136904768684216)) (node (node (lf 48932092846103) (lf 119858042454056) (lf 48932092846103) (lf 48932092846103)) (lf 1548349) (lf 1135028616763703500) (lf 3326221)) (node (node (lf 11476983971) (lf 15705112648) (lf 11476983971) (lf 11476983971)) (lf 869299194036617376) (lf 130857454854310) (lf 3457353)) (node (lf 4094042157) (lf 1486237360156401730) (lf 1957999) (lf 1089543)))) (node (node (node (node (lf 1089541) (lf 14362001413) (lf 1089541) (lf 1089541)) (lf 11879702699) (lf 5436465223) (lf 1974385)) (node (node (lf 10403111059) (lf 14228267092) (lf 10403111059) (lf 10403111059)) (lf 104465886920854) (lf 48934106603545) (lf 14093884494345342271550)) (node (node (lf 981871590655615122) (lf 138550545711156) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100905971869) (lf 1004422578034032798) (lf 3277083)) (node (node (lf 25841275035683) (lf 136353804124246) (lf 25841275035683) (lf 25841275035683)) (lf 125908377215173) (lf 62129453998121) (lf 3391835))) (node (node (node (lf 6198790635083801870468) (lf 16912449541) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 132504104607917) (lf 62128917192783) (lf 1085497268139327664)) (node (node (lf 117110136316053) (lf 16644186232) (lf 117110136316053) (lf 117110136316053)) (lf 66524279021593) (lf 136903762043093) (lf 8389599329)) (node (node (lf 10805829787) (lf 109963645616186) (lf 10805829787) (lf 10805829787)) (lf 106115691372703) (lf 6913024035) (lf 3211569)) (node (node (lf 127005875364007) (lf 16912449632) (lf 127005875364007) (lf 127005875364007)) (lf 127007486189767) (lf 136904835899561) (lf 3539303))) (node (node (node (lf 1417373) (lf 14362402902) (lf 1417373) (lf 1417373)) (lf 93089501971846011145191444) (lf 46734814781461) (lf 7986798647)) (node (node (lf 100615582834835) (lf 126454038577176) (lf 100615582834835) (lf 100615582834835)) (lf 136902151184537) (lf 53332555817045) (lf 3285391)) (node (node (lf 106113677910173) (lf 126456722931776) (lf 106113677910173) (lf 106113677910173)) (lf 35738221944865) (lf 1892455) (lf 3277117)) (node (node (lf 128104984289447) (lf 139654083887216) (lf 128104984289447) (lf 128104984289447)) (lf 99135754527527676485861384) (lf 132507057873125) (lf 3473785))) (node (node (node (lf 1695903) (lf 17046757502) (lf 1695903) (lf 1695903)) (lf 65424767508503) (lf 103367511432038939215151126) (lf 2072795)) (node (node (lf 84628054252200188107194376) (lf 15704850472) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 33539064504349) (lf 1826911) (lf 3260687)) (node (node (lf 55528088969251) (lf 117661971955796) (lf 55528088969251) (lf 55528088969251)) (lf 6644392003) (lf 1908841) (lf 3260747)) (node (lf 97318390292645) (lf 129206509461699) (lf 69826438291535) (lf 10200743941))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080685108) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218149) (lf 5167996997) (lf 140203907735783)) (node (node (lf 401425) (lf 12080021521) (lf 401425) (lf 401425)) (lf 93696104730989123407855654) (lf 119311441649815) (lf 1925339)) (node (node (lf 6789122479188201341064) (lf 102266661453876) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 95509714830349899919622172) (lf 53332690001951) (lf 3211543)) (node (node (lf 88253503491431971867082756) (lf 15705210964) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1613893) (lf 66528037642343) (lf 3424597))) (node (node (node (lf 1122437) (lf 1089632) (lf 1122437) (lf 1122437)) (lf 12819226795) (lf 14027448519) (lf 62129722499121)) (node (node (lf 46732801122323) (lf 786449) (lf 46732801122323) (lf 46732801122323)) (lf 35737953558569) (lf 66526426882073) (lf 8523849849)) (node (node (lf 12684861595) (lf 116560447045686) (lf 12684861595) (lf 12684861595)) (lf 35738356211743) (lf 6510338129) (lf 3227943)) (node (node (lf 56628540137507) (lf 126458467762266) (lf 56628540137507) (lf 56628540137507)) (lf 8412670172896167501956) (lf 128108608659625) (lf 3342691))) (node (node (node (lf 630801) (lf 1105937) (lf 630801) (lf 630801)) (lf 3959857203) (lf 941365585509941392) (lf 811059)) (node (node (lf 7822230220957885309060) (lf 92369177608216) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 106115288719529) (lf 136903762026697) (lf 8121098337)) (node (node (lf 12819095707) (lf 125356808634426) (lf 12819095707) (lf 12819095707)) (lf 105015911309471) (lf 13134568226422340206660) (lf 3473717)) (node (node (lf 22542605918217) (lf 139653278580836) (lf 22542605918217) (lf 22542605918217)) (lf 7896134315035445444742) (lf 8855486620552901755048) (lf 3482023))) (node (node (node (lf 385041) (lf 15301640199) (lf 385041) (lf 385041)) (lf 11363464596172608667668) (lf 121510599237829) (lf 8121147449)) (node (node (lf 6715326495144419672198) (lf 98967321215016) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 33539064422427) (lf 51133398294557) (lf 3547567)) (node (node (lf 1335331) (lf 139650862661696) (lf 1335331) (lf 1335331)) (lf 106115691421873) (lf 108203214782563847118798918) (lf 3522881)) (node (lf 8560081976655523119240) (lf 128107668906181) (lf 130307900350669) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 12483338298) (lf 1204359) (lf 1204359)) (lf 3288719399) (lf 14027432133) (lf 140203907735727)) (node (node (lf 1450129) (lf 12482723857) (lf 1450129) (lf 1450129)) (lf 105015777091751) (lf 118761685827734) (lf 2072701)) (node (node (lf 1269787) (lf 117659824472116) (lf 1269787) (lf 1269787)) (lf 103916399665309) (lf 69825364418591) (lf 3408153)) (node (node (lf 125906229502117) (lf 139652204838996) (lf 125906229502117) (lf 125906229502117)) (lf 55530505183301) (lf 66527500754985) (lf 3359063))) (node (node (node (lf 1105927) (lf 15436128358) (lf 1105927) (lf 1105927)) (lf 16040583343) (lf 14966972619) (lf 132507057856689)) (node (node (lf 46732801187861) (lf 15435874321) (lf 46732801187861) (lf 46732801187861)) (lf 35737953542185) (lf 66526426865737) (lf 8523817073)) (node (node (lf 14832378013) (lf 125356540198966) (lf 14832378013) (lf 14832378013)) (lf 34638576148511) (lf 6510321697) (lf 3457321)) (node (node (lf 88859811120685952352403462) (lf 138553095848026) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 47834058006599) (lf 136904835915977) (lf 3457381))) (node (node (node (lf 9887797121271134814212) (lf 12080701492) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3691405347) (lf 5704933443) (lf 8121147495)) (node (node (lf 30238650343447) (lf 105563317338136) (lf 30238650343447) (lf 30238650343447)) (lf 136901614297257) (lf 1117012018828214424) (lf 3162371)) (node (node (lf 14966841503) (lf 139650460008506) (lf 14966841503) (lf 14966841503)) (lf 7084410014100092207262) (lf 128108474179749) (lf 3408183)) (node (node (lf 89464347790445215167578120) (lf 139653412798566) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1646665) (lf 68727060930661) (lf 3473779))) (node (node (node (lf 1302673) (lf 1916935) (lf 1302673) (lf 1302673)) (lf 103366442524836) (lf 120960776315028) (lf 16712007896)) (node (node (lf 13745439023113) (lf 109962437656616) (lf 13745439023113) (lf 13745439023113)) (lf 11584834534455804051482) (lf 139103053766869) (lf 3244301)) (node (node (lf 3422871587) (lf 13422559304) (lf 3422871587) (lf 3422871587)) (lf 869299194305118384) (lf 128108608413863) (lf 3260743)) (node (lf 10994520702001000833058) (lf 8560262142083443753096) (lf 132507057823917) (lf 3408255)))) (node (node (node (node (lf 1597587) (lf 13422862408) (lf 1597587) (lf 1597587)) (lf 4228243495) (lf 8707854109071898132676) (lf 140203773452495)) (node (node (lf 3422740499) (lf 13422362641) (lf 3422740499) (lf 3422740499)) (lf 104465954168982) (lf 53332287348821) (lf 16980484285)) (node (node (lf 10404368998033204142098) (lf 126455917625396) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139101174472877) (lf 140202699579599) (lf 3162395)) (node (node (lf 8412526040113556504708) (lf 126458199326806) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 117111478853827) (lf 57731139051561) (lf 3490135))) (node (node (node (lf 1368199) (lf 16107217008) (lf 1368199) (lf 1368199)) (lf 91882494582086001678942224) (lf 8781650092566125297862) (lf 8892402629997261095088)) (node (node (lf 99516339626131) (lf 16107044881) (lf 99516339626131) (lf 99516339626131)) (lf 66524279119897) (lf 66526963769369) (lf 8523751489)) (node (node (lf 2080595991) (lf 138550679928886) (lf 2080595991) (lf 2080595991)) (lf 96114251527134608588390430) (lf 6778806339) (lf 3195179)) (node (node (lf 100617059360931) (lf 1917024) (lf 100617059360931) (lf 100617059360931)) (lf 56630687948871) (lf 132506789388489) (lf 3408231))) (node (node (node (lf 1286277) (lf 12886007872) (lf 1286277) (lf 1286277)) (lf 1482805) (lf 5839151123) (lf 8523800663)) (node (node (lf 47832447049751) (lf 119856968712216) (lf 47832447049751) (lf 47832447049751)) (lf 136901614280873) (lf 12765561280206010400794) (lf 3227907)) (node (node (lf 35736342732825) (lf 119859653066816) (lf 35736342732825) (lf 35736342732825)) (lf 35738356260913) (lf 127558718357668) (lf 3359035)) (node (node (lf 92919941079177) (lf 17047568510) (lf 92919941079177) (lf 92919941079177)) (lf 99135164195684672269221896) (lf 68726792429613) (lf 3375481))) (node (node (node (lf 1433735) (lf 16912449543) (lf 1433735) (lf 1433735)) (lf 1499191) (lf 52232641470487) (lf 136904768684216)) (node (node (lf 84628054252200188107210772) (lf 11275075624) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 35738222026805) (lf 995415378645057692) (lf 3162383)) (node (node (lf 93469629776035) (lf 131954818023496) (lf 93469629776035) (lf 93469629776035)) (lf 869298094524989600) (lf 127558852591782) (lf 3490121)) (node (lf 7315267629) (lf 113813212455107) (lf 69826572574823) (lf 139269)))) (node (node (node (node (lf 73733) (lf 14362386518) (lf 73733) (lf 73733)) (lf 11879702695) (lf 7449731147) (lf 7584211053)) (node (node (lf 84672462880915) (lf 14362001425) (lf 84672462880915) (lf 84672462880915)) (lf 1515577) (lf 53332287348809) (lf 17114718431)) (node (node (lf 981886983952629915) (lf 139650057355316) (lf 981886983952629915) (lf 981886983952629915)) (lf 9298010295745849426076) (lf 1144036915530088606) (lf 3178785)) (node (node (lf 56627600613411) (lf 138552827412566) (lf 56627600613411) (lf 56627600613411)) (lf 125908377247941) (lf 66527500509225) (lf 3490139))) (node (node (node (lf 7379382255801213173892) (lf 16912523388) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 132504104607913) (lf 53331750395977) (lf 974947)) (node (node (lf 117110136348821) (lf 16912449553) (lf 117110136348821) (lf 117110136348821)) (lf 106115288719541) (lf 119311441764505) (lf 8389599297)) (node (node (lf 10805829783) (lf 116560715481146) (lf 10805829783) (lf 10805829783)) (lf 140200686117047) (lf 13060754226330580041762) (lf 3309873)) (node (node (lf 6715398561535624495238) (lf 17046683744) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 127008023060679) (lf 128108474212521) (lf 3244397))) (node (node (node (lf 1679517) (lf 14630469639) (lf 1679517) (lf 1679517)) (lf 11363464596172608782372) (lf 12544200349672429731908) (lf 7986667575)) (node (node (lf 118209782161559) (lf 15704719384) (lf 118209782161559) (lf 118209782161559)) (lf 136901614182553) (lf 68725987057755) (lf 3326211)) (node (node (lf 106113677910169) (lf 15705047104) (lf 106113677910169) (lf 106113677910169)) (lf 4362575905) (lf 57731273482279) (lf 3244351)) (node (node (lf 128105521160359) (lf 138555109113976) (lf 128105521160359) (lf 128105521160359)) (lf 119310502125765) (lf 139104396091627) (lf 3187075))) (node (node (node (lf 1695919) (lf 10200743953) (lf 1695919) (lf 1695919)) (lf 34638307680279) (lf 103367511405016791359471638) (lf 2072763)) (node (node (lf 88520954929301) (lf 131952670539816) (lf 88520954929301) (lf 88520954929301)) (lf 68723570860085) (lf 53332690034775) (lf 3391763)) (node (node (lf 29140078370853) (lf 119860995244116) (lf 29140078370853) (lf 29140078370853)) (lf 13356277955) (lf 62129454243941) (lf 3359055)) (node (lf 11611234469) (lf 981897982156300482) (lf 69826438291503) (lf 10201636888))))))
set_option maxRecDepth 524288 in
private def p2261538 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c409b80c90046008400f81a101a6202412e8839144a201417581d50e5a1b843a1829905960d16408835f04cd0cde123826285d7066c4048a4f041e289440280490046008400180010fe20bac321865b04c606bc3a087250dd21b543ab8719022a287c17642eb83362024527820f144a201402487f700021fc4175806d0df21b5438c8115048e287c52082ed0dd21d5a175c419066e0bac4064337866e0a72175c41905d620441ae8359144a20141238a410fda28fa175c7f90fe60b2c14d833d0676020212ec1a101e603c4011801f0ca2097417543378ff21fcc1a383450101097610781a101a603cc07881370fee1fc4519813704ba0d8432883370dd21f5c3354337841e04dc026804b00921fdc00280010efe1e3c52181170e2e1c7436886dd0e3e1cec3be815b047217e41fa842284bb083c00187f1035e28ac39141a18392066c07980f1026e03240248023003e000c00087f10342202406d87050e0e1c2438586d10daa1b6436e87190ebe1ca43b7811504ba20e45128805048e295c3a087430dd21b843ab872d03aa083c50f8a51035e0bb432a8359066d295e1238a55804600841314a53859619ca528c19b144a20141238a1f14821ba451f8a4f86420d6414d82cb1021287e1188151143d28fe11881510eae0bb450fc2f506ba20441dcc2cb06ed097640e80250046008400f800500061fc412e86410c9e20b40d7806b041e0ee40ea872d0e621b8437287850eee118c1ec8a1b903220543b6c3bf145d0976011801f04ba068c50d82eb83aa0b9e173872e84bb20740cd80250046007c00280030fe220b40d781ef00d6083c40a83b903aa0f642b18730834320740e4819b01e603c409b8281050a0a0c0d281a1105a287c1758839142e2054118815100921fdc01280230042007c00280010fe2097403686f90df61b5436c87190eda04541dc83d90ee21dcc37486e10eae1d0c51f82ec84bb08c40a88023004228643b887730dd21b843ab8743149e0bb412e880d100a288c408830b05aa0dda527c23102a2008c0108a3f85ea0d74408837714530b5413188048e73168c33742eb819204dc07880f30336068414281a5143e20b440e81ef102a0bac3fb87f1146515961ec85638dca1dda175c28501e603c4174ca190eea0b9e37187dd0cd507be012802300421ce41df87d9145e1b8440c87850f56118c322854b145107260cd80f301e204dc06480230042084c0f782eb05ce072417481a5101228fc2be855f0b22163c2b28563102a20e4512880504ba1d04374878f0f92291c40e8a4f08ee192a527c47b08962064526c4c70cdd291e260866e947f202409b81ef05ce0bac07980f10192008c010801f03aa1cb439786e10dc61d0c3ee825d100a289441c864f0cd528ee19f884085d3072409b821303de0b9c17582e90096000c3f88a3b105a066c07980f1009a1fdc01280230042007c3f880d3050a207450f857d147a20e450b88150b3a20d42ba85770bea181c1d48841148e1fac37487410ee209741eb8805147e01b437b86d10f02110c0ac8a4b9022292616a8670948f1a742948824947f10ec4124a3d8afa167c51ac815145b0efc2bb4a1f903a20b43fb80250046007c00287f103aa1cbc39886e30dca1f743bb8739102a28641ec806d07721bec3ea876c8e73285c51f41c9826e084c0f782e705d6066c07980f10192012c02487f7000600043f881c90e72045c50f8809146a207451e865b14821ba43c78a4300da28b437c4a45902a0ecc1ec4a438cb6114c28483b708f5290601180210e821f5c12e8805144a28fe3358838947b084c02580030fe228ee0d78a2d0e4928e623d8a37875215da51ac2130096000c00087f108ea036c3838a2d8daa1cdc0f84a1f826e084c0e4819b01e603c406981a5143e28b441c4a3380da28ac37b4a31889a118a517c4bb091d28b6109804b000607c439a8a2b8da2286a514c8290b4a15da50fc81d105a08c40f782e705d6054402580490fee00940118021003e00143f88a17102a28a403686f70df61b4436c871f0e761db41dc83d90ee61b843a1825d100a288c408815b04720b5450f4a298462054402580490fee008c010800314321dcc370874304ba201451181f110221cd416a86d10e3e1cec0ad8a1f04712866012801f1431289e18a83768e73084c02580030e3a1b7439c81f0944b0b1414c4a2382b22092510c5a90cdd287e3608a1d86ee0c5441e4a1b8e761c7c02580490fee0d840ad86c7047128661ec841d07b9285e1df85af0aed11261df85af098211220f7c04b0092000c000811503de1c743e18738942b091c17f825e94271d04508c7ed0f69283e1c8854a941b14d42a44a0b897a1232504c5570aaa10542f78062940f155c2aa841507412816219822f010127963d587e70fb1035606b80d513c9280e46c80ad122528063a887b98f8e1ee24ffc0a108c127f637187ae93f7034c14449f9834a0a1a4fac9f50f1d27de370878508c127d6374878293e712542be866e93e31be44f7c04f0ddb1b5437646cf8d9e001a4f6c007009e1b3c3ef86ea93d71fb43a649e9877e122a4f3c39112dd27960d381a91317001c03686d30fc21be2281c6f900d911261f683eb081e112221ec0df091d108e1db8503087a108a24dc98b093625f42508980893712ac24d89929317262c4ce84971375) (q (ReplayFast.packedGroup 6 0x288c2be8a4a86b70d1401280230042007c0e8872b0e5a1ba4370874d0f6a1e1414386470c9215ac23183a9103212f424743458afa108a0d9c2e7100a06cc41685b105a50b9e0118021048a098c14389eb0e810b4e16b867083df056440841b3904a056440882db0366191c122824d100a2034185859904de19c40c685c50b8620a440a8a59106906ce412802500420a1c0d9874d097a1ba440c87830a5e11920d9c02300420a1c3a686e90e82098c40287270b3217142de8815105214d452041a1903a01ac07980f1026e032400087f10342202406d87050da21c7c0f7882d0046008416988010366190432688411446204419f81e5100a0b9c321826285cf00940118021003e1d0c3a486e10dca1cb43c581d108c6167c50d41e5857e0a5a0d9c1b30dd21fac0f2857d0b36167c41a8815077e15cc24985f50c0e13f434e884085a706d402487f7144620440ad82c70d6228ec14d41ef8c9e0b4c0f7880085a701243fb8a231022056c16386b1050b210412ec33f052d07be2c781e483430684400865300921fdc00081b30dd21d34143824d022a1c5c368871f03ca15f42cd858f0b3e20d4416881514460efc0ad85730c0e1ac442041e58046007c17381d083671fe43f980250046008400f872b0f0607442be859b0b1e167c41a882d102a0efc51785731032182c3048463089a02044108515092506860a880490fee00040d08245049a201440681150e2e1b4438f8a231022056c169830b0d8e1ca41bb41a18ca60544143874d0dd21d043eb81a103ca20b451188110366008c0108263100a0b4c0f788410d4e1abc41e8835062a08fc1bb41ef8ff21fcc0f785170a3202020f7c7f90fe6124c1e2857101020d0c35241e58cd605442c38a23106a204411f88250046008413188050d7a0b4c50e41a18cd615f40d081e4835b17d42ba41a18cd615f401180210b0e160441a88291446204411f81ee80d7032403581a101a606b4404880103360c8414d82c706b620420d6c0c901e203cc03581a101a60d142be8809100206b441c8213859e19c20d6c0c900d606840698809100206b40cd8285053a0a6440282c7048e2044406834904b906b606480f101e601ac0d080d3068a19442be88091002066c09b80c900921fdc0118021000600043f88285100a098c3a086e90eae1e3c3e487eb08ee06b441687230e4a1b4436a871f0e32045408b84531472142427f81c902b6084c17b82ec88ef19442af85610c96114c23b88210d3a1a0c4204345901220040cd834510720b3c14c4345901220040cd86510cd61f643708743004600841428299100a0b1c1a249e58bfe01b23a5c6e70e9506860d0806b10020d742cc88388e5308fc41a46dd85b608fc0f545998afa27920f2c82d144620440f288290b2a28d20f2c57d004a008c010801f0aee15d41d483bf102a166441a823f0c0e0794420880504c61d0c37087730d4e0f5c41e84390bd618f21aec35d1049085e33c883c83570c5c03141a180d620040cd80f301e204dc06480490fee000c00087f10342202406d87050e0e1c2c36886d50dba1c7c38c8729022a06ac0d6821704260a14402824714c220e41678a5705361d04374875705da0bdc408815b0ebe0cfc2e188410d6a20d2530c0230042193c33587d914bf1f9c3a18262850b0b0414c41a180d6200407980f1026e032414082850506068441c89e50b8a16f42e185b1102a20a441a882d0a6a29644124a5d88c6296e372878a94b30094011801f088229461ee87730dc2293e3d5854a94830094011801f0a961eac370877307b20ea42474a3f88c628f63d787c70f1128de1318a338f1628ae3d2874893cb288c408877f85b619c23bec7730edf1f9c3c2472785ae19d21fac54b061327f43a341a19446068212ec6b3108107be131880503cb0b4c0c681e483531fb43f541a190222074400819b0092008c01080010342203408a87190daa1be40d481ef105a19ac1fa87d910521b843a18263100a0b4c185876e8353066c3fb87f104ba1c9c03681a910590686408881d1002066c011802103420c240f7882d0cd61f5c3ec86e90dc21d5c3a182ed04c60bd440282d307ea1dbc41443f58a6a0fd23b7c18d04dd07be012801f03de205433587dd0dc61dd451b83d8861320040cd804b00921fdc01180210fe20974393882d035201b437b86d10e3e1d6c0ad866b0fae1f6437486e10eae1d0c17682630d7a0c22393c025003e07bc2d68815106a19ac3ee86e30eea0f742dfc44110490fd601280230a96279433541a1842601243fb81a10da21c7c0ad835d906219ec35e883c84bb09744168025004619ac3ec87dd0dc21b8c3d58775143220542df882905d314d42a541a18096000c0d0425d83de0ba440a41a18e6a07c2035c1a10afa01ac069880904ba20e43af8a23102109762be819b0b36163c41a835d105907263fb80030fe201b40d786fb0faa1c9a035c1a10afa07240cd80f1026e032402487f700021fc440e825d10720fd440480db144a1c1c384870b100a1b5436c86dd0e321bec3948115048e295c3a086e90eae01ac036821705da0bdc408875f859619c2035c19b04ba20e42be80030fe201ac0d784238b22291c40a43f58336097441c857d034a20b450b88150b3a20d41aec5750c0220c2175ca290ce109762c78a3d105906860e4819b01e6) (ReplayFast.packedGroup 6 0x16fe40880250046008400f89e501fa1c3c38886e10dc61d0c397877505d615f423b81d1102a20041ee85c30b7e20d24f2c8110046008424a8525100a1fac52f872c8e2f012c0248001022a1c5c368875b8eb60c1a3f5c49513ca19bc23bc023003e15f42e284768a4b0b5433942ad8fce1d0a13dc06b0042007c13e82ad04f60a0450b80fd0e1a1c3c38886e90dc21b8c3f587430f0a1dd4292884114b214bc41c4a598fb22054175872910490bae011802105d51ca6012801f0afa1ca41ee8561888220d2292c5250abf157c41c452583360094010801f0fb2205451484bd104a206435a8465106a14ac292872907ba0f5c34e8561075217d42bc882c9453008c0108a290ce51f6626087d8942f12dc50b883884fb032401280230042007c32086430cba09f4329882d1072286c07e870f0dc21d0c3c2826308c6201440c8a5185aa163a50dc495091e20941df8a1a855b01ac0128023003e2964530829f05560ab440088390ce21abc2be85c50b7a170c4168815105220d441284410a6a2942531c7730f571f9c3d54a61804a008400f80fd0e1a1c3c37486e10e9a1e141438649049a118c406881914c220e42af86851081298625e8a3a94b3125407a8a3b149712dc41c4a418be6018a51dc023003e19cc33782d505b615f44028801048a07441438a3993d61caa389c7a50e2528d625b8839092a19bc41284b5102a1704518c6cd106928762e0866e942f125450b47d98fb219ba50dc4b51029285e33787d913cb205425a88248fb3066c50b87d88fcb1adc41a47298b52170c394882c8fb320b42e28729834a200225bc4b710491c8e33f880c8e131b2c412415b82b620f4362882482b719e4420810f8d722092078c57d0046007c0d281d5105a08d42d4883480d70324078806b021e034c511881110120544412815b067e0cec19c8841101a1ac441c87090d5620f238fc0250046007c1ad86710ce620642be84c703a2205440083d907661abc41647098596008c010867103b2201412382630afa008c00f87430dc21cb40e886b510020d762e1883483b30b2c33887f9003a0c54512826f06ee05c40ec8201048616d40c9415b902220241ae815b107116760ee859c8df31a9c42046d9862a0afc1b8459d8396200223bc1d110010d6e012802106b511261ec8801076606d4416435b8896118a199c2c5052d07f63a381d103671b8c39741a18c961d043f687c8821f0684190881d019206cc5118811021e20240adc2cb052d043e408832100d603cc0788151026e043c07687f90fe6012c02487f70046008400f801d00021fc413f815b105a0d6c42083310666203408a81fd0e2e1c6440286d10daa098c39d86f90e8601b437084190e5a1abc400803d0396074411c861d0b3a112440a435b8046008400f868310421abc4008477100a098c3a187490dc21b94396878b03a2108c1ad447788ee0b54339872d097a1b8440c878508451abe2d8877e82b720441908151021e012c02487f70046008400f80010db221041988333101a045438b86d10e3e1cec0ad86af100207f440282630e861b8439681cb0d6a08e20fec2d506160db4179826f0d1207f410e870582e607ca357c6af10211b660118021003e1a0c41288210d5e200436c880504c61d0c370872d068a074236cc023003e0b543398345097a074440c873308461b9c3c646af82a20b6c1ba823f106a19c42be85c50b7a2054414853514b1188e420855f8d622092297c8250d7a085a0d9c35d107106c63f387e4834320740d0883900d603cc0788137019201240118021003e00043f881b31012036c38287070e121b4436a86d90e3e1cec38c86fb022a045c0d8863f0c82190c2af882d0b3620045118811059614bc40282630e861d2437086e50e5a1e2c0e884230afa206425e86748b370b3c0f7455f8caa157c42041b1809601243fb80230042007c0d888010b3620b4511881102b6097442085010d5e201412382630e821d0c37486e10fd61cb434e81cb03a2188c10882388d5f097442087f90fe61fdc011801f0fe228940f281bd067a020420c83c500da123c25e881908461e0c3c286e90dc21fac396869d0422072a2cdc80101da012c3fb80230042007c2ae855f108220940ac850110221664402824704c61d043a186e90dc21fac396869d039617dc2ff82388b330b2c3f9801d144a079411581c1002a05c413782730626030c2c7c4bd0ce5161e16286728abf20940ac881104bb0b2c12e41b1859e06c441681ef836a0a620d8c0490fee008c01087f103de2104511881102b614040d88805048e098c3a086e90fd61a742fe89e483631fe43f987f70fe228940f281b1067a020420c806d0bfe1a743f586e90f06108c40c8a0b097a10c42474423804a008451841ef859e0544412815910220cfc14d837503ba19c20d9c0250046008400f81b30c7e1904321865d105a07bc400882502b22044297880504c61d0c3a486e10dca1cb43c581d108c60d6e2be881905cf12f433741ef804a008c01085b105a6201413187490dca1e2c2318819097a19d441282db03dd06ce1738805036620041ad882d08460a1c323864914462044297c2d50a5e15f4338452f804a008c010801f03a21cb437087850f56118c2a58819105212f4284c5a30ce9108e011801f0e9a1ba4395842288ef008c00f842383a2))) (q (ReplayFast.packedGroup 6 0x34c404800100962044165827f101a001407e804d100a0b2c13f880d048e19c42be80230042007c13187410e861d2437486e10dca1d5c39687730f161c7c1f9819b10020a6c0ea8321143e0bba026c0f301a6202406480db01a201340258811059619c42be801f004209fc406800501fa0544076802303ca28941a2833f0676066c374884103b21ed425b883d1002074439886e50eee0cdc41685a90d5220d2002c02300421c3c38886e10dc61d0c3978775042e0012025ca230042007c07e87110dc61cbc3ba8217100a012c1ae82f70e4620f2026c809009a288c0e4404d901201340e4ca531021013600f802101fa1c4437187750e5e202401280230ce619bc02682cf0afa20544008a1907b207440ea8233076607221aec303009503ce40e80db019203cc22488110506130440a8825053e009400f86710afa0f5c40282b310021abc2e185bd06ba20b21ebc29f0ce215f422488110506130440a84bd1032209407680250042007c1eb84650f0a1b843b983dd088220d42e185a910021664155880888930a0c2608815104a0a7c012801f05520ae440488010b3619c4416857d0b8616f41aec835105211041748a6307b90a0e14f867281e7207406d80c901e60a0a175c7730e5a0094011801f0afa1ca40e883dd100211041ae40f3904a12f440c84c1102a03cc40880250042007c22483d70a6211943c2878b0dc21b943b9874907ba15f433882eb05960b544048245100911260128021003e03f438786e10f0a11941ebc4eb09ba20f433e882081e70094010801f02b203f435c870f0e22210437086e30f0a1dd423284dd0a5620841eb851301e50a0e40e80db019211244088525100a294c404824505061b8c3a38a288893032406d881d0042007c14186e30e22288c07e42838cde15f424783a9004a007c397877507b2205402684770fb2202213ec37f079103ce1d4849281b7036c079427b8bda018a079c0f3149504de0e880f58dce1cca079c81d01ea125451a88110a4a20145298809048a03cc14187eb0e5a1b843a18a2881e7125407a80f304fa285c51d410f947e283a035c4950cdd0006035813701920004069880901b6043c13d883885d3009401182e884f71c244088449056e09ec40244498e122044010801f01fa1c3c370874304f6201452b804b101a1c5c34286f8883717c45204285867e0792087c00101a6202403580db0192043c14f82851082129c408833f08360ccc14d86e9100a1ed41598671100216c4224865b1059129e14f8025003e0ac415c8805100228940da8671105a15f42e2865b102a11241d985650f750a16064806b0002034c40480db021e0a7c142881108361ba43da84a7100a0acc40084b78cae19c4357857d0b8a170c2de882d102a20d441483b30bee14d42b344a78cae03245128333067619c422484a7105a16a441a86b51049129e3f9855d038205c41378315107a1aac41244498afa066c0da85c50b7a20b440a88290766108e29a856a88370a7c0768771068a2014159880107e70aec33843458f521dc439580250046007c51283330b0e066c19d86710afa0aec40081cf066e20b42d785a30b522054414883507ba189c2a643378fe6009400f801d0aba070400a817104de09cc18980c3098e291215dc57d004a007c35785c5148a20b2142c29f0572200433885c30fc9056e1ad8818821f008c010801f01fa1c44371872f0eea085c402804b05ea043c420815b10220b2c19f836f053608c40cd859d0ce1043e00f802101fa1c44371872f0eea085c402804b0e1e1b843a18023021e2044165827f101a0b94131427f86720a5a11ac1b50ae9085e0128023003e2894162819b0ce215f423b81d1089220520adc685101a0be410b40db81a6202424a84a7094a03d441c8815009b0094011801f0ce619bc16782cb0afa17042d785bb1002204441a882d105208d429a81d50093152c001c7ab0e59000603581370192012400087f102b609dc06d87070daa1c6408a8003009a0a1415b82bb04fe2012171c4330c750a16010801f01fa1c3c370874314ae2014384827f902209ee0f2833f0c4508361df8572809b12dc0014005866e2012001c049026e00043f8815b04ee036c38386d50e32045c08a881d00d60324012801f1072000c19082e306662014002804b053e0acc40086710ce615f42e285c3097a205441a882510321104211877d07b9012e0118021003e03f413382ad0e1d0016064815b1072000c1908333100a000402481370fe209dc06d87070daa1c6408a82e3103a008c010801f092a03d413387430dc21cb433982cf1002286c416834503a2066c14e40039072012409b80010fe2056c13b80db0e0e1b5438c8117022a1dec40e806b01920094010800300960a7c10688110ce612f4412881909ba113423287830f0a1ba4370879b0f460a1402680050a02134c299841b07e509e61158080841b0a7c15c88010ce2170c518882480970094010801f01fa1c3c37087430f0a295c4028587097a209440c84dd08c9000e41c8049026e00043f8815b04ee036c38386d50e32045439b806b092a03d452984951072012c00188110b0e201452b824705ee1d043a186e90dc21d5c3b282ed06c608340f8415b903a01ac404815b102209ec13c828304fe16fc41c89e50a5f14bc42049e586622034353867f1079) (q (ReplayFast.packedGroup 6 0x102223c091088d030601480c0818700a406140c580520312121c08f048509060478240807b00cc01e403f806600fa0b1c08d02c5281601c8a0481cf00d407340e9806a03a20dfc037037d03ae01a80ea874300b41d040c78052031a0ccc02b033105960468164838700dc0e141c1806e07021d1c02d07450e9e01683a6832f00ac0cb41938056064a0cac02b032906460158190827b023409e4a7f8b7a19d2539c3c50af51e8616d8a72885718d4215863c8bf717ec4c4474585b629c237bc3990aad178e3ed87448bc317842f1806280db1bdc036421b8436086414346f3809e1e843794a7d8a16114c23d4a7b89be25fa53cc98f14ef1aac4c04a75848a197c06982a505161e4c24046d38da6001a376c04f0dda1cf22fdc6b5130117e62e28670866b1714265867481e717e42fd806d01e60cd209ec13d0246058a539c5c30ce129c62de867094df1aa44c645ef88a625fa13dc5ef04f529b629a86550bee15a2535c1b5052929a6126833105dd299e53386590cbe2682533c9290cae24e2532c9cf0cae265a531c1bb0539298606984a508fd0d1e1a38a0489e713cc278806294bf125c3b34a5984e609bc09880c2940f281c01685568823104422346278a6a189a52bc2a7049a0c8c1434a4f8b860b4a311c44d0952188a3e5c7cb0c951df622f877d07b109e601b8278949700a40168470948b12a422687749483130450e455b8b6a156a51ec247048a248251dc4bd08dd1e3e0c1878f0fc928d629a89c88007000c0e84a3189fe26da37bc7df0ded1e3e184825e8e17192c3c7847a8dfb00a4016847281b301b406c86fd0f861c2a301c6b10d8e180c4624a2b848e097a514c45f147a152a1a4c34905390fbe32d83ee940328041434a278afe0e441ea877d08bd288e3f48694943f09144fd43cd8b820f3250bc8ad0122023c2da863d0bba22d24f4c8b90d8222a23c3c7db0f0d1eb63ed87ac9093285c33e8a17118222a4355868311891f8629a85850fc11d8625d89e88eab1da43aa46d18a6a173c36843ef88f6159c1f6c7b90f290f36048808b109201cc1f683ef072e0f32399c08f011a0c84399876106e9177e048808f0bbd1cce047808d0e65285e0288055142e13ea50dc5a30ae920d641a88bc943316d431e478b8f1628ac1304a178cf622d24f8c0d305521ddc194879305112796047808d05aa289a06ac28901aa0a1a37dc6fb00d922462d0855290730cfc35245df8bea177c31c47d98fb2180445a48358d6222a240ec5f50c7120361658374901302f40864801867222423fcc6ab11511fce046808b01be1fc6168810a8fd702841c384708fcb060c50647e18306152a3ecc091011e16a431d47c78d6a22a23dac0ad04c51ebe0d285688f47060c12f8309141d177e2ef88b48f271e5c3d287528f1f1e443f387ca8f0b0694442477b8cb6112c1d9839108f627d422f46039172180c45a42eb85d61d5a3bbc65f01a611f2374c7830cbe034c374878f08f91d963b282608c07024404786030bbe18e23bac39108bd1d9e225845e8ecb0aec3a04761859622323abc44b08c11d360dd85768dcf1b9c3b34743858a09ba39bc3b30ad51cce190833106e60c34448472f857e0dda394c38b07560f62391c1a50ad51c7e2d486708e3303ec38bc74d0fda1c32384c0070e4a1b4e3f086d28e0f27c403646f981520982375c6eb009d1b9622586e3815a1182368c3910a8d1b3e36886ce8dc30ecc23d46d5815a0982313c3910c47151c51e845e8c1f0c242a4431982e20a4413941ab863206aa2dfc411081e154a2dcc60b037215d22cec2c705290d161e283448b37104c1d0459992de13044c945658c1618ea2b0c97b0b2e271a2afc8b90d6a2312299c2b3007603f2297c9a1097a263a295c245048e248434289388a27144c4b9859711f5144e2c1858511dd12de36086b513be19e44f044a78682183c3524477862a09c2224c6070ae50fce0fe826287af12fc247435d8b5615d21adc7c70ee90d16304857282b717342a9400585b219c2000c839000a00043fe815b050615f4012801f092a132426584c510322054412881d068a0d6a0adc29f0ce10016002883881e31ba43da856a800b00043fe8005100a0d7440e80f1004a007c338857d0ce61254265815b102a20941a2c7850f121b8437187730f5e0d141ee40f18046008416882dd05be20244088801048a098c3a187490dc21b94396878b01e219bc0adc4950992056a1aec0010ffa131433980010ffa131400288050046008416882dd05be20244088801048a098c3a186e10e5a19bc078c023003e15f407843458392158219bc7db0f250bae4fa847a85771fb43c74005857600043fe82d901920cdc33888250ce613242658819102a0d6c3c287890dc21b8c175800510110cde00087fd092a0ba616c867281e303c40e842bb903a00043fe821785b207662628672839315f42d485b5105a0ba441440f38dfa1f0c3b040db831a16e42aa404d8766159a000c001107214bc000855e80970c2c13740058e5e1dd410b400181e6034c40480db0192000414f84a71022001440282b310020094011867105761abc2be85bd0ee620b441486e10a6a293a002c0c901e6034c4048001053e036c253881101da2094199833f10820cf419d87f90d5620f418a81d904e204ac0b14001803e008406d80c901e6) (ReplayFast.packedGroup 6 0x3a2594c53904921e72593c2c505292c9617f84e504c228cc23043ab88aa0eac23f4b23836a0b3c0f44b218146092c1304b1f8022004c01a4b1d8c0215d252ac23d03212246247843104f91ff61cf88908043022404183dd112d007e22684d48003008400f800114aa2bdc3fe4b1b81f62c6638a8798962f118c58aca5b0f4d1b5615886d496270f841bf83a2962328cc2314b0f93fa1bd22e8c18303a10bf62f2802b005a1562132c24705fa099229fc3930ba228da003c0070a7d2c362b3864508f52c2e0d28a849097132c4254b098aaa15642dd83a0960f0acc36a4b05889611ea427c4cb109d1fc606f84c50fe12bd62638af4960717742a944e189c2044426a4b0180760f620dbc1b7052908362d2820c82f705ec13146f9848e0bf437c43af88760ebc1ed4ab18bae20fa53dc24d15612226444800f002600443e7441f89d629ea1bec41f06fa262a10ac5350b0a152a0f8c21503e12bfe00887c295fb00443ed40938126115c23e4afb8b6a1d7a57cc0df02112bde3a4871301f12bd61ce846c84cb02bc132445188a2029c2304af3815603f2578c5ab04192bbe29c85370da52b862828ace8a5b1d243898a5b0e8e0d6c4fe80ad095a00ec1c88ae10a6614b41ee4aed88962682575c967064624e2574c78b0ead2b9e37f87a90a912b962628a9c8987037c261451195c606ec24985111599130e26183bf091d2b8e0dd83c515992b861c8859708be19145074211842208640e647f3911a22043f988a095bf26640ec88de95bb130454a4adb85ba0b2c4654ad9898a1ffa56bc81f0ffe076616e81d895ab20ac2f288329543233c2628aa095a7132c54a4ad18b6a19c2567c44b08f92b36009800f006d2b2e2ee8ac6959300ec1ee4ac78b42155251bc1830a991f06300857282ff091c0bf445d84c6191422e854a8dc702b451b85da889f113c22886ce8bb712b4371404f8bb6013c3e04ac5915e21ac3834ac383061fae3d582ad0a961fac1314ac1897e2afe06f848c957b11643ce4abb8346067c4c54ab98aae154c10381908b7f16fc22342fb81be0a5a0bfc2fb02fe097a55bcab7130212644b74ab7892e127c4b44ab58b6a1552559c2dd0ced2ac61988288955f10cc1e34aad8eee24d2555c67b12e92aa62d18572954f17ac2a94aa587360e12551c67b13a52a8633982cb05a2233a54fc4c9153b0b443394a9b822627b254cc4c915212a5e33d89d6952b16bc33748a59366265427f89a48ed72294009800f00221d8a1cac395000e1daa549c2470f392a4616e8672951f1a044ea4a8d85a219c2545c679133d2a2648884ff121d213617b884c950f2a1c54489a30a16264a544c5010a0a2642543c9bf134213fc4d84a85849a0a1a541c5170a32004a4f8c0bf062609c243ec0d3090121e60a18162845308a41168176837306e42bd46fd886210bc1c244fb80b6015c27d86fc90eb00e401a848e90e712943bb4871936e137c4d44325864a0cc4491486190c22742436c44100760f6a391c9c71206273c49c85350cba1c8a28fc02b005209ca28dc51f00fa146a434c14d01d10fa63c9828a872f0e5c1f4404181160102432c86511d20aa4463486585720a9c46548618b9e270a42ec471026611b242dc0e3052d12863ef84a11045215e00a8856908f00e401b857a88f311e4145417382e6211a42cc1831429215e05d885384e609c4102819290a30e8c236484f8b5e19d2426c247055e060c12f484b8b7619d2423c1ff032120fe0c08a0c8f1f16143c7477b89321dea00dc8370035208e40f884e900f206c42648039026212a3f6c80b108d1f9e41f87ec8fbf209c3f347db90761f7a3eac8430fb51f4e41987d48fa3205c3e947cf900e1f423e6c7ff0f9d1f2e41787cc8f9320ac3e547c390061f223d2c80f0f851d8e41187a481031fec3b14033804e00ca017c7f5005d01060138040807b009c01e403f804e00fa009c013010100460088080801f003c040401b90e6006a427c85d0035213642d801a9097215c00d484790a2006a3f6c87900351f9e432801a8fbf21d400d47db90fa006a3eac87100351f4e42c801a8fa3213c00d47cf9096006a3e6c86d00351f2e434801a8f93213400d47c390a6006a3d2c86100351d8e423801a80ef01dc00d407580ea006a01cc039003500de01b801a806700cc00d402f805e006a03cc079003500d601a801a809f1d8c02740078ec6001a36fc7c30dbd1b6e3e186da8daf1f5436b47218faa1c8239ac7df0e691c063ed87008f3b1f9c3e540998fce02623cdc7e70f391d663f387588dff1fb437f47698fda1e6a38ac7690e291bc63d286f08f3f1e943cf47978f4a1e5a325c7d30c951e9e3e8864a8e031f3432546ff8f92192a37ac7cf0c9514fe3d3853e81331bfc04c46f18e020262027c6f5009d1bbe377804e8dbf1bc402740078dbe001a36dc6db000d1b5e36b800681ab197406a40f38bee03ca3d1c65f13e11b462cb87a28c4f160c31345898b121b42530c65f14c10f3626383cc866b0b7c19a4a6d8afe29b21a3c039068d1f962c287e48473021c11c4237810e08da0c3c023030d06be01881ae872b00941ca44438112110a058c02101612a0616a804a8823024420847f3898a1fca13ec03904f9166e016859a896f1b1c25b43c780720f1a1e5c03907950f2601c83c8874b00b41d240418066)))) (q (q (ReplayFast.packedGroup 6 0x9e016882b0722015c22584ef003a0034005800900521f3c01387ff151a15f44138b23106e1f842d487a90f621f2c15d8563076617a429383d4804f002c004800d00521f3c016882b0722015c22584ef015a118c01387c3056628fa013c78913fa1e0c508801d005a20ac1c88057001a002c0048027059e1f2c33885350766196c2c185c30a8e159c30f801a80b3003400580090fce01643fa8812819702b451f40598012002c00687e716d6209c00e833f0012002c00687e700ae11d427786bd0d8220ec41b82cb02be0a5414b86830ebe13ec2e085a90ba605bc40d4057803a016402b800d00160024411882701961f9c35e86c50d5620ec401884305960cfc28f82fd15f2058c1b88685063d032e41380cb10261d7635c875c81970024006800b104e032c3ed853f8d621d72065c00b001200345b187cf10462cac41b84ef003a032c165881b14821d7c56b815f102e14fc15987c29657209c591c00d0016002436086b50eba1f9a57cc01d067a039414b4a4b8b8619da277c01d001a002c004849509de1ffc52587db1646208c57c82c916b52c8e006800b0012292c3ed84750941292e27787ff092a2a7400e44ef949613bc40d4a4b892a292a51fc597072228fc10d4b018b0a0ecc1c88b008ff700ec3fd430581ca0a72133c3050152099a56cc21f06e920ce22988328ba7007402c800b001203a4149807b027e07041ba85a90485162600e8009052a0a6419e80e887df00340058009004e057c3e583ef003514fe413802d1056002c004800d0a3e1f3c2be83910b121f0c56c853f0f62296c591845e8a7f00b441583910afa003400580090fc2086c51b801b015e029c2e9853e8b1300b4415882700160024006802702be1f2c00d8441165616243f3867b0fa52cae016882b0722002c004800d0a3e1f3c3d88a5b0ac60f541d9882305fa1f340568465164713742758b3c8437060c10d8647141d2b66016882b0b2e002c004800d0a3e1f3c324844b0a5a2b644114b11827e0dd2570c38b0a6e152a419c50b08f9207e0ac80f68ff70eb41ec455b88a613fc23e43ef805a20ac2bf80cb103e196c29a844300160024006801d104e156c263881707662d4c3f380cf0ec6114c27f83ef08f617dc3ca88430f722caa2adca530039110e54f801c82df1f2c0b7881685fb00742628af882df00b441585830a6a007414b82950192037c0cd881f08960ecc59c402b8cae2b82013c01d004e00ac2d88b22805b00340058009005a1f6c17e87e70d7605bc41b402d85fa00340058009005a2d5400d402d803a00b4006800b001200ac57d855b102617ac3fd422b84560702014c01d005200ac162827282df2c44419416982de05a412f42fd85fa20ca20ec41d08852c46016802b16ad203e4078826961312743bb4ad58b6a19ba417c44d09ca1182407c6e116a1202e09f80ea8f1716c433a401d803a204c004800b001a1e2c3fdc7e70feb1b14413478b8eba209c00e8b428ebb19e442146e5815a12743c586e48dd3113424e86e50a161ba200ec01d0012002c0068b6d0cfe1f9a307c1830c1e098a296c0ad0a5913be256882686fb06941d98a74860f170433b421b8306165c588415f8b862d6204ac0950229033e016802909de11ca02dc3070dbe1d7200ec6e1003a210c004800b001a2d7200ec009001600345b687e7101e1b84421880b16c61f3c4138b7100b60a9459f8823003a201c065c4bd1495007615285010662093432c87fb0fea007426e844d0bb61b8c3c181a913d61da437f869d0512134c0b6821b019e032c1be405b8dc2210c004800b001a2db43f3882716e2140402d802b0ffe2b5c16e815f0996132440b881b09ba19c456a882f161220aa5b8c009001600345b68b3d967a1f9a5b7c5350e152b56282882f15a92cfe4078331049a141459f415f8052009c00482dd03b20434084815f01d52db63708b6b90861aac4134b698eaa0a2a59fc4a3167d2d962268b6481af035c23e4b678d8e006a5b2c0ad16492d8e014802b062a09d25b0c329050d2d7e3b7879d0a86117a5aec7db0d62209a5acc02700562d625adc8130d96209a5acc23f03d92d5e2ee855896ab1f9c5a9c6c1104d2d362bb860b037d207629a81a50cba2a143a787510f5606cc1ad87b90a8e074c1ee85690b9a08c421c881c8a7f060c3fd87f5003a14fc5a68a0e8a5b060c296826296a31ae44214b118722283c131864516211f86006800b001216a42e187cb0fc21f0a56ccad90ce52d3e16f867295f300a40138af8969b14dc29c89ec95ef2bdc13147658896127405687650eed1e8e24e87a29697197c4fd482f801a002c004877b105e16a45a04b498ad6034455d4b478b9e006a5a2c49708961ddc4fa85da96871ae44094b418d6a006a59fc00d0016002432f80d305121d4c3cb877708a62cf633e87628dc31a0441945e98cb61b822f3c5e90bce018a59dc0bd04e12ce632d847f07db0fb42b54359834a034c32d83b30b2200ec53087950f3206cc38a875503a603ec1ac828c863b0c6c18e8062966f1d543254b35889a13742ed4b33893a1b92598c471131d03ce122857f0a6a1f943c781a50f520c0c50889eb0ad20a2c143813b01e52cbe36189668f5b1eb42f18549165b191c12f4b0f8722113458785468fbf22a4008800f0fbd2cae23a865b0ad6066c14a8299069a) (q (ReplayFast.packedGroup 6 0x206e35a89bc902f127c2f4451f8a3e277a409c2db0ce510b60d285910ad50ffe16d8a4a870710b41c183fe8b6716cc516480f81c60a7239ac01701d1135e2d0857482731cd4375409589ae134c09c809490071aac48f48018f3a1fbc34e47ff8f561dbc2a3869108bd1ff622584990c4d1fe6483824d12091fd64a3818311d51fce15082af11d11fb6028800f08351f863ae89b4883f107c4c084e513451f7627f870a8fb702b4158881e81ab112c24b870b0c960edc1da875501a91f6602880110026003c3f347d78d8a25423e7c6c113951f360a58a048f97060c37147c7845a0d223e1c6c512450d2602883488ebb1b144ae40cf8b9e033a014c2b300510d6625283588e0b11343e1452d848a1d7227cc2a50e0913d627a805f09f1086e2cb821a8053165c2964023804600a21acc2a706b11f0e1238b24806300c455d4785893a2c023b2c24716c91d7615287648e6720b4562447d8cae11f2392c65916c11c1632f8a1e8bdb17b43fe43af893e0eba301c65f10f9177e2c28ab08abf195c419454d80a2004400780130f9513be0288011001e004c401427b80a2003c009801104f509e60288278869300441a4402b931a278c015899e89b31c543c6436d85a2212a048c4eb0dc5023e1988a84811b13ac52f406f802a062c0c0405186da023402888ad0122023c50c806e811b22a445e808d0c06230223cc03b057207521e6c005099901be45c87c700de23121b6c8b500a222b42f2836c8773037c161829883fb00ec0fe87b4870306042ca801504550db604688c086bb16d45244353815a0a94130411b865213ba046c8a90236023218fc4790eed06b60cd81ac8237046c4f441e396d21ef208dc051142d023635e88bc811700540b8818080e70b143384071848a0a2a028c051118a1a0445a406f91521b0433c88c080ab181c1ae405180a220d2029c28b14720742028c8a900a21a6c45a855f0122023c2d486010c7501461a98899011622744248705112a1504454808f011a01c4037805300a201cc02a88b10a6a0f344508505093e0ecc2a684c9116a220408d8015002e0e8c23980bb1112065c344867b03c60c7c1dc411b823622a44f28724823713241e6806f01d222c432a88a11152141444c849f0766220434d80730a462124047808d00e2014c02880551112030423983a300320e040cb81e3059609fc1ba811b06da136438584530ed5078e4588071111a070c53a81e30f0915361a985410e0a2254045889d1092014402a854d08de2a6429280c08a9b005c42843cd9092014402a8a3b097a11b40ec85250746005c06043538116227434d88a906a6157c52083cc86a7022c44e830d898e2a52045c08b11621f64186408b81160c3634d854c811701cc038806f0e0a22543fc88c113ca222439985df0a6a195434d808f011a022c1ba837706da0bd418683530ce209dc240857d0b82221444c81830da2283c15987a90fe6112c37f408b853e0b2c16d888d110a022c1228585140219aa2efc8a90bbe1c9635588c08e0b1ae445446e18e4a06ba335c5350ad100ae24b802a8c3f05c40c945df8bee177c45c45fd8cb2141425189fb0f2621f22f3c4530a1617a22f0c71501f1143e2d1867088fb0344287847c8ba70b1c535415b870e056a2cac273013606020efc29d03be0a5a2c4c19f0dad033e32e80ce8acf0a8c3c7454d8abe22a2045c08f0116066c0d2888505b6170c0f5436d848a091c400888c843b0ea43e0417b849205ea092c339057e01742a6812502560bcc1b68689043a1c14137454d857e09c2240c5c3042511e632f864908f108ae14c822b052d0826139826f0262082220ac27304de15542ab8131082a0826104806288f7284415d854d08f612042fe864508aa115c5a4454d94220aec586446d897a11b213ac69908e6154413a415d8a9a0dc40ae80628a9b08f41b7453f911a004400780130fd9147e28889650d66278a288c6a70d7e259a012c02500461532281c545165913ee44080110026003c3e644f3848a197c5b744ef848a0a841434443829603a218ec1310181079e4cb89410cba2c2a0f1c08f0116079c33681e28013002418e441b80122c7a1f7c0090bcd0f560048ae28693002456642fd8012144203bc00900ed01d60048074806b002401a4079801201e201bc009006d0a6e00488748073002401c427b8012211a108c00909e507de004827a835700242f04181801229620b7c0090835057e00481aa81e7002450440638012018a067c2a301e50166138827505ae064a02bc5350052009c0168056804f283441f802680af2aec28181cd03ee27ba016c1a3042215a2014c181004f05f44f6401d801200dc01a8245048e1fb41a487a4801b0b1c14d400b81a603da004c00b00120034370884316ba1b844218027003a00340058009101e200c3af85c11682209a013c059004e204c3ae8826804f0024006800b00b2009c40380cf0ec6205c02b84ef005a20ac00e8b630f9e00a414f82cb05920b1c3ed87cd0f8619442ca866b030600ec3ee87d703660aec0e8819b104e015c32884ef003a1ac42ad884301920cfc14e4029801200340058027100e057c221802882bf002c004800d004e201c014805708ea13bc00e800b07de19c42c488270ba62c8c14b88370b5208aa013c817001a002c004802700531f6c413853f00b1) (ReplayFast.packedGroup 6 0x6f414b827f028e09e417e88ad07aa10d408f805d0252049c09189bf06ee1af444e89e30d32037631785728167193c326865101ba26844e7820901660f1445a848903c902ce32680dd0ca226840bb84b901661f5407181e481670374326864f139e05dc25c82c1041202cc2cf814d096e1fb421784350dfa15ec2b982910b921b6442948438d7a278a36cc9bf0d961af44b389e30db204ac0b145c9954a153c2ca44b7939e06f425b459f8c9a03740f284b98c9a02cc06e8651134208240a784b904f20a4c32789cf036a0a3c0bb826b091e15cc32689bf0c9e273c330859f0d8e27722cfc5a10b56133c42b88530faa11ac37e44b98c9a0374104817704d6193c2bd89ce84d7053c21a822f0453003c00987d482ef0824326864f01ba273c32889a1037605dc42182c10912089e462857a82ef193432780dd139e06ec1048651134202cc47286611206167c4f2897b097200ec11483a9078a120c244829d0532053c008822702ee05e40c5826b138e17243d8856307b20e1c1c88b308b9318fc2a58a0f070e2cc2114c1bb0e9a15ec21a88c514c605343f6852d0452062c2e449e58c9a037432889a10c9e273c0dd8209077e15ec4628a63029a184a462c435029e08bc008459f8afa167c3a683bf12f5055e0ab8af2884b038c24942098c9a037432889a10c9e273c1048661118a124c0a586150849231606e864d0ca2268432789cf04120f1445ac9bf0d96259c423c33d04f20afc19d87cd8fda0a62388c1bb0fa91856149852d0af512de309857a8413193406e864f139e19444d084b70411184e4eb86150c261fb225bc8470cc212dc24984250a5b182430587ec896f0f142b8829d052a1fb415f860b12ce1b244ee42098c9a037405986511342193c4e78209052a0afc274420991ca211c45681bd0fda0f540dd80e30faa14b4148819b0582240c15e8661041210964ee84b7137d082624584950ae615f4064890311ca2bc42d0897b10a600ec05087cd01f2109438881b303a607441188179041218e2423c0e503cb079427442038c7618cc101824081bb037442380e5050a22d445ec68112bd22d645a88bc8e431c8437748c18a3203942b88492917b1b2435f88b98cf2276a45ac0dd108e14641a6864f0cf21afc3528607139918de0fb863691631a044db48758d0226a2423c651151603741a686510c9e265c35f895503ca05341d386bb13350e9e30386a485830b0453541d787860f140078038820f06ec008861714e503761d382850c9e0374083834b074e0a1432881d69047004c00780111045210e16081ee83af21d40eb88a90a2e211c3ef86cb09dd075e42186170c0e075c3ef800f00222d9a454c493078a09ea083c3a70c9e194414e88a9037a0d2430b86a50a2e041a456c1bd07aa124a1d3c64f074e22a64da86bd0cf22732296c3f7086e103c1c2441d8266030a20dc3d9083a0f721d3c3a70772106c2bd83c509121fb41a586a488370ee41d380e3052606f420d84058a2e1a921dec181018601740c942438402090a0b0c427078d02ce059816101be0e9a1dcc6170c321fb2083c9930d7a2a2a059c161020e0b0c14c81bd052e0d3405981bb006e09e41e081d7074f194444241d7908e124a083c64f0ca2265c0b082c305f60cfc06ec95d0d9626d2059c1610a5a0b0c00a80dd01660a6414b834d074e08ac04f810703ae09ca1d3c1610a5a0b0c06e8299052e0d3413c81b50166027c08383a7077a01021d3c0b301ba027c1618299052e0d3413c8617036a005408380410ae616944294107820e048c341811e82c314b4161864f0c9a19444d089cf129e0bec1dc80df037a06d40dd801f006e02cc261809f0082051c08382fd06a2058408f401f8c9a193c4e781b5120606f432889a101be21ec46186410c7e0de41e183d70986123c249898f12f6125427e814f0b3e26fc13c82fd086a1bf44d88573070e137422f87830f121da44fe801f09c21b1c08989dd0b42271c1d3854b080a008a296c2c30c9a194434289a105f60ce4274c9670d9626fa02dcb4501a61ed429684eb09da13a43ed818500b5228622586570e15227610f824291330b2413f431386260c440314895897a122a446c4c7143922163408998910316bc33841a1909a14d40d0487d8aea2abc2bb487592aa1b2c4c948518cf62662424c339052905761d9870a80a301440ae420980a2082220ac0510829002602880088837014420d43ef80a20fba1eac05107a90bf602882fc80230144008400f80a2003a009c0510025211e0288a828423014410841f780a207da1a3c051068d06ae02881aa82df01440b7415f80a2057a079c05101e500f6028803c807f014401f484380a22812031c05100c520fe1de8578907701441a4800f0026004401c8578906f181c02a8573077a09e241ac45309fe17a225fc4bf08e120ce0968b3a905719e433e89b0835f193c32981ae8f9b026c074803509160e1423583a700be030a3d9c05100262bf23adc92d034a26d221dc05100262bfa1abc051053215dc3e6857483eb07d435d86bd137107d64dd86c113b104ee04d80e68007000c10a4121876210ec1ed402d8546069432e85850a6a060c2a587a90f6628444f580f50e9619ac2b58287051600b40e6825f04c6108409d81f506ae0484036875a904f08b40df481f802a2894162809b10a5))) (q (ReplayFast.packedGroup 6 0x6e648c818311f905de0bb81b91341047e08f851e83eb277c4de86cb12c907be0fa81ef13be1ac44de41f5937e210c4f041ef8d4e1aac4dd41e5848218e2016c9c510ee22fc4e68901126e2474122802c837b278c4cf8505137906ee4ee899b0a0a26e20dcc65514c906be51a89c2831306244ee86ab1371062635486c1137d05ee4ee86ad12c102364d089bf011a263a0bbc65b14c9059e4ce85051375057e36186c112b105460a8815f11a6128c4c0415f892e127446c4151932625f425688d48293052432f865d132d0526494865b1261051e0fa89db13be1b1c4de413d8b521122098c183055e0742094c0110451049e19d837482471e443a7831e823f14444b186ad13c1044612a86fe820f038424940f7817a12fa06ec11115350036329800d0c9a24e4340800d01b9012628c804881bb194c49940998c821dd2024c517069100360248651110a0032024c0dd001a007e00f809906960d3435088a9020e0a4c02440998d4a026414e88c11159007e28c85170d461a7c13d81bd053a007c24481b881bb193c4da80dd0d7a273206ec67900190306238885d01810126024801f06961a840eb857a818f185c41f40b9815a24ec382896481670f0c01c409981ca0ee200fc049053a203c1dc801f006901261a68304807b1f044eb401f878615ea006c64d01ba193407b864d007a263c00f80a10cce1994059891f0c9e273c32889a10c86190400684db0266118406280c70f1a005c07184c30e96098c0bc8049138e060c48182cd03dd01262d08a06801b193401e898f003e028433386650cc602cc48f864f139e19444d086430c820034481811f0d320bd40988261018a031c3a38749002a130c4fe8a5b12f6086c23189c7070e168455c400d8c9a00f4327800d139d00f632684e9003e028433386630166193448f864f139e19444d089bf0d8e1af44ee89e3007a240c04c82c9009202e408f8699063a0d94407411f8c8618fc2e685eb0c1e271a05cc13308d2030400a80e3101e123c19e833b03ad012604c82c911ca00f4481867d0cf6028448f819b0376047c148876d12f600ec02480b902de048c34c84690422123411e887906e5048e32182f502be09842f68747138e06cc2e8404991ca1db44bd803b123e03043ea805f0786012424983850dfa100204cc03d1206028448f8099023e0bec42d831d018204ac1b8411f837a066c3218293067a1db41a483d512f60d141eb85a111ca271c01d818307e5026614c829501ca0cec30a83c50fd900f60da82c70079007e326864f139e007c04c890281ef278c35e89be813313a416381b5137e1b1c4ee803d8b5a0d5c2e9400d8ca22684006803d0faa038c0f782c709d100f6326898f0c9e273c0da8651134216cc01e89c70b4e0624503403d8c9a193c4e78651134206d42d9897b0cce1994059891f0c8619041c880990192037c07288e5015a118c3c687150e9603dc130835f12ce174c19d87ed078a00f42bd40998c9a193c4e786670cca02cc48f86430c8207bc53182cd058e23944b380ad0d92118c4ee878d0b5a1d2c3a6823504c20d1c17b894e801b193432789cf036a19444d08019078615ec2bb85ad13ba1b244b3803d092609ac006403d81ca184a00fc6670cca198c059864d123e193c4e786511342071400f80c901be039407188e5007a047c0cd8293052206f40dd834907aa1f5409189c7024e263c05680990c820e1c1cc846312f61e3401d85e081330714326887b118602cc48f864f139e210455c83850b4a16841fd897b13ba26c435d809913c619fc4a7412787362ae42d080dd81ba2772091c63f0306048c3d5854b070e0e141fe89d682471c3c39681d1039a00ec118897b0246263c05680f702a20d841ba896682471d8425d8429072d047e32686511342007c06f88e501c6193c4e780e50192199c332866310f602cc48f88410c82047c4ee852d0af615d457883a9078a0f0c24385a112f61fb43ea89c70076082c0b381830196263c09180a3024e1cb43b981d107b206bc1c58708824f190c31f87ea8247190c57b411f8c9a037636389be813302b433386650c86190401d80f90e1e1dbc156846108c61be40bf817b09c60e2437586cf0226026200fc64d09d2193432789cf0ca2268400f81bb14c60cf419d8011078a089c249401f8c9a037400f88e50cce02cc48f864f139e19444d086430c821f541e18493091e047c14e819b037a26fc36389dd02461db42d5898f068a004c28a89b109ba1b8c0bc81830dee271a091c64d137e1af44f186511342193c4e783c311ca199c331866112f6133c01d867b0cfa012437e838508e6103420040498c7e0e1c1cd8048823f194432689a10c9e273c1e188e50cce198c059891f0cc218fc19e833b04d6004c2b9857b0dfa10bc0cd838707ce133c4bd8aa5007601264e381830092074200fc64d0c9e273c27488990592253c14b8299003e1c4206ec1c50c9a193c4e786511342027c06e84e90592048c14c40dd802a193432789cf0ca2268427480dd101e051c19d81d7084a09ac2bd40dd8c9a19444d0864f139e07142748123051e0374249848d115a0efc2b8856f023219844df84cf0d8e1af44ee89e302de18d411e836b04221a6206ec1bd02920bf400783d5137e04f421a86c70d7a27744f180dd0cfe047a06ec129024e1a6406e83728247) (q (ReplayFast.packedGroup 6 0x2a6e34785b2951b16d45814a8b91e20abc49385ed048a1c923edc4970fb62c645674a838d721992227c44f131d0fa606983e894f70b5c2fc4a7391b624bc381c7770f260c8a058c70301611cee126873b0eed29be2e2866e8dab259c36a88e494cb14b44ea463b8c761046208863494bf0b7426583068fa3003c00980110fa1084e2e2821294b319f42d94a5792f61ae44b74a1f943e2682525c8d9142f1ae44724a0d8b86283241bc5c11459207646c86c5119d1f4e22a83b50e1513b63628954815f02bc276846080b7125c02d40258b0a0092187c44b0fa5038e00a80e2834719540d14125861e04922c4c5970b11015e2c2805680b70a9402d40d58cbe035223dc5831039009e32d847a804b009401347d389521f4a0fec2b303f9000e2c280028c27021c30947a388961e8a3fdc5910ff51b2600986c88f5f19743d741a38b0a068a065c4b10195013632d804c885b197421647db895a1f6a41ac5ab106d169624c85a48a23197428844e9893e20d2192c65914f50b86170832488ef0d5450b422f857e11da09ac431045d045e09a8116846b19e427441bb82a208d44cd88e103762ab2177c2ef126128fe080822a8ceb131433a48c19182271a51cc93b0d72253a516c4cb0cdd289e31e842b088d287e4aa86b91325286648989090d72247a3efc6c5137d10563ef8986831b063416b8414942f0a8415488c8941b0b7c3384a098ebe24da191c24d05520c8a065c2b301950a8615082a5119d28160bc8a0e94031b144af49ff92be1b144db46b3937a1acc4df4205840a018a4fdc64913fe09c24f7c53513db0e444424705927224944948705125d27a617f810a93cb19c416e89df899a19ba4b1c59111f12316355898e87bb0d6c1ee47d38766110451346cb91fe252c48d89610d960abc12387d281c7038c11548c1923e25ec481802911c922d645089ce915f1ae44ae48ad89962a72450c95d11331ae44da4885962a117a43cc94510871ae449d483f938e206e4ad86b91365203e4c789810d72254a405c6b51369200e33e87208f9f1f3c4da47f985460acc46547df8dca237a3eac6c113251f4e4cd89890dca23823d9c07b067a1dd60e08b268a5b14b44e8434780220d1a246c48d10a51db61c8897a8ec3260436089888d7f003c35f475b82f20284139474d8d5626d2390c6870e4116261d9865500760acc23d87a90e561d043b887e503a205fc37c83db081216221fdc0bd05b213241fd473b8f2e1e9a39bc3910e21043e1c8827104de02840bc810e8e432754384c20b0e111c4601d833105562072384c68313ad1c16282877a8dfb005c0734425884a24fa37bc0d305560a2a36cc9eb1392257c499851111f90d3e03e834e86470c8c5a546cf922a14d448b46cb92c20bdc48d461b80fa01ec30d46c9801e00445a387c88acf093417f85668d8f22bc32988968d7f004400987c88d6f25c44e089830b4a2652359c6a91371199e095812d04e1113e53789888223113c08886ce862f17cc18b86988ccb004c3ef445d8f560ab422e879c8cc7251412389128ca70224041889f07660f6a21dc00f0875068e0d185ff0cd519461c985d50a8d193e06482988c9b028c01842ed85fe091c176463992f20ecc4cf4445888a18e230ac00f0f65184e036873b0471183e16a8852864b0c9425d435985e20d622f6c8f1034a249a2f0c9d30ba71af44db4491807200d424845d18cfa0b220dcc9c3037228a22e4c93d11de25cc492851112a116ce1c585ad93c626fc362896689d313a44f089630d7226ea274c4e90d661ac44ac45a7921a060c47845a5889617a2214c2410851147e48d89b91336262428f8935168a23822cfc9b70d6a2742214c429086a18e22c4c5890ddd0d664e7890312f6268449c896706b223921f9c3f31201147e28f8988897312e4494456f938223ec4ae884d122d14b636089b687eb0fd4426431f956e25ac18f897c8a3f276c27589b88a2b1dbc3b34511834a295a267c9b709871ae44af44bf88620f2204ec09d006912ee575894e82cf059c4f042f195da263a177c9970eee23720f8c2f103e20bba25cc9250bd224c225bc98512fa260440b8968830f1c840c3448d813600d2224c93b06522482217ca3d0ff11096198892688032534198893687f7043442b880b02110fce0c1891c87cf00540c943e18b6a17041d141f583ea0f844b186c513750f8635e86bf12b10f5e35e87d887ab0ee41ea89b90d6e25621eac6b50d7225821dcc9bf13ba1b344b343a58b6a0b221ccc98d0896267a1cbc94101a623321c5c2cd071326f417ec6b912c90b3635686ab12b10a4e0af82cc851f004c00882fc816f02dc4c741e79252079c479417b852605ec1478b2e816f25ec24c89a0813f02dc04f43738b2a0a621b2c9e30caa27321a7c07f069d0d861bf83c682bf057c1afc9610d8a26e21a3c00f00350c7e2548992863b0ecc45042fd801e1f4a166c9db12ca1b344de42c98312278c40d89da8583190c32a898511f627044b98917136a00a446e429d87c20dfc1d2429393c6276c35b8964852309ac49c865d139d08be24183c6844308841178638851f1aa40bd427b90c22752135c6550cb224c2130c1771342273c39b897a84ab1aac4d9410b9006244a062c109021604ac06242359312112c4cd42298eb623da113c9d704171aac4db42098a96) (ReplayFast.packedGroup 6 0x2fc08cc5a900e5026e429809b077902fe52784db0b52292422480bf02321a0c38f866f111a0a7c16c82e7092a09a418d8959125a23644d1896f1326114c20787990eaa0c8c3428944881f29841d4813c86371a0c26f86c512ad09a64718901137a259449b89af12f2267c0ac8b7f0076034c58d411989b6112408c80bf806e16a4524871f1442131c02c831b04d21a5c0048af9081e11ca02cc6990be605bc2f880bf08e6016400c83a2889726c435c89568893112422581190cfa19ec4c384dd1351112e341867916dd11262248683007a2dba224c119007b19ec4db4005800a046451084c1092a00dc33e85a915c611d45248449007a23dc46c89811366268c2cc8507089a00ec2cb82e10f120d6c4db821d07b11126467895b11da254c2248956807b285c40786b9120626c42b0897b0eda113401d845f0f120d6c1ec83a90079112622684490f82257a224c3a9077e254401d859707221df21efc7c113a90b864c085070e2e117a002c5a91492001433f85b2800b16a452482e1000a213c0a881190cfa1c7c543829f05e20eec4c983c192b224b4381894487770bc40fb8a3902a20eec491896712aa257c12687c1075217f21ddca87143e0e5e38186b912710bc647288d90d72233a08cc5a902310b8652c809e85a7264c2258980800b16a400285a913bd08361788683013f027c419897c83ef12ec1708448831b2a141cb828c831725e41c889c4820f030c0998698806f041c4f386070b5200dc0c58ac70bd6046652485b2820f16a401b818b0aae06342dc8019149219bc1ef8a0705ce05841e386090405027e41985ee806f00dc2d48a4900e60b4c04f837f07760f042a985eb0b7e038410186070b6501561708a84806f16a40c6803700e619bc04f8107098e0f7c5538054820f05841e380e1037e2cba02ac5a9031a01cc04f866f000a00dc52484cd07c603840df80550b6503865a18564813f2d344f340378b5200dc1a28119013e2cc400787c7077e2d0c31d409f8b520d140c680f3149201ec0708241020e027c10685bf0c6d04662d480370aea15dc30581d701c2027c0fb8b88813f046404f4b898b520efc1a2818d01e629242df8af88ae3136407e410781c215c40df8107029e0cca393c5c30e4d01f6448827d00fa04ea237c48f091605342374b81970204ea5c3c92d170b1ae44914a0b897a282a448c4bd11212e0e25e8a6f05ce19cc5ab85bd0b620b5c1678a0b897e2e0c448c89114152e0e25e846f170301f40a6827d112911be09d80e708de005c27883a2897f11c4060809b002e282c25f848e96ff034c32f84a30ab502d626480b496fb13243394a0d88c602b450688e496f713a44d84b798ee22dde15d84e896eb1c0c49c4b7382e221f21d8c3ad0762262a5b8c983134a13744d94b6f883e26bc4de84dd13191c5e576896f09622362005c4f909461c5c00549f193e227445b6c681059127c633d89d086af16c41ab475b8eb6118a291c14d0a3b147434185228c7b20cc31e84609067113422589908c7b107c26e89ae84eb0d041ba405f87ca02fc02e805f0b660024108827487cb0b544f8410d817e0b6426488330219088e215855300fe088c1f286328857154c215863d07cb0f942df4b6b889a26c25b3c5b10cdd2d96158830309ca1b923b6c98f0eda271a1a3c013068d2d765ae899a96c7125454a831e93cf16842b941ff834a074a0e1c171038507ce0ff81f28a0f26044f389b281af141c06b4b61918e1c0c4744b5b849a2d6a5aec65f12692d6e32f870a96b326d44c0896f0b4a264a0dac9810eae264a063c1b5018d002e0ac82a900151f4e29d87d2955b27244cc8975155a23f21ebc3d70cc905962d88670825f0abc463412b82ca04ac097846e816b02d42384b5789922d3a557caaf09dd2d5612681e294df131c5374b538b762932436c1e307661914530458b8946162c43641e38766196c0d282ab01a6078c216483b8b5220ea535c3c716610e865038ab9032201841d04357836a0b3c1ab8a6a877b0ef44294b2b9656254a41dc6071075213e16c884e96a3199c0b24b498c2e0f042b94ab1956219c25a3c2f1167d10d64b28329126d10c621884350ae52d0e111821f0ae92d064de8497133d00de01b80390aed2cfe4c7897b123e240c47280cb138d2cf61678a6a966315dc3e38572965f15d42198576965b12645144b2b92aa248c4678b2588962c224b1c51312e2258c4e04b23840e065a58fc5c30cdd2c6600c8ab8962b09c40318b0d82560dda566c03f03d90d4e12283528f9b0b2c13c88b306921f32459c23b06762b32418cafb05911c1e418886f11661c1a414c82910ce22ac3834b0b923a24dc122891d126e238c580c2a50f6909e606f82d104f20bea57fc94512b224b428888f695e727344e2853515e52bf627786650d7204a257cc63d0c66088c1204af78c92032a579c583141d2bb65768969095a2342576c4a9096a234a575c1f70aa52b8e16c867495af253c4c789bf123e091c4604acf859e29c213cc279053100d601a803705312b361ba836f025b04b40b14ac5962a176a55dc5c114911f2e48187cb11c9016e122844b16121e443cc82ad0e2a016a55bc6ab13ad2ac616e84cc90970b744254aaf8d8a1992175c44b05d503ce02e818f01e52ab61d9842c831b16f40c64aa586da2372436c3b310d9))))) (q (q (q (ReplayFast.packedGroup 6 0x2e2e28a7b123e26fc2fc82cf05be0b6c337893911ca259c26080ad1342299c00580d303ee1f6c3458a86874325544848923168a233a1c2c9131326236459989f516110df628c801c869b255c35c89a2869309145804347860e05ea19bc9cf12ce24e44818511129d063e19b8787013e0c7c5ac863d096d01be162822b00f6052c3ba4009898a19b425e806f0b46200c07183810f6608ac03a818f0a9e121c1c28163068e0cfc0044347964e22741ba41638cce058a004c339108e0cec1fe83f704861a340048b1485f71a1c1c185ca858714ec55e407986860d0400e40778aaa154c0c7839f00c501d603a807900ee0072046c76d0119086e05684b103060a8c12287b50612086a0f5c2dd0ce9070e2e184c9090200fc0e181ea8537076449c89cf08ea239414d898f0a5e0b9c44683ff0a4a19cc2da897b1206247c25f829f138e00ec0d283870306000a14dc939049a0a444e789bf095a200c4d8844d09ba0a6c48f8a4106ba25ec4f789c6853712b41528765152e278a147c5a9050d035628589ae8073027c34d81f7147a19840a88a870072287c407828f170e0a84000829b10aa224c4ae89590a6a035214dc69b0f46292a147c69b150e027c2d4871f053e0eec17889590f4624b213ec679152d08d64a0824d125107d616182fa834308d40fa41298c0e2bc2060c3c904fa005c06040db8bd6036a089c171037d031e1a5834d018e0072040c34d003900e64ca895b14e6251a01ac39111a100ce16282708063191c124824b0dae00c437d85ff0ad100be26e844d0dc50076147800f0c2a19ec1eb401b8e5a1edc0e686250cd5004e1238453022603340518b210de21d22008c2470341003e0088013001e007400d86650d821f9c35a8679025100760088013001e020455780350a7e00bc0088013001e00cc1a480cf00721a0c41d876b0a9a197400e8a491112091414d882305ce19e440387d9089a139452087d113de0e8435f429b8072007452488890d061dac01a853f0022004c007829b0fa2223452f8665100e13ec26e84ff16890a6e01c801d1492222401a853f1076153432e8349002600440078033019e10ec1e984fb050f0b74338401d8692004c008800f0066033c21d80350a7e00e441d854d034a1974341876b0afa17042da87d10f92007441183b308461eec3cb84e90cc9007601c883b0a9a004c008800f0b6a1f2429a85c10fa215f401a853f0cba1a0c3b5802f0cf20a6c3ec8807089a13941c8888514520074126817911122a043d240398692004c008800f0066033c21d80350a7e00e444482d50e3e0a1c2e085b50fa21f241a38823042e0a6c1de43478a9a15f40d281290cb200bc0098011001e0ecc21187bb0f2e179c4018762850f0d240098011001e00cc067803914922222067c5c30db900e612b81290022004c143837d0d161dac1f584911046142c01c80cf0d7d00e641187d10022004c00788070072199426e877b068d12862d487c089230fac3e880110026003c094837d100e0a1c345876b089a10ec12b80330fda12443e480cb09f60b7426280c48923004400980ce87d70a1c094837d0d161dac0088013001e201c01a853f14be199429084fb09ba1ba441184c109210f4e0d282a3048a034c436839d8f2601c21bec665111a1f4454c84fb001e0044009829b104610ec01a853f005e00e4282837d068f0d1c2a64287806a14fc094802f0022004c00787a506620a1c14d8a99104613ec27c80d30ea61e5c2af87630cfa0e72143c0110026003c3d28039050e0d1e2d487c1051d0a1e0088013001e201c01a853f02520cc421d82a3048a095c32c854d100606943b58287089a1d3c54985350d7e0a3c2da85dd0cde155452a842a806b004c008800f068e0b2c01a439d8cca1aac3ec434795fa1a04147429b897a0a6a067c5b50741020625987e6805f0fac25080cf09f62a7c06784fb005e0d1c0078011002612541f584a10536208c1ce853f0cbe020427784ab025220ec446866f169e0ba42a687d10b6a10ec44481a507661f2421181830a6a1edc3de87ab01ea152c1e981308103033c27d802f068e003c0088013092a0fac14d882314be02043e844ab950613ba067c00f0022004c24a829b1046128c332402f805e1f4424a80130022003c14d88230103127c332402f8c3a12ac1f584a1092a004c008800f16a629bc54a87c9087615342c087d90d9216341f58495002600440078081005e149416588890a7e159c067458d8d8613ba2c0c67902521ad433244b38cf60a3a255c3eb092a19ca250c0110026003c40384a11046125c33244a187d612540098011001e19cc33284a1095a006c27d86cd05ba13ba250c3eb0cca12a452087d087d718541f587d1096619921f5c6150022004c00780390fda199425084ab145e201a1cec4950022004c0078039006615f41f5854d13e618542c0858d07390fae00783490022004c01c857d0aed0e7635f87d107d60e7440384ab0cc90b5e16b871e8b7311c42098a3a8387070c0f64411931e13ac4f143238c760c8c10140bf81c22d0c3058410800b1c7c05f82c50009050616c87f105f605045a845659552209c2bb4501927226844c788e512ce253c24e870289770b3c53f444991461a0c46144478d6a24e2207cb790b150c8e223806104810c6e5bf88da84d3278c28089ae817f) (q (ReplayFast.packedGroup 6 0x2a84476895112ba25640c1803b096a1fac38780f883cb01fc03085f1085103060608b1300fe10cc21380610be20792178c34d007216a42e0853b153e12f42c384bf070e19cc14f86790b86036c54b8a1905e217ac35c895b11da25442a4895c8bd723dc4b789b3136a15260c1803b00050d364018679069a141229dc0390b82170c02080db0a7615242e4c5bf0b8b0fec02a45bf842e01522a4c0390b8216a406d857d0b8619fc29d88030a92214433d8679097a19cc14f846f075224cc4e4897503ee1924320864508ce27e447e44678ea21ee4216872308ce26da237c48b091e11bc0a6813b08e114ee40180390b8216a42e180db153214ec2a48581121e166e16a8525062a09c402cc46900b1160654c80390b8216a406d84bd0a4a282a2a4c6490c8a114c4b688f511ae24ac0f189a68a772a6433d8803007217042d480db04ae282c29d892908a624aa29dc803007217042d485c313321904229896d11ea235c1e989a68a0b268422989b0884b10944c74443835e1e721e8c8ef11e617a447d432981b619ec4e1405581b619e441f80390b5219e402a895d139e00e42d4889880ab00e42e185a90cf20a441e88a19065223b449181a50546015433f893a865319e41e88a19088600e42e187f30b5219e414883290cfe0cda194c2450072170c19489f90a090f4633c8a19007215f42e185c1155614ec3a887b903661d3c3d5853511da248c0d2842d03060a8c1e881d08a771d3c15680390b861704555853b11d2213433f89208a7719e401c85c30afa112c267c5051205112e3a887b903661d3c3d58535034a10b40c1813107a30f4410a43c18cf606ba0aec4990a6a05721b5c91f138e253c4b389030022273a0d6c9951282243c4aa88f30022265a0b7c983127e23c44c2890d0022254a01cc67b00721dfc1b540398cfa19e43378039097a2a1c26484950ce219ec33f81ad058a0b54108899908a605bc1e088d882df114c239844b02dd11ce4a788e516ea259a225cb851086114c11182f08423112c4d141ad8cfa19e43378039097a2a1c26484950ce219fc06d84cf059609f423981ad11f2251c4ca892f11b608444d2447391ce24444878905120e2324108c453044506b633f867b0cde125401c84bd099219f433c8a870ce2133c165827d035a19142c041ad81b619bc01c84bd099219f433c8671099e0b2c13e867f098e0a7c33d8933085e06b43fa8941128a250c466853b0422079e3c88b7e835b299c2178a870662166c46a896b11e6165c01d818304221d3c0d681e684231eac156854b0a92098c1c385cd014211cc10884f1047a289a0d6c72d0fde07440d6869c8b37299c54388df092a1cec2c6c4531351133e33d836a869b287c229834c807319c433d803905ba0dae267827c807319bc24a8671053e19ec33f867d0cf2036c01c836b058a293c16a898703230014280858d128e0644497458d800a14040fb858d12f6253c472876d1272240c4e7847b807611ea2c6cb8710f206462268291035e07dc1fe824d045213740c8450192c626c44d2896d11ea235c4a1897f12561cdc4d3436b807219c433d867f0cfa19e406d85010ace0a7c26782cb085e0dac4c3858d11be270c47e89190436060c017896e8b1b26944b688f51222235c10d897e8a0319bc24a877f090210bc26785008aef2444226890c8a03247c4a781e112ce0bdc280439786622d2a01cc66f092a19c433d867f0cfa19e42608a8700720b1416a895f136e237c04f8a39072e266201cc66f09821254338829f0cf619fc33e867901b600e42c6882b123e271c4df84ef11ca240c2bb898e807319bc26084950efe120401c458d950e133c165809f0b032664499894911fa088c46f4577830600ba2b3c0db0cf22b5a2a7c8eb048e239a2a6c8cf1212032c4a9453f8bc6060c51587ad0a7723ac2cb893c8a03247c4c7876d0daa28cc5064443970e24e201cc09f150e110c01c85008a5f24c4382892c8a2323b4282c6b911ed13ee123893f01962332277c94f048e247a25bc7cb123d119e35c88ec885726fc460898e86d7241449788e9125a2b6c4928029124d08060f08987089a0d320f0cb6b131d064614881af0c961d542e48291035e203c4f689c281e71ae44db40db8b6a19bc21585b50bd6155410081790aa619f433d86790cfe036c338829f03c20644079801905960b741b5842f0d32136c233859b09822a1c04f88df130e24643718385125910ae2f585b50855110e48f88c912122444483890f120a142c381442b885619ba079c42b01e61552192c07b116509d609f8162847708ec13a41278476049a01ac03511a509b65938443144909064878a890a0a1a0c48f422381a60aac3bb87930649041e136810682df23ac47688f509fe2d820aac31502de18bc586827081e7088c100824081b7036c2f5835d0b6a19bc079842b0446090207cc2b301f603e40aa864c896718bc1bb44ab8b6a01ca1e3c5dd15690b8e274898082c30f1c0b082e2856f0adc15289e1090224e21b0cb2f0aee21f41b08b18892328a440189b109ba26fa243c9bf100626c426e8967139e26845438487138e1dec456897a890f0b443668ad113b910ee2d18ab10e710ff61268b3715090fde4d186ab13610fae38b8a4102a10f5e163827e8213132416c80bd02110eee26e89b0801717140058a4d131d) (ReplayFast.packedGroup 6 0x260c4b4897f11e2249c4be853501e70ecc21687bb0f2e0b8a02ac04f006a00e42d48985153201542df804e80ab00d401c85a9130a013c2e085c30082036c2e2404f809e00e42d4867b1391013e33d8933007219ec2e089750cf219fc01c85a901b619ec00088030b86013c02a40a18072170406d859a80ab06bc1488055014226844a78b5511c902860d281af11be0aac05083b31282030e19883fc814306bc21687b70f76110c3cb8a610469015647a88f3118e23ac48183b3094a142c5ad404f807216a406d804f0cf606bc33c82910cfe17042e1857d097a1604339846f03ee0a7c1d48467066e2bfc47e81a5150a210a027c67f006a000401c85c301b6260c478892711a624fc2f685350cba0aac1fe8679084900d60508679007216a402a8291009e116c00088030b82170c06d867f0cf610bc0d787a714b6030c0ec83eb0a0226dc26e8329006a2212061c0390b86015433c867f0cf616a406d81af08b60a4400080a1085e1e743db879110061704543831f155a12e2050c679007216a402a8291009e116c00088030b82170c06d867f05aa19ec18a8155035e1a6413884db04de1494050849508c201743c181930dfe00544a4841d049a07642974055809e116c40180390b86036c52982cb00ba049c02a8315045e09bc333810507ce030a02ac67b0cfe013c52984950cf2000440180390b8216a42e180db01e600e42d480db0cf619fc0278a53092a19e400088030b82170c23a8ae500a9049e01c85a901b619ec33f804f14a6125433c8001100617042e18127062a04cc0ec80f3950e05dc0d7845b12ea24644a4818101e62a4c26e879116b104ce401845b009e00e42e180db024e0c5433f867b0b52294c24a867900021704266847500ab116c59f82c103022dc402a897512322b7c47e8029136d015622d854f0cc6137402a41079382041c4b941278072013c165815d024e294c22d88030b8216a42e1869906e20ddc19e86310c5a00740c8813309ee10340e384cd01c6030a0e3c04f0596294c33c8803007217042d485c303b2040428d822b086e00641e54191809e0b2c01c815d0d32136c33d867f14a6125433c80010b82170c2d480db045e06440ec81770301064622d8b3f058206060d78975123225244e18391048e22120aec6970965016614b829500b221a205bc0e9045a016600a81c080ab25b427d8910806b116c1c8803512da2cd4485404f8cf200e42e0804f14ae2542027c8030422116c0278055072219fc00080390b52170c2be80db00b202dc0ae82c50b0e0e04071849502f20ef40b88a25164e03941a8867b035e043c514854b0d2e13743d8822111b223dc2b184391591057633f81f700b2116c02a8391007216a42e183eb02ba259c48189cf129e239449c886508f5057622d805907d601541c8867f007216a42e1857d02ba23b4491895d12761c44467415d809e19fc401845b00b20fac01c85c10b86036c432867b032102de02c804f00aa19fc01c85c10b52170c2be815d038e060405b41c788b600e42e084cd0b0d057622d89a11206273c47283590f0a14d4162877307021eac5024059809e015433f8001100600e42d4821702ee016405b8a870302268449c89cf129e09340ae41818d7200f205bc92312ba259c4aa893b049a14d428584990639016601c85a9009e085c02a8803150e121c01e84dd0d7201644aa405581b620fa027c45b000200e42e085c301b601540278ae5167e206c02a804f15ca000401c85a90b8602dc083c91711f6032c46e40b781b600e42e080010b86116c02a804f15ca2cfc28880db0072170400085c308b601540278ae5167e19542a68a190196004433f88cc809f116c0008803007217042d485c30afa036c079804f123e271c48189cf016e1db40c18535092103ce4d2899111ea269c4888391030608543d489a3150e0aec40b404f8cfe013a02cc77b115d013e01c85a902ee00042e1857d01b606b4285883f114212642f487950f720d6c3c887ab07660e4429a815d08460f6450781c70a9d000640180390b8216a42e1857d01b6192402c809f0cf20784083818103ca09f4000804f089a24ac0d280f303b2085c4ab8577054e112c39240f3809e113400080390b82200c02c81e50cf216a42e180db01e619fc2588500809f016433d89868003200c02c8679000219ec10040019006016404f8ae501e600e42e181070b8207942d4827d01b60604324857d0cc2294c165849501c603042bb82b30002060c178889b12fe260422c83171006016444d80390b86041c06d818103060acc2d4827d0b82079432486450afa187434787ab055a1f942a5825f04c60e3c0fd80a9009d0c5e159803b0e1e1cb43b981d10242066c32780f885e319242268029134509f64d3844d130907964b6844d12d106064d2844d1305041e47a844d11e103ce469844d11ad0176030805d09ee0c5a060c22f02aa041c0c040598072170406d853b0182294c079822f062a0162079c803018219e429d8a53097a2a1c28284950cf62a7c33f80390b8216a42e180db1332114c22a8457134a25b447a88211222235c42f88a31286269c0c18588818314ec1a684bd01b600e42e185a90b822a7c2c384bf0ce62244060848b0cf60394064829f0cf2192432288030afa1484178841903ca0e8c1bc827d143203cc4ad88111126))) (q (ReplayFast.packedGroup 6 0x200c04f831f0202093411a830b021e27ec43388ab132a27043b7804c82030c7c04f88850f4e0e443cb81f2802b1c7c5298803002a08f4139810106321a3419f8b2684e70054142868c847b28fc307422591fa0a7c13d8919056a274c38f89d5002e051413d88fd12320ad44e9829f16fa261c52f897503b206bc4b188031352027c27289c303060e44596899883e7229435b417586760cf400e414593fe275204ec217133209cc4db401791fa237c15c895f002e24cc46f88fd0566246415e89d3053e09ec3af8a530e3e15f42e08495035e0514593833303360324028861f070212f44e48999013a25d2028c06106220144092414586720cfc401868c824b0c4411e81630e5d02761d987210b1a2ce200bc8fd0556237a00ac30b024a0afc19c827f052a0054179822502ea07cc0254015802e051400a4017813a051400b414b858a0a54512814b0e690a9e0a580e8854305e43a140b3898a02ca140c4bd14a509e62648ab2846b09e44a789450d6a1aac11a427d89ba0c3a13cc681129109ce27f877a846b08d44a6426f8b7a1552136c33f058e0dba131c0c90ab5029e12580a704c508d6000894a80ef0fbc03b40f38a6a03ca119c57108c108be4de844113b500c63218030818b160c38840b381660312093c0ab024d006e2bf801a8443197c39d40f38cb603ca10cc1c50a7d08562cb844a8423116c1f541e58cb61f4a0a3c1e5028d08161268396823f0d1c08f42018cba27e208ec65d07a5035e32f80d681772d8c24d400585ae001203ac0bb00e9005e00b811c802b005408e40e7802a039a074c01501d107ee4d789bd09fe267a0fbc96b0cb625ca0f2c74505250506585898c812f1a0404b410d886a278a084caed0e2e260207bc865119e23b4155892281c710444df40df89d6176a06cc683012f17942ee82c8809b191c24c83b30cb611343c887b70b4a290c23f804d0ad6143404b828104320362062c0df05a201040718141018903ae264866e817b032403840b5817a0b64020810d016a085c1fd839f1676081413940b582120b642648809027e02d407b80ea8393091429a82a30b0a2b0a0e3c2dd099619ca0d6c24503062b9a0a7c01907861592059c2d1098a2afc21e814f10b602ca0a7c4c5087a0f1455f814f04f102ce059848914c5065e0d6819713b906b60d689cb0cb6266c00689d90cba24d426089b914a6258436288b8835b00344ec8add035a00344ec821316b906b600689d9035a131c0e341ad801a27642d78683135626240d68b5d0ebe071c26589b909ba01cc34286ca838f003454a89d8835b003456e89d8832f00344ec86550cae272c56e899a832713741c885970c4506462e182db07fe08fc26381c300fe18ea0c0c8d9054a24b20bfcb23032e018451340138026232c48282b1124505be16f878a82cb07641ea415d85be0592027c9bf131e26c4472804f1271055e47b80cb13650306471898d018225e2097c9ab12ee238448d894b09621d92093c15709ce27dc387410581b6233c09788c881b7036c15982b111d9036e48482b911cd030648e89010196271205cc953119e254425880548143235c4688b0f11b5017647189bd0bb6263202ac953119e242405c8956809f091401740398776263a01ac00107a9004e23b82a11211004633d859e800300e42d4867b1392200c027801114a600d425e8679150e00e433f867b01b62a64009849506aa00042e08aab0b5206bc48c8949138616a40bb85c10b8615f430e824702661bfc2b187970f521b1c2f483d1039223544d0818300a900d633f8013009e00445298495006a000440180390b8216a406d898312d225fc4c2890d0a6a24fc123805d15ca26044be865b07661f7202ec0350cfe24fc00980db130600e42e185a7121a16a44c288f10b8225a444d881900220d54000857d0c3a234c2b38055856600ec12385350caa2a4c37f872d0f6e1ea43a081d50346152c0bf86f904720e3c3764013809e00441658a53100600e42e180db045e028418a874300ba187c512881f02020302008c04f006a004c33c80110b0e12f440740118cf200e42d488b50cfe013c0098ae50cf200d400080390b8216a42e1857d01b6015425e84bf070e19ec4e181af0022133c47640118022060c48c40118022259c48f83f5129d00464a486550986244c008895880ab263c32a816e802719fc009867b1291004e01a80130cf2203a009c0550002200c01c85a90b86036c0828013134a23d44d389571222264432d8010802700e42d48127002505564e0865b132904c648b865b121d049e33c817680270154082804f153e09dc00080390b52170c2be80db035a049c41689c110d623ec46e895d0ade245c01d818305661d1c3a582f7048e06cc3258013026211e429c8aef04661b82093c679024d04ce12387a6824f036c01c85c30b52000402a8105035a013c54f836b024e127c25288d8824f179c3c8881b0a6a2a4c50c4105809e2a7c0008803007216a42e1857d01b60b142c38857092a19e433d826d02ee2a1c0d7819b116a2664079c3b307da17a202ac0390b822aaa027c10500aa00e42e180db0b8201042e4804e80ab041402a804f006a200c01c85c10b8615f406d898312d225fc478892712a614d4079897d0cf2085c4c7890d08962a2a082c055009e00d440180390b82170c06d81d91532) (q (ReplayFast.packedGroup 6 0x15840c1867b059205344f1803b137e127c38985630f2e0ebc39483db07b2056c2a185d7137e25ec21f89e3056600ec4d0849f1186210443d85b30a62149c34980fd01f6180c05180a901a224e437786eb0ebe1b5c03685a90492067412f8a1304c1056e4bd8903011a239401d89bf0052268424f85610ac6271c33d82c9029a0f6c3cb871313c60acc12b85310a4e16cc07d8603019224e43af82cb0b5209fc4e7823509de27a43c7414d87520ecc25089ce821f288452982bf139d023604682f700022a642d9408d8052043c53389bf12f6268424f898f05ee000407185b3011a16d421d89cf10060ecc54382c7070e2c0c4eb408d8002278c4d0897b011a26fa087c13b00522a7c17b89a112f626fc0008afb13c60236046878305760a3c03ec9cf10062dea027c04f021d00a6014807d021f07642d9407d8052013e000816480532a5c03e898f120625ec47289bf096a278c07180291272043c12b8245015a10ac0c485b5009e08d413d82ff0e92178c52d87e908ca056c34a404f93c60624472893905561a2c0278179078e275a087c029027601f44c789bf12f6239425a8903123e200c0f082c905aa25ec1ae871f138e15844e7829b0a6a08d4185810e805301f409d802910621db2014c13b059601f407189e3131e26fc4bd88e5096a240c0c48afb138e15840a68af7005105364c7891f0e3e200c4e7838103c20bca09dc2f1077101f603e8281026f0bc41ea407d897a23944bd890312720aac03e813b075207244e781a5029a217409b85b515d504de48189cf0b2200ec4df84b513ba275c220809707b615643bc8179026d072603e84bd0e71053603e839f073612f40e482f6827701f417b84bd091e22540a6813b08e20e7c37e81c987c219ba03ec4bd039201f444a848f029a04ec2dc407d839226fc03e846d09e2278c36089dd0b660c2625e8a2114a212fa03ec4bd082628ec03e8a2105ed07260e48225897a2254247814d044907260e482f793ae19ec16441c98752240c2b089c7127212f417b891f1442273c39181c90f6d0bde0008a510b650b8e49c829105c50bce0bc853514510afe49c89a1094a0afc32281e38c92078a15fc9a11272034c1d981a514c22ce43cc86470eaa0afa178c0010b650b8e12286fe819b0344066898a818f031c59e42df91ca128c23942c7960a14543c842c18aae05c455c42bf934224e453386f6857b06e411a42b18b3e0ac215cc7ab0ede1d6c2a542b193ae19e4532429d88a621ca02cca5305960cfc26086a500b20a5c03f8522829f168c0a7427b85fe0d4a139c189047b1e842d9423b817e0c8a113c68b0469086610c8a22844b04ec37e83a308e104ce29a839114ba04ca10fc7f911920aac48241b99352261c46f891911fa0acc3b241299386003c3fe405180a224cc3af87a114a612f411381018b520b2c192833f04ba0a5402c81c10d4a03a43168b10813b26844e7857d164e0ccc0cd80c91672200c2824051953e24ca007c00f13fd013654f82790b8602d200ac51706f9003e2f0809d001e012443085cd0d1e26dc35589d70d0626a43d088fd002a01341658a53064a12f44cc805102520822028ca53097a1e8412e833f0ebe0b2c3418051164e0f9402c81c100c61a9400c83190c1a18ac201846908d6105a026c09d11be26dc430800f0d56275c4468975096a1a0c4d48049035e24cc02689190a4a12f44cc845309fe0884104404d8d5601344eb409d9532003e3488049035e21844c38803135211340078a5f138625d41c889c90b0626dc25487ff0f22027427481b91332170c0f5400f91be040448c8861043e170c47e85c112ea261c34880490d1e26dc35589d7044a003c3c64225930e218410f85c112ea200c4d48691148a270a007c7550e2a170429284cd007612c42e180150afa1e0c3c4876906b6003c27e85270a520f6c07d83a90192124a007c80309ea0b542e180150afa26a422681af0b9a134c1f88685046a0894190833f06820d0c3508933001e093400b8201021e2702112c5c10a4a133416a822502c608ec1ba800f0c5a1012112c2d50a321a94315862d06de0dd4189813f082e0a74249410190c2087c2e089750b8623f44c3880313521134080421f936e1aac4eb8a491232013602682098d0a08d2024c2270ba6274c4db8685046a21842e989d30b52012448c8a49140107ce32b8a7c8203032c4e1404d8bc201260248101130d0126362895f00922a6446f404980921c244d4404981da1a3c10f801510c201242e0897511fa16a40d7857d04ae01344cc84bd097e0e1c4e1885906120822080c861009216a40d785c112ea1a3c10f8015020223f2024c6c512be1a3c10f801511fa095c14388df156e1a0c02489a9025207cc4cc897505ce12d43b28986843f218436287a112bd07ce4308a5f111a237c4c384ad0ec904a64db84df12320bfc123886113fe01344ba8a5f111a1052026c9c310b227245bb8740809321844db868f0d0626a426f891905fe091c00a85cd0b52181c31986350ae615d410f83a9084e066c00e804913321b9425184ff14ea261c499888d0ebe0c8a024c6070252012402683228203091c17f86d1138501361a183a6802f0c4c1b38444802b27542f0822513aa051400b80ed053e09ec52f871f03b225d40d78963002a24cc05a8149130e200c4d484e50e3e) (ReplayFast.packedGroup 6 0x131c25e84950a8215742d18557073621f40cd80710ea61e5c1d5800682470ab417f8049022e06c434a85cd01f616d40918670824b1f544cd4123853e28540bc8554822f1a3c139801680fb012403e81170d8222c208bc11715f627c208bc2ad06be16d4338829f142a05e41e389b7055a28540bc83c71401043e32d895c81fb19bc07e85b502bd03f602480e9002e19bc2da80fb8d0214b2074c2db14fd037612b821f11d20a94463404980921ab415682ff01ba1aac4ac80e9136603ec51580fd11ee170c2408279030103f615982a311b22a7c49640fb82f2060c07188f681d3037435686ab12b2209443180490d361d6415682ff0b6a2bec5a9827905ce24b4533896f11b2264c534833101a60a9425282ed09f2285437c8b2102d61d4c0bc87130f2e038c2af83ab11ee1b5c01d871b022e03ea06ec69b03110126401869b0d1e16cc074869b03621dbc17f868f16de0fdc34a86ab14f206244318825089a16a407e854101ba012432b87c113260efc0ec82e081d31a6c1fb80e914ee1a6c355818901fb113427289b303620bfc34a85cd055a1dbc2da85530aaa0e1c0bc845f1456125414f867681d303a43a640dd8baa175c0068759055a0bfc1238a93165214dc2a280dd03e2099409c40e98d36091c32a85350f3a0fdc2268a78801b003406fc893013b1b14453400d801a226c04a88bb055a034404e80df1429038e1ff85c305b608fc26484c71599037e0bc806900ce01940238043008a1e84441818311560f1c38340d1916e02a636088a6813b2a643d0887f0566220a04ac6bd114d00360d882ff048e027434a80a91176003435386bb089211343ce80d111560254455800d089a1e7445b884500d2019c03280470fee010c022876f0b6e168444b8733095e0b0c29e84510bb21b5c3df40d1801a0ab45af86690a05025605488bb0362027417f86950b9a0ab42aa855302f20e1c5158669012902a604e876f0152228c22688a70d82037c36289f110fe224c16e8a5f112e291456888aa8153134422480a38d56229a04ec4eb114d02563b7845f0d4e1134224408d8d0602342e840918e3201c2046c6830117005c000823c80fb2b3c00b40778d1e07ba039c6af002d01b629c82530dfd018e36f86ef0e3a1b5c1bd809480530b2433f802880bf19ec1584039870a2602014c67d0b76005c11a8029026e1d7c019809f150e054401a86b5125a23dc46c8223132500d647f88e1126a088c4cd40338b76291a014c5bb09962acc09b401793ae19ec1648017005200cc48f81370b762922019c00113c600a400b89bf120600cc4b38a1d15f6297c5208495098e24e43fc88e51342263c0718245015a2d145748a8705fe089a019c0010fbe278a014c9d70146005c01484c7143a0622014c9c70066273c29a89030b0a00a448f8183002e26fc461884110f6263c40189b10072078409b803513c60b2452f88e5056602442568b350496092451487890f1a0e4c1c689fd0e961b5c2ef82670ddd00d6019880303c2263c48189c70052247c00b800100be277401a8903002e00a448f805f100607844df8039131e271c45684b70cfe13ba02fc2af0566259c0e388e4806b273c29a8585030624e414882e3048a069422e81ad0e5607343db86210f5d00ce01982f107aa00ce00b8add002e071c4d08903138e00a448f8183002e26fc47282b309460bdc000888d13c6263c106809101be190c27782450f061a2c49c82bb13620b2c131827e8053005c01485af15ba292400b80290b5e01cc0148017109e00cc33e85ac806726844b389bf150e141436282df0cfe278a014c0290b6600d4014c017005213042924029802e00a452f82f680530b544e389cf0a6a240c2c2801711ca00a449c82ab034a00cc263830705ed00ce4d080d3137e128c0bb82d5139e263c106880300722ce454381230ede1e7411089fb061608d2014c2d5002e00cc593833300520146045809a80670b5419e80510e6a00ca028c2d5053208ac0458029898e149200bc90312f600a404688e500da247c09d82d500be271c2b08077139e14d415f80170ee22844130819b144a2c9c0a5833d006703a4246401780da247c481897b0052023409d805f0ac2239403b89cf057e26fc16a807d07ca09dc4e3853513420ecc01d849f0b160f6c1ec89dd08720e1c000810f0ebe278c04e805102ea0cf40d58605002e0494019806308d20fe420b407d938e273c29a897b1342127c4c7820d0eda01f415c879080ef0b5438f82f680bf0b54472897b137e01dc2d1850913ae017c26640779342273c2c882bf15f6277420788031361017e02f807680db240c4bd808d11ca00ec4df80291342127c12b82b300da263c1068b47015a02a44b381590466200c01c40a9841a263c4d0897b137e2a5c4f180df0f060aec21d807c80db275c03680a38cf6278a036c68f00da095c481897b011a239401d89bf0052268424f80a30ac60b240a685b50bba0f1c5468173070e0e7c1ec8591139e180417d87c081471a3c3a482c900da240c04688e505660f1c0bc8a150d1208d2036c903011a2394159897b0076230c420887b138e15840c1867b13c60b2430e806d0f621cc43a48ae103aa0744133819b01461f944e785a91639028e10785d50bae1bbc379873f04720c0c59081690dad01b64bd80291342240c04688e5138e)))) (q (q (ReplayFast.packedGroup 6 0x1a3c3908a8682771a0409d899882c305841d340b7915a0b2c3af821302020a5414b861b016d04ee09d86810d0628c40b5416186820d0c00e85a9027a20d438f8b4906d2058209dc68f027607bc0b6c6bd1161019e2d5860700ce080a067c5a90c0218d203ac46d00ea28ea059c6810561010e34080ce80830db426284bb0082010c059416b90ea011a0b4c5a314921ce43a2869f1552286c09a837f0581059e17f8208808f19844d6800b13461aac35a8047135d01fe165850e80f701fc03d851c82cb2dcc2aa415b8556080203acb81112101be03a806f0e6905662098b130449053603f807b14d505164d2831b125d050e069839d16fd02061a58080827726ec4ce816709fe1a0c4d641398d56264a09bc6ab001504be5a9802881a3034438e412b921e114c48841238bee202a07ec0fd132d0476487890b119204462c8811081e30e44507854703f203c2088c3b3034a034c25282ab14c22ce43cc864716d103fe4cf897911c6047448e406981a60aac14640638416002a003c069000e018a066c069000e033207cc00701f103d60348007076100c60038069006103c6003818680b7001c02d40e180d20e5206fc069022103560348612804f001c0348026804701a4003802280af001c0348056804b001c034802481a301a436d40a980d21b4a051c299054e0a5204ec9af138a25e4471898d089a062c2588a28812b0684048c1370d0219e40a2408b925a248c36686c5126a000449b40898d8a23b2043c92b125e24b447481931249021607f827081071ac401e4073842e0b142c7838080d301a443b886f0d0221ec355886280d319ec43740678b560382032c9db1236037409740518482244a023c9ab000226b2022c0d5133d003618f8b6f133e07ec49b898d0cbe062c1634007801a22ec00388bf000222dc02380451185011e0238007801a22ec0038883013a02a444987a1116d0036453800d0cf21af445f400d80a2230a003c00711760034028c6b1114d0036461800d008f19e445f400d800e0032022c6b5114d010e2648ac10fe2050c095400780ca019c02280690086011c00388bf0cf61c1a003c00701a1008605684b10a65001e04e889300ca019c02280690086011c0038733010a014444380730116225c2c8808300421b1c1c381d9061221fc44d8803015a228c29984d9105d020e0328067008a01a40218047000e1ccc04e889300a2221c039808b112e16443b9877900ee03d4447808311160b2c57d8339052a20a40cd808881070194033804500d2010c02380070e66021c04182a303fd022e0328067008a01a40218047000e1ccc04180850b82297c520875f10fe1fe444f81491116034c0d2809080e7125450e806500ce01140348043008e001c399849514a6222c0d2865d110e091415180870106225c2c881d30e5628444f5828b019201cc44f848f0cde0ea42da8423105101ce445806500ce01140348043008e001c399811d093221fc54c889a80a302744498051092a1492028c09d11262aec1ae806500ce01140348043008e001c39988290a6a1614028888b034a0274449889700e62944453889b1006022c4518681001e064a028c09d1126014419f808b8146230a028c06500ce01140348043008e001c3998afb105214d43af85c1112e294c24a857d05aa07145938333033601cc0fa8a5100a101ce44f86530cb60ecc0788770800f01a40338065008e010c022870700e619ec00388bf01be2924006c0951175001e33d88bf01a2001c0068acb115501860cd8b1c801b221c33d88bf00c2066c044872d001a048a044c183010e020c0e581cf055e0ad41598597112622ec43f8a5f112d01860398b1c800f221c03981c500d2019c0328047008601140b9808b105206540cc817100c2081c00388b70c020bec2bc40078cf622fc03980870112173c2c986bb117615d42fa86290f8a001c091c689111d022e0e2817300e6048c0458b03116d022e0e28173024619ec45f80730d7622ec16085750c22022a091c67b117e01cc2a880d10c021a1c2e5840b07061f02067c6b50015022e354800a80e701cc45d85a9116e19ec05488be80e71a0433d88c30d4e22fa00bc9af03e6267a005c08b0016005c40983d4801704dc039800b098e132401f8017026e0b6c17b823f019e064411681c28017005c0058017026e1d1409184c5002e04dc4e387a1134225ec4c789bf002e2774164867d0d5e26c413e89ce82472a5c01f8017026e0b6c53880170592045e16d823f0b86033c52781ed02e205fa03bc0e3000e01da07ec5351329038e45880070d7a1a044e94071935a1af44d1404985fe025a003c049000e06c417f809700fa21c43408049811a01243478071002e19bc2e182c8811b01f4003804903620bfc04680e3138e005c4d8898f09ca1a542e78b1f13b9038e03e800703620bfc34780e2811b01f4003804903621dbc17f868f011a038e5b780978d2a1a04007408d892a26c44c781e109ca26fc2ed845f11ca132c3b6407d80920232038c049055a1a3c16484c911ca26fc00b82b7142a1b140bc80e312cd001e024808d000e012443a8116800f03f403e82ad0d1e048c5b784df097a131c2648863104a24b44c988d912de0a9450a8179000e26d408e887111ee025c137400788a6091c32f879d055a0a9450a816d02f20bfc59080d301fa) (q (ReplayFast.packedGroup 6 0x5e01c892c801b234c46d85350141000e0c08a8f01d2005c0068005123a000c2e0898d004227144f1883d14be238c56e899f073226f40de80231202282424e822300b5008e3d080e8801b2a3c00180e90b82278c006891d14920e2a006c017131a00345a0899f10062a3c4de826916de011c2268021138a273429a8365000603a44f18257004624041f9858514520e34013802b94be0e2a013c9bd131a20f4471805d015a2b143c182eb14220aec1db847d0061008e006899f002e200c5b789bd131a2a3c023844d004227144e6853506ca000c4f185b3066a238c02e86e9158a1e0c49b82470576253401580c907ad003601180030982005c4018b6f137a26345478047089a00844e289cd0a6a0d9407485c10b6607ac33b88e30596003456240238006130448e85250301006e29a81a5050609143ce801a801b091449b4003800600340748ae513aa200c0108017131a062c4bc89c5151e278c4cf80450cae12645b7877b058e27341d484a0801b005c4c68a8f1006011c22680030042062c4bc89c513c620f4471803f0962003448e80c1019602b423187830f121e3450889fd0dce0d5c1b289cd005e2bcc29a8583026609241258179030a096c12c894d0046066c53684230ad2276c1d685ff022e02a407a89650e7a054c195823706c5008e16781e91092170c149400d951e000c00681190591003600182c512f2005c4c688e309622a3c4018047089a00840c589c513c6273429a858305721edc011800d06e6066c5368a4f13b500364018979002e273401089c50b0614d40064023900625e400b89cd000600844e28583058a14d41c0800d82f22dbc04e40039006000c0118a8f098a06f400b899f004227144bc898d16de00343bd83a9139a0b242d483de8047200c4de8021138a25e400b898d126e04bc48088e3043624742cb8003092a062c54789e3008e16cc5b782d5148a1e244fe835b159208bc00289cd15e603140bc804b1299000e0018023004e05bc4804027804624dc0108017131a062c4bc89c50b2e009c016896513aa0a4c2d48b1d033600844e281830546091454789e30e4a1d3c3a887ab036628dc4ea81cd0b9a08c4067402d9522000a013c00305d22472011c979002e263401184a91379008e49b80231202009c48e872710260a4a013c017131a2a3c4018047089a00844e289cd13c619644bc824516de27ba011c017131a2a3c4018047089a00844e289cd0a6a000c4f189370cb2062c0e281a505d2247401682a30185000e49b8021002e26340c58979138a2a3c47184b1004e259408682a9006e273440185350b06011c226805304a2013c01d81a500060184093802309c6117c313878908120f72030c7fb075a1dc4508842c809f008400b898d031624dc4718979096200dc027891d004e2404393829280a7008400b898d031625e4258804f151e200c023844d138a27342c185350552278c32c883d005e1e744f786ff01561d3c27187a90e4a056c0d380f0809f2a3c4f18659002e26340568245005d00de49b88e3004e2a3c00b8037123a00141494037926e238c4bc8017131a00844e2821b16ce2402013c813004d00be5478017131a00844e289cd100614d4023844d162d009e4bc8021138a005c4c685251202086c48e4017802e22340744017804225e40138037002e03a40178075030212f418481590cdd009e00b89370042271401789cd0a6a2a3c1b2803711c6267c097890103c6044200bc9bd151e278c00b849514a60e2a00bc02f139a2a3c1b280e9006e238c01089c513c620f42d9848114a61d7c44682cb120212f42be89790c72267c0de803b004e1c343b887290242005c3ca87b90346108c0cd819f0146033407c891d144a052c2464017951e278c4018016805f00844e2812f120200bc2cb830d12f100be54789e3005e24dc07485a90ebe0e2a017c0e90b520604524891d004227140c18245006e238c1558a8f13c6196407485a9111a0b9c4bc899f0076034c0178052806f2d5c54f8a99006e03ac2648a8f009e02d416c811e809f25944808937139a069454789e30cb200844e2891d02f6046c2e0821512f100de54c80eb0b520a4a017c06113a9008654785b3004202dc5478037139a00bc1648afb0f42292449b89010ce20b7407f40378e8a240403f89370b462a3c401804713c600844cf8657016e26f4524843b04f224741b0821f11c6066c0a1402f951e0e92010c0b712f22a3c4f180e90b6a26f40978901030e00dc1a2891d009e238c159818115f6288449b814f097a02fc32c8245140e26340bc8113005e050426b89af0e821d242fa868b03521c4c200869d0a520082027ca8f009d061e07485b5137a2a3c4f18187098a2acc17e4187816e25e40978901139a164407485b511c6060457d8a49126e0b9c48e81a5131a09140fe8179078e275205bc033016d04be0748a8f047903a654782c8816f16ec05b875f030102de54789e3016e212c1c440b7926e267c54788e3030226f40de80e9098e200c4c680b7168a24741ae82c881d32874074812e83032a3c2d940b789b62bd45b7405980b21a0419f80b681372b9416283330b1e06dc04d417f81ce1bf424641758b52181c38f83450aea02fc31d81db064505ce3038a210d4a120c09e40e391c226e44cd893512362dfc071879082e30be4104413b8276) (ReplayFast.packedGroup 6 0x6422d815100120084341816b00560374013402b80421a0c0b58019000a2cd43c182bb0276116c00486c516561d14015803f828a2652015c0210d0605ac00c8005166a1e0c15d813b08b60024275844d002a054417781490d3614d42958ac48033008434088de802f09140f2853509e6060c3ce86f50c961bfc44283b70e5a1e443db89fd0e961e0c1c980d7014e02bc02b40158056005c00c845b002a054401080378d061a0434282bc8057005400c845b0056292429285af099900ae010801d800a1b1445e40178b62007416b8016803b006400a813b0012001427586af0d8a0e8200ac01500422b74357802a802b00542d1803e802b00840048019006e011c3428add08b6011452482d50096185c30c856d002a00741a184930b2a04fc121837480970b542928add0096013c00a8519068215ec0b18ad8809f0b543528493068605fa025c3c5078604d403c86a4808f181c0b9834306821a8c09e81d701ce22a2022c00500120084341868f0d82019201fc0210d0600dc34282350d02116c00c800515ba2bb452481b8806f008456e802b82ea057a00ccad30032008422d802f13e2181c2d4817302ba2794352843100f60c8a00fca4511f100660048021000a2b4c0ae80410d0a181c2d4828f069e08ea004c00900320b44002871f008100660048021003e0024010800508b600640a886830d1e1b1414981190e3e0a7c342805480330b2c52988810999002601b82c500320a7c01080090056116c2668039092a1a0c002868f0d0a1b1402a403780420024015845b0032133401c86710b82057a015c01900420b44265803700560bd40b88951067e0dc4081825c805f1b04002402b800a1b0400c84cb006e2054004896b12e603b4017849502760084341816b089a0014275845b0d1e00ac3428971046a14d40228791160a0ed404b87e90fc6063c380876900da024c12384e101be02c201bc01909961254004813b00420014275845b006e00fc360802b0d6e1e44022c1b1012d00fe01b8021000a00fc020c6c113e100fe17a82d10c3a1a1411a82ff05f200ac4ad8915067e0a140428370806f00bc004813b00421a0c0b5844d000a13ac2a08a450f061e1c3b487e909aa1a1411a809705ca1bfc018c681035d00be00c84950012008400284eb005e055401b8031099607dc04c87870fd2025a018c02100320024002845b099a00e436280308073084c02c40378012008401b803902ce04c201cc2f5058a05c4018833f06e209d414240378032002426581f70032132c17a8009005e0554010863f092a1a0c0b5844d000a13ac1c886c113e21a1424082350a260bfc51482a1026100be00286c1005d00c60878954805f008400c849500121a0c0b5845b005613341e785bb032e00bc3af84ab0d0a120409880db0eca08d2015c2d115a227c200cc02b003100be017865b154a25ca017c8d506da25aa015ca5300421a1401085870d06001422d868f090219bc54e81050b82008a004c0210d060014572800914a600bc240866f0d0a17042c3802a805f002400cca5302bd00262608ae50012008400c802f0ebe0cfc2e381df0b3a03940ee826d025a2032017c15f0033008434284c115ca1a0c00284810032145c28c84850d461f34199802a80330084240868509822b940048683000a0064253834b013600aa00cc4c10042120400c860d10720252015c45b0d1e041401140198102007418280e50382124c00c83c8801300240ec80408013008401680090b761d7c45e400980421a0401680090e8a257a004c00508b62bb4016802b00421a0c4af875f0d0a294c00482bc805b1b14002402b80421a0c002845b0d1e12ac2da8afb148219c4572829f0d0a008e36280b8804304dc00240179492057a002c02f0042290401189bf08b60014401841f02d604ec4c980210b8219bc41b8671092a236400b829f12b200ac16286851226198c5b2402b91b2264c4da865b08b6200c0b582d3104a24b41c280d3164a1c0c52787910f3223dc114876f0f361d5403481b50ece134c26a828b064e0294055837b049e034408a401785a6005a011c45b1006107c169813b0042170401182cd002f29243af801680471a3c015400580421704035845b000a107c169813b00421704011802d137e2884569813d07c6019c0638a4f002d00b6166802388b600140b582d30276264c01085c114be2924501882f0f060aec011400588b60b4c09d899300421a3c341868b000a08d4489808d0f2216cc52f81510047170452f88d90eee1d7c49640219006008c22d802d083e0764458800b005e116c0188507136626dc4b7831f132604ec01086570b5208741634031804600b416e868f11622b44164402188b6200c4da841f004100b6016802f93721aa445889be805b008c016891305aa116c08488d912de209430e835d0a4a1c7c3d089b30a0e258c2668803136a23dc0b5841f0a6a00ec22682e11452189c3c1878902f205f42ea800f06b62a04039841b0d021fec11a87810522037a016c02d100605aa016c023005e2364056845b02121134417802d0f1a2bec3a5892d069205e41e389b6805f2364056845b02120624341816b083e20bc3c687870e961fa410489b90d1e0bfc1238695160e173c47b8147136500b601f88d912de045c0ab40278eca0822011c8b1153500864c9813b0ef5))) (q (ReplayFast.packedGroup 6 0x10c4c340178cc2005c00986790122198400b8013153200c4014800d003e08d4001802b0072002401d8917132e237403b81e6807700c40148661002e004c0488a99000600ac01c814900121e840068015079e007c11a802d08a613a43c88077023a239a015c0290d82003401587ce807302443af84810201005e014801b002e00a2015c015003e08d448d899b00ee00aa018c0290062002c00b80358002017a018c4bd08ea00541e780910d02294c004802d139100a60138015079e0244330802908ea26044da84bd0062004c0168a53001100c625e8091006a294c018403595320242018c01f046a002419889b50caa12f43318913002a0f3c46c84bf054a2244064828900621d3a014c9b7004e003400a8091003e08d44c08913136a264c33d8a9908a6000c46c813b00ee12943c885e8804f0014001803d000a000c33c800b000a000c00dc0010d6a27c200ac049002a25a40028052802b005400d8009115a0244165867114a616bc26080388037012400a801b0b8219e4013401b945a291c34d820d012229240178151003e08d4002813b12fa234c486803b0eed0056024801500360154014401b8e8a024200ac049002a02443af85c100be013a00ac0490036015c01a80030092005201ac5af0012002c0248091003e08d4000867d038e1abc05d866f013e2a1c01a86b50b32236411188f680af006c0488055009e071c1e08803150e027c005801f046a0024198824d14ce1e744008791024606ea00dc01b00ab000400a80028037024402a8add10060034005826b0012130440985250bf611344f886b5122623dc4d98183003626d202ac4c114a60242027c003000a113a024c04900aa002c02b80030d56013a02bc88d0022002a02ac88d01650126024800b12de1aac029caab0005013e446803d0d65012e36080e280931a044ba40458d061742020c679002500ee03b8790806f00b44cb403390a601bc1154031936e01dc33d8002805b1a040168999097a00c433982db11f900c60188b8311f900c614984bd0cde170c47e402d8d0200b4017c679000500b64db8999005a1b1446f8a9912bd00b625e81a50cba007c11a80ed05561b144af8525123212fc03b88910e9e02f2015c79109d1009e0018025800a1d82011c16506c205340df402191b225bc4c980d3073a006200fc689003e0004001868500c5007e344867f0a5a000a00ec8c716fe23ca00cc13b053a264a00bc6ab000500560028a788027002c4f0400d935205ac038867b135d00260048935001a1b04496400d926e19e4223892c8013000449b8933125a1aac3408938800f04444e040058032001c01080050b82292400e4005800e116c006800515aa16d41e6400588b6003418f8009002a052409d8021000e293c341816b000a258c0098017035e003c0438209001e11342758999049a1c2c0f286ff0f4e0ecc3d487830f2e1e7c4b888ef0ca21d5c04984e10049005e3408020802700540108681139100360108681000e008410b82110d0a08d4527861d002a0024341816b089a0014275845b0026258c0d7800f010e093400b865d0e021bfc00684430fd21e0c395874f0f6e1b1434a84610602008c00f88ee8047197412681a50556056c3d7856b05160cb4197842101de03540e94017938223ec0c989728027001c00a800506ba1d742da800706ba008410b82110d0a08d4527801500121a0c0b5844d000a13ac013865d002605e42ab838708be1b643c1401381ee005c04480130fad005e32e86d90e55004e2c881a503a200ec40e4007802e00840098745000e0764019800508b62bb401b4013802e001c00480210d06001422d868f02be2b543428a41098a004c01140278012022a00bc017003301040024017802e001c00a800900421a0c0b5844d0062009c00c8a410056076434087a1001e041c32e80868057008400a8017000a00c4004802700321b143e1865d12b9009e3428a3c80330084341816b089a001427587010fd21a140248234802f001c00a800900421a0c0b5844d000a13ac4828917122a1974360891b0d0a2904217890b095227ba003c0050d8200640038009002a0524010868302d6113400284eb13e200b400b8929132a243c07e8955048a1bfc52f8783148a25aa00bc02d000e27c400c8009002a052409d80210d0605ac00284eb092e009c00b802b0d0204a2015c44d09d624c44e08245072222143408a34802f052400b897314be257200bc4970d0605ac226802b066a297c476895b1246204400b402b8d0605ac2268971124a20544a8802b0f4223ba015c497002f0a8c00b4027922e245441b877b121500660038005003200bc4f885b5050e13b200cc007000a0064360801513e216d414387e08033001424b8007001200540a4813b09d600641d982c70d8a0e1c36089f10b6a2a34143895e8033001401789f1106e16d414387d6800f002400a814902760084341816b089a0014275845b02a200640138905122e201448786c5164a034c1d087910f321dbc3cd875508c2117c26980a506f6101c00385410e8a239c08882ab034a0384127828a800f0084341816b000a13ac09d844d003200240138905121e2c943c8879b09a6116c0a8876f08be101c23080ab014a1eac36283a1100a005448b81490d1e1b3c48a879d04421b04127851f000e1e842ef88e6804f) (q (ReplayFast.packedGroup 5 0x19e433d89d701060012001c6810005000600081ee800b0004551400393a6000600080030015000600080b280071a6c0008011059100064018091001e0014000800314a20034003800b0012114c09c40098122003c16a871f000e002c00080030e9a0244002800f14a2001c0058001000604e4003800b0122003c2928495149215f400280010006294409d82d50e3e00541e7804d149e0d7400980090066028c0cd80f304a9004e00a83b3012200140078a5105aa1c7c0bb800b0a4a1254000800302760d7400f8235049a1c2c35585351365001e0068091001e0b5438f8005002a0f3c0268a4f14920d7452881010012052400b84530026236c00388f8802f02440028015079e003c0268a511492293c080800905aa1c7c01b40138002000c00f82350122001400a83cf001e01345288a49149e0404004824d05aa1c7c0a48525092a04ec1ae801305de1e443408442802700040018091000a00541e7800f009a29445248a4f02020024292849502760b5438f801f046a00b429a83b316b500160098005000619e400980050006002c00d803c8027004c0008003007229e2009c6610bf600e4009400f801e005c4f880270079003e00780170591003e0178017001e009200bc0170b52003c00a83cf01221c7c510875f05ba13340238055001f005c048801f046a008c54c800f0d0619f400580030d5600642d4871f0ebe042c4c988d9053e002403e874f04090066022800f801a005c04886af1532008c0108029000216a438f875f00060a7c0158681001e2464004800d002a007c11a80770f22007400c88d8803b007c11a80770f220bfc004800d002a0f3c26f801d043200fa015c091002e16a43af80090002000c54c8023002a007c11a800b02161aac03b88d90f220062014c02913a2009c4db40298cf62db2013c6610d821ad40208002804712f40118003002e19e40058a210021008e00b84bd144203ec00b84bd14420622010c091002e168c00a83cf05ce1d7c004802114ce197c33c8169000605840924021802a0f3c00b80910b4609e41738739092a143c14f875f0012007c217874506c2066c0118027005200541e780170122168c13c82e70e721254287829f0ebe002400f842f0e8a0d840cd8023004e003411a8661011e063400983210cf205a400183a700960082014c01f046a1d3c03b80350005009e48780510256232432f83e90eed008e04880170b461d7c3a28015079e0b9c1b082c10736008c0cd80090a1e0a7c00f82350d0619f400580d914ce000c047874f00ee246200bc803004e00a400b802b006200e634089868063009c00b8003118a00a2015c0011312) (ReplayFast.packedGroup 0 0x400180010d02001c0b68001800a0002003c9d5000b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2261538 : (runProg 6 (evenMask 217) (s2261538,get4 s2261538 0) p2261538).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  intro h53 h58 h64 h112 h122 h123 h125
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2261538 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3905,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u70 Z1095 70),(R Z1902 u69 69),Z2833⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3980,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1336,Z2195,(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨Z557,Z4046,Z557,Z557⟩,Z1490,Z2385,Z3408⟩,⟨⟨Z858,(R Z4115 u112 112),Z858,Z858⟩,(R u65 Z1673 65),Z2649,Z3689⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3921,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1144 71),(R u7 Z1977 7),Z2863⟩,⟨⟨Z421,Z3996,Z421,Z421⟩,Z1376,Z2229,(R u125 Z3252 125)⟩,⟨⟨(R u6 Z650 6),Z4063,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1534,(R Z2432 u112 112),Z3491⟩,⟨⟨Z903,Z4131,Z903,Z903⟩,Z1741,Z2674,Z3756⟩⟩,⟨⟨⟨Z190,Z3937,Z190,Z190⟩,Z1210,Z2028,(R u57 Z2921 57)⟩,⟨⟨Z468,Z4012,Z468,Z468⟩,Z1403,Z2257,(R u64 Z3278 64)⟩,⟨⟨(R u71 Z720 71),Z4080,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1569,Z2541,Z3563⟩,⟨⟨Z947,Z4147,Z947,Z947⟩,Z1784,Z2690,Z3817⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3962,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1292 u58 58),(R Z2140 u58 58),Z3052⟩,⟨⟨Z513,Z4028,Z513,Z513⟩,Z1428,Z2333,Z3331⟩,⟨⟨Z777,Z4098,Z777,Z777⟩,(R u64 Z1607 64),Z2601,Z3610⟩,⟨⟨Z988,Z4166,Z988,Z988⟩,Z1828,Z2782,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3909,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1103 70),(R u6 Z1921 6),Z2838⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3984,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1345,Z2214,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z577,Z4050,Z577,Z577⟩,Z1507,Z2393,Z3425⟩,⟨⟨Z875,Z4119,Z875,Z875⟩,Z1695,Z2653,Z3712⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3925,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1152 71),(R u71 Z1993 71),Z2882⟩,⟨⟨Z433,(R Z4000 u112 112),Z433,Z433⟩,Z1381,Z2234,(R u64 Z3266 64)⟩,⟨⟨(R u70 Z668 70),Z4067,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1541,(R u64 Z2445 64),Z3503⟩,⟨⟨Z916,(R Z4135 u53 53),Z916,Z916⟩,Z1746,Z2678,Z3775⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3942,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u57 Z1225 57),(R Z2061 u112 112),(R u57 Z2928 57)⟩,⟨⟨Z474,Z4016,Z474,Z474⟩,Z1407,Z2265,(R u64 Z3282 64)⟩,⟨⟨(R u71 Z727 71),(R Z4085 u53 53),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1573,(R Z2563 u58 58),Z3569⟩,⟨⟨Z958,(R Z4153 u53 53),Z958,Z958⟩,Z1795,Z2699,Z3833⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3966,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1307,Z2156,(R u64 Z3071 64)⟩,⟨⟨Z522,Z4033,Z522,Z522⟩,Z1442,Z2340,Z3341⟩,⟨⟨(R u1 Z795 1),Z4102,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1618,Z2616,Z3620⟩,⟨Z1001,Z1847,Z2786,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3913,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1120 7),(R u70 Z1947 70),Z2843⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3988,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1356,(R Z2221 u123 123),(R u64 Z3172 64)⟩,⟨⟨Z590,Z4054,Z590,Z590⟩,Z1518,Z2419,Z3436⟩,⟨⟨Z892,Z4123,Z892,Z892⟩,Z1707,Z2657,Z3718⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3929 u53 53),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1163,(R u71 Z2002 71),Z2904⟩,⟨⟨Z442,Z4004,Z442,Z442⟩,Z1387,Z2238,(R u64 Z3270 64)⟩,⟨⟨(R u70 Z676 70),Z4071,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1547,(R u64 Z2455 64),Z3514⟩,⟨⟨Z929,Z4139,Z929,Z929⟩,Z1752,Z2682,Z3782⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3950,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u57 Z1232 57),(R u57 Z2074 57),(R u57 Z3002 57)⟩,⟨⟨Z481,Z4020,Z481,Z481⟩,Z1411,Z2276,Z3318⟩,⟨⟨Z739,Z4090,Z739,Z739⟩,Z1584,Z2586,Z3577⟩,⟨⟨Z975,(R Z4158 u53 53),Z975,Z975⟩,Z1803,Z2765,Z3840⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3970 u53 53),(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R Z1318 u89 89) u122 122),(R (R Z2167 u105 105) u122 122),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z533,Z4037,Z533,Z533⟩,(R Z1453 u61 61),Z2372,Z3376⟩,⟨⟨(R u65 Z821 65),Z4106,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1636 u128 128),Z2639,Z3652⟩,⟨(R (R Z1027 u5 5) u53 53),Z1852,Z2793,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3917,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1129 7),Z1958,Z2850⟩,⟨⟨Z391,Z3992,Z391,Z391⟩,(R (R Z1372 u89 89) u123 123),Z2225,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z607,(R Z4058 u53 53),Z607,Z607⟩,Z1523,Z2427,Z3443⟩,⟨⟨Z897,(R Z4127 u53 53),Z897,Z897⟩,Z1722,Z2664,Z3724⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3933,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1187,Z2011,(R Z2909 u128 128)⟩,⟨⟨Z454,Z4008,Z454,Z454⟩,Z1392,Z2243,(R u64 Z3274 64)⟩,⟨⟨(R u7 Z701 7),Z4076,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1561,(R u57 Z2497 57),Z3522⟩,⟨⟨Z937,(R Z4143 u112 112),Z937,Z937⟩,Z1772,Z2686,Z3789⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3956,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1271,(R u57 Z2081 57),(R u57 Z3012 57)⟩,⟨⟨Z495,(R Z4024 u112 112),Z495,Z495⟩,Z1417,(R Z2324 u105 105),Z3322⟩,⟨⟨Z758,(R Z4094 u112 112),Z758,Z758⟩,Z1595,(R (R Z2592 u113 113) u122 122),Z3591⟩,⟨⟨Z981,Z4162,Z981,Z981⟩,Z1823,(R Z2776 u53 53),Z3859⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3976,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1328,Z2185,(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z551,Z4041,Z551,Z551⟩,Z1485,(R Z2378 u112 112),Z3384⟩,⟨⟨Z845,Z4111,Z845,Z845⟩,Z1640,(R Z2645 u123 123),Z3660⟩,⟨(R u6 Z1076 6),Z1881,Z2812,Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3906,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u70 Z1099 70),(R Z1904 u69 69),Z2834⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3981,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1339,Z2201,(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨Z560,Z4047,Z560,Z560⟩,Z1494,Z2387,Z3412⟩,⟨⟨Z860,Z4116,Z860,Z860⟩,(R u65 Z1679 65),Z2650,Z3707⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3922,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1146 71),Z1979,Z2866⟩,⟨⟨Z424,Z3997,Z424,Z424⟩,Z1377,Z2230,(R u125 Z3253 125)⟩,⟨⟨(R u70 Z661 70),Z4064,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1535,(R Z2433 u112 112),Z3498⟩,⟨⟨Z905,(R Z4132 u112 112),Z905,Z905⟩,Z1742,Z2675,Z3759⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3938,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1212,Z2035,(R u57 Z2922 57)⟩,⟨⟨Z469,Z4013,Z469,Z469⟩,Z1404,Z2258,(R u64 Z3279 64)⟩,⟨⟨(R u71 Z721 71),Z4081,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1570,Z2547,Z3564⟩,⟨⟨Z950,(R Z4148 u53 53),Z950,Z950⟩,Z1786,Z2691,Z3823⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3963 u112 112),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1293 u58 58),(R Z2141 u58 58),(R u64 Z3057 64)⟩,⟨⟨Z516,Z4030,Z516,Z516⟩,Z1431,Z2334,Z3335⟩,⟨⟨(R Z787 u112 112),Z4099,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1608,Z2603,Z3613⟩,⟨⟨Z998,Z4167,Z998,Z998⟩,Z1830,Z2783,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3910,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1110,(R u70 Z1938 70),Z2839⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3985,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1346,(R (R Z2217 u105 105) u123 123),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z578,Z4051,Z578,Z578⟩,Z1508,Z2394,Z3427⟩,⟨⟨Z880,Z4120,Z880,Z880⟩,Z1696,Z2654,Z3713⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3926,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1153 71),(R u71 Z1994 71),Z2891⟩,⟨⟨Z434,Z4001,Z434,Z434⟩,Z1383,Z2235,(R u64 Z3267 64)⟩,⟨⟨(R u70 Z670 70),Z4068,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1544,(R u64 Z2449 64),Z3508⟩,⟨⟨Z919,Z4136,Z919,Z919⟩,Z1748,Z2679,Z3776⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3944,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u57 Z1226 57),(R u57 Z2067 57),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨Z477,Z4017,Z477,Z477⟩,Z1408,Z2269,(R u64 Z3283 64)⟩,⟨⟨(R u71 Z729 71),Z4086,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1578,(R Z2565 u58 58),Z3570⟩,⟨⟨Z972,Z4154,Z972,Z972⟩,Z1796,(R Z2749 u113 113),Z3835⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3967,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1309,Z2158,(R Z3076 u58 58)⟩,⟨⟨Z526,Z4034,Z526,Z526⟩,Z1445,Z2341,Z3372⟩,⟨⟨(R u1 Z798 1),Z4103,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1624,Z2618,Z3641⟩,⟨Z1002,Z1849,Z2790,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3914,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1122 7),(R u70 Z1949 70),Z2844⟩,⟨⟨(R u1 Z370 1),Z3989,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1365,(R (R Z2222 u105 105) u123 123),(R u64 Z3173 64)⟩,⟨⟨Z599,(R Z4055 u112 112),Z599,Z599⟩,Z1519,Z2420,Z3437⟩,⟨⟨Z894,(R Z4124 u112 112),Z894,Z894⟩,Z1710,Z2660,Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3930 u53 53),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1168,(R u71 Z2003 71),(R Z2906 u128 128)⟩,⟨⟨Z450,(R Z4005 u53 53),Z450,Z450⟩,Z1389,Z2240,(R u64 Z3271 64)⟩,⟨⟨(R u70 Z677 70),(R Z4072 u53 53),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1552,Z2457,Z3515⟩,⟨⟨Z931,(R Z4140 u112 112),Z931,Z931⟩,Z1754,Z2683,Z3783⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3952,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u57 Z1234 57),(R u57 Z2076 57),(R u57 Z3003 57)⟩,⟨⟨Z484,Z4021,Z484,Z484⟩,Z1412,(R Z2297 u61 61),Z3319⟩,⟨⟨Z745,Z4091,Z745,Z745⟩,Z1586,(R (R Z2588 u113 113) u122 122),Z3578⟩,⟨⟨Z976,(R Z4159 u53 53),Z976,Z976⟩,Z1814,Z2766,Z3841⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3972,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z1319 u89 89) u122 122),(R (R Z2168 u105 105) u122 122),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z534,Z4038,Z534,Z534⟩,(R Z1475 u89 89),Z2374,Z3378⟩,⟨⟨(R u65 Z824 65),Z4107,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1637 u128 128),(R (R Z2641 u113 113) u123 123),Z3653⟩,⟨(R Z1053 u69 69),(R (R Z1875 u5 5) u53 53),Z2794,Z3896⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3918,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1130 7),(R u7 Z1962 7),Z2855⟩,⟨⟨(R u65 Z396 65),Z3993,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1373 u123 123),Z2226,Z3211⟩,⟨⟨(R Z627 u69 69),Z4059,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1525,(R Z2429 u112 112),Z3445⟩,⟨⟨Z898,Z4128,Z898,Z898⟩,Z1727,Z2665,Z3733⟩⟩,⟨⟨⟨Z161,Z3934,Z161,Z161⟩,Z1198,Z2016,(R Z2910 u128 128)⟩,⟨⟨Z457,Z4009,Z457,Z457⟩,Z1394,Z2251,(R u64 Z3275 64)⟩,⟨⟨(R u7 Z703 7),Z4077,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1565,(R u57 Z2502 57),Z3545⟩,⟨⟨Z939,(R Z4144 u112 112),Z939,Z939⟩,Z1775,Z2687,Z3791⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3958,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1274,Z2117,(R u57 Z3013 57)⟩,⟨⟨Z500,Z4025,Z500,Z500⟩,Z1419,Z2329,Z3323⟩,⟨⟨Z763,Z4095,Z763,Z763⟩,(R u64 Z1597 64),(R Z2593 u122 122),Z3598⟩,⟨⟨Z982,Z4163,Z982,Z982⟩,Z1824,(R Z2777 u53 53),Z3861⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3977,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1330,Z2191,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z552,Z4042,Z552,Z552⟩,Z1486,(R Z2379 u112 112),Z3385⟩,⟨⟨Z847,Z4112,Z847,Z847⟩,(R u1 Z1647 1),(R (R Z2646 u113 113) u123 123),Z3663⟩,⟨(R u6 Z1077 6),Z1889,Z2813,Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3907,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u70 Z1100 70),Z1905,Z2835⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3982,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1342,Z2203,(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨Z566,Z4048,Z566,Z566⟩,Z1500,Z2388,Z3422⟩,⟨⟨Z863,Z4117,Z863,Z863⟩,(R (R Z1687 u105 105) u113 113),Z2651,Z3708⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3923 u112 112),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1148 71),(R u71 Z1988 71),(R u64 Z2868 64)⟩,⟨⟨Z425,Z3998,Z425,Z425⟩,Z1378,Z2232,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u70 Z664 70),Z4065,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1538,(R u64 Z2438 64),Z3500⟩,⟨⟨Z907,Z4133,Z907,Z907⟩,Z1743,Z2676,Z3763⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3939,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u57 Z1220 57),Z2040,(R u57 Z2926 57)⟩,⟨⟨Z472,Z4014,Z472,Z472⟩,Z1405,Z2259,(R u64 Z3280 64)⟩,⟨⟨(R u71 Z723 71),(R Z4082 u112 112),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1571,Z2548,Z3566⟩,⟨⟨Z951,Z4151,Z951,Z951⟩,Z1789,Z2693,Z3827⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3964 u112 112),(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1294 u58 58),(R Z2143 u58 58),(R u64 Z3058 64)⟩,⟨⟨Z519,Z4031,Z519,Z519⟩,Z1434,Z2335,Z3337⟩,⟨⟨(R Z789 u112 112),Z4100,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1614,Z2604,Z3615⟩,⟨Z999,Z1836,Z2784,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3911,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1113 7),(R u70 Z1940 70),Z2840⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3986,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1347,(R (R Z2219 u105 105) u123 123),(R u125 Z3155 125)⟩,⟨⟨Z579,Z4052,Z579,Z579⟩,Z1511,Z2395,Z3432⟩,⟨⟨Z886,Z4121,Z886,Z886⟩,Z1701,Z2655,Z3715⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3927,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1155 71),(R u71 Z1997 71),Z2892⟩,⟨⟨Z437,Z4002,Z437,Z437⟩,Z1385,Z2236,(R u64 Z3268 64)⟩,⟨⟨(R u70 Z673 70),(R Z4069 u112 112),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1545,Z2450,Z3509⟩,⟨⟨Z922,Z4137,Z922,Z922⟩,Z1749,Z2680,Z3778⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3946,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u57 Z1229 57),(R u57 Z2070 57),(R u57 Z3000 57)⟩,⟨⟨Z478,Z4018,Z478,Z478⟩,Z1409,(R Z2271 u112 112),(R u64 Z3284 64)⟩,⟨⟨(R u71 Z730 71),Z4088,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1579,(R Z2567 u58 58),Z3572⟩,⟨⟨Z973,Z4156,Z973,Z973⟩,Z1798,Z2753,Z3837⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3968,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1312,(R (R Z2164 u105 105) u122 122),Z3098⟩,⟨⟨Z527,Z4035,Z527,Z527⟩,(R Z1450 u61 61),Z2342,Z3373⟩,⟨⟨(R u1 Z802 1),Z4104,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1634,Z2626,Z3645⟩,⟨Z1003,Z1850,Z2791,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3915,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1124 7),(R u70 Z1950 70),Z2845⟩,⟨⟨(R u1 Z373 1),Z3990,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R Z1370 u89 89) u123 123),Z2223,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R Z601 u5 5),Z4056,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1520,Z2421,Z3439⟩,⟨⟨Z895,Z4125,Z895,Z895⟩,Z1716,Z2661,Z3721⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3931,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1181,(R u71 Z2004 71),(R Z2907 u128 128)⟩,⟨⟨Z451,(R Z4006 u53 53),Z451,Z451⟩,Z1390,Z2241,(R u64 Z3272 64)⟩,⟨⟨(R u7 Z688 7),Z4073,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1558,(R u57 Z2490 57),Z3517⟩,⟨⟨Z933,(R Z4141 u112 112),Z933,Z933⟩,Z1760,Z2684,Z3784⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3953,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u57 Z1235 57),(R u57 Z2078 57),(R u57 Z3010 57)⟩,⟨⟨Z490,Z4022,Z490,Z490⟩,Z1414,(R Z2299 u61 61),Z3320⟩,⟨⟨Z746,Z4092,Z746,Z746⟩,Z1587,(R (R Z2589 u113 113) u122 122),Z3579⟩,⟨⟨Z977,(R Z4160 u53 53),Z977,Z977⟩,Z1820,Z2770,Z3854⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3974,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1320 u89 89) u122 122),Z2170,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z537,Z4039,Z537,Z537⟩,Z1481,(R Z2376 u112 112),Z3380⟩,⟨⟨(R u65 Z830 65),(R Z4108 u53 53),(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1638 u128 128),(R (R Z2642 u113 113) u123 123),Z3656⟩,⟨(R u6 Z1071 6),(R (R Z1877 u5 5) u53 53),Z2806,Z3897⟩⟩⟩,⟨⟨⟨⟨Z35,Z3919,Z35,Z35⟩,(R u71 Z1139 71),(R u7 Z1965 7),Z2859⟩,⟨⟨(R u65 Z405 65),Z3994,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1374 u89 89) u123 123),Z2227,(R Z3237 u61 61)⟩,⟨⟨(R Z628 u69 69),Z4061,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1526,(R Z2430 u112 112),Z3446⟩,⟨⟨Z899,Z4129,Z899,Z899⟩,Z1733,Z2666,Z3735⟩⟩,⟨⟨⟨Z188,Z3935,Z188,Z188⟩,Z1204,Z2019,(R Z2911 u128 128)⟩,⟨⟨Z463,Z4010,Z463,Z463⟩,Z1395,Z2252,(R u64 Z3276 64)⟩,⟨⟨(R u71 Z714 71),Z4078,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1566,(R u57 Z2503 57),Z3546⟩,⟨⟨Z942,(R Z4145 u112 112),Z942,Z942⟩,Z1778,Z2688,Z3792⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3960,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1290,Z2126,(R u57 Z3014 57)⟩,⟨⟨Z503,Z4026,Z503,Z503⟩,Z1420,Z2330,Z3324⟩,⟨⟨Z768,Z4096,Z768,Z768⟩,Z1601,Z2594,Z3602⟩,⟨⟨Z984,Z4164,Z984,Z984⟩,Z1825,Z2780,Z3862⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3978,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1332,Z2193,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z553,(R Z4043 u53 53),Z553,Z553⟩,Z1487,Z2382,Z3386⟩,⟨⟨Z849,Z4113,Z849,Z849⟩,(R u1 Z1659 1),Z2647,Z3666⟩,⟨Z1084,Z1890,Z2823,Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3908,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1102 70),(R u6 Z1912 6),Z2837⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3983,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1344,Z2205,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z574,Z4049,Z574,Z574⟩,Z1505,Z2389,Z3424⟩,⟨⟨Z866,(R Z4118 u53 53),Z866,Z866⟩,Z1693,Z2652,Z3710⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3924 u112 112),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1150 71),(R u71 Z1991 71),Z2875⟩,⟨⟨Z431,(R Z3999 u112 112),Z431,Z431⟩,Z1380,Z2233,(R u64 Z3265 64)⟩,⟨⟨(R u70 Z667 70),Z4066,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1540,(R u64 Z2443 64),Z3501⟩,⟨⟨Z913,Z4134,Z913,Z913⟩,Z1745,Z2677,Z3774⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3941,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u57 Z1223 57),(R Z2059 u112 112),(R u57 Z2927 57)⟩,⟨⟨Z473,Z4015,Z473,Z473⟩,Z1406,Z2263,(R u64 Z3281 64)⟩,⟨⟨(R u71 Z726 71),Z4083,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1572,(R Z2562 u58 58),Z3568⟩,⟨⟨Z954,Z4152,Z954,Z954⟩,Z1794,Z2696,Z3830⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3965,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1295 u58 58),Z2154,(R u64 Z3059 64)⟩,⟨⟨Z521,Z4032,Z521,Z521⟩,Z1436,Z2336,Z3339⟩,⟨⟨Z792,Z4101,Z792,Z792⟩,Z1615,Z2615,Z3619⟩,⟨Z1000,Z1839,Z2785,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3912,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1116 7),(R u70 Z1944 70),Z2841⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3987,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1353,(R (R Z2220 u105 105) u123 123),Z3158⟩,⟨⟨Z580,Z4053,Z580,Z580⟩,Z1513,Z2401,Z3433⟩,⟨⟨Z889,Z4122,Z889,Z889⟩,Z1705,Z2656,Z3716⟩⟩,⟨⟨⟨Z88,Z3928,Z88,Z88⟩,(R u71 Z1156 71),(R u71 Z1999 71),Z2898⟩,⟨⟨Z440,Z4003,Z440,Z440⟩,Z1386,Z2237,(R u64 Z3269 64)⟩,⟨⟨(R u70 Z674 70),Z4070,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1546,(R u64 Z2451 64),Z3512⟩,⟨⟨Z924,Z4138,Z924,Z924⟩,Z1751,Z2681,Z3780⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3948,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u57 Z1231 57),(R u57 Z2072 57),(R u57 Z3001 57)⟩,⟨⟨Z480,Z4019,Z480,Z480⟩,Z1410,(R Z2275 u112 112),Z3317⟩,⟨⟨(R u71 Z732 71),Z4089,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1581,Z2583,Z3574⟩,⟨⟨Z974,Z4157,Z974,Z974⟩,Z1799,Z2764,Z3839⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3969 u53 53),(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2166 u105 105) u122 122),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z529,Z4036,Z529,Z529⟩,(R Z1451 u61 61),Z2361,Z3375⟩,⟨⟨(R u1 Z806 1),(R Z4105 u112 112),(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1635 u128 128),Z2630,Z3647⟩,⟨(R Z1025 u5 5),Z1851,Z2792,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3916,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1127 7),Z1952,Z2849⟩,⟨⟨(R u1 Z382 1),Z3991,(R u1 Z382 1),(R u1 Z382 1)⟩,(R (R Z1371 u89 89) u123 123),Z2224,(R u125 Z3193 125)⟩,⟨⟨(R Z602 u5 5),Z4057,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1522,Z2425,Z3441⟩,⟨⟨Z896,Z4126,Z896,Z896⟩,Z1721,Z2663,Z3722⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3932,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1186,Z2005,Z2908⟩,⟨⟨Z453,Z4007,Z453,Z453⟩,Z1391,Z2242,(R u64 Z3273 64)⟩,⟨⟨(R u7 Z697 7),Z4075,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1559,(R u57 Z2496 57),Z3519⟩,⟨⟨Z935,(R (R Z4142 u53 53) u112 112),Z935,Z935⟩,Z1763,Z2685,Z3786⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3954,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1269,(R u57 Z2080 57),(R u57 Z3011 57)⟩,⟨⟨Z493,Z4023,Z493,Z493⟩,Z1416,(R Z2301 u61 61),Z3321⟩,⟨⟨Z751,Z4093,Z751,Z751⟩,Z1589,(R (R Z2591 u113 113) u122 122),Z3589⟩,⟨⟨Z980,(R Z4161 u53 53),Z980,Z980⟩,Z1821,Z2771,Z3858⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3975,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1322,Z2183,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z550,(R Z4040 u112 112),Z550,Z550⟩,Z1482,(R Z2377 u112 112),Z3382⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4109,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1639 u128 128),(R (R Z2644 u113 113) u123 123),Z3658⟩,⟨(R u6 Z1073 6),Z1879,Z2811,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3920,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1142 71),(R u7 Z1974 7),(R u64 Z2861 64)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3995,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1375,Z2228,(R u125 Z3251 125)⟩,⟨⟨(R Z630 u69 69),Z4062,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1532,(R Z2431 u112 112),Z3469⟩,⟨⟨Z902,Z4130,Z902,Z902⟩,Z1736,Z2667,Z3739⟩⟩,⟨⟨⟨Z189,Z3936,Z189,Z189⟩,Z1207,Z2022,(R u57 Z2920 57)⟩,⟨⟨Z466,Z4011,Z466,Z466⟩,Z1402,Z2253,(R u64 Z3277 64)⟩,⟨⟨(R u71 Z717 71),Z4079,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1567,(R Z2511 u53 53),Z3550⟩,⟨⟨Z945,(R Z4146 u112 112),Z945,Z945⟩,Z1780,Z2689,Z3813⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3961,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1291 u58 58),(R Z2138 u58 58),(R u57 Z3015 57)⟩,⟨⟨Z510,(R Z4027 u53 53),Z510,Z510⟩,Z1421,Z2332,Z3327⟩,⟨⟨Z771,(R Z4097 u53 53),Z771,Z771⟩,(R u64 Z1603 64),Z2598,Z3609⟩,⟨⟨Z986,Z4165,Z986,Z986⟩,Z1827,Z2781,Z3866⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3979,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1334,Z2194,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z554,Z4044,Z554,Z554⟩,Z1488,Z2383,Z3403⟩,⟨⟨Z856,Z4114,Z856,Z856⟩,(R u65 Z1670 65),Z2648,Z3680⟩,⟨(R u70 Z1089 70),(R Z1900 u69 69),Z2824,Z3904⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2261538 ok2261538)
