import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s1095404 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 68725987057755) (lf 136350717116456) (lf 9518817198302440767492)) (node (lf 53328528777241) (lf 62129722712141) (lf 53328528777241) (lf 53328528777241)) (node (lf 101167352037526) (lf 9482770504547611443392) (lf 101167352037526) (lf 101167352037526)) (node (lf 11953868503918561476612) (lf 3375481) (lf 11953868503918561476612) (lf 11953868503918561476612))) (node (node (lf 79790579942186610048679940) (lf 1144037465621381278) (lf 15033172052) (lf 79790579942186610048679940)) (node (lf 1368103) (lf 69826572574767) (lf 1368103) (lf 1368103)) (node (lf 136901614297241) (lf 3211535) (lf 136901614297241) (lf 136901614297241)) (node (lf 58829979639883) (lf 3506559) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 663569) (lf 15570862244) (lf 139654083887216) (lf 663569)) (node (lf 1417261) (lf 2039929) (lf 1417261) (lf 1417261)) (node (lf 4362575901) (lf 3408193) (lf 4362575901) (lf 4362575901)) (node (lf 16040714439) (lf 1187975) (lf 16040714439) (lf 16040714439))) (node (node (lf 7969822190145161576584) (lf 16712016041) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16040583343) (lf 210015244501054) (lf 16040583343) (lf 16040583343)) (node (lf 8523341879) (lf 3318163) (lf 8523341879) (lf 8523341879)) (node (lf 66526963769417) (lf 12886089792) (lf 66526963769417) (lf 66526963769417)))) (node (node (node (lf 565253) (lf 68725987057749) (lf 138550679928886) (lf 565253)) (node (lf 123708011454621) (lf 16980484331) (lf 123708011454621) (lf 123708011454621)) (node (lf 35737953558553) (lf 3350935) (lf 35737953558553) (lf 35737953558553)) (node (lf 43435608825923) (lf 3473785) (lf 43435608825923) (lf 43435608825923))) (node (node (lf 1286289) (lf 12986944728738600517664) (lf 16912449620) (lf 1286289)) (node (lf 11745419427) (lf 17114718383) (lf 11745419427) (lf 11745419427)) (node (lf 12416524441) (lf 3211553) (lf 12416524441) (lf 12416524441)) (node (lf 7315529805) (lf 11275378728) (lf 7315529805) (lf 7315529805))) (node (node (lf 1712273) (lf 15973810342) (lf 1712273) (lf 1712273)) (node (lf 11611234469) (lf 140754200232120) (lf 11611234469) (lf 11611234469)) (node (lf 12953559197) (lf 3522881) (lf 12953559197) (lf 12953559197)) (node (lf 62128917192777) (lf 12886007872) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 1286173) (lf 61030211084331) (lf 1286173) (lf 1286173)) (node (lf 62126769446953) (lf 141304359002337) (lf 62126769446953) (lf 62126769446953)) (node (lf 140200686117047) (lf 3473761) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101272265) (lf 15033573472) (lf 15101272265) (lf 15101272265)))) (node (node (node (lf 1613957) (lf 1826911) (lf 136352327729216) (lf 1613957)) (node (lf 11476983971) (lf 139104127639725) (lf 11476983971) (lf 11476983971)) (node (lf 66524816023593) (lf 3383707) (lf 66524816023593) (lf 66524816023593)) (node (lf 12101460473106039095364) (lf 3219847) (lf 12101460473106039095364) (lf 12101460473106039095364))) (node (node (lf 918828892453732484) (lf 141302345490653) (lf 16643981402) (lf 918828892453732484)) (node (lf 10920724719606218129416) (lf 1657386792662171728) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 136902151184537) (lf 3359031) (lf 136902151184537) (lf 136902151184537)) (node (lf 14027432133) (lf 688133) (lf 14027432133) (lf 14027432133))) (node (node (lf 85772108734596) (lf 2040041) (lf 85772108734596) (lf 85772108734596)) (node (lf 12684992677) (lf 140754468831452) (lf 12684992677) (lf 12684992677)) (node (lf 16980091053) (lf 3342663) (lf 16980091053) (lf 16980091053)) (node (lf 122060287819926) (lf 15033491552) (lf 122060287819926) (lf 122060287819926))) (node (node (lf 14832378013) (lf 1630363545428901930) (lf 14832378013) (lf 14832378013)) (node (lf 12617973924) (lf 141304224751857) (lf 12617973924) (lf 12617973924)) (node (lf 11806208975238779502624) (lf 3391851) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 136904298930377) (lf 16912621692) (lf 136904298930377) (lf 136904298930377)))) (node (node (node (lf 1237127) (lf 69825498701855) (lf 123158724870216) (lf 1237127)) (node (lf 11342749859) (lf 9298240007368015970476) (lf 11342749859) (lf 11342749859)) (node (lf 12416639129) (lf 3244301) (lf 12416639129) (lf 12416639129)) (node (lf 110514274869385) (lf 3383707) (lf 110514274869385) (lf 110514274869385))) (node (node (lf 1695879) (lf 15637979301) (lf 138553498501216) (lf 1695879)) (node (lf 7181017131) (lf 141303419363565) (lf 7181017131) (lf 7181017131)) (node (lf 172627352436762) (lf 3391803) (lf 172627352436762) (lf 172627352436762)) (node (lf 1695823) (lf 16643981317) (lf 1695823) (lf 1695823))) (node (node (lf 30238650327059) (lf 16712016073) (lf 30238650327059) (lf 30238650327059)) (node (lf 12819226795) (lf 1153060608667254972) (lf 12819226795) (lf 12819226795)) (node (lf 4362592303) (lf 3391829) (lf 4362592303) (lf 4362592303)) (node (lf 53332287332377) (lf 16912539772) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 1302559) (lf 129758144315562) (lf 1302559) (lf 1302559)) (node (lf 103366442385556) (lf 141304224555201) (lf 103366442385556) (lf 103366442385556)) (node (lf 9445602263833815416992) (lf 3441009) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1558296054712582170) (lf 131951596797976) (lf 1558296054712582170) (lf 1558296054712582170))))) (node (node (node (node (lf 1335431) (lf 53332555816989) (lf 105565330604086) (lf 1335431)) (node (lf 53330676293661) (lf 62129722712109) (lf 53330676293661) (lf 53330676293661)) (node (lf 855785096552431766) (lf 3162371) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 13758963909) (lf 3408249) (lf 13758963909) (lf 13758963909))) (node (node (lf 6198790635083801870468) (lf 1843297) (lf 15704342612) (lf 6198790635083801870468)) (node (lf 25841275035683) (lf 17114734831) (lf 25841275035683) (lf 25841275035683)) (node (lf 12953526441) (lf 3326223) (lf 12953526441) (lf 12953526441)) (node (lf 58829979607107) (lf 3539327) (lf 58829979607107) (lf 58829979607107))) (node (node (lf 1187977) (lf 15839297700) (lf 138555109113976) (lf 1187977)) (node (lf 7315234859) (lf 206716306915384) (lf 7315234859) (lf 7315234859)) (node (lf 8389140541) (lf 3440961) (lf 8389140541) (lf 8389140541)) (node (lf 1712209) (lf 10201653272) (lf 1712209) (lf 1712209))) (node (node (lf 6107144219) (lf 136905372803273) (lf 6107144219) (lf 6107144219)) (node (lf 35737416622121) (lf 140754603065566) (lf 35737416622121) (lf 35737416622121)) (node (lf 8523341871) (lf 3375457) (lf 8523341871) (lf 8523341871)) (node (lf 53332287234073) (lf 13422960712) (lf 53332287234073) (lf 53332287234073)))) (node (node (node (lf 1122437) (lf 139103322218701) (lf 139650191573046) (lf 1122437)) (node (lf 8265006124671624773776) (lf 15906726093) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 66524816023607) (lf 3449251) (lf 66524816023607) (lf 66524816023607)) (node (lf 1468216364241534982) (lf 3506553) (lf 1468216364241534982) (lf 1468216364241534982))) (node (node (lf 1417361) (lf 12986944728738332016672) (lf 17046683732) (lf 1417361)) (node (lf 12282290339) (lf 9372026984762365821102) (lf 12282290339) (lf 12282290339)) (node (lf 16711622825) (lf 3391779) (lf 16711622825) (lf 16711622825)) (node (lf 13758980293) (lf 12214902838) (lf 13758980293) (lf 13758980293))) (node (node (lf 1234000593027235859) (lf 15570878630) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 15906218155) (lf 136904768684216) (lf 15906218155) (lf 15906218155)) (node (lf 16980123837) (lf 3391811) (lf 16980123837) (lf 16980123837)) (node (lf 8855446076609906966672) (lf 13422878792) (lf 8855446076609906966672) (lf 8855446076609906966672))) (node (node (lf 2214830107) (lf 59930564976683) (lf 2214830107) (lf 2214830107)) (node (lf 8855234388183685070992) (lf 141304359002305) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1581121) (lf 3490145) (lf 1581121) (lf 1581121)) (node (lf 16711950553) (lf 16107315312) (lf 16711950553) (lf 16711950553)))) (node (node (node (lf 73735) (lf 69825498701915) (lf 138551351017536) (lf 73735)) (node (lf 93469629776035) (lf 16980517101) (lf 93469629776035) (lf 93469629776035)) (node (lf 66524279021593) (lf 3227913) (lf 66524279021593) (lf 66524279021593)) (node (lf 12101460473106039095304) (lf 3391869) (lf 12101460473106039095304) (lf 12101460473106039095304))) (node (node (lf 9961593105864873607174) (lf 9445746397715736690848) (lf 16912449626) (lf 9961593105864873607174)) (node (lf 128104984289445) (lf 1657386792662171696) (lf 128104984289445) (lf 128104984289445)) (node (lf 9150449853405433495704) (lf 3408183) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 14832738501) (lf 1089620) (lf 14832738501) (lf 14832738501))) (node (node (lf 1237015) (lf 1908937) (lf 1237015) (lf 1237015)) (node (lf 15906218149) (lf 140754468831420) (lf 15906218149) (lf 15906218149)) (node (lf 16980091037) (lf 3424585) (lf 16980091037) (lf 16980091037)) (node (lf 1777753) (lf 16107233392) (lf 1777753) (lf 1777753))) (node (node (lf 12684861589) (lf 130857723322570) (lf 12684861589) (lf 12684861589)) (node (lf 12617973908) (lf 141304224751841) (lf 12617973908) (lf 12617973908)) (node (lf 11806208975238511067168) (lf 3457387) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 136904298930329) (lf 109961363914776) (lf 136904298930329) (lf 136904298930329)))) (node (node (node (lf 1368199) (lf 69825364451407) (lf 131954818023496) (lf 1368199)) (node (lf 1351843) (lf 1957999) (lf 1351843) (lf 1351843)) (node (lf 16711622839) (lf 3293453) (lf 16711622839) (lf 16711622839)) (node (lf 8560262138234951729288) (lf 3408255) (lf 8560262138234951729288) (lf 8560262138234951729288))) (node (node (lf 927837191354318982) (lf 15906414757) (lf 136355146301546) (lf 927837191354318982)) (node (lf 7181033515) (lf 1024121) (lf 7181033515) (lf 7181033515)) (node (lf 172627486654490) (lf 3309885) (lf 172627486654490) (lf 172627486654490)) (node (lf 7449731143) (lf 16644087928) (lf 7449731143) (lf 7449731143))) (node (node (lf 12282175639) (lf 16712016041) (lf 12282175639) (lf 12282175639)) (node (lf 16040452267) (lf 2089087) (lf 16040452267) (lf 16040452267)) (node (lf 4362592287) (lf 3424597) (lf 4362592287) (lf 4362592287)) (node (lf 66526426865737) (lf 17046757502) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 2214846491) (lf 130857655943338) (lf 2214846491) (lf 2214846491)) (node (lf 1396149973103861798) (lf 141303956250849) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 4765294659) (lf 3457393) (lf 4765294659) (lf 4765294659)) (node (lf 1558297154224209946) (lf 136349643374616) (lf 1558297154224209946) (lf 1558297154224209946))))) (node (node (node (node (lf 10872733828) (lf 68725718605909) (lf 12214501430) (lf 10872733828)) (node (lf 53330676293657) (lf 13429788191944845393964) (lf 53330676293657) (lf 53330676293657)) (node (lf 1515577) (lf 3187075) (lf 1515577) (lf 1515577)) (node (lf 112163609419908) (lf 3424633) (lf 112163609419908) (lf 112163609419908))) (node (node (lf 7379382255801213173892) (lf 53332287299617) (lf 16107044948) (lf 7379382255801213173892)) (node (lf 11342766243) (lf 17114718443) (lf 11342766243) (lf 11342766243)) (node (lf 12953526425) (lf 3391763) (lf 12953526425) (lf 12953526425)) (node (lf 13826097355) (lf 1187973) (lf 13826097355) (lf 13826097355))) (node (node (lf 1319057) (lf 16040648871) (lf 139654620758136) (lf 1319057)) (node (lf 7315267629) (lf 140754200363224) (lf 7315267629) (lf 7315267629)) (node (lf 11658900736126696652828) (lf 3473729) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 62128917192783) (lf 11275395112) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 6107160603) (lf 136904835670185) (lf 6107160603) (lf 6107160603)) (node (lf 62125695688745) (lf 140754603065534) (lf 62125695688745) (lf 62125695688745)) (node (lf 8523341855) (lf 3408225) (lf 8523341855) (lf 8523341855)) (node (lf 66526963769369) (lf 688145) (lf 66526963769369) (lf 66526963769369)))) (node (node (node (lf 1220741) (lf 139103322218653) (lf 12885590080) (lf 1220741)) (node (lf 1306066984232058915) (lf 15906726061) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 66524279136297) (lf 3482023) (lf 66524279136297) (lf 66524279136297)) (node (lf 1646791) (lf 3539321) (lf 1646791) (lf 1646791))) (node (node (lf 1679505) (lf 12986944727638820388896) (lf 15033172058) (lf 1679505)) (node (lf 1384489) (lf 1974385) (lf 1384489) (lf 1384489)) (node (lf 16711622809) (lf 3424553) (lf 16711622809) (lf 16711622809)) (node (lf 14832738507) (lf 12885991488) (lf 14832738507) (lf 14832738507))) (node (node (lf 1220629) (lf 15973531814) (lf 1220629) (lf 1220629)) (node (lf 11879686309) (lf 1711436585126035516) (lf 11879686309) (lf 11879686309)) (node (lf 139101174472877) (lf 3178821) (lf 139101174472877) (lf 139101174472877)) (node (lf 6241820693) (lf 688135) (lf 6241820693) (lf 6241820693))) (node (node (lf 4093878299) (lf 1630363545496281162) (lf 4093878299) (lf 4093878299)) (node (lf 8855301943827497320592) (lf 141304358969569) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 11806208975238779568176) (lf 3514795) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16711885001) (lf 16643981329) (lf 16711885001) (lf 16711885001)))) (node (node (node (lf 581639) (lf 53332690034719) (lf 139650862661696) (lf 581639)) (node (lf 1351717) (lf 16980484301) (lf 1351717) (lf 1351717)) (node (lf 12953526455) (lf 3178765) (lf 12953526455) (lf 12953526455)) (node (lf 12101460473106039078920) (lf 3416479) (lf 12101460473106039078920) (lf 12101460473106039078920))) (node (node (lf 1302663) (lf 9445746396616225063072) (lf 131956428636256) (lf 1302663)) (node (lf 8560081976655523119240) (lf 1657386792661942320) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 172627486801962) (lf 3424567) (lf 172627486801962) (lf 172627486801962)) (node (lf 15906480325) (lf 15033475168) (lf 15906480325) (lf 15906480325))) (node (node (lf 17044108140563) (lf 1908905) (lf 17044108140563) (lf 17044108140563)) (node (lf 15906349229) (lf 140754468700348) (lf 15906349229) (lf 15906349229)) (node (lf 1564735) (lf 3457353) (lf 1564735) (lf 1564735)) (node (lf 53332287332425) (lf 16643981319) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 14832345237) (lf 130857723322538) (lf 14832345237) (lf 14832345237)) (node (lf 12349374612) (lf 141304224751809) (lf 12349374612) (lf 12349374612)) (node (lf 11806208974138999439392) (lf 3309933) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 1558297154291458122) (lf 10201235480) (lf 1558297154291458122) (lf 1558297154291458122)))) (node (node (node (lf 1630343) (lf 69825364451359) (lf 136352864600136) (lf 1630343)) (node (lf 1384613) (lf 69826572574827) (lf 1384613) (lf 1384613)) (node (lf 136902151184567) (lf 3326221) (lf 136902151184567) (lf 136902151184567)) (node (lf 8560262142083443769480) (lf 3441023) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 139273) (lf 15839592644) (lf 136355548954736) (lf 139273)) (node (lf 7181000739) (lf 991317) (lf 7181000739) (lf 7181000739)) (node (lf 1548349) (lf 3350935) (lf 1548349) (lf 1548349)) (node (lf 16040730831) (lf 16912523388) (lf 16040730831) (lf 16040730831))) (node (node (lf 84628054252200188107194376) (lf 16712081641) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819226791) (lf 210015244632158) (lf 12819226791) (lf 12819226791)) (node (lf 8523358271) (lf 3473749) (lf 8523358271) (lf 8523358271)) (node (lf 48933972287513) (lf 10201735192) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 12819095703) (lf 1941613) (lf 12819095703) (lf 12819095703)) (node (lf 1396149973103861782) (lf 141303956119745) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 1450199766641705027) (lf 3482023) (lf 1450199766641705027) (lf 1450199766641705027)) (node (lf 1810525) (lf 11274977320) (lf 1810525) (lf 1810525))))) (node (node (node (node (lf 73733) (lf 51133398294557) (lf 136351656640566) (lf 73733)) (node (lf 87046200935750735069642768) (lf 16175177963) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 35737953558569) (lf 3219847) (lf 35737953558569) (lf 35737953558569)) (node (lf 1630279) (lf 3449251) (lf 1630279) (lf 1630279))) (node (node (lf 9887797121271134814212) (lf 12986944728738600517712) (lf 16643981396) (lf 9887797121271134814212)) (node (lf 12282306727) (lf 17114718415) (lf 12282306727) (lf 12282306727)) (node (lf 16711688377) (lf 3424537) (lf 16711688377) (lf 16711688377)) (node (lf 1679437) (lf 10201636888) (lf 1679437) (lf 1679437))) (node (node (lf 1450129) (lf 15973810374) (lf 139654889193596) (lf 1450129)) (node (lf 7315234853) (lf 140754200363192) (lf 7315234853) (lf 7315234853)) (node (lf 12953559213) (lf 3506497) (lf 12953559213) (lf 12953559213)) (node (lf 62128917192781) (lf 12214919222) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 6107127827) (lf 1925227) (lf 6107127827) (lf 6107127827)) (node (lf 62126769446957) (lf 141304359002361) (lf 62126769446957) (lf 62126769446957)) (node (lf 69823216672799) (lf 3440993) (lf 69823216672799) (lf 69823216672799)) (node (lf 66526426767385) (lf 1187924) (lf 66526426767385) (lf 66526426767385)))) (node (node (node (lf 1351813) (lf 123160135041180) (lf 131954281152576) (lf 1351813)) (node (lf 11476967587) (lf 139104127639757) (lf 11476967587) (lf 11476967587)) (node (lf 35737953443865) (lf 3547567) (lf 35737953443865) (lf 35737953443865)) (node (lf 1646665) (lf 3187075) (lf 1646665) (lf 1646665))) (node (node (lf 1679533) (lf 123710025212121) (lf 16107044954) (lf 1679533)) (node (lf 10920724719606218145828) (lf 62129856946225) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 136902151184553) (lf 3457321) (lf 136902151184553) (lf 136902151184553)) (node (lf 15906480331) (lf 13422862408) (lf 15906480331) (lf 15906480331))) (node (node (lf 10537345173) (lf 1974505) (lf 10537345173) (lf 10537345173)) (node (lf 15906250925) (lf 141304224653501) (lf 15906250925) (lf 15906250925)) (node (lf 139101174472861) (lf 3342661) (lf 139101174472861) (lf 139101174472861)) (node (lf 12544200349672429617172) (lf 1106004) (lf 12544200349672429617172) (lf 12544200349672429617172))) (node (node (lf 10805813397) (lf 1630363545496281130) (lf 10805813397) (lf 10805813397)) (node (lf 12685090981) (lf 141304358969537) (lf 12685090981) (lf 12685090981)) (node (lf 11806208975238779568160) (lf 3539297) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16711884953) (lf 16644186232) (lf 16711884953) (lf 16711884953)))) (node (node (node (lf 1122439) (lf 69825498701903) (lf 13422461000) (lf 1122439)) (node (lf 11342749859) (lf 16980484269) (lf 11342749859) (lf 11342749859)) (node (lf 12416639145) (lf 3195149) (lf 12416639145) (lf 12416639145)) (node (lf 119310502125765) (lf 3359103) (lf 119310502125765) (lf 119310502125765))) (node (node (lf 1433735) (lf 15906709669) (lf 136354475212896) (lf 1433735)) (node (lf 1400875) (lf 1657386792527724592) (lf 1400875) (lf 1400875)) (node (lf 172627486801946) (lf 3359035) (lf 172627486801946) (lf 172627486801946)) (node (lf 15906611405) (lf 16107217008) (lf 15906611405) (lf 15906611405))) (node (node (lf 30238650343447) (lf 16712081641) (lf 30238650343447) (lf 30238650343447)) (node (lf 11745452199) (lf 139104060407996) (lf 11745452199) (lf 11745452199)) (node (lf 4362592311) (lf 3375445) (lf 4362592311) (lf 4362592311)) (node (lf 66526963769429) (lf 16644104312) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 14832607389) (lf 1071986469458493610) (lf 14832607389) (lf 14832607389)) (node (lf 12617810068) (lf 141304224686273) (lf 12617810068) (lf 12617810068)) (node (lf 9445602264933595545760) (lf 3375473) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1558297154291458074) (lf 123155503644696) (lf 1558297154291458074) (lf 1558297154291458074)))) (node (node (node (lf 40134926082057) (lf 140202833862863) (lf 737364) (lf 40134926082057)) (node (lf 1417381) (lf 62129856929839) (lf 1417381) (lf 1417381)) (node (lf 136901614297257) (lf 3162383) (lf 136901614297257) (lf 136901614297257)) (node (lf 58829979623499) (lf 3473791) (lf 58829979623499) (lf 58829979623499))) (node (node (lf 270353) (lf 15839592612) (lf 138554572243056) (lf 270353)) (node (lf 95669055742114) (lf 1024085) (lf 95669055742114) (lf 95669055742114)) (node (lf 4362575917) (lf 3375425) (lf 4362575917) (lf 4362575917)) (node (lf 13893198023) (lf 17046741118) (lf 13893198023) (lf 13893198023))) (node (node (lf 7969822186296669536392) (lf 16712016073) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 16040452263) (lf 210015244632126) (lf 16040452263) (lf 16040452263)) (node (lf 69823350956087) (lf 3391835) (lf 69823350956087) (lf 69823350956087)) (node (lf 66526426865689) (lf 11275477032) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 14966841503) (lf 68727060930667) (lf 14966841503) (lf 14966841503)) (node (lf 104465954168998) (lf 9482770506746634698944) (lf 104465954168998) (lf 104465954168998)) (node (lf 1613893) (lf 3252619) (lf 1613893) (lf 1613893)) (node (lf 53332555817045) (lf 131952670539816) (lf 53332555817045) (lf 53332555817045))))))
set_option maxRecDepth 524288 in
private def p1095404 : Prog := (q (q (ReplayFast.packedGroup 6 0x54c16a42a18502067c136403b87ba000c01d400f801e0a82147c00f06250836007820c808b003c022428d801e0a3201bc00f006d00d600780348033003c00c4039801e00e200dc00f00350076007801c82f3003c24f414d801e0e3a067c00f06d90336007814c8063003c01840c9801e0c5a059c00f051d01c6007837c808f032405f4017802e0bd41924017801e0bdc0a58037002e01c40918047019e0b4a038c01705ee052c007803701e2033402380b306be0b1c1944017801e052c00b83cf029601c41dd817880e3052c03882d4879f011416943bb824e0c961d9832485ef0bdc0a5829305a5053e007814e86570ba4168414f85f2053a103c44b040e0c0a008c2f5058d003e19583bb0022003c0f7439387260d021d9c2bd06bd022e07483ce8027022c0094167853a0b7a02bc16700ae03f21b7c2eb05a50cae15e83b286530af4192426581d20dca0b7c265059501be037816e851b0a341458030862705440a9803085430b4c168815102a60ca211ac0e9056908ce1f4800306550836001801882c7083416a404982c60a8416f4045852a118a014c233008a01240148234846701140248232829f114c0a7836c802b078c00a41c5821e02140b9418184a208fa045c313030101be187836e80c308fc121825f0309010602081c480bf017c030806f01150f4e090832287a3096423643cf83920ad21e5c24f052608fa1e4c20300c607da0c9c18b0681005600f8193002a06521e3c29b078b094c23643c385120b5a1e0c289048505960b28163089508260a1808502dd08061048200804b000c01243bf80060c92048c091017d0ef620a815708150ede1468242876b007c0ca43af849e08fa1d6c25304810eae0f6846a83df0944120413183de04c200ac17b00290e660e483988753072414e82b08147028c01943a781d205b21d2c0e906e10e5603b820e84bb097411f40e581ca0ad2148c16502c60c1a033c067052104c609882c8838f055c0a1816c838b071c0e28306815302a4126437f82ba0584201437d803a006c126437382ae041c0b640cb84e6032c13d4371810a043c0ba436d85f211fa002c3b700090d7e1d9837c86970eb41b9433d87560dc219cc3bd06d90cae1da835e864b0eec1a5431d877e0cf201ec3af067100ee1d3832a804b0ea41924017874a0c72005c00b002d008e00580228043002c0124013807a004c0104003800600ea002c3d300090df61e7800486e70f240024371878e00121b6c3d900090d7e1e8800486970f5c002433d87b6001219cc3cb00090cae1e18004864b0f14002431d8782001201bc037000900d601a8004803b0074002401b8036001200bc017000900e601c8004803300640024027867a009a189c37f062505f61ca817c811b0e54046404b872a012a18cc39506bd062e1ca833882fb0d2c0be408d86560232025c3250095009e18e802683030c640134015802a062a004c0090301008600380208463097c11841cb85ea0db2075c01108f9014602481ca801b00340284047808e03aa011c0170045009600b8024838300740e0418580220612076c04701d9022e022808a86c30df41b9431f872a0dc2019c31f00650c6e013836106350806100841e894709f415b40ff814e03fa250c44d05be0574201449f84160834018438f81ea03c4039805086430c84008824081bb006c06e426383da098a18fc38f063d0e1e17382e286b70e1c1ad4327870e0c9a24ec2ef0591126e15f83e689330afc1f84353870e0d4a24bc2510491125604e823e87330a741cc848a86f70df41bd449389220fba23bc09d04aa0902228c15d05bd0db60238045024e11421b1c36304510dae1b6836a87330ac41cbc39707320dda113c1c903c2089a117c1ef08ed00a6117802d0052083a021c049008611560c6825903da0672118c1ed059508be1178231092211541f74335870e0cd2248c2bd07cd123e0ae82e0891b03a4159448b853a0b72244c12b058d0d26055824a82d305740b4430f861e0d22243c1c9056d044e08982c2861703ec19a830b073a0b7a242c083060f0c1c019448382ae03ea18ac315004d0c160f583ee80030c14000414d829e053223fc47f0903082c14a82d088ff118c16882d3041a053223ec1b303090d561be835488f709f411e447982ae028407d4477825a0b22191c1ef05950c26019830906450d9e1b381ce88eb03a4058447382360b2a238c14b05a90cb61c3832c88df096c22d446d831a091a1b1c45906c5037606e803a86cf0d6c116830b06cd11ae12c82c484c7098c1624469831a0742198c33107320cfa233c0a107210e161858384865f057c07d4177829604540bb430d865e05b4186834488cb0c341974463852e00c2097c25b025e0b1a1c9c395072511860f582fd85fa0b1222fc251059511760f682c482d3084c170410382d2040a0a6c14d00610d661ca835888b704ac165445987320e5a22bc385070e0de208ec11d058d0cde09382c686230c4419b445584a20b12229c28905a511460a58178889f07ac12b82fb05890e460c6825904950ca60d980308643090411f81b5030907060e080e100750c5e13a827b01aa06bc0184087804e021c18b839106510c1e1908303804e0c1c18b400186060002148c001004e0c0c1c78314851f0a441478030889b058416f444b864200ca224c0a70495) (q (ReplayFast.packedGroup 6 0xc40688060808f011c038829b07a101c602382f308420bd420682f1084a0b9c215845107460c3c215840d02ba02c41fa838f00520ff2037c39708a1011e128804680bf01bc00240438516094401ec23f006f026c001403584a20c8a014c12b01b900160e48004801b00dc01a80390006094c01680a5069204cc13a814b05f211c4169800d005205e201cc19b03a100de0c6803583c20fec21381dd083900960a5812301e2025c001c035007200dc001401d838e0cc40624019833205240538305038201f4080401785da0b12005c1eb02dd001604281e30459000e001801d036e009400c831d0086017c002807101c20a6c129803d03660ce400b829900160e241bd848d011609f4119832b05d205e410582d3030a079a02fc019063a000c00e82a30339006600c80170531006600c8337036e0094088800b0702116402f84508017006419b800b0585010e0db802500320cdc10680030086044414c8105021a040c19e41b78006007402183be8367006415d8336823f0a6c228405f8536072a00bc019066e000c15d8017067100ee0bc82d88033000c00e811e8017000c1af81b30016006401e81dd025a00ea00cc1b300860e42005c1d303660b2400582f3057e0d2a005c1d3000606cc00c800b041a08cc11081d9093a017c01d41b380060ecc19b419783d211a207fc25b01fd03ee0d98075041d020e041806d02e9035e0a184288037035c0ce82570036026c1d782b904c60c8206bc0d704ae006c04d8241058a065c19040d78036026c1d782b901ad03161bf80fa8037095c00d4027869a0d3c01980270376031201fc203007d06560db842682b30814219843903fe10a2071c0e302b20712003c35d06b20d541b28195000e08b205fc28d0486027c04d80bf035a00c20ebc09f047d06d612a8494836310a4202842507fa050c1dd8393059906be12d8488833b093c123419b83be0fd40eb83f681cb0a7c0724199814e0f5a08fc25101c1034e1fe82e7091100a601480d2816b066405a40ff814e047c17b80fe82df0bcc162416382c61092092c26d024a0b7a00dc01b003a092a06fc24b048e037c1554163853a108a070c24b065a091a06ec1ed02dd036606a841703b20fca06ac1d503c60fd2028c19d033606c402840cf881a0fd40848404819b02740b1408184c204ac0da403f810208a201ec0030079001e01f800680ff0be406784810199004e15282ed05c6087c172807f01ba09340e580d904f603840d781a4800f001c009402981aa00a2023c289047a011c11f427981360c92090c1f30241036e04d8320808f0f7c06d804704f10b1e08d82c6841310340548405021208220f3c0d10485079607b804f0265077e0f281df084107861e783f503ce105a092c361073d03e602780f881e7049407941db83c2075c0ed437f86fe0ef21f5c4210392105a00cc01d0031078620b81e10841076e0ed841887d3101415f840887cf111c15f842a87c70a6c25042b1822e03c2062c2b5018a0ac21d2c3f507fa0e9420643db84a60f7a13ac3db04e902a61f1840480e3072c054807087c7055c20640db84e6036c13c43e182c210120e8c43707f60764213407580ea01dc07b40f5823203d200cc01903a10f7e0d5818484eb09d422143dd857a0aec2144275857a10a2070c0e101b209d21edc2bb057e109a1ecc147022a03c20b1c12b01e1033e17c8163019d0c76001831c81e700c40a380f2814b02941df409984aa026419042eb822203a4175436d86f60d54158836d0321004e041808500250f5e12a824880cf018c03343a782220e9a175c1e105d6121a1e7c1df03b60fca1dfc2550495052608b80fe801b01d400640f3809e03ca0a3c149028e00c2047c27b0196023a039c11700e5096612c8010871f03a40e241b7886e07fc2184029805206da189c029062501ce0148072864b00a4192414f8052053a007c029001d0a3e014828e808b00a4022428d80520a32001c029000505e60148178819f00a406740cd80520332011c029004500860148020838300a40e04031805200c2064c0290191034e06980f6866f00a41df41b58052027424a8241036a01ca07ec15f01f902ce01480b304e90096014802485ef00a4080824b066e092205fc27904e6036c05f41bf80520bdc16841a5837e0692106c029041908161008421040a10b21a5c02900060ce219bc07d03810cb606f80438052010a06bc25101230f14190408f81ae0242023c08f008d0a6601480030695072e014800300e1037601480dc8087000c00d4029892600a402140b1825a08c2016c09b029900a6014818f005a0612015c251066d00a6249802b005a0f5c11e83d9079e0a641f5827d0482025401483e908ee072c1ef83e101d2121c1bc832d071e007c08780b0879f0a241e7405b80b6046408043d985260f3a1ebc49104a20fba1e7c49b07e10eee0a18264871f0f74191c12d06450df609480f485d7115c16142cb85d611c2014c02907cd048609082ca86e7007c08784748087010c1f1436d82fe11ea014c02909310d8e14e8450805300a41798492860b0954224402980521244182432985d20b52157c27d055e0b5c09e816c862f02141b1419382ae0dcc0c9813480e703d40788073062d0c9607a80f1047e090403981b5062f03540184313825604b401141b7836e01dc01842f78166) (ReplayFast.packedGroup 6 0x2400d82bd087a00a401e802108360fe41118105024e04ac1ff801f0026103c04281d9088200d424781cd073a0c9c02e403d8012006c01483f903b20afc21f82bd087a00f4220803f081e123c04283a106d608ac0e182310626115201fc12704b100f6173845c806b103c18b848e8053006c00482bd006a10f200dc009057e0af4014801b088500ee033831501460232014c03707950066181816506360cec0a2813700ca0062013c283017209ba00cc31506360a44019833b0176051409a4015803205440a980450029009617c811501e208dc04f803a80330ba4014401582f20caa008c0fb05ad00360a582f905b200740bc400980120f740088425002a103400c8289004a0a540228297084600341c084590006026c1ec8075059610ac1f08166801b0ff4079800c803300ac00483dd002a0064206400d8582003408983f48033052c16b80eb04a600f200ac011084a002400a842107620f941e6841f00320ff408880e9004e094c20b83eb03b60bac161827d07120e2c1bd846506aa0dac11a829b007e093405080af012a031c121817f07be064413981bb08460a04072804303fa089c11682150909010e0088425002a0024013825307d600641fe81110842076c161838906f608d420b82eb053609f423280e907ba0d5401f824d014202bc04a824307be09cc211826901ca0a040bf81910376031c1c6830f0706062c1d883e5079a0b5c157813d02b604e40198083062900fe0c3819102fe00ae01b8242804f009c12580370061009e00c800902d60b041ee8037047e0a54022828f000609e405581e480330024008816b003210ac1ee8255003a009c05081b5052a02740398405021601140348289084609f420f842507620f941e6848306660c7c015809080630634190402b85360a9c122826f04da0a8407080bb0172068403c8306804f027423b8255077e0f5c154832101da02d200cc16b00221094004801508420b041ee82db0602107c0ae8169073a0e7c1d1838506f60c3c00c802b004e0ff2015c11101d208d4161822502e5003e14481bf08a6003c03b80be80330a6c0b1828904e606fc22981ad07290056008842500120f7400a825507fa006409e814b02a2054c2068179008a0cac215815d074e0d0419f818b08b204d422880b7053602cc0b140198012005412a83fd04a600441ee807f081a00a4174842b00320b5c0bc809f01d6090a014c2d305aa0a5c0bc401580120f7400e8179002a0ff40da8295051e0ca4013c00907ba06d4012840d052a02740398405021600442128289084609f4215816302be0c2c0b380a107360c7c13780b7013a024c001401580120f7400e8179002a01fc206401d852e075a00ac01100120f7400a8295051e0064194842a803300241ee828904fa10940b1806f09190056008800907ba08f4195842b05ae0574212800907ba04f414783a703560d0419f818b08b204d422880b7053609dc0b140118012093c1ee829300790026213800900361092004c015002210ac2138009002f07ac00b40138006036c0f683c5031a0a9c0284009802a00442158009055a109c00984230032007420b83ab05ce10a413f804704610076206842107ea02140e480d5003a0d141a3837b06d608ac002821102b20e1c173829b0912022c1fe401d87ea103400e80ff058e0e9417380d6803b103410480a908520e3c0694019802a0c8c213401584a2109a008c42704a2109c0088015082e07b422d4015831e02640014011884e0054005842100220e8c187839f06f60024206801308460a741fe8019080a057c083830b01420e44045841680330f4c1fe800b084210341fa815d071d00562138013084610a413f8011073e0dec00a81eb03da10841d48416802b109c1288013084610a413f8011073e0dec004840d053a116c24683fc80230024206842700260d8c2114009884e004c211801d08560a741f283cd04a2118421080090852049c191827f04620fd420b83eb0022086410b83a906f20ddc1a98459089a01241f4830900320d4400a83fc8023105c13f83990841002600e842b084e094423084210026108c14e83b107ca0f3417a8011025e0eac098811d083e04141fe841707d60fd406c84050426122c1ce839b073e0e8419a8353063e0dec1b6836b00ae0ed415080e5007e009c0bd8008803b109c177802a8027020400e8417008600c4009814707fa094400d802907d2046c1638325012a01841528247049206940474061884a1034214842b05fe01f409083f4805300c40218013028e10a400d842507fa103408383bb06860cfc19a84590906028424b829b054a1144215401d84be00741188031002603bc038823f04fa011a00ec0310086004c0a3840d00520ff405883f5021e097c21481f1002e11cc162842b003a1012009c061012e004c0f8846f00c2025c009825f03e2005c1fe8061012e004c0f8803104be0bf4206842908e61014067842b058a007617d842501d20eec00e833f014211641f18496812f01840f9812d08bd004e0308097002610aa04bc061089e109420b8031019a0ff41fa8043012e02540c281ee812f10a4128807d08c2103203ec10f01d2050c0ae830d06e5018601b807100c209f40c04071850e0972030c03101e2011e08d812708521034210812b040206c2018c043008e0a2422982d100ee))) (q (ReplayFast.packedGroup 5 0x54222800f08760a74120802502ce04941cd80010861003600482bd001609d400d8015088a05740b080250822101c006814b022a08ec078401b8036002c00482bd086209d40bf801d0026002415e800b04ea0054222800f08760a741ea83b907da1144092839b05060a0418c831f04e202ec01081fb03f2087410d82068043002c00482bd001e10ec0098275002a111414e831f04e202ec05e83d507720fb4156806500c6019c18a817d0066061c0dc8189083a094c06f401b8016002415e8431002609d400a8445001e10ec14e83d507720fb40d181a1033e008400d8095013a08e4200800d08220574228839b03160c7c0138029026a04ec0368065007500a60098009057a002c13a8015088a003c21d829d08a20e7c1bd80e904d60aca00dc00b00120af42188021001e10ec0cf81a304ea006c0bc8013002a111414e83d507720fb411f802502ce0e6c0c5831f004e00a405e8067004604da012c015088a05740b08411080e052c0124029801609d409a8023827a0b5a010c00b00120af4007843b002609d400a8445053a09f4022823b00020e6c228801d80fe1042000c0690016002415e800f0876067c0d081a3002609d400a8445053a0f541dc83ed06320c7c013826f062a02f405d800100ce00cc10e81f7039a012c02a805907f6101c02780f48037002c13a801d04a600bc0c2400f80120af40058275002a11141338289029e104400783c302f210c4060809f003a0edc00d8021036a1002010c01301d2002415e800b07720fb415f815d08a20e6c1cf818b06f6123415a81a9050a0dd418d814100c604da00dc29b07b6032a007c00b00120af413a814f082200542228013027a054c0ae800f07f6006c20080e9021e05b41a0833f0316116409a8451016e0a6c064401b801609d414481b4801f002c00482bd04ea053c2088015088a003c0a98013002e101c01084010252006a010c13d01d209940c9833f016e116408f80c8802f000c055805a801700a40588009057e002c014825f04620414093811b08260fa4010801707ce057c011805301fa0cd41ce83c705bd008e0af8023066a0e741708211032d008e233832e804300a4040802300260ab4010402984a200a2005c251001600a606d80028017004c156825f0462002c189802183da097c22a818d078a06f4028401f8736062c18c831f079207d401382a10342006200dc09d036a011416780f88027002415f82bd003610f421f8013086a0944005401380120afc00d843f057a10f400f842f0426004c22082e7045d004e111821308820b9c0d7802304a2004a00fc01b00120af421e82510052007c0168002803f) (q (ReplayFast.packedGroup 4 0xdec251400780120af400580130002000c01b80f701e2046401c83fb009a0654208843706860d1c1ad836b039e00140bf83ad0839000e0058275000200dc007804500060044121400380120af40058407082209d40ab828f034e04f40098001006e06540078045086e090c0bf81830006107400a83fb000e100407481070326099405b834301260cd423c40078012002c15e8001086e075400981c9032a104401b80ad06fa01340e7835706ba001c188837b01ce04d406182b6802b0214084805e801f00dc007800304aa00c4052400f801600dc13a800f02660532007c153009e03da006c0130016002415e8001086e0f541dc83ed057e07fc109801f05b90006006801300120af40058275002a1114007843b053a088c000823d0486009404e809f080205e40b3839b073e0e8c0c5831f06f60c3c0138019082212341408023002603a400482bd00160ee41f6813702da05c4087806b00f6021a00cc14b05f20b62000c00b00120af413a8015088a09f4022806900020274200801902aa05740b08411080e0be404481768033004c00482bd001609d400a8445001e10ec14e8167024a0e6c1cf818b063e0dec013848d0016002415e800f087609d400a844507aa0ee41f682bf086206840cf80188003002c13a804504fa00340098009057a) (ReplayFast.packedGroup 3 0xb04ea000c0a580370002001414480110781001600482bd001600dc13a843b000e002c13a800302960dbc001816b00120af40058013088a0a740024007808a01d4009800b00120af421d827500060b2c222829d02d6001600684308007002c00482bd04ea000c0098001006e06540038153008a0a3c00b8437082204f41fd80050802045c0a6400581d20dc41a3836b000a10740c18242800f002415e800b000600040098195082200dc21b83d507720ac407b80f108020134082811901d20fec01c8085000e0e3c0ba80e302b604fc0a0804106ce08b40bf83690056))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1095404 : (runProg 5 (evenMask 217) (s1095404,get4 s1095404 0) p1095404).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h29 h52 h58 h64 h90 h105 h107 h114 h115 h122
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u93 := (R u29 Z1428 29)
  have u41 := (R u105 Z2064 105)
  have u43 := (R u107 Z2170 107)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u106 := (R u121 (R u107 (R u105 Z2093 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2102 105) 107) 121)
  have u97 := (R u121 (R u107 (R u105 Z2104 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2106 105) 107) 121)
  have good : Claims4 f s1095404 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2332,Z4045,(R (R u1 Z18 1) u5 5)⟩,⟨Z752,Z2756,Z752,Z752⟩,⟨(R (R Z1372 u89 89) u123 123),Z3315,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,⟨(R Z1718 u50 50),Z3858,(R Z1718 u50 50),(R Z1718 u50 50)⟩⟩,⟨⟨Z162,(R Z2432 u109 109),(R Z4115 u106 106),Z162⟩,⟨Z898,Z2815,Z898,Z898⟩,⟨Z1411,Z3384,Z1411,Z1411⟩,⟨Z1866,Z3885,Z1866,Z1866⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R u114 (R Z2591 u113 113) 114) u122 122),Z4164,(R u7 (R u6 Z319 6) 7)⟩,⟨Z1057,Z3052,Z1057,Z1057⟩,⟨(R u29 Z1484 29),Z3615,(R u29 Z1484 29),(R u29 Z1484 29)⟩,⟨(R u71 Z2003 71),Z3942,(R u71 Z2003 71),(R u71 Z2003 71)⟩⟩,⟨⟨Z578,(R u114 Z2688 114),Z578,Z578⟩,⟨(R u71 Z1156 71),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u71 Z1156 71),(R u71 Z1156 71)⟩,⟨(R u29 Z1547 29),Z3756,(R u29 Z1547 29),(R u29 Z1547 29)⟩,⟨Z2240,Z3990,Z2240,Z2240⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2341,Z4075,(R u6 (R u1 Z42 1) 6)⟩,⟨Z781,(R u114 Z2784 114),Z781,Z781⟩,⟨Z1381,Z3328,Z1381,Z1381⟩,⟨Z1747,Z3862,Z1747,Z1747⟩⟩,⟨⟨(R u70 Z271 70),(R Z2458 u64 64),(R Z4121 u106 106),(R u70 Z271 70)⟩,⟨(R u115 Z937 115),(R u115 Z2850 115),(R u115 Z937 115),(R u115 Z937 115)⟩,⟨(R u90 Z1415 90),Z3470,(R u90 Z1415 90),(R u90 Z1415 90)⟩,⟨(R u6 Z1921 6),Z3906,(R u6 Z1921 6),(R u6 Z1921 6)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R u115 (R Z2642 u113 113) 115) u123 123),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1089 70),(R (R Z3101 u122 122) u123 123),(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨(R u90 Z1519 90),Z3619,(R u90 Z1519 90),(R u90 Z1519 90)⟩,⟨Z2028,Z3954,Z2028,Z2028⟩⟩,⟨⟨Z633,Z2704,Z633,Z633⟩,⟨Z1181,Z3293,Z1181,Z1181⟩,⟨Z1567,Z3761,Z1567,Z1567⟩,⟨(R u107 Z2254 107),Z4000,(R u107 Z2254 107),(R u107 Z2254 107)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2382,Z4099,(R u70 (R u65 Z68 65) 70)⟩,⟨(R u65 Z830 65),Z2788,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1393,Z3341,Z1393,Z1393⟩,⟨(R Z1820 u52 52),Z3868,(R Z1820 u52 52),(R Z1820 u52 52)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z2464,(R Z4137 u109 109),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z977 u52 52),(R (R Z2880 u52 52) u64 64),(R Z977 u52 52),(R Z977 u52 52)⟩,⟨Z1420,Z3572,Z1420,Z1420⟩,⟨(R u70 Z1944 70),(R Z3917 u106 106),(R u70 Z1944 70),(R u70 Z1944 70)⟩⟩,⟨⟨(R (R Z469 u73 73) u106 106),(R u115 (R u114 Z2675 114) 115),(R (R Z469 u73 73) u106 106),(R (R Z469 u73 73) u106 106)⟩,⟨(R u70 Z1100 70),(R (R Z3205 u122 122) u125 125),(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨(R u90 Z1525 90),Z3651,(R u90 Z1525 90),(R u90 Z1525 90)⟩,⟨(R (R u107 Z2221 107) u123 123),Z3964,(R (R u107 Z2221 107) u123 123),(R (R u107 Z2221 107) u123 123)⟩⟩,⟨⟨(R u70 Z674 70),(R (R Z2726 u49 49) u61 61),(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R (R u90 (R Z1317 u89 89) 90) u122 122),Z3301,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R (R u90 (R Z1317 u89 89) 90) u122 122)⟩,⟨(R Z1611 u64 64),Z3803,(R Z1611 u64 64),(R Z1611 u64 64)⟩,⟨Z2266,Z4012,Z2266,Z2266⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2392,Z4105,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u114 Z875 114),Z2803,(R u114 Z875 114),(R u114 Z875 114)⟩,⟨(R u90 Z1404 90),Z3375,(R u90 Z1404 90),(R u90 Z1404 90)⟩,⟨Z1829,Z3881,Z1829,Z1829⟩⟩,⟨⟨(R u71 Z310 71),(R u114 Z2583 114),Z4145,(R u71 Z310 71)⟩,⟨(R u29 Z1013 29),Z2887,(R u29 Z1013 29),(R u29 Z1013 29)⟩,⟨(R (R u29 (R Z1453 u25 25) 29) u61 61),Z3591,(R (R u29 (R Z1453 u25 25) 29) u61 61),(R (R u29 (R Z1453 u25 25) 29) u61 61)⟩,⟨Z1958,Z3933,Z1958,Z1958⟩⟩,⟨⟨Z486,(R u115 Z2681 115),Z486,Z486⟩,⟨(R u71 Z1150 71),(R Z3210 u122 122),(R u71 Z1150 71),(R u71 Z1150 71)⟩,⟨(R u29 Z1536 29),Z3708,(R u29 Z1536 29),(R u29 Z1536 29)⟩,⟨Z2236,Z3976,Z2236,Z2236⟩⟩,⟨⟨Z686,(R (R Z2751 u113 113) u125 125),Z686,Z686⟩,⟨(R (R u90 Z1321 90) u122 122),Z3306,(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,⟨Z1639,Z3828,Z1639,Z1639⟩,⟨(R (R Z2301 u41 41) u61 61),Z4028,(R (R Z2301 u41 41) u61 61),(R (R Z2301 u41 41) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2333,Z4064,(R u65 Z26 65)⟩,⟨Z755,Z2757,Z755,Z755⟩,⟨(R Z1373 u123 123),Z3317,(R Z1373 u123 123),(R Z1373 u123 123)⟩,⟨(R u114 Z1731 114),Z3859,(R u114 Z1731 114),(R u114 Z1731 114)⟩⟩,⟨⟨Z188,Z2435,(R Z4118 u106 106),Z188⟩,⟨Z899,(R u115 Z2837 115),Z899,Z899⟩,⟨(R u90 Z1412 90),Z3390,(R u90 Z1412 90),(R u90 Z1412 90)⟩,⟨Z1869,Z3886,Z1869,Z1869⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R u114 (R Z2592 u113 113) 114) u122 122),Z4165,(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1067 6),(R (R (R Z3077 u52 52) u59 59) u64 64),(R u6 Z1067 6),(R u6 Z1067 6)⟩,⟨(R u29 Z1485 29),Z3616,(R u29 Z1485 29),(R u29 Z1485 29)⟩,⟨Z2011,Z3944,Z2011,Z2011⟩⟩,⟨⟨(R u29 Z590 29),Z2690,(R u29 Z590 29),(R u29 Z590 29)⟩,⟨Z1168,(R (R Z3258 u123 123) u125 125),Z1168,Z1168⟩,⟨(R u29 Z1549 29),Z3758,(R u29 Z1549 29),(R u29 Z1549 29)⟩,⟨Z2241,Z3992,Z2241,Z2241⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2369,Z4076,(R u70 (R u65 Z62 65) 70)⟩,⟨Z789,(R u114 Z2785 114),Z789,Z789⟩,⟨Z1382,Z3333,Z1382,Z1382⟩,⟨(R (R Z1772 u43 43) u51 51),Z3863,(R (R Z1772 u43 43) u51 51),(R (R Z1772 u43 43) u51 51)⟩⟩,⟨⟨(R u70 Z272 70),(R Z2460 u64 64),(R Z4122 u106 106),(R u70 Z272 70)⟩,⟨(R u115 Z939 115),Z2856,(R u115 Z939 115),(R u115 Z939 115)⟩,⟨(R u90 Z1416 90),Z3479,(R u90 Z1416 90),(R u90 Z1416 90)⟩,⟨(R u70 Z1938 70),Z3910,(R u70 Z1938 70),(R u70 Z1938 70)⟩⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R (R u115 (R Z2644 u113 113) 115) u123 123),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u70 Z1093 70),(R (R Z3102 u122 122) u123 123),(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨(R u90 Z1520 90),Z3623,(R u90 Z1520 90),(R u90 Z1520 90)⟩,⟨Z2061,Z3956,Z2061,Z2061⟩⟩,⟨⟨(R u6 Z635 6),Z2710,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1212,Z3294,Z1212,Z1212⟩,⟨Z1587,Z3762,Z1587,Z1587⟩,⟨(R u107 Z2255 107),Z4008,(R u107 Z2255 107),(R u107 Z2255 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2385,Z4100,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z840 u89 89) u113 113),(R u114 Z2790 114),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1395,Z3353,Z1395,Z1395⟩,⟨(R Z1824 u52 52),Z3874,(R Z1824 u52 52),(R Z1824 u52 52)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2486,(R Z4138 u109 109),(R u7 (R Z298 u5 5) 7)⟩,⟨Z990,(R (R Z2881 u52 52) u64 64),Z990,Z990⟩,⟨Z1426,Z3574,Z1426,Z1426⟩,⟨(R u70 Z1949 70),(R Z3918 u106 106),(R u70 Z1949 70),(R u70 Z1949 70)⟩⟩,⟨⟨Z474,(R u115 (R u114 Z2676 114) 115),Z474,Z474⟩,⟨(R u70 Z1102 70),(R (R Z3206 u122 122) u125 125),(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨(R u90 Z1526 90),Z3654,(R u90 Z1526 90),(R u90 Z1526 90)⟩,⟨Z2223,Z3972,Z2223,Z2223⟩⟩,⟨⟨(R u70 Z676 70),(R (R Z2747 u113 113) u125 125),(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R u90 (R Z1318 u89 89) 90) u122 122),Z3302,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R (R u90 (R Z1318 u89 89) 90) u122 122)⟩,⟨(R Z1612 u64 64),Z3806,(R Z1612 u64 64),(R Z1612 u64 64)⟩,⟨Z2268,Z4020,Z2268,Z2268⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2396,Z4109,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u114 (R u90 Z880 90) 114),Z2806,(R u114 (R u90 Z880 90) 114),(R u114 (R u90 Z880 90) 114)⟩,⟨(R u90 Z1405 90),Z3378,(R u90 Z1405 90),(R u90 Z1405 90)⟩,⟨Z1849,Z3882,Z1849,Z1849⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u114 Z2586 114),Z4159,(R u71 (R Z314 u69 69) 71)⟩,⟨(R u29 Z1019 29),(R u58 (R u57 Z2947 57) 58),(R u29 Z1019 29),(R u29 Z1019 29)⟩,⟨(R (R u29 (R Z1454 u25 25) 29) u61 61),Z3603,(R (R u29 (R Z1454 u25 25) 29) u61 61),(R (R u29 (R Z1454 u25 25) 29) u61 61)⟩,⟨(R u7 Z1977 7),Z3934,(R u7 Z1977 7),(R u7 Z1977 7)⟩⟩,⟨⟨(R u107 Z510 107),(R u115 Z2682 115),(R u107 Z510 107),(R u107 Z510 107)⟩,⟨(R u71 Z1152 71),Z3211,(R u71 Z1152 71),(R u71 Z1152 71)⟩,⟨(R u29 Z1537 29),Z3710,(R u29 Z1537 29),(R u29 Z1537 29)⟩,⟨Z2237,Z3978,Z2237,Z2237⟩⟩,⟨⟨(R u7 Z688 7),(R (R Z2752 u113 113) u125 125),(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R (R Z1344 u25 25) u59 59),Z3307,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,⟨(R u1 Z1644 1),Z3829,(R u1 Z1644 1),(R u1 Z1644 1)⟩,⟨(R (R Z2302 u41 41) u61 61),Z4029,(R (R Z2302 u41 41) u61 61),(R (R Z2302 u41 41) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z2335,(R Z4066 u106 106),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,⟨Z758,(R Z2778 u50 50),Z758,Z758⟩,⟨Z1375,Z3318,Z1375,Z1375⟩,⟨(R (R Z1741 u97 97) u106 106),Z3860,(R (R Z1741 u97 97) u106 106),(R (R Z1741 u97 97) u106 106)⟩⟩,⟨⟨Z189,Z2453,(R Z4119 u106 106),Z189⟩,⟨(R u115 Z928 115),(R u115 Z2843 115),(R u115 Z928 115),(R u115 Z928 115)⟩,⟨(R u90 Z1413 90),Z3403,(R u90 Z1413 90),(R u90 Z1413 90)⟩,⟨(R (R (R Z1900 u69 69) u97 97) u109 109),Z3902,(R (R (R Z1900 u69 69) u97 97) u109 109),(R (R (R Z1900 u69 69) u97 97) u109 109)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u115 Z2639 115),Z4166,(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1073 6),(R (R Z3099 u122 122) u123 123),(R u6 Z1073 6),(R u6 Z1073 6)⟩,⟨(R Z1507 u26 26),Z3617,(R Z1507 u26 26),(R Z1507 u26 26)⟩,⟨Z2019,Z3946,Z2019,Z2019⟩⟩,⟨⟨(R u29 Z596 29),Z2693,(R u29 Z596 29),(R u29 Z596 29)⟩,⟨Z1170,(R (R Z3259 u123 123) u125 125),Z1170,Z1170⟩,⟨(R u29 Z1550 29),Z3759,(R u29 Z1550 29),(R u29 Z1550 29)⟩,⟨Z2242,(R Z3993 u106 106),Z2242,Z2242⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2371,(R Z4091 u106 106),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z814 u25 25) u49 49),(R u114 Z2786 114),(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1384,Z3335,Z1384,Z1384⟩,⟨(R u115 (R u107 Z1780 107) 115),Z3864,(R u115 (R u107 Z1780 107) 115),(R u115 (R u107 Z1780 107) 115)⟩⟩,⟨⟨(R u70 Z273 70),(R Z2461 u64 64),(R Z4132 u109 109),(R u70 Z273 70)⟩,⟨Z951,Z2859,Z951,Z951⟩,⟨(R u90 Z1417 90),Z3510,(R u90 Z1417 90),(R u90 Z1417 90)⟩,⟨(R u70 Z1940 70),Z3914,(R u70 Z1940 70),(R u70 Z1940 70)⟩⟩,⟨⟨Z421,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z421,Z421⟩,⟨(R u70 Z1095 70),(R (R Z3182 u61 61) u64 64),(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨Z1522,Z3632,Z1522,Z1522⟩,⟨(R u58 Z2136 58),(R Z3957 u106 106),(R u58 Z2136 58),(R u58 Z2136 58)⟩⟩,⟨⟨(R u6 Z641 6),(R (R Z2721 u49 49) u61 61),(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1213,Z3296,Z1213,Z1213⟩,⟨(R Z1609 u64 64),Z3763,(R Z1609 u64 64),(R Z1609 u64 64)⟩,⟨(R u107 Z2257 107),Z4009,(R u107 Z2257 107),(R u107 Z2257 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2386,Z4101,(R u7 (R u1 Z101 1) 7)⟩,⟨Z845,(R u114 Z2796 114),Z845,Z845⟩,⟨(R u90 Z1402 90),Z3372,(R u90 Z1402 90),(R u90 Z1402 90)⟩,⟨(R Z1825 u52 52),Z3875,(R Z1825 u52 52),(R Z1825 u52 52)⟩⟩,⟨⟨(R u71 Z308 71),Z2487,Z4143,(R u71 Z308 71)⟩,⟨Z1000,(R (R Z2884 u52 52) u64 64),Z1000,Z1000⟩,⟨(R (R u29 (R Z1450 u25 25) 29) u61 61),Z3575,(R (R u29 (R Z1450 u25 25) 29) u61 61),(R (R u29 (R Z1450 u25 25) 29) u61 61)⟩,⟨(R u70 Z1950 70),Z3924,(R u70 Z1950 70),(R u70 Z1950 70)⟩⟩,⟨⟨Z475,(R u115 (R u114 Z2677 114) 115),Z475,Z475⟩,⟨(R u70 Z1103 70),(R (R Z3207 u122 122) u125 125),(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨Z1534,Z3656,Z1534,Z1534⟩,⟨Z2234,Z3973,Z2234,Z2234⟩⟩,⟨⟨(R u70 Z677 70),(R (R Z2748 u113 113) u125 125),(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R u90 (R Z1319 u89 89) 90) u122 122),Z3303,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R (R u90 (R Z1319 u89 89) 90) u122 122)⟩,⟨(R Z1613 u64 64),Z3816,(R Z1613 u64 64),(R Z1613 u64 64)⟩,⟨(R (R Z2297 u41 41) u61 61),(R Z4021 u106 106),(R (R Z2297 u41 41) u61 61),(R (R Z2297 u41 41) u61 61)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2398,Z4110,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u114 (R u90 Z886 90) 114),Z2808,(R u114 (R u90 Z886 90) 114),(R u114 (R u90 Z886 90) 114)⟩,⟨Z1408,Z3380,Z1408,Z1408⟩,⟨Z1850,Z3883,Z1850,Z1850⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R u114 (R Z2588 u113 113) 114) u122 122),Z4162,(R u7 (R u6 Z316 6) 7)⟩,⟨(R u29 Z1022 29),(R u58 (R u57 Z2949 57) 58),(R u29 Z1022 29),(R u29 Z1022 29)⟩,⟨Z1481,Z3613,Z1481,Z1481⟩,⟨(R u71 Z1994 71),Z3936,(R u71 Z1994 71),(R u71 Z1994 71)⟩⟩,⟨⟨Z553,(R u114 Z2684 114),Z553,Z553⟩,⟨(R u71 Z1153 71),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u71 Z1153 71),(R u71 Z1153 71)⟩,⟨(R u29 Z1538 29),Z3712,(R u29 Z1538 29),(R u29 Z1538 29)⟩,⟨Z2238,Z3980,Z2238,Z2238⟩⟩,⟨⟨(R u71 Z729 71),Z2753,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R (R Z1345 u25 25) u59 59),Z3309,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,⟨(R (R Z1661 u41 41) u49 49),Z3830,(R (R Z1661 u41 41) u49 49),(R (R Z1661 u41 41) u49 49)⟩,⟨Z2329,(R Z4037 u106 106),Z2329,Z2329⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2336,Z4074,(R u6 (R u1 Z36 1) 6)⟩,⟨Z761,(R u114 Z2780 114),Z761,Z761⟩,⟨Z1380,Z3320,Z1380,Z1380⟩,⟨Z1746,Z3861,Z1746,Z1746⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R Z2456 u64 64),(R Z4120 u106 106),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u115 Z933 115),(R u115 Z2849 115),(R u115 Z933 115),(R u115 Z933 115)⟩,⟨(R u90 Z1414 90),Z3434,(R u90 Z1414 90),(R u90 Z1414 90)⟩,⟨Z1905,Z3904,Z1905,Z1905⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R u115 (R Z2641 u113 113) 115) u123 123),Z4167,(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1076 6),(R (R Z3100 u122 122) u123 123),(R u6 Z1076 6),(R u6 Z1076 6)⟩,⟨(R u90 Z1518 90),Z3618,(R u90 Z1518 90),(R u90 Z1518 90)⟩,⟨Z2025,Z3950,Z2025,Z2025⟩⟩,⟨⟨(R u29 Z599 29),Z2700,(R u29 Z599 29),(R u29 Z599 29)⟩,⟨Z1178,Z3291,Z1178,Z1178⟩,⟨Z1553,Z3760,Z1553,Z1553⟩,⟨Z2243,(R Z3994 u106 106),Z2243,Z2243⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z2377 u106 106) u109 109),Z4098,(R u70 (R u65 Z67 65) 70)⟩,⟨(R u65 Z824 65),Z2787,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1392,Z3339,Z1392,Z1392⟩,⟨Z1799,Z3866,Z1799,Z1799⟩⟩,⟨⟨(R u70 Z279 70),Z2462,(R Z4136 u109 109),(R u70 Z279 70)⟩,⟨(R Z973 u52 52),Z2863,(R Z973 u52 52),(R Z973 u52 52)⟩,⟨Z1419,Z3512,Z1419,Z1419⟩,⟨(R u70 Z1941 70),Z3916,(R u70 Z1941 70),(R u70 Z1941 70)⟩⟩,⟨⟨(R u90 Z459 90),(R u115 (R u114 Z2674 114) 115),(R u90 Z459 90),(R u90 Z459 90)⟩,⟨(R u70 Z1099 70),Z3199,(R u70 Z1099 70),(R u70 Z1099 70)⟩,⟨Z1523,Z3641,Z1523,Z1523⟩,⟨(R Z2139 u41 41),(R Z3958 u106 106),(R Z2139 u41 41),(R Z2139 u41 41)⟩⟩,⟨⟨(R u70 Z670 70),(R (R Z2722 u49 49) u61 61),(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u90 Z1306 90),Z3297,(R u90 Z1306 90),(R u90 Z1306 90)⟩,⟨(R Z1610 u64 64),Z3764,(R Z1610 u64 64),(R Z1610 u64 64)⟩,⟨(R u107 Z2259 107),Z4010,(R u107 Z2259 107),(R u107 Z2259 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2390,(R Z4102 u106 106),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u90 Z873 90),(R u114 Z2797 114),(R u90 Z873 90),(R u90 Z873 90)⟩,⟨(R u90 Z1403 90),Z3373,(R u90 Z1403 90),(R u90 Z1403 90)⟩,⟨Z1827,Z3880,Z1827,Z1827⟩⟩,⟨⟨(R u71 Z309 71),(R u114 Z2580 114),Z4144,(R u71 Z309 71)⟩,⟨Z1004,(R (R Z2885 u52 52) u64 64),Z1004,Z1004⟩,⟨(R (R u29 (R Z1451 u25 25) 29) u61 61),Z3589,(R (R u29 (R Z1451 u25 25) 29) u61 61),(R (R u29 (R Z1451 u25 25) 29) u61 61)⟩,⟨(R u70 Z1951 70),Z3932,(R u70 Z1951 70),(R u70 Z1951 70)⟩⟩,⟨⟨Z480,(R u115 Z2678 115),Z480,Z480⟩,⟨(R u71 Z1148 71),(R (R Z3209 u122 122) u125 125),(R u71 Z1148 71),(R u71 Z1148 71)⟩,⟨(R u29 Z1535 29),Z3707,(R u29 Z1535 29),(R u29 Z1535 29)⟩,⟨Z2235,Z3974,Z2235,Z2235⟩⟩,⟨⟨(R u70 Z679 70),(R Z2749 u113 113),(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R u90 (R Z1320 u89 89) 90) u122 122),Z3305,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R (R u90 (R Z1320 u89 89) 90) u122 122)⟩,⟨Z1636,Z3826,Z1636,Z1636⟩,⟨(R (R Z2299 u41 41) u61 61),Z4024,(R (R Z2299 u41 41) u61 61),(R (R Z2299 u41 41) u61 61)⟩⟩⟩,⟨⟨⟨Z161,Z2416,(R (R Z4114 u106 106) u109 109),Z161⟩,⟨(R u114 (R u90 Z889 90) 114),Z2810,(R u114 (R u90 Z889 90) 114),(R u114 (R u90 Z889 90) 114)⟩,⟨Z1410,Z3382,Z1410,Z1410⟩,⟨Z1860,Z3884,Z1860,Z1860⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R u114 (R Z2589 u113 113) 114) u122 122),Z4163,(R u7 (R u6 Z317 6) 7)⟩,⟨(R (R Z1051 u69 69) u93 93),(R u58 (R u57 Z2952 57) 58),(R (R Z1051 u69 69) u93 93),(R (R Z1051 u69 69) u93 93)⟩,⟨(R u29 Z1483 29),Z3614,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u71 Z1997 71),Z3938,(R u71 Z1997 71),(R u71 Z1997 71)⟩⟩,⟨⟨Z577,(R u114 Z2687 114),Z577,Z577⟩,⟨(R u71 Z1155 71),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u71 Z1155 71),(R u71 Z1155 71)⟩,⟨Z1541,Z3735,Z1541,Z1541⟩,⟨Z2239,Z3982,Z2239,Z2239⟩⟩,⟨⟨(R u71 Z732 71),Z2755,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R (R Z1370 u89 89) u123 123),Z3314,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,⟨Z1693,Z3854,Z1693,Z1693⟩,⟨Z2330,Z4044,Z2330,Z2330⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1095404 ok1095404)
