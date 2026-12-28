import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2476951 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244383) (lf 155653) (lf 155653)) (lf 128104447402149) (lf 55531042054213) (lf 8781713157805590528170)) (node (node (lf 1433745) (lf 12886007872) (lf 1433745) (lf 1433745)) (lf 1450033) (lf 14966989007) (lf 16040943791)) (node (node (lf 17593863929864) (lf 11274977320) (lf 17593863929864) (lf 17593863929864)) (lf 105015777091735) (lf 9224362949183415074970) (lf 16980599003)) (node (node (lf 1335331) (lf 131957099724906) (lf 1335331) (lf 1335331)) (lf 4228309023) (lf 15369789635) (lf 3211529))) (node (node (node (lf 73733) (lf 1105925) (lf 73733) (lf 73733)) (lf 128654538801323) (lf 43985364631620) (lf 62129722662957)) (node (node (lf 1450129) (lf 16912539772) (lf 1450129) (lf 1450129)) (lf 106114751766697) (lf 16174948559) (lf 132507192107217)) (node (node (lf 6241361947) (lf 12080578612) (lf 6241361947) (lf 6241361947)) (lf 4228358187) (lf 139103053766813) (lf 139105067049149)) (node (lf 55528088969251) (lf 1144019871287591070) (lf 59380406452260) (lf 3162391))) (node (node (node (lf 1630343) (lf 12885991488) (lf 1630343) (lf 1630343)) (lf 11611234469) (lf 129207314800843) (lf 139104127639757)) (node (node (lf 12013756563) (lf 1187924) (lf 12013756563) (lf 12013756563)) (lf 12282405043) (lf 46734814781461) (lf 974931)) (node (node (lf 8117414157133615939732) (lf 125357211287616) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4094074925) (lf 17114587343) (lf 141304358985951)) (node (lf 125906229469349) (lf 141300197744817) (lf 16040878247) (lf 3309861))) (node (node (node (lf 1286277) (lf 16912523388) (lf 1286277) (lf 1286277)) (lf 4228243499) (lf 14027432133) (lf 69826572574799)) (node (node (lf 17044108140563) (lf 12080021528) (lf 17044108140563) (lf 17044108140563)) (lf 103915996995749) (lf 122059885166742) (lf 8523817079)) (node (node (lf 10671579287) (lf 15704342612) (lf 10671579287) (lf 10671579287)) (lf 139101174472861) (lf 1810641) (lf 141304358904001)) (node (lf 11745435815) (lf 13356277955) (lf 59930565173323) (lf 3342661)))) (node (node (node (node (lf 9518817198302440767492) (lf 3228003) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6789194545579406164104) (lf 112163408068740) (lf 1941613)) (node (node (lf 1695879) (lf 1106004) (lf 1695879) (lf 1695879)) (lf 62126769446959) (lf 16040714443) (lf 17114718383)) (node (node (lf 6107127827) (lf 131952670539816) (lf 6107127827) (lf 6107127827)) (lf 855785096552530086) (lf 68725718605909) (lf 1144052860663447770)) (node (node (lf 6644080675) (lf 16107110512) (lf 6644080675) (lf 6644080675)) (lf 69823216672815) (lf 1859747) (lf 3260685))) (node (node (node (lf 1122437) (lf 1187845) (lf 1122437) (lf 1122437)) (lf 3288703019) (lf 43985364615176) (lf 68726792429613)) (node (node (lf 1812111379) (lf 1187864) (lf 1812111379) (lf 1812111379)) (lf 8855234388183685070992) (lf 6107603027) (lf 132507192074417)) (node (node (lf 4093878293) (lf 12214403126) (lf 4093878293) (lf 4093878293)) (lf 3422904347) (lf 1826911) (lf 1153060609606910140)) (node (lf 55528894308389) (lf 35738289143856) (lf 130307497435301) (lf 3162395))) (node (node (node (lf 79791760605864921497911300) (lf 1089620) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12685025453) (lf 1679437) (lf 132507057823917)) (node (node (lf 46730922074131) (lf 15302008932) (lf 46730922074131) (lf 46730922074131)) (lf 12282388627) (lf 46734747664404) (lf 1007667)) (node (node (lf 4228128799) (lf 138551351017536) (lf 4228128799) (lf 4228128799)) (lf 8389107741) (lf 14967070879) (lf 140204578824415)) (node (lf 8412526037914533249156) (lf 106115557105825) (lf 130857454813350) (lf 3309863))) (node (node (node (lf 1679517) (lf 1187847) (lf 1679517) (lf 1679517)) (lf 7449600047) (lf 15906611405) (lf 13503521126143666798638)) (node (node (lf 10256524826167014998022) (lf 688152) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 828761849185206420) (lf 52232909905995) (lf 8523849851)) (node (node (lf 14966579351) (lf 17046683732) (lf 14966579351) (lf 14966579351)) (lf 1135012671898615964) (lf 2105553) (lf 17249050817)) (node (lf 12282355879) (lf 13624729795) (lf 61030076604459) (lf 3342663)))) (node (node (node (node (lf 1204359) (lf 3211631) (lf 1204359) (lf 1204359)) (lf 8560118009301034107016) (lf 125358017388676) (lf 62129722712109)) (node (node (lf 927837191354318982) (lf 15301927012) (lf 927837191354318982) (lf 927837191354318982)) (lf 62126769446953) (lf 8781650092566125297862) (lf 62129856946225)) (node (node (lf 120407060603027) (lf 100067638165556) (lf 120407060603027) (lf 120407060603027)) (lf 855784546461073558) (lf 68725718556749) (lf 68726792364093)) (node (node (lf 6644129827) (lf 17046683768) (lf 6644129827) (lf 6644129827)) (lf 140200686117047) (lf 59930162520133) (lf 3211535))) (node (node (node (lf 1105927) (lf 1089560) (lf 1105927) (lf 1105927)) (lf 3288703013) (lf 58829979607107) (lf 110016824881924623227781164)) (node (node (lf 5570224147) (lf 12080783412) (lf 5570224147) (lf 5570224147)) (lf 434227) (lf 6107586579) (lf 9445818464107210014928)) (node (node (lf 12684861595) (lf 128655075131446) (lf 12684861595) (lf 12684861595)) (lf 549473243426537498) (lf 1576329145188204574) (lf 1153060608667254972)) (node (lf 88255274414894044026257412) (lf 106115691421881) (lf 1044961022799544484) (lf 3178785))) (node (node (node (lf 630801) (lf 15301910628) (lf 630801) (lf 630801)) (lf 15906349229) (lf 6241787981) (lf 139104127590573)) (node (node (lf 46732801155093) (lf 16107315312) (lf 46732801155093) (lf 46732801155093)) (lf 29140480991253) (lf 1728711) (lf 549504032302579762)) (node (node (lf 6375596059) (lf 15301640264) (lf 6375596059) (lf 6375596059)) (lf 68723839311917) (lf 17114587295) (lf 1153061709118554302)) (node (lf 30239321546787) (lf 9445602264933595480224) (lf 130857051930790) (lf 3260715))) (node (node (node (lf 385041) (lf 1105944) (lf 385041) (lf 385041)) (lf 16040468655) (lf 6376005711) (lf 132507192090799)) (node (node (lf 12282224791) (lf 16107044888) (lf 12282224791) (lf 12282224791)) (lf 531458844581576742) (lf 4501419935184131276826) (lf 8523833451)) (node (node (lf 35736342749209) (lf 14630715482) (lf 35736342749209) (lf 35736342749209)) (lf 4362592287) (lf 7181475939) (lf 3187075)) (node (lf 22542605918217) (lf 1613893) (lf 4058770143806306730026) (lf 3178833)))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (lf 7181000739) (lf 13893165251) (lf 68726792478797)) (node (node (lf 401425) (lf 16107233392) (lf 401425) (lf 401425)) (lf 132503030849709) (lf 62127843418185) (lf 62129789829168)) (node (node (lf 1286173) (lf 119858847760436) (lf 1286173) (lf 1286173)) (lf 106115288703145) (lf 14832853197) (lf 563017030879117372)) (node (lf 11476983971) (lf 140200551833759) (lf 59380406698052) (lf 3326223))) (node (node (node (lf 581639) (lf 12080685108) (lf 581639) (lf 581639)) (lf 7315234853) (lf 120410416455883) (lf 132507057873069)) (node (node (lf 10403094675) (lf 12886089792) (lf 10403094675) (lf 10403094675)) (lf 3691405347) (lf 14698569923) (lf 9445818464106941382832)) (node (node (lf 14832378013) (lf 139650191573046) (lf 14832378013) (lf 14832378013)) (lf 4362575925) (lf 14967070879) (lf 572024230805094462)) (node (lf 99517413499043) (lf 106115691389105) (lf 15638225063) (lf 3326241))) (node (node (node (lf 9887797121271134814212) (lf 16107217008) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3288719399) (lf 7315628109) (lf 1957999)) (node (node (lf 99516339626131) (lf 16912621692) (lf 99516339626131) (lf 99516339626131)) (lf 29140413874196) (lf 1630359) (lf 1859795)) (node (node (lf 10805829787) (lf 16912449608) (lf 10805829787) (lf 10805829787)) (lf 106115557138605) (lf 14967087265) (lf 141304359002353)) (node (lf 10846928735012479320070) (lf 4765294659) (lf 132506789388457) (lf 3244337))) (node (node (node (lf 647199) (lf 12080701492) (lf 647199) (lf 647199)) (lf 12819226791) (lf 6375989319) (lf 140203907735759)) (node (node (lf 18143619768329) (lf 98967321215016) (lf 18143619768329) (lf 18143619768329)) (lf 4353710854812276670486) (lf 9224371956933029675210) (lf 1007723)) (node (node (lf 10805829789) (lf 131956697071716) (lf 10805829789) (lf 10805829789)) (lf 69823350956087) (lf 7181459491) (lf 3260675)) (node (lf 22542538801160) (lf 55530505150531) (lf 131407546245291) (lf 3277149))))) (node (node (node (node (node (lf 286725) (lf 3277151) (lf 286725) (lf 286725)) (lf 128105521160359) (lf 55531042086981) (lf 9224444023324234301610)) (node (node (lf 1695889) (lf 589831) (lf 1695889) (lf 1695889)) (lf 62125695688749) (lf 16040730831) (lf 140203773485263)) (node (node (lf 1269787) (lf 119858042454056) (lf 1269787) (lf 1269787)) (lf 101717107859607) (lf 9224371956382669815962) (lf 17114816747)) (node (node (lf 2617548835) (lf 15704457322) (lf 2617548835) (lf 2617548835)) (lf 8523341879) (lf 15369789603) (lf 3178765))) (node (node (node (lf 172037) (lf 1089543) (lf 172037) (lf 172037)) (lf 128654404575394) (lf 360328107062231048) (lf 68727060930637)) (node (node (lf 1712273) (lf 17046683655) (lf 1712273) (lf 1712273)) (lf 132504104607917) (lf 16174948557) (lf 132507192107185)) (node (node (lf 2214830101) (lf 138550545711156) (lf 2214830101) (lf 2214830101)) (lf 4228358171) (lf 16980353229) (lf 141304224653501)) (node (lf 55528894275619) (lf 1144019320927797406) (lf 128108474425541) (lf 3211543))) (node (node (node (lf 40134926082057) (lf 589829) (lf 40134926082057) (lf 40134926082057)) (lf 12684992683) (lf 129207314768067) (lf 139104127639725)) (node (node (lf 7748434236364146507923) (lf 14630469649) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170915) (lf 51132995510293) (lf 974899)) (node (node (lf 1302559) (lf 128655746220096) (lf 1302559) (lf 1302559)) (lf 4094074909) (lf 17114587295) (lf 141304358985919)) (node (lf 125906229502117) (lf 141300197744801) (lf 15235342503) (lf 3162407))) (node (node (node (lf 1417349) (lf 17046683653) (lf 1417349) (lf 1417349)) (lf 7449468971) (lf 15906513101) (lf 69826572574767)) (node (node (lf 30238247673875) (lf 12214255640) (lf 30238247673875) (lf 30238247673875)) (lf 103916265447573) (lf 1794139) (lf 8121147447)) (node (node (lf 12819095707) (lf 16107044948) (lf 12819095707) (lf 12819095707)) (lf 139100905971885) (lf 2105565) (lf 17249067201)) (node (lf 12282306727) (lf 13624713411) (lf 59930565173291) (lf 3162439)))) (node (node (node (node (lf 1204357) (lf 3178861) (lf 1204357) (lf 1204357)) (lf 8560081976655523119240) (lf 1026932878448541828) (lf 62129722712165)) (node (node (lf 1433759) (lf 14630469639) (lf 1433759) (lf 1433759)) (lf 35737416605737) (lf 14966972615) (lf 9372026984762365821102)) (node (node (lf 10404368998033204142098) (lf 11275272232) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855785096552530070) (lf 51133398294557) (lf 2072701)) (node (node (lf 2886000675) (lf 138554572243056) (lf 2886000675) (lf 2886000675)) (lf 69823216672799) (lf 15772442819) (lf 3293453))) (node (node (node (lf 1220741) (lf 1089553) (lf 1220741) (lf 1220741)) (lf 3020251173) (lf 1663051) (lf 110016382146554406048989228)) (node (node (lf 3422724115) (lf 11274616849) (lf 3422724115) (lf 3422724115)) (lf 8855301943827497320592) (lf 5704933443) (lf 132507057856689)) (node (node (lf 6241361941) (lf 12214501430) (lf 6241361941) (lf 6241361941)) (lf 279256165601591322) (lf 69825364451407) (lf 1153060609606779068)) (node (lf 55528894341157) (lf 35738289143840) (lf 1062977070778040516) (lf 3195163))) (node (node (node (lf 79174032212100) (lf 14630469637) (lf 79174032212100) (lf 79174032212100)) (lf 15906250925) (lf 5167996997) (lf 139104396091597)) (node (node (lf 46732801122323) (lf 15704342545) (lf 46732801122323) (lf 46732801122323)) (lf 819754100241744018) (lf 414377900465750036) (lf 811091)) (node (node (lf 6375612447) (lf 139650862661696) (lf 6375612447) (lf 6375612447)) (lf 35738221977645) (lf 140202699612367) (lf 140204578824383)) (node (lf 8412526040113556504708) (lf 7121298999747529801888) (lf 1071984269831225510) (lf 3162411))) (node (node (node (lf 1679533) (lf 1105937) (lf 1679533) (lf 1679533)) (lf 4058562945784431853606) (lf 8707854109071898132676) (lf 13503584176538449985582)) (node (node (lf 10256632915856606773254) (lf 14630469656) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 846776247694688404) (lf 52232909905947) (lf 8389615723)) (node (node (lf 14966841503) (lf 125358956118106) (lf 14966841503) (lf 14966841503)) (lf 1564735) (lf 1712289) (lf 17248952513)) (node (lf 6715398561535624495238) (lf 14161600707) (lf 58830516477995) (lf 3162443)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (lf 1400875) (lf 1630279) (lf 68726792478821)) (node (node (lf 1187857) (lf 15704342535) (lf 1187857) (lf 1187857)) (lf 91880723694654925561987088) (lf 1712209) (lf 62129856716849)) (node (node (lf 120407194820755) (lf 105565196386356) (lf 120407194820755) (lf 120407194820755)) (lf 106115288719541) (lf 68725718556701) (lf 68727664902236)) (node (node (lf 11208532131) (lf 139654889193596) (lf 11208532131) (lf 11208532131)) (lf 140200686117039) (lf 59930162520101) (lf 3244303))) (node (node (node (lf 73735) (lf 11274616837) (lf 73735) (lf 73735)) (lf 4094042157) (lf 12175256455500821782594) (lf 132507057873125)) (node (node (lf 5570256915) (lf 12214255633) (lf 5570256915) (lf 5570256915)) (lf 3557187619) (lf 1794259) (lf 9445818464107210014896)) (node (node (lf 14832345243) (lf 131953610063926) (lf 14832345243) (lf 14832345243)) (lf 549472143243821082) (lf 1827035) (lf 2089087)) (node (lf 88255274414894044227608580) (lf 106115691421873) (lf 1062975421309026468) (lf 3211553))) (node (node (node (lf 237573) (lf 15704342533) (lf 237573) (lf 237573)) (lf 8707709976289488486564) (lf 7315529805) (lf 8855504637150434525356)) (node (node (lf 46732801187861) (lf 983057) (lf 46732801187861) (lf 46732801187861)) (lf 33538661720085) (lf 1728663) (lf 2056419)) (node (node (lf 4228112407) (lf 15704342600) (lf 4228112407) (lf 4228112407)) (lf 68723839311901) (lf 1827037) (lf 1153061709118423230)) (node (lf 30239724216359) (lf 9445602264933327044768) (lf 16175145189) (lf 3309867))) (node (node (node (lf 647185) (lf 11274616839) (lf 647185) (lf 647185)) (lf 11745452199) (lf 7449747535) (lf 17114734831)) (node (node (lf 819742003734659206) (lf 983064) (lf 819742003734659206) (lf 819742003734659206)) (lf 531458844581576726) (lf 4501428942383386017818) (lf 8523833435)) (node (node (lf 35736342732825) (lf 138553095848026) (lf 35736342732825) (lf 35736342732825)) (lf 8523358271) (lf 6778806339) (lf 3195139)) (node (lf 26940786663433) (lf 46734143692867) (lf 4501501009324950503466) (lf 3211601)))) (node (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (lf 10994736874783114616866) (lf 1630403) (lf 68726792478765)) (node (node (lf 663569) (lf 983047) (lf 663569) (lf 663569)) (lf 106114751783081) (lf 12396576851988690042896) (lf 508967238280806448)) (node (node (lf 2214830107) (lf 125356405981236) (lf 2214830107) (lf 2214830107)) (lf 101717040857256) (lf 16980353243) (lf 68726725247036)) (node (lf 8338730055520019054755) (lf 864796144030826654) (lf 59380406698020) (lf 3178773))) (node (node (node (lf 1122439) (lf 12214255621) (lf 1122439) (lf 1122439)) (lf 7315365933) (lf 129207314784459) (lf 139104127639781)) (node (node (lf 12013707411) (lf 589841) (lf 12013707411) (lf 12013707411)) (lf 3691405331) (lf 14698569875) (lf 9445818463007429755056)) (node (node (lf 12684861589) (lf 12885491776) (lf 12684861589) (lf 12684861589)) (lf 4362575917) (lf 1827023) (lf 572024230804963390)) (node (lf 125906229436579) (lf 106115691389089) (lf 16040927431) (lf 3178789))) (node (node (node (lf 1286289) (lf 983045) (lf 1286289) (lf 1286289)) (lf 4228259887) (lf 13758980293) (lf 69826572574827)) (node (node (lf 85771907383428) (lf 17046683665) (lf 85771907383428) (lf 85771907383428)) (lf 270245118056103956) (lf 14967005335) (lf 1859763)) (node (node (lf 10805829783) (lf 17046683720) (lf 10805829783) (lf 10805829783)) (lf 106115557138589) (lf 1827025) (lf 17249067261)) (node (lf 96218610196643) (lf 5033730115) (lf 131957033566376) (lf 3260721))) (node (node (node (lf 647215) (lf 12214255623) (lf 647215) (lf 647215)) (lf 16040452263) (lf 7449731143) (lf 140203907735727)) (node (node (lf 17593863946260) (lf 100066832859176) (lf 17593863946260) (lf 17593863946260)) (lf 105015777091763) (lf 8191345281055680184474) (lf 1007707)) (node (node (lf 12953329823) (lf 15301804132) (lf 12953329823) (lf 12953329823)) (lf 69823350956079) (lf 13060772240729089523746) (lf 3293443)) (node (lf 26391030841352) (lf 55531042021443) (lf 130307900334283) (lf 3342685))))) (node (node (node (node (node (lf 286739) (lf 3318163) (lf 286739) (lf 286739)) (lf 101716705222821) (lf 97926681079912863791333380) (lf 9224435015574619766954)) (node (node (lf 1302663) (lf 1105992) (lf 1302663) (lf 1302663)) (lf 35737416622121) (lf 13893198023) (lf 140203773485231)) (node (node (lf 6107144219) (lf 125355600674856) (lf 6107144219) (lf 6107144219)) (lf 105015642841239) (lf 1810525) (lf 17114816731)) (node (node (lf 2885984291) (lf 138554169589866) (lf 2885984291) (lf 2885984291)) (lf 8523341871) (lf 1925347) (lf 3195149))) (node (node (node (lf 303109) (lf 1106053) (lf 303109) (lf 303109)) (lf 128654538793122) (lf 40136872591368) (lf 68727060930605)) (node (node (lf 1204243) (lf 17046757502) (lf 1204243) (lf 1204243)) (lf 132504104607913) (lf 1080978823360118928) (lf 141303419363561)) (node (node (lf 4093911069) (lf 139650057355316) (lf 4093911069) (lf 4093911069)) (lf 4093992987) (lf 16980353181) (lf 139104127525053)) (node (lf 29140078370853) (lf 1581121) (lf 130307766132901) (lf 3227927))) (node (node (node (lf 79790579942186610048679940) (lf 1089608) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906218155) (lf 981897982156300482) (lf 139104396091621)) (node (node (lf 1220629) (lf 14630920282) (lf 1220629) (lf 1220629)) (lf 12148170899) (lf 50583239802948) (lf 1007715)) (node (node (lf 2214846491) (lf 131954281152576) (lf 2214846491) (lf 2214846491)) (lf 8389107765) (lf 14967070927) (lf 141304358887615)) (node (lf 6641602578041397330052) (lf 106115557171377) (lf 16040648871) (lf 3211559))) (node (node (node (lf 1679493) (lf 17046741118) (lf 1679493) (lf 1679493)) (lf 4228243495) (lf 14832738501) (lf 69826438324303)) (node (node (lf 30238650343447) (lf 12885426200) (lf 30238650343447) (lf 30238650343447)) (lf 846777897163571364) (lf 52233044189211) (lf 8523800631)) (node (node (lf 14966579355) (lf 983124) (lf 14966579355) (lf 14966579355)) (lf 139100905971869) (lf 1810593) (lf 17249050865)) (node (lf 11745419427) (lf 14161584323) (lf 61030076801099) (lf 3211591)))) (node (node (node (node (lf 1335429) (lf 3309933) (lf 1335429) (lf 1335429)) (lf 8560118005452542083208) (lf 125357547602052) (lf 68727060930667)) (node (node (lf 1695903) (lf 14630838362) (lf 1695903) (lf 1695903)) (lf 62125695672361) (lf 16040714439) (lf 1974385)) (node (node (lf 87421711769747) (lf 138549740404776) (lf 87421711769747) (lf 87421711769747)) (lf 828762948696850582) (lf 68725718605901) (lf 68727732019293)) (node (node (lf 3422871587) (lf 139654083887216) (lf 3422871587) (lf 3422871587)) (lf 106115691372719) (lf 15772442787) (lf 3326221))) (node (node (node (lf 1351813) (lf 1187973) (lf 1351813) (lf 1351813)) (lf 4094009387) (lf 58829979623499) (lf 110016824881924623630434348)) (node (node (lf 5570207763) (lf 11275477032) (lf 5570207763) (lf 5570207763)) (lf 1466419) (lf 5704933395) (lf 132507057660081)) (node (node (lf 6241624093) (lf 119858981978166) (lf 6241624093) (lf 6241624093)) (lf 549473243426603050) (lf 69825364451359) (lf 9445872513899808129212)) (node (lf 88253503491431971867082756) (lf 35738289045536) (lf 1062977070778040484) (lf 3244315))) (node (node (node (lf 237585) (lf 14630821978) (lf 237585) (lf 237585)) (lf 12684992677) (lf 6241755211) (lf 139104396091565)) (node (node (lf 29139004497941) (lf 15704662122) (lf 29139004497941) (lf 29139004497941)) (lf 1482805) (lf 50583239688212) (lf 811059)) (node (node (lf 2080595991) (lf 688200) (lf 2080595991) (lf 2080595991)) (lf 35738221977629) (lf 140202699612319) (lf 140204578693311)) (node (lf 1368103) (lf 9445602264933595545776) (lf 127558517047462) (lf 3195179))) (node (node (node (lf 918828892453732484) (lf 1187975) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879702695) (lf 1695823) (lf 16175194347)) (node (node (lf 10671546515) (lf 15301640216) (lf 10671546515) (lf 10671546515)) (lf 846777897163456660) (lf 4501428942933745877066) (lf 8389615707)) (node (node (lf 8191210140627843104918) (lf 128657491050586) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4362592311) (lf 1153043565163184288) (lf 1157564759124345024)) (node (lf 1384489) (lf 14161633475) (lf 4501501009324950700106) (lf 3195211)))) (node (node (node (node (lf 1597575) (lf 3309935) (lf 1597575) (lf 1597575)) (lf 7181017131) (lf 1468216364241534982) (lf 59930565189709)) (node (node (lf 139273) (lf 15704580202) (lf 139273) (lf 139273)) (lf 91882494582086001678942224) (lf 62127843434573) (lf 62129722499121)) (node (node (lf 86871888846994) (lf 12080185396) (lf 86871888846994) (lf 86871888846994)) (lf 101717107974313) (lf 12839352759550854397980) (lf 68727664902204)) (node (lf 11476967587) (lf 140200686117023) (lf 55531981545509) (lf 3260687))) (node (node (node (lf 188423) (lf 11275378728) (lf 188423) (lf 188423)) (lf 7315267629) (lf 12175328513094859710530) (lf 139104396091627)) (node (node (lf 3025491222364862709779) (lf 12215001142) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3557187603) (lf 1728707) (lf 8892402629997261095088)) (node (node (lf 10805813397) (lf 12214796342) (lf 10805813397) (lf 10805813397)) (lf 549473242755448858) (lf 14967070927) (lf 69826438225983)) (node (lf 99517145063587) (lf 106115691421857) (lf 1062977070777794724) (lf 3277089))) (node (node (node (lf 368669) (lf 15704563818) (lf 368669) (lf 368669)) (lf 1433647) (lf 6241755205) (lf 9298240007368015970476)) (node (node (lf 83417800140907063963435012) (lf 1187960) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 32988906012708) (lf 1827015) (lf 2056403)) (node (node (lf 6375596055) (lf 16107044936) (lf 6375596055) (lf 6375596055)) (lf 68723570810925) (lf 14967087313) (lf 1153061708313116862)) (node (lf 30239724199971) (lf 9445602263833815416992) (lf 15638241449) (lf 3178801))) (node (node (node (lf 253959) (lf 11275395112) (lf 253959) (lf 253959)) (lf 12819226795) (lf 6375989323) (lf 16175194319)) (node (node (lf 18143619768341) (lf 16912449560) (lf 18143619768341) (lf 18143619768341)) (lf 531454995955236886) (lf 121510733439179) (lf 1040507)) (node (node (lf 10625473221738958618640) (lf 139652607492186) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 35738356211759) (lf 6778806307) (lf 3219847)) (node (lf 26940786647049) (lf 55530236715075) (lf 4501492001575335968810) (lf 3342673)))) (node (node (node (node (lf 873787397950718084) (lf 3219847) (lf 873787397950718084) (lf 873787397950718084)) (lf 129204361715875) (lf 1695943) (lf 68727060930661)) (node (node (lf 1187977) (lf 1106040) (lf 1187977) (lf 1187977)) (lf 132503030849705) (lf 12396716465226540220432) (lf 62129789599792)) (node (node (lf 1946378261) (lf 128654940913716) (lf 1946378261) (lf 1946378261)) (lf 105565532897448) (lf 14832853149) (lf 139105067180253)) (node (lf 1351717) (lf 1144019871287656622) (lf 55531914428452) (lf 3227925))) (node (node (node (lf 1237127) (lf 12214902838) (lf 1237127) (lf 1237127)) (lf 3984766962290204688420) (lf 120410416439491) (lf 130307900350669)) (node (node (lf 10403111059) (lf 1187912) (lf 10403111059) (lf 10403111059)) (lf 417827) (lf 51132995625029) (lf 1007735)) (node (node (lf 14832345237) (lf 12885590080) (lf 14832345237) (lf 14832345237)) (lf 4362575901) (lf 2089183) (lf 4686022498755334094910)) (node (lf 99517413531813) (lf 141300197744825) (lf 16040927399) (lf 3195173))) (node (node (node (lf 1417361) (lf 1089656) (lf 1417361) (lf 1417361)) (lf 7449485359) (lf 14832738507) (lf 62129856929871)) (node (node (lf 98966516703364) (lf 17046839422) (lf 98966516703364) (lf 98966516703364)) (lf 32988905898004) (lf 14161600663) (lf 1728691)) (node (node (lf 12819112095) (lf 14630469716) (lf 12819112095) (lf 12819112095)) (lf 139101174472885) (lf 2105567) (lf 141304359002305)) (node (lf 100616656707747) (lf 5570601027) (lf 1925227) (lf 3309873))) (node (node (node (lf 9961593105864873607174) (lf 12214919222) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040583343) (lf 7449862223) (lf 17114718443)) (node (node (lf 13745371906056) (lf 105564391079976) (lf 13745371906056) (lf 13745371906056)) (lf 101717107957927) (lf 9224371956933029675162) (lf 17114833147)) (node (node (lf 12953329821) (lf 138553766936676) (lf 12953329821) (lf 12953329821)) (lf 69823350956063) (lf 1876195) (lf 3350935)) (node (lf 26391030824968) (lf 46734412161093) (lf 9224444023324234498250) (lf 3162463))))) (node (node (node (node (node (lf 548883) (lf 3342687) (lf 548883) (lf 548883)) (lf 128105521160357) (lf 125907840311491) (lf 9224444022773874507946)) (node (node (lf 1433735) (lf 688135) (lf 1433735) (lf 1433735)) (lf 62125695688745) (lf 14966972619) (lf 17114718415)) (node (node (lf 6107160603) (lf 128654135607336) (lf 6107160603) (lf 6107160603)) (lf 105015642742935) (lf 51133398294605) (lf 16846250203)) (node (node (lf 3422855203) (lf 139653681234026) (lf 3422855203) (lf 3422855203)) (lf 8523341855) (lf 1859779) (lf 3244301))) (node (node (node (lf 565253) (lf 139269) (lf 565253) (lf 565253)) (lf 1417261) (lf 43985364631560) (lf 68726792429645)) (node (node (lf 1543675923) (lf 196625) (lf 1543675923) (lf 1543675923)) (lf 7084346957107568115856) (lf 1728595) (lf 132507192074449)) (node (node (lf 6241394717) (lf 105565330604086) (lf 6241394717) (lf 6241394717)) (lf 4228276267) (lf 1135028616763637916) (lf 1153060609606910172)) (node (lf 55528357437477) (lf 35738221944865) (lf 128108474179749) (lf 3277079))) (node (node (node (lf 79791760533807327459983364) (lf 688133) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879686309) (lf 1053955576194228418) (lf 132507057823949)) (node (node (lf 29138736029715) (lf 15301640209) (lf 29138736029715) (lf 29138736029715)) (lf 12282388643) (lf 50583239802900) (lf 1007699)) (node (node (lf 2214846487) (lf 12885884992) (lf 2214846487) (lf 2214846487)) (lf 8389107757) (lf 17114587355) (lf 141304358756543)) (node (lf 8412490009117514285188) (lf 141300197728441) (lf 130857454813382) (lf 3227943))) (node (node (node (lf 1417373) (lf 139271) (lf 1417373) (lf 1417373)) (lf 7449468967) (lf 15906480325) (lf 69826438324271)) (node (node (lf 30238650327059) (lf 589848) (lf 30238650327059) (lf 30238650327059)) (lf 846777897163571348) (lf 51133398278171) (lf 2056315)) (node (node (lf 12819095703) (lf 16912449620) (lf 12819095703) (lf 12819095703)) (lf 864795044384964764) (lf 14832771233) (lf 141304224686273)) (node (lf 12282290339) (lf 15235326147) (lf 61030076801067) (lf 3227975)))) (node (node (node (node (lf 1597573) (lf 3342701) (lf 1597573) (lf 1597573)) (lf 8560118009301034123400) (lf 1026932878448541828) (lf 62129722712141)) (node (node (lf 1695919) (lf 15301640199) (lf 1695919) (lf 1695919)) (lf 62126769446957) (lf 16040845519) (lf 62129856946257)) (node (node (lf 120407194837147) (lf 139649252048936) (lf 120407194837147) (lf 120407194837147)) (lf 855785096552431766) (lf 68725718605853) (lf 68727731888189)) (node (node (lf 6644097059) (lf 16912449656) (lf 6644097059) (lf 6644097059)) (lf 106115691372703) (lf 1876069) (lf 3162383))) (node (node (node (lf 1613957) (lf 196613) (lf 1613957) (lf 1613957)) (lf 7315234859) (lf 58829979639883) (lf 110016824868412175078228012)) (node (node (lf 1812127763) (lf 12080021521) (lf 1812127763) (lf 1812127763)) (lf 3691421747) (lf 6107586627) (lf 132506789224625)) (node (node (lf 10537361557) (lf 125356540198966) (lf 10537361557) (lf 10537361557)) (lf 549473243426603034) (lf 1576312102422429726) (lf 1139548160517701820)) (node (lf 88255274378863047984037892) (lf 35738154827808) (lf 8707908163813707907236) (lf 3277083))) (node (node (node (lf 368657) (lf 15301640197) (lf 368657) (lf 368657)) (lf 15906218149) (lf 5436448837) (lf 139104127590605)) (node (node (lf 46731190542357) (lf 16107044881) (lf 46731190542357) (lf 46731190542357)) (lf 33538661834773) (lf 1827027) (lf 679987)) (node (node (lf 4228112411) (lf 14630469704) (lf 4228112411) (lf 4228112411)) (lf 68723839311925) (lf 17114587343) (lf 1153061709118554334)) (node (lf 25841275035683) (lf 9445602264933595545760) (lf 130857454583974) (lf 3244331))) (node (node (node (lf 253969) (lf 196615) (lf 253969) (lf 253969)) (lf 12819243183) (lf 5436465223) (lf 132507192090831)) (node (node (lf 12282159251) (lf 15704342552) (lf 12282159251) (lf 12282159251)) (lf 1499191) (lf 4501428942933745877018) (lf 1024123)) (node (node (lf 1318945) (lf 131956025983066) (lf 1318945) (lf 1318945)) (lf 4362592303) (lf 1859683) (lf 3162371)) (node (lf 26940786663461) (lf 8338874188302428700867) (lf 4501501009324950700074) (lf 3342667)))) (node (node (node (node (lf 1335443) (lf 3342703) (lf 1335443) (lf 1335443)) (lf 7181033515) (lf 13893165251) (lf 59930565189677)) (node (node (lf 270353) (lf 16107044871) (lf 270353) (lf 270353)) (lf 91882494649641645491191824) (lf 62127843434569) (lf 62129789829200)) (node (node (lf 119857371898002) (lf 12080283700) (lf 119857371898002) (lf 119857371898002)) (lf 106115288719529) (lf 12839492372788972978204) (lf 68727664771132)) (node (lf 12013838499) (lf 140200551833775) (lf 59930162274341) (lf 3293455))) (node (node (node (lf 319495) (lf 12080021509) (lf 319495) (lf 319495)) (lf 4094009381) (lf 113813212455107) (lf 132507057873101)) (node (node (lf 10134659219) (lf 12885426193) (lf 10134659219) (lf 10134659219)) (lf 450611) (lf 1728659) (lf 9445818464107209818288)) (node (node (lf 12684894365) (lf 138550679928886) (lf 12684894365) (lf 12684894365)) (lf 1548349) (lf 17114587355) (lf 572024230805094494)) (node (lf 125905424130211) (lf 141300197744829) (lf 15638225095) (lf 3293473))) (node (node (node (lf 630829) (lf 16107044869) (lf 630829) (lf 630829)) (lf 3288719403) (lf 7315497029) (lf 9298226494919463764140)) (node (node (lf 83418980840616371454885892) (lf 16912449553) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 32988906012692) (lf 1826967) (lf 2056371)) (node (node (lf 6375858207) (lf 983112) (lf 6375858207) (lf 6375858207)) (lf 68723570810909) (lf 17248805085) (lf 1148555359906676926)) (node (lf 10846892702916925472774) (lf 1597507) (lf 16175145129) (lf 3211569))) (node (node (node (lf 385055) (lf 12080021511) (lf 385055) (lf 385055)) (lf 16040452267) (lf 7449731147) (lf 16175194287)) (node (node (lf 13745439023113) (lf 17046683672) (lf 13745439023113) (lf 13745439023113)) (lf 531458844581478422) (lf 122610245066955) (lf 8255266907)) (node (node (lf 10625612834976808796176) (lf 128658162139236) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 35738356211743) (lf 7181459523) (lf 3227907)) (node (lf 26391030841380) (lf 46734412128323) (lf 131407546245323) (lf 3195229)))) (node (node (node (node (lf 1089541) (lf 57349) (lf 1089541) (lf 1089541)) (lf 95669055742114) (lf 44535120437257) (lf 62129722662989)) (node (node (lf 1319057) (lf 16912449543) (lf 1319057) (lf 1319057)) (lf 132504104607919) (lf 14027448525) (lf 62129655382064)) (node (node (lf 4093878299) (lf 131953475846196) (lf 4093878299) (lf 4093878299)) (lf 105565532881064) (lf 139103053766861) (lf 139105067180221)) (node (lf 29139809902627) (lf 1144019871287656606) (lf 486444291670442020) (lf 3277077))) (node (node (node (lf 1368199) (lf 12885426181) (lf 1368199) (lf 1368199)) (lf 11879686315) (lf 129206509461699) (lf 130307900350637)) (node (node (lf 12013723795) (lf 688145) (lf 12013723795) (lf 12013723795)) (lf 417811) (lf 51132995624981) (lf 974947)) (node (node (lf 14832607389) (lf 119859653066816) (lf 14832607389) (lf 14832607389)) (lf 8389140541) (lf 1826975) (lf 141304358985967)) (node (lf 125905692598437) (lf 106115691323553) (lf 15637995687) (lf 3227941))) (node (node (node (lf 1679505) (lf 16912449541) (lf 1679505) (lf 1679505)) (lf 3154468903) (lf 15906480331) (lf 62129856929839)) (node (node (lf 1237015) (lf 11274616856) (lf 1237015) (lf 1237015)) (lf 103916265447603) (lf 14966907031) (lf 137454121795762)) (node (node (lf 14966595743) (lf 15301640276) (lf 14966595743) (lf 14966595743)) (lf 139101174472877) (lf 14966988961) (lf 17249067249)) (node (lf 11342766243) (lf 6644342851) (lf 61030211084331) (lf 3350935))) (node (node (node (lf 1302673) (lf 12885426183) (lf 1302673) (lf 1302673)) (lf 8781505959783715651750) (lf 14027448519) (lf 16040943823)) (node (node (lf 17593863946248) (lf 11274879016) (lf 17593863946248) (lf 17593863946248)) (lf 105015777091751) (lf 9224371956933029609626) (lf 16980599019)) (node (node (lf 864779649745649808) (lf 139653278580836) (lf 864779649745649808) (lf 864779649745649808)) (lf 4228309039) (lf 15772459235) (lf 3178761)) (node (lf 97318121824421) (lf 55530505183301) (lf 9224444023324234498218) (lf 3211615))))))
set_option maxRecDepth 524288 in
private def p2476951 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fa52ec75d14b92bd6375860d0e252bce377871695231bbc5484a078dde281a578c6090d6d2bbe30e871295db0abc16a4aeb866e18243944ae786d62b9c34c4ae986d62b9e32c875095cb15f436f4ad18de22b42571c0d105b12b860d482d495bf16142fe4add8142027c040807f13ae0e8c1e849d78142027c4eb4adb86e61cea56cc29103f52b5e148869895ab10042624ad38a0a15b2568c65b0e6d2b3e25d8114959b15c4305859a95970d7445c4ac98da62b1e0f385d0958b079c2e64ac38e022b0628d872a957f1bf43ac8728957b028c0508373138219643b286b695771bf43ac872695731bf43934ab78ae2166a553c2b705e52a3e18983d495170ffc2cc49db86da0bca171c8cd0ae2230417188d90c262ac2171c9db115a06a40d381a1151e230445488b1119a15c454582e3117a29d420086090c162a9c46885050eca1cc2545c9db115a06740d481a703422a3c46088b1115223342b8858f0146028404f808100fe22f453a84010c12182c55388d10a0a1d942b68ab715161adc26b853d05be0d741d0831d0b7a0c4255bc05f00ba0bac36b82c10e561cbc18e87670ca52ad637586130e292ace20d83ee951f23342b88a8f11b2184c4608ab194ea22f2547ca8f11512a5e25584ad13512a3e4ed88ad119a06a445881a1034e06742b888c1155a2ac45478a9711a12ac6436882d018a2a8417483d7155f0b0c162801c955b15c430a8aab88061662547c0a3013e1d9445e8401099a132428284a9151e15b2554c05b105a0b9417682c501b52a9e2b88599099a131430a84ab15412a8e06282e89517028c05086090c162a2a550c8691052024c06480cf1351283e15b86d093b723540ce88cd014202745508aa3041607340f188cd0b1e2a8c55288d113b6237445a86e3154e283c45c4aa7954a234455185710b32028c05086090c261aec3b388d8954b15c43058598954715c42eb85990c1623423b9c81d0ee526d615b82f48eeb1dd41fd89b4935f26bc03e4aa19182100445e49db8146028402f805d0ce6276c32b86b4953f0abc1794a9d819a0b5a54dc33907552a66158833905a9276e05180a10eb2276a54bc8bd152b182c53a4a9386da0bc23c1c78300b12a461a2871694f7078c53d4771868a1c523b7c7710edd2a3e29988c4951b03442634a8b8d762342544c34f0e2d2a1e1588a8581a20b5a53ac4010b31281638384b31409205603e86690f2e201440a44f58dbe0fb453a84f50e4d1fae40d87ea881f0f8c22d840e9453128c51440bf817e03ca541c3171503078c10749e986c227a253fc46308c216aa53ec67703ca172253dc317061129de53b8a798a46193c3934a7794061c9c394852513d129d64dd844494e71d3c3a983951379295e20e8a5694e311942044a6f896a106c53785c709c219dc33a80f1012129be00d841b0b8e173433b81ea94db19dc35c4a6794c6193c3288a6694d715f42d84a6994c619343258a67936601b4532c3610e55298e393872906be26ca530c043020126ce29089b294bf0e4c33d875494bb0e4437e875294b70d741734a5993d620ba50ac13908d2285251dca3b1075295e33a85c694ab196439b4a53839a1742528c1e70619293e2b784130ba129364298613109d292e126806c949315bc0e685c8948f16142e34a45839a0c32521c6e506f21cea520c4930ad928fe2ef8330947b15fc36f4a3b804a008c51849eb93d6037c0138023004204040b78847099a13244fe8505094e212c4218533147527ae06f80270046211c264855d094e27ac2704a1788e2285a504c319141127be18c89ee8ffb206c3fe4a3b89c215b42098493084526664cc86de93d7009c01089ea8f330e0c39d477d80fa1df43cc4a39868a0cba51bc2c30b121b7a51ac6cf099128ce38386de94630abc16c4a2f852207f2516c64700d928ae1ae872a9453191c35d4a278c962852512c39113ed288e0f185c89443153c50fc6870e9d28760f189e6943709e40484a198a56199439e4a1788e61cda50ac64d00d91ea640d87a893d7104c4f54a1386d627ca508c73b08fa1ce2507c37913e5283619f83aa941701f408587910f5720743d54a09854a0f4a503c33f0e2d28162a284410a05280e328806c94030c5c18749ff8ce61d424fec027004627724fdc2b105b127e638084fc93ef0b04189830a93eb0c5c1c8830e93e70adc17849f18a9213824f7c2a507a927b632c85c893d7109442149e986be01b24f3c2c1062a0c324f2c54709c11f1e40c87c693c70c4c18649e1804a008c16c49df8c761bfc39447e790321f9a4ebc31313ad277625484c893b719cc35c49d98952211a4ebc35d07a927561ae872893a71ebc3e8c8130fa12746158834505a9273e232806c939b10042ce49cb8dee272625486d0937711744dd49c78b6216b4233864900d927162d885ad08ce10224dec48d1379270e2b8860b0bdd27063708738937f15c430985ec937b09f404849bb88be1c9a4dcc6790eb21d3a4cfc99f001126de2c286de936b1dcc00449a7801206ac4d349b38a3e01b24d8c19d033526be3c889ad80b21dd43c249ab8ee2032c3b7c76f001126a600489a780b21dbc40d8782934b190c320806c93471b941c1873893430d3c38a499f80fa1dcc40e8790933b1e4403e499b87ce0f8c2fe4999896a12dc00e499783be17324cac1e30b99) (ReplayFast.packedGroup 6 0x1fde42687f6812320b404847ed905a1fb23efc82b0fbd00ee014803a8063208c01847db803e1f6a025c0290095011e04a8046808b02540224049812a0122023c033008d01160198044809300cc0244091904a024200ac0150121004e009809080230044048401d9132007243cc889003921d6440801c90e321f400e486d91420072435c89d00392086452801c903b225400e481b910a007240cc8790039204e438801c9013224400e480590ea00723fbc88d00391fb6436801c8fbf21ac00e4087810e0072042c08500390106020801c807f00fc00e403b80760072018c03100391f6e410801c8113022400e403d807a007202cc7df00b11ee63ef87b880fb201403e4009900a00223dbc8050f6d1e2640987888ef7204c3bd477990261de23e6c8130fb515ee40c857a8eef20643bb47bf90321efa3d2c8190f491e7640c879c8f9720743fb47c3903a1fb23dec81d0f991e8640e87bc8f2f206c3e5479590361f0a3c6c81b0f4115ee404857a80fb1e5c03e47898f2a01f202cc78d00b11e1e3c380588ef71e2402c40098ef600223bcc77900111dde3bb8008939715c44e54a6f802a29ba50ac09f14292c3e00a8b0e94e701045394a698ece29a259cc2c716712dce3818b0294bf1d8452f4a7d8b1229f2074c03501d10a5e04c8296852b026414a4177812e05da0bac09702e9035e01180d693471bd44d1429381320a4a0d8c025036106b601281ac836700940d941af804a06ba075c03501d5075e01b81d683b300dc0ec441580721052202c0270809126e04d849a93731bf44dc40478042011a022c0210089127604d849c8093008402440d5804603525b8c703136d2dbe37489a096db1ba44e049bf8dd626fa538c02f14e11036017840c894b028c25240db8056036a154c0a105510a9e05082a682ff027c0bf404b8076012a4dec041137903ce01e80f283d700fc0f54409805e102206ec02b01b90aae05082aa881700bc2054411805e10420e5c02d0395071e01681c6839300b40e441c5805a0712591c45b1645103e017840e96d710742e84b698d66120c35d4b678882161433f85fc96cb16142e84b63894615b250ac729142a1caa5b0c6370c7201b23c7c78f00f92d7e2a0875496bb14f43a94b5b84d2099c17840cd819a0d5c16b4b5982560b5a3c5c059100a1e2a5abc6cb0b312d563758b538c1a1c525a8c6b308c61ae20afc15f07a52d3e0be83d0969b1ba438a47738ee600225a5c25b04b20bc25a4c60b12c12d1e20985c6968b151c3ab4a2d887e0fba324c64914591f8e40d87e296871c1c2ff4b4183c60c2259fc2b707060cba59ec9a30e722cee1b989269673079c188439f80d2019c329439d873e022c1ce4ac58b122b1259bc6c905a92cd6291852500d92cce034806b06cd2cc617482e50276036a597c33f128527164e28b2d805e16c2595c2b71525286e01f8a1a96531bf42a789b8964f12a456a4b2582ce138255ec01900362af23c7c81b0f1d2c8e1f1844696430ac416a4b1f8dd6184c3894b1d85221a7a557c82d10da2aba58dc38305e516be58388d9163614142d788d10ed6266258dcb1b11ba236437485af11a2141438980a30142182435b86bb0cda174c466861311912c6e04e87050b5e23442a9875f15ed2c663788738962f1bd439c4b1580fe016c585c0c1022916be04e851b013a12cc2a9850511b2158c2d78b0b0e0e2bd44664b138dd21c4a588c57d16192c2e57a88cd0b0a2c2a2d7c8a9118212cc050809f00fe20b4436805f116a2bd446687070b0a2c0c46e86e90e261c5c5778609066e23245878b09081222c415780d115120b6445c819d07aa16bc2ea831a961f006420d80f309c12c2e5858b0d85821b7a585ca9111612c26416886d155e1b7a583c51b01392c1615b89da960719f43a74add8eb219cc05f4abd85961b7a4ebc1df0b91266650388b889eb010c0fc40bf8dfa1d3a04ec8c500b6017c282856311aa230429388bd115212a456a88c909ea2b744cc86730ac6141446088bd1152154c2548ad511922b744cc875311a22af4392863b119a1bdc2be8a8d1162131426383f107fa0fcc062809d15f222b44eb804303fa06742d882eb0b761b7405f84e093af0a4414688b91542275c2bc8a0f11692be62be81c10baa16c204ec36b0dc62be445a809d11712af645488c1157a2a344584abd8e520dac040807f06ba22e404e839a933312a4040808311ba1bcc55e868b0c7615fc54688b113322c061f884c4957b19143948a8d11620d7455e88b895bb028c050808101061bf437f871d0d161e462e986ba89eb235445484a90146028428284f50dce1bf437f87210e3a237446686b70dc22344546865b11622b7445c878586e61ce227ac5530e9e22a425488d50a0a131c06788bd098a0ff41f88a8d116223742be86f30aa62c0443480a1013e024c414808309ea23344cc86090e4a1914468865b15a21a6439c852b02ae096c1b5807d07a21e4445c881d051e1e1402c4999905a21b439485b305c206ec4cc44f58c761ca42fe85b305c213d2580c6e10e9e237204ec6590dfa19cc33e88d115fe232404e88ad15d70a4434c8aeb07510276050809d0baa078c107820b062a067454c88b095ff233430582e3156d2bf62ea85aa8f271e4c03e4afb8ba616aa57cc6e314ba22d257bc6730e9d02fe03f886d060a)) (q (ReplayFast.packedGroup 6 0x225c42b88cf128a0dcc19c8bb915320b5c197832d14221ce40cf815101520474131807d0f1226743b987d30f5e086c5df810a996f32dc6438cb911c9266e2c286ff0ba2171c0f481e70bb618ec2ff8885043e16cc035899b081132e637a8adb116e21fc49d873b16ea1cdc1c383850cc21e243d387b5194d32de37a8adb128932d61d28769131632a64ac8ca911ea2ee442f88d7113e1bd40218a9d195e32ac39c866312ce32ce0688a6102961e24658c7b502ed32be50b8cad88f2109a655c7351756126434b845717b932a64ac898b11ae227c1d286f50e762dd439b8387070a19843c487a70f6a23d4653ca9d194b05dc6394ca38352187c16c859b018e3072650c347193f189438a4c9d8f42010c5c480e3084a06c41fa87729937097413381fa97e706745f94c998952131264bc5770eed323e2be85b298c71bfc6314c6998d205d261bc191186d310e3c587d3068a0ac44e88c43191d325614686250d31324e011802505b5324604c869c97e3084c32c866304361f4c3c58bf11195323e199819f0435322e0218c8a991b30543684c8b97ba109c1f9841499132a745dc89ac990f0dcc642c339175d320e242844698d731ac27c4c818c6616aa63fc5b3110a181263ec797043531ee0ce8c798ba615f432285ac98ef260c2b8897a98eb126430786968b1b0b1c2c686de98e7010c53080ff018e03aa638c4ef089a13ca637c41318db010c2124bad8cca2eb2635c1650a0131a63c487b4989f010c6274c6783d21742632ca4712ed2f062138bc1085131861588c60975b06a45d64a0b85620b5c197832d019605445054c5f98a2317c22889ac98c718ec3974c6186862d6262fc73518a21a5c62ec45913591ef64ce87bd0435316e2098427117531660cf82d898af161431d85b2953b0ac41a18a9c98ab084c5a14c53868e1c54117832c98a30e1c1c2899c989f285c23d842696370adc58d4c4d865a0cc415f810a989722c4008801500262062624c32f09ca1cea623c14d015e042a622c04301fd054e0a9814901fd310e0a78c2e988314543bd87f8987f116428a87fb1772016261ec013100930ee00988249873010c4a64c378bc6086a61ac023004227ac07e4c33885222ea618c19f135130be1588bb905ae1dec05487af021530b63d487829857179c10d4c2985620d14548871517722c845f382d708b2067c06584bf0f061e1c3bb86d10f521e5c2bb810b184f086c19943f78f1e0fdc4ce4c258ae22472611c91d0cb6247a610c0cf0201307e200842487ef1e0c1fb87728eeb3074368859d057a1dd260ec5750ae61dca60dc4ad01d5306623e8c178efa201c2974c15895612b43b94c13815e03aa608c3f10b61303e2bf85ac981b106c4e24a658332087a531ca65134a298a605c94b06da24e2604c2c705922082603c4b3180a079c270854517c530160f3841d17c5300e04a809903f9300608184fc97ff100426286cb13992ff612e826703ed2fee380882b0126299c46343df87be1b425fcc4c7099a2f1c201878297ef12b406584c687ef12ac1fb84c497370bcc5ad8b9b01d12fd6262856f17e70fc42d94a638e02298a58ac4fd162a1b7a5f8c58516852fbe20085a093a7042c4e9821a97db214431d864510aa196c42c4beb92f2196c4bb4be988021332532c7010a4229925f3c2b106862f9606982d697c70054008803e97c3010c0fd4bdf8f561ef410d83330152042a5eec04308512f6e2be85d30b592f6620d85d097af15c430a85ee975b15c43338bac97ab06a42d04a0b84c6282a5e9c9a50e512f46296852b177e15e43b98bd113392ea625484c509de13b439d8737020e112c23b8ba897a30e1433389c0979f19b42e34bcd8cb6268a5dcc2b117712f2e16c8bc98d9613042ce4bc7895612b43b74bc5977e1b445e1c4b10eed18b63168059101d2f061ec84148f331e6447d4bbf8aee12bc3684bbd833a2a625ddc5b10b56093c0e24bb986822ede0d282d4976b07f40fd818303b12ece25884af020e267a5d8c373127d2ebe14883a8975b166c4ce861513592eae1c38ba9870a26ba5d3c33705a92e963bc879e847b069c19d828b042a08f25d1c1091351231646280150022004c3fb4ba185621b4211ec61704792e7e37a86fb12e92e7637f87270e560d844d24b9b8f4a1e4a5ccc9bb07de119c2328726972f100c2624b95867222325c9c6f516752e462a7855100292e3e1b68b8d867e0ea25c5c9310c2624ba5c4c04303f92e1e13b827b033507960f285d0970b2d842fe4487811e121c3038245043d2e0e245848707dd2e061b98383124d2cee39d8b7516752dee5bd8b7f930e184c4bf4b7d96ea24cc568893096f7261c5bb897e96f320744048b778ae21662537ca6f1302184c4bc4b2d805a2cb25bac6e50f312c3e16186de95c3161c2e34a7785ce0bb416181c694df183430e897694d3002c00682ca914b03bc18548a180d2045244ec02d00560bb244cc041007e1742442c195110922560d489d091230ba4173824d038d22361588ae091130db41d442458bfa0914303488584820712440c58714dd21f63b48a7690f312d458748758e0229a200ec859003921c6424887890db210443a486b907a21c2430c86110d9209642e886a90432194410481d90aa207240dc8451035206641c8818902720c4409480990a22022402c8351009) (ReplayFast.packedGroup 6 0x278416c8cd701962f243ba8cab0da129562e987650c8a1ca43698731165a2cd415183d10ace1aea191c76506460d041a1837306d61bd415889e10e6e31c4282851b09de25ac3228a5489df12a42774a55927e213452a4c718dea1cac39887010dfe19144b58977111e231c254866518e22eaa5ebc76506e624f442488c1108e221c45f87350dea21d45fd895d12c214ac5eb8baa8f231d941b9893d109223041b58731166a0a8c1e885670f2129563b28731166a0a8c1e8856714aa1ada657c2a30d6d32ae2ba87c50fae076414b81f699531e8c3d980eb02ee03ea639c36114c631ca649c1850456086a639c901068a0ac416b80d111bd06260c481ae9887034407e4c3f88a21a5a617c15104c62672613c6f5187d2fc60fd80430935298e1b08a6318e60d1437a82b115221c546508c9305aa336c63086090c4618340cf8c27065a0cbc39c8c4902a230bc5f888c2984f3184158834519261bd439a8c910f06310c3cb84e5184d31ce1a286f50562225c42b88cf111a2ee4548871518c211643c5880d0c5630a461fc32d0bbe1ce2614ca910dea0d1438a845918c20e1c1c28bab0a5630a461f4a6386c2298c6394c1b92ca299e54288f294c71bd439d8b750e6e2b4466d83871836299c5314c73868a1bd444b8857119e22345dc8a910e2a1cec39b8c6108b22eac3c58665101a18aa62fc385070e1bd45dc8be7185214245d44c1b8cc22ee415889e1070a0e0c1a286f515221c5463086230d221e1c5d587c700662ed25efc50d0a1e2eaa533c8bf0a122a42531c9d1033e2ee453181d90f8a0ac41a282d7152231845ef4a63812a02640fd48ff85120ea223fc47f094920ce292872a8f3306a4566472d8dfe332c31d85af0e4d0d8637a82b10e5a2434455887312120d8447e837306721cec66d87391422196432d89070dfe16143cc89050c761ef62ff821306591e6619c82b115320cb419781a3035605443de43618e5a24244858873106a20cc45688ab121a1bd4158876911fe1e644808cdb06c224142008aa5120e298c481852b0a5a12a44ce86d10992032c60e43618ed221cc41a8833115a22ac37a82b106c2299c48389030cb614ac25487390da22f440658bf70a16317c1a082d68f33242447f8769074a21cc41a88ad11561bd43cc82ef11be2a7439d873715a2336c1c38661120e1e3c3c983610f621e94482890102ee100406880fb18361322627c7f109352fee5ce8525198d266e29f853b17c51cb66558cb3074a313c654899b0dea336c5fd85db19aa335c396865b0e720e1c6398951195e257a639c88d0642270a396cbfb19ae335466d86f518e632dc39c8387195e3334295872c995f2ee415889e10dea2f9c4018a1708f232bc2108043080223b2396c6f50e72257c4b08ccd12ba223437f8a170a360cdc3968696996f335c66a8cdb17720ac44f0865908fa32dc2968cdd19a5335e0198037111e06a40fc4cd399aa2ee415889e112be221c446899d068626b430f83ff17a932de66a8bb90562278465b8be719ae25ac4b681a9111a10045ff86ff19a5335e28d870119be22342008cd699bf223c401814b11da32e60688a60996f257c4b081a90b0a17240e684f511d131ce15889e1110625444a681a9196e0b645e48cb90da12fee2948ce119b62ee437a82b119be196c39c89a3070e32446718c7518e62fec28d870114ce1cac424833719cb2a144184ce38a5233844228a6719c5324604d8c9098e714ac66d8bb9056227841d28ce517ce200c4d687a30f6605dc639886e99cb221c4ce8c8911d12fee2c78bb90562278437a8bfb111625745f388eb1006010c6574ce38562278444188bb129e25342958be70952317c54688e699c3027c05185af0ad9337e15889e1199633444a9889311962584295852d19bb2f9c4014cdb8dea0e1466cc6630e71280e3278a0299af0cdc3968bd499ab300c0d488c699a70cdc5ea85050e5b18243964cd1999625b442a8a66994b0ac457188f2994703f43d98c65828e05da4cdc6f50e762dd439b8ad10cb219846528c65013e028c2d788b50ada13544cd4c659996176c5dc82b113c233345f38c650352328c65b8c0310de2eaa632c951111e231c6328bab199f104c24c83fd084133364af8ca311d1332e1b08ca78afe18ec016802f0b65329637a87370cc21cec1c2838715a22dd41d289531126232c3c7879311de1ec43d28ca6989f0ac44c58c4f194a25e40d482d911e203444b14cb98ae615d465c4ca592aa2ee442c88d1119e215c44b86f506c2299c4c0896f0a5614b44788963153a200c1c286670e71313e4aa88cf112e0e9437a873b16ea1cdc1c3838511e22a74627878f0f261ec43d28ca4999315c43684cc7973a2f4c1af8b34998b12a415880cb021202d25e9c6ff17a52fee5fd88c294cf1c045334cc383fa07e412c82969983126c02c87f4997f13cc2768109020a141c4d44cb985622ee45f382d9135726ac3c14cb78806187c5ea43618dfe277c1b0887c996b0fc45524ca3953a0ac44f08bb90352300c16c80d1110e31446518baa996732d4655ccb7197232ac6598c8511c9200e3c4899d100614bc25489ad197b0ff465dc507098932ce1b988e4995732e437a82b11772278454e8cab14221ce46428663116e21fc49d8cb3127932ae37a8373116e21fc49d8043195e32aa65cc6f50562))) (q (q (ReplayFast.packedGroup 6 0x21442608835063220644098ccb01a2033416c8d07034614445fc44c190a2003c006800b104a1b841568d130bba1304368889d0b2229a438a45918a2614442ba85731056208c00f86290b221e0c264876f1a2b0324418489d913a1c4a260c00f001a002c41286e1055a20ac411801f1a2e1c4c38b86290c4e34542cb84c105b220e4160883d06920e0c5fc81d113e53456365882b1046007c266859d0252345268bc6cb1056208c00f85110a2612f42cc859d0c5234560d08a969a272144007800d0016215430985710e262de425e86d08caf1a3436d802f005a195c688c8510ba616c232bc00f001a002c41288610dc2182438a8713025a1444156806300ca163c32b85dd1a0e29a44024d079056208c007800d003e002c18c88191026332c068878305b2068c5e386d1165b16542644a69825a1444007800d0016209437082ad1056007c5348839058220f41a38b75134626b423e8b5b102219a2534cbd5035219e626182d882bf057c007800d0016011c36b8a2b0e4e1cac40c86090c8a18d4677885110aa0c5c685880482bf1bd4282800f001a002c41286e1008e0ab44158823003e21240af88510cf2218438987170476189c44e8a690b2e133409482d30f0620e45e3831903422012534c00b001e003436589cd103522763688591098919e6007800d0016011c42486d7055a19e4394833705be2bdc40c46798a0a003c006800b104a1b840af8851055a18d442a85710da212a428d87f682bf1b6c017800f001a002c01685b30c1219143898860808f003c006800b10e2227436b8d07008e21945968a690ea21d4c33d86790d46057c0484a69872229a2596cd110db600bc01685b310a2341c006800b001e227440c82ad05aa06a45964d11801a002c007889d10321b5c19b87291a1f0d144304d0b83522ada596c8350bae342a023cb2d0bae0034005800f113a206415686db005e00b44028047066e0b540d488510b661824319864510aa21843788714808f0034005800f113a20646838b2d100a011c1ea816f10260344530881a808f003c006800b104a1b8436b82ad0db620ac411802f003e00b414086ab0b6621440d482d505b207f419b80d10196034c5e4872910c21ba466586d1196e15cc60e876f0f021e0c023851117fd2cb6006800b001e227440c8d07055a1b6c59688511a1620140d482d91a1b03444184d0b805200b46864d07801e0034005889d1032210419c8d069a1306a42cd4d07801a002c007889d10320ab457bca8510250fde37a8373001e003400588250dc20ab44158823003e0b5c16a8be7065a0cbc4e0873b14220ea406581850462098c0a88a0b09ca0fda44ec2c1113a20f419b8d0715ee219468588411a122124007800d0016209437a86e3055a20ac411801f167e0cb44e08a1113e60bcc1d583a902a2098c0c580af023608a44ce89ad07ee1eac2838c469a1b0a941084d0b801e003400582c1107a2bdc432889d06ba218419b8d0b001e003400586f50dae1b7438b8b3f0a0a040c27e88490a121fda685c6f5058220f42948b749a13003c006800b104a20f43718b9295ef14f436b8af69a0f0b0441e86d706d60e0c43287510ea619ec33c8d058aa20242681c5730aea1dba680c29103ed33fe3a885510a9e0e4c0484cfd8ae615d44d448898522222267dc6350bf933e613489ae99ef100c1fd89a899eb182430e8cf38b662142678c163073533be006800b06ba0b2a676c3630e561cc436b824f05c933ae0d58ab699d318fc31e806c99cf0d8c1b2806c939f1ca4393836306ca273a525c7290e4e16b409f8a4a99c707042d64cdf85221a7266ec35302e60eba66bc2f314aa0ddc3c74cc18e2a1c4c1a9835108a23302669c59b199b1b3416a49a78346269a5e7c585179d332e1aa86290e2932de2ba82b30da132ce1a282d698f7153c343875698e31d8c5ae4c5f82c203ca619c5870b122072614c479175b055c4ce4a5585e6099417a409d813a31cc52a8345111a2ee4427888f118e30a462f8bac97af004c00a803c97a310242da4bad868a2f5a5d4c66d0b9129561a286f50e2a1dd64e88609196d027663982b1013a0cdc3ba89670f232a1447a4775866e0ac444682d70f2203443ba88ec909b026c04a8c328f230cdc446895f0eeb0cdc1588c7b05a90c8e2958736813b0dcc1c28383070e1a3437a82b1013a227c46b885f11ea2ee454e896701a22a143ba82d9064225f40cf8c71196632dc30486330646261204ec37306d60ac404e894714aa259204ec09d0f210c8e332873708ea17ca04ec6f506e62ee45f382b113c21d941b583230a0a159428d8525013a2fdc426893f108222dc43f84a917522f4c3688bd11285213628d809d0a0a1d941e882a3166a21342548a8d10610c8e37a868d07060e141b98bb90eea2f9c15889e10eca1cac39887010dfe19144b58977111e231c46488ed0952034454286d1098e0c8c2bc852b19651e461b9893d0eca0dac3c885650a36027442483d105462cd23c8c7910eca1cac37f88e9175a2f5e446895e975b2a745dc8321175a2f5c4af4bad953a0ac44f08bb9070e1bd439b895f0352300c66b8bad12c11e46322879094ab23cc0688a5512f6331e0d482d894ab235452a4cb7833a2f6a659cbab18a2115460a84c899570f842044c7181a22fdc2638c1519511dd6158858f0352) (ReplayFast.packedGroup 6 0x31261aa8c9e95ef1b941c58a0b81ca0bca1fbc83d07ee282c57b4361801e0034005881906c2219257bc831001e0034005887110ca002c006800f10c2075440c8383056e1b9401680d105e22bdc6248c7910a12bde007800d0016206443286e5005e00b457b836110a232362ea8a6a98930b640e68029005a06a441a82a517f3175c1054af781a21bd41c182b70dca20ac411801f05b22dd439c8a1105e60bc40c1815516b6038c4ce8c1d1919282e42e883d07ee282c41c88650dea0e0c15b86e51056208c5b68b7514220bcc1788b5b02aa01f43e98af697db14443894af78dea0adc1c18c530dca011c015800f001a002c01682e905d60c6419b88050e2a0cb40e88c270435282e432800f001a002c41283450dea0e0c15b86e51056208c00f87151522314c5b68b75142231246308459141631021d8c2e907620baa293c3db08650fde29e83f7107a003c006800b0ec6149c05f886095831c1427e4527801a002c0078527103220c41578a7310912aae36a874e8a4f011c015802d05d20bac29383b10ea9149e023802b005a0ba41e382ea87ef0fdc293882c8a9b153427c4a7381a232ca293c3f7011a05ec38286fd0e921cfc03080650a4e15b433984a4905b15441ca87630ea50fde344868701210756023802b005a03de1ae82ea819b09c41544047801e0034005804710d60b0440c80cd0dae0ab442480f703aa1cac19b8af681ef03dc41841d590920034005800f05822064066875b0ed221941fb884081ef2124007800d0016011c43582c1103203340688a72808f0334007800d0016209436b82ad0dba20b43718cf519fe0bcc06f804710da13840ea80f710c929ce007800d0016141428d87f705bf12a426341d58eba29ca07bc83119ea0ab4007800d001620943718cff05e6037c36e84e108260334177804710da33bc36b876910921ca439588450a0a146c0ea87f701ee1bcc212873908022fb20eac00f001a002c42480cd05de33bc36b84c709521fdc3b48ac0808f33fc02382df067a0eac0b98830824b0eb409283a8808f0ab4007800d0016011c00e88250dc6075468c8cf519fe0bcc68a884905e207344158823005200b467986970d3e347c1408291133a20d41058aab0baa2142555ccf317f2208c00f8c1d155533ce007800d0016011c00e86db005e00b4304861f19e50b7e156800f001a002c023801d104a1b8c0ea8d1919ea33fc1798d151a260bc40e682ef019a1b5c41588230052007c01687830f1e346c1408291106a082468f86970c123484432875b0e520b7c1654d2199ea268c68fc0cd001e00340058047003a196433088651a3b1d6c05f4d1b83aa33fc007800d00160334023801d0dae1a7434f83a90cc2182419b88650eb61ca268cc28916b61a720eac00f001a002c41288491a261b8c1568cff05e20334023801d0dae1b6c4158823005e007c0168d1905122e4c0ea83ad075218242298845066e04942d9872f0f0621442828bc715a93466156800f001a002c41286e319fe0bcc68a88491a26011c00e882b1046007c40988450932125c4ce89ad02e6033c1d58101025a345e20f84cc9a2b03944184d1399fe003c006800b008e00741478d1186760ea267fc38310ca033467a86d706d633fc3a94cf5801e003400588250a521b8c29e886519ea341e37a873a99eb14f46834b9385122d6c34c40cd801e003400588610dde0334007800d00161b5c36e80610e261c542828345067e20e443688490582142441e87f7172621943b185370ea613f41ca811497f32124007800b001a204c5fc886b0582206406386d7055a2fdc16b8505066e0d1419c886110da30be3b4872a97f32fe4007800d0016209437182ad19ea30bc1794cf5855a003c006800b104a1b8c179836b19ea341e1c1886499eb1b5c5ae4c2f985e21943b18cf499ff1d7467ac36d108133963778712985f003c006800b104a1b8c1568c2f10820de45fc82f2985f003c006800b0ed2218437480cd0e2614144248d150a121fdc29986dd109212b436b82ad09fa040c05a8bf981c620c25c9c6e9001e003400588250dc6033438988490a221c540968047003a0ab44158823003e0e0c6298b7519b6284417989ad02aa2672066c00f001a002c023801d0db600bc0168cf4808f003c006800b008e03343b2886087ef0ce41fb465783560d2c16a40cd801e003400588711726011c3b588410cae219406682ad0dd220ac411801f06e60cfc0af8a0718a62844197832d0756049c28889ad185d2e4e023876b1082195c43286e9019a2b6a534c38916b6270232bc75f008d0336023800f001a002c41286e10ebe2192023c00f001a002c41286d7008e195c06686e10dc6219443582fb0ea1033632b86d7019a219417ec53d0e9d033636d802f005a34440668841001e003400582ad1056208c17e8a69107a0de417986f51726268c508815516b626743be881710e22d6c178868d1046003c006801f0016175c40281d10cd230546644a69801e003400582ad0582206419c8ce510910bf602380cd10820bf432b86db0b910bf615681cd05fa20f43c2c37905e1195e0668841001e003400588250ce621942c8c6e1098319640afc6f50f09033606688650dae19cc67f874e819b011c346800f001a002c41282ad0db620ac411802f003e00b437086f51092057c43086570b66)) (q (ReplayFast.packedGroup 6 0x21b418b8805035227ea024c0d1005e21444248049074a00a416681ed063d0126068802f10a2003c006800b00920b640d1806310ab100440d4063805e21442648ac316ad0126068802f10a220ac00f86cf0992100c20083fb00c61dfc3c1804902e60402424c34b03560b72422c40118d920f62b184fc83ab0ce4699409181e20c42030c02f10a2003c006800b0e061bf442a861310c100a60178851108a2124200800f001a002c412802901f2011c030830b01be135c409809110ca31c452e870316f22182048c029074a011c015802d107a1b840178851080203e4177882b003e034469584cd099203ec22c86c70d9612b427b8127139a32a40d589ac80c300bc428884510921004007800d0016209401480f900c20dac1c6838f0722045404888650dea1b8439d8529140a21840ea88191a1a1fdc259851b13f134362548d0d09912816017800f001a002c5bc8a050fee344e2548d0f8a121312663c1a9198e1b344e648358cea3412155c49305021ad2032c3f50ae61672031c823003e0ad4159876e8053011c015802d108a20f40318849108203e4014802d0556019441a4a4581be2912682c4a10d6133be50b849c80c7011c015802d00c620f2653c53d191b1d7c5b949ab94ea1b1438a40639092210403188591356175c41a4ac39056208c00f84c9099a1b3c5e3845917ca1e0a4d5c00f001a002c40d82ab805e21440d4882b1046007c20089cd17fe2f5436586cd0aea15cc22c84c917ca2edc4d54063801e0034005802f10a221040318b951009018e34680f9008e018c014802d0555217637e87590ea520f617488388fb3078c18642ab83c62d04155820889ef05240a5873a87ef0c1c27042ab84de0aaa032c1e3041900be42e80f9005e003c006800b005a0fdc4028a6b0ba60074561806506d613dc4308cef0fb113de032836b158600b40178a6b001e003400585d3003a0fdc40280f909ee1f664328391175e210227bc00f001a002c016802f14d6329c42a806506d6174c00e87d906c3196c4e0406580ca00bc016857d0b6618245358845001e003400585d3003a03e41fb8805008e13dc32c85bd0622037c007800d00161a64148886d107a2064409804301fa03444384065805e00b42be85b314d6174c1fb804700561b7c032870b0dfa1c7c43282eb0dc20d82032c02f005a15f42d98a6b0ba6011c031800f001a019400588610caa33bc5b8886489ef00bc016857d0b6629ac2e98063001e0034032800b0daa343c646821f10c21954677860710ca1d5c24384f7088932362be802d005e29ac68786d50ba60fdc023802b0e16329c42a8d0510ca1b841b08c8d05d134166828756991b003c006800b003a03e443283610cb60c4c6464d0f81f2011c0f485d109ba0c42677cac3005e00b42be85b30c121f6438a4c8d82be2102561c02d005e29ac422800f001a002c2e9857d0b660fdc402804700560cdc1758819158620746538d0e95870034005800f008e00ac016833705d62064304801d01f2018c03285dd0caa0ce44368c8d0d320a043b48ac30fee1bdc677836b072227044324cef866e03e4023800f001a002c1e8881302de010c08080ff05a6037c0fc81cd0621323607c86590cb621941c886fd0eba1d425fcc6ef0e292f2607c806300c20e5c1cc83691652024234ac7610d2920f607c8047005600b418982e88fb3003c006800b0de21ba440e8ca710c11a561c8875084b3099412c83a887ef00bc0168c8c81f303e4428869510b200bc01685d314d503e6007800d0016206c1fb884119de34d41d4869501f234dc12c8bc9107a0ffc2d0818303de075c14a87c70fb12f2669a8d37039a0fdc4208cef07520a0434a8859005200b41458bf9106920f61fb884119de34d41d480f91a6e09641d586951056007c5e48127135a1f5c14a884903de2fba07cc00f001a002c41283f7108233bc41e86e31a6a0eac1d48d131056208c00f823501f2049c22c87870f061efc69e82f705e2051c36682bb05721ddc1fa859d035a07d41428429084a11bc3c74d3d905603e422c801f07ee21046778d35075208d41d58127135a1fcc3eb869504b20a5442481f3080234ee2148d39884a11bc24e40f987ee2104677883d001e003400588250dc634d41d4823507562f241ff845308520adc40980f905e52f26007800d00162f244384d37907a003c006800b104a1b8c67789f29793003c006800b104a0fdc4208cef107a1b8c69a83ab1056208c00f8401099a131409186cf095a12ac5e4878705e2060c3bb4d359a2634ce41c8047005600b419b82ea9a63011c0318061005600b41b482ea9a5f18746954695801e0034005882507ee2104677883d0dc6344c41c8047005e00ac01682eb066e0adc17983a907560a4441a881301ea03e4424884515f221442008d2b0d2a10a2696c3f3135134ae2008a750d961322682c5411a0934a628486ed0e2d349e2548509098d2ede1a58bb69a4b0d2c16a8d2384620ea2690c5d70b91347e3df81ae8f4726b43d14d139a2620c268dc6ff136d30c61a783a8834b06946184be5869a2f9254dc36d1535346632d8b189a2b1cec5088c169a270fdc420883d055e212467fc339150933d61a78a8499e7060c4d44cef87ee21041b6883c96f32144007800d001621543098b78993f19943c7438b8dca0e2c17981550e75) (ReplayFast.packedGroup 6 0x34451a4d3d846a0ea269cc171075534de309859a9a6b14243894c4581be3112670c53d19c134ce14381cf03f531661598c589a63167436682d89a1b0b0419f892699db0a94359402d8e0600b2674c60b0bd9339e3638ad4995304f45388c078032036a09dc2e905ca04ec128806c980b1df440b4bfb84b633625f1c7130e2e188c1a4878293530fcc26182dd05ae08e40c382b513512f5e13e83a3011a1a2a5e9c5830b652f26234813f00d92f0e2578bc2978b19d429d8490975b09b435a4b9d8de613b4277873b08ee053c05482690f2626743bb8c1d170b0af43684b798dfe1f7c1b2872a96c3175c59ac1e10b912cc63138a8a95d31bf43ae8a21157229742a883950ea52ae63ae86fd15271a2453bc3930ea1297645a8013002200544354a538ece0a9435d4a4b8e72284427b825d1339289e4a48a93126d285601380250b41281602c880f0c55280e1c189a305e2196452948139152004c00a8011102527e615782f093d30a3c4d749cf835627e2005c00b139d278e0058ce69337002c4cd49c780162f5a4d9c00b1405269e0058ce8934b002c5e948998016292a43ec00b180921d60058be290cb002c60340878016021a42cc00b170902160058084807b002c01e40898016022201fc00b007d0106005804090ab002c50a464980161922428c00b166921060058b609073002c59848318016289a415c00b10f9208e00589e88fef002c4d947ed8016271a036c00b00d91f7e00589a48fb704c408a45cb8cb217421edc6d909c10896005889881f3090410f40478016208a018c7690016011c1ae808701121fb401880f906320aa4033824b17a61ca436986fd0b9503e60058031008e0d7404387ed044a0f6c36b872901f2092c23482a900da194c09e81c105d90f6e00587ed05ca091c59a4225801600c4023835d010e1fb43988b9d0e5633b436b86fd05520b9441081c1104a0f6c404403180160d74042803f007a021c11280310e561b5c4f187f68063002c01f803d00621f6c160830c8fb7002c1ae80310fda20ac5e98225008e021404387f70e52280c2348653049e036c176403180160d743f6882b17a62074112836b008e0074042808700621f7c3ed831906262094402881310d61fdc39486091406202437c82b70ae21b8c368859b0b320f744f982f303de06840e980e501621a643bb865d0f2520ae005822506ba021404387ed00ce1fbc1ea83130fee2cd451547f78dfa0e8a3f7c35d077604e409a872b04a71b5c173422586ba0f44412817d0016011c1ae87ed17a60894501880907b6208437e8a2b0ab21d4a112c00b007a010439887290ab21b54270404780160d7404387ed0ece21d441587f70fde019c3268bd30e6214141128253038621c4254804709891fbe00587ef06260c64415876706ba021404387ed10621cc43958a270c8a1b5c37e81c707460bac09a83d09063002c3f68b349057002c3f7831310d620943f688750ece0d7415186e30fee0adc41580f90c8a207440489cb10e120ae00587ed10611fbe00587ed0ece0d74042803f007a021c3f782a5054620ac418cb350e6120ae0058a270c8a071c53b82e5027a1b5c39547ef80161d9c1ae83cd07aa1fbc50a8a270dae04d417347ef957e1ca436b830d0745190e2388bac87b7007440e865b0de21b8430480310fbe1f6c2b88ad11382055c34b8a170b3616642f689c3030a113c1ed82610efa26743c987ef0ee610cc15f8bc48b971a2c44c40f980161fb432185cb166a03e22e5c00b007e01040eac5850cfa174207cc00b007e010407c800b03aa21ac30487ed134a18d400e83650dfe1cac2e5886d007e00f456b89e7100907560ea88208b971d742e548238cb222622e5c821001600fc01e81d510d60b044f141d5801600fc02089a301f319645b24029801600a2030c75b1571012620183fb134d011e42a8808805f161433685ca805705bc2b640298ed22fea00fc1a7034226a2007c1a305660b62006c0d1198d002e41880f9005200bc428800f001a002c024883906260c54420880514ba0754023801f10ca0184015875b003a0a4430583a9103a0dac016c67d0ea1007e023802901f2012441c8313108200b40b9817103aa2814007800d001620940178851062a20144158823003e0dcc37086f5142227041d4825d052226743be89ad102e18543344047805203e4024883906262104016817302e20754502800f001a002c412802f10a20c54402882b1046007c42c886506e61b8437a8a1113820ea412e877d0522267440b8669135a2ab40234859805203e402488390626210452e81d5001e00340058315100a1bf4015875b003a0a4456b8ae90751011e007800d001621c2016c02901f2012441c831310820754007800d00160c5440283ab075e0dcc148886510b200ae52e86fd009220e4023802b005a0bac01480f9062619cc5e48b578eb21d4259bc7f31587010c69c8bdc94bb00a407c804910720c4c6984a05801e0034005802901f2012441c802f10a20c5440283131082069c50288610c520d4438a86c50b352816007800d001603e4014804910720c54402831310820a2c017885103aa08f41d4881d06d60dcc37f88650cfa1d6c3a84049801e0034005804910e127e66658355166d21262eb8a2280c71d9c3944049805e214401480f9001e003400580d10092)))) (q (q (q (ReplayFast.packedGroup 6 0x22e60ca81c6916b031417648b189662792456c1dd061122a606780fb0d8e131a434c6fd0eba28aa17ac2af05e920a62ba81830b3516be602866a8a630f842e844ed8326071a23bc6210f050a1e31a8726831b049c1d5405b80b623020c3c50f0a1a26b207dc3530147144c38b40a18a220ff4262409f8a12281a049c28913d1020e1c887528103198c1c48b6c80ff06ec175405d808628ba02dc8d511520174464805b11b221a4049808100fe20a4041809f0142028c294853d0a66237446286e10a1212a426384c50e6e0fec5ce40a3813e028402d88d9010201fc04188bd0802028c46e86e101f61874313862911a21dac45c8531031a27340c38d131189061e02d88d90b5e22f420086270c52063430988cd0c3a21a4049882909661c1c27e8103030e2fa426485130e221b3c25584ad0f0e1ddc0c28332830f016c46c80931052033c02c878b0fea1f046778bdd035a061c36884bf140d063636585730aea2a8426440fb880229d469587150e2616842b985750a2208dc55040a380b623643af876311a222e430e8d2f14ea1c5438985730aea0d442888aa08143016c46c86c50dd223743af88d10c3a2ac202ec5af1152016c46c8d41010201fc041809f00ba1b2437386ed0dd21bac46288dd119a14cc25984f90ec6110c45c8b0908ed0176454809f00ba22f407d876b11a222f403f80810106027c051818d118a22b446e805b11b212cc2768287189622c438a87170c46144c05048b180b60d1446c428780b6236403f80810106231425985af10d2024c41482870e2a1c4c096851111621c1c46683470cb62b444d68b6d0506314207dc8a900fe0204041805d013e028c0c688c5096616bc45c88b1115a237404f805b11b212cc2768869012620a438388cd140e0cfc1b9815f0cce199428987150e76186c07d88029163350458a48ad8966028c2d78d410e0a2c52298c869012620a41a78a35151226841fe8513135113b602d88d91a82020403f80830d861b8c37088b511ba1d8c38288b9161a11de67a8c4a831b016c46c8509031a1b8446e87631331063625485091a82131c06888b1098a34a438983f107fa0fcc11d85b3154206740e088ad008607e40c7818d0da1028e02d88d910d2024c040807f1052020c294853d0a66237446286e108ed027e2d7805b11b221a4051809f0126020403f8829010615b467085290a66237445e88c50dc21ba423bc5090952131c06784c51a521c4c27784ed0e6e1cec1fe823b029e11dc67c4287896616bc6a0860d119a1c1c27c8443161102864348093105226a451a405d80b6236402e83370dde182402d871511b1017630485af00b62364051809f010201fc041805d0ada3384050405d8c12016c46c805d11a218cc3b588cd11721bac573405d80ba22f2050c53311ba231402fc6e91a690176454860900ba017c02d868d0caa02842d788d91a82020403f8083050e312c0688d27118a14cc259870716290a1e454805b11b20a1c554853111722bfe3778ae7867e1c52391c6dd096e036c175453180b623643b1831311ba22d43748b74850f016c46c8869012620a40ce81c1115a010c5c4828705220a3445c876311ba1b843748b130e6e1cec28985110cc2054c4d740a1917a016c46c8869012620a414180a111ba1d8c45c80fb0a62201c3be828919ba1a7c34c849904d20164267c351075103ee0ab814b141902862d785290506016c46c808100fe020c58985130a12144446280a109661c1c17180fa850711c423e869681f73504040807f010605540a58b091896034407d40a190d2024c414852f0ffe201c4d6877d0506198c34c405b810201fc0418b0701421d943b4875b11aa23446a388b911ba22a446088bd099e232402d88c50a5614b4370872318c62334557c65b02bd1c8e3708869012620a419b837319b60eac39183a8899f02843b288d111aa1da445c875b11ba1b846a38529115222f44608869012620a42c784cf15fe0cdc37a837319b628441d583a902961c8e0b9828f1005133e20088a900fe18243918d2b0b420314068819d11620bac55782c110f10b8e22184f88143338446e80a10c12028c04f8b070ada14a46a0808100fe020c57388c90a66133c46288a9118222f437984011a56168406882e311621bfc51586df11720b0452188b495cf235467088dd0dc20284051809f160e15b429486450c76234456888cc932b17544ca4acb95ce0ea2050c8d519c22c1c39883370146027c2b685291a82237437080a10e4e1b9c45488c117e61cec45883731595028658380a3013e15b446485330141080e2e885c70406176a050c8dd0dc22c1c39883370146027c2b685290142020403f8083118a1bcc39d87371152230445e82690cb2100435b8a3511a222c46a1835d06fa22e257fcb0711922bfc2948d470e612bfe58380a3013e15b43b288d115fe1bfc397405b9a8e1da445c88dd11a2016c466865b1a91016e2718b0711722374434809318c60cdc02d88b506f20ea41d58289029630646a4c6e102bd016e5838c630e02017402d836709662c426a3c769117223741b98d4697e7034451a8bf305b9351e46e8d458dc2341a6a1c4010dc221a404988290de612a439b84c9098a198406780c90a0e267460e89ad0c4229d26a0c5850afa232417188c10ade273445e4d3f85d202dc41c4a35950a) (ReplayFast.packedGroup 6 0x13d40ce8427084a0fc42278a6b12822ad41fa8349003d371e1608aeb073203c41858315062215446e38dcf1ba237326ecc1b11baf1efc3c34dd18aa21c0c3828dd1073207346e587551bab3754475809f11d137566ea896f013e258a6eac6bd1b4e241c6e9c33f16a5369e1488be11b4d37460e6898b11ea24341488be112b1373e160839901e20c442a886fd1b9b1d5c6e5c55101e20e640458b390b8a2e4427084b7010937263af87549b8f2bac1cc85510ebe19cc3aa4dbd8ce61d843aa4d7d85820c545a04aeb9b7a0e5c6be8a250a7a28746c38dc31722138436c84b7044a201443686590cfa19cc575881d003a37163068ad695d72bac6e1c41b083a00440204aeb86d62e4427086d90daa12dc112880510c21964339874515d600726c3c1e70b12004c3438b6a8b6f04dc0bf43db9b0e2a842db83da95571d3c55586d309c210745504b5f83d221d43438b5e9b83183434c4dbd858235f41888dbd03d236fe2a788749b7b0b046be831103d221d434387570daa36ee0f4887d09c12d163828b449803281c1978505180136e609e80da9b6f187453a4db580860a446d481fd075203140ce833705d936ce38186830ead35f60778d9d1afa36b46d8c4d90ba136b62c48587007935f66ce80ef05820734181830703d2078c0f389c710fa00f463d854f15c21bf438187551afa36b26d7c83901b6019c0e34dad8ebe176a6d4c04301f935f657085d31b4e1d8c6d488fd120224346be89089b5320e40ce8da91b5713d44784da98ec620e40ce84f51a0223926d3c95912a625543068aff0ec624ea6d2c2470551368e36985d09b4306ec1744d9f83d20e5c1844d9d8d0e1a24650441988322e426cdc1c3027616ca5c8cb91096a13826b1c5391ac530c60c1825f045630c26ccc26d0551327e3338c9e94a7175c5294d51872a1d4262ec50909e10d6e1ad835900d930c60eb8d51035d2dbe1a786e918620eac5b78a89046a292c0938c5c9b2f1bf46cac75b16b9364e18a82c10275364612182209b1f0e5c0f48d5d0dae0c226c6c2130bfd2f7e39587270c96278a0c3c6e10df6336c0c38bdf1b1719842958c0497bf0e1c5df86fb17be1e3c5f1418799b62efc37d873b142214b43c7899d030e2f8a40ac6e11382284440a4d3d847634f2691c2371a452f2615c81d10f09016e02d8bc88277016c09d4b7980b62de2014c05b0051002e02d800a93c7016c4f1499b80b6266a4e3c05b138d26ce02d89b299a3016c66849a780b6269a4d2c05b1349226602d889890fb016c43e486580b6219242cc05b10b1004e02d80128023016c008401580b600525c8c05b1721192602d864890a3016c428484180b62102440c05b110120c602d88309057016c415482380b6208a3fbc05b0fed1fb602d87ec8097016c02549bd80b626f2036c05b00d91f7e02d87de9b130b5416c859d0252115c3c34d8780b621d40088015002601042e74d858dfa1c044ba4d378ae234da6c1c05b0096082261dc05b002a30ea564c48b091e2b22412c05b104a15442a78010904b016c2a8854f00262e444124d8180b6070467185b108ce04ea6bfc251049e0bb26bec33f15fe34a4304860d1206241c2c28b09154135ee3718d7986da31f261ec05b002a30f262fc05b061a173462f85c89aef12246bac4b30a0622c427c8d73826632ca6b8c0b701e535be13d81ea9ad735a44c986ed12e935a637486f312e5087e30285fd04ee087a392c05b0dce359c6b48b9f1ad61c944f1845d0b0a19f42fe4d6d84ea087a6b5c05b0dce359c29289a49ad3016c28f852113c626926b3c05b16f21c9a6b2c48507d211126b1c05b087601b428e810f09f9358607783109abf06dc5c34d5d8d121d5a6adc4a50ad932ce0b08cb2978b10742508bc49ab3183448e4d578ba617226aac4010841354e3b58cec9aa31e543dd4d4f87320e5c6254d4d86a20a3c1d44d4b89320ffc2104c7d8dde0cfc15b8a0715fe2efc4f9832f065a1164090860d0f0609640c58c7c9a8f15641e84d4385460f526a0c05b0d661ac415184a310a2208c3984d2f87060adc17c4cf9847e0a9a675c36b07a533a60f485c899c30adc4884cdd88ba111a65fc50309f204cc08a4cb3817a0452650c05b0022271a64ec6850ea131ce02d8013002a00444304c5f82ce26f2628c27b10eb016c43a49eb93d6314261bc6fb186d280e15b8a02813b0b3404e4a6383da298a629c61719d5229616488a498a300d464e4c37895232fa501c6e5140502760f6809c803f009400f4049804a0122619c2b1196530a61668c7298331bbc6294b7d8dea2df2609c2b114e52cf637a8b3c980b1b8439b4bf38ae233a256dc6f515b51e163728784977f1bbc6504b9d8dee2efa243c48f090d2dd62b88a9496c319dc5b046438136190a5b3c039185107962c481e4967f1bd45ba4b158dea2cfa584c70716cd2c1e0a68c12845f08bc61b4a6584e6299207cc19501f12b9e05e8c5e956316146194aa980b6004c008801510d92a8602d8011002a004c1124a1b82d20c424fcc1e3121527b602d8a1a90eb004c43a49e9838a16ca4f2c19d07e216d24d4c31307220c224ccc38313e5237600b81bb107123661f2840891ab176467143ed87da11123b8c6ef0ee1234619f8888919b070418c82e491930de44fc48c1846e08cc0fb48bd839a27b20fac1f50851)) (q (ReplayFast.packedGroup 6 0x30446c48b83062e243c1fa89250d7e19d42e785d10ba6161c4bf8089035235846f383b9077a1204578859a9b1316242e886750cee004a608c0f1071e0c42410c6e11146236c1fa892510c61b0c35f841d083630244ad8c5914f6243c60883111ac2037c07889c7104223dc6e8829f030229f413f85d31b5208744bf80c7130e06a40328c530b361ddc6c44c59883a0e3c1c68de098231b844ad83f5124a104c0e685c30b7e23dc02184f5033a06a44bf8c1108493086370898d12d2316461088f70dc21b5c4b483f5124a1b0c36080d1098e2a142828337068a30bc4c94d8392fe319620084c898430e943708c2101e236b447b8c65121e078c18b8a7b071a317c4ad89c70baa10744bf87a30ba130861d286e11842243c47b8c6587ea1b8449288db10c61b0c36080d1098e13245428ae308aa04b411b89ad0f66256c6d48c6514c1316637088a311b60fd449288630d861b0405280ef0592308448788f701a2131c2648a8515c6316422a812d046e1e0c3b783f312b532d616481e9071a3582610c3170fb12e0e186830901e20e346ed841d19412bae0f183170bae2baa583c0ef1b592bae62f8a7a8f4703c46ef8b75130d1a9613786b687eb1a9426a86e107ea1e8c35282c115d62e0c4108b071ac12e0e1fa86e10f4637345758d7d121e1a9447b82c10dc6161c61080df02d2256c65a8ca1091e2e0c2e88ae1060633cc44888f7018a36a2679c5a71a7d32d66be890f0086037c46d8863058209540f483090ba20c4c32c8dd11bbe252c4c68987052231d434c8bb501fe18443ca81730f0530863d18aeb0d4a0b041888b0783d2266a575c6a502d62bac29d89ec95d71b841fa86a50f462b4c0b586bf0ba2173c2c3857d104225fc0778a1d1bca26344ad853b15d609bc0084aeb8aba156c4b486b70c1229d2569c16b091e09f4517c011002a20823d1c6a503ce16243d18a1d1afa137c35385d08f471a9426a858903ce0b0456285d1091e1a9c59c8169194237445c381bb0bb51a9e247816b04fa004a352c3f50dc21a944ad88f7145e10743538c21121e010c2c481e70302378c4a5841306d6236c43182c10dc61b0c35e8ad3084a109c4d8844f15d6066c1098335065a2c1c08f87a295d71b840dd8aea9843079c18a8a1d036a059c650826f1b052b4e45188db10c60b340218da9084a109c07f844f02e626c43c1877b0f3e2b4c064896895a71dbc1f980d69363348c14581fc8d4f1b841fa88f7145e1a9420e8de31296256c20d841306d6228c46d886305821b8c36186bd1042029407784b7143a243c0218425084e113c4b483f30f1a1a9c6d480ff018a030c08181631b860954197833b074e1e0c3ca8bb48f1b05cc61046a780861a9c1d481fb171208dc67946a785220a2c3c180590f1a1fd4075807909391a96517836b0dc20fd447b8de71bba252c35288210b0e12d427080df02ce0c041838ddb0ba217344c6827d1bbe36d4650898712fe122465a46a58dc20fd447b8ddd129628bc1b588db10c60b340c081e70b122b142e886591362287448786a50b1e174c4ad898d00860a4466f81fd0d32049422982391bb11a96370896904fa1b044bf8de5131a1a9433a86a712b6004c200815d15a613126f2c68d0bb526c637083f5158a23dc6ee894b145e0dac16080df02ce0c046ed898d1b6a26c44bf4db58baa243c6da895a9bbb1b841fa8de7145e23dc1608313071e0e346f18de51bd637742be895b1bda20840f381bb061a17440cd82e51bbe0d641104ded8afa0b046f584b509c2037c1838da90ba2031424482e90b4e0fba6f5cde7158a02242c384b507ee317a6eec3f50dc20b045178313071e37746f28de983da176a6f3c0ef096e13824d8c6bf0d7a079c2c4830d0ba219646ef89870c16270c2cd8213136137961fa86e1058228bc189838f1bba26346f1838d121e078c50e80ef1b5a317c2e885d51bbe12244c38de5011206d46c1819b054208826f2c6e112fe12d465accb507dd378e1c789ed05820c4c1c68ca1061937860098dc29bbb376c270830d096e12d40f388209bb703bc1838dd11b8f36b42e84a2f8dc20fd447b82c1145e371c6ed80ef1b5a1b7c0778dad01e2037c6be890f05820b3425a89691042079c18485d1062619646e88ddf129626344c3829119be1a642298ddc9bb72ce42708dcd896e12d44104dc79afa243c209841b12b6010c6e38b39104212dc5888969183e25fa6e3c2c101de13746d686de945f1b841fa88f71afa243c16086d30daa371c6e68ddb083a106c2e2895b0622358418480431ba232844108313131a2e1c4a5819d145d376e32c88f71afa243c16684e101be37444c68ddb0626252c1488cdf0d32114c6ef89871bba25a26efc6810cfe32826eec29111b6218c308860b12b6010c6d48b8903f6033c0c18dd89bb723dc6be890f05820c240e6895b1a7e067427a4dd18cea19dc6504dcd8dc20fd436982c11b9a373e6d883109b9b23dc6e386d51afa243c16081cd1b760c0c6e682e9033a13d44ad4dcd81be243c47b80c51b52256a6e3c6d51afa243c16080f1062213840e684130b7e256c02184f5033a10941f88a6b15d725fc200896887eb0b04575839901e2154451283110616073418a8dc710fe22dc47288fd1672372c3ab86d30daa1bf438184e11292250c209841b0b7e089449d80a50086) (ReplayFast.packedGroup 6 0x29d4498861d0cfa3232076c2070dc21b8c49c853d077624cc3a186bf002e12dc07684e114ba36743c88929125624dc54a85d10b8e07ac2ea8db7125d2a563718207077624cc35f85850afa24c454a892e81db12dc07684e09b4f064c2d64d898afa17546c1c1b7138935461f88af89a9f2a644884add837a0bb23a1c6e3040e0eec4998add0dc224e434486bd0a7a365c3aa8757126e1d8c3818743124d34863b1875498671c0c3ab4add8dc21b8c10389390d120dac1c9892715ba1d1c61988fb191a1b8c10383bb12660cfc5d74cb58ba2173c2be85da9867081c37186e112721a2456e874704f20e4c5d1892f1866323668e893698671b8c10383bb1266249c610c61d15fd2e8e2be85d50b912d5e0828ba295bb1b8c10383bb12661b8449c8393124e1a2435e853d017e2dcc49b87439ba624c21ddc6e10dc6081c49c86730776249c3b087430da628843a88d51072629723a1c6e3040e1b8449c83bb124e1d8433987431b7a297c1ca8a5d1556107452b85d10bae07ac4e3c01701e51d0e37182070dc214f449c474184f207aa241c5511b7d0eee10386e30dc224e4494853d040e1b8c1dd892f0dc224e435f8add126e24ac53a8c8d1715120629e8adc8777081c37086e3127214f4103857d0ba6295c37086e3127219cc2e483bb13da37221ddc2070dc21b8c49c86730afa174c2e3841b0b920eec435819313890eee37182070dc224e456e89370ce60cfc045857d0ba6171c20d85c90d86005c0f583bb12220fd616b892b01a2238a1ddc5d30afa07044e2421d8732150c3ab4207840e0eec1fa80830da61b5436b848109061a9c1cb83990e962aac6c3830704391a9e3aa8b830622372c6dd44838da615442a7874d0e921064550448187760fd410380830e82120c2408d8f0ec60c7a241c3bb07ea081c04187410e861c0c38286fd0dae1b5436980f1077a13840e685bf0836120c353890d12b2271c27a88f4938f24340ce81a9138a25f2353c3f50776081c04186fd0e0a1c0c3a1874101e21b5c36a84e109060ef42df86d30d860d143b886090ebe29bc2d6819d05a912061fa83bb040e020c3a087430e061c1437e86d71b0e1a9c0e684810907247448c89230906137e28489168907281c57a89131b7a247a240c3bb07ea081c04186fd0902237c4868c13120112061dd83f5040e020c38186fd0ebe1d8c240898b1292369c47a448187ea0eec10380830dfa1c0c3828dd5068a24fc240893c883315442a7841903d2120c36d82c718221742241c1e906221a9c26f81e488330b2400881e91ac1020e29e848308321d3c33980828907005c6f38483072e0e646e144839bce0b243ab85c51ac1106620c87571aba2e0c59c8c1109c22e4436e803f062110661cb83990e8a361c6e184830112161c20c83070ba1120e4e383da81072884041875309060dac1cb83991a9e361c0088aa9100a321400e4ad3858e02124d0c6fd0cf62d5a4cdc34516a5120e1cb83990029081e103848307751e462a08d1c8907078c3c883bd090616246c383970d1236c459c448383c61e441de86a7072e370c4cd84830ba1266e1cb8dc313361a1c00a88708f230b241638c20843b0ef435383970e962682103c3bb03c61e44103858909061a9a103c3bb07ea081c3c881e3077a245435f821d123e2b4c6c383970d122ce451185d10baa137448d8b71152a24724d0cdc30ba11e461fa820707760b24163881908361e4220cc41900291e8e26f831089070e641cb8d871b86266c36d87a2843b19cc690420783c60eec56982c7077a361c1cb8a7b07762b4c0f182c7077a361c1cb8689168a16242e8831109be357437e85c91b3e081c0cd821d0baa2d8435e848312d625b449f896f12e6182c4d0448387762b4c0f182c7077a361c1cb85890d12174418884df1aba1bf424188e501a230cc4a44ad387762b4c1648c218f22304620d80408f231b7436d81e30ba21e445c1c0f11b392b4e0f183bb0d7e0ef435383971b8617040ea899b0f4617342e885d70d0e005440d8809103a2a5400e499b9bce153c00847a38db2078c1de86a7072e370c6d687918a7a1382353c3bd062235846ce8dad17b200f2241c1e307760b1c2c483bd1b0e0e5c18886890ba2137c6ae86fd067212063618d290f210ef61cc809087770fd437086c3124a120436e8dcd12d2079c3d18311077631644a58339150a23da1ddc6e111ee1b844b483f5124a1b04068895b077617046c143bb8dc21e8c2408dcd03ce1b7418886d90ba21a9c4ad83f5124a25a4068827d061a1b54487831f198e30441dd83bd12fe004c2418c130ada264c292882a8f471b844ad86e101e212046e681e709ba36244c686d907ea24944b488f701a2174406f87a312fe17046d4890e932b07a40f3899a89031b841fa89250902252c361833905ae23dc06889688d4f1a9c569482198a217322e0c57d132916e62ea85cc89033084410848103d2079c2dc85c114ae21d40788af08b831b8424081e3121e073461085d312b625fc1fa86e1124a06a427a88f68b730fd437089250902078c48781cd18421afc2c2857d0b8216e44c3897f0352166c69b81f70c12264c14087670d652bc64cd84e08903308441086e109021b6c16385d10cea19dc51780f10a7e1382240c8210dc230446c48481145e0e3433b8cb51b8e0c42240c6e11042))) (q (q (ReplayFast.packedGroup 6 0x168c1ce87071a5e3814383801b1336121c0b58014933712e43838019088636821dbc51d00d90e76299840f017a381400c84b907c60f84703839c876325a46148916873b0edc28187010e0a1b5c37385a7073a0ec241cca91123e2bd448e43b18b461754270816707622f5c6ed89ed0ba10ec62828df106d60fc427083070b96382c076899a873b382441c83b1073920e6270830110710ec606d83b09c172594479892101a21332704c13d027e0baa6edc08d1bb5375618a8dd48dc30d6c3704e078ba6103a702ca7101792ba61608ae89c070cfc49e4e0182ce058c04282c9018537fe1a2833f122537f650389408d4b09f43524dfb86260b9a6edc08f074537262b785d09b6b0b1c16480889b430edc2814c8d85463722207c0bd0817119420843b78266058c08a40bd817a1c1c20785a31a5e102c1db816b090e005413c43b7817a1c1c20785a308160b8c13ccdf3081201ac10f40bd817a09e43808727076e1cba298c9831b42263a1cdc993124a37643b842798816103c05e8c8d073636d429883a304f209f42d184d50ba136d66fc85310746023c5918db50b4e168c1b58ddb09f61b5c56483b10206174c2ea8dd29bf303b469a8990873714cc1cd4df78d162a821cdc4b30735374e6df8dd3132637d661489229ba7374c51c8c23984624921cdc40f017a102c1c68c8d073537ce22d83e3081136864c48da112410e6e6df85310b4e168c1b585d30baa370c2708307060217441cd86591ba637c64c9898f121a248c0768a629ba7374c4cd4def932230a4490499b8e72261c4c6899b1249374e0768dd31bdb260c3068988991b103c20585a3096632326f5c35b05d502f629980bc87370b0469f830c817b14c41cd83a1011e2c8c2058db509f21c0405e482f986a20ba6ecc9870c1a2632646c5370e0a376a1cdc547073514c60468b23191902f636b839b073a103c20583a1011e09e459184fb159214c400c80bd1bb20c326f2c2b106720cba6ecc6d70b4e10241b485d505d60c7a298c3a104f209f42d18531010d33d64b4894b124a23dc1588cf48737102c3828dd91bca12e425d8db5010a0e6a6f2c4fd09f2058c5918de1811e0e6a6ecc705081e168c20583991bb612e425d8dd909f6377608a80690811376e36f84fd09f203046eccb2307c602226eac2c105d115762ad855d0d6d374e0768dd18ee224826e6c0110039368e1608a5a881f103c0b188a0881f368c20784fb02d6151400a840c9b931d9c35b4dc78dea1be44c34da39b46102c6e34ac981722b226e3cdb50116103c45085009b7f1bbc37c89849b6b12e425d80869b4709e413e8db51b4536de537871491431034208801911410da6034806b06d136d61f0840c9b4318343b84c7194de31c44be4d3581da1b9449a4c71930a182c4c5440b881631c2697c27d04ea17fa690c76b0d6d343657f894a98e3006c20684090b06169c034845b18e232360b5816309f713ec36a84fe98e3004c4f68c7104ea1b5c0cd4c71802e004c4f6811504ea140436e819a98670e641cb8012959304bc08a4ab1858e023c04680171612079c36f819b15920884033811509f612142448ac6952b25f454a898a94730ac451c4a95954a2612205c01b081610e4204440b8816023c0468a9515620e8a574c35b15830c4c1724ab1858e169c2c1808f00362c240f38409033601ac1104a958e0a152c25984f88817023c046840f002e006c2058069022a2a541d18ab10a8a13fa558c6d5159213ea54ac7050a9613fa544c6e90dd6261a517c5710b3920ce57a8982905716fc0cd474388c21022023c0470cb62ac2301c6e51a5d180630186d30c010b8e38384b905c51b8e1bf838113391b860e0831905d91af63b48833105517b629f853b0a9f004c517454d854a175c107420786c6193439440ed840e1b8c07640f3857e1b42076c7430dc224e407980ed12550eee33e8c3281e7153c2a88a5c81db03b4268874301da107452e86e1127203cc1ca892702c624a420d8a95191a24bc1dd89371a3a1bf42dd83c7138a2ef448843c78dbe0b0c162804087772b0450340f3877624cc37089390d7a0f1c49b80f318e21c0c3828931125a183469a40f3877624cc1e3893701da24a43a1841d14ba106c37089390d821afc35e88e3152a3234497854d01a203cc4888041096e0b1454486df0e0a24b22a6c4c71a4e141449684b3168a1c142a686590cfa10ac498860d0bd90f1e3708d97127103ce47180c501a2244416181bb1b1227146d082eb0b760c741e3875481db0eec49986e1127203b457489370d7a03cc497861d1a1a22c469a892c9a1b134c1dd89330dc224e40768ae9126e03cc497861d0d7a2b9c3898ac18a0a1424560892c81e70eec49986e1127203b457489370e861afc35e8d0d09a62b9c07983951a42196433e89310c1a2bd42f685050a1210ac27d892c8b7315f40ef85b89b6315f46d840f38afa03cc6ce80171b63171c2e885d503d53436370893901da1d0c27086d518e20e5452e8763144103b637089390e861b0c49380ed1252238c6d8892f1a1a13845c886dd10d6362418e88dd19fe2442686c6e11272134c0798ae702ce365c49b8a89125a1c1441e875295130eec49989270dc224e435e85091a522a2457a8911126234345b84db18dc6081c4958c8d840e1b8437189390a7a0eec49986bf16ea) (ReplayFast.packedGroup 6 0x1fba668c76919a121f60f4887c8a4f1d9c725444b8896149a6d1c3131b4517b629e85ec8e5b1da4396405b84a2016a742c09701320eba607c63b181d18162bf863b0b5618142d64e838f52042a740c4650b5539ae12386ba9c4f06ec4e246059be6389c07c860486d337843ab42e981720b9c17483691cd535fe126806c817302e409780da8177093c6bf82e50176036a587c583161d39fe712897e9b9b004c6e648dd858623726b1c40112b513fe383806900d610ec28c8d6309fd39660088e589cfb0b940ce89cc9cf7091c12683d09cf309342d94e778ac60c3a6b9c4f91ae6140a024c0d3009139d63cb8c929ce70e4c1ca83b69ce324f44898ae311c939be4d9872f0b6609341b34e6d838237526f0c08d1bc139ae1268df1826201b2616cc2d188d274e1d483ab04ae05144e9445588aa37c2734c9450672247a733c48d09120fbc0444d63852e358c27c4d778e0a12346bb4e65909e231c4bc89411af624ba731cdfd0e261c5c30e833f1289398618c81b505d9397e1c9839518e5397657f894490671bbc4194e5b8afe34bc2ff80f90b65315619f86ef15fe0cb43048c5497431be45d04e59802600544044e57872e1d4272acaff1281394e0be856c9ca337fc5fc4e4f8e0a151c3a74e4d8c3e1e0c00782d9178e165c264404981960122567c6f5174122a628988a88ff701643fd8516826b04d409b82e681e72f1c079876e89ff13e456784fe9c9719341af873097972f2c3684e31802e036a3c0c7811c61392619c83a8915b0b1c4564e4795b6244a23dc47b08e63552722cb310d960282721c2a506321dac1ad83cc952f133426280d3152d39063148347169938fe0448446916b067445a4e3d8ed627ba718c0450851387e4f1872a9c37025c04c83ac987b004461e4e0993c61cba703c1a103f92ff65fe8b6d04b609940fb4df188b21662235c51908d506361a9818d0e2d133e14584ce81470d5c05148b9848222e26eec4030c4e1662293c4750a4d374e0d48d369b8b378c1854d9b80d6366a6dac15f127930ee49988fb175e249a605c9a3126521b628985110f050886042886d010e0c4c11045bb8efa1fd42dd4b5388e2109a3eac1550fa920ce1a282b106591f560a580fe8b771094213844f093914860b989ae890f1124036440b9b6a26421dbc01118750a5e28c83b6822b379c08a42338f1e1f5414b4159887a005208ac4e10b02160c01e40bd817a14cc08a83bb0e0a1d5c70f85bb1ae90456119840b02b20f842908701097214cc1f185031966006408a440b8a6608cc5a986e70da61b5436b870702b2102c2e983e10a0a138424380ed131220cc4c744878ba617542828487181617542e985a707c211942828ca919e637ac18e83030ba219646e9890b1312263c4a38dc51305374e2d18e0d1381302e6f88e3915ea38da5a9c533046611946f98409003212e41f08503026632cc08ac9f1022922865c08c0a8fb7159c1e8454995ea20721cdc613128108ce0ac85331bba0f8c27d83e104661524450423387c612e427c82e309f600641f085490baa1c042d3870502061b5c27181150fb604641cd823301da14c2119cdf10dce0ec46f78dd31c7238dc32d860d16a62bd464886990d2e30142888233142e055c29787ff105e26b26fbc2a5062e0f2a3edc7db1c353776299815907c6174c1f08ddd0a9315244f84ddd914213ea6dac93506f2251a40cc93106f2250a402c81910122014703881c98d738244864b87992e1e4a558c9410c26250a432c1e90611056653881588b471c5c3898b2f0c1a1036503894482b305643808df3061f12cc29984f884ff057c4894159881a174c0ac427986e624ea111c127075d088643a8ca1061d056611082791c62103405e85a30b4e10240ac85d5081201ac0348df3096637e429984fb159232cc6ee8b0b09c2005c2df85bb1b86088c13f828110ca37c41cd8e371c72196c6e0486585d20f14175415988c201a46f9853302b213ea2d1c22104f238c420684b30b4e168c05e886501de00f41638ab11bee2e1c26c81e490cb31ac4328df71b6a0c4271dc8f10c1a23ba71ccc29123d38de614891c9ab3356448f4c6b967207a404382c9062127c625989f08a9305a42a4422184f20884206482b9326252c6ec8afe8a93058427d4221811a2c8c2d385a30812022c0358221096631ac36b854909f6044c0b080851056138271ac55f07a12c266308a9084f310342d18b090e0e37cc13c84b318d538ce196814f021538763778e1c933f0cbc199836d06fe0e0410c883f10fe267a63ec8bf108e258c495893d1c5231f2718c4b31c6109e66f982791c4e004a718c7050a8e37cc27c4e2f9bae06b2716c94506da24ca714ce29125504ae264812b0989089615b893483cb2a840f282249c5702dc01e4e2986da24f2713c5fd04ee1812712c9a3125d076e0ed819a9c470b5c48f4e2182260212569c2c915a51db634481e10ba105663b6856d02b205fa70fc489164538761a283329c372b241754e1986da24da670c2b119c1385e1c1892a9c2b19dc14f8d209c270e0c49b4e11925e24c45c58b769c1f0dcc4a04e0d86e62522705c373128538260d489229c0f06a45174e0586da25026d0cdfd0e2e2c7c59744918a6a12425ebc9430c1a2512243c987131a2bd44c9440f82ce32821cec9310c1a24ca05ec0bd081e)) (q (ReplayFast.packedGroup 6 0x1d7c3b1875b0322262c3778cbe8323044c3af87630a6e0eec171836b0b0a19f425984ff08120da40c88927067e315457f8ce11876187457c892e83231d8c1b4853707760b8c25984ff081219f4382854b116e24f441f893b056e21b45df87970322182430e8e5b12810646377893d0a6e0eec171836b0bba1c1472887130a0a13f4081816319e20cd44f682550436324c0ea8191139a0f1c4a0454b856e0da429b83bb06d6161433e8c5486d314dc25983bb05c60dac2c2867d0eb61d8c0768705126e25244b38959056e289c4ed81cd03aa158c47a84fd01c6040c6788e1b1a5e18241b486c514ea25f45d183c7121a321449143698826227c42f88d712920cbc1b4833d078e25f453a8d4b19f90c3e2ea8ce28227044c187854a8237051408d8c688227044c61685370e0a0edc1878ef516b90c3e08989830ebe1d8c3ad8dca822714dc3828113061e35dc3a7430f822630b429b870509662d7477a8ec082c314dc3828c0082b3186430d8786822736fc616875f0ec6337418789811286232c42984b30a6e05647608d7b1dea0584089893111622ce4608430f9b7e30b43758cdd09661d8c3af870b0a6e1c140ac8ec11dea05840898b45116219642b18c11061e2ce42158cbf0c1a1c544df8b0f1bfd207600a8011002620725f6c62317d933066608b1c9b7f30b429b87051b7e12cc5ae874f1dea35dc7604dbf8ebe1d6c4c5898512ce1d8c4a48c2d0a6e1c146df84b319ba0564081895918e63bd40b08113116230445ba8b3912fa24dc587836d06d13b8614881d318d20eb2524c6d114920bc2616c5370e0a30b476ac6890e9d30b63af87630eb630b44c18dcb931e26244a3860d15fd337625985370e0a20f2616c5370e0a3b543ad87630ebe30b265fc4b31c5a3b82616ccdd1b7e03b4259808b011e14dc38284e31aba21e41b58cbf116230b44178ee11b96232c4988d7912853b8629b8705128a3b8c4994dcb96aa37fc1e3833f1dc133764c58949126e0db44c289671b7e12cc045808f0a6e1c1443c895919ba32fc08188b116ea0da44be83c78afa0f1a6afc67b1cad0ef66e583bc82b30234259841d02b210e46af4ef78afa174c2e34ef589661c140b3816317a622c2760c0111d8121b65df886d17c506660cc81ea9de70eec33e858507322a82778c0ed1991152600a85489ddf129c3684e298ce61d843a74c2d9c5230b2776c28f0c221a62775c1e317453ba6308828d0d313b9e1b689309c0b38144974ee19dc2250a772c957080225ea76ac6891da93b8e15b8c01867e3002616cdbf01da211c45f896712c224f4495833f056e063438a86190c360cbc61682f29aaf15f46ab4ee192762dd44a04e1b86760ea4114832a9a23386c0498d1113593b7e19d89ac93cf312c4f38c3c8a93004400985489dbb15c45d04ed792aa29d44bc4bd38a0612141f48cdc8be706ec5e945f18be217ca6f3c9850ae225f22a3c91d123e2d5449143699dae248a0acc5470e0a023c20e83691bce05622f8c6c50be13b6e57384e09d6715f440c8b230b5619547594e559316243456b8948937f31c46df8edb1b6e2cbc4df8e549db7262c4c28bf312f93b6630586969daf37944a44e3f930625ec309898e9ae707845d14cbf9ae6111c66e806919650da6343836882b332fc0ac84891c7d3b561cb87568a971c142a58a1e966b1a0459a4daf9b5e224201fc041007e021c76185cf0b0a1a2a769c9f312653b4653e80129d9f122c24785c69d9b196c4e1427184e209b42e44ecb92d226344c3897f16ea256a764c27304ee172275dcebb12c52fae5f5897e891312242428ac69d8f31444f689bd0b913b1613e868a9d8700fc02085cc9d830054009803c9d7f246c157892e9d7b17342e3827b0d15208641081e49d77196c4b04c518b9a31442e34819891212142e3448d8b9212342e645818b02160c044439b971620641bc839a9d73093c0e54eb39d6616ac22f806c9d6f0abc5424eb589ee0eaa759c5b1049e16aa16dc0d105b526be4298893119626ba758c84f111e231c4d7403d808200f42704eaf924624dc157892315c623d2756c6db06213aae35d86b104e20a9a754c61312393a9e0788ca09d4b0a741074cdd8a06337427e4ea38c162b5a750c92f1262182c4994e9f837e16b274ec46708213a6e15d87768cab01a403386548fdb019c0e187ec9d330a2434c4e978dde1bd44c94c818afe320274acc4716293a4e3b5829f0c6619c43594e91950a23b264ec39319393a3e25f82d69037004400a801310350b2e00c801b05953a363c1876f1d17032c16b4e898f5e311a743c3711bc9393e06984c6933f1be44cf4be3977e2f8a20cc397083131762548c5c9abf1c146af4d678dfe359a6b0c2c91ac1393633e8e4f0b0a1c0c0168a2104eb1d3c2a8827494f31d94103885117bd1af63b486bd14f2208a13ac9ed0ba22a8413a86071a5e117c6b24e4b8c4239324cfc2b7133d330604d8cc097c71bbc5f14e1d81da2722525c0991495168e37785a29b431bbc6d04d8981da1b42119c09904651066344841887b732841ed4a63859a298a110c089044135d600d8d8898bb1bb462e4d5f8a8e35d26a0c76b1a812a7e0768a9e822b1b6408a4c8d8c9a32324cdc2b11c390b8e4cd82e294731bbc51c42878dfe0a1a563c589158d2c6e2c18d5e8fdf1b9458d43c38786) (q (ReplayFast.packedGroup 6 0x1a6424b8b4b0dc6282c4ce45e1970216444a280ed116e21fc41f8d1912861bfc3838949030e24fa2c8c9270dce03b42c885e1127e044c383894b12860adc5f581cd167a19646ab8cc91281178649d89270bc2252437e894b0c7a19644d1463d924e17844a482b70dfa252c45086ff12861a3436986e701da22dc43f8b3d0716280c5088beb0cce104c0e685c911ca175c1ed88fc8bc31a3449386d30dce03b445b887f0bc2250c381894b11420adc3368beb039a17242eb88fd03a60e2c40a45e19802164449386e701da22dc43f883f0e26186c30c82b70da22e742bc85e116ae13c2303c6730bdb1d7c29e87548b2316444a58113127e12a449e45918d9e249c36a86d30dce03b445b887f107e1ccc5c08b3d167e28445f587ef071619645ad8529039a037c0588b9b0f261384209893b0b92175c47e81d100861ddc1ee84248a9f33c44a0417f8dae04d40bf45498c8a2352247c19303d50ede775862b03c617044de8167061a106c56942f58e06044c17a85ff0bfa35b40358d6485eb1c0c089863d0c7e35946b6860683cb00d401b82f510f501062bf863b0dfe1c9c2d5803d88ca2262018c399002100be37f872b0a4a269200ecde10ea2123c3a9401592622dd449740139692257a008c01100260054020802f187a00f42a783b7003a00c472c857d03ca196411088610dfa15245548ad70c1201843ad88510a461ca42048e788a9300c472c8013002a00441108861007a153c27fc6fd0d79088600a803d0a9e00440098041076e007408988c510ea07541108548806300f42a780130022005408988c5008221d40ea881d006213fc6394031805e30f400980150022010443a803d0a9e075440e83b7003a182c3cc8c4b00622aa456b854d8cb232d21dbc03d0a9e044c4628013002a0044020887503aa207437b83b70ce6206c5508ef71b921b4c404854d10c21d642c88c4b17be141459388708b230ac470e88708a9b21d401e854f0026005400880410ce63bdc40481d50226231440e84ff963e08862848870807b153401e403f8a221864589403d876e00bc61e80ed002a004c008803d06d602741c18c4b044221aa01ec3b7007e31cc37480ed007a1ce201fc02f187a0edc0768015002600442a68aa90062312c01f86f5013a270201fc011002a004c2a68aa9006200bc02088750cb2173c01f881d0cb613fc2e9881b101220142008870807f196401f454d876e03b4260803f06e60edc076881d0de200f40af43db808616ea1b4c75b00c21c1439441cb8c7615fc63f404797ea1b4201dc5d50afa1732017c013002a0044438803b155207b400a8013002200bc435836905620ce45428812805f00bc2a78113118a12a41db80ed0df60adc58d86d0805f00ec55483730026004400a802f003a0edc076804110ea011c68c8b651039011e1db803b0b222aa2017c03b15520dcc017403f802a004c00880410b0a0792017c3b701da004c00a8011008221d401785d7103a173c32c8b18807b1cec32c852907b500ee01e84ff0ed60a9400980150022010401d88750bae1534410820b06321b642be81cb1d82093c2ad86ba807b206c1db80ed002a004c008868d0bda1ccc023803f0baa202401e85290a661cdc37988c4807b1a3400a801300220f6c01e868b094e12cc4388029118a10046878c728bdb0edc0768ca1002a004c43a80110a9e17b44fa8add163600f452e84a7141d2c6e2b78013002a0044020887503aa173440e85d50ae2202256ec1130df62312017c5d7005d2aee1bc8b6e944f191455d446188c211942b649e78582360244eca27056e24da407cd6f0b990bfe36782d685f70bfc17d836b15320ce4158819d065a0b5c10980c51c0216240cd462b8b82106c0f185d50afa12347758d611d860b1c59c8b1b1d4d018e1ae864500c50d3e4a5834f1569115e461811311b50b3e37684a91a521c4c262823b0252115c3c1877b00b21e7c3f0880f0c56227406a82cf13ce2b74368489d800e02ac44e84048c5712a426284570dda10041f9862b13ce035405580a90da2178462e49e7898a115c5fb89e70edd10d6376800701523174277847508692b7e3818ade9ac7085c1964d2f867a3b7a448c891016e36ba67ec33f129533c62b8894299bb249c19f893697172e2c49b4b7f96fe264a65fc96b12e6184c4b64c699a4e132462ac959080225f261dc4a31d5530b64a48c018a1224f25f5c8a113e529b61388a6c968b1bc4379896c88ef187c23b4b0f838601b2581c2af1c392b7668185770c55279e65b82b30c56276e2bc86d090332fac73f44479032111a290c3a907560a14290429b8afa288c2e0838f1379083e0f0829b041d26fe1ad8add00d9269e0da81dd041920f636b86d31682078c62f40c7856a031c16c47058a46278a342c7711231152e2bf89a70b66070c0dd821f08ba01b20a3c149028e0bca29bc6f518090b8e3788c04832325a46b1897e82c33b944b241138a6e1c1408981610d0611042a5874e82c3044c29b87051606044c29b82e302c21d8c08985370e0a0eec67884b3107905860c8893503221d6c3b18947131e044c15b836d0d0a05820c8c7050a6e044c0c88b029163092c12883d08323044c0c884410a971c1473b41618dde058436c8c548323044c29b82e3032113fe00a8dcc86d3328443a89e685c70eec1cb8ef28323) (ReplayFast.packedGroup 6 0x1cea33cc5950cf136761b5862a851b0a340fd4193832607126c7ca5d0dbd2a8e0ce8aa29797068c5e58cb69b0f1b1c3628455172d35ee31081a717dd06fe514864510462f6c39881bf10a12ca637e8b289ac7144c669c0cf098d0d2e310834b0356334a608c66306f61ce214dc5d5053629ea167c2cf1a4d2fae15a80cb05b12f2e36386cb0d9e2f2a5c3c7c903ad26f660e859b0b32068c4de4af18be217d432f865d170d2b7e06683d095770adc3bb87730f261b8c6b14a5b8dca2aea4f6c6e505e1160625a8af085930bbc5f541f7803630420edc2c303b5045e33e8ade821b0b1c08b4085821a0212077c0ef010903060608084822f0b2404240a5814a021200cc019022d04d616081351b3e120a09ac2c1026a07dc18580f11b1e004226dc90d09ea25620fbc39913d904d604681cd11ba0b0426d811314b6037c0778d3f060e02142c0819d038236cc20b8b0d0dfa367477b81351af6031417383371b4a07dc6a1c98b121a252402e895883ef168c65e8d8703ee13d46a14da591d223ac69488f49af733c42d18cbd1b0e07dc6bd829111e1361e4818509120135ee0fb8da91a870a444aa4cf191ea24346d48958997b30b449f4a5b811a36ec26dc6dd1a8603c426d86d514b636743ab4a5b896a0e5c6c348a581a2132217bc0ed05ed1f662548cbc873f12a4283844f098909b67578966848f33c448841db8376066a0dbc3d51af60f3a088c8a5115a021206dc111010902de0db81da802f0ab4158891f14b60d7417280db0ed200a458382b7126602dc00b40db855a0ac448f8769048d02de1ae864f136607040be875907aa0e346d24017855a0b941cf80db055a005c05b87d9049d091e1ae82e510a2091c2b283d483ff07fc1ac83091afa36620ffc309079a09b417281ff1b4936b636586c70e2612f42cc45b98b7236c26c1c35d010e1ca26bdc26f1b4935de2be85d5010e338a6b7c2af0da135b64c68d619c72357e07689889a87294425a4d2d98b20e3c2e68681060e36ea679c16b1d8d33c6489837912490b1636d82c30589328620d8ae095272a4c0898dc698ff2474378892498e72d144c386f712e930ce619841d158d30462c18d82858b0b041628c11101d31762b28b1a9897148c4114c3d92d612a44af4c259c2e25a2605c919181312a448b4b29965226846af803098030ac447c40c3818602124d0c9a1091621725facc2512352ea63a8816b017d2e061ca83d096f30ac44924a938df21bec4b6403d807a1c9a13dc27b04da1aca21bc91516ea245a1e5ca9314422d741ca8010826b03c407782c1060e07a40f3887d002212d40428b790b8e3bdc6798d9b07de366421b835b00da04d41e54b79896a021400888050b7a399c43a84071b4a070c1ad806d02fa0f2a519c4b314652dbe1c88b4b96962dae2458dbc969714f452f4b49849621425a0c6fd14f12c9e483861312092c960768c28963721441af8d4296332424557890684f325544a982791a31203e40785c6960f0d7457dc7690e6128f637f8a3c95d7106c1e34add8036160c7134ad3880e01b2302c6ff0c092aa612382a6954315f457d4a5d85860b140424a35946a0d8c1b289b3142928d637e875b0aa128ae3b288511d561cc425189e2942b214403049f5896a2c422a5c4b51619002e37f863b1ace277c005813f0a951546394872b0ca2214206cc0d90109122e2a08550869f0f3c1ea826f0551072e23281ca85f7122c0b48010840b175c0f189f5181208141888b0718120c442e480f1100908164fa8c09142a282c18b894b132225fc4928821130e15c40f185d7040a12347638dc7056203b477782fa840b1b644fa8c09142a282c18b894b124a20841028dc705f508164bf8a15124a27d46048a0b1042261c18b834f1326012c2c481e30bae2014102820b053a0e82102c5d71d7208143b286b29417078c2eb8b4114161f6250ac9f51812078c2eb8315143a35f4505cb0718bd27d62eb81e30b0e106c2e6467181fe040405380d68cdf19bc338801090c312d457240c781a2188406384c9146a1b3c43040c781a2003c2cb80c705ba04b467b415b82ba056c18849bf8aea075a4dec77307f226b225bc67f16d512d625b84b501092356046808f074115462a8801090eb15f453585ad08ce04ea438c4a91a4e131405080cf019234b2435c76b1ca521a61da85b6849f093c0e346819d9e314225dcc0b131911a650a884e840319fc34080108273171c10085d081771724246868a810f0c6405d82c103c628746be8da318b2021c07783b71b5a036c2e8867f15d60e7a05dc76906ba0c6425d81390bae175401780bb073e11a406d8253145504e63b4835d063221a42348db905da0b9c73089bf0db6304409c85cd03fe0f52434c35d06322de451586d30dae094c6c080db073e04d44f744bb86ba0c6430482c514b60b9406c824f0fbe20c4036846910d207040ce88190b3616842b889530802258225cc4bb09720212329c16b164902ee1cf80bb0ca5022632d8988810f378c6be4085810a0224043801090c304b4725482183c6175c2f0481d8352206e1578ae2902725a42848974901325942848970900b19dc33a80108eb31da441183ce8c7f114458e45e18b0a2ea21f3c7631525087e1f3801b00d6119c10f45918b2217844a581130dfa1c0c49f8949185a168a31ec2b70d2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x103a2adc74f1cae122a2a1c6fd0f222ea472b801087330e5c1cc85358d0e00421ecca7f09490e6e1f08bba86b305ec1e783d306b20aa217bc50910e10b3e47580d112b90aee48f891b0c3a22bc43b8837122e24544708a7510da34ac0648d0285571424167429789ee0a5a075c37d1d6902f63858e3f017a1c2c0758b7f0e16044c72c41f389161d3a075c0bd156203ac374839b031a07ca14bc295075907ce05e80eb07361ba407682ab142207cc03780710a6907ce05e80eb07362ac469e86e90e1603ac5c584850e1603ac5c580bd15621ba452180ed0736284452682ab14de1a3429a84f702aa0e2c1d682f705760ae470b803701da1e0c4d687950ede1fcc0eb8cef03e6109c1ec8428817b0a5c0a180bd0e1603ac5c58a6f0d1a200c3098893119611ac5bf8a89090a0e0c40a446b8a8636f214bc60914de20d405eca6f0c12156c23580bd0ad614a414b862711961c2c0758b8b14de11ac0898a8916fe121434681430706170a313c70b01d62e2c235811315122dfc24282ab0c26189c0a186770a6a199473f46778e16044c5bf80ed07060adc1a48c268c4f15ac2948a6f0ab611ac30480bd052f201414b82208ad71c2c0758b8b08d6044c59f8b7e890b0adc534446b9c2e1c2c65f80eb1716372c70d8c3d09521004687429789420a5c242846a8ab71c2c53780ed01d62e2c155868d04aa156c1b5839315262dfc50882b7071614d40268349184e170a2adc70b0ad6156c5bf456b94de19dc2f6455b94de0a7c38580eb17161824374855b1b5e37843b58e1509460d6c2b545c3912620522adc70b14de1ba414f825501d62e2c15586090ed63854251855b0a6a04645ac806d1bc20d642b5c56b07a1156e38586e901da03ac5c5838314210aae313861912ed03ae4f88a6f0e1603ac15585ed16fd0aae2ad841b021a03ac2e180f10622078c59385bf082627c470b810d01e20c440e68a6f0c12372c02181fb0556109a2e1c5c30dd203ac2ad841b021a10742098e1714de1c2c43e80110622095406f8e270bae372c71f8b27008603b46d4842701fe054c2298a170f49170e37480eb0ab6106c086841d0826385c537870b0b8621f4008831104aa037c71385d71b9638fc593804301da36a42138a110e7603fc22987d50f4b048c29a45c38e1638fc07686e90ab6106c08680eb01e20c440f18b271c2e1cec2948a11039a2ce425a81430f4a27dc6e58de109ea06a42e147a5956236840c6871108b23412075c55b083a27c4537870b06d631645588e5b04420e645bf8a8901d6175c2df8b271ca60a145c08711075103ae2ad870b083a396c110839916fe2a240b180f106d6106c0868e1717a6078c0f38b27096a029406180c502860bbc3858dcb1c7e386c0768da901d61e946938a110e7620042974bd38ab61c2c20e8e5b0442058c0b5841b13e2172436986d90b122f4c7008cbf018a389272dc55b18b20dac385825503d20e5c5bf8a891ca71c2c71f8ab113e203b40c68b8114221c4422c8eb50a691576076873a8ab7182453789f1158e12d42ad855d0ca72b1c07783070b0e17422aec65309c214ec2ae826f0021156e4f88ac7096a156c2708e530a7614fc110455b94de27c42e78b271c2e1c2c5638dcb0ab62ac402180df01e203bc07f85870ba2319c0e6822103f62f141d38e1b087a34a465f4dcd958e32840778dcc8b9f175c0f185ce8ab727c45638e1714de156c06f80ef1b96161c42485d1164e07341818307008607ec07f828102de1dac1e9455b93e22b1c25a8a6f0c12156c2704e5383d23ab4633455b8a7e14ec2ad8e15002127c65378675100a03c429f8e5309c227c425a8de31671394e20d810d1ca527c653788050e1603c44f88e59997e386c2848da09ca71c2c537867316fe38fc40280f10cb21714188836b16d9392e0218bb49c4b349c70d4dcd8b9e07a42c04d0587520a1429a40918dae024241ac76b100a3414725480394de1dac3048e39106a107472584d109b2170e3858a6f1b7a2dfc0bd8e17083638fc4018c59021a0c440b68b390b8638846e64dbd872a36f2401c70b171603b470d814312ee186c463884f111e389415b8383184e2cfc23e8b5b0692200a41ac70b1c7e20d425a8ac51716385c7298dca906b18245378e3909c220d40788ac5100a32840774e398ed614ec29f8e4a906b29bc3048e391069394e2598c3c9c731dac0b4853b1c9520d653786090ed620d43858b8b14de182471c8e4b900a088414f86b29c73037c537870b02ce36f43f78b7e9c4f106c20e80f11da203ba61ece1b01da25dc30d86eb118e213c447870b197e30f4284887113b70ae44ed49978db2265c25a4535892225dc31489ae8923186c3098eb0852f1dac25084910a6a32bc21c829688d71dac2358caf052f01b414b886a9c372584309895e9c2f254c30989509bc70e341c780109b8b0b046e24de19d52246a6e6c7090dbd372e477861311d937263b5835b079e0f340be82a300d9371e24587549b7f0adc778427b9aae09ec2474b818b46355c6d049bd82f62e020d5c78308ee06ac2d0478186f62702228cc5f0611015e02b845908a226f45ea87809b771004365859d14ea06a40d581a3178e1dfc3c1845908a6133421480d1008936e627b81769b5f0abc1c54b59855e0d5c5ac87169aa7175c6a94a6981da29a26d2c52d06fa) (ReplayFast.packedGroup 6 0x12a477882c50ba6231a056c8d30a2a29741eb84e715260b34156804f00e60144038804d00de26bc0f68867013202544138c0303f6060c16285d31d6222ec2b88d890fa202b42488a75174a035a28ac56b0a29153673d81c48a2b013c039805100e2013403784e7135e1454457854d11ae374c463804f00e60144038804d00de139c4d7854d11ae1dd446785d314d60fc442647758132026c3ba454d8a2a22bc0f68099012a026c40488cf19aa15f445d81fb039a109c426841307e216cc304854d0d352026027807300a201c4026806f18f23ac40d48c028fa3025404b81008eeb183434f45158a2a1dd23e7c4a9141d1dd6273877511ae0bac19b835d1d0a22da3bac04f00e60144038804d00de26bc37582eb066e2ad438a8b55118e18245ed88ce8bf702f438945cb97b615ae0ce8c028a6318cc64085850cda2d0c300845b1aca2f3a273c531119e139c2c28099012a324445e81fa8a63139c04c809503f607342f0424384862142273c4e703da026404a81fb039a176c2c28095013619b462d85d08a2b031404a80970202229a273c4e70ba6233c2c28099012a07ec0e685cb1921139e45d841307bf025404d842685b72fec149419f858237ea0acc17b0ace19bc690414f8bf61b7a090c2a100d902760c480b313a2067404e898d0242243c44a897f029e04643248bda829f062404e899101da04841a282b105ae2744487819f17722254451802501660f7c37787710e2e11643bd8a050ff2056428a80cb045d04860c4809d132207b45848120813b0d141588c1b0dde0d1438b809d18c2048607686ef05620f7c4e88025068a1c5c3b88459148a1b4411c82d7097e310444382da813b27443b882390dde0d1438b845901da009405983df0562225404e8a3905ae31845028121097e053a16dc9d10ee208e437783450e2e116401283df0eea15aa117c0230a2212fc5448786829f139c62041218ee21bbc15886d1013a178c41940b38dde0d14385868d0e2e14145aa83df05620b3440480b310b625c429889650e0e21b43cb84b30a6613f4479810316e60b6a059c80903121a343b8861d0dde31241a28b550e2e03b44e8814f12d2298c059812113362dcc0c28d1f0f9d02ce01287710c3a1bbc1a2871708b231245aa83df05621dec3c58a450f5e1f043e986d1035e2dcc059822e829f274401280ed068a2d541ef82b110da1ea43cb8b73029e0b5a117c1851c65053e37780a3068a1c5c3b882b1097e032c368810b029e20cc51c87d1045d2026377834503121a3438b877108b231241ef84e31a52143c4048969108e221c3c380ed14c62c843bac6ef068a1c5c287877108b20f7c1588a4d156106261ef86ef068a1c2c15882cd02261dd454887710e2e116459380ed13c2274416b8c6104721dec3c587af0f821f4c65e8b7f16aa224c5b9870301522e040858d2909ce1b440c481ed010631f25c0c07706e2324c4194b7f92de34a44b14b738dde0d14158832f133609846494b278dde0d1438b811310112ac652286d084431d8c64e822095231dd419986ef068a262408986831306183440487188d071c0c3b1867d03e50cce3b18a9109162dcc19942218e061d8c0f9882d0d060882199c3450dde0ccc0898ab095230d14377833302262a44558c8930e2d2a461c9876300590cce0898775068a2d544b7889710ae03b44e8815987be1bbc1a287710e2e143c19981589513325c368433388b20f7c377834505620ccc52686d08eeb1dc4653877501790cce37785790c360cca53fc4a11d8d07ce0f9875094df11ac41a41f3872607ca199cb9d0bc60cca526c4e7178606144cd433396ae0cca522c2391bae0622519cecf19e51f4603b810a87bf0f7c45f45938bae33b21efca9111a60d141588e8f07be0ac41a285091d1603b437782b10da21dc4038806f009a164c3d687cf021608bc4cd459381da1bbc15886d1009e0d143df8b210313164c0c443df8a12115c3b880ed00e201bc02686ef068a0ac404e82d7106628e406584bf02161b443d787d1045d0f761ee83de8cf31b3433c49b7858226da4f8c575170927a6144825906de197c10b826a9363240c5318918912725b4284896090e325bc32d896c81b310045bb40c381b2030a401c6f10cb62fca191cda50f1e327c19147a58de6362a3c2cec919f21ad23a7cda9148a13d2313c53d1ab51486035864f13d1113e2278521124637fc69489168a43113c49088f90a42247c313891309c603b44708911115e20dc43b875b0a7a393468e891d0cb21bdc6708917181624545828b2b1b121f6402180e303a215dc3c6876f1dda1e0a313c9131242148448f88f9089e03b44708911115e21dc49282470c4e1bcc5e486591846198c33085851b4a01f43e08915008601744d88ad9036207342c786778bb61722290c44f124223e424089250c4e244407686590a42246c489892517921bcc123868d115e20dc43b8a111b4a0b241338793102a2f0c6708ef08a43355c0e682c8889f248447c89111226246408989250c4e091c47086770b0a28cc48a82ad0cb203b4457883710ee010c3c28b5b15ee26c40e685d10826109c2128473089e267469785208cef248448c8113124a03b447c88af10ee247463f86670cca2454021873b0faa305a313c733048e184e37a89c08b87262c76689848ad7143c3c3440f84fa)) (q (ReplayFast.packedGroup 6 0x23d23f0c0590fc120363f580ac8c5f0624406862e917b06d46ea48bb86ba30ba3e1c7c304950be606f82f8916f19cc6ab48b3961e2ba2018c397006122be3c58334915707e462748a794ae2014674801091470434186489f9c8e249220cc4190915226e19a822d065d16a623385a915d1225e32c8eea912b08dc447c12d0b95022604489828eab1d841c887549117186c30c80ac910f115c0fd488387be02b2117c401139a166411c883280df07e40564033806601ba026c033009a08ba43fc04d140921ee019804d1b75015e019804d00ad0aae019804d055506ae02681aa90ef00cc0268d14864700cc026832290e700cc0268aba90df01340198af090db013469740c7806601340634477809a11da0d2c04d0066069231ec04d006618f217bc033009a0bda2d7c04d006616ba433c033009a33da426c033009a296a1edc033009a0f6a08dc033009a046a419c04d1c5d209e0198d10903f01340198ee0902b0134436480980660134746462d809a18b2049c033009a024a079c03301e50126026803300911fee02687fa846700cc11947f7809a00cc60b45bb809a00cc2dd47d1809a00cc54b4793809a267a3c7c04d00662052371c04d00661b8a3c5c033009a2d5a3c4c0331a051e1e019804d193d061e0268033030d1e0e0268d788efb00cc5e1477b809a2f8a3bcc0331495007e019804d003d190e01986428eef01340198cd68eeb01345b347738066013461b476f80663052392c033178d1c6e0268c888cdf00cc60e4603809a00cc5d545cb809a310228ac033009a2e6a004c0330011139e0198778890700cc3b9445d806601345d9445780661dda1efc0330edd092e019804d133907ee019804d0f2507e602680330f1d0796019804d0ef9072e019804d0f1101f6019804d00f906fe026877a831301343c54059809a016207ec04d0f0d02c602689ac815b01343c140999a6e026204dc5fb013325f44b38de718aa167204ac7f11a7501d6026803301da0adc4d18b3f07061fbc534838b08fa2e6c03e80b1015e1f4c3688b15066a08b461540738e4a2d1201cc32d066a047c623403787aa092c1a740358a7614fc0084033806600d4443803710e621bc07e8095018a21dc039887b1cda223c01c888280e30a942eb81be807300cc01c8c1e806f221c04c804d00e621ec019803703f206740fd8231110e01d401a881f00e221fc189886f01fa03fc06780c505da0d6c224877b196101c603888a30dea00cc01b81f9033a221c44d803915b20dcc44b89c10cb2220c2128401111e15f477b85d31819020e2888a0680e700dc03888a3006a180a038c89b01da00dc01a8071136a21ea038c883010621dc160888700e601c44398113111612a401b803303f2067426284c707e21004062888f0afa16cc51a82eb0c12227c19b871a810701c444d80ed059a079404186fd0312227a038c88700e2026643b886f012b00cc01a8c4280e3221c0398113111612a44418071098901ce089888b0a0a142444f853d0eb6365c37e87271daa288470f801108c605742b6407187e2100457c888e80df0ae474d40518dde1bec4b940418cda18d437f8d531216255c020876713aa24844b2800d11e5010637f86350ece27544bd872713be010441185d908ba072a027c511172d01364698099009e0144037807100e601341ef8eb1135e15c404a81cd09ce22cc0768a93056e26643688457095222fa04cc095039a139c45980ed01321c0c24140998132233c04a81cd09ce22cc076809b165622da04dc095039a139c45980ed133227cc46d836b0ec227fa04cc04f00a201bc0388073009a0f7c75880990136324434f86590c16187446588d70dfe02b407684e7116602540e684839332236a056c095015a22ac0f081cd09ce22cc0768a13012a120c3ab43df8a2a233c45d80ad115615f464886590baa2d1c1ef45158a2a22fa2b5c38313d9145604a81cd09ce22cc0768999015a22ac2ec8515116e1dac1528a2911b6115c27f88d71a4e031437088af01a2229a28ac095039a139c459842381da2caa04bc6d91b4e12d204ac8bb114e02b44558095012e026c45f8515118e00ec080841301a2108c6a888ae8aa7128400843b7862e0eda273c4e7115e025404b88a70202034445f44e780e601c40378051009a013c45f84e71d6222ec28ac0950136100421444e7815a22ac248c315076d081e3278b0683931ba43b582a50e720dac5048dc9079a05ec19b866f169a02f42ec8a28832f0b041ae8ac081af0b044d440ad81ae22dc05688af06723a1206bc0ad115e1454027807300a201c4026806f09ce26bc0f680d7119e081c7588dd311ae20240cb81c8840f035c46780ad115e081c322809d11ad081e06b85cb119d035e05688af0a2a1b5c027807300a201c4026806f09ce26bc66a87750d7a235a056c515058222cc027807300a201c4026806f09ce26bc06b80ad11ae234c0768207116e1d743b388db119e0e0c68c42078a2a0b044598099012e0db41d640ad914e013c039805100e2013403784e7135e02b43ba88ce81af013c039805100e2013403784e7135e035c46782070eea235a103c8a70a2a297436b86dd0db6025404b80ff01be106c5cc84e10aa6387a06bc8d3114e139c28a8a930dae0ab4027807300a201c4026806f135e07b405688d7040e2f7c45f87f71186) (ReplayFast.packedGroup 6 0x5bc0be8101018a0bac0e1806d0892223c064804c836707fc49682b7012a1a0c4b6860d0d1a03a44b586ef12e2212c0d9857d0e2636242538715177e0cdc0f986df05720c6448182bd02de05f408080c5097e0bac44781c3090d040608088ea857b1a34074896b03fe0254341896d0c1a1bbc38a833705720c640f987130a0a1d8c15e82eb05a619643a482e794821a5a169c8eb05ce1d8c4de83d11ae20e4c3a68aaa857b23ac3b181c303760af417389bd05a60f42173c90305022e244a742d38726004420e8db0857b1d2c56f42b983e61d8c15c41f38ec61b5c0f983e7105a14d215cc8eb05ca0b9c0e080c5120606dc0b781018202010c4a741ff8d1a1d8c0ff41b38d1a1d8c0d981ff85820c4c1c880d703fe0f4c0bd8b5e836725c404a86ef0d0625b449682b70c1a03b436887150e262efc04a81b30a2225720d9c12d125a0adc0748971059a03b4425888f015a02c40c484bd0e4a1f040c181b311d6253c1788bdd092e1b8a074c09501d21a0c4b640e992e203b442586eb16aa2a942b88d37163e04b411b84550b9602b407483fb057a03ca04ac973005225b415c896b012a25745ba894e812b25cc1bb8197125a00a44b682b912d615c41ae896f14f21b5c172831912060b4c0d0896f14f236144b886e701da212c6df899903e225744a78725155a100404a437792e60674014896d057225ac2b882d392ba27344a742b98ed20d7435e86e71b0a0ae40e181c110a2081c583817d0c8a06dc18982948573065c14ac2111259081e0368851040d08464b880ed090a084212cc29504b20e444ba425986d6010c363897101da09643ea873a852b1b1c18982c1061227dc0e680df09ea36a40ce80c5097e0bb419b871684b3010c4b884ad09561b3c36383a501da212c1b58a1116da07bc64d8c1903f608cc22b8b8903062f8212bc4010c3a0b4c2d041ef99b6279a0e4c5d70d71061632c81c8828b03940fc410b86ee092a07ac82905720bc2074c61d12e203b44258af50dd615c422a86d11b5a223a053c3a5013a25cc053836b176202a66cb8974814f2a640ce809d12e60ac419c82d7014e34941d583a9190a240c07482890d8a1be454980a912d6175460740a982460ce4158884b034603d4649832b028a02a408587ad0f5e1ea422b81bf08ee0fe42cc40f590961f4c3cb818908ee1664201895c81d30ce41d582b105ae048c0538c850752349454c884b065a37940c281450152095c4e9810b0f5a1ebc3df81bf039606bc24a865d1db1029e19c8971074a03b40538975173e2ec40af8adb14220eac1d484f704ba1fda053c53d12de0ce4158897101da0a542b5892d06da099454c82d716562c1469283a904b207bc05380f501d115ae2b58595813a25ca14ac09d12e62a6c2b5892c81d303a414a87cd0f4d15ae42e89b9006100ce1fd859500661b42169c61d1b5a212c05089ab080234ac53a823702560b4c2ba85731066007c06488ea80430cfc377897100421c5a298c4b509c10c1e1838c5e841b0c64106440580621d4a13dc64518f2174c0e18a2a800f174c5ed867304f50006003800108090d4e4ec877c84d309a42868509108e02c2134c84b12ba1444058426586ee051c1d542239a3e03f20a4c6090c6a19144b680d912d501e62be85310cda1e12010c291171a0a44111863f004201e464a8cdf15ae02c438887b3075e05240ba82690fe6190c238826517e109a6148822300f22b5c3868dc111263014409836b0d1d088e1a9822280f309a431f8291004216c403c814906ee0ebc388870f06a2330405687950dda010c2b546ed85222ed231fc6230c7d0086010802503f916c6134836b0b62257437689e783f22052376c6610cba204c34788928b631bb42d88b1d0c4a1834056889303f21e94409868f8a7a0eea2d8c68f08e61c540fc8351015915ae474850911d50f8e108892c86f702cc0c38918842323ac1c182b715ee21da106c1c119c6279c6c085b10c12119c36e82ad0dae29743708c0707c60f8405c804b19520834108850106f62b840e682a500a2195433e856b140a309449589ed12d115ae49b856b1325281650288130e25281602f856b125907ce36b81f293ff0abc52a49e180fa1f724efc313094612846f18dc893ab323442849b59332074403a49ad923a034447749a9814e0bca4d2c06b18751f862ff8cf90d6d132e0138023099510163f08404933f30cc20e84b5133b194c27048078cfa2dc41dd8c330969083e107801090031eac12547f599b621da3dcc1cd08a109ce13981748587010c3c686e5056e191c3dc8da505851ee62958b3e8c8f074c4f642c38952092c0fc847714ea19bc06484c884e7072c3da405980b21fd20ccc273033101fe161807e84a7191c740413d80da0d6c09e8252899f032c069888288a700245c344179aaa1a3c53a437d882e28b21bdc35d010e1cba142c28512ea1c2c6b5897106fa03b427b8a0c850b1c2c6b580fb12ea212c4ce852f0fee201c400828506f61ee43f384cf075a01640ba85111626253c2298c8a933b25c44ba899b81da2b6a46dc84b0e5200bc304896d15ae2c745ba8aad0cba196424d855b0fe621b4444892c91af198412548d387123362467c1cd0cb2355a412c6fd0eba2ae451088251ce61d4a382cd670e0a2692465c5d30a61231e4118afa9187192c39848bf9a86))) (q (q (ReplayFast.packedGroup 6 0x26c43b4897101021964026891901da0884282885112ba0d7c15082cf07a2131c1b586c70e7108863b480a912de25c404086590ada124c37a82210d3a27041408cea81d318240748973015225bc4b880810cb2013448c83a501da09640be87df136625b45a2896b0f322b4468c8c530d320a0c0ab825b13c20b6a12cc60901d225cc3b480a912de020432c82e70ed202a44b7897101da149442887df116225b4080c36b1a3103a6054896f0102196402689190dd21c4c624871506ae0402054c0810ed602a4350823f12e603a428282590ada05ec4024259810214a412c89750cf6122a12cc081015208fc4b986ef0cb230144b8423f8d421a8c3b5864b1062208c292817d07a209642b640e98dde02a430487128153253c040866d12da19cc63980a901d225cc4b5876b009a246415c8731118e0cdc2518a53047d0ae64b880ed10961414428895d044e10045e58aad0fa109163b58b63118d03a64b580810dde19b4074896c815302a41228972852b1b5c36a84e10622096613e8034848b013448c82b118f2067416782d8810302044b980a9809a027448c4081815225bc040896b0c8a07fe2e98d4081030204054896f04721dac122825903fe157c35683d084b30914054896f0ed60204026891913aa1cc43048635106225b40be857107a20a946848902848b02a44b7876b009a246419b88230946192c35b82a5047f223448142398ed608e441185230946192c2b683c90d6d08e63b5818503fe20c43568b4e83ff128c3b58d41118e1abc3ed41858ed62754398886b106102a611c896d03fe25cc3468971009a246407680a9120630a44ba84ff0f3225aa054c1ff12e60204054818504722a4c1104185809a2464158823912da07fc4b987690d1a02044b8884b016611241228871047e24b4775896b04b23b64171833706820d0c2388603030909664b6896b0ae2182c55282d70b3601244ae424583fe25cc040876912ea36143a8423f979a25b211cc1ff005225ca110c31705290486381822082031c2c6b4897101da212c6028b6d187e04045fd8698820302c43218696817f17bc2f88577089a11d4406843281671da44118759079a05f40904081809a24640408594812b212c1bd4081812a25d4040836b0ed202cc05f896f1a421ae44ea86450c9620c44b5882310d614a408085d7120502fe059809512ea0dac4b880bf173e25c40268769030a1a340768d190e7625b429486ff0b0a08e44288245136235942e88a0303c624b211cc7690e6215b40be87de830b25c407680690a461cc43ef8d1912d902fe3b4836b01da208c1da8b9f0a4615b4294873a816702544ba836b12e2013448c80ed0166378c49682af173e02fc19b8823094625bc16b8b150716336c5088a9f023a200462340bf8ed208e405f818512dd08e629184630e6106164ae804d12321da44a781491a821cc428285d30bae25ac48181a917fd02fe34684a481671da44b880ed0942127c4b7882304b102563b180950dfa0bf204ac971009a246419989728103013448c83c104de0254040839509160044250896f017e02cc4b94081812a0dac4b880ed12ea08e411f896f01023464668408192ea25c404a823f12de08e4249828106d6013448c884b12e635ac0c28eeb125a0abc0768c4916b21a7c0408a110716188c037423f809a08fc48c4239812a124c1d983c1009a246411c823f8d5e1ab46a08594847325ac140896f0d3e1a74304861d10e225cc37f87310b0a17fc11f8850812b0ecc1e0836b009a02544b7823912d60ae44b9861d0d090ae615c8d850e562d2439442b992de25c407682599a3200bc4b64239812a25bc1b58971047225cc39686bd19a213fc63983611b0908e604a896f03ff01340598918830b25c407689b0820325c40268919035204044b989d50e62182431a8ab712d9025604a826f0069040607686ef0e7502561df83b90782013448c856d18ba1652026c185009a25bc3b5810112ea2dbc04a86ef0d0619cc23581f3039207fc14f848b1b8e0ee41d983bf05ca15b424785051aae17ea0ffc04d12de04044ba846b03921a0c4b686730ed6025437786b90ba6253c4b580e98ae203a20e4c76b0942128c008835b14be0e4c14f8e34830b04044ba804d12de1dac152867308d60b4c2eb8b510da61ae453f8e4281d325ac598884b12da02f42fd8ab501d234da080c04d12de1dac04a897101da040449689df03fe0a940c281c883ff0254080892d009a07fc4b5894f12ba23ac481884b0802096472284c902562b0c06482118fe21fcc3c480b114ea08e42ce41ff820224b4475890306260b04026896f0ba615f443a819d129e1ee427a41b3854a0c641e6418586320612080c0950dde0842074ca7511290136074892d012a01344ba870b1ad60842074c971012a01344ba870b1ad61a3407680e916da1cec32c88710202253c0d98d7d120623ac02187d4836716141c68de318b212dc56386530b0104060268975012a25c43858d6b01d203b43fa40e986260b044b880ed10960dac1c3886513ee25740f7846d1d4d01360ff892d012a1a0c4b6860d0d1a03a44b586ef12e20b341d280ed056e06cc2bc81f30e261c545df8337025a0ae418c8903009a0b4c15e819d03620bac3e080c50f6e04041bbc14702ed0b4e3b183ca809b23ac096833703e602544b880ed1096) (ReplayFast.packedGroup 6 0x246c03086fd0baa1d6c2be85511666226402d89b3026e007431340618a361824089891b088a1bf43ad855100c22854538824d191d111626f891311f2146c3048113123615f4346828512463564381867d022e17fc442851f088a116c647451f8a8236cc1b58dff175d146e089891b09be244c47c82910a36147602889231bfe1c5228dc6fd0eb6154419b8aca8227044c21bc4371239044e26f8913005a3084491402d8cfa1d6c3c8811300590ca636786cd0d9217d419484f08a33096422b40a98dfa02a226fc76309be0e440f982d30daa10b226fc4df1222338428c836b169514661428ca7123a1bdc49080ed05e2073445b8bf518121b4226fc91f0d06247414280951246137c57a45038d9a0cd2228c58903ce11421cfc471073e1fda280c49314f1026e028809a8133177404c40798ba601e227ec4a918d10c1e180830687c735cc1f144e389c61c2200cc4e30031111627184448043140401044f989f2008227dc4fd004113ce710802081b7036c010443d887a0082087c10f0041133e28f8020897f14e401044b98a66008225bc51d004112ce28d8020895b1464010444188820082252c545004110e621c80208887110c010443b8876008224fc4b900411256259802089271c04010448f8e0e0082243c70b00a22bba242c5870036106c407446d8df221ca04cc58f013101e63198078886b0e24323435981160d62191c6f1064501ce284843480a7014c03940e98dd603a2226c0510b85112637c8dbe85eb15fc17a44339cca25ea218c48b155510b620c86a6880b34d45be43f99a6a2cea183c305060d0fde20c880687db008c26743e78de636921f1ceeb0b71069601281a487971da458d43c1804e219a1dfc02510650b8e69a8b3c858f0b1c171437d8b160df21dcc58717b10ed637288c8874f1b944cc4395862637121c9c315134d02de2c180b6843f116c10f437b8b0a2cd21b0c75b0a85076e2c181da861f15f4187435f87c21d0a1a8c591128d05760ae886886672014199434d89f600821a1c50300410cce2eb8a230db6282a134c6db0b1207a413442e78096082a171c0f114a10b7624584b507ee1d5a13ac7030151044e38181130b0a09d215ec98512fa262c4b38c551549014615e8050828303140a042db89160eea167c1e5102d0af60898e9685731bcc27942a18ce6175c51186d30ab507d626284c7019e219a04ac1f501290a5e48e8b95120d0a16089802084e704941d68a111b4a09ca140c431085a220a134c58701de0c4212dc65f1d31096605589a884530dcc3bc83a70f5602c41148c4c800b03b450882b700ea001428a42578ae61052110c6cb165907d655c848a812b1bf43ae8ab9012905262c281e3096e378c53d8a01021a03c46ef8bd881f72a7443d40e98c360d1c38a40d38f0e268a054c7611c52122c33d8a76812b1d4c1ca8a1f0021013618982c106110086026893f004202a2039c055069a2f9406982dd0d9e0acc15a84c9098e10041f9812707be0ebc3dd8291035d015e1a5802b880221ec45284c9098a032c02b87fa80430254496895d009a24fc0398903005603ec01088890e6625cc19b8d850eb628d446d896a812b013449f8073120600ac04a802112e50256039890301f6025439980e881f725c4026893f00560a440768975173e2ec43fa80a789ee0eb2041c19d0b3501ce026893f0056257404a884b129e01cc4b98083014e25ac0e0857d15f217541878467081218246c98ca110f219640a188eb0d321a5c45484970125029e015825712b901ce015895d129e01cc4b58b7512da161405385250ac61c12053c95d005625c4026893f16ea25b437f80ed1ace1d6c4ba80a70e5e2ec45cf833715b6057c3fa81510cb2363419840a78eb625d44ae802b12e2013449f8b7512da03b4304864114ea2fbc362819d1822364c1f14073805625c4026868d01da07042be8af90baa28d42d68c0f08ce25d44388d93167900ae026893f014e25bc039892d01f625d419f875f012a281c282814906d600c41d584a1005505264b780fb0c0e25d207dc0a70dde013449f895d01f625c40768bb1067e0962053c96f00e624b44b9876516522e7c039892d12de1d945948975009a2ec4039892d12de1d94594897512e203b44e08659014e21dc27b896f0eca01344ae893f129e05241d683ab05020cdc35b86b30e62124c2e985d70a0a25ac4818bff080207d2053c073125a19644b78765165225d4026809504aa199c4b686ff0c6a16144108cfb0fc2128c2508d65118a0fb407884e080e725bc4b8804d127e03b417780a7123208841bc825b12e61d9453c80730dfe2cf44b682b70cce09961c5887684b7013449f897101da25744b780a7123208841bc86ef01f609641a88a1114861ccc4258285010602b405887fd0fae14bc03b829684b30eac5a683a90e2e34f41348778844325c4026893f12ba03b44258975168225cc37780fb01060cfc1b682b7160a30641978265015a02bc74140e99b0a1d6c50f8404814f0134053893e8153029c48c40958a7a14a44ba804d127e266c4b8408194f21b4c2a4404d92e202544ba8081009a14a432c8b9f1809025629e804d812a25d4026891905a636142ca409581520134074897312de02544b840e981d2013448c876911d60884398833705622a144ae42218aca02a44b8804d01da)) (q (ReplayFast.packedGroup 6 0xcdc0ad84a313c624841588a6682b718240ed87650596034c0bc86b70d7620142de815b0ada05ac50d41798c1205743b281db0e620f140698269053a004401a80f10ada28740bc836684d318240ae876503b61cc40698eab054e1aa404586a503d20f9413483b918ce04343d143e58b6e15b21e2c08f094219d435b86b10492175c15342998ba639ac5ed41db83b615542ab8609006a14fc1e288510532201435b43c581a6094c71f40f3970a03ca0edc1db1c7e259425984a90a0a0584262429f8036161c20d84b507dd076e304829f10a2174c55084cf110229c205bc1db016e0c7a14fc15d131e1414503894684a715f42e988a682bb259414f876b01a618240ae82530e62263c1e2856d13be248460988f2878b0574304876b04a61cc471f898f02f60c72129c15d053e0f14129817b0ace20140c24253878a214415180d302ba1dac1e882531bc50f3e3b586bb16d2159c1f243c582ba0a7c3b580d30c1238fc4c782530ba620d46f1817b1bee0f3c189817b0ba61dac0788881167229c42a685b4847312b425b806c82bb05746258e3f0c1215f409f415d81a60a7c3b5860902ba08e42be88a7071e05ec078862b0ada27dc59c8881094615345e842398ba6057614f86091c7e09140bd815d100a08e2129c4a10ed6182433a89d50d62174c71f413f827e174c5ed82531afd0a7e0698609078a0a7c71f43e59bc60f4214fc76b006a0e3414f83e51a8e1cc21f2c823094638521e2c0d30c120f14174c6bd0dae1dac01a838d053e0f94463873109ae0ba21f2c5590e420f421e2c5d3131e182471c42e98ed60c2c1e282e8863b174c41a42e98ba628a20ffc57707c9047e263896481a71824174831d03fe38fc4c78539132207fc4c78e3f063a0ba41128a93126a260c30485d3106a050c42d854107060cd4196811f01a6222a2a3c10f0699150e2a18eda8a8b0274490454387d2320a0ffc2e9063a1dac1128a93126a260c30481ff12f6103c2a28542815302a46fc454586d60e0c4d089908a87185c30a885b0c12150c19a832d023e041c19b80ad157e034c4c845438a8202a44c841ff8c120ba418e81ff126a13fc4d1899083ff19640ff45418bbe268a18ec2e90c120e5c6f6898f0d7a1b4c36b831d160e214429181c31bd632a42d9431d926a0ba41cb8ded131e13fc4c8838312ca1af424984a91bf2260c4c4860f0c220894549885b063a24821f2c57907d90c765d085770af2178c45742e9926a260c304894706da0ba418e83971bda26244c783e500d634644c843e59bf201ae37e875b142a15f42a8806b049a323c1f28408863b0ba4490831d013a263a18ec6090eca0c7424984b30e4d0c764a382e912420ce449a831d18f20674576431d92ca12a4549893518ee35bc2408df885d30894549896505d238fc63b8397168214046fc89c8820b0cbc1968107020a177c10b80ad0e7a14ac0fc42e98c120ba45ed8935128e0db44c18ded1312263c51a831c85d324d44a3836d130618240e182e91bda26244c78a15063b26446fc8d1885d307040dd831d14ba12d4174431d8ba61212174c6090382174c242827b063a0ba45508df30ba6102453889a50ebe2b9427184b9069914e62e98a6e87370ef41cd43e587ca2af229ac80f18a203c41ca4533890a220425f88a68a43101c290451f90c22b9456284dd167114760f180ba8a370a9417344db89c613ca267c57d0baa3a7a245c60917b5116e2498445892a2b9221fc6110c1e02b2215c42b09f110de0688be515c6003c05685970e4a1322207c4930e521c9c267882285971b5c393421d865a0cd44368107049504d603082c10596087436986d50dfa0ef4216873f026a17b46384135877a17b41de82c1026a373c1de8d7d083218240e681e9002203c451284e10b7e16b40ce840e826b106420e85d109c20c0c09a440f85ba103c4848dab12a9103e30689431a02241a1f5c96316aa25821dec0310d0e10644cf439793062624305897a8027004c4b1421d80c20b0410e839b144200c210ec3bd0e8a0fac1cb8031083a30cc10e43eb8e8a1d1c01886d9083a26721dec06105820e6e20c8c7b0eae35741de801085bb136c47a42cb80c20b041fb421d85ba1742030c0610b0e0fac1658703073608742078609022e0fa421f8c670021103e08984df0a390e6e089839b09be0bd448f88f91246244c46889108597137c17a845b02270fac1cd80610b0e006c37e875b06c22d743a082cb02250fae1cd84df05ea247c03086590d1219f4343848b123a106c1f586fd0eb61d4c2078b9087d7244c47c82911b82248a1cdc061083601842c3839b0b9a078c0e6891109be244c211892087370bd41cd867d0baa246c21b891e87370bd448f80610b0e137c489892101da20dc1cd85d10eda078c24589111a3a1e0c491439b8836018217ac0610ce60bd42eb8ca085eb19cc030858700360bd42e9839b1ded044e36f83eb0ba10186030891f0ce6137c08982f51dee17b420e8031089d0bd665384df12260bd424089228227018448f875f194e137c489892109020a84491891119c20db408982f5817a2bfa089c0ed116e073417840618226246c03085d5088a19f416dc2db07c62e8c0ef82f4888b1a3426f844508b7248c6ff854685b70dec16d44458226246c03086fd0baa07dc222810d10c1111626f868d0226) (q (ReplayFast.packedGroup 6 0x21dc12584a90fb204ac4134127930603b4508873910a624c43f782b70716001443b824b01c612a43378d8882370a9c08d827906620ab4177895b12d231d44a58eed10c609f4487829119be125c0b8837106de07ec12587c710da02c45da83af0246049c68b417199be125c1488c751dda218c2c78c85175e0eb4092817110da03f403b821704d6073c3d987bf02ea06c402e42ad92b6264463a894b10c6228449c83ef055a243a1f7c0ed16560adc1488cdf1112074c1d6849710da051c12542ad856e264407682ad033a07041f2ca9912490cc613c895b054e046c4b4894b0cb2197432f833105de09f4487829102e20dc40fd87c7176a0f8602188f682e30a444318c85175e0eb449282c108b61f64436824b02e223da198c57d132203b44a588a112720adc5958b05039a17445d18413121e0a444448c8503a20eb4092833b028e207c4f5824a8653124c259872e84f30a9c08d865b04f203b469a8947003209f456b890a84f30a9c13c811a84fb15f42ea8eeb0c5609f428e42ad8afa17540a08c0d1d7909e613c865b15262abc41f893d18ea346439b82e31b3a30a447e89131dd20b04472845b051712a429586030a16334a08dca931abe26344a2826f0e72255433386650cb2258c42b89450b1e2a4c38582ad1dd6358458c82c108b60f9c19187d903f6092c3d887f1101621b424e87e707520eac645828b023605d43188331065e142c2f48328855b15f432c894513122a4c4998ed3056e0e2c50181cd000a104c5d183db16310a9e15683e100320a9c4b243e181da3b2c13c865b1a32383c5ba8db4855b2a4c4c48d5f131a251442b895512c609bc4bc855d080215c4517819d07c22ab40af86170bbe199c15684a9064604ac05642ad82be14a454984930966125443b84fb028605445648de506620cd46118337055a0baa184c8610c56079c184414d897212cc24a84f8815f02bc0a6886e86130c7c18443e19dae258a1eac929126624c45ba892a878b043451e43a18df6041c743439786de23fa1bac4b108ba1e4a1b4c39b08320ef4086875708362e0c27043678c3e2a2a1b1c10908a50c1e18a883c84df0dcc4c6417387520eac0b8817284131df40fd41dd858206d40ee88ad061a08240b3826f074105ce0b98092860b1bf41b4410b86ea042a17cc8f1154a23ba173c7331bf2089436842df92ae25942ee897b0597006406c42998bba00644b28299054f25ec06c89568533214432687650ac20a6214ac1c30b6632a41754251837e1fe20b2c4930e4e1cac12884f909f626ec6f84159895a08e41ad82a30c7205641ea40218dae008427c81651615086610c8334837716244eb417f8afa2bf20b1c66311ad034e2c2867f01a5056e2cc85a10aea08dc1df4141883a12347678997039a0be4270410f83ee127a069c4410bf900c62be8a56803300644b2401b8a16131200cc10f072e034c018841d0b82034c08783971bda263c018841d0a76023c04686090036056c15383f11be6050400c8921022b22944794019822a006414a4141894e12a424984f880330fc46cb899101120b045838947003234fc18181410e5e058c17541418582278c6c88407033603ba00cc2c107e2169c0dd81c302be147c05d80ef0d82124c1818407099200640bf806d13c60502153c957121626243048c8f033a23cc0bc8921160e01744a34295967214c20adc85102b6323c0ce81c3194a24820bcc0d113f5056e25984a90a0a2c0200dc10f072e00c429d80d31bda263c20e81150c12056c00d84b509c223cc18283010dbe1bf424988d509521da40bc85230a4a159439088b3036e24842d980d107e213220bcc01b160e1484463415b9216043c4ab8397006214ec0698ded131e107408a808f077a076c0ad85bd02f2037c18080ef11e623740218c43124107a628282df096505e614a86bd11a9056e1de80bb158a0c1c2c04031821e0e5c069860902b600c40bc841b0b7e043426c831082f3255c209857d0c5616ac48583f102f102de43282a68063056c08780d31bda263c0188991072e262430485c1121607a44a380b7058209de6438920816f1824069810f072e37b44c7815b1306262401885c103d2251c4ab890b11e6010c165886103ce2b1c184868b04ee02da165c8f305220bbc42d86d505961e34078843f00221e5412a8bb483d31da435e840f0daa1b5c25488f3059603c400881e9009a248406882b109920b641f8819d191d0b2e270899506210a9e753830a82b7043c0698ded131e00c41cb8ec502b6076e2be85d10ca62b1c633858082b718246f184131dd6251c0ad83f11216255c0bccc6d11e5058e24980c513b9056e4ab89891216323c0ce805d11e500c60188d96821f056c71f85d302f215f408787ed131e24840ce89d0821f043c268860902b638fc2be85d3012e1732087c60901a605740ad8e3f0afa174c0bc8249011a09a43398aa11646076c0b185c10b9a2b140c98b1109c612fc1a6810f15a613ca0b1c08d164617141f0810d0dbe138c25f834d021e32cc0b18310853b03c429f88d919561382134c57d0ba609240458849054e1acc2b486b4849320144248ce90022128455486b482f3056c2458e3e82d720146558ef682b725940ed86090eca1cc419b80d302b609341b1824918f224844bd888d121627e42eb82e682b718240ed87650e62) (ReplayFast.packedGroup 6 0x6e00d899112ca1bfc11280930e5e0cdc37a805d0cb20b8a02ec5850f790116053801b0b0a00144b286ff0fbe190474e836500ba26dc16084b5008a079c2ed84d10b99017625489910dea25ec772898912ae251c42d8df9044a24d402e890b052210d4161827280bb16140228a5d08360a7c2fb813904060bb406284c8808b161436f84b503be06d40cd813b0bf21344101401b8dfe12cc24a814d0972011451b84fb0886036c3ef4005814e001400d807500ba25a44ad80c106d6252c37f86051142049c2ea84a90fb2243c264812b029e24941848a99019604341eb81a4829f2c4425a84d316710176053801b0c7600144c6895b07e2315c0ce857f07e216ac4a585d5121e017447b412394ba17cc4304075814e006c002898d129601d409141278afe18ec37f84b3092a053425c804509f637cc0988e6e824725a40608337175e243c2ea8604818318ec63183290127141464c4075814e006c002898d12b60fc462b819d12d20ff431d858f1296218c2ee870b02fe243c1488baf03fa049419d841f0c5e1a7a00dc01b114200140c8897f12d226344ad8863014e03040e784a90df6319409580c500ea24945bc81ab01961e2470e40458dfe12cc0a6843b1c11006e002819112fe25a44c6895b1296218c05386ff0bba006c02289390182073c25486fb18ca04ac0628075124a2de47248339153206ac1448e75065901d62c2895b0582346c25a81e7117a176c48788f718de1732022c86301da0adc5958045039e12a437d83ef18ca04ac4f88d8904b215cc3c4845308ee2e4a022c0ed160a037c59582b710c61c2c2598045092a12e427d84e10206104c19783351aaa352c47b886d04be125c072824a8037029c0028585032225fc4b4898d12b6252c43185dd0cb211ec00d89390182073c2548c650256031403a89251c920e8404940758b0a1bfc4db84b503ce22f433b401b88f6196407682b716562c145ad81cd0cd616bc2e8881101ce104c3378416800b03b405386ff000a24f449d801b00ea1bd445081270e6e048c076894519b60e1c29581fb0f8e1f64177836b107e18ac47e8c2912260b0443088e503020a2c02181d90519049e2bf863b0dfe19642fe85ff1dd637cc6148c57122606542a540758afe18ec37f86f500ea270200dc93d128a20fc076870b12821004093814f1142336c1c3801b0e6e03040e784a90a5604ac0fc81730c05006e1c380ed128a24f466d836b080220fc33081f90182073c254801b0c0606ac6bd89131afa23f20b9c4770d3208c45f7414f8e1624f44a28127080220fc07689c114221cec331814f0182073c254852d15aa04ac0fc84e5015a11dc0d58d7b14ea2fbc0ad86cd04560caa0a7c0ed0e76284449e8401107e249c15b814f039e12a42968ad5025607e4272889b0159053e49382b701da0992093c6f3008900161b9800482471bfc24a814d08860f12060c6ff097212cc24a814d09f6163468d84430181001607680a7000a057c2bf863b0dfe01d632c85fd0bfe37cc62b8241032a2144631886102fe0b840e24005800a3522022cd870d8e1b142008ce714ea273409585170c4200941284005829e03b405386ff000a011403a83e7097212cc24a86f509f62b6c08181551bca1fbc48d89b7125d01d60a78163014e00140228951109e198c33080ed024e1f64436817311d9011607686ff02460f9c24a814d088601140868d1a808b1bd438583f902aa01143f78928808b03b437a84f70cc201d41d682570fca1f8c02242578d261a446aa825714e901d6001805790761bd461a8074808b1dfc07683e7008a0eb409284f708ee1b1c02b404588021a4c3488291085229d46958045019219ba091c6630cc2058c3858122824f1fdc56d412383f203b409388430dea21dc25481cf10da209c1d5850b0246131a0a8c47702a1073e25484031975054624d80930d3d049e3e58401024e12a44fe87d9025602c423b8d2317dd015e3e587a115aa015c53a8bef0a2e15d46918499163a06b2093c40101da21dc3638ce71b0e04ac28b400581da25344af80051256049c56d86f50dfe0f9c0a884951bca26dc48b41278cc619840b181fb0fce049c24c836707fe15cc20a8420824f211c436817311d100162c2895f129a211c33086f5056e280c1c5841302c600146a5812682eb0bc43688a491bd226fa0a7c0ed014e1bfc0a7863b0afe057c32c85ff0bfa37cc62b819d0482065454c8851123e318c1708860829f1c2c05385dd04de073c07686f512c628440af855d0dfe05d408d83e7029612cc24a814d075610ec2218e691c1204340a7417581da057c37a89550aba25e42ee870b04ba098c7248125123e0b0468d84a7092a2b54272850302e9073e07686f512c628440af855d12661fbc0e781550235073e4bc895501da09745ad81250d9a1b3c56a817592f2255442b89cd1dae1154691862c82370b3c33440a79526046c4c189871286254c4c089611c1603b42ae87391822284405381cf112e241c1488baf075a049419d84f7135e072c1fe839f0f6a2f740ba41cf930603b4508894318221ce44298931056e0e2c1258171000a0ff4093c86d02e5029e4c180ed1286304442989770802049c0e789070522029c0b841cf92ee10044c180ed0e7219644a1885303c605c427b83ad0d261a446aa8a4f14e905c60768a111822))))) (q (q (q (ReplayFast.packedGroup 6 0xb62009c005005a004c63b801912ca25ec53a89568027001402e8005005a2a4c0058ce100c203b4142801309521204368854f06722a6416b8a851d22012417c4013800a00b40058ce100c21d6c37e8285108e258449e892b12be0ce408e84af05fa120432c801312c6253434b8aed13d2125c0d18374823b00140168a930239002e0028a350016001437e812314f2260c4c4815192f6259409dcb7512ad048e3ad80f2823b03b44b08cc912bd045e2bf867d022e0c3c2ff819903aa0fa46f9812281eb1bdc27885eb0669002e0028a35000a1d6c00580f38e0a14946b3400b800a002c02ec3610dfa0e646ca400b800a1bf453c875b15260c1430480ed050a03d4254800b109e25044bc8977125e381415b89db173a108c5828023066e0cf419d872b0a0a07a412c828109e20c940574023856e0e5c4448363065d002e002828501ea12a4549800b128636fc493400b800a0a1407a86fd14f22a4c182860900ba03cc2548ad501da131c011813b13e213140e784ef07f6047408481070f160f7c147800b0d3e11cc34c40f3800a14f40a8405d800a0a1407a86fd14f20c1430482cd0a5205442548ad5152603b4263802313e213140e783fb02760a0c02e89311dce0adc582825917260554443405d81da27c42b88acd01e61eec3f8849b00b904ee4c0813b12650546002828501ea12a437e8a790eb60c1416685050a16141c70f872b08c60cdc2b6816f152603b44f883ab075e38b47738291051e0efc56640f5800a1bf453c875b060a18240768285108e25844b1893d1256257c37b825b06da0adc21180f51de22e7425882fd08a6196475141278cda355a06ac4f501a904560408c530ae203b45e587250da20ad41e084c905a228ba081c5710c2e069c2cd40cb8de60602040caad02a1009e2c284b503ce2b1c2e484dd143a176a012c027004600946988836807b28ec41b402f9d7636d2002c005005e00f40028983053225940818765024e12a404082cd019604544bd864515420a740b5411592ae100408a4081807a260c002892101020b7a093c03d000a260c14c8765024d00f6002802f007a00140b2894b032a24945de8c78832b0014040816482ff0ff41f980f3015905ce5568c5317ce1c940564165807a261c4bf89691296218c08180050d1a08144878aad047a2e5449285010952256c0c884c50a1623dc0588b36815706a437b84a90ae23bc415982b518a6167406783c0807b040c00280ab18f202040ce803d12260ac4738403d8ba61d94322857d154200f4249808118f206740b284a907e203b426285050e620934260826882cb2a6448b415198a602b2067c4a90a16393a055c103000a2a4c0a780cf015624f44a18941122615c41588e1c81572a4c076868d02a212a40b280ab12ee246c707815f06720ac456785e7065902ae25480ed02be0a5c2b88667174202aa0b2c165123623b419c8a8682cb03b41f389fd09522a4c0e7837301da270432c88490ade2b3c0b9891c82a32a4c076884712c2257c48b857106e636d43328667159e2a646f281a308b9033e0818005029e1a3453c86d30daa05444178165127a250c4a0893b11fa239425481cf080203642648ac30c2e0166067805882cb03b41f3816506e603b41f3882f15262704508817f0cce1e1c0fd87f10fce0604482895111da1f6424e8c8a830312a407683e7039e05ca0bfc90711de046c4a98043193505ce07689f1142227042b886670f0e36240fd824b057e115c43683fb075204ac5bb82350159059616080ed12c225344808db511d22b6c32c86650cce0f6c294841309c217445638303112105462eb8306829f1d940a6c4b3024f125425c8164815712a437980ed123624745fa88f9122a2ab419186d1080231943cd87f1025602ac56180d4820700140178127000a260c08187650c8a0a64398833718f202040ce8b211241040e0938df9000a0894081898312ca272c4bd4127800a049c017c6ff0c6a19b42c285ff0eca0a1c121802e824f2a4c4508df9000a040c093894b12d224e44c384a9027625fc63c8081033a0f9209dc2b71991049e3b281270c8a31e42e9857d154202040ce803d19c20d446a7813985c6233c178412782062a4c09c8ce1024e24bc49589310ae23872093cce115261a341c58a690f1e049c49e8941122612a476e413982062a4c53c86d706a204e4497892b126224a42548571139a2b54632855d033a139406282eb066e29d451f82e282731a34093ca9305c60fe450883e7024e1b343f78a6914b21e3c2b885e712be25443ec821c824f2a4c3e78a9312c2199c15b81fb0da20d4c275821882071d9424985010966125425c814d09f6150c065cb331185031e494892f125624c448884010ae212a4264859d05a23872040c08104f503064b0857112bd029e254844881270b940de885080eb063c0eb405d8d3e2c7414781ac808b187c31080c7086e1b3c546401b8de21a5c5528a17080622aa005c7f102a10016053801b000a26244c889470c0a1754485829104ee002c022856318c501161b983370751006e0028991128e0dcc00289651dca26444a380a70dea006c49080450dfe12cc24a84b909f6040c6f24045924212a408a401b800a25947728989128e029c37f8045003626dc25a805d066e0d9471888bd175e242a02ec4b50e5e214429281b90e45) (ReplayFast.packedGroup 6 0x258449582af0ae20e9c0e6851b033a16742cd860900ba1584529401d810e001415285d7016a025400e897f125e23b448d8383010e0014053c5d7014e27ca00ec087000a0a942eb80b5014a0254385801d10c624944ad8191130e24e447b80d1155a314c2648be91d6e12a400d401d815e021c00282a50bae02d4052876703da00740a640a79036073405340bb89522a34285850710363adc11b8222803b1bcc254801d0176031c48a8929055e3622063c4a90802031c4ed8aad13fa1314581850b045d02ee4988b03123900762b8801c815f001404382a50bae02d4052897b02c231dc05740b5862e012c54040af800a02544c88087014a057449a83830bae27cc0e6859f014f067428d40a5800a1d9c33686350b25021e05280050ed20c641ae80871b062c1c36b8092814b029c00480050d7a124c369872d00fe248413e89350baa0ac44c1899110b607b44b281f709520292053c005005200244b28009130625ec09d8988810324ac0fa88e28013002403fc095000901ee6f180b6804f12d401382c7040100ce6d782af01da234c29581cf019e12a401940778a0a13ea03ac97712a626b4695403b892a110c559401595ce0d0a009c0050d7a1b5c035800506ba2332004c00500261af424986d7074a00544318969095201d449280090536243c4ad803b11ed00260028013002a01d45bc89250d7a124c4b484a90e5a261c4c688630dce03b41d289391c3a15dc2bc80cf0012243c5dc807b00ee041c1c080f5153e141c073888280f7256c4c68863085e125c3b9847907c2109a03bc0a7015e042410b837f066900264ad896910c607b403f800907be120c3e487dd087e01ec37180a705e201dc0eb407b80f610bc32e84970be21a6c10a829280ff02cc47b4075800a004c35e8493002a25a4254872d130e218c37380ed074a01d4487806b12720adc4ad89db173a02044288207023205f447b80b309ce1ed403f80c506ee298203fc005160e01d4035835d0d7a1b5c369876901ee01fc2d2880f083a13541ec856c81670adc254810901c6032405a40af83f6092c22b80b10a0e2fda053c3df087e120c22b82b708da07ec371834113fe085c19a8281015d020600286bd092612a4373865103862c1c2828046802b001400986bd09261b5c373872d01da005414d806b010238dc1d8865b13821cdc4fe8c290cb623e448a88e11dd21f641454081874a215c4b1891f12aa242447884a90077034454680430a0e142c38d8ca31971005600280130d7a124c36a86d30dce1cb407680b3056200ec51d8081080a12a4067852b0a5a1b4466d81fb03f21f1c00a89311252196c5ce8d190af210fc22b8beb0fb21a64118860280770ac401d8932814b0e0c5d083a7028215dc2bc81cd014a3af201dc963095225544c0885701da38742bb8579014e0e9c48481cd0baa00ec6ba80a58176106c052825508a502ce00980050e5a1af424980ed0166044407d84a90101044648e8bcd122103ee00980050e5a1af424986d30dce163c0768075010210144fe852b0a5a03ec66d81fb022204dc07689311252196c7748d190fb2180a09bc0ed179a0adc1d389b51406254c6c4818f0086104c2bd83dd084904464838bcd11f503ee00281190256081c4d983f10386323a059c0050d7a124c36a86d30dce1cb407689631266260448f895509520adc03a89090da2029e1c18a190fde037c1d381d3039a0adc053873d0cb217942e882b90826041c08483db0a29029e294852d09c2104c1ed88f080eb35dc002406b800a1da41ae81970626070c0db817d040d00565318075074d004e00a8012802f238447c884512290056014800480273b2c00b8013123625e44bb8015000a1da40768d1906d62c9418b8a7b022202cc36d86dd0dae106c5cc4013802e257c00a80051b4603140f48013160d005e00a801700d6029c076816f094e12a424984b3026e214c48e88ef01f6254a0b7c10b003b26b400e410b81da196c3788d1913860c9c77840a781da258475d810b1db2200c68c8ad108e213a40ab83850fed01ae002813f1b46065c062819d159a2584254801d98ca254a00bc015130215c4378896310ae03b43858017123e01ac25488f112aa03445568c5317d2006c17f4017800a04fc18984a9002e1b4200dc12d0ff500567658819003a03b400a86c70d9e0204254805b07a9005600e801b01da042c67086f51de224744988daf00b61e9400a40339b12092c0fc81fb0cde06ac0198bea8037206409f801d01da0204254813f080a14b429586f3002b03b466d81fb002a0e0c4d187c7056e19640ba401581da24c475080150cb6006a040c961184a346200ec0ed10ae258c4bc893313021bc4053891f055e0074255895508022f2c5568c530e4a1f441f68081025a388a00ec01d12f1029e4b180a7027f001424984b3117501ae48f806b130104de56888030a5210aa085c9611dba245a035c2b1003901763048597174e1cc202dc0ed19b60e2c1c18876803b1bc47784013858200141898197010e176c228824e801702c40c4810b04961f0417881d3035d0016009857d000a1bf43ad85510016289c322813e8017001437e875b0026002c2a88b3300ba007403589b300b604dc313416b86d21b741cd4165819e27f437b811482470b44264411d8d9a03b40e78657196e15cc024c3ed0442)) (q (ReplayFast.packedGroup 6 0x3c00c8dd1131d003e0028013001e007200bc005006e259a007c0050026003c00b897d11da3afc5394017802e004c007809d000a19b449b88f518aa034440e890d0bae0dec0dd8bcf194200d425a84fd099a370c279848f00ed005e0028013007e004c0078009002e02f401e871506ae045403a40178012001442f8937130a379c47a82af01a236242548959155a314c5f4801b1d6d004e002800f0d1a248c48d8925122e244400985850cda245472280170bae17840e683a6802f245420088e1106e23e400b8bdd1586104c23787f10fe617443f181cd082a13d425581a7025602c2009c0131229003e002802d001e007604e8966801f003c4108005003a010604e897c803b027400288f512b20034486400f800a0074007803f92fa00de05e8770801f00dc05e800f11de0364473400f801202f438a835506ae01d401f85fb105e003c056403780120014076885f01562612016c0050d1a248c48d891711c224542008e45002620842c2866d11f2005c5ee8ac3082611bc3f88b6518ce2b1c3f18581082a0f5c0774013800a246c49180bd17ea29d2007c0d1001e1c94264867900250076102801c80531dac152831700ba0cca00fc2a50bae2a0a00ec005132625fc4878dd3130d004e0048d891ac60acc15a83c080130144002c01d0012004c00f80711bf201ac0048013003e01c4076800506ba37e4189897b0d7e25941608e7d12ad007e03f800901da259449088f301a2007c01681e9005100b600480ed12421b0c02c4029800a1af436b86d5001237e43b4857d002600743988651136605f401b808707a20aa46cc80cd06221364633401f801203b4479800901da259400480ed12420074485897b001a255a009c009000a1d9c054801306ba065c189801f014a018a00fc009000a02a40168013801203b449080050082260c054801d12160a644b289570a4e23cc006897b0d7a15f463c85d304a61b540c98d2d0121002600f800500520d7435e86d70da60024428871d052900260408009000a007c27f872d0ed200a435e86e70026089449a89910706022436a8b070c9e26cc0be82f301be1cf429484e108fe15b2040c00500520d7400f86bd0dae1b4c3228b07052a2142014c02900122484040800912ca23cc0688005003e1af428284930952047a040c0290012248404a801f003a001418d8081136605f4002801f0d7a1da400e871f006d0256002801f001202044d9817d0ed2007432886bd0e3e0d3c36b86d5010e0f446cc80cd0622136465a4087871a0c0462c803509c102064b288f3000a1da4158873100b30cdc54240298052007418d8059003e1914002876909fe312c42883cb054605ec2b383cd0d4a0e8a02cc005003e191446384a30ed21cc42e98e150d7600d41e482448053007c00286450052312c42882a30ba60f3a014c01f000a1914174824502f6094a00fc01f00b200143b4802901e601c44c8813f13061bdc63b896509520b9c014801f000a1da40798c77003225ec041819680b300a409f80050ed203cc00f89830dee31dc02c8965044a272200fc029027e00143b480f3003a00245a08a93003e25dc4af897f11da020402c892e81032414254884f056e0e0c4ed80b3173a115c50c83a715ee074c0fd401f800a1da401480f300122a4c09f801d00b2007c483890111f615c43e74059800a00b602c8087047e2c1a00fc029001200143b480f315262d04346813f074a007c282885100b2089c01684a9108e25844b488e9125630e4057402d93e220bc016896111de24c405981f4805b20bc7788449057e020200fc029001200145a0868d027e1da407983a5160e182411f8087003e1b2c254859b108e25844b488e9125602bc0f883a6803f00a40048005047e021c41881190c121da40798a93027e27c40168ef10da2258447789310ae6254c0e780b3003e2fba043c00506ba02544ef838d006a061202cc005012a277c6f1867513a900b600286cd056e0afc2cd8599033a069c1e08197125500a6014800900b200b40434059805200244bd89210012262400e890b0f32260a014c0050052016463b814f12ca24844c184a9174102ae2b88bcb02e62b3a02cc14f003a016406380ab0902243a063c059090225fa055c059018e02ac2408986815702ac2408968818f044c49240938ae22c0a02cc6f3003a01644828907120215c42548c011b11016602c897712c2247447781a902f1016602c88e911c202ac4764059800a0e9402c884f1236257c000c2b101a212a4546850b0a0e2e742648bb905b21c6c0d287b3198a00040708177197101663468103004a024c48b891509522ab420080431a7601642644093820615c400283a5035202ac2ce894d153a0ffc04940af87061bdc0818a19095e12c415b80af05e20bcc0e981d101ca0822057c38106fe1b8c1198e070905029632281c30e6204f42328aa0812b0014189819706ba1d9c00e804d079a0a8c27640938312010c3ee8cc2810f00746f7407180122094002401d810e01c400e8005012a37e40a4827c810f007400282a50152175c05a4071803a03b44bd86bf000a02546fc81490032255c53a8964803b021c049801d000a1d9c0384093800a1d9c1ae8319036627bc1e1885510621b5c049873080bb05ec1c783d2803b021c00282a50bae02d405280950ece00744b4891712be) (ReplayFast.packedGroup 6 0x3b41d28063010a01040008064810b01a4341808109be0ac40318285015e15e4048800d0b1e07cc0f6829b00ca02ec03b406f80de01a6034805b006201ac0768c2900d201ac018805d00b600341db8077055e024407680590282062403180850f4a033c3ec824b0162019409b823715090216034800d0062017402d83b700ee03b40c4806b028203ac09f407f870e0632034c07f010a03b404e8069124a06544704085813a20dc0c3892480ff00c404e891e80d300341db807f013a20dc49288f9030e20dc470800d0b1e03b448a8917008602143ea80690a5e1fdc3ff866317fa34cc3d08c950361021607685371a8a19840a981ee80ff00341db80311ad901be04e84de80671e94019806e80d3024c65640678cb2184a018c067006201a4006807f0ce622dc2f681cd077a02aa03fc031013a0bd2034c031001a11ac0d340318062019e07681a28063003403f80310ba614fc0d281a30142220418f806900ce1824728819300d501a66ab865905c603c4451406781420c7c0e682c900ce3384042844e80cf025c07881e7021a0c2c70080dd00d2019c20481c50b6902860d2857d014219641718d9d0c2502862e48a23039a228467082f11222021608c83f4806300342e980310afa2014008825318a217245b08271039a113c67080850c121dc4038806319fe0192042cce1089e00342e986b506be16d40ce81851bfe0b5203fc07f032e00342c7868d010a20dc0358915122e142425484c715e604a415584c50142339411d817f05ee15e443f4085801a069c1d285d30b1e03e404e809100c60204068864900ca02140758077014e000402040858a7e05ec014838f01e2220459c808502d9034600685d3013a018c25482b100ca034426489e515c5069e3b585d3006215f40088c511da229b45b0835f1775069667a805a80ff01fc0d1c54500e9066e0f08ea480ff01fc0cbc05b013a249203fc07f00d60034470819504a6006c0a189131bfe09fc1b983a904ba04fa0cacce112220e0c0a68af7027d01fe03f809d03270194038833905622a14031407f801a027400d80eb001a006c03b80630562016424a84b90d1a1fbc1d380df039a13846ab819308261964402804100ca01fc0a1804303a62d4c2dd401b8ba615f452b84b90052094c6f1853302f603c459c801a81f3174c46586331d2603e45ed41938bb20a94025806504160674571418d8a5a341a023c78703f20e2458b40098012011a011c009004505fe004817e831300244694105801204120bac00902e905c60048170800b001426d4185800a0b720c0c00509c505e60028e1882ef00241394173801208a20b7c00913b502fe00480be82cb001445f415d801227c201cc009007102660028098829f00242fd409b800a026a0a6c00914d105060048dae827f002443b413d8012304209dc00519e104de002826c82470014616411f800a13f208ec00518a904660028cdc822b00146f3411380122fb2088c0091de1042e0028e54821300147594107800a1952081c0051be903ee0028e5e81ef002473140f580120632079c005105503ae0028e1281c300246db40cd800a3832063c0090f1d02be0048e1c8157001444e40a980122fea052c0090715028e0048a10812b002436840938012285a048c00510bd021e004832e810300144c2407f80121cf203bc005126d01d6002898e80e300144a4406b800a248a032c00511e9018e002896680bb00144c5405b800a264a02cc00512b101460048334809f00241964049800a25f2022c0090e310106002890c807f00243148715046e166a01ec5d70ce60b4c23582a50da61ae45b08552806f00145d08984806b00144be868d130a2a54226880315a2346413084750896055c3e140338012188c2868712805b00144be80ed130a200c56884e9021500ae002800901da0f9c42f862d015a1e1c3c08322802f03b40218016803b04b42cd8455046e172a00dc4f302d9005e05880fd0f661e740128670801f0024075400d800a003c4bd800d1312263c30e8dd0801f003c0028967013a245a007c00f12360014020400f8036005c00d800500120034007898b12920d2c42f801d12b2014c53a887b023a00aa00ec005001a003c4a4898b10be011447a401b800a248c006891f0c3a3944007c00d001e006c002897d050a14243418c71000a0024389897c8037003c341828500c2003400d85091071006e002801b1309003e002801d001e0102012c0091b71003e006801d001e027400480051316264c49b82af004a016a007c09d00120014076800d17960af44ac8c550292003a012c005001227f44c58993126e00cc59f401d800a003415d8922802f273c00e8025002d0076366801c802f00240768bcb002d007636585750ae6013c024401b82ca0a1200bc0091996028c6ee80ad0e4a362415a83c102461672009c0ed0555003e002890d18d6331c5ea89cd17fe0194666845904760fb2006c005001200341428061194e003c4c78965003214241a28718801f00346538061002e002414284a90ebe329c030800f00260a8460988ed11de024c47140138952003c05e8c1311da23bc68588de801f00140048de705623622006c005001e216c4c7897b124225944798991002619b40068935109a20744a3890b0ed6164c3048dd0801b255c490897b104200344854013800a))) (q (q (ReplayFast.packedGroup 6 0x4160895512121d3c47840258002005c03783a501da376404580c110ae25544c08963121200c430d803715e606fc19b87b5033e009471d80c514c1030604583a501da1834312895310a6241c4b08037037e1ed40128495097202d462288ee8063022c1d280ed10ae25544c089631212186c01b80b10f661fcc01280311c7501be0698d29066e01ba022c955130201144b140bd80021c0c08b406780021d8c03340a786ee19c204ec0330739022e31186191301005e000800d0ba62b7400b803f800201a42e9857d0ec222dc053803e802f002c0068069074a022c04e8ce517f2143c284850d129a25a44238901068e005c474409d8002003401e808b0302174c56e8609063a023400080690ba615f425a8aeb0a69026622c85090e2225844b48847184a24ac30d82b70209022e000800d0ba62b7401e808b19ca141405b808380d2174c2be84b9090a039c041834d01b61922045c00d0ba615f430485ab1be6020e2e9857d0b56033c3b5831d097e05ec057846100d901a600085d30afa083201fc1eb01160724536403d8ba6033c4658a65024d007633983bd0bd9003600e800d00d10076000800d003a00f404c828503e600fc18980828133000414281f30632020e00080bd01c2339419b850905ca0304041895e807b007401e801185a61b4c2358b6f0ec219cc29e85ed14be10c400889c7083a1d042e8403f803a0a1400680bd01da339428785090a1a03044b0884712be24044958099007e0adc0d0814101f900f63b0803c80cf0c4c1c880d706b22d7a00ec00d00d2003405e801d19ca037400e800d00023b2c25c849500660274160831300ce176c22880f7912202d6000831305820c344fb84e1071e21f204ec3d51031019e0008d7d06d6019c05a401d801a0074034c0bd17f22cbc19f893b1282036449e401d801a0e9403480bd08d2053c346801d026e027200ec00d01ee053c282868d016e007207bc19116f5007600680bd17f200cc00e8929125e100470840e78ed6121422384a308be15b40bd8834816f000425c876b092a0b0418989df0ada05ec40280b5016e372421c8bc4816b31644ce4069854a175c05a80010bae0c6400680bd17f20cdc3b58e3d0366012c0bd8ddb041d007600680bd08d201a400e8033125d00762b8801c80d30434498404f80020b044a988ef0e9e241a006c0e70e0619f4006806901ee00ec2c2816b0866013c04b40e780d2003401d80dd01ed00360348ca7007600344a5809f12d1003601d8069012e1a342ee80ed01ce37f45038e41107e24f400682aa81cf01fc28481230e2236d41b98adb075211f412e811a80d31a0c000814301ce176c1628069004f00042c2831308a2009c69689f7016e03bc33f8ca081cf050c0a4868300d300ec2ee812900d2039c4bf4129825226320a1c2750d1a00ec2ee81430c12058c672850902a5058e00081430c6e0d6c420858506261dac0be8dc9151e0e3c35588a6828700ec3468275028617740a984a90a12058c4bf8ad512b5058e28484a90d1a04344948ad5125d054e4b4810d1255050e00081430cda0b04189876b13be32bc35b8e1502a60b9469f83b313ed054e45c81c70c020b1c2448010826f002c284850f0a1a25344b4895f026e24020a1c66d1aa505063be8094827b256c487874f11ed04de720801682530434499403b8b0a00ec0008495091e16146c7403b891e00ec10f84108233125407a410d856e0e0c0a680a5018d040e4c687ef1265013e30487110c3a17fc716893304260adc02740f58002123c4db40bf8cb62b4468c8321017d039e050896880d301a40c38a590fdd034600083130582034403d40dd8a12034e4238969030e258a068c48f01a5033e000857d0fd902ee2628e0315e502be11c84bf0a8d029e00082c10ce61a541898a250eaa1b4c6cf816905f61a02050c509090d004e42b801312c5011628484a902de0bdc30d8044813b004c474409799ca2bfc091409386e234e2042c4950afe123c029406f8002067c0628d2680d7110c52e40699076061c4994061801606c46614053961a0002022c347008900de289834915e500ce1c182b701da2cfc0a680a3014a1fda018ca6109862b0a006c0ed09521424693815d019207d2005c2cd0003068c005800d11f2002c03089250062247c000891300d603b444f827f1bfe1cd45d7400d801600c40008061001a1754076891f124a244c09e806b106e00dc1238b6d01ea35340518d070cb235cc1f181bb1b86050c01987f6806f002c030892501da0004775865904fd002e04e806300a6016c14284a9006e01dc157803100ba00040388091001a163c076809517ca01643ec8069176e02b4037857702de07fc1ef8a310016197424b8cde801702b400580e70eed01be04880b1102207b4018805d000201c43178b9302162c74239866a80d300dc04e8077055e0004038800d0b1e03b40bc80ab067201ba029c09d006e01dc000807106f20abc031803100ba0244006857d17ca34940a08613076a19640b181cd016217446678058806f0274031803100ba00040388091001a03b4034805b050a05ac1de84a90e0601643158081006e014c3ec80410aee15e4366833917722022034c09d001a03b4034406f953230c40274069800201c40188103112e057a000c1a300d201bc26f868301020244006858f050a) (ReplayFast.packedGroup 6 0x184c32c824b056e15f402c83a70fde280c0e68413174601040e8801b00e20a440bb8baf067627aa00dc00b012203b41d280650086038c6368bc109061a4c1f989eb00aa029a00bc05b01da346400a8080801f00040048003000e017402c805b05de1244020800f002e01c4066829101da336c051807f00fa1f247258176802f0004248805b001a31641b586130cb2076a007c0030012001c02d800f019a017402d80ed010a3464040400f8012000c003805d00b6000424880ed010a0204080800d80020c4c16089f7009a037c0e6813b15460612004c003000e017402d809101da012466d800900ee03ac15b8bcd167e268c1d387ef014a028c32c81cb00fa07ec3d787c90fa600340ba84eb0efa062c028400d856e00e40c5821b045a015474a400981da000c02d800700ba016466d82ef00121e9403f807d0f92003c038815f0cb2003402080650522392a007c00300b6001c02e8009005a000416080270292176a004c003000e017402c805b00920244076803500c604740048071019a057c56d8659001a010414883ad029605c2006c001062a078c50e83b900960774077400980020b0418980d10c122fbc5518d2a800f000c02d80ed000e174c01e80090302003403b80eb056e04e400085d300d22b741628860801b005c00040098006001c01e808100b603b4004807701d60adc09c82b7012203b4034804100c6028c4d1814d014a0e9c3f781cb049607443d7876f0072179c04a4009800e000c02d80ed003601c4066800c800f1a34001805b012203b4024800900e2033402c815f15b61964031811d000e1f6403f84a901962b540958081021a031c272858500ee099c12e826310920ea4028804111821b340158a74800f000c02d800700060024038805b019a03b4006cadb02be000432c805900ca012c00680410bae0c542e78d7d143a066c1c981671b85003602187d5193604fa004c00300921a3402d8063001212a40068077056e0444086400d80b20474254812b023e1f6408e805900921a3404880650096032400f804104222b0a004c063023a016c00380010ed60c4c05b81590a0a12b404d84cd06b622d2003c03300ed000e0058003001a003c1428007012e182409a80bd0011001e007828500060034003809680271d042f64007801600043048135061e1d7c003400f8006004c00780d31a5233f4009800f01a61424001840d0952132c0c3400f801a004c00180ed001e39746728bf91a1a14140188b2f0cb634645688dc102ae0a0c05487f6801f00040068013000603b4304830f0042168c079808b0e2200bc01b8bd706e62c641d4800f07562ebc42b81728043003404280148027000c0098097000200342e9803d0026060400180ed0c120c3c55083f10042026405d84a7058a2b92010c001001a00f400981810ba6005e56e89f480270034009801717f23394096800d007a000c597868d0b1e03b44178aff01d224ec47e88e5127a010c28880b101fa1f5c3f987bf1586018425e857902fd001600085d315ba2a846f98004802f00042e980cf0afa0c3c57c81c10c9237cc4e280af100a3282009c001001a174c56e803d000603b43048aa11be60014450801310c6261c4b4894b127203a419f8619056e2a9c0438037037e3a22009c00115420c3c2e9857d0c2619644078d5706be2eb40f540058ba6033c11c8bdb1542127c2be8053049212fc057834d00da101c00240038002005c1d2800d01da000c142868303e600245fc8ce5066e04b4284850d119a25844b1894d108e24040338bbf037e02b4058892b0f6a0adc1bb80d711d10026000800b050a03b4304813501160e7418782b700422bcc11d8349002618344a98853120e25843bd80fd0952349c00487eb0f3a02542628073033a0fcc027401381da215c00940218a121c441f54003802e00943048ce501ba009402280210006015c4314021802e0094022860919ca1414006806b020e2fe419b8021008e0d1c09683a501da027405f890f12b625a449c88150226036a04ec0c1130d008600085d5021e23340848020808f01ac012860917f20d1c672812d008a005c076804680d70094022806a80df00042be85d5041901160008609002e00342be82c1062616a46cd823917f20cdc0cf82e5017223742d2849f01ea041c0848c07069a38ac51989f6804b005c076802500de034c28484a919ca132c04e85dd0c1a0e74009c04500250276000800b001a0c3c01b850919ca34a411d84a9099603b409486230ef6061c3f580fd121e256c49c879d098a0adc693800907e605fc039819d009f013c22b406f804a005c076809d17f23394096806f068e011c06a886310a62f3441d40d5800203b400b800d061e009404e8ce517f204b403783a5068e011c06a890f12b6261c4b489390a22205406dc2b7037e02c43da837711ee035e021863d01fe326c32e814481ab03b400b8025013a33945fc812d00de0d1c02380bf018300cc4984047931a215c4c089630976040c49984050a2219940aa804701590276012801700de02746ec406f804a01ae00a800c809f063c06a40158002123c24a84b9088a2bac52e84e108860052018c001091e125425c844500d613e2012c001002e003418780ed05820c4c03780d1004a2fe46728337033e0b94062819d068e20bc0278031027a02fe09680be8063)) (q (ReplayFast.packedGroup 5 0x3c2ea82da801f00f4004800312f6002c14280a112c9002e001800b000201bc4a38df9003617544c8858502be19646068a468017000c4c8800312ca05840018009007a25ec00781ed022600dc0058b4c801f002401e80030c121874016897a800f03bc00384b506f90026002800313110016004857d0ba6001433988b71dee00bc606801b00260074002c003001e264400485d30afa00bc25a80051bf2102c0088b170cb2355c77b8ca1181a00ac00d819911960602008c003001e251c00480150031001600485d3005e12d40078021000200e412980f1004a14fc0c08881000a13cc00b8648801f002403485d3002200cc0178861001e060407c8008801f00f400485d3005e003c0678239002a020a004c00302c2000c01e89651a26002200cc01915fe00f2004c00312ae25ec4b280090596260a004c49509721614336848f0012110c01886de807b000c03a4039800215f42e9866d00f232041af85c6801f008c007400189220002005c00b02b500d60cf800080670b14000403194ba0002017cadd000100b6187800080570f1c000402991ba0002013cd3f00010096588800080470c4c00040218582000200fc1c30001006e0e08000802f030c000400f80020b04014800d011a19d420e853b04a62b1c25a80f6801b0004160807a8013123c1a184f902662162003c0011d4e0e52001c0090b1e001c1428003012203b402c800d00ee0adc007805d002e010403187d9003601c40558179052222240e983ef075a049419d886d028e092c32e84970c5e2c7200dc28500c612a402c805d001a01dc15b809101da1a0c0408b9d02de14f416980650daa010c059848300360bc455381d301be0394270824b0826125c213401b86fe1b8c32e8497085e3ba421387750ee5005e0008003000e0024006857d050a03b42ea830f15f2070423383f100c6303425484c90b9a03140e686e10155003e0018007001200342be80ed116e174c0e68a57015600fc07d8a7d16d50036005800100b2024417782c1092204d41de816b07ee010400686d501020194038842d00861d7c02e816502162b6412d8b1d030619740ec84990f8a1f24436809300f900260018007003601640048077056e0a14076801700e202ac0bc800f001201dc024805d01da01c40e682b7050a024404a815d022a15cc01181d5067a0cec2098d4b00c603f428c8c64802f0a1407680170d06045200dc003000e002403b82b7050a03b46538115002f0254007c4a900c500260058059026a012420c83bd0776020406c8062800f000c02d800700ba0024007807701d6005c02d800b01da028c66d807f03ca1fa40e587b50f3e) (q (ReplayFast.packedGroup 3 0x1c004800b000600144c880890022000448580130022008c0108495001a129405a8029004e03bc00f843d04720d34659812f026200d2009cad7128d0046001800902a2003e00380031305002e003803d000a000c6f640078012000c01e800b1216003c4a38291000e1c0c0b58b8f1269003e01e8121000f000c4c88007126a37e400789650706002401e882f014601fc0f7400f800e00540074007807a000c00389470232027c4b2400780460084007800d0052023c33f853b083a12d405a8dcd000e169c013400f801200f4001800f12f61a0c6108946801f000c01e8009132225ec30e896500be00ea005c00b0cfa) (ReplayFast.packedGroup 1 0x4800f007a2bd401e8001000614244b24001850a0024001800f000224d45e689908003000c005803d0002264402f89648003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476951 : (runProg 6 (evenMask 217) (s2476951,get4 s2476951 0) p2476951).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h28 h29 h52 h58 h64 h107 h108 h112 h115 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u93 := (R u29 Z1428 29)
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u106 := (R u112 (R u108 (R u107 Z2250 107) 108) 112)
  have u100 := (R u112 (R u108 (R u107 Z2254 107) 108) 112)
  have u124 := (R u112 (R u108 (R u107 Z2255 107) 108) 112)
  have u76 := (R u112 (R u108 (R u107 Z2256 107) 108) 112)
  have u48 := (R u112 Z2435 112)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u107 Z3039 107) 115) 121)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2476951 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3753,(R u1 Z5 1),(R u1 Z5 1)⟩,Z981,Z1707,Z2749⟩,⟨⟨(R u71 Z302 71),Z3954,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1163,(R u71 Z1993 71),(R u115 Z2845 115)⟩,⟨⟨(R (R (R Z553 u28 28) u44 44) u140 140),(R Z4037 u106 106),(R (R (R Z553 u28 28) u44 44) u140 140),(R (R (R Z553 u28 28) u44 44) u140 140)⟩,Z1354,Z2327,(R u121 Z3137 121)⟩,⟨⟨Z792,Z4158,Z792,Z792⟩,(R u29 Z1546 29),(R u121 Z2522 121),Z3352⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3896,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R (R Z1054 u69 69) u93 93),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2766⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3976,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1200,(R u112 Z2045 112),Z2888⟩,⟨⟨(R u6 Z642 6),(R Z4060 u124 124),(R u6 Z642 6),(R u6 Z642 6)⟩,(R u29 Z1430 29),Z2365,Z3194⟩,⟨Z849,(R Z1584 u93 93),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3422⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3914,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1089 70),Z1892,Z2787⟩,⟨⟨(R u65 Z411 65),(R Z3994 u106 106),(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1246 121),Z2126,(R u57 Z2921 57)⟩,⟨⟨Z682,Z4095,Z682,Z682⟩,(R u29 Z1486 29),(R u112 Z2416 112),Z3240⟩,⟨Z886,Z1622,(R u115 Z2633 115),Z3495⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3936,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1124 7),(R u70 Z1944 70),Z2814⟩,⟨⟨Z475,(R Z4016 u76 76),Z475,Z475⟩,Z1300,(R (R u107 Z2222 107) u123 123),(R u57 Z3000 57)⟩,⟨⟨(R u71 Z723 71),(R Z4118 u106 106),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1523,(R u112 (R u108 Z2472 108) 112),Z3299⟩,⟨(R u115 Z931 115),(R u65 Z1670 65),Z2706,Z3641⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3769,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z998,(R (R Z1741 u100 100) u106 106),Z2753⟩,⟨⟨(R u71 Z310 71),(R Z3958 u106 106),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1172,(R u71 Z2000 71),(R u115 Z2850 115)⟩,⟨⟨(R u29 Z599 29),Z4044,(R u29 Z599 29),(R u29 Z599 29)⟩,(R Z1370 u123 123),Z2335,(R Z3155 u93 93)⟩,⟨⟨(R u1 Z802 1),(R Z4162 u124 124),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1552,(R u121 (R u115 Z2529 115) 121),Z3376⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3900,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1060 6),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2771⟩,⟨⟨(R u1 Z373 1),(R Z3980 u76 76),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1212,(R u57 Z2070 57),Z2892⟩,⟨⟨(R u6 Z650 6),(R Z4065 u100 100),(R u6 Z650 6),(R u6 Z650 6)⟩,(R u29 Z1445 29),Z2382,(R Z3206 u122 122)⟩,⟨Z860,(R (R (R Z1609 u28 28) u64 64) u160 160),Z2586,Z3441⟩⟩,⟨⟨⟨Z164,(R Z3918 u106 106),Z164,Z164⟩,(R u70 Z1097 70),Z1905,Z2792⟩,⟨⟨Z425,Z4002,Z425,Z425⟩,(R u121 Z1258 121),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z2925 57)⟩,⟨⟨(R u7 Z694 7),Z4100,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u29 Z1491 29),(R u107 Z2421 107),Z3251⟩,⟨Z895,Z1627,(R (R u115 Z2642 115) u123 123),Z3505⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3940,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1130 7),(R u70 Z1951 70),(R Z2829 u51 51)⟩,⟨⟨(R Z496 u43 43),(R (R Z4021 u76 76) u106 106),(R Z496 u43 43),(R Z496 u43 43)⟩,(R Z1319 u122 122),Z2287,(R u57 Z3106 57)⟩,⟨⟨(R u71 Z730 71),(R Z4122 u106 106),(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1531 u93 93),(R u112 (R u108 Z2478 108) 112),(R u112 Z3306 112)⟩,⟨(R u115 Z942 115),(R u65 Z1679 65),Z2716,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3820,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1003,(R (R Z1745 u100 100) u106 106),Z2757⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3966,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1181,Z2005,Z2863⟩,⟨⟨Z613,Z4048,Z613,Z613⟩,(R Z1374 u123 123),Z2346,Z3178⟩,⟨⟨(R u1 Z811 1),(R Z4166 u124 124),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1567,Z2547,Z3384⟩⟩,⟨⟨⟨Z88,(R Z3904 u76 76),Z88,Z88⟩,(R u6 Z1069 6),Z1869,Z2779⟩,⟨⟨(R u1 Z383 1),Z3984,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 (R u29 Z1223 29) 57),(R u57 Z2083 57),Z2906⟩,⟨⟨(R u70 Z667 70),Z4072,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R u29 Z1452 29) u157 157),(R (R Z2407 u43 43) u48 48),(R Z3210 u122 122)⟩,⟨Z870,Z1614,(R Z2591 u122 122),Z3469⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3926,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1103 70),(R u6 Z1920 6),Z2797⟩,⟨⟨Z437,Z4008,Z437,Z437⟩,Z1277,(R u108 (R u107 Z2198 107) 108),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u7 Z701 7),(R Z4106 u100 100),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1496,(R u107 Z2427 107),(R Z3259 u123 123)⟩,⟨Z900,Z1637,(R (R u115 Z2646 115) u123 123),Z3522⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3944 u76 76),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1146 71),(R u7 Z1967 7),Z2836⟩,⟨⟨(R u107 Z519 107),(R Z4028 u76 76),(R u107 Z519 107),(R u107 Z519 107)⟩,(R (R Z1344 u28 28) u155 155),(R Z2301 u173 173),(R u57 Z3116 57)⟩,⟨⟨Z745,(R Z4137 u124 124),Z745,Z745⟩,(R u29 Z1537 29),(R u57 Z2493 57),Z3318⟩,⟨Z954,Z1693,(R Z2723 u181 181),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u29 Z1022 29),(R u115 Z1784 115),Z2761⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3972,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1193,Z2023,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z633,Z4054,Z633,Z633⟩,Z1412,(R u112 Z2357 112),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u65 Z830 65),Z1579,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3908,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1076 6),Z1880,Z2783⟩,⟨⟨(R u65 Z399 65),Z3990,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1231 57),(R u121 Z2107 121),Z2910⟩,⟨⟨(R u70 Z674 70),Z4076,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u29 Z1482 29),(R u112 Z2412 112),(R (R Z3233 u64 64) u191 191)⟩,⟨Z876,Z1618,(R u115 Z2624 115),Z3475⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3932,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1116 7),(R u6 Z1925 6),Z2806⟩,⟨⟨Z453,Z4012,Z453,Z453⟩,(R (R (R Z1293 u28 28) u58 58) u154 154),(R u108 (R u107 Z2205 107) 108),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z714 71),(R Z4111 u100 100),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1518,(R u112 Z2465 112),Z3292⟩,⟨(R Z924 u51 51),(R u1 Z1644 1),Z2686,Z3547⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3948,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1153 71),(R u7 Z1976 7),Z2840⟩,⟨⟨Z532,Z4032,Z532,Z532⟩,(R Z1348 u155 155),Z2323,(R u57 (R u29 Z3123 29) 57)⟩,⟨⟨(R u112 Z769 112),Z4149,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1541,(R u57 Z2506 57),Z3323⟩,⟨(R (R (R Z975 u28 28) u52 52) u148 148),Z1699,Z2730,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3754,(R u1 Z6 1),(R u1 Z6 1)⟩,Z986,Z1710,Z2750⟩,⟨⟨(R u71 Z303 71),(R Z3955 u100 100),(R u71 Z303 71),(R u71 Z303 71)⟩,Z1167,(R u71 Z1994 71),Z2846⟩,⟨⟨Z580,Z4039,Z580,Z580⟩,Z1356,Z2328,(R u121 Z3142 121)⟩,⟨⟨(R u1 Z795 1),(R Z4159 u124 124),(R u1 Z795 1),(R u1 Z795 1)⟩,(R u29 Z1547 29),(R u121 Z2523 121),Z3372⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3897,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R Z1055 u69 69) u93 93),(R (R Z1821 u44 44) u164 164),Z2767⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3977,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1204,(R u112 Z2051 112),Z2889⟩,⟨⟨(R u6 Z644 6),Z4061,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u29 Z1431 29),(R u112 Z2369 112),Z3199⟩,⟨Z854,(R Z1586 u93 93),Z2570,Z3424⟩⟩,⟨⟨⟨Z161,(R Z3915 u100 100),Z161,Z161⟩,(R u70 Z1091 70),Z1895,Z2788⟩,⟨⟨Z417,Z3997,Z417,Z417⟩,(R u121 Z1251 121),Z2135,(R u57 Z2922 57)⟩,⟨⟨Z686,Z4097,Z686,Z686⟩,(R u29 Z1487 29),(R u112 Z2418 112),Z3241⟩,⟨Z889,Z1623,(R u115 Z2636 115),Z3498⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3937,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1126 7),(R u70 Z1947 70),Z2815⟩,⟨⟨Z477,(R Z4017 u76 76),Z477,Z477⟩,Z1307,Z2276,(R u57 Z3003 57)⟩,⟨⟨(R u71 Z726 71),(R Z4119 u106 106),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1525,(R u112 (R u108 Z2473 108) 112),(R u112 Z3300 112)⟩,⟨(R u115 Z933 115),(R u65 Z1673 65),Z2707,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3810,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1000,(R Z1742 u100 100),Z2754⟩,⟨⟨(R u71 Z311 71),Z3961,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1174,(R u71 Z2002 71),Z2856⟩,⟨⟨(R Z602 u5 5),(R Z4045 u124 124),(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1371 u123 123),Z2336,Z3158⟩,⟨⟨(R u1 Z804 1),Z4163,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1553,(R u121 Z2531 121),Z3378⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3901,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1063 6),Z1852,Z2776⟩,⟨⟨(R u1 Z376 1),Z3981,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1213,(R u57 Z2072 57),Z2898⟩,⟨⟨(R u6 Z651 6),(R Z4066 u106 106),(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R u29 Z1449 29) u157 157),Z2396,(R Z3207 u122 122)⟩,⟨Z863,(R (R (R Z1610 u28 28) u64 64) u160 160),(R Z2588 u122 122),Z3443⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3921,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R u70 Z1099 70),(R u6 Z1912 6),Z2793⟩,⟨⟨Z431,Z4005,Z431,Z431⟩,(R Z1263 u93 93),(R (R Z2142 u58 58) u170 170),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z695 7),Z4101,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1492,Z2422,Z3252⟩,⟨Z896,Z1634,(R u115 Z2643 115),Z3517⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3941,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1132 u151 151),Z1952,(R Z2832 u51 51)⟩,⟨⟨(R Z500 u43 43),(R Z4023 u76 76),(R Z500 u43 43),(R Z500 u43 43)⟩,(R Z1320 u122 122),Z2289,(R u57 Z3110 57)⟩,⟨⟨(R u71 Z732 71),Z4133,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1534,(R u112 (R u108 Z2479 108) 112),(R u112 Z3310 112)⟩,⟨Z945,(R u65 Z1681 65),Z2719,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1004,Z1746,Z2758⟩,⟨⟨Z315,Z3969,Z315,Z315⟩,Z1184,Z2011,Z2869⟩,⟨⟨Z619,Z4050,Z619,Z619⟩,Z1402,Z2348,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R u65 Z821 65),Z4167,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1569,Z2548,Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3905,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1071 6),(R Z1874 u5 5),Z2780⟩,⟨⟨(R u1 Z386 1),Z3985,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 Z1225 57),(R u121 (R u107 Z2102 107) 121),Z2907⟩,⟨⟨(R u70 Z668 70),Z4073,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R u29 Z1453 29) u157 157),(R u112 (R u107 Z2409 107) 112),Z3211⟩,⟨Z871,Z1615,(R Z2592 u122 122),Z3470⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3929,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1105,(R u6 Z1921 6),Z2802⟩,⟨⟨Z440,(R Z4009 u124 124),Z440,Z440⟩,Z1286,(R u108 (R u107 Z2200 107) 108),(R u121 Z2939 121)⟩,⟨⟨(R u7 Z703 7),(R Z4108 u100 100),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1497,(R u112 (R u108 Z2462 108) 112),(R Z3260 u123 123)⟩,⟨Z903,Z1638,(R u115 Z2674 115),Z3524⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3945,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1148 71),(R u7 Z1968 7),(R u115 Z2837 115)⟩,⟨⟨(R Z521 u76 76),(R (R Z4029 u76 76) u124 124),(R Z521 u76 76),(R Z521 u76 76)⟩,(R (R Z1345 u28 28) u155 155),(R Z2302 u173 173),(R u57 Z3117 57)⟩,⟨⟨Z751,Z4138,Z751,Z751⟩,(R u29 Z1538 29),(R u57 Z2496 57),Z3319⟩,⟨Z957,Z1695,(R Z2724 u181 181),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1027 u5 5),(R u115 (R u107 Z1786 107) 115),Z2762⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3973 u124 124),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1194,(R Z2033 u48 48),(R (R Z2882 u52 52) u184 184)⟩,⟨⟨(R u6 Z635 6),Z4056,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1425 u76 76) u124 124),(R u112 Z2358 112),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z840,(R Z1581 u93 93),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3412⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3909,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1077 6),Z1886,Z2784⟩,⟨⟨(R u65 Z402 65),(R Z3991 u100 100),(R u65 Z402 65),(R u65 Z402 65)⟩,(R u57 Z1232 57),(R u121 Z2109 121),Z2911⟩,⟨⟨(R u70 Z676 70),(R Z4090 u100 100),(R u70 Z676 70),(R u70 Z676 70)⟩,(R u29 Z1483 29),(R u112 (R u107 Z2413 107) 112),(R (R Z3234 u64 64) u191 191)⟩,⟨Z880,Z1619,(R u115 Z2626 115),Z3488⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3933 u124 124),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1118 7),(R u70 Z1938 70),Z2808⟩,⟨⟨(R (R Z469 u76 76) u106 106),Z4013,(R (R Z469 u76 76) u106 106),(R (R Z469 u76 76) u106 106)⟩,(R (R Z1294 u58 58) u154 154),(R u107 Z2209 107),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z717 71),(R Z4112 u100 100),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1519,(R u112 (R u108 Z2466 108) 112),(R u112 Z3293 112)⟩,⟨Z925,(R u1 Z1647 1),(R (R Z2699 u100 100) u124 124),Z3548⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3949,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1155 71),(R u7 Z1977 7),Z2841⟩,⟨⟨(R (R (R Z550 u28 28) u44 44) u140 140),Z4033,(R (R (R Z550 u28 28) u44 44) u140 140),(R (R (R Z550 u28 28) u44 44) u140 140)⟩,Z1349,Z2324,(R u57 (R u29 Z3124 29) 57)⟩,⟨⟨(R u112 Z775 112),(R Z4150 u124 124),(R u112 Z775 112),(R u112 Z775 112)⟩,Z1543,(R Z2511 u51 51),Z3325⟩,⟨(R (R (R Z976 u28 28) u52 52) u148 148),Z1701,Z2732,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R u1 Z15 1),(R u1 Z15 1)⟩,Z988,Z1716,Z2751⟩,⟨⟨(R u71 Z308 71),(R Z3956 u100 100),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1168,(R u71 Z1997 71),Z2847⟩,⟨⟨(R u29 Z590 29),Z4041,(R u29 Z590 29),(R u29 Z590 29)⟩,Z1360,Z2329,(R u121 Z3143 121)⟩,⟨⟨(R u1 Z798 1),Z4160,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u29 Z1549 29),(R u121 (R u115 Z2525 115) 121),Z3373⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3898,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R Z1056 u69 69) u93 93),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2768⟩,⟨⟨Z368,Z3978,Z368,Z368⟩,Z1207,(R Z2060 u100 100),Z2890⟩,⟨⟨(R u6 Z647 6),Z4062,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u29 Z1436 29),(R u112 Z2371 112),Z3204⟩,⟨Z856,Z1587,Z2580,Z3425⟩⟩,⟨⟨⟨Z162,(R Z3916 u100 100),Z162,Z162⟩,(R u70 Z1093 70),(R Z1900 u69 69),Z2790⟩,⟨⟨Z421,Z3998,Z421,Z421⟩,(R u121 Z1252 121),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z688 7),Z4098,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u29 Z1488 29),(R u107 Z2419 107),Z3246⟩,⟨Z892,Z1624,(R u115 Z2639 115),Z3500⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3938,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1127 7),(R u70 Z1949 70),Z2820⟩,⟨⟨Z480,(R Z4019 u76 76),Z480,Z480⟩,(R Z1317 u122 122),Z2280,(R u57 Z3012 57)⟩,⟨⟨(R u71 Z727 71),(R (R Z4120 u106 106) u124 124),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1526,(R u112 (R u108 Z2474 108) 112),(R u112 Z3304 112)⟩,⟨(R u115 Z937 115),(R u65 Z1675 65),Z2712,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3816,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1001,(R (R Z1743 u100 100) u106 106),Z2755⟩,⟨⟨(R u71 Z312 71),Z3962,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1176,(R u71 Z2003 71),Z2859⟩,⟨⟨Z607,Z4046,Z607,Z607⟩,(R Z1372 u123 123),Z2337,Z3166⟩,⟨⟨(R u1 Z806 1),Z4164,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1565,(R u121 Z2532 121),Z3380⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3902,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1065 6),Z1860,Z2777⟩,⟨⟨(R u1 Z377 1),Z3982,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1216,(R u57 Z2074 57),Z2901⟩,⟨⟨(R u6 Z653 6),Z4068,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R u29 Z1450 29) u157 157),Z2398,Z3208⟩,⟨Z866,(R (R (R Z1612 u28 28) u64 64) u160 160),(R Z2589 u122 122),Z3445⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3922,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1100 70),(R u6 Z1914 6),Z2794⟩,⟨⟨Z433,Z4006,Z433,Z433⟩,Z1269,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z697 7),(R (R Z4102 u100 100) u106 106),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1493,Z2424,Z3253⟩,⟨Z898,Z1635,(R (R u115 Z2644 115) u123 123),Z3519⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3942,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1142 71),Z1958,(R u115 Z2833 115)⟩,⟨⟨(R u107 Z513 107),(R Z4025 u76 76),(R u107 Z513 107),(R u107 Z513 107)⟩,(R Z1321 u122 122),(R Z2297 u173 173),(R u57 Z3111 57)⟩,⟨⟨Z735,Z4135,Z735,Z735⟩,(R u29 Z1535 29),(R u112 Z2485 112),(R Z3312 u124 124)⟩,⟨Z951,(R u65 Z1684 65),(R Z2721 u181 181),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3824,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u29 Z1013 29),(R (R Z1772 u43 43) u51 51),Z2759⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3970,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1186,Z2014,Z2875⟩,⟨⟨(R (R Z627 u69 69) u93 93),(R Z4051 u100 100),(R (R Z627 u69 69) u93 93),(R (R Z627 u69 69) u93 93)⟩,Z1403,(R Z2351 u48 48),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z824 65),Z1570,Z2551,Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3906,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1073 6),(R Z1875 u5 5),Z2781⟩,⟨⟨(R Z391 u137 137),Z3986,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u57 Z1226 57),(R u121 (R u107 Z2104 107) 121),Z2908⟩,⟨⟨(R u70 Z670 70),(R Z4074 u124 124),(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R u29 Z1454 29) u157 157),(R u112 Z2410 112),Z3231⟩,⟨Z873,Z1616,(R Z2593 u122 122),Z3472⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3930,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1110,(R u6 Z1923 6),Z2803⟩,⟨⟨Z442,(R Z4010 u124 124),Z442,Z442⟩,(R (R (R Z1291 u28 28) u58 58) u154 154),(R u108 (R u107 Z2201 107) 108),(R u121 Z2940 121)⟩,⟨⟨(R u7 Z704 7),(R Z4109 u100 100),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1499,(R u112 Z2463 112),(R Z3262 u123 123)⟩,⟨Z909,Z1639,(R u115 Z2677 115),Z3545⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3946,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u71 Z1150 71),(R u7 Z1973 7),(R u115 Z2838 115)⟩,⟨⟨Z528,(R Z4030 u76 76),Z528,Z528⟩,(R (R Z1346 u28 28) u155 155),Z2307,(R u57 (R u29 Z3118 29) 57)⟩,⟨⟨(R Z761 u48 48),Z4139,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1539,(R u57 Z2497 57),Z3320⟩,⟨Z963,Z1696,(R Z2725 u181 181),Z3696⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3868,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1043,(R u115 (R u107 Z1789 107) 115),Z2764⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3974 u124 124),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1196,(R Z2035 u48 48),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u6 Z638 6),Z4058,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1426 u76 76) u124 124),(R u112 Z2359 112),Z3192⟩,⟨Z845,(R Z1582 u93 93),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3415⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3910,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1079 u150 150),Z1889,Z2785⟩,⟨⟨(R u65 Z405 65),(R Z3992 u100 100),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 (R u29 Z1234 29) 57),Z2122,(R u57 Z2919 57)⟩,⟨⟨(R u70 Z677 70),(R Z4091 u106 106),(R u70 Z677 70),(R u70 Z677 70)⟩,(R u29 Z1484 29),(R u112 (R u107 Z2414 107) 112),(R Z3237 u191 191)⟩,⟨Z882,Z1620,(R u115 Z2627 115),Z3489⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3934 u124 124),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1120 7),(R u70 Z1940 70),Z2809⟩,⟨⟨(R (R Z473 u76 76) u106 106),Z4014,(R (R Z473 u76 76) u106 106),(R (R Z473 u76 76) u106 106)⟩,(R (R (R Z1295 u28 28) u58 58) u154 154),(R u107 Z2211 107),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z720 71),(R Z4114 u106 106),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1520,(R u112 (R u108 Z2467 108) 112),Z3294⟩,⟨Z926,(R u1 Z1649 1),Z2700,Z3550⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3950,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1156 71),(R u7 Z1978 7),(R u115 Z2843 115)⟩,⟨⟨(R (R (R Z551 u28 28) u44 44) u140 140),Z4035,(R (R (R Z551 u28 28) u44 44) u140 140),(R (R (R Z551 u28 28) u44 44) u140 140)⟩,Z1350,Z2325,(R u121 Z3132 121)⟩,⟨⟨(R u112 Z781 112),Z4151,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1544,(R u121 (R u115 Z2516 115) 121),Z3328⟩,⟨(R (R (R Z977 u28 28) u52 52) u148 148),Z1704,Z2747,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3757,(R u1 Z16 1),(R u1 Z16 1)⟩,Z992,Z1725,Z2752⟩,⟨⟨(R u71 Z309 71),(R Z3957 u106 106),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1170,(R u71 Z1999 71),(R u115 Z2849 115)⟩,⟨⟨(R u29 Z596 29),Z4043,(R u29 Z596 29),(R u29 Z596 29)⟩,Z1365,Z2334,(R u121 Z3148 121)⟩,⟨⟨(R u1 Z800 1),Z4161,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u29 Z1550 29),(R u121 (R u115 Z2528 115) 121),Z3375⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3899,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1057,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2770⟩,⟨⟨(R u1 Z370 1),(R Z3979 u76 76),(R u1 Z370 1),(R u1 Z370 1)⟩,Z1210,Z2064,Z2891⟩,⟨⟨(R u6 Z648 6),Z4064,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u29 Z1439 29),(R Z2380 u106 106),(R Z3205 u122 122)⟩,⟨Z858,Z1601,Z2583,Z3427⟩⟩,⟨⟨⟨Z163,(R Z3917 u106 106),Z163,Z163⟩,(R u70 Z1095 70),(R Z1901 u69 69),Z2791⟩,⟨⟨Z424,Z4001,Z424,Z424⟩,(R u121 Z1257 121),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z691 7),(R Z4099 u124 124),(R u7 Z691 7),(R u7 Z691 7)⟩,(R u29 Z1490 29),(R u107 Z2420 107),Z3247⟩,⟨Z894,Z1626,(R (R u115 Z2641 115) u123 123),Z3501⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3939,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1129 7),(R u70 Z1950 70),Z2821⟩,⟨⟨Z486,(R (R Z4020 u76 76) u100 100),Z486,Z486⟩,(R Z1318 u122 122),Z2283,Z3105⟩,⟨⟨(R u71 Z729 71),(R Z4121 u106 106),(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1528 u93 93),(R u112 Z2476 112),Z3305⟩,⟨(R u115 Z939 115),(R u65 Z1676 65),Z2713,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3817,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1002,(R Z1744 u106 106),Z2756⟩,⟨⟨(R u71 Z313 71),Z3965,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1178,(R u71 Z2004 71),Z2862⟩,⟨⟨Z610,Z4047,Z610,Z610⟩,(R Z1373 u123 123),Z2339,Z3168⟩,⟨⟨(R u1 Z808 1),(R Z4165 u124 124),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1566,Z2541,Z3382⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3903 u76 76),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1067 6),Z1866,Z2778⟩,⟨⟨(R u1 Z379 1),Z3983,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1220 57),(R u57 Z2081 57),Z2904⟩,⟨⟨(R u70 Z664 70),Z4070,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R u29 Z1451 29) u157 157),(R (R Z2404 u43 43) u48 48),(R Z3209 u122 122)⟩,⟨Z868,(R (R (R Z1613 u28 28) u64 64) u160 160),Z2590,Z3446⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3925,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1102 70),(R u6 Z1918 6),Z2796⟩,⟨⟨Z434,Z4007,Z434,Z434⟩,Z1275,(R u108 (R u107 Z2197 107) 108),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z700 7),(R Z4104 u100 100),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1494,(R u107 Z2425 107),(R Z3258 u123 123)⟩,⟨Z899,Z1636,(R (R u115 Z2645 115) u123 123),Z3521⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3943 u76 76),(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1144 71),(R u7 Z1965 7),Z2835⟩,⟨⟨(R u107 Z516 107),(R Z4027 u76 76),(R u107 Z516 107),(R u107 Z516 107)⟩,Z1322,(R Z2299 u173 173),(R u57 (R u29 Z3112 29) 57)⟩,⟨⟨Z739,Z4136,Z739,Z739⟩,(R u29 Z1536 29),Z2488,Z3317⟩,⟨Z952,Z1687,(R Z2722 u181 181),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3825,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u29 Z1019 29),(R u107 Z1783 107),Z2760⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3971,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1187,Z2017,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R (R Z632 u69 69) u93 93),(R Z4052 u106 106),(R (R Z632 u69 69) u93 93),(R (R Z632 u69 69) u93 93)⟩,Z1406,(R Z2353 u48 48),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z826 65),Z1578,Z2560,Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3907,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1074 6),Z1879,Z2782⟩,⟨⟨(R u65 Z396 65),Z3989,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 (R u29 Z1229 29) 57),(R u121 (R u107 Z2106 107) 121),Z2909⟩,⟨⟨(R u70 Z673 70),Z4075,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1481,(R u112 Z2411 112),(R (R Z3232 u64 64) u191 191)⟩,⟨Z875,Z1617,(R u115 Z2623 115),Z3473⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3931,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1113 7),(R u6 Z1924 6),Z2804⟩,⟨⟨Z446,Z4011,Z446,Z446⟩,(R (R (R Z1292 u28 28) u58 58) u154 154),(R u108 (R u107 Z2203 107) 108),(R u121 Z2941 121)⟩,⟨⟨(R u7 Z706 7),(R (R Z4110 u100 100) u124 124),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1500,(R u112 Z2464 112),(R Z3263 u123 123)⟩,⟨(R Z921 u51 51),Z1640,(R u115 Z2680 115),Z3546⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3947,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1152 71),(R u7 Z1974 7),(R u115 Z2839 115)⟩,⟨⟨Z529,(R Z4031 u76 76),Z529,Z529⟩,(R (R Z1347 u28 28) u155 155),Z2313,(R u57 Z3122 57)⟩,⟨⟨(R Z763 u48 48),Z4148,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1540,(R u57 Z2505 57),Z3321⟩,⟨(R (R (R Z973 u28 28) u52 52) u148 148),Z1698,Z2729,Z3743⟩⟩⟩,⟨⟨⟨⟨Z35,Z3895,Z35,Z35⟩,(R (R Z1051 u69 69) u93 93),Z1812,Z2765⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3975,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1198,(R u112 Z2039 112),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u6 Z641 6),Z4059,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1427 u76 76) u124 124),Z2363,Z3193⟩,⟨Z847,(R Z1583 u93 93),(R (R Z2566 u58 58) u178 178),Z3417⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3913,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1086 70),Z1890,Z2786⟩,⟨⟨(R u65 Z408 65),(R Z3993 u106 106),(R u65 Z408 65),(R u65 Z408 65)⟩,(R u57 (R u29 Z1235 29) 57),Z2124,(R u57 Z2920 57)⟩,⟨⟨(R u70 Z679 70),Z4093,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u29 Z1485 29),(R u112 (R u107 Z2415 107) 112),Z3239⟩,⟨Z884,Z1621,(R u115 Z2630 115),Z3491⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3935,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1122 7),(R u70 Z1941 70),Z2810⟩,⟨⟨Z474,(R Z4015 u76 76),Z474,Z474⟩,Z1296,(R u107 Z2214 107),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u71 Z721 71),(R Z4116 u106 106),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1522,(R u112 Z2470 112),(R u112 Z3298 112)⟩,⟨(R u115 Z928 115),(R u1 Z1650 1),Z2704,Z3613⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3953,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1158,(R u71 Z1991 71),(R u115 Z2844 115)⟩,⟨⟨(R (R (R Z552 u28 28) u44 44) u140 140),(R Z4036 u100 100),(R (R (R Z552 u28 28) u44 44) u140 140),(R (R (R Z552 u28 28) u44 44) u140 140)⟩,Z1353,Z2326,(R u121 Z3136 121)⟩,⟨⟨(R Z786 u76 76),Z4152,(R Z786 u76 76),(R Z786 u76 76)⟩,(R u29 Z1545 29),(R u121 Z2519 121),Z3351⟩,⟨Z978,Z1705,Z2748,Z3752⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476951 ok2476951)
