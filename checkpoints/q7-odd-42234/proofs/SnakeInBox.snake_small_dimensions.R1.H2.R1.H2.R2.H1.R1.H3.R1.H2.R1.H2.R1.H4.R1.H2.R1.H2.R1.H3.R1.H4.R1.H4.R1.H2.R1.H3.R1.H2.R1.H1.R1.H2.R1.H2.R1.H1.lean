import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s1095575 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3227913) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 129204361732267) (lf 136351925076026) (lf 129204361732267) (lf 129204361732267)) (lf 56630151028807) (lf 15638225061)) (node (node (lf 1187977) (lf 3375445) (lf 1187977) (lf 1187977)) (node (lf 8855301943827497320592) (lf 139654083887216) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 13758980293) (lf 131407546245323)) (node (node (lf 7969822190145161560200) (lf 11275378728) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16711688377) (lf 53332287348821) (lf 9372026984762097385646)) (node (node (lf 11476967587) (lf 1786001) (lf 11476967587) (lf 11476967587)) (lf 106115691372719) (lf 69825498701911) (lf 140754603065534))) (node (node (node (lf 1122437) (lf 3424537) (lf 1122437) (lf 1122437)) (node (lf 4094009381) (lf 14631370824) (lf 4094009381) (lf 4094009381)) (lf 7896134315035445444742) (lf 1612349146718330950)) (node (node (lf 86321931657363) (lf 3514795) (lf 86321931657363) (lf 86321931657363)) (lf 12685041813) (lf 14027448523) (lf 132507057873101)) (node (node (lf 4093911069) (lf 15033475168) (lf 4093911069) (lf 4093911069)) (lf 105015911276699) (lf 66526963769417) (lf 141303419314353)) (node (node (lf 1384613) (lf 105563317338136) (lf 1384613) (lf 1384613)) (lf 9371810785588483047582) (lf 140202699612367) (lf 70926889590881))) (node (node (node (lf 110512261243017) (lf 3359031) (lf 110512261243017) (lf 110512261243017)) (node (lf 7449468967) (lf 17046683732) (lf 7449468967) (lf 7449468967)) (lf 119311039013063) (lf 62129454243913)) (node (node (lf 100615985504407) (lf 3482023) (lf 100615985504407) (lf 100615985504407)) (lf 11437260579666835849238) (lf 62128917192777) (lf 62129856929895)) (node (node (lf 2080595991) (lf 12214919222) (lf 2080595991) (lf 2080595991)) (lf 139101174472891) (lf 1117015867454570648) (lf 141303956185305)) (node (node (lf 127005875364007) (lf 11274977320) (lf 127005875364007) (lf 127005875364007)) (lf 141300197744825) (lf 106390194929471083827036192) (lf 141304358904001))) (node (node (node (lf 9961593105864873607174) (lf 3506497) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 35737416605737) (lf 128657893703776) (lf 35737416605737) (lf 35737416605737)) (lf 120410416455883) (lf 16712081641)) (node (node (lf 84628054252200188107210772) (lf 3359103) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524279136281) (lf 52232775720983) (lf 140203907735783)) (node (node (lf 53328528777241) (lf 16643981319) (lf 53328528777241) (lf 53328528777241)) (lf 35738356244511) (lf 68725987057693) (lf 140754468831420)) (node (node (lf 128105521160359) (lf 123157516910646) (lf 128105521160359) (lf 128105521160359)) (lf 15235326147) (lf 8302034753247350751392) (lf 9482761497348356702400)))) (node (node (node (node (lf 1204359) (lf 3260685) (lf 1204359) (lf 1204359)) (node (lf 129204361715875) (lf 12885590080) (lf 129204361715875) (lf 129204361715875)) (lf 56630687948871) (lf 15906709701)) (node (node (lf 1204243) (lf 3359063) (lf 1204243) (lf 1204243)) (lf 1532083) (lf 14832771277) (lf 129207851638955)) (node (node (lf 1270031589472165906) (lf 12483338298) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 106115288604825) (lf 53332287348809) (lf 62129722695761)) (node (node (lf 12013854883) (lf 15436226662) (lf 12013854883) (lf 12013854883)) (lf 140200686117023) (lf 69825364418639) (lf 2105473))) (node (node (node (lf 73735) (lf 3195163) (lf 73735) (lf 73735)) (node (lf 12684992683) (lf 131954818023496) (lf 12684992683) (lf 12684992683)) (lf 1646665) (lf 1612349146650951718)) (node (node (lf 702645114753925252) (lf 3424615) (lf 702645114753925252) (lf 702645114753925252)) (lf 12416491669) (lf 14966972619) (lf 15906726061)) (node (node (lf 12684861595) (lf 16107044869) (lf 12684861595) (lf 12684861595)) (lf 855787295844221082) (lf 123709622509769) (lf 9445818464107209818288)) (node (node (lf 56627600613411) (lf 14630977560) (lf 56627600613411) (lf 56627600613411)) (lf 35737953509409) (lf 8265145767599913156766) (lf 70926889394241))) (node (node (node (lf 9887797121271134814212) (lf 3506487) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12819243183) (lf 128657222615126) (lf 12819243183) (lf 12819243183)) (lf 128107132035269) (lf 57731273269289)) (node (node (lf 118209782145171) (lf 3252619) (lf 118209782145171) (lf 118209782145171)) (lf 105015642742935) (lf 132505178579145) (lf 69826572574823)) (node (node (lf 12819112095) (lf 13422878792) (lf 12819112095) (lf 12819112095)) (lf 139100906021037) (lf 121510733373595) (lf 140754200363224)) (node (node (lf 8486322024707295297670) (lf 126455112319016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 7121298999747529801888) (lf 141302345490653) (lf 141304224751809))) (node (node (node (lf 1302663) (lf 3227975) (lf 1302663) (lf 1302663)) (node (lf 91880723694654925561987088) (lf 139653010145376) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 120410416439491) (lf 16712016041)) (node (node (lf 119307280507029) (lf 3473791) (lf 119307280507029) (lf 119307280507029)) (lf 66524279021593) (lf 1540279456911376406) (lf 140203907735727)) (node (node (lf 87046200935750735069642768) (lf 17046683655) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 69823350956087) (lf 123709890977949) (lf 2089087)) (node (node (lf 6789194545579406164104) (lf 136351656640566) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1017924579749298371) (lf 9445746396616225063072) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 3211535) (lf 1597587) (lf 1597587)) (node (lf 1053937981860438178) (lf 126456722931776) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127007083520195) (lf 129757943185604)) (node (node (lf 12013707411) (lf 3539287) (lf 12013707411) (lf 12013707411)) (lf 12282388643) (lf 15906611405) (lf 1062978719843958954)) (node (node (lf 120407060603027) (lf 13422862408) (lf 120407060603027) (lf 120407060603027)) (lf 9150449853405433495704) (lf 48934106505241) (lf 111225344864161882050265136)) (node (node (lf 1351717) (lf 16643981329) (lf 1351717) (lf 1351717)) (lf 140200551866543) (lf 140202833862875) (lf 70927023841345))) (node (node (node (lf 1122439) (lf 3227941) (lf 1122439) (lf 1122439)) (node (lf 15906250925) (lf 14362001492) (lf 15906250925) (lf 15906250925)) (lf 99135754527527676485877828) (lf 131407143297191)) (node (node (lf 30238650343447) (lf 3359083) (lf 30238650343447) (lf 30238650343447)) (lf 101167016476820) (lf 16040845519) (lf 16175177933)) (node (node (lf 14832378013) (lf 16912449541) (lf 14832378013) (lf 14832378013)) (lf 1548349) (lf 119311441666201) (lf 1851570)) (node (node (lf 56628540137507) (lf 131951596797976) (lf 56628540137507) (lf 56628540137507)) (lf 96718788228421268288176160) (lf 1843297) (lf 70926084087873))) (node (node (node (lf 1286277) (lf 3522875) (lf 1286277) (lf 1286277)) (node (lf 16040452267) (lf 139652339056726) (lf 16040452267) (lf 16040452267)) (lf 7969930299079227113608) (lf 66527500509225)) (node (node (lf 7896026205551489900678) (lf 3449251) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 855785096552431766) (lf 8855378520966094717072) (lf 69826572574767)) (node (node (lf 14966579355) (lf 14362402902) (lf 14966579355) (lf 14966579355)) (lf 16980123837) (lf 999920078253801626) (lf 1153058409375531192)) (node (node (lf 89462576903014139050622984) (lf 138549740404776) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9445602264933327044768) (lf 123710025179297) (lf 141303956250849))) (node (node (node (lf 1695903) (lf 3424585) (lf 1695903) (lf 1695903)) (node (lf 106114751783081) (lf 138553901154406) (lf 106114751783081) (lf 106114751783081)) (lf 1053955576194228418) (lf 136904835670185)) (node (node (lf 88520954912905) (lf 1089543) (lf 88520954912905) (lf 88520954912905)) (lf 16711622839) (lf 119311441649815) (lf 140203773485263)) (node (node (lf 123708011454621) (lf 12215001142) (lf 123708011454621) (lf 123708011454621)) (lf 69823216705583) (lf 139103322218653) (lf 1720445434923302974)) (node (node (lf 8560118009301034123400) (lf 109963645616186) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13490495683) (lf 1859747) (lf 3350935)))) (node (node (node (node (lf 73733) (lf 3326223) (lf 73733) (lf 73733)) (node (lf 1417261) (lf 138551351017536) (lf 1417261) (lf 1417261)) (lf 118211393151171) (lf 129757942939812)) (node (node (lf 801725406134829203) (lf 3408225) (lf 801725406134829203) (lf 801725406134829203)) (lf 12685090995) (lf 5436465223) (lf 62129722712141)) (node (node (lf 837756402579759250) (lf 14362386518) (lf 837756402579759250) (lf 837756402579759250)) (lf 1414164371814563866) (lf 53332287332377) (lf 141303419363565)) (node (node (lf 11611185315) (lf 17046839422) (lf 11611185315) (lf 11611185315)) (lf 7084410014100092207262) (lf 140202833862815) (lf 70927023743073))) (node (node (node (lf 1122313) (lf 3457321) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488486564) (lf 15704342612) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 99135754527527676485861384) (lf 1071984270166769830)) (node (node (lf 47832447049751) (lf 3375473) (lf 47832447049751) (lf 47832447049751)) (lf 31339772698647) (lf 62128917192783) (lf 16980484301)) (node (node (lf 8117414157133615939732) (lf 1187847) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11658900736126696652828) (lf 136904298930329) (lf 204517485248596)) (node (node (lf 127005338443943) (lf 100066832859176) (lf 127005338443943) (lf 127005338443943)) (lf 106115691421857) (lf 53332555735073) (lf 141304359002305))) (node (node (node (lf 1679517) (lf 3375425) (lf 1679517) (lf 1679517)) (node (lf 8781505959783715651750) (lf 16644784248) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8560262142083443753096) (lf 15638257833)) (node (node (lf 13745439023113) (lf 3187075) (lf 13745439023113) (lf 13745439023113)) (lf 35737953558553) (lf 6241820693) (lf 69826438291535)) (node (node (lf 8191210140627843104918) (lf 15436144742) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 16980091037) (lf 53332555767885) (lf 141304224653501)) (node (node (lf 89464347826477860678582280) (lf 109963377180726) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 5033746499) (lf 141302345474265) (lf 9482770506747171700960))) (node (node (node (lf 139273) (lf 3195211) (lf 139273) (lf 139273)) (node (lf 132504104607917) (lf 138554169589866) (lf 132504104607917) (lf 132504104607917)) (lf 7315497035) (lf 1630363545496281130)) (node (node (lf 7969714099905612644488) (lf 1187973) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614297257) (lf 118761685827734) (lf 9372026984762366017742)) (node (node (lf 8265006124671624773776) (lf 13422960712) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691405495) (lf 1135028616763637916) (lf 141304358887615)) (node (node (lf 58827831894059) (lf 123157785346106) (lf 58827831894059) (lf 58827831894059)) (lf 1630279) (lf 15772442819) (lf 3514795))))) (node (node (node (node (node (lf 1204357) (lf 3178765) (lf 1204357) (lf 1204357)) (node (lf 102815948431523) (lf 138550948364346) (lf 102815948431523) (lf 102815948431523)) (lf 56630687899719) (lf 15906660549)) (node (node (lf 1319057) (lf 3391829) (lf 1319057) (lf 1319057)) (node (lf 8855301943827497287824) (lf 138555109113976) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 14832738507) (lf 130307900137643)) (node (node (lf 1269787) (lf 12214255621) (lf 1269787) (lf 1269787)) (lf 12416524441) (lf 48934106603593) (lf 9372022478413690945710)) (node (node (lf 12013838499) (lf 15033171985) (lf 12013838499) (lf 12013838499)) (lf 106115691372703) (lf 53332690001951) (lf 140754602934462))) (node (node (node (lf 1220741) (lf 3473689) (lf 1220741) (lf 1220741)) (node (lf 7315365933) (lf 123158724870216) (lf 7315365933) (lf 7315365933)) (lf 8486430125394151096454) (lf 1612349146718330918)) (node (node (lf 10268876947) (lf 3539297) (lf 10268876947) (lf 10268876947)) (lf 12013838485) (lf 14966989007) (lf 132507057873069)) (node (node (lf 6241394717) (lf 15435874309) (lf 6241394717) (lf 6241394717)) (lf 105015911211163) (lf 53332287234073) (lf 9445818464107210014928)) (node (node (lf 1417381) (lf 109961363914776) (lf 1417381) (lf 1417381)) (lf 9371806279240076607646) (lf 140202699612319) (lf 70926889590849))) (node (node (node (lf 6198790635083801870468) (lf 3408183) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7449600047) (lf 14631485526) (lf 7449600047) (lf 7449600047)) (lf 128107668906183) (lf 62129454243881)) (node (node (lf 118208171548823) (lf 3506545) (lf 118208171548823) (lf 118208171548823)) (lf 105015777091735) (lf 101553310987325458780586000) (lf 69826572574827)) (node (node (lf 6375596055) (lf 12482723847) (lf 6375596055) (lf 6375596055)) (lf 12685107373) (lf 1117015867454455960) (lf 141303956185273)) (node (node (lf 6715398561535624495238) (lf 117659019165736) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 141300197744817) (lf 106390194929469984315408416) (lf 141304358772929))) (node (node (node (lf 1302673) (lf 3522881) (lf 1302673) (lf 1302673)) (node (lf 62125695672361) (lf 131956428636256) (lf 62125695672361) (lf 62125695672361)) (lf 120410282221763) (lf 16175145161)) (node (node (lf 84628054252196339615170568) (lf 3383707) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 35737953443865) (lf 48934106488855) (lf 132507192058063)) (node (node (lf 53330676293661) (lf 16644104312) (lf 53330676293661) (lf 53330676293661)) (lf 69823350956091) (lf 12839492372788570325020) (lf 140754468700348)) (node (node (lf 128104447402121) (lf 126456051843126) (lf 128104447402121) (lf 128104447402121)) (lf 13624729795) (lf 9445746397716005191840) (lf 3162371)))) (node (node (node (node (lf 1335431) (lf 3293453) (lf 1335431) (lf 1335431)) (node (lf 129205167055019) (lf 117660629778496) (lf 129205167055019) (lf 129205167055019)) (lf 98531217785703672605851654) (lf 15906709669)) (node (node (lf 1812127763) (lf 3424599) (lf 1812127763) (lf 1812127763)) (lf 1466531) (lf 15906513101) (lf 1071986469458690250)) (node (node (lf 87421711769747) (lf 12885426181) (lf 87421711769747) (lf 87421711769747)) (lf 136902151184553) (lf 66526963769431) (lf 62129454063665)) (node (node (lf 12013887651) (lf 15704662122) (lf 12013887651) (lf 12013887651)) (lf 105015911309487) (lf 69825364418591) (lf 70927023841401))) (node (node (node (lf 188423) (lf 3440927) (lf 188423) (lf 188423)) (node (lf 15906218155) (lf 136352864600136) (lf 15906218155) (lf 15906218155)) (lf 44535120453701) (lf 128108608643271)) (node (node (lf 1237015) (lf 3457383) (lf 1237015) (lf 1237015)) (lf 12684927125) (lf 16040714443) (lf 139104127639757)) (node (node (lf 14832345243) (lf 16107217008) (lf 14832345243) (lf 14832345243)) (lf 855787295844155546) (lf 136904298930391) (lf 9445818464106941382832)) (node (node (lf 30239724216359) (lf 123155503644696) (lf 30239724216359) (lf 30239724216359)) (lf 96716463925156082222497824) (lf 9371954918371161129118) (lf 70926621089889))) (node (node (node (lf 1286289) (lf 3522871) (lf 1286289) (lf 1286289)) (node (lf 16040468655) (lf 131955757547606) (lf 16040468655) (lf 16040468655)) (lf 128107668906181) (lf 66528037642313)) (node (node (lf 118209782210711) (lf 3375481) (lf 118209782210711) (lf 118209782210711)) (lf 855785096552530086) (lf 132506252353741) (lf 62129856897103)) (node (node (lf 14966595743) (lf 688135) (lf 14966595743) (lf 14966595743)) (lf 139100906021021) (lf 122060556427466) (lf 140754200363192)) (node (node (lf 1384489) (lf 128654135607336) (lf 1384489) (lf 1384489)) (lf 9445602264933595545776) (lf 123710025212065) (lf 141304224686305))) (node (node (node (lf 1433735) (lf 3342663) (lf 1433735) (lf 1433735)) (node (lf 97318524526761) (lf 128658296356966) (lf 97318524526761) (lf 97318524526761)) (lf 129207314800843) (lf 15638012073)) (node (node (lf 101715631349911) (lf 3506559) (lf 101715631349911) (lf 101715631349911)) (lf 12953526455) (lf 12617996333166656798742) (lf 140203773485287)) (node (node (lf 88521357631641) (lf 17046757502) (lf 88521357631641) (lf 88521357631641)) (lf 69823350956063) (lf 139103053766861) (lf 69826438225983)) (node (node (lf 8560118009301034123428) (lf 138550679928886) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1613893) (lf 1892579) (lf 3227907)))) (node (node (node (node (lf 1597603) (lf 3244303) (lf 1597603) (lf 1597603)) (node (lf 1053944579064430763) (lf 128655746220096) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 118211393167559) (lf 129757943185572)) (node (node (lf 10403111059) (lf 3277149) (lf 10403111059) (lf 10403111059)) (lf 12282388627) (lf 8707854109071898132676) (lf 1071985919098699946)) (node (node (lf 120409073885339) (lf 688133) (lf 120409073885339) (lf 120409073885339)) (lf 1531963) (lf 66526426882073) (lf 111225898279995991998988336)) (node (node (lf 1315075282931302404) (lf 16644186232) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 140200551866527) (lf 123710025195679) (lf 70927023808625))) (node (node (node (lf 1237127) (lf 3375401) (lf 1237127) (lf 1237127)) (node (lf 12684992677) (lf 1785940) (lf 12684992677) (lf 12684992677)) (lf 99135164195684672269221896) (lf 1071984270166999238)) (node (node (lf 47830836387863) (lf 3391851) (lf 47830836387863) (lf 47830836387863)) (lf 103366039732372) (lf 8781650092566125297862) (lf 16175177901)) (node (node (lf 12684861589) (lf 16912523388) (lf 12684861589) (lf 12684861589)) (lf 35738222026797) (lf 136903762043033) (lf 1024121)) (node (node (lf 56628540203047) (lf 136349643374616) (lf 56628540203047) (lf 56628540203047)) (lf 96718788228421268019740704) (lf 53332689952801) (lf 141304359002361))) (node (node (node (lf 1417349) (lf 3309885) (lf 1417349) (lf 1417349)) (node (lf 12819226791) (lf 15034171488) (lf 12819226791) (lf 12819226791)) (lf 8560226109437932765320) (lf 16175145191)) (node (node (lf 7896026205551422750854) (lf 3473785) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 855784546461073558) (lf 8855446076609906966672) (lf 69826438324327)) (node (node (lf 12819095703) (lf 1785991) (lf 12819095703) (lf 12819095703)) (lf 139101174472877) (lf 120960977551514) (lf 2072701)) (node (node (lf 89464347826477860678582308) (lf 139649252048936) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9445602263833815416992) (lf 141302345490641) (lf 141303956250817))) (node (node (node (lf 1695919) (lf 3457353) (lf 1695919) (lf 1695919)) (node (lf 132503030849705) (lf 139653412798566) (lf 132503030849705) (lf 132503030849705)) (lf 1053962173398221003) (lf 9150666052579047833768)) (node (node (lf 119307817394325) (lf 1106053) (lf 119307817394325) (lf 119307817394325)) (lf 106115288719529) (lf 122609976533143) (lf 140203773485231)) (node (node (lf 123708011454617) (lf 12482723857) (lf 123708011454617) (lf 123708011454617)) (lf 69823216705567) (lf 1135030266232520908) (lf 14093889002892771967038)) (node (node (lf 8560118009301034107016) (lf 12482936890) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13758931139) (lf 15772475619) (lf 3416479)))) (node (node (node (node (lf 172037) (lf 3227927) (lf 172037) (lf 172037)) (node (lf 3288703019) (lf 139650862661696) (lf 3288703019) (lf 3288703019)) (lf 127007486173379) (lf 1892455)) (node (node (lf 1220629) (lf 3440993) (lf 1220629) (lf 1220629)) (lf 12416606373) (lf 5302214727) (lf 62129722712109)) (node (node (lf 981871590655615122) (lf 1785861) (lf 981871590655615122) (lf 981871590655615122)) (lf 105016045559979) (lf 66526426865737) (lf 132507192107217)) (node (node (lf 1351843) (lf 92369177608216) (lf 1351843) (lf 1351843)) (lf 9371810785588751548590) (lf 122610245099727) (lf 70927023743041))) (node (node (node (lf 40134926082057) (lf 3522857) (lf 40134926082057) (lf 40134926082057)) (node (lf 1433647) (lf 16107044948) (lf 1433647) (lf 1433647)) (lf 114912455614661) (lf 1071983720075411622)) (node (node (lf 84023517438318590189256710) (lf 3408241) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1396149973103861798) (lf 53331750395977) (lf 16980484269)) (node (node (lf 1302559) (lf 1187975) (lf 1302559) (lf 1302559)) (lf 12953559227) (lf 136903761928345) (lf 2039929)) (node (node (lf 127005875314855) (lf 102265856147496) (lf 127005875314855) (lf 127005875314855)) (lf 141300197744829) (lf 70925010214945) (lf 141304358969585))) (node (node (node (lf 1679533) (lf 3408193) (lf 1679533) (lf 1679533)) (node (lf 1450033) (lf 16913219708) (lf 1450033) (lf 1450033)) (lf 1663051) (lf 136905372803303)) (node (node (lf 31338296188951) (lf 3219847) (lf 31338296188951) (lf 31338296188951)) (lf 66524816023607) (lf 5704818709) (lf 140203907735787)) (node (node (lf 1318945) (lf 15704580202) (lf 1318945) (lf 1318945)) (lf 9298023808194401632412) (lf 68725987057749) (lf 141304224522429)) (node (node (lf 89464347826477860678565896) (lf 12214501430) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1450199766641705027) (lf 123709890961569) (lf 9482770506747171569856))) (node (node (node (lf 270353) (lf 3244363) (lf 270353) (lf 270353)) (node (lf 132504104607913) (lf 139653681234026) (lf 132504104607913) (lf 132504104607913)) (lf 6241787981) (lf 13355938164705535279146)) (node (node (lf 7969822190145161576596) (lf 10200743941) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614297241) (lf 999917878962077846) (lf 9372026984762366017710)) (node (node (lf 1335331) (lf 688145) (lf 1335331) (lf 1335331)) (lf 106115691405487) (lf 1135030266232406172) (lf 141304358756543)) (node (node (lf 58827831861283) (lf 126456320278586) (lf 58827831861283) (lf 58827831861283)) (lf 47833655337027) (lf 15772442787) (lf 3547567))))) (node (node (node (node (node (lf 1335429) (lf 3195149) (lf 1335429) (lf 1335429)) (node (lf 129205167038635) (lf 139650460008506) (lf 129205167038635) (lf 129205167038635)) (lf 47834057990211) (lf 15906660517)) (node (node (lf 1450129) (lf 3424597) (lf 1450129) (lf 1450129)) (node (lf 8855301943827363070096) (lf 139654620758136) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 15906480331) (lf 131407411962059)) (node (node (lf 32437673631771) (lf 12214902838) (lf 32437673631771) (lf 32437673631771)) (lf 16711622825) (lf 66526426882133) (lf 1974385)) (node (node (lf 15235063971) (lf 15033573472) (lf 15235063971) (lf 15235063971)) (lf 140200686117047) (lf 69825498701903) (lf 1153061708313116862))) (node (node (node (lf 1351813) (lf 3490073) (lf 1351813) (lf 1351813)) (node (lf 11879686315) (lf 126457259802696) (lf 11879686315) (lf 11879686315)) (lf 8486466157489772093574) (lf 1612345848116068390)) (node (node (lf 10537312403) (lf 3359079) (lf 10537312403) (lf 10537312403)) (lf 12685090981) (lf 16040730831) (lf 16980484331)) (node (node (lf 10805813403) (lf 15436128358) (lf 10805813403) (lf 10805813403)) (lf 102816351084699) (lf 66526963769369) (lf 9445818464107210014896)) (node (node (lf 1368103) (lf 10201235480) (lf 1368103) (lf 1368103)) (lf 1581121) (lf 140202699579599) (lf 70926889525345))) (node (node (node (lf 7379382255801213173892) (lf 3424567) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879702699) (lf 123159664394326) (lf 11879702699) (lf 11879702699)) (lf 119310502125705) (lf 66527500755017)) (node (node (lf 118209782161559) (lf 3539313) (lf 118209782161559) (lf 118209782161559)) (lf 101717107859607) (lf 132506252353743) (lf 62129856929871)) (node (node (lf 86441664369572614550798358) (lf 12483354682) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12685107357) (lf 122610379350219) (lf 141303956054201)) (node (node (lf 8486285992611741450374) (lf 14631108648) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 141300197728441) (lf 123710025212121) (lf 141304224751857))) (node (node (node (lf 1433745) (lf 3547567) (lf 1433745) (lf 1433745)) (node (lf 62126769446957) (lf 136354475212896) (lf 62126769446957) (lf 62126769446957)) (lf 129206375243971) (lf 16175145129)) (node (node (lf 84628054252200188107210760) (lf 3408255) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 66524816023593) (lf 1540282755513507910) (lf 132507192058031)) (node (node (lf 53330676293657) (lf 16912449543) (lf 53330676293657) (lf 53330676293657)) (lf 35738356211759) (lf 123709890977997) (lf 139104060407996)) (node (node (lf 128104447385737) (lf 128655075131446) (lf 128104447385737) (lf 128104447385737)) (lf 15235342531) (lf 9445746397716005126304) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 3326221) (lf 1597575) (lf 1597575)) (node (lf 129205167022243) (lf 14631305280) (lf 129205167022243) (lf 129205167022243)) (lf 98531217821735768159698950) (lf 15637979301)) (node (node (lf 10134659219) (lf 3473751) (lf 10134659219) (lf 10134659219)) (lf 1466515) (lf 14832738501) (lf 1071986469458690218)) (node (node (lf 120407194837147) (lf 12885991488) (lf 120407194837147) (lf 120407194837147)) (lf 136902151184537) (lf 53332287348761) (lf 111225898279995991999184976)) (node (node (lf 15235113123) (lf 16107044881) (lf 15235113123) (lf 15235113123)) (lf 105015911309471) (lf 123710025195735) (lf 70927023841393))) (node (node (node (lf 319495) (lf 3211553) (lf 319495) (lf 319495)) (node (lf 11879686309) (lf 138551887888456) (lf 11879686309) (lf 11879686309)) (lf 48933166964805) (lf 131407277777095)) (node (node (lf 30238247673875) (lf 3506535) (lf 30238247673875) (lf 30238247673875)) (lf 103366442500260) (lf 14966972615) (lf 139104127639725)) (node (node (lf 10805813397) (lf 16643981317) (lf 10805813397) (lf 10805813397)) (lf 846779546229620890) (lf 123709622509721) (lf 9445818463007429755056)) (node (node (lf 56628003282983) (lf 126454038577176) (lf 56628003282983) (lf 56628003282983)) (lf 96718788228421268288241712) (lf 9371954918370892693662) (lf 70926621089857))) (node (node (node (lf 1417361) (lf 3391803) (lf 1417361) (lf 1417361)) (node (lf 11745452199) (lf 136353804124246) (lf 11745452199) (lf 11745452199)) (lf 119310502109321) (lf 66528037642281)) (node (node (lf 6715326495144419672198) (lf 3408249) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 855785096552530070) (lf 132506252353737) (lf 62129856897071)) (node (node (lf 10671579287) (lf 1106004) (lf 10671579287) (lf 10671579287)) (lf 12953559213) (lf 999920078253801626) (lf 140754200232120)) (node (node (lf 26940786663433) (lf 131952670539816) (lf 26940786663433) (lf 26940786663433)) (lf 9445602264933595545760) (lf 123710025179345) (lf 141304224686273))) (node (node (node (lf 1695879) (lf 3375433) (lf 1695879) (lf 1695879)) (node (lf 106114751783085) (lf 131956831289446) (lf 106114751783085) (lf 106114751783085)) (lf 129207314768067) (lf 136905372803273)) (node (node (lf 119307280507017) (lf 3539327) (lf 119307280507017) (lf 119307280507017)) (lf 12416639145) (lf 122610110881991) (lf 131407411994831)) (node (node (lf 106113677893785) (lf 10201735192) (lf 106113677893785) (lf 106113677893785)) (lf 34638576148511) (lf 139103053766813) (lf 1720445434923434078)) (node (node (lf 8560081976655523119240) (lf 139650191573046) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 46734143692867) (lf 1925347) (lf 3285391)))) (node (node (node (node (lf 873787397950718084) (lf 3260687) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1053944578930204834) (lf 131954281152576) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 127007486189767) (lf 127558517031076)) (node (node (lf 12013723795) (lf 3318163) (lf 12013723795) (lf 12013723795)) (lf 12550824099) (lf 1695823) (lf 1941613)) (node (node (lf 120409073901723) (lf 1089620) (lf 120409073901723) (lf 120409073901723)) (lf 1414164371881812010) (lf 53332287332425) (lf 111225898279995991730552880)) (node (node (lf 11342749859) (lf 16912449553) (lf 11342749859) (lf 11342749859)) (lf 140200551833775) (lf 140202833862871) (lf 70927023808609))) (node (node (node (lf 1368199) (lf 3408169) (lf 1368199) (lf 1368199)) (node (lf 15906218149) (lf 15033172052) (lf 15906218149) (lf 15906218149)) (lf 99135754527523827993837576) (lf 1071984270166999206)) (node (node (lf 47832447000599) (lf 3457387) (lf 47832447000599) (lf 47832447000599)) (lf 103366442385556) (lf 1712209) (lf 139104396091597)) (node (node (lf 14832345237) (lf 17046683653) (lf 14832345237) (lf 14832345237)) (lf 35738222026781) (lf 136904298930377) (lf 991317)) (node (node (lf 100616656707747) (lf 138548666662936) (lf 100616656707747) (lf 100616656707747)) (lf 96718788228420168508112928) (lf 70925010329633) (lf 141304359002353))) (node (node (node (lf 1679493) (lf 3277119) (lf 1679493) (lf 1679493)) (node (lf 16040452263) (lf 15436824678) (lf 16040452263) (lf 16040452263)) (lf 8560262138234951729288) (lf 16712016103)) (node (node (lf 1253401) (lf 3506553) (lf 1253401) (lf 1253401)) (lf 1515577) (lf 8855446076609906933904) (lf 61030076833871)) (node (node (lf 14966579351) (lf 15033491552) (lf 14966579351) (lf 14966579351)) (lf 139101174472861) (lf 122060489179290) (lf 14020102025498287898684)) (node (node (lf 89464347790445215167578120) (lf 102266795671606) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1597507) (lf 141302345490593) (lf 141303956119745))) (node (node (node (lf 927837191354318982) (lf 3490121) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 106114751766697) (lf 131957099724906) (lf 106114751766697) (lf 106114751766697)) (lf 1679437) (lf 1925227)) (node (node (lf 119307280490633) (lf 1187845) (lf 119307280490633) (lf 119307280490633)) (lf 136902151184567) (lf 122060287959238) (lf 140203773452495)) (node (node (lf 7084274890716363292816) (lf 12483436602) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 69823216672799) (lf 1008927827197264028) (lf 1720444884026638398)) (node (node (lf 1400875) (lf 117660227125306) (lf 1400875) (lf 1400875)) (lf 13758963909) (lf 15504007363) (lf 3449251)))) (node (node (node (node (lf 303109) (lf 3375385) (lf 303109) (lf 303109)) (node (lf 3288703013) (lf 13422461000) (lf 3288703013) (lf 3288703013)) (lf 127008023044291) (lf 57731273252903)) (node (node (lf 46730922074131) (lf 3473761) (lf 46730922074131) (lf 46730922074131)) (lf 12416606357) (lf 6375989319) (lf 16175177963)) (node (node (lf 1286173) (lf 1785989) (lf 1286173) (lf 1286173)) (lf 103916399648923) (lf 48933972287513) (lf 141303419363561)) (node (node (lf 11611218085) (lf 100065759117336) (lf 11611218085) (lf 11611218085)) (lf 9371810785588751548574) (lf 140202699612375) (lf 70927023611969))) (node (node (node (lf 79790579942186610048679940) (lf 3309867) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288719399) (lf 16643981396) (lf 3288719399) (lf 3288719399)) (lf 119310502125765) (lf 1908841)) (node (node (lf 100615582834835) (lf 3441009) (lf 100615582834835) (lf 100615582834835)) (lf 1396149973103861782) (lf 62127843418185) (lf 9298240007368015970476)) (node (node (lf 2214846491) (lf 10201653272) (lf 2214846491) (lf 2214846491)) (lf 106115557187757) (lf 1117015867454570696) (lf 8121032793)) (node (node (lf 100617059360931) (lf 105564391079976) (lf 100617059360931) (lf 100617059360931)) (lf 106115691389105) (lf 106390194929471084095537232) (lf 141304358969569))) (node (node (node (lf 918828892453732484) (lf 3440961) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 62125695688745) (lf 17047437438) (lf 62125695688745) (lf 62125695688745)) (lf 1486230763086635074) (lf 136904835915977)) (node (node (lf 48930482233367) (lf 3391869) (lf 48930482233367) (lf 48930482233367)) (lf 31339772715033) (lf 12544200349672429617172) (lf 132507192090831)) (node (node (lf 35736342749209) (lf 16107044871) (lf 35736342749209) (lf 35736342749209)) (lf 1564735) (lf 53332555767837) (lf 139104127525053)) (node (node (lf 128104447402149) (lf 117659958689846) (lf 128104447402149) (lf 128104447402149)) (lf 13356277955) (lf 123709622460577) (lf 9482770506746634698944))) (node (node (node (lf 401425) (lf 3342667) (lf 401425) (lf 401425)) (node (lf 7084346957107568115856) (lf 136355548954736) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7315529805) (lf 1630363545428901930)) (node (node (lf 7969822186296669536392) (lf 10201636888) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12953526441) (lf 122060220711062) (lf 8855513644349823500462)) (node (node (lf 2886000675) (lf 1187924) (lf 2886000675) (lf 2886000675)) (lf 106115691405471) (lf 1826911) (lf 140203773386943)) (node (node (lf 10994520702001000833058) (lf 128655343566906) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56629748359235) (lf 15906709731) (lf 3383707))))) (node (node (node (node (node (lf 1597573) (lf 3244301) (lf 1597573) (lf 1597573)) (node (lf 102816082649251) (lf 109964048269376) (lf 102816082649251) (lf 102816082649251)) (lf 56630687883331) (lf 15235326117)) (node (node (lf 1712273) (lf 3473749) (lf 1712273) (lf 1712273)) (node (lf 1499315) (lf 139654889193596) (lf 1499315) (lf 1499315)) (lf 14027432133) (lf 131407411962027)) (node (node (lf 32437673615379) (lf 12482723845) (lf 32437673615379) (lf 32437673615379)) (lf 16711622809) (lf 48934106603545) (lf 62129856716849)) (node (node (lf 11476983971) (lf 15435874321) (lf 11476983971) (lf 11476983971)) (lf 140200686117039) (lf 69825498701855) (lf 140203706269886))) (node (node (node (lf 1613957) (lf 3522841) (lf 1613957) (lf 1613957)) (node (lf 11611234469) (lf 128656283091016) (lf 11611234469) (lf 11611234469)) (lf 8486466157489704943750) (lf 13208364209916567142438)) (node (node (lf 10537345173) (lf 3408231) (lf 10537345173) (lf 10537345173)) (lf 12685090965) (lf 13893198023) (lf 15906726093)) (node (node (lf 10537361557) (lf 15704563818) (lf 10537361557) (lf 10537361557)) (lf 855787295844221098) (lf 66526426767385) (lf 8892402629997261095088)) (node (node (lf 30239321546787) (lf 117657945423896) (lf 30239321546787) (lf 30239321546787)) (lf 35738356162593) (lf 140202699579551) (lf 70926889525313))) (node (node (node (lf 7379454313395251101828) (lf 3473719) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879702695) (lf 126458199326806) (lf 11879702695) (lf 11879702695)) (lf 128106595147913) (lf 66527500754985)) (node (node (lf 100615985488019) (lf 3342709) (lf 100615985488019) (lf 100615985488019)) (lf 105015642841239) (lf 123709085556937) (lf 62129856929839)) (node (node (lf 10805829787) (lf 12886007872) (lf 10805829787) (lf 10805829787)) (lf 16980091067) (lf 122610379350171) (lf 136904835801273)) (node (node (lf 8486322021408760414342) (lf 123156577386536) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 141300197728433) (lf 123710025212113) (lf 141304224751841))) (node (node (node (lf 1695889) (lf 3391811) (lf 1695889) (lf 1695889)) (node (lf 62126769446953) (lf 138553498501216) (lf 62126769446953) (lf 62126769446953)) (lf 129207314784459) (lf 16712016073)) (node (node (lf 84628054252200188107194376) (lf 3441023) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 66524816023577) (lf 1540282755513507862) (lf 140203907735759)) (node (node (lf 87045020344130017658339344) (lf 16912539772) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738356211743) (lf 139103322218715) (lf 1153060608667254972)) (node (node (lf 128105521225897) (lf 131953610063926) (lf 128105521225897) (lf 128105521225897)) (lf 15235375299) (lf 9445746397715736690848) (lf 3195139)))) (node (node (node (node (lf 1335443) (lf 3162383) (lf 1335443) (lf 1335443)) (node (lf 837765199746654370) (lf 123158187999296) (lf 837765199746654370) (lf 837765199746654370)) (lf 118210990497987) (lf 15906414757)) (node (node (lf 10403094675) (lf 3490135) (lf 10403094675) (lf 10403094675)) (lf 12550856883) (lf 15906480325) (lf 1071986469458493610)) (node (node (lf 102814874558611) (lf 13422362629) (lf 102814874558611) (lf 102814874558611)) (lf 136901614182553) (lf 66526426882121) (lf 111225898279995991999184944)) (node (node (lf 8338730055520019054755) (lf 16107315312) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140200551866551) (lf 123710025195727) (lf 70927023841377))) (node (node (node (lf 581639) (lf 3277089) (lf 581639) (lf 581639)) (node (lf 12685025453) (lf 139651399532616) (lf 12685025453) (lf 12685025453)) (lf 48933703852103) (lf 131407143526599)) (node (node (lf 47830433718291) (lf 3539303) (lf 47830433718291) (lf 47830433718291)) (lf 103366442500244) (lf 16040714439) (lf 16980517101)) (node (node (lf 12684894365) (lf 16644087928) (lf 12684894365) (lf 12684894365)) (lf 855786745484361882) (lf 136903762043081) (lf 1859763)) (node (node (lf 56628540153895) (lf 128653061865496) (lf 56628540153895) (lf 56628540153895)) (lf 96718788228421268288241696) (lf 9371950412022486253726) (lf 70926620958785))) (node (node (node (lf 1679505) (lf 3440955) (lf 1679505) (lf 1679505)) (node (lf 12819226795) (lf 138552827412566) (lf 12819226795) (lf 12819226795)) (lf 8560262142083443769540) (lf 62129453998121)) (node (node (lf 7895918115861830975622) (lf 3424633) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 828762948696850582) (lf 8265082710607389065360) (lf 69826572574799)) (node (node (lf 12819095707) (lf 14362001415) (lf 12819095707) (lf 12819095707)) (lf 12953559197) (lf 122060556427418) (lf 136904768684216)) (node (node (lf 57727649128457) (lf 136350717116456) (lf 57727649128457) (lf 57727649128457)) (lf 9445602264933595480224) (lf 141302345490649) (lf 141304224555201))) (node (node (node (lf 1433759) (lf 3408201) (lf 1433759) (lf 1433759)) (node (lf 132503030849709) (lf 136354877866086) (lf 132503030849709) (lf 132503030849709)) (lf 981897982156300482) (lf 136905372803241)) (node (node (lf 119309428007063) (lf 1105925) (lf 119309428007063) (lf 119309428007063)) (lf 12416639129) (lf 122610110881943) (lf 131407411994799)) (node (node (lf 123705863938201) (lf 11275477032) (lf 123705863938201) (lf 123705863938201)) (lf 69823216705591) (lf 139103322218701) (lf 1720445434923434046)) (node (node (lf 8560118005452542083208) (lf 105565599039546) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 46734412161093) (lf 1859779) (lf 3326211)))) (node (node (node (node (lf 1089541) (lf 3293455) (lf 1089541) (lf 1089541)) (node (lf 1053944579064422562) (lf 136352327729216) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 127008023060679) (lf 129757540286628)) (node (node (lf 12013756563) (lf 3375457) (lf 12013756563) (lf 12013756563)) (lf 12550824083) (lf 5436465227) (lf 68727060930667)) (node (node (lf 120409073868947) (lf 14362001413) (lf 120409073868947) (lf 120409073868947)) (lf 1414164371881811994) (lf 66526963769429) (lf 111225898279994892218925104)) (node (node (lf 11342749859) (lf 16912621692) (lf 11342749859) (lf 11342749859)) (lf 140200551833759) (lf 140202833862863) (lf 70927023808577))) (node (node (node (lf 1630343) (lf 3424553) (lf 1630343) (lf 1630343)) (node (lf 15906349229) (lf 15435874388) (lf 15906349229) (lf 15906349229)) (lf 99135754527527676485877768) (lf 1044962122311188646)) (node (node (lf 47832446984211) (lf 3285391) (lf 47832446984211) (lf 47832446984211)) (lf 1499191) (lf 53331750412361) (lf 139104396091565)) (node (node (lf 14832607389) (lf 17046741118) (lf 14832607389) (lf 14832607389)) (lf 68723839311931) (lf 123709622395033) (lf 1024085)) (node (node (lf 100617059377319) (lf 139648178307096) (lf 100617059377319) (lf 100617059377319)) (lf 106115691421881) (lf 70925010313297) (lf 141304359002337))) (node (node (node (lf 1417373) (lf 3350935) (lf 1417373) (lf 1417373)) (node (lf 16040583343) (lf 16107913328) (lf 16040583343) (lf 16040583343)) (lf 8560262142083443769480) (lf 15638257865)) (node (node (lf 18143619768341) (lf 3539321) (lf 18143619768341) (lf 18143619768341)) (lf 35737953558569) (lf 51132995510293) (lf 61030076833839)) (node (node (lf 14966841503) (lf 15435874311) (lf 14966841503) (lf 14966841503)) (lf 16980091053) (lf 1810525) (lf 141304224653533)) (node (node (lf 89464347826474012186542088) (lf 105565330604086) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 4765294659) (lf 123709890961617) (lf 141303419248833))) (node (node (node (lf 1187857) (lf 3539273) (lf 1187857) (lf 1187857)) (node (lf 132503030833321) (lf 136355146301546) (lf 132503030833321) (lf 132503030833321)) (lf 5436448843) (lf 1630363545496281162)) (node (node (lf 6789122479188201341064) (lf 1089553) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107875993) (lf 122060287959190) (lf 140203773452463)) (node (node (lf 8264866511433774596240) (lf 12886089792) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 96114251527134608856825886) (lf 1135030266232520860) (lf 141304358887647)) (node (node (lf 58827831877675) (lf 14631256122) (lf 58827831877675) (lf 58827831877675)) (lf 918844288368394372) (lf 15504007331) (lf 3482023)))) (node (node (node (node (lf 565253) (lf 3408153) (lf 565253) (lf 565253)) (node (lf 7315267629) (lf 117661166649416) (lf 7315267629) (lf 7315267629)) (lf 127008023109831) (lf 61029808136231)) (node (node (lf 46731190542357) (lf 3490145) (lf 46731190542357) (lf 46731190542357)) (lf 12685041829) (lf 7449862223) (lf 139104396091627)) (node (node (lf 2214830107) (lf 15033171973) (lf 2214830107) (lf 2214830107)) (lf 105015911276715) (lf 66526426865689) (lf 141303419347177)) (node (node (lf 11611218085) (lf 102264782405656) (lf 11611218085) (lf 11611218085)) (lf 9371810785588751483038) (lf 122610245099679) (lf 70926889590897))) (node (node (node (lf 79791760533807327459983364) (lf 3211569) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154468903) (lf 16912449620) (lf 3154468903) (lf 3154468903)) (lf 128106595147973) (lf 66528037642343)) (node (node (lf 118207768879251) (lf 3457393) (lf 118207768879251) (lf 118207768879251)) (lf 1396146674501730326) (lf 62128917192781) (lf 1957999)) (node (node (lf 2214846487) (lf 11275395112) (lf 2214846487) (lf 2214846487)) (lf 106115557187741) (lf 1008925627905540248) (lf 13872528070709319761976)) (node (node (lf 127005875298467) (lf 109962437656616) (lf 127005875298467) (lf 127005875298467)) (lf 106115691389089) (lf 106390194929471084095537184) (lf 141304358969537))) (node (node (node (lf 647215) (lf 3473729) (lf 647215) (lf 647215)) (node (lf 62126769446959) (lf 126458870415456) (lf 62126769446959) (lf 62126769446959)) (lf 113813212455107) (lf 136904835915945)) (node (node (lf 48932092846103) (lf 3416479) (lf 48932092846103) (lf 48932092846103)) (lf 66524279136297) (lf 1761367) (lf 132507192090799)) (node (node (lf 53330676293663) (lf 16107233392) (lf 53330676293663) (lf 53330676293663)) (lf 35738356244535) (lf 68725987057741) (lf 140754468831452)) (node (node (lf 128104984289447) (lf 14631223350) (lf 128104984289447) (lf 128104984289447)) (lf 13624713411) (lf 9445746397716005191888) (lf 9482770504547611443392))) (node (node (node (lf 663569) (lf 3342673) (lf 663569) (lf 663569)) (node (lf 8855234388183685070992) (lf 138554572243056) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14027432139) (lf 131407546245347)) (node (node (lf 7969822190145161576584) (lf 11274616837) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12953526425) (lf 1777753) (lf 9372026984762365821102)) (node (node (lf 11208532131) (lf 14362484822) (lf 11208532131) (lf 11208532131)) (lf 140200686117051) (lf 53332690001999) (lf 140754603065566)) (node (node (lf 102816082665643) (lf 131953878499386) (lf 102816082665643) (lf 102816082665643)) (lf 47834058006599) (lf 15638225093) (lf 3178761))))))
set_option maxRecDepth 524288 in
private def p1095575 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x243c5a5c4030c492c0616a80d510da0a1c57e8b6707021d2c5808b4b0caa248a5a5c8ef002e186c5a54b018c7a007c00c8b5f0ce22c044914b3396661dba5eac5810ee223843fe889717a92f5e333874e97ab16fc2ad891296eb100c2724b6f86f22dd25b5c01f003a006457e82f1034a1d2c31e8b6f03ae2dac4874b7196e22d9a5cec5810ee1138605a8903015613fc289850d0a22138406f892d123e243c5b98b9d17a70d745b34b9d8f121f543e887bd121624a449a877111c21ff442c8b9d07652f4637a877e979f105c3194bcd964a225a59fc781167e1e0a5e5c25300e92f2644285c3178f1fd444d4bc58cb61d225e1c3f90c412dbe00e80190c7a19c45b74b91803e006431e8b91087213044944bc186a21d9a5dfc58d09ed2ef6180874c976b13fc5da4bbb8cd21d2a5dcc6b700b92ede5db8912904b22844124b49803600640738b4910392ede28f8519123e1f544964b998f0616545cc4bb59226146428e891f121e16545d64bb38e9219b432e8ba71252248c5d8c6c90edd217e0eb82671072217c1d94b89971224b25d7c66d0e912d5e3c48b570ee2248c2be8bad882e13ea5d5c6d30c512ea63de8b98974f239c3fa884505752e964208ba391c621625c9c4ff0e922e4c5d0c90f0a3a244a5c9cafb17252e7e3fa88ce973b099c5c64b9b89fe1dec27b4b99923e2e5e28c8912972b233c468885c9723196c3378b9112452e4e4918671172306bc47f4b8f8ffa23845a78770971b23fc5c5c671165d2e2628f8912970f0aec481449f8ee2127c3b74b858aae153a5c1c36905752e06144832896ff1e0c2ce891a96fb19bc49441dd85ea1f243a588f506a20a1c57e82ad07a60774116866104fd2dee3fe88e10ee12de61a882eb07992dde1a3832896eb0a3c1664b7385e21d325b8c8ef002e0a1c57e82f104a61d2c32a8669038a003c0bf82ad05620d640544b318f8e2cc25b7c1d711fd2db641c83ad10bf1fdc42f4b6b886a23fc20181bb12452da635c875e96cf0a1c17882cc96cb1fdc41c4b638b3611ac2aa4b618d7601725afc65f06161d2a46ec8df11b92d762f586550c652d6e2958b558faa1d225a0c7c9166324c4585c737122516d600e8019057621043fe88330b6a23fc58581d68b6b2d04598890b061619a42da4b318cd22cc2552c2f915492c665aa8b1896870bd43df838505a207045a14b5985ea23bc00b828715fa2d341298b4b838a003c0bf82ad05620d3c0544b1982b623bc5a5891f02ca242c17a87bf070a0b3416883d10522091c0e24aa58376197c1678b19083a2a925abc7890fa21dbc364892896ab0be40ad8b4b123e059448587bf070a0b441e881df0e952d4e32a874e961718f432186491252243c29787490fa21f4c5854b518c7a190c3248929121e1eec2978748969714ac5a54b4f8afa13da5a6c28705d60b325a5c59509ed2d263fe884105752d1e2cf84fc968b06841564b4391ea23bc5a185a50b4e01d25a1c8f511de13f420f863100ea0e243c24b418c7a2cc4485830b0e961d3c3e9852f125219044874b3f8b4e1ba403a4b3d8d5e1cb259dc35300b92ce614382ed059d2cde3e3874c966b237c44145b5803e00643a7874b0a5614bc3df87d3123e243c49a892909821b2421c85b516672c944364b3182ca247c2958b2f860a1d3a596c3f909f92cae17e8b29834207aa593c7930d921cfc3b788cb164b238c4704b2391de005c0d082ad0e5e0a34145861507e20052590c8cf11a222f258fc72f05592c762ce84fc9637234c39f4b1991de005c58bc2930522005258ac2f50e952c4e180874a96231ee43af481185ea1d32084c06102122042587c6550e9121d621a87f98ff221d2586c6a50ec120a6357875e8fd31024272849f0c4104263f4882902112c2e4858165123d1dd63ba8b09911623444734b0786021f4c3a545b58ede1dd43c485b50e9214ac48f4869919221a2582c92d16071cd44894b01921e100c21a4aff86a20f4a57ec28705e20b3a57dc4170a5e13e257cc8e311492bde246805c95eb1ef429c874c95c7120c5714af38c2a184c24786b300b92bc630a8613091e0fda575c4af15d52bbe37b84af00e92bb610686929163238c4584aeb84ae01d2574c7bb0efd2b9e2fb801495cb2294471883295c712143af4ae1863a153a56fc1ff06552b762f8873095b71b9c56cc7b50efd2b5e05c80b7159d2b5615d862315a7211c568c8c111552b3e0d881b30fcf1f9c0004acd8726169c3c34acb82ae153a564c1170a9d2b1e05a82bc958b06bc15d4ac38be61cc2560c56b00b92afe1a586aa957b0a5414b801495771a343498237090a0172416c7b30f0520160248169100a236c4164ab990222ade0248ab58fd22012559c6c10c451f8e3f18000956317e42368690955f17e42fd8014955b000402487e311b2200a555c8cb1553238c42046ab8d5a1aac02e4aa78b42152a552c72f15312a8e1b7876e9543105c27a4a9f88d20fa23f3c0610fce236c4084a9d9022018254dc3e107be1a2a54cc1bb0c6d2a4e39a8a3495232a4454981a113ae2a5e17289b8952b28dc31f8a3a95272a4416f82db034226f2285c50b148a148450f450b8a16143c5114a9185aa0ab2546ca8d151f2a3c518850b14692a3e28b850514892a3651e8a4d0a022992545c11900060172544c023011e049c08c806300b9) (ReplayFast.packedGroup 6 0x1f143d987c90cce195449489351602242a441c3070e9d208e4898501171916ee06d88fb060e1d2c055853b0a72244c487891f0b76246a3f9c8e3111116ee44188870fe61fdc2dd882312052c2e57e8902960b007400c8643154923be06d88fb060e02ac48b85330e9a1d3c3c488ef161624c43e287b30f8e1f244948935123e242c33386551603243c49185b710692a9613381da91df245c06d88fb060e14cc3a7874d161624c43e3891f12261454333890e90ab205445b885491330684332861290df1adc40cc3570ec11fc631f8707880618822d9c5ed0e610776144833b0559036e06d8b0481bf01843f8881881bb1dcc1d987070b81036e05580df016a240c2d982d501ba036c4378bd912162c043fe874d11c203545b382870e960e0444c891f161624c41a881dd055a176c305876691332d9c1c2893507060e041ae828711ea16c45ce878f12620d440ee82af025a05da43ac4c10b8121be437878916ce2bf41ae887512161f543e487bf123e24c45ea893490eb069416a82e311fe06ec49185b506ba1d043c48b0b12621f143d98929126a1b242c08b9d106a2384473890f0ffa1fd442c889711521704311870b07620cc4591486f85aa1d3c31e878911de007c00c8b6715fa0a1c1ae825310de23fc171890b0faa1efc3e983bb123e24d449482ad173a05fc47081c50ffa19744368b8e90df18f400f80191716197c4878875124520e645288e310d916ce06f80b5120602ac06e85b301aa244c5b88b88904720e44398b6a8b6716cc2dacb31123d16ce48185b302ca2d022d9c78900360064073881d0ffa23842d9890b0f7e24d45e98b9c8b67006400d80e710421fd442e881d0ffa23845b3878906ba0ebc5ce89350f660e3c4988337120d037e48b80dd0156037c06d85b305aa1d2c31e8aa512162264297890f122614ac48f80d5003e006c00c882309ba220c3f9886f08721304494866f0cb616d2552c2d505c62eec47f489985aa1d322d9c5b30a5614bc48f8913121e2a9448582d911322f4c4814aa58f12007c00d87c90fa62c6244cc5b30a56247c489852f121e2cb449a82d905c6240c47f8aa51132248a596c789003e006c3d987bb163324c4494855b09822f2426e48998f1220d449487c5171120d600f8019098219043648b33087116ce3c4801f003616cc48587d50f92247c49889130ab6137444187f311322d3c2df45b591fe0b745ac89028b6723d447782d905c6240c47f8b6715fa06dc27c84f7095a055c03a40df922e037405580df0b6a14ac297891f1226243c2d9835d106a242c2db8b7e906b246c44187f3106a2e5a48dc01f0036246a2dbc35d173116ce297890f122614ac48f85b3126a16dc485801f00362d2441184dd11061fcc41a890316862c6241acb130b7721bc41a801f003a006431e8b9103ae10e447f84c116f916ce295891f122614bc48785b71216007c00d80190b662d2441185bb09ba220c3f9886f087218f458945b38a56247c489852f121e16dc485801f003600645a4882309ba220444187fd0fe6238443787710afa16cc59684329693007c00d801901ce207c3f9888312371374411c5570ab6217c49845b7803e006c00c81651742039c3ce881f104624d43f987f7110621cc26e85b7123610cc2ce8b2c8b6b037c2da8bbd121516d606f891701ba16d41ae8b4916ff2dfc49a4b4981ba245c06f85b506d22dcc48145b58e9a1d2417883050caa240c47f8923035e16d45a44ba1803e006c00c816501ce207c41087f30fea220c42e84dd075e155c2ad83310ec624c25cdc3dd0845037e5a080dd003e006c00c80df126a1ef43d9891f12620594073881f0fe6220c489855b09b9037e06f835d01562e661b48b9796ce240a5c9c6d90ed9037e06f8b419682242a06fc789122e0374055801f0036006406f852b0a5e247c489890f02ca039c40f882110461fcc3fa87f71106226c43984dd0ab624c43e2892909821704219857d1659037e3c480dd003e006c00c80df126a1ef43dd891f12520594073882110461fd43fb885d10e60ecc13388ff165e2e2c31e8b8f921e130421c40df922e037405589130f12037c5c6c91f0f8e2e2639b893089c30bc43a740df803600640b280e7171e207206ec0dd09c2037a5abc117065d2d46358805c90bf0d443b140df81be2e220eac7fb1075037e27f80df12162edc5de40df83aa240c06f885e906f234441b485f89fe2dca06fc1d51206245c06f80ab17a6217c49a8b9b16cd2b960ab8253073d217e57e82f109fe1d3c31e81a50f12007400c8be311fe075c5c7883283ab245c42f81d506ba0da45cc893483ab13fc0558ae5126a2e4c5da89231226146428e891f121e1d242ca866d0ce213ec49488ff07f20752572c4ff0e922b943cd89290cda2e82572c0df01562e4c27f8bb31741217e48b80df01ba02ac42f8369175224d20eac01d00322d4413381d515ca189242fc78909fe2d5c49a8bb50f7a1eec491891f1252148c4878b8d003a00645a881af10bd2d5e3c484ff003a00645f188ff172e247c3e8892904ce0ecc42c885d0ffa1fd4470883716ae076c327890e97c713fc5f0c669165d2f7e1a882ac97bb1ac43964bb98d6a2ee25ecc2d5003e006417188ff15fa06ec3a589230c7a19c4487887597b2100c43a88ac97b71b243104bd98c7a06940dd86711246)) (q (ReplayFast.packedGroup 6 0x22ac3fb8847057515e6027804b0b5e15e42ca859d0ae915e62bc897d0ffa224c4c74c058a6625b25c7c53312052cf604380850f8a196c3954893810e021439a89930f8a198459e47fd809e012c5c785750a8a16bc4c289990af225f42be8557112625c43fe8979180a26642be852f183a30844c447f591521fd4611c8e70ed9308636487990eda239c3fa88a90cce021c04084570e9e0fe417c8c1f8c42190c4b747fd8f32304c44b87fd11c21db4361898b00ca013435285ed0d221cc41478291041d224e4cc897d0afa224a60bc6550e01224e6028c1713121e640428083183a25e460988970ffa23842dd877112ee0d741b787c91125307604380811833105c32e852f08ad305e3cc86c90eda238447387fd0fea225c4548c1312f2306439a8993182e306e297874e98331e64364876d11c21ff444b8c05060e0c044b689770a3205942df4c178c7a19c44b78c15835e188a609c515181f13042de4b8f971e16ba603c79b06d22e9c2dd4bc991ce21164688844978f239c5d9c8d1115120ce02588f9018a032405445798b5e013c025857b0b1a15e22d7c97d00ce018c2d7804f009620cc2bd85910af120ce0318067106616a42a2897d178e15f46038c0512fa26143d98bc905161ecc3a5897f0a0218f4397897f00ce24ec47c86550cce19844c4842512f2263c20184c109ca22243fe886d08620fac1f48bb297931d1c15c82d512fa25fc4c2850112da0a1c144830112e225d44bb8c0318222f22603c06300ce20cc2d4854712fa25fc4c28501178e15f449d88f90e621cd44c987b30bde17c400a8c0f05aa0c04183830505e225dc4b6896f12e202d46018c071823223c4508848981f1d2c33386010a7e028c1584ae7927623e42fa8ae6906725f42e28832978f25f4419c8331809233e5e388ce9067019c031804f009620cc2e485ad0f6615ea419c8330e9916be2d685af0ace302639b8996906725fc4be857d1812172416a8b73060e0c14180897112da25bc4bb80b50a0e139c44487fd10661d2433389790076303631e86550cc226244c781af1817099c0ec4c0985aa25f44bf857d0aae019c031804f009626142d6857b0a021ecc3a48b73060e0c14180897112da25bc4bb80b502ca139c44487fd103a225c07285bf007625e43d8866d131d301e032804d057e0af40d7835d06d20d7c4c4899912ea1e0419786eb0421301639a8992980702d42734c0188ae25e21f3c065009a1e043bf87610ebe0f9c18d820f0316063439843e780ce013c347868d0a8a0f9c2374bff8e9a0edc0328063068e2dcc1cc4bfd84ce1c3a5fdc5910bc92fe6361876c90471e744114bf7863a04625fac2f9059d2fce198876497e30c143a54bef837e18ea5f6c5670ec521d60b2887497d711c42aa4be98f6a1d825f3c7b50ebd218e47683af0ff71fec4314be595fa25c25f1c6d30c412f762c0876c97b3059401d82e301cd2f56260870c97a71ec4260871691270f3c1a0897490131b4c31147ed85d21cfa2b1c04910121fb4449856297930a1c4b88bb7816a0d7c15e4bb585162ece146801490832104471881c955b24e447a8077013a027c5564ba98f661d7a55ccab900c12e8620184c10c4619f641c843088f319f433c847908b92e6636983a886cf057c1b383b2972f0c140f94b918ace2602401c80300911f962be854b13011f8e3f287e2971f16344c04b8d88a625e2162c17f058a0ac25c4c4cb17b92e1e04a80cc96770d5459d4b7f8916121c3084b7d96fa2da62b78b6896fb2d843af87610ae22cea5b8c77f0f060e245754b6b891a0fda5acc41d169e18cc27e86e50dc6032c03a4b4f8026107431986370dca070a5a4c6e50e552d0e019803709fa2542591cb050d721aec5914b41931e1e644cc4b338c7a009401389110c922494598c5eb0c292cb658286b70d6a2c8e494805d16170d543b14b058ebe1d841a98928958315542a584fd012615b408c49298ada2b0248fc3850f05245e1a882ae882b1054319490f87e21852485c24b0e4521ce460887291ff1a5430848ef834a18ea41ac3f90c7516de1b78b9c8b6b08cc02e43a986d21dba15cc3070e95007e49685b507520b5406d88fb0156007c00c874b0e9a18f427f853b0a7214cc487891f122e198432a892912461304201843910da1ff44528625034a0ae45854433834a0b3a1d4c5b5125a0ea43c480ab12261cdc49887c50f661f1c3e486670caa24a449a891f1216243c49185b70a2a20d21d4c78905aa036c47d80ab003e00643a784ff0a7614e42998913121e247c48b873712621f143d987c9125224d448584c10b6e20d42c08b9d124623842f587fd10da225c45c84390866170432783f9075223fc31981a10d7e20ec30945b58b6a24b243bc6db15d120ee34a8712904716042ddc3690ee116d606d88fb003e006418388ef0b6a208c481853b0a7216ec487891f12161d2c33486610caa23fc4948923160a1304201883b08661fec43b4b198b022e74580cb0909c9246e468888a92070c1c3a64823860e13fc3a645b591de036c47d80ab003e00643c488230b6a14ec29c87411226243c48f873712621f143d987c9125224d448584c10b0216dc3b8883511c2239c49187fd0fea17ac4368845087210cc32783f911fe18dc0d281bb170d16d62da88ef10461e2406d88fb0156220c48987371262) (ReplayFast.packedGroup 6 0x2184442833116190f9e45e885d0f621ecc3528761066231ac3a5863d0cce19a44bc896f0982099c1f348719302325c2b38985031a15fc2bc87f7131230744c780d70f662e342ab897d18ca21c44bc86a50bda199c3b0861311c30a943a54871911621c4280893900ee23d426084030c8210c4274862707da02ac0d28ad717c922160b28c6b075e1d2c171867112dd035e2ab8579031a1fdc64b89810ace26144be8c1d18ca263c280806511f2019c027899916821c042c08c750eae1d0463f88e711c22c5c46888e307d62a6c1fb88851116225c26e853b09ce16fc06b896c98ff1fdc4c48c1d131e1b244c08c970ace26145ee818c98eb1fdc4c48c1d131e26643648981192e159c4c2818d0b02019c03287011682155c2bc897d18ca1db447286a50bda2bfc46f87610d1a25dc4268331068e07d44ba8363062931964c7850113120194033898b0dfa1b0462f8999168216043b688e111c6225c55785bf12f214ec4b68165193625da62fc7b30efd307662a8c96980319845894bb58f761d225d8c2670e2d2e3635f86c90efe266259ec66708b2115c1f88426962f021c04088e711c22344471888b112e139460783f917192b9e47c893b17691fde3fb85f3130215e43988c75051211b46418554957b23444424aaf931e26645a0858118251fde32a87f695130a3c39847f792fa262c3fb8c09031a260404380810aae159c4c2897d0e9214043c487b30f8a26644c786c30b021db447388e111a2238c445889709ca303c1fc8c008fef17ac64b8c55031a260432a8567130a13fc4c5806500ce263c3fb87890f66266437f85810d8618cc3b6884b87f22c023fbc18d130219542b384df0e960c1c29f862b0c2a1a161f88c748c570a6c398418d92fe30e44c9818d0a661a14398893b0af218ac27e8063050e2e1a342c97f0af230e44c989810c5606342f685ef09fa14cc031893b00ce013c6458c8d019918ae4bf8c3913260634297893b00ce18ac1f285eb084518ae4c085790e6218ac2aa867f8512320a315c98112fe325c61c8993031a14bc032804d11f224ec033804f07c611c41fb862b0d4a317a315c52f1276019c1f18423009e11c431686810c21063661c8993192e26044bf857900ca018c47c893b00ce013c27b84f5031a1ecc3c1877f0e9a19fc16183990c561cc41908bb1157918ae0328c971872264c0c687b3130225fc2bc878309ee1d341618063009e019c49d877f0cfe0e6427a87490c5a1cbc1f284230cda2b9c37e86850aa9063661c89930c562dcc4bf8579130213dc31580c9192e13d43fb873110661d6c0c682c3055d208646888208fef31fc5d88b16831b018c02588f91276019c027872f031a2abc19381188c5726642bc898112fe30e44c98c970ace26143fb84f507f213dc041808100c6013447c893b009e25c464d897706d22cf43ab87c5131e212c3a7863d15121cc43158c89190e26245edcc8f11d12a2604a8b8702020a241458a89002a2ec61f185549097263c4cc897101560b543a182bd109621944768bdb176226225edc8f9009e307420e83f7109621944768c890c212cf64b8857912fe30e44c98c9709ee13d464d897706d21d343a486550c7a0b544b883f90156018c49d898917b60334187896f035e0af442388c11156189c59e8c6497b7262431e83f9015624ec0338011084619b44c782bd15a62f6a64dc7c915fd1fde27a84f700c624ec03387890e9a1d243fb899916821e745e2866d12ee108c17a830d002203323fbc7890e9218f43a682d509ea13dc031893b00ce013c3c1877f06ba0b0c3168971131219fc4bb87b1131e19bc4b781af0fed19fe161830d076e03345c38761191619fc3984aaf955e1cc2344c6890aa9326639b897c992f30244be4aaf955e0f945f54c958cc21d3a649c8d110e10636032804d11f224ec0c64c9190ca212a62fc7310d161a34236818b18bd323e5688620991b23e449d8015162e2b72645c01101262faa644c76f190f1b2436189890be6262a0c6c18d155e0842642c1a103d1320e031804b1903025c08c4b1791f224ec58b4c7f80c6012c1478293023131f62f58c7898f7004420e80cd09f931e6143873098ef00ec4b74c7591f224ec5da873098e71ed4370877e98e313943108c6f95a22232636c34707312cf604380850d7e1ca459e869f13121b4c4c54c6b85aa0ebc1d6816504ce25b4187896e981f14246074c69851216ca633c6550c693196364898e98c7180439848bf918222fa630c403098210c262fcabd041d2ffe3d9876117fe1e0a62ec06500ce1d5c3528b0f0df9316e03280670bda17ac37e4c59986a139262bc28d0e6131563578087010a1f14629c6610e5931462f581a10cb21852627c3630edd3136364840318972c043b64c49816a0b646018369188f304415e4aff810a020c1808afe988b0af456b82ba9027204c0304c438ca61842620cbcd0b7d233e0b287af0b7e233c39f4c3f9142227a61ec011022e2faa61dc2890e6130e639a897c95cf045c398806700ca24ec47c8ae7155e1bf261bc165180616fc61ac7f3112d30ce3868c3191c230be47188b8985b1c043454c2b8e66264a614c6010559309e0418081018a309617d80fe98431b0431048938f56130429085bc8ffb02ac27c43e78f661c5c38a86950d7e1b041f3898a8fef26241fc86250b5f))) (q (q (ReplayFast.packedGroup 6 0x259e4d480b513bd258e06482cc92bf09fc11882250d19256e01280230569256601b80350c75255632e874e92a70d7c16b83ac92a311b41f4494d8d1608ac349494982ca0b8c1da494786be0b5c0d782bb174a0eb24a2c2d7035e0764014850d180525062fa8b4e927f1f3c5be493d8bea2b5a49dc63f164d24ce3e98c0091e71e3c5ee40159256005246fc9191279236e48a893a9193243446f48c7920a236a45bc9331191228649088c6912b24bc45b488f926e228243cc9271129219e488888e90cb23f443c4857924a219a428c90110c92136484885680f32474428407591f201d2023c8f9109900c60108030808b008402340438042010a01fc021008900a603c8028807b01e401e4029805200fa01ec029007901d64798074801b003403a400b801601d2004c00900e900564af8014927b254400a493b929a005246fc9470029236e4a080149193259c00a48c792aa005245bc963002922864b58014912b256c00a488f9292005243cc93d0029219e4ac801490cb24fc00a4857928a0052428c9530029213649d801480d701ac00a406980d2005201bc037002900d601a8014806300c400a406d80da0052019c0330029012642b80488003215c0004061912a0182403c8b7100d1fae46487ea90632324418481b9192206a400c8c9100120ae46d887887b7237c1ed482791be213240bc86510a120564328826901b22844474739918e1ce21edc86707b50516415814480c3205c0304807902a0182024c80d00911fbe403804880031fbc00047eb8fd60002576c5fb15d90dde364837696b30b5c6064b4f801a2d6256bc00d169d2b3e0158ad6805b00b45674cc59526299263dc00d18f52dc601b8b70965b1f345964be58f4a2f9265ac5ed19890b1614882c497331e5c5cc47f18d821fc2623c291188d2dde1878cb495df0a245bb4193806e2bba05dc02b0175059e03d816682d301ec0b4401d803a064a206c02f0819102e017840a898701fc261403f803200fa01ec0190079306e3338c1a99d30c040ee4ca185fa328246cc08711b1309e2998c2696d7009c5b54b8780662e1a26ac08709a9109e01b8426884300dc2104425806e1092211c0370845011e0188046899f021c26744d3810e134a268c08709a102a601180a884ff021413f427d810a09f2141c08505050a16042828482eb020c0ba40438062010a022c031008905de041817695d700dc57540cd80660332067c033019d034601980d0838700d40e140d38066034a1fbc02707ed0a06042828082f3020c0bc41c7806a071a0e4c0350391071601a81c487cf12041f34ce78cd21d3a672c5131805338e235854a99c311ac3454cdf82da0f4a66ec23107a5336e23585f30dda1a2a66cc5f30c75335e60189a499ab13f451848c187ba18da45ac8c11169334e0d283f90c6d33461858bba999f067c30948b391be22ca666c1250799332e2a98a32999314944d24cc787ea1862662c6a70d16120430846a38ace28ca350c6a10d4601723fbc7f700c1330e11582109983123430b42438e6628fa120c24304820aea65fc3750b0e1dc2405c049112a202a65ec78d098230cc5ee4ca380722ad612d81f2907f328c2e0426984d2012455a883e997719c43a54cb98312061c1934cb787f218ca618cc310e1d32d6020853b01fd32ce05a89a499632c2460148558362188a1bbc6cb0d9a018442a8376995f121435e4cad8da61db2655c20d064d32a620784f8994f103c27a48d18b3a1e1a445c8d11116139a617c70d114b30bc4524ca58ce2306a455c8c10d7e22ac3134ca3896a115a650c1a103b9327e1fa8610993b0cbc19381291575323e19d83c8991b01843fb87fe96a31acc5a84c8983760b2a454c8d11152188a643c36f062d320e551876f18ff0d8c4eb4c47837e0b4a5d1c54f0a9608dc0948ae300b90e7605a8c4718d90e6e1ce806f0735222616c816518060ebc5d1888898eb30cc5514c6d816a14442744c6b97b61dba632c62711522344473876e98bb15bc2b8805c98b315fc2e0849909c92ffe0ab839e97cb130436086410d2e1c325e5c2b1055a04cc0544b9b93fa0cdc5094af195e22e36013861491b3122c26746b591b2254c35a4b3f86a231b259ec2d7155f0d7c15d46b5955e31543dd8b3f0f7631544718aaf167a1ba4124877f0b2a198435a4b3d98aa2abc59e8074968719bc5f84b3d8f76169c0a98aaf167a238c27e8b9b08460f9439886af17d20a7c44245af835e16bc31048d9955e31543dd84df0b3a1e0c3bf887716861ba403a814f02a6153c2aa84fd0ad6236259ecaaf18aa1eec3708c73178a196c3c085a709da18e458bc03517952bfe37483910f012abe2d28ada91c714bc5d748d987c611c244fc95300e92216330861890e30e5c3c146b58e4a1cac35a84ce901f258c03a47f791b2203a1f3c3df08e1035e06b8c1d031a260464b897d0ace261428087f71312137c04380811276019c2ab8b3d12f2100c1f38999155e160462c43e781ae307464b857918be31745ff40d7992e035c3d983e715fe25da1f3cc9701ae1ecc4c085790f060d743fb8989183a263c2ab818d0ace26144be8c6510e222a446883e690e330744c78981192e159c4c287b101ae1ecc2bc878306ba1fdc4c48557031a25f4632850107ce2344445887109ca100c4bc853b12da05942df889f1142) (ReplayFast.packedGroup 6 0x23f43ce805100460084003800500060a241838cf911ce246c27380ab01ee01e40bc81471be6153a493c63d000e001400189270caa34f442b4dfd8dda312a6fdc4a90aa537e614387b30ec60a245a7c35100a2001c002800305322d3c6f888649beb053c1cc4df18f6624244828007000a000c4ad874d06a213fc486835f05b237c42be8df71bea237a6fbc0b5057a212440684e69beb001c00280030b3a01e26f8c90512b60d4448682d912120d7c19887b30e961d3400380050006317c3c182571be20e64490807102a6372446f852f09fa18b42114dc982ca317c35f82d90c7a001c0028003016a0af4423884515a221741d787b1125631cc3368dc910ad37c629585351232244405a82bd1092203463684030caa24925a7c7b30e9a008c010800315ea37c42998b4f01ee37ce0a581788ebb0c1c6f783590ad6035c3ae805d004a001c678872f17b537c662f878304ae0e640a9814901ed37be4ad876301ae24a26f6c6a90d4e01726f5c331056537a62748c6f0c49379e2018649007618946f2c839086d0e9e0d780b50806192401d8c6d111a22445b288151922076407283a7058136d62018511007631b46da84369bc7101c20487e69bc30d5c1ac805c95ef1d843af835706b22bda2dac7610ebe184c09b85b49bbf0f742134ddd865208a41974ddb866e34920fec23f02fa07f2661cb81065a093c6614dd98342184a6ebc2670c9a1c526eac1a10d521a9c15682b1026601726e9c985001600244504dd185e20b2a6e7c2ff03b937363df8d589a1f053406643fb87f613a2625c72f1a1d2606005800d006524762b38981123a3172367c56714b10ffe36783ff1895372e3ea88109b931c1c4884dc78ace24726e2c5710ec535b63ea83558a6a35b21a9c3550ae20d4a03fc07f00fa1c52368c083010e06342f2437186e21b443b74b618d722d8243fc87f0106021c2bc85e886a70d546b0835318b921fe04180870bcd130e48c897f1646290a024c4c3009221fa6cfc5eb1b3d370e32d874e9b2f0b8c6cb4d518a4635426e0c2e302ca0eca6dfc36f127536f60d486229b270d8c6c94dbb880610c26dcc8010fdd228e3fd88a2998336d421848078bda33042f686170c261c743318a9b07ed05a640381689b6f14ec5eb4bdb8c26185c33383f697271b642008bdb172512e603f84b89b6b1fcc436440d807610326d9c65d179d255629d8954984b03142998c24881b359421b83ed081936c634587570a952a862978aa09b5f0d8c3b84dad808a0402417c82f0a9536ae34e86109b53107444a4c0f8a12130460781230b8112f625e86990e19369e2fd87309b4b193c6b24835834a20d26d1c151013120be0a8855282cf059c403c807105d11ee2e0847b0b7d3686413885a9aa300ec21b8d510871367e32b8bce9b3b1a943b24d579aae2a726cdc6a50c2d07360e686269b33052c2d64d9786c6365619b8d9382ca0eba6c8c55b1465363e09881009b1b002c428455f90e610c225dc00b112912de61f85be81b7157c25d401b896e170200cc01b0032036c0714d8b93b626945188d898a6635326c3c74d0cce14fa6c2c58916022e4a6c1c7630ec21aec4944d818b02139a6bfca630d8629826bec5ed0c2535ee2f58b5d083a2bc25d3cba70edd35e60c3820e9aef2c2c3558b04903714ec6b6424194360d7c4f640bb857a090440d80ba9aeb0fac30b4d7392e225b4613897e9ae314bc6954d6f8d922842493c6a50d5e249c361892a9adb199c3a44b0b8ada2c2a6acc30d1ab135ae297845884bb1c3c386825d097135a600680090069359e2f686a90c2d359601d84389ac717ac329861297471d8c5d1875e9ac31aac3b04d5f89520f9a6aec1af180d356e40b88ec9ab314cc3a64d578aba156455b4d558ab212ea6a9c655142135461eb840c9a9f1304361870c885b261c4ab8ab8885710b421585bc9a9b031427b44bb897616f26a5c2670759352606282cc9293099c4a44d47835e20226a2ca750982289a6a1c6550cc234dc2608a6c9a83350451a8503144535062808509143934fe3fd88ec9a7b100c6384d3b8cc2184a69cc36f158934de32a8667144934d618687509a670dbc15e4d319806279a697c25d0e290dce1b98371157134b617d874c9a5719743a44d2980fe01ec2e04d278a761d3244fc981113d3496133894686ab1d7c3b183550d55206e40d8812881700bc24d840b000300044354d2394ba294c2c08a429a4308043474d1f894612b422b4d1d9a160f9427c4d1b86be0cdc1d64c9d841a327225cc4bf09722ae268ccd1913720ba44ce4d1985c20b7c4cd4d1782a2046a68ac14b02ed344e1288255031d1a86350868a9a2301cc2548d0f8d2625341074d0d895a12a41f44d0b806e00cc27c4d09936226b45f289a29a0f055406844d589461352682c4ad084d33e663f8cf89a070d8c1b789d698ff1dc467b8c7e9a0333dc4f38bf913c933fe360867699fb054408c4cfb80ce018c2d64cf993de16ec4ea4b8d804a2e3267bc36f0ee133d6258870119e701bc2d64cf1804a008c1584cef8bf633b6145873099d701b403485ac981b1c7438f868a980305540674b7d96fa3004290852713553006511852513452df653289b30a4628aa5a7c15501a52c9e2fa863295af0a2c398818505590116040804492d725ac4dc82d9133525ae17182d71339)) (q (ReplayFast.packedGroup 6 0x1c0028003004a00841af884d05660d1c6e34051920a38444868369126e1ef403a402199e23844486890500aa014c0288023000e0014001802500421e2415882b3197e24bc18288510eba22dc1ad87a90f4e1e44490892b126e2f144938aff10ae2b5435f8ae90b2e24023aec0070006001402a8023004a33c401082b1197e24bc183886505660cc4708890d120a1d74490879d0f6224dc49586b5176a24646e4857d1c311d7602a8023004a33c40108007000600141588cbf125e0c1c3c48e11121a01443ae80150f3624dc03c85670b22178c3c1814902e91d7665f892f1c3e0154011802519e200840038003000a0ac41838865060a21443c48905178a249c42b81af05762b5442388490d7e2b444068e0b126e202443c869f0eb9382e35a8c5f123215f46f9c50718050086708890d00aa008c003800500060094010884510ba32fc49782b105660c141988851075a099c4958007000600140128027122a1cdc45b86af1109008600380050006008470549258e6a236a010c021120a0aec15e80ab1c22243402a8023000e0014001802505620c14183885110ca06bc05a892511be2bec4888b33122a37cc01d851d10c230fc42e8c931042001c0028003124205940738737116e38cc00a84c11aca38d626b85c29c671f145e24021920a0af40558e11121a01540118021000e0014001802505660cc41d7815b01f2219405a81651242000c00380051be6237a6f5cdeb075d38c61338e2f89821c52716c391064d087610e83ac9b7336e401e459984ae0e8203ace11121a241402a8051000e0014001835d06be1e0c3c0884d0b2e16642c880749c57082c1c8832e9c5308441964e278d861dba712c65f0e9d345e6088c02928f251c49040759a2e01d4128832e9c4714d43a44375838618ea0a1c375057a050c3b84e13849a0842058c37501620af2493c027004218f44938b329c23000c00280071c22384a710c90906de160470c4e1f800e001400188da9c3b0ac41db82b29c37324415f4e198a1a37da70bc30d15e9385605c84e69c27384c45b4ad5835e33c456a4e1380aa008c0128351056533c602a82d519e1384602a8023004a1ccc49783010561383e125827e82430ecc09083ac9c1b1a545f94055800e001400180551c1732fc44a4e098d7e1dca5a7c7b90ec116265a7889487ff16241ff4e078b221e0a701c1b707020b426f9cbbf00f132fe39a8914969f1ccc45b4b378e6a22524adc20b0d19251e00380050006156c46d475d8eba1d7a493c4cd08b124062cc807490d31ba4373807480ab0a24493895b00aa21a402980510f8a1f4c1ad486980aa249c330874a80ab249c4ad8915000e0014001805511920d446fc440d8a56022e3ea8bbc80ab249c4ad828900aa014c02883a506b6022c49080bb8a562cda045c927074a001c0028003002a022c48086691be5022e1438905124e256c144805100a60e941ad8b4f126e24243cd835f0662015448a84df11ee23c416b8267075a251c42e885b10b224944228c93104e2c9415e83171546127c65f83710156022c05d881315f614644348911166613042064b8d8ff22182493c9270e5e2e32700c6330c6e1b940e14927924e3804330892a9c03249c3a18e01161e2492700c301121a001c0028003060a214413389270c7a0a1c482828912120d7c183886505aa06bc15d884716ca076401d866710cd37ce0298021004a37c60f781f3048e0a0202ac007000a000c02a8dc791f222da545c26712a523e639b891480ab015448c8007000a000c3e388f915161d3429c88651b8e0a1c4634def880630826e3c74d09fe1d8c1988007000a000c15b80b506a2243416c8289121237c41af89371bee0af42be884300f2209c2a78103190d2a2e02a87c711f20a643b148fd8a0e312247ccdc700a91d762b3807880ab1cbc0138007000a000c01288fd1c0e22dc47c80551bde1d3202ac9190eba24dc0018005000e381c45b892109fe2a2c3978055124d30d65ba8c35182523e648c875d126e000c00280071c0e22dc47e872f004e009447c8def8eae185a47cc72f11f22e363a38b8c924f1cbc5c648f9924224542808a8b0e5e1d2402ac00700aa00945ed8667124e24423aec289000600140038e07116e23e43ae85a300f11d7648c80070006001447e8e07116e23e43d98e010f0212c44908a8b0b522454280828712121ecc0298007000a000c4828b4f0eba37bc6f9886505aa24341af8df69c03246447e8003000a001c70388b711f21ecc4908a8b00a60d740ab8e0100ea16a41ca8905169e24543ae8def0a02219416a8df69c03001c00280030b4201e247cc72f004e009447c86550c2923e61448007000a000c47c80789517001c00280030afa160449b80790f66317c3c18e0104ae23e41c983211c1201d247ccc5f0f661e0c12b88f900a6014402a8e03072e01d45458e0989561552701c7b30f06382462f82571c060e645a78071029e1d8437e86810aa938261bf8385169e37ca703c8fd00a201543a9857a9c071eec7014e0586fe1efc3c14e01800e01542be8581126e1dfc3c186eb0dea1bdc7004e03800e015457488770f061ba43738e0188e201d46ffc14f0aa923f600380050006245447e8df98e6e22da6f9c30112b523f647e87c910bd23f61438df9126e246449089150a0224142c0890d1892) (q (ReplayFast.packedGroup 6 0x18c62085cf1c8137ee15c853e988313fc06b8087010614ac2f2897f0afa34f260fc74503e11b46368897c97ab16ec57bc16518811b4636880d70b2a01940318067009e17b42f7898b08e21cdc4cb8c550f921f1c3d9898f12ee26144cc87e517f2239c47288e91766209c45f8bd50d2a1d94198834712ea0d8c18b810315ed2f562f589890bda262c3608595183e25e43208bd4983f17ac4c485ed13161b0404380810cce115c5c583f9183d30ae08b85528da3035c3a485fd0ebe325a2cac5ed0f121b444cb8c391326035c3af80870106262c615898f0bd617f44c487490d8216545a089850a5614d429c85e512fe25e44b6857d1bf516564c58c2b131e1e2436889971872264c06b875f0bd6262436085fd0e921d2c62d87630efe1e042be83b712ee1ec44c285350a7216544bc896d1bf719046fd4c2b8da2265c493cc3918aa264a368ce4713321e24032806300ce1b444c7879f0f4a264c4c280d7124d1b467248c2a8b2b25fc2ca86d09c93391c4cc878900ca018c03380d7126625dc3d489271309391e3c5878d0f22264c4c7893312ed391608080ff011a034a721c35d0ee139062a5889e9bbf115c6ef8458991f02140418c8e9c7f1a9c1f9868b095e0fa271ec3471c770a241934e3993aa28146a389fc80430b3c01082cc9b4304d45b580110151254e1af89531b420c5270fc20d0d2104ce15882ad0266387a71bc289055a38d61a1834500b9388614585f105620ab430986150266123c70fc23700b9386618283070085384629f804308a5382e12b83a300e21bfa6fdc5111a7937de2f886169617124409b805c8ae337842b88b0b15aa37b61a487609bc31d8c3af834b15a9375635583590ec537260dc86349b8f0e243c14d9b8f72360e37b83870f0135de4b8800b001200344634d698bde17c44634d618f4628643cb8a868f471e2c3d18a1a9a3b18d43198411037e00da477c36f15460aec35f88ee9a1737ec2a74cf192da002c006800910c9156625f85590f8133ae0b1855d0b7d32fe2258b6a95ef154c44f4ab984ca2ae2001c00315ed32760018de09303000c4c04b6180062d82642c0031bd931760018d6097f7000c6ea45b5800616d25d1c00317452f2e0018d829773000c6bb4b0580062c125a8c0031ad12cee0018c9c80d7000c0354b37800633aa350c0030d4101a600180688067000c019406d800601b201ac00300692cce0018d0a806f000c01b495980062562596c0031a392c8e0018b509617000c62e4af380062f2a56ac00317712afe0018b22927f000c49f4abb80062cea4a3c003165924a60018928926f000c579405d80060172497c00315751aae00186aa9257000c55f4927913e021c0418bfa8af3154c2bc855492431b0469e4919890211ba48ac22f050124460948118921b085c11c49098f961d7a482c227041d011e02387c900f123e609a80a891ef068415a4079966e236a023c00306a2011c03c8b610ec101e6585807891e304c40bb48dd8256046a434c2fd19091f9e1e08aee86a7000c1a947c18b0216f23aec7b70ebd1c760ba85e486a71f3c1a946b585e60b42070c0b501c112de3758780893f1ed43c0449d829a033a1fdc42309f90eae06582d2839f091c1e84143841e1a32084c15f157102763da878280ab1f243a540538a960146258868a804f1bc42d08786804b092414040238f0e1c743c1402184a60712001ccbf125e000c02a8023004a0bc4158401791ba216a003c7c1070a1e02002c5ed1b35000e48a8007000a000c59b802109fe33c4708890d120a01540118007000a000c01282b105660c141838745066221444328027002a099c00b835d06be0da4028884d126e24843ae81650f6222dc3c183b5128e15f425b8860802f001c0028003004e005402a8023004a0ac41838865060a21441598331004213fc6788e11121a005c46f852b0a5e24544908911166605943d8803b09820ebc42e88611042324c61f80e71c6a10e200bce11121a001c002800300aa008c01282b1060a2144013801504ce0c1c43282b30662008427f8cf1120a23dc4788017016a0af44238849108a2d94412880d10ba0eac0b2815d124214d470f8df712222ccc01d83fb18da0764071849d034e06ac04e87e6804f001c001800500aa008c01282b1060e21940108745056633c44828027126e23e445b834700a62464710892100f2159c414405380aa008c01282b30006001400388f9116e0d1c48489051c2224341b482b1060e219418288510662008427f8cf111ee23c4295852f122a2484488879d02ca00ec6c9885d10b621644108845104e2c9407280e70576050c18b849f015a027c0d58108804f008402a8023004a0ac43a28e11121a24140298007000a000c013835d06be21343c08aff0f0621a436d821102a20cba013c0070006001401386b511bd009e0038003000a009c42b805500460094158830710ca0c14428802109fe33c4708890d120a073c4908535074e24420e7c007000600140138857120a0154011802505620c1442881af19e20c1c43280b50582211442e8849104a0acc198802109fe3844486816507560ebc07287a9039e22dc70c857d18be1afc56a402780aa008c01282b100421d1c0138b308d6b1ad46e3490191ce02d442282c08ebb0154011802500eb0d1c15940219c22243448280550046) (ReplayFast.packedGroup 6 0x32644cb83b50e62018c0258bf70af10ed643f87650ec2035c3ef423d809a32644cb823d0fc90a6632c8dd8839b192c0e6423d81ae2ea2026c04d0fc907363f884030cf901361f7898b009a013c35e869510fe26144c784c100ee10a4032806701ae08f43d986ff039908f606b804d009e0fbc35e80770c121d2c3b1815d053107361fb83dd0399020e0418ae71c9502163e4875e81071f9404180850f92325a041c07707ba0ed43f280d710fe261403280670d2a020c1f7898f13161bfc26081cd96ba2624320823c810b0ed43f2807700ca019c04281cd15361c0432a8b12839b21fc4c287e5010a263c260807712fa14541ee83b507d6019403386ff16ba26240e68641086210e4201897f1ab2334463b896c839b0ed44cc898b10fe26145a0898f10da324c59288bd039a2f944cb4085810e021462943b58fca035c026804f076a020c1f78e510d790ed606b8b11192d073643f8985131639ac419897e831b1c34590873e80ef1f9443f898502ba01dc3088083131e1304026804f07de1af44c586950c2a07340c683b51312190411e87b311c21d8a11ec98f0d8221fc4c2806500c6019c4cc8b410e1a22ec45c88b3164a19dc5fc845b04790ed6026804f02ba01dc308808307de1af44c786950c2a06440e6897f10fe26146288c9b12de25dc327826717a622f441b83b512da0ede2998882876b00ec17181da839b01dc214887f130a0574026804f09be07344c486110d2a020c1f7898f13161af426087e518a225bc32783b50f6637ec3a443b5931e21fc4c2899916821b0c6198832839b186c03b887f130a0574032804d00ce013c308869501060fbc4c7898b0d7a1bf426086410d8237bc5d988bd0e1a1e243d587b11682264c4bb80d70e961e041db876280ef21fc4c2815d0c7a01dc4bf85091872264c06b86610cd219544c7896f1312100c49c8617033619fc27280d7076a0194026888d0fe62b446f781cd11ea262a33fc06500c6019c33f493990fe26144c784c1009a013c34a83ef13161af46f78c9b176625dc45e87b11761073643f89850a12100c260886d086e22e40ae8def13161a3435f81cd0e2923d6634820e906716045fc43ef8d4a325a1f6c28f071e0b2a131c4eb03af2c245ce407780ee263c33087e483530a1c06282ef059d020e3578c9680ef18f461c89930cd219540d4885d113622f4473897d131225bc43f898500ca01dc4b883ed050e0bc46138e6d0336071401082cb10660d74157833103ae25dc3d88d4a80ef21fc4c2897d0a2a1304041896d1cde0b7443f8985127201dc47a87b104ce05945d8871506ce170c11186cb0d9a355a041c15d010602041838533120604043c4826312ee2ec434a861705461cc2131c53312061e241838dcd13321b243b78aa306ba323c4ba41a99872264c4be866912de06a41f682d704c50fb64be896f09be35cc171826392ee075e64d8c08835318f461c89930cd2195426f8c93108a20dc410887f130a25f428a898912de13045ac89711ae60a1c1788c27007635941f783ed1cda06440cd81db03ae008413181a901562ab40714e6d850e2bcc60e800f00412d66334896f1cda25b401d8b591cdf25dc64d8c969cdb19a44b78655131206bc0418081060e14cc07f80ab057d39ae26f818d1622266403280630096019c027898b17f215f444f854f0a961d942388341002204626a7c64f1a9d39a60c886149ccf0cdc5454e6587c6152a731c669010a02045cb4e6186060ac25cbc1a1172d397e17e82ac9cbb0bc43a5467f8cfe227a72dc3470ec9396643f89850a2e25f272bc0ab163939560da82ca9ca70b9439f4e518f72217a2b0c56104d10ed643f89850f121e943af89968447087c11183b48037161400d4e4f850e37426c0c5011b0139361438e4b82ba1cc2445c88b11cd19fe2be867e9c930f8c2114e478d3e1d7a06ec3690f3a224448d87fb1136239c06e487f90fe25f2720c7010d1933ee17d874e9573097c55c458b8166162c2734aa580760b8c55248ff87d623fa43fc87f181119fe0ae854f0cfe1cc262dc0a9056521fe43f87c70fc92e46236854a90ff21fc3f24a998cb22a6243fcc5b010e020c5c885e50afa21fc27f852b0a6a25fc4bc876319f626245ba888d15a2100c62a86a5131e262c3208c2099f7057432a874b05330a643984c5b97221d7a620c369158d3076158808d15e530161f2842291871edc3b141e185a60784166415d82ba1f9661c89928da3045c19645958a1e34f20aec0870102019c06b86d10bd617bc0ae89790a5e14d4333897d084e114c301859519f62ea460445958bda17bc03380d7009e11c403280631c81057602780670bda17bc23880d700ca018c0ae823d8afa39020aec15d133230744c78c41130a13042f589890bda262c360864118b61b4427f80d70b2a08f44cb87b30ebe1e043b186950bfa1c343a588bd11860edc5d98c3f12ee37bc2e0897f02ca301211ec4c109fe2f944618c3f0b7a156c4be415d983a263c6208985098217ac4c485ed13161b04320804f00ce17bc23886d109fe035c2ca893900ee23d43f2876d1726239c47488eb176622fc61f8def10122f9425e870d0e2a16f42e0897f132e1a5434d823d024614cc3af87c9156e25b44bb815d153931062f589890bda262c60e898f0d82190402780670bde11c436880d700ca))))) (q (q (q (ReplayFast.packedGroup 6 0xac2756c5eb0c6618ec32c81c29d5717ac32c819715e136e645f88730e1a23fc218416382c605946dc4ea98bd6196431a4d4b8f5a0b946a54ea7806a0b4a752c29100d1127e374849e8b4f0e541cb800c843b087433b45a59d3a169c2d24ea3872e031c1694ea1883a00da740c0cb1d01169674e85a500113a7e28f851b13450eae1cb83aa953317ac54c479f8f3e2a02130c2490e5108761f5845b07d1076e10e826103b53a7606484fc9d370e0c041828705d60e044bc82ce9d33286c3d68a809d2f169c065863109f93a562368c76955b2ab41934e93850e0bb46444e91801a002400588de8e430a1c17687209d1f1ebc0ae4ae78d2e2b9a746c34f02ed2e56292864d172a398a116c1f103de08b41404e8b850e0bb44b84e8791f202a402c812d1d0d3a261ad8059025e04dc743c4d10bc13a16116827e9d0707041ca82ca9d031bd437b89789cff011407f4b95972a1cfa73eca7318a2274a73dc38f0f0d39e6146828b111d39de123827e8b2b1b4c2ca4e75814e0aba390c1bb059d1c7e390871f047139ce1a7834d00b939c62a7854b0226119c02e4e6f85da0a1c0994e6b9cd6268416d899c9cd70b9c17089d69ccf197402a4e638f62398a3fac6d30fea2022731c2671b8139660ca82ac88a3010c22842098412002a726c5a90f0d392e1ab82b29c9318ec31a8657084138fe37b8780836b06fc0da8672867f0cb40a7811a867b0cfc19e805c9c6f0d2c1a4805c8ae31ed46f042218f9615c210ec2210439069e16b81a7170538d63c0878304a212c40044b0b85aa0ac2025c04b161538660258e188267012c0994e21809638da708c04b1c2115c602585709bc3012c6f04e1f809638821a9c04b06a5000e0258002993b012c64e4981809626025b0c04b16c132160258c8497f7012c5fd45b5809616d25d1c04b17452f2e0258bca9773012c5dc4b0580962c1259dc04b16751a8602586a08017012c005400980960022006c04b00192c8e0258b229283012c4a04ad580962b5255fc04b157d24fe025893e96e3012c5b84abb80962aea4a3c04b128d24a602589288327012c0c94937809624da021c04b008500fe025803e95d7012c575405d80960172497c04b125d1aae02586aa9257012c49548dd865a0c9c0a788dc9c07012c0408009001a002c01b86388d3f1a7c34741058fde04144094de78bde17c444a44bb8096003425d480f809616842d1880e9bc7012c0d08dd90c2a123c0994dd795020da450a4dd593c206bc52f4dcd84ce076441b885d10d9368e1b482bc98d71b243208c6a8bc7178c2f3848909a1238e3e888e29b2f012c71a4d95826e0d6a6c9c237046a0ad26c6c04b0d561a326bdc4f509fa14c40664d79809600346c64d73809632743578c9e92b3012c167863712b218d26b0c4ab1aab155458e854b1a2704ac4bf4d119a221e7c3d08a629a2329943d28a7c9a1f1cd44f44cd98e5e18dc5938cc184aa070a64dccc109d132662848b74992f2f1c3114c8f86d21dca63bc6910d160944107484d8096002c004800d109931be1af82db18893176127820e98ab012c2b5856d193a3172629c04b1baa1d7a620c135055d30e66b08a829867012c3e48bb8984f22b440685090b022dd2288c1af0c921892275c4030a2219fc63784ea98131cbc0aa8da297ef129c1f1846e976303241694ba9832e344a5acc6f70f0d25fe0a6897e96a3055c5904b418ca618d259fc6570c692c860a7854e962f044c1964b118dce1dfa137c26f0e512bce0a9809895cf22fc3874aad83ea19e24ccc52f0829265e29584f4932711b4210498f890611c24c5c153073126262aa854b025604624c2c0570af525fe049811892fb012c3c189590efd25e60258009130125de6c88a5292eb11fc2aa854b025612242bd447f894211fc2694971836e0b2a4b7c5a50de21dfa4b6c2570df9258e025800b001a002445b495982a62baa49cc2550103012c04043a78a220e9a22fc5f908bd249e16c8c4091131954444487f8a4a21fa419c79910651bee14989628df3012c093805c8aef1be403986fa8ae715cc02c8576874f0b5c1d34807805e378a322c69d100d073628781cc8b2b19142ca445f88be38fa482c5111bcd23d63ce8d9691c31e746c948cf8f5236520b3c07b02cd22266cf8d7a885b248c216487f85ce233a436c7a71ccd1fc63d68dd68fcb14546aa440b87b2102a342c4b11a2119fe3208dee8cfb1b4c3b745798bf6387a24ec6eb19b10bce1798e02887309346bc4415894e39221f7c18112090ed60498d0e847b012c0058009001a215a0aec04b0016002400688c881bb105404340d781261272043c04b0012003400589588107012c58b408180162d4203bca3f150e3604527406585f636da031c3410ec5012e3f28e6f1cc625bc0258e4d05ae25c2025c7e51cde1f94726804b12f225f4040897f00ca36dc031896c80cb25fc183896d12fa018e604897d01ae25c403b887f130a01940318c55131e1ec404189990f661d8c1988347167e25d43c1835f0afa2222041c0b502ca160406e8d808103012c4bc866702ba021c040852f0d0a116203bc04b12f221fc4c28e59132625f4280851912fe25b41838c1a80cf0bc45eb404f801e066c579404b992e249c025404d852a1cc2025c077009e10a41fb83df002208f4026808302ba01940318067113e) (ReplayFast.packedGroup 6 0x38e44dd438199ca0e0430680851db2195433481c505ea2bf414382ad1cda3ce41dd80e91a593d7e37f80869e7f3cfc520479f8f3e2a1c541879314fd3d7624083df07ed3cd627b8f3509e93d5e6728085070e17fc7ab4f5b94c6297c53089e11e42271a7acce7305653d5e7a38f3d0b4200340048f4912c53c4618b8a009db73b6c78887a714353cfe517850314a13b1e5208a1d147628c451b840318d5248653d8a2f150229444908a7299cb339476342438e6a090a763c5ff18f20e6a3edc8fb0fb63b1a5c6c0a501311f6e39988fa85871e8c1cd835d0b1a06a479487db0e522e3416a82ed058628645338a8313a226d45ca8a7e971b0a1c60e82ce85870e6c1ae83eb0c7a0b0c1768b8d089610fc27c4b8d8a862df427c83f90e662e3247dca8514ee28ac5268a6f0cfa100c5e38be28033006447d4b8d942e28ac53289cf14fa26cc01d8e63171a10d2799ca7b0d2e2a02672cf470c1a17fc79f857d0ef616843be859d0ebe0f9c0418f330c76339433086670e62154c04b8dd519fa01640948bdb0b4e0ad47aac3071ea73c647a8c7371e993d3e4f789f513aa27c44fd89bb074e267a7a6ca391462276c50e8a37134a13ac51d4f4b916e3d2639b88da99cb3cfc2ff877d1e8e1684041859d1e6618ec2c88f2907ce1dec3af857d010a1cc42a980970206375467e81290bfe2a34306835d0c7a31e41cc824900d61ca41f882b51a220b2433982d506061cfc78c88cd11a6232c41388bf15a21fcc7658f4913ea33944cf4f49862e2e6c19b8a0b140e284433f8a149e8f01c41f38ee49e8b1cdc4f94f438e6e29027a0c07307313cfe2ff80851e7b1cc42a7854b012e3cea482c1af12093cee1f383df00d93ce614382b09e6f166c006800916653cd60648419006d3cce21f8f309a7f34fc6d74f3187ba1082797c093019d3cb653c86d314e13b3e7678a150f52298a795c303055d3ca62248487099d3c9e5998b369e4b197c1ba4f238a2a2912790c1af1565245e14389169e3f24443b2479f8f3e2a143c68a7c877f0f041df4dd5811e375278eca7f14321ec453343bf877e17a276ecedd150e29fc3cc8a669e37092412b8e730776121c394435b80b2016c1ad418f950e29fc3cd8a18810b02145a8800b049e020c2f8860d0516063a78cca2d14f229c45278a7f136a13ac4f5479f8f161e7a275c0b509d53c5e27684209a7f34fc47a4f15852a094c103818e9e270e441c9800a9e231e3476d4f0f978e351a164c2c914793c363b8876f1de61b2477a4f0b84ae093c34647d78fae1ca275dcebb14813bfe4dc8e6313393b960ab814f0aa1375609381189873142c5158a4d0a1229922a6c5f10a992d2e61c8a851e162a1a2a6c2910e610ee65288a73169628ba0e6c4c10399084e33f88a517c9021600985f10c1a02142308bdb04250b2639b8a8284273b640dfcc9d0ec906d66ea89c6810b18342f8804d00e601c4009800f154e0e8c1cf8291037e06d45ed82f500b2016c08c85510afa166c2c784b10d16084c0c781a5059202143338669008a198431e82ad1dd63b741dc84ff1dc6153439b86a194721fd451b454d9dca29420dac04d00e201cc55383a3073e18342f8835d0d421534258868b036a0fd476c8ed595761d923ecce730bc30bac15641b58522004c1fb81b51e1915360df807300e2004c007854d0aa2046402c8057025204941fb844b089219ac2f0827f0eca2a343ec8f0507a63bfc16a8ed5150624ec53f4ed5951a3b4c49d8ed48a9b004c007854d023201641fb844b19b710fc27a41bf852218342f880730026336c32b81bf07ee3c360c7805b04251a86038804d00e62a9c1d18291073e18342f88013001e0d7431e86630ca6251c1fb805900b604642a8857d0b36163c2588a8d0d423c141098c390ee2063c47381a512363bfc3fa8a2716ea2922785c7a114d13c2639a8a389e0f1ccc54243b9877203fc0274f018eca0eec3af439d88060b741ce43bd87820ef43944c3998723c045414c398f161e5453347a38f4630e2782ca851e071cd45204f018f1e299277fca6f1dfb1cd451b4efb835e1fd272cc3051cb13bae5168eeb14fd3be618282ac9def2a1c527858114cd3bd652f8581148d3bce5408a4b0b02298a778c40314913bbe5398a1114be291c4e48a6b135a20cc776cd3f1cc53bae5438a4f14f2299c5388c270cfd3ba65258ee7950229b453a8ee10da631c2772ca69145e2904539855b18693b8e5408a6d0fea29d2684cd09135d3b86536840314513b7676e8a810f1e298a76ec78d1db93b7e5348a410a02294276ec7a514d13b6e540879114293b667648ed78e663b5639b8a3c9da728ec39a8a7c9da329342c08a6486831d943af83410fbd3b3e3d387a5141d14367678ed1134a143451a4ed18a02141c4d54ecf948a28c428c89a69d9b1cdc5184ecb93b2279c4f289e317ca2782026c5f100993b265418ec78e6a28fa688cd1114fe2a0c3d58a669d8b121c1fb4ec3805a0aea760c4910d151a8602e84670d412c5e6cb8b169d7f053404980d29d7b040467380449d77145c2828a690b1a294275cc1a105fa0ad26e2c8b3114d24fe3e78dc5127d3ade2f584f909ee12b460241ad835a1b5c3114075851201d2685cd0b07ce154a3d1c7a3142e1e445424eb580ba39cc73a4eb38dd61e1a758c73105160a3401b4eaf8e5e)) (q (ReplayFast.packedGroup 6 0x3e8e27c8731019217ec0194f978a963e5c2a94fa19baa0aca7cfca4f14e22dd45164f9d949229847c38b9c9f370b341658033037a25e27ccc36f13b53e5e0a88dd4930300244c0808105a53e5653289b30a3228f27c9c36f13d13e46501836f13d53e3e5018a7114f227ac3698aa29f1b071c10a82589f17280c1b18a189f131b4c6274f8793fa0d8c5094f85801204627c1cf810ede2f1c7c14f819f021b243618a6a9f071dbc47488bf0e2a29b4514870714953e0653686d314e93dfe1f08c3a9efb093c12482389c530e2c1478e289ef71554095857a9ef308143484f77949216045304f7587420c7e0ab831e9e37167427a4e1d8512387266dcf0b040a1a34348846b0e01305e0a989788d0b2a1453b89cf14de29f478d89e8858724a41a48bca80f317fc61d807884c3080c44a40858b3a0b0a03cc0850bfe0984785807900260c6c342815700192ef62a2868b09621c0203cc07904c217fc7858c79177923ce47989f4977b0e041d1477d8f122d2c55f85c680f309842ff860d010a12343be831b17b601e2590c38107321f6e3df8bbc8efb15143be868a80f30214130831b00f1169e1c0839880f309842ff873119de0a3403c43818e6233bc146806886370044236831a85872dac65f8cda84c318342ff8085091a0e040ab8b2104c20b0c2d387db0b1e15a42e485c5001a0174127824904722dcc739839a8fb7055c2d68c79182d1f5e3e48abe8b4f055c2c685a7125231e47ba45c78b8e1e8c531879b141d1e8e3cc879d1429171e5348a810f62286a2d3c57b026a04dc63c82b506020e6a161c26116420fc4009838102ae0214306848d0b4e0b0c2e389290ace16b4039839f042e2afc55d83c30471171e1ae863d0b8e1e7c3ed45c786ba18f43d181570736305c1d185ad04ae09242e387d685872c841c08157010a1834246859b001a093c12482c31e9624a21dec7970f262852161c085164212341c0858d0af604dc09a81570b36003412482571e52020c2d3826107e2183415a82c305fa0ef433945a784c22c841ee8085070218342ff848d0b4e055c63e839b182e0e8c73985ad049e092411c8f558ad201722d3c1570b36020c00682570c75098659083f107ba0e040ab80850afa18342ff848d0b3a16443bd877d0b42169c041800d1e5218ec13080030af604d409b82b51eaa3b62590c38102ae021430685ff091a2dac5ed866316423b6449485671eed3dd61cd83a3157e2aec1e18f749eef327400187df0fb20f0c1d18f75849e08e276dc28b051a2cca590c77b00063b621c0c08516420e020c7cedb031d3dc651c8f7114813dce15982ad05de02a23d1c7d90f461f6a7b8c67d146d3dbe09a81370565305e0388c169edb0bb479c4f6b94f228b45278a710cfe29fa7b4ce731d713d9e62b8118870318342ff8085091a2dac5ed866307023b6449485671e8e2afc55d83c3078208e4156824f0516085a7abc73513e53d1e3ef80028fb30a1c3ec45058a3e14144d34381891a3d1c49483811ec23d5a7b2c73511a628e451d8a371382276c5688f209ec31ee455f4f57863e0e6412782491e97327411c4381872a0e025cacb950e6a299453e87b1142d2e5651d8a350f622822173c2e717293d1e2468bdb1db13d0e1778f3887030e042c4873084c3095c1304d0b8fba2dca671cce314ce1e7450c4ce38f221e3c5074c1780e60e8a590c01107be0c6a2c4c291052601b21c0c31f07ce002418dc31b0aa90c7e038814f07ce155218dc12b029e0462042c38119c617fc0428d9d06920d2c18d805d09021a42042c3810bfe3c2c67180851642055c672831f0cce0fc403c431f9642055c67183810bfe3c2c18f80851eba342c258800d182e1622590c3810bfe3c2c3068ce3010a2e44564854b1642236c036846717b61cd425d431f8bfe338c1c08f430efa1a3418f85b29e87338c1c0808517222b247a54e1d9b2e0aca685c68f0646154a2c4c0090b11305e3308c1699c70e042ff8f0b010a338c0ab8685001a342c33381571c39338e1c085ff1e1602145c88d0b07ea2c846718f4b193a3672671cce30011342e7ae83f700b631da1c0c3810bfe342c19087309e7b231c45b888f10f2005442888570f1a3c6e7908f01978e19f270ec00d001201e2672c009095230aa2cac88f11be21e4433859510ad0efe5648f3b0a950e066728f011eae339430685ff010a18f41c083bf0cc2195433486671e7a15f47a383a300e60f9c1ae83011ec639cc1f9806b051a387405189050b1a3d4a783c7371e31241676e844b0ee2239c4748bb3117e1e2c7658737147228dc6a389c08f1729e44f58a711a8e2742225cf43150d112627e84f50a660ed21dfc08519ca3d5c1c08f611e8e0e8c03983e704a6095c3068f070f163c6c225844907ea241473985ad077e3d8a78dc24904a6183433982fd10d23d8c01f8e7307e601ac14680a31c392416306844b087e0fc459984f9051a023470e478b8afa3d5c7a38381074601cc1f3825719ca18341ae863d0cc6199478d8f6305fe0ef425a8f290b1a1f6c482878b14f22a1c5278a710b2a28b2482ca2b14de273c4f48a4d120a26ca3c5c78b1e053d8e15a8dd50aa53c1e2be85ff06ba194c32b86590c761e7c1ee8f17084213cc5df8ec91e0e1dc447488bf0e6629dc51589cf14fa299434b8d4e9ec317fc79e4e3993f6) (ReplayFast.packedGroup 6 0x854029854a863b1f447e242158eca154c4178731063a2442029d00d1fd60f7c1f080531e3e01e47bf85e9042924163df83cf1c1e1e022f4c5a31f6e0044488843f07be16742be83e107d618f430683f10caa32fc41c8c791ec60a161838f50842b3dfc806857d1fd60f7c1f080531e3e01e480b807300de08542d683df0c7a18341f886550cd20fcc14284d105e23e4a268c44b1dba2f744738bb31c72340c4824285860239cc7b14215a02e0f841ef801300220fc41f9807309a219a432a85e90aee154c67e8057042a0a1412c8c79038d17a62a987d519fa333409287470bd1405e2be8f25202634dc80ac59b0b3e003269bc0130cd219540e28edd1c9e34da809c4b10dfd3c962c78593001936ee4f0855b13b534de1f083dd00263c942258ff911ce23ac61f863d17663d6c1f583f1197e36ec5368d37146e2524609501185120cec18090109c770f84009865507e62a242bb81c700ba07fc12c822f1c7540461938245079540363308f1e999b333467e4ce399c62a1c53487a914353dfe7bf8feaa0031db436990009e3f3fac1ef8011201a3b642a9882f1e3d403e50e852114693cfe59287f31a0228bc5288a731e7e2dd2680cd010ed93a6653e879b142d0ef61de8e988f2b1e545428a170f3a29923cad00f0f2e1e54507500f94d21ebc50d500d9cb63b62805c247047140266cb8326a00f1dc48008bf91bad40164f48369142d146e28d8a22a0070b6c16f89bc8947128c2588728a003284c2dd89e480a720bc0298ea50019248679f89209fff1e9400a4ffd94d629ec5138a4914c23e04613870695ff1eec57f4ffb8d220c943984cab852a32aa720c06b1c81083614a820c9ff33e043b64ff793ca0da45094ff5852e1cc2618cbf90d8630c2777ca7314da3fcc7774c6194e6274c5178a5113da286c1d389b69073318441c8f6a9ebf01ac03680691ebd375e6eb89e69fe728441b489e29fe33b345274c97992e28ea7f7cfb113b90836106832e9fdb04542c985509fd7021475dc2891d753fa639b8a369fcf112c7c08ec70ede1cdc4738bb31ed5373e4ed873713d516562ca889498b70a2419d8dcf18b515e62bc806d1fcb1a2c75287009fc7271c5078d2513c133ce0398cf29fbf3c745434fdb9f560082778c35b055936ee6498bb31eb63bc45f188091b763b845254dbb9766324c6dd8dbf035e100c4e14f65940a29cc54089d3143634944f64f2f9f9e2a1a791ca1313ca29ac69289ca985b3a940298c2c9e3b28145398a8113a6286c6ed89ec9d7717fc3984e078a72022a6dfca271e4226fa6a0ca1106be278a042c0850cce17fc5b58f5d0c1a2f6c02c87ff0e6133267678f1c997f350450f8f231461325e53f855b14c525267978a70924b0acc156830701511ffe2a9882f190110fe3de8e06810b18f42ff860d129232fc76c856716d610fc32b866b0cc602143be87ff14fa2a1453786c9139e28042b3848d00061f7c3ec89e9035e325c55147ff8ace15b4494848d00060d5c3ef87d90ffe3b6c7ed82ad05aa0bfc054808d09f6166c2cf854500123a94492857d1d762f744738bb30e6a33247ad49259eca1cfa3ffc7d9151a3d5c39a8a41146e28ec4e08dbf13b502164a48ed916d6198c33586570852159c30685ff07d618f47b08085151a2e544928961132228045378a7d139e299450b8a4d0ffe31e44f447ff84ce06bc16b835f167a211c424884516ca2b44406885d03b20d9c6e080290fd2188c366c7ff0d9a1fda492cf611252155c7eb8f571fc20d5c63c892501363f7a7f0ce531ecd3f7e46688cb166a2aa426e8a3713822cf44ed4925924a0aca7eeca6514562a1461c8a4d1da22e745848b749fb73b6c7ac4fd98d92313a7ebc73514113ece59e8fb3108d2cf60d78b3c98c329c45278a7f14ce31845164fd5851a2252492c28b051a24927b3c7351381252676c8765129217fc7ae8553105e3d9a7e9c58d0a953f461b18d4a9adf36bc6b7876c9f9f1e2c5e38f8e9f13297c4fc8f89141d3e4e1438d491cd93e1e7e58a849a031dc46808f8685a302044bc82d09a031b4c7e44bdd9a022f744fe468594023e4c3424241848228127e5ca011f9623ea7e6ca0313f2156c4f94fcb86c6285a7e4c9fb06c628427e3c36913dd3b467688a849f8b164c7e2855097bb2fe44ff48f397ba313c50188f313f13f160a385e49f870494640405388d6014a7e0c26d047136fe16f8dbe8d6b00cc01a86b480a311ac0284fbf8b0227d26b7cd6f14293ef614382ed05593eee0948c809f7311ac2c7854a9ecf04a47b34ef194d6289c6a28ef108613ede2a785530b420f9a4a4c3f51939087e38a821f0e19144e4d289c112922822282c505149a28f428389b28a0b1414518851313492e8661c8a2b14ca29bc5268ba114f93ed60048111040201726ddc9d913c227742608dba999b04a46664fb395a2144240bc817115d3ec64ec8b7513c536ee4ec8dbb13c51e863d089629f5f28dc5188a3519322872694c0a51eb1260e69489829f533ea44ed4fad88ce32727d5c08d00653ea61af8a089e5f156c52f4ea58d1609443484d219a421b244f38cf713fd34864fd8cf713c526063798d2084031bcc100868c85ef0a4c75241b7930206dc16582d305ee3cba7d3c4ab07cd3e964f7836913a9356e6ad8314841317ec104868c97bb286c5058bdd141d))) (q (q (ReplayFast.packedGroup 6 0x15542418d970e8f2e04196824f042102166f3873080f317bc2f8803280a729bc5f18a7680a308a432a808500a201e411487831db21ee4029875b12523acc3c38fa70dea008c5ac860d0cae19645b5828300262434112c00d022a1552042c0531db2159c1148747010a0f742b6805107be15544bf801102322d1c546814700de01c40098929091a155c03c863d0ca61df463e8003193a1f7c75686bf0dfe2ac411283c9181a0b54768873f1e0a3d5c4658b250e6a2a8c4ed474780a63b6449483490ace15b4114848d0c1a194c32b8bcb07ee1f7c0088c5a8e3f28bc5348e2f150108a6028807904521c7c41680530e3e3aec0428051045215b41ef8555091a198412c8669002204640378283002601c4494860d0bfe3f9410b8f4a8e3f08a475d808507be0144029848d00f21c7c21f8f7a843308640e2471f80a61234028860d1d7602141ef83dd07e208a4330871f0cd2004c00885ff00f218f42aa812b12fe046402e857b00e201bc0a38fe5038a085c40b87d50bc61d1c1e6822f07a1205e0c7828304720cc457e8f651f9e3f9c39b8d0313e51c7e4cb84f50af61d1c09a8137056908a675d808507e20f741ef83d5002217fc02880530aae01e41f5863d1db215b42b3855502060464038806f045235547b08a8d0e3e1e0c3c387890d7e1bf47698ab103ea31e440b892d132229bc51e8a2b149a27a45328ba10806130461a8c9b0afe2b3a40bcf570e6a28dc5188a1d1f521c1c40b83188e3f1ed400142299d76021400880531db215b41ef80510aaa046403780710ace24a41f880130c1a17fc24688691e8e014c76c8ebb010a183400983df125200442b680510aaa0464037871f0c8a2ac411487608e3f183410b848d193a1c7c0014a27993a3dca434c947157619cc7f2827512191f9668182408d4327f450289fb13de2e644ea45cb9386291c60a89dc8b8b28d42608a1c89a3365c1448924894727040d789da850b387414482272011080e513852114c1071e50c8a7114f22e644f54109806e00cc27d405180a219540e3807900a604243c48051087e12343308669000615ec6648057026204dc48241c780a20424029848d0cc2080c03c85ff0c1a19a40e38bda84073b7412c85c6838f004c3c485450ace17142b4858f0b963c940c7805d1fca15dc0e3410980a2199c101859f0b3616742c680510212014c2a385450afa12342ab80790c7a0fdc2ff860d0caa19a40068fe5050a24a412c84a318f20f3c26885e994e6274c53d8a1b13da28147908ad3167913461e7900711ce23ac4228bb3187e03c47ad8c1307c3270451b89db035e1a821e7c9cd14da279c0d78ee2850b19a432a863d0af604d409b8c3b18f20ad418084d084d70cf4195420380a2080c13587b3000509e64f889f913e630d44fd426b80a6123403c8051040610fc2bd8137026a168c2d081090a8a15f41f5863d0bfe183432a866717b600347528c7904d509b63f5810484d732fc41c8285056909663e48b048407014c12c85671252080c1f0801319e60424028848d0c1a19543348bbd04d6085c3eb82831e9509ae02982590a8e01e4577420380a6151c03c820284b3042402880530a8a15f424680790bfe1954333825919ea33cc3458d3707ed080e04282031bba0a5c59b425980a2199c33486550bfe042402985450afa123403c863d0b8a15a42c785930b92172c1fb805d1fca003400989210aee3fe44738bb31ed609ac0e38b731fce1cdc7d48e38838f09b440883cf038e08a412c426b8cd238ea084c66100a103c64f889bf144a276459e8a0680a301442ce807900a63b644948feb202a04242b3856d091a0f841ee80110c1a0fc4078826b000632747e087de84d70944126863a81e318343398f4704d62aec11c824d1d720bf443480a901e20f22137c7351475014676c80510f12000a10ac5a10b4638fc00641cd8f562852028c10900a63b642b3892900a23fac1f083dd0afa155c03c83eb0c1a0fc410a85a10b4600340e686f71c7e18ec3ad8219849a402a0e6ca8d039a299451e8a4d14de29f461a8a2a839b1cd451d8a39143a28d451881cd146d08560298ed90ace04247a380510212014c76c856719e6404c03c848d1fd6004c1ee83f1042a085c3068929157608e413a867318fa3ab210ac9290a8e0852084c0531db2159c1378109128e1e52084c05104de01e402985471db224a47f58279202a128c11d82190ace15f42ab863d07e2194c4a385e9125a25844c88a65147a2a145378a2b142e340428a8b9311d630fc3f28ceb021216fa2f4c6531db2251c3328feb07e2014403c80530a8e24a413c90150946159c2be863d0bd234044738735173e270450e8a351412148472945e984de3c0a251c34915bd09e613780531db2159c49480511fd6151c24680790bd21e243ca8abb04f20f3c2518d9884df014c76c856712523fac2d085a30f6a3ca400686e904dd33161438f728bd32a342be863d07e219943298947042a3cfc4658f871fc23f5a10ac349170101467f583e10026014c2a2857d091a155c03c8a9b1562014475286bf1e4a405400685a30296085463b8057045208942bd85e9181b2a3431e83f1161a1df43ef83c905aa3c143b688e711d62e7c61f873f198a16f453e84c1145517a66068760842b08144948ed884070a54101832e80a73fac00883df07c2) (ReplayFast.packedGroup 6 0x3b6a5c9c555026a2e4a672c24f06512f7e22d855097873244160432783fe0c9a5d0c00d1ba5117622e81be96fb30ac46d4b3b8522395258bc06d08e12bce00985f91d292b9e14b8ba115e60022555c5f908da1b7436f822492a30a2458b805c90f7045c14b8ba116c60cbc2cf820b001117ee2fd82951675215614b8ba08db31b64204862080fb0a246cb867a80f701ec03e83b2901300246bc467b86520c9c089867a8d0b17e44a8467b840a0172293c9291ce111762338492828f051c092c12502e90786627826715ce23a20eece9f134a149c50e41419cde0d6c7de405380a63c12042c14108b9014e76c80530f122afc3ca8909077a3a62029c2291db2014c35285ed0c2e02140ee81e106a211760d189291b3907863528aab028308cc35285ed033632742338c7680a73b64029845d028229dc0ee8a01010a29bc0298f810c7a285c1b18c4f11ce23a44768bb3117e1fec40481a5050e07840d08f6d18f22b7459c85ef1f55078650b8a7d1db208a431e8673139e099c38787150d2a12d45558331193a0eb41d8856b09260b54171815b0ebe118c75a89b30fbe066c155853701f602f444a414180a6077476c8229050e11740a082ed03420ac47de8359193a2d842b586170bde17c47cb8fab08c2078459c8b510105117614382eb06a20ab4305842f834624a43b2414180a60a1c0a088ed0ff6339404281dd1db22aac1988735138228ec4f98fd1141105060ee80851f021cd44f98c4f1411041646688d3116622fc33b8a7514c235143864053810a3e040ee8ed9045218f40a08a6f14fa28043428a7713d20dbc3358aa3145623ec47388e511d22ecc41388b3117e014c3118855097a0ff420081b3020a1a545b08c750cee15b4260845b04073f4c5324105834229f44c88961125a185c3978de701121fac43d845d0cee1a6c08283170662397c5554141810a3e040ee8ed9045218f433d866b02821a545b086b90ada0d645e582031ed21f3c093854f0afa2f7413788e9117e1cd42e2870c84073e0410188e717661cd451b8a3b13e628744ed8a091f52188463a82db085e24ea0a0c1a10c2e1cbc0a082fd17bd05060d086170be217bc7c0820311ce23944228bb3104e2aac1988735146e1884311873513e628744ed8a0912f6244c46d8c8707fa100416d8da3011205040164aab8eca2f2c2b387de8cf702147c081dd0c7a1cd44f989db138228dc33d8bc718291a8616a8e0f1a3119ee7c08aa31a1e276a23dc9ff1546279a101cc830d4107760428ed903ba1a5435285fd16c21ae43058f81022615b41a58bcb051238845778cc3065a0d741e08f1503ea1f7c23d800b0b1e154422d820314de29dc33e83350cf511ee2c9854e84073e0410188e5116619ec784420384063fe219ac8b511d1080e2be854e810b3b6411486af03ba02142f681db8c2e068c0cd892918ee3eb46ce40859db2242435781dd128e198c332863d010a1cd451b81db16fa080c3698a38840718f43328663128e080c4848d010e7e0b5469b4203937627bc67e8e5283b73ca40ed86d313962794509820320062cf4555873e83b7320c4738bb30946188a042ced912121abc0ee89470cc6199431e892d12c226445378a01139e28ac50b8a7714ca3f2c1b186d30cfa239c47588ed106e21145d98c3f0ff62cf402988091b7a27a41fe81a5050e2df469b8bc30352021416a857d1366022401d88e102ca1fac0ed833508f61fba5becb7d1871340646988cb15a22c946278d01141e15f42c08bc314153ca671c8bc70d412426357856712113c7e2f6846d181a2e44771c5550256321275dcc15139d35362f68c7896fb13fc63c8b7d1a9a3adc2f785f101923c9a5fdc1a10bda2fec30b4eb5850e185c15885ef0be23f6a5e1cc7917862b7a721c60b0d4e04ca71dc60b0d4e32147398e0f814e0ad2221c4fd088613da6a6c58d16fb13fc27a8d4d09ee10545be854b0aaa15a44bf4dd798ae231a6ccca4d0a0628f269bc28718f217bc2f886011fb63aba67ec8cb164a234c56889f113f627f43698be30e0e1db41fc89f50afa2b7c63c42298c1208a267ac7710eda375c3648ff299cb17f43984ccd9f021dba64dd00515092c465168a1d0ab6288a4c2cce5159116564c28aa68683168458841dd80a23b640ee85ed19350b0e161875e83bb333430085f10bde1cbc2ca8ed919ea0d04494834917961f7c02381dd022e0f046ee4cf58ace396a5bdc38d0716002a2cacf05199a18042f885ef1db208844a387950cc618f42ca8de7022e01d45778fab01460d742a18eb711f5165666686010e5e3b6411089470f2a198c332863d1cb60d1c03a82ad0a360b5439f88cb164a16542be85471c862bba2cac5f10bde1e542ca806d022e028c577855506220d7420a8e9d16f51656602856b187a205c2ca4ccd9db2014464dcc5b0c2d2dee5928b7b1dea19f47bb46d1852e1b4262dce5b034624a2606c46d07d21a2c2578fe48efb0a2408b877d15912f6e2a7854b0226118c02e4ba1822e2b246ee83290aaa2dcc09b8b93890615ea4adc2ff1d6912ee00484ba8dbf1b7c4ad4b738aca3d52582c41509f90fee006897907f51b7623586dd0d152b7e74e8816930b11a4036490d88d20032434c05b1309146e80785170a3520b64e38a611a8e27822cac5ef0be2165446f85811141205e03c84fc8efb)) (q (ReplayFast.packedGroup 6 0x18f400c86bf1e96041433986d51746153c2a5877908b612ac49c895d151a0f243b280fd0d2a2d8430582870d423d5c39f88cd119622cc5548677135d0f266ea81031f7604a44bf82d31eae2a3c1e4495d8a96153c72a895d050e03f24e5c9ff13762ff44f746d5800e3b640ed822900323d2c494856b0d76068c36a410580a63b6400381db131a08a400c8f4b0d7e3d8431e866b0a36272c5d1854f0a961de40818dd508b612ac37e8939049607a429e8e8b0342318c3978fbb1f86185c78286951cd6041439f4c638a363d1c7308e6b0e7e234c5688c63151f1cd47d441e98cd6014c2a584150a9e3cfc78d897f0a8603bc076812903d2182c3b249cb800e3b640ed822900323d2c494856b0d76067c36ac6170e5e17bc0f385551baa392a0f3c4ab08e1006676c8053000e076c0ef81e700321b544e540fd8eca2d8430580fc9397153c081898d151e3d8431e878706ba2d441cc8dd507920a2c1468fbb190201ac3b283d50c161a8439f88d311962b445548f57135e272c585ca6d160728544f38b3d1399272e5818f40935f29ac50989e5167a272a1e4c63d0e6218047238b0b06621cfc46688d7104e1fec18b83c89223004c7c6890c8dab3b640f3854f00a6076c2a58fb71f82243436a87310bfa1d94488800908c2327236acc810b12016423843c993fe26ec6a589ee8033014c0f3854b08b63b642a7800703b626340ef83c900321e1a07ec1270565006633582290c7a001c0298f61151e040c29e81a11d7e0d745a883991baa3d1c397828b051a3eec30b806b01fa1a541ea8e6b0e7e234c46588d515a22aa44128c6300321b544d789e48dab232c55488d315a204147df86d51e831cd47a049af94922b1c4d74f479cc20acc73583310e7e2334469882715a20c5c6314ee394c205944d74c6393f627fc4f889fd1bde27d21e4cfb71baa0c460d08f6c83cf001c76c81db00a63d8411489290d76079c10b83570346185c39785ef0be225343c382b306223e4c0518068842f24a435d856d0ad63d847db8fc10efe3d8c141875b1f6a085c2c48c6283cf24a435d8229033e185c3bf87870eb63df410b81e71299077e0298f6111a23d1c0ef854f0a96375479f8ee312fe322c1da812912ba1d9420a860b1e3603bc15a41df80a63d1c4688f610ad615b40ef8673088625fc2aa8ee319160f22771c8d11f820324163890d15ba00ca0efc77f0eb61d5c2b5892911a23d84114866b033e185c7e28f7d0e5e17c47718adf042e3cd40f381df09e20b3a4c6c5670f6e2e8a4aec44312fe024c02c8d7b081e11c236ac98d12ba29b450a89e70daa31ba7dfca470d82292a7a0ca3714623efc7a04fc592521dfc4688f470eae3e4a7a0ca37129625ec5188c4513b5322e0388f408793110c1e48531191603327e0c3950f0d3efe2048c209e8f3d1c4684fb7872e1e1a7dac071002211a408c855483b73b6435285ed0452076a119c233025201727d6c7b917713e860df84670d153e4e7be83989f1324a43ad819d1f793e1e17780ce97372e6c7914f7b895e12ac1f4806c9e9701c403786fc8f871f0c6e34681990a1a042b48f4a99c31bc46704f4b821a15426b0c4af1ac13c560498c8b0aaa120c2a74ee38bde30142388d5488a315042284ec1972221a4614c46d17223b8c579494d8e5e30a235bc5ed0d6d08261048fb500d5083e2f6807308d62534349820f03161cc24a6c46b1299085e6b38617042e08e2484c9090f052fae3c182571e95242612b8f4708862bac6b089788e53119c76043c988863c6c4bf840f17d508be1c3838912c5008e13a83c8800f014c39480070cc6014c01185a10b22203c3748ed90d5e1ed45f38be9125215ac1178f148047001c5008663145619944e78a6f00a63b643da8f61182e2b6c50b8a4d0046100c4844dff9ef629ba58dc4031f65008e58d8023072e12ea58dc395004524267d989e8800f014c00387298ae23b6236ec39310aa01a2285c5ed0db9001e0298007099f1abc5f38be906ae24a2003c053099e198c332863d0b22167428585a30b4215f43998a7113a228b44b18a4f08061ba4394800713d6144416f8ad116351ca628589d114320b9439f88cb0fe63e7a267c6630452014c76c86af12121ed40b38be717d22b6c494856b0ada08bc11984cf0c2e1ca42f786e900463d8c2388dfe9f0b120c2aa4f7f89460aec4ed4e478c023e842a742178be2085a6f6c5ed1e161ade34683ef0c2d15c63da857112521adc6f6469f849e1a7c2a28e4682cf1ed436d413f827e059a7bdcb3d13d13d561cb8395068212ea60bc59d182e3d527bbc8690ef9305e74c84430682008c3748c169ee727ec4fa8b7513e13d8e7c2800d17d53d562ce8e990682008c3748f4707f53d461ca87809e970e5c4b14f478b3a054c0a785551e7f110c5824f298b2215a40b885e48bf70e442fd806a8db71b6c3bf4f15899e1ca2344c1170d121b4274fc68d0e5e0cba160caa9058103f61818e9f01f93c1618181011d3f079415a4e998b3a1dfa74ac3890b461e1272fc3931e26003400488da9257239c422892690c7218c33e45258d5615b449587628a3f149428f8a349cab153c22180931221394e494875704ea0f2a68ccfbf1f11109e2308463084d343e1ae8e3c98ab31546294d019ce60f2267eca7f14323f64501412f825a04bc1574ca7994e) (q (ReplayFast.packedGroup 6 0x3bc4099416f8cd227443338a2d045218f474a85ed1432099c6a689eb035e2cf416b8847117e2d940e981d9032200ec30b89b50d2a32145e9816e8117078400386670452391c313820f073a0adc21f87bd0efe25b425284ab191611447948301011639cc02e854b129a068c2ed8cdd0c2d0e7600389090e82076a15bc0070cce391c15b42139472084c50e420f8c4e078400386690cce08a42f6820f12ba10fc3de877f0de61bc421286850b4e10fc1ae83a51c2e1f0c78e800b00123a446bc8cf1073a219a107c5ed0c4e07840038667041e242476087310a663ac41c08b871639083e31381e1000e199c1148e471cd6083c37986f1084a1a145b887891d9e1e943c183891ba52dc60f08e470c4e001c114866916e233f639b8b9a841f001c3bf8743041d2c864e389e11bb6283a107c5ed000e199c114877f0f0e083c3a08ded084a390c342828d051601ac5904b9b9c9627ca5b8c7bf16e21e0c3bf868507120e1c378800b00123d22313c0070cd20bc469b42b79cd6362c7738737042728d41098a3083c3001c3348e470c7a189c68981e1150e0adc7e78edd081a063a15bc1e1150e391c53f86c9000e19a44e88667145a28fc68982290c7a0bc41438d89187226d40278601034600ec28e8021019222dc15b8edd14ce13046e883f91bca28647c58eed19f907866898627000e19a43338e470c7a078407ec44b1f0237a42068997031e0fe453a8b9b0d2e30845688bb311d222f464180fc97372e6c4fe4de99dba3e0453a8d8b1e8a1a5c7c0873713b6171463a4d8b8e6e28e253aca75139a279c787847a83c3001c68986690cce391c17882871b1230e402781a30042032415b81e108950ade6c4828705e210342958f351d123a1c15741e1800e199c773863d1c8e001c33386690c4e0bc46898f811cd63b741438d89009e008406480331872068c30082b709be08a439b8a3513e628e44e08d8b0b8a078401d8523141237441fc8de5850e0bc427a83e90e8211a42318e9b00ba39cc09783cc9ba337943104d138c4e001c33486671c8e18f46e88a7f147e293c5168a8714f23dac7758503080622b440684e90156344c4f5844318da381c4da4d1385e20a1c6da80210f12344c0274dd18c4e001c3338e470c7a37442258e6b0f1a30326e8c44b1dce32f4735878d050e1cdc7f389f3147228c41ae83631b6a100c6e88a090156069404584ff1bd132f62258c271ffa32f4773c737143932f634b8f810e6e28d465e8a309b6b2bf45b381a506ba3c045594c27997e292c7798ee68c4f001c33486670452391c31e8d4d1d7a36d435b8a7f149e28b44e88a8713d632143648403035e3e443138bc3184e26d40b7c16f14cd3af62f689091e3e0e0439885331d622e1c27e4db5800e391c6a686690cce08a435b86a9190a36d45b98b9102de3af46308e790602390a75ec0070cce08a435b8c8502de35343348ebd0f1a3c1278ec9d71bae0c04788c28b009d3af64ff8a4b139a28a477089e7136206bc1b78bc282df0c1c29c80a702de3af26dace47000e08a435b860b190a1a9c6a686690cce18f476e8f051502294451789d314d227b478e84c1060239cc6da82b5014e26da782c0071a9a199c606c73716363b1a35bc5ed0c2e30340d1819b18ee11ac35b8c5700d51ade38086b69d7f2ecc3838a3098730bc461c4e958f7e1e0c3bf86f1045d39ae39b8a3a9cab28d43d28a3a9c9728ec4e089db1bb6282248fc7bf123d391e33080069c3722bc16e80b51c35355e2c08d3e978731b405a82dd17862242689c5391a592c662018b1898c70a1c74d8f9a9213242427b48f39f3a1b4c4794c399b1239b25dfca0913e628744ed8fb313812c6e7cc89f292bb14ac5df890989ea105400c48b194721b4c52044518aca11842a542c9908a2ecc1644443940628b44e88a19163627aa164c70701e109465048a1d13b62c6c4e041cd82ce073453e8a650f623eb450b41cd82ce09447d681cc84a31eb43d78a62839b073450740079db2001c3c4821f9796085c64e41db8efe076c3c142178d7215ac3af41e995b612ea0efcf4b1d29076e6b0896c8033152c6898554800f0064164801903b629dc0038a7d00a618f44c68f6114ca285c10b81cb0cd628ac0ef8f4b147a058c6b086fd12da24e4128824b0f0607a4494875b0eae067c11c41638a2a130453786c1132225844968a4d0e0e100c4568bb318e21fe461f88bd0b0615fc21b8715097a087c0b1825f1aae170a0efc01900a6001c0ed898d14ca29f410b866b145613040e58f61142e29bc53b86c1132224b431e88b103be293461c87070806229c4568bb3104e1fe461f88bd086e1c3425e821f02c61a542e185570a9e1d9408183311e21085e00c8053000e076c114863d0ce6085c7a58451121235842218f151bce04144ae44519e96273c7b08a17131a280453b8a7d151e11444b6893918f20a1c6f38f1505a5114625784ab094a152c2aa84510ada25fc08c8c81001e12861778020842f00644e780070ce6014c7b08a1703b626345008a77045229f431e81df151e3edc10b86a10a9e152c23485891baa1284253873108a218047a14a8f94de27a46ff8ad31e4122c61ae87868dab22c445c46a19f6e3f0425d43c9870e0e2425d410592521d5c0d1861681fb27ec4ff89fd0d82272a00cced900a6001c0ed898d1ec2) (ReplayFast.packedGroup 6 0x1cdc4314b8793c22cf44e3486393e628dc51a8a09134a290451c88b1066e0d8c627816510c623b417187fb13820ec455ac1a11569220e02780070e9e14cc3a587bf0f7632042f68d4d1baa3b043988b871d622c72211c4231639013e003804f110633ee3ea8b12988b28dc5188a41134a276c58d8a1d1382128c2018bc29107001c027830118821a044418edd188a29c451f8a67149e29fc5438ef7059214043b68c4d11ce28b448d80770156362c4f58b15050e33ec5b34d8b947e299c2808c031b6e26d2622c007009e220c39b8b4d86021a0476e8c41146e28d45188a4114761604364876d11ce246c6068a1d188a373c58a828700ca143427380ab169a33ee0108cd7877606847de4c459b6e28c42868cd69883066c70f4c0d8d92190475f4883800e2c1c02746e7891a1842340c7bf0e950f0e1e181f0809f001c0278c0d140629c45278a190d022a1c37382c9031e313c47388451852220c4f54c29976e2cf44da89d10a722cba373ca19149e29c43e886e71cba23cc516803f13d626d45c283a713a121de29c8876981b013c0038c0d11070bc41438e5d11061d3c11985d90a9d303602786811852063c39b844b181a28dc5cd8c358a6a2e2a614c0070fa21b9c72e88f3007e2e147a78b979cba00fc5c28737146e09445184b8583420c1470f81f303de09cc0e448f38a720c1c3a84681800e10fc3de877f1cba095c3408d8b0731220e29c8cfa824b179409285508d03001c3de87490a6a10fc3bf825703be0e642f686810c22184c7ae8c4090ef0c3c3a846e78fa2388a027c877140629c451f8a67149e2864280804f19c62a1c77b8f8b1b5e2c644738a2d108a246c27284070812220c37389ea910721dc533804f14e2293c5438ce3147e14047c58b19145a0bc41438065107308cc5c246e7932a259449888fd188a26d416a8db6809f21dc5388a4f000e1b9c664804f1072110c178828718f217b42f785f11b2a22dc0498020907329c453f8a2d0c82299c2608a3f149e140400381a111e629e47b588390d822ecc1f588bd0c321a54386404f999229fc5338a3f149e140450c8a03009e27ac4418b0986be059405a82d9176e2124422882510ba039473183b30072274412d8b9691e717b461448839bee26d2373cae90dd21b9c6c5896290ef3fa44418cbf10ee338c4798e8713e627e47e689f5140a27c44ff8581186923ce43b8883197e001c7258e8713f227d4502858111e62c247b94e87910621dc39b8e5399c632fc51a8a311412290450e83631631392e2f6869d1c8f18443098f5d1ba521de39b88769bf72ed43dd8dfa90ef220c00388771cba1eec51d8d4d04252efe0cd8af090ef28d450487a9000e2efc43b85ed173630a60d08dd915e21aa46144dd39d4a31061f78690977f27cc4678a31143a100c1098a3b177e1eec187874a9107001c6e9873711052e16620854e91072e1429d8882970b338c5208a31146a27cc5048363173a23ac61f85810a1a233c4d282f1050e05941198b850b7d374e6e98f449bef0c1c6db4dd39ba6001c6fb804f85e20a1c6db804f046635346ca4e438972170a70bcc8b0f0d37de6e987371bc932060f08007063e3654119872f051a320402c805702561af46fb854a9b2b153c2aa8869090615ec6ca86bd026a0abc397828d1bef3cec308431f80e23d2c3c3814f063e153c2aa886909061af423885ef0c2137a64d0835f1339379651d85a7119e376e1878db6919f3ea44ed8a09134a0b644674dd58bda3b041c04dd3800e2ba45da86e90dce14ec6e98d8b1099374e3dd80071cba1eec3c1835d000e1d2c16a8737119d362e3dd8783000e1d2c57486e710ee053c18f854f0aaa120c23885ef0e620a6c30a48cf946a28c450489db134a233c5d28bb69af314ac27b89970f7a25f269ac7d50a7234d25dbc2d9176d34de5cd8a369883155443484831b2a31042bd4b0594123ea469b89da91eb14bc1fd814f02a62c142aa435b8a5e0ed427b42b191ea27ca119cd57055e0ac41ad823291e7338c4794d57811e049c0544d4393a634cc4dc48f5947e29047d489c1134a28247bf8ba511e934de16c88ce984f28fc52089c1146226946ab8a0881173bdc7cf4007800e309c0458d198f66087a689c403098200ec6e84cdd94be1ec450841e78022079c2aa4c27800e022c3e1808b000e199c5b889090e82087a5e9c0c900412e8e62684030b0231ac1b18a0e96e3199c3eb86610b8e19a4114863d04ea247c61385e9056e3fcc4e48a5f1422350c1338f82856f3e042e38ffd056e239c8038c831a31247e35286b68707087c082875b129909d611485e284b324a42b6856b05f2096455d82751ca60f4c1c181768f3b290451a879d14111f0e3e3856717451e9616b8c068c4f1f1443789291051178e33482f102de31e2045c08b0bb73fa453845a794121e9c72544518faa14e40b9830d0bc601c47224425957a13721cec54f0a96105422442c994fe1b2454342b797660b242e5420f916633fa0f0c5f119d9077e3c1877f191625b20e9cf810d8229ea0b7c6010bfa3ad2045c0071c8e08a4333866903c2022c5018a7f147e28b40b7839d149e3dac2818403115a203427480ab03a6110c3df830103be1e0c3bf822f0956083c30085551baa3aba107c4ab154e155439881d9825632020e9c2f1050e247c010819b1bee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x219a659c30f177532c600588da995f1b0451c4bb58cda14ec5da4ca78916134a651c0651bc92fde33787248f5328243d48a3497a71da478642598ace0962513c287144d17fe0078bd282df17fc0b74bb18b3e3cda173c7ab05cd2e8e3318d728ab31e642ac4b69851a2e8a55dc6431e41074e38281d285270a4c751486f85262ec2414c7cb10de2474414493f8f9e24fc5b48aba8b2f1bac3de877f0b2217cc2cb878102ae020c31d8087049e1a4c785848517ed326615e80b9016e3b0a12ec07f04b9251664c894496331da48034ae7822e2b9a12cc7c904b1178e63e85e28a13142458c478f8f1e34fa632c2d71b99318e2048d8497a70a4c5e9416f8bd605ba61cc2eb18c51d1e144874697df1e646a745598a0215625f2c28919850416082821e97530dec808428580b60a125d1c0591a512dd60098eaa967f004c66c4a6b8b3a35524b7c50316e917ee37985fa83a7186c0e9431b86362e4248cc28b1cb1245e2fb8bee907317ac59f47ef8be22ea23f2c3130fc91fae2c68d788daf0bac48b450b895a3c5a11bc3df1231012e11b804a885b1a946be435b8dae06cc31142b78f6a3d5404e425f8d3a142a07ec5ed0d4a391a027c007009e03f40efc5ed0d4a021430940fd800e097c1db825f12de013c00380fd05f61d3c29d828718822c7c0d08021017a266207ec1df04be25bc02788390f8e1f243c480fd000e0d6c7c082b713f6248c4ab8987146e297c5088a4714da3f2477a8a6b13c6320c28088e711ca23ac48d8827187e3604272855919d602e405b854f02060c5c18c833303f207ec202c7ef085a10143f542b784be0c1c6db8007009e077c07e88390f121f243e3825f06b60c1c4b78b1f034226fc15b4b1f8a963d7430a86190e5e1ae4099471f8d2a327c0df467f860e30346db8a1c86b70c1c5288a7314f629a476f8a810d820d6c45e8427034237dc51786410806130438f8ca31ba1109e53985e90c86274a1adc307176619fc6db8a2e84bf25bc12f854f0a960d6c2138093133301e463c442789ee266427e425f92de013c41c87c701fa001c12f82f1050e1d3c2a7854b18f2355c23f8f39055e06843038c9d084e384249ac1a10041097e02788390f8e03f40ef825f17ca281212fc1df12de013c41c87c70f921e2407e87e504be3c3447388ed12361fec26c8ba3141629144d38b1f1cc60cc44e181a1060a24d25d1c1df01fa013c41c87c70f121f243f2825f1e1a239c48d84d9108a29d447687fb0a1a25bc0038ba30f8e1f244eb89e1133a398c2c089b918723ec25d1c91b108a1f1c3e48789194e26b45d18c64994f2edc05a8d81141d31963e489a113462cf44cd8c3983420c1449a89698eb2331c64e4935856a355c2a744d98a1a292c4d88ef31a61097e2868a51148224d44b489b7143629a454089ed013f05945db82d910922114412880d187e21740708c03075e0ecc26c809f0b060ccc12f8e4286b70d6c1ce4be58a1a27e44fa89ff133e27544fe8581196220ca58fca0b148a27744d382d911c129d65188a09134a2edc4ed496f809e20e400389290eb61d5c4b7830703462c7c309497581d200824b7c839009e1d5c3ad89290ad61f1c07e80070346184c30c872f0bde3be415682b307ee010c3a28d570aaa11fc1f3895d894e115a47ac52f165d220e299874e9073087c027421d950229b47c08a7483bf013c00387b30e9603f462a830105e2077a07ec627009d02566598a30809f001c0278095132e14ac6bc8b5b07f21d243a784f70f121f4416a80ab05e20c1407e85ed12ba329c39840fd9fbe3e0407e8c8311ce21146998dce81fb27ec4f789ff13aa26ec1b481af0c86319204ac0fd060203f402780071c3208743a284f709ea02544ba8909003235ac65384130b660f9a04ac0fd043a1d143c48e1905e2013c00387bb012a20e45018a19150e3e3c5e48dd4907303f410e87bb060a0c1c1788838812b3b0404a42b1856228d210ec0fd060a0bc402780070e9214bc4418cc911ea08744b78a71137e3cba4b7c883199203f418282f10e6e34da10ec0fd05e2087402748f58efe076c3c1896f0de623d2441c04f000e1d2429780fd060a0bc4725818319c6220c53889cd945a3cbc32489d09107001c07e82f1009e1d240c18305060e20e616a8fe9078f387c39b82b083071dfc3c183410dd223d204ac4f70bda1a743988613012a060c08440fd809e001c3a78c1b0e9614cc01f87891882220c41c87d317ca112c07e8a7114fe28b453c86411c460a1c1e38db518722f4c2788033034601e44e68611195e0fa2711cd8b1e5d03f67f48be501fa387e39b8a3497cb013c003874b10721f4c4418c1b1a9a0876760839d16d63af207ec883009e001c3a588390fa631043a78533183600fc27f844b1f0203f414383c7004226fc5e984f1006601e47358737043927367ae83f31ce601741578127026a154210ec9a5143a28e44e085c50d2e2f9445e88bb192622cc10e8d64878f06847de83c703e503f63a587d30e9e14cc60d803f1b1603f44dfc9bf0c9219044e649bf9452190c4df4d8b988206840f981ef04e2072241cc883009e001c3a587890e9e14cc60d803f0fba392c6c58a0314322a1c7968c4f11ce21146ea8287107137565388b851b2b27ac59e89d09b17001c0278c1b11061d2c3ee8e4b0f121d3c299803f1903) (ReplayFast.packedGroup 6 0x1ec45268a0114de25844c889e9013e18f400382290afa203c221823b1366075c4e7866b060628ac26a838302c629dc352845c813f28044f4835f0f6229344b0892d03be29dc1c289cf04f2027c4d9438594de190c54742798f6229bc0e581a10606310412f8041145619040b1425f83e607bc12381c884a3059416c8bb710820382117c54512521d5c4c041c5807a3b5a03bc5ed1b5500f601e8077146e1f5c05040778fae097c3eb822f12663b74027857d04f207145338a8714fe0b243b688e712362ecc03b80ab16ce2bf40d286230c86094466b89d0838b1cdc3eb81c5169909e63eb822f12663b74027857d04f2293c51f8a67126226545438a7f059227ac7c885010eda142463188e7145a246c5d980771806139405c80b7136a101c0168b770c46190c4e842799d9a08bc49987370fae3b7451a8a411476276c5a685b70cce239c6068a1c84bf34c44f9422f8fae013c2be85a10b4624cc13c83010d021f6c12f822f058b1cdc527422f8c7a13fc3df8bbb0cce1cdc11789eb13a23e7c5168781035e223420188aa84f31efc18083851c9e157c168425f8f7e1f6c1808cb1147e28ec1c387810de6092c10983d1079614ec74642519cba071631e86671a9a052e65e8eea807b013c2be803d12ae297c51b8923130e291c4fd8a110a02052c5368cdd038a33cc5398bff0e6e0d8c6d78a7111ce23ac4768845123630fc3fd8d8109ca156467580ab16ce278c05c80b704be272416b81a715160aec19981ab0809071651b87371a3229c20a5ca370c4e028639b8a70807b013c2be803d13ea27cc4fc89ef029602844ff87b1038a33cc5028bff0d922d9c0558d811236308a0e2c9f3009e16842d1884d072a393c12a87810f6634c20a5c9f513e627e428089ef12e6241c027857d13aa02844ff87b10296281436483690ee6239c48d8bb31b02300c7b984e5133e10242038b77159e26ec3218622829702844ff89d513de27d4027857d029634647e6414b93f21ec44f9850104f230dc6fb899e814327cc3138d30807b013c2be80a1029600f467985c717fe09440e28a511416292c7278b671b5e1b240d288e71766188c31e86410c86397450f89c30f3a1f720e2c04f007a33cc5ff83b905e2393c5b381c5001e0b1460080e90d3f09d43a743b9829600f40278cf317fe1a7c2e3857d05f2393c5b381a501560ee45348a0f1b5e239c48d8ce709fe139a1dcc0ab0b8e15f428084e7111a246c56888e71ade1cdc543879d145e19041dc479d82aa33cc4bc84a90b4e2ddc7c480d70aa51a7e2e38a1514c62a045b38363173a02ac473891b1b010946050814b007a171c027857d04a21a7c5288a0b13ba33d44738845167a097c4e1469f814200f40a5804f0afa1a7c3ce8a69141e278453189c7036a1e923cec69f009e02840a5803d04a21f942e3857d0a022dc40ef879d084e33d42848c6311ce23ac476884512362ecc61f87fb01e226bc6c084e51306007c20387e91bee1ea23f4c9bd1576275a3d4c96b19323bfa3ceca8116062f2467a469f8142052c01e825104bf0c140278cf316e2068462081c903d6245414082ad04621cbc6ec4251829600f4027857d0fba094440d825e8cff199c3a8403d9a3200f22d3c3051975110e6018c11176d00f602785a30b42052c2be803d0e6e293c533896314fe14041ca8e8b1c9e2d9c4e881a50156190c273888d15a22acc6a68a78807b332439b8a4f14ce26544b28a1912c629fc4f585010476075c4e884431f3e28b444688911236100c260864110e6324444d8c71086e17045db86cb007a057c646444394ce293c2808a7f0ce22e2c29d8b091369075e3218267167a0b5c4238849108a2d94568880d10ba1fa44a283671919052e027814b0c4e33cc5ff8ce308862d9c0558737149e299c5438f8b03ae01da221cce30afa094412f8b770e6e2a1c50c89eb13a231fc5e48b3c84bf1f946718737149e299c5438509145909462868737149e2a1c50c89eb189226d20a5c627029619846fd414b809e16842d1814b0f762d0c2be8bb50a1a1cdc5278a1913a227ac4da8d171679052e0a5897901022bf20a5c39519b105062218a4e8143013c2be8a0904a233cc3ce8a411b5e239c05086271476303450e8bff16e20504178828700ca393c5b38c41038a068460e4141908a19fc53a40a194122904027857d0f3a36bc4738a3f01421f7451d8c0d143a199c72e867f119d02863ce8a35009e19840a085ed1c961a7412f86110c2637642d683f507e2066c0d18c2702aa052c034805d060e14ec05080fa8283198451f879d146a169c178874f1ca636dc6138863034211340a088848b4f28fc5048a410afa1e746d788e7108a233c4ed8b3d13822ddc729425184a2346451f455f84aa1e02128c04f0b461684658857d04a21a7c2f68d4d147628c42d38de50cd2068465f8a1d0b8a3ebc30a84030c8222341f5855e8d3f28ec50483370f5228d41098a391946379436083951d16393c4e08513034a190c454885c84a328c43dd8cd916860e544678bb504a1127e34f849e9a6f17547224bf78d92190438348d984e62fda1f7c6a5085a0fbc346472b8e5623643924d318e6e280a694c2f5070a0b42658c009001a32c2107c45b041d33663dd86e90f012dde29d80410ce2347c2d6815502962dda663c6a51bd9330e004800d0016)) (q (ReplayFast.packedGroup 6 0x23242c088db0ab630da49ac2890efa045c6838747054e02620a5c2890eee052c009819b126e01647b78345022625445c08207074201c42388ee482971ddc0a585088eef015c0d189368a13365c02e81130e8d132605089230116198439d803d04ea3104411805b029617bc3a7853f0eee0fd426481a11c2234143be803682971ac4308814b0a11208e1448d971c420abc0d18d570e8d052e358814a8143248c04580d70cc21cec01e83070af2310435880a1146e28d45048a411472276c41188e71766142430c81a11bee128c50e84031755142624083f3091a2df2050c73b007a09d40508737150d0286045873b007a1984183892301ae09d441f82890e9e37dc27f8935014210be39b8a66814316044a380a10b0210bc50989bd128a281a217c3690a1210ba4a3c9e513c626e44ec89458da6192469e49358cc206845c280f51cc1052e308848107e612346158df881af198439d803d05120bc4620874f151217bc0a5853f0eee06840d186070086008406b80790e8e1df46cb8d050992114a3bbce21077f1ac41fa8884829719841788c41151217bc144814b03421ddc010414b8af21ac433082f118823d0c44280a3091a2cdc1df408b924620fc39d803d04ea1f740a58935128a3bbc0e9808b146a282451d8a39138228fc2c086970c86099c61841d394362a1c5408a7b13da274c79981d31203190c55d88a517f9022e3ee8935128a022c50789e106d225ac4804945860a1e92045c5811632239c48d893501151e966c3874a811716042868dcf0116300c3d289a0926b1f741838d271dd61cdc51b82131475052e72e863d0cce052a491c73b18d200f2480ca69036a26ac4808bd28af30c1c164445f8bda1a9c2338ea51fca30b45de845f0aaa045c2bc481b8cd20c146f147a58a02160461b873713690b261448d971c420abc0d180a700b9022e28087dd1292156c50c82c91dee1e94473891b1be6022c40d89b484eb0a2410f83470bf622a413a88ab0eae15ac2b6892918b6249471081170da21d0c57781ff11fb3dd430c48ab868e396c5b086b90d76044c4a88aef17ca081c56583a084eb22a41a3828905e209d462082ad18b62d840898be4915317b43528c5b0c2e0144309432b8a920caa431c6411c5d20ee65f80650a1916e62ab83ad07660cc42dc883b0ec921066ee8210907f338c31385c68f5313043d4482b851e0b2a3f1c9eb00ca28b23d4cab90e291e965438ef7191d1e7620386208eef02f403c47518cc201da350c5a307261e0a33fca3f0d2a1a5c51c85ed08fa338422e853b196117ee3d985db979616de10b8e368abb2bfc3dd834108ba32c42d1878282c315740b085be8abf0a3c5fa4545872614ea23ec47d052e045c715453b822a0834266c06f0b461b74112c46d044911f6379820b0bf617e4236869286470c8c347445d8722397a166c5350cfd073e18087d51b960a1c74d82cb0ba2073c1684141828227cc12f8d3084f30b5c5c1414184be05042ed425f8f8e087a0a0c25f009e16442be8141031e35bc473891b176609e4178809f059a10bc4b782c4885f1cdc51644059eba3f92166ca3114762fdc50e42798282013c2be825f0b22063c6b788e7108a09e416682c486c319a46ec42cd831e35bc473891b108a25bc39b8dcf143228b43338c2884f328fc53a8b9b0a722f820a0c04f0b1e1f4433088f31cba09e45cb803f170a050213cc7d10a6a13343a88e191bbd097e02785910895027e29a8bd6807b00f412f8a85149a29bc51e8a01151a027c13c8c631da2014c5328ed9128e0d440ef8a7d14ee3fe462688e71456211448d8bb31b0202ac166828705d60ab46208934859b29bc2728407132224b44f4836f18062aec56782bb1366273c16a80411b1509e65428a6516961e644a38a7c84bf027c01e81c4845f068433586151882378c1f88fd4838b3d8476c409f807a280404f8a4d142e2a140298ed114de28f4546879518c60d8c7ee8daf11ce211448d84e5080e058c14383f914ca360405588eb187e1cdc541821f0fbe1abc0e2820f0be212845468a65136615040218165107d083e3578613174610ba0e2c21f1f1206844b4876482c70d8c51e8a6f132224b44f48dff11fa32644e789b305aa0104083c1a11882097a059c6a5010a077c1148616813f00f450b8a8d14ca28045378961132224b45268a3d038a2a0c2678a7d043e027c0b189cf041e15f4407877b0eee08ec13c82ef136602cc53b85ed0d4a08bc7d040b38c861b040838c71016602bc2048407153a201c41581fb1b7a371423c4279850e25844c8892d059a02ac6a6810714ed083e01e8a3d151a071454184cf14fa29bc50b809f02c6273c3218a65149a001c0ef8a770d8209e417789b30086083c6898a2a841f0bbc2a08a77050e285c53284cf14fa1ec45378361041e0a941dcc765070b1814398420f8d82190c10f89690eca0acc34a8d5717fa154410788ba86c30a1c10f84cf0ad615b4494875b03463314159808f03ce1554350847f12b909e61438c41004209e4176c0bd00f21cc213cce6d01ae068c0a2c9290a9d041e36082670c861ec463884e7080e223448d88bf15a2226c5fe8715035a36f4675847d0d36200c25c87e302be0d84083814482c7087c0d082ed1f123ef464e875902c6203c0ebc77b1d15058e003861907ea2c7a04fca6514fa) (ReplayFast.packedGroup 6 0x3dfc3f4840507f220fc5d58643133606d428c81650b821c2c1d9440588ae115424384d284471b244f9884d13f227bc11d822285631a7c13a85c7009e15f43b988e7108a1df407889730062040447488bf11da1fec5d9891f0d92135416a84050ffa08a448082b1131e1a5435b8910880b09d43be81010b8e013c2be869f0ee623b43fd891f09aa0b5436488e7108a03c44b9803111d222fc2cd84ed0e8a087c158898f0d2a1014488c7371f9d10164b98cef0bda1014488498f93961c342608b2114cd1ff636480f112e6171c3a487dd03be3d6c71c89af10c62f8c3f4826707f21ff248fca5f14223f244e48e6313591356080803104ea1a7c3be85c7009e15f43b988e7108a23a445f8f1101e225cc4758c3f17661b2426a822912021f743a684ed122233f47e749118bda1a1435b87311bae1a5414689cb10a22cf4464490184521b2407889730b8e087c48f87411eb638e44d7886317c61fa413383f912d61ff63fe8d4289ab25cc2e3874f0e9613fc3ee81df12023d6c3f484c10b8238c40b2899a87372c2c4ff41019bee1df434f82750b8e04041c1cfdf1502109c10ec5ed0165040634f82750efa171c027857d0ee6239c42280f111d222fc5d98973008a135401885330736167c48183070fba1d3c11481e1123e0e0c10e85771f023d6c260870d0e2a1a5412d8765037e0d641ab849302f224440808fab01fd1df6018877d130f14bc5c54981857a34cc7e347739a4231fc7d28772861f0c3c441477d8d3e1df44abc03f120d250e50489a505b2276a483c669060a041a480c90114251df6018853306d70c3c6734223920e250c4dd899f0c86099c5fe8e6302ca14640b0871504460dac25c469f806209d4027859f0b361a7c277877d15f91a7e178869e924727c471889ba8f4b13bc59c877d81062d9a1e7c2fb110509d62e3803118d209d449184ff0a6614bc22587a512ae0a240f08731042625742be8cf511ce23a44758bb3117e30fc4b9878b1d961be47ad844b12e61e2c76583cf1a1225c40b28a37147217143be4973937e29b44e4864f144925c61e7878b0ab61dea4aec0311eee0e724abc2750fba25261828bba8f4b0a3c01889230a5e14cc27f82750fba31a454485ef0be21e94064894705e200824a3c2f9177525161da89378aaa263c2a74923924631a413a87dd0b8e00c43a4874d0c7a199c33482d5089624dc2be808b11ce23a44768bb3117e1fec3c58f5b1d961be41b4828903c2240c3988d090bde180475b81651f5637aa49bc0310e92199c27a84f7082a155448183b4924709d4685490586ba19f2480ca611dc635142e048a186d220fa2afc59b0b3e13bc040855e91171a543ac8aac90cb166c2cf800b17610e2e147838b12e120fe7808be28fc715b44948b6b16c2067c30c47a58b8e21e44508015111e232442b806d00d601a4432886707f60594260857d0efb17045e68cac8117022c7f9808b195a3fda3bdcc131b7e289237cca11137a3bec50946dd8ada24a45b08cce8cff13d427b83e30cf70ed42aa455d89ea10542a54525852e03241c5838d01020b3a264c28f1b12031417d8d490b362dec010433b8a4a0b0a195c75b1c6e119c61542c5806600d4167424d8a6636240628a890b36301427c40d786563de2018c0d700621f5c7f840d7806224cc01883010e7600f4144833b055e33a40d18ca101ae1efc3ed837f120a03cc3d240d780620c0439d803d05120cec1578ce90346066c65087d71dba0b143a38d57049a28dc51a8a3b1472270406b8a410c8601942c084a30fe9093601887d70e7600f46508ce90336068c180828906760abc1628747022e355c39b8edd14e228fc5338931150e3bdc4ca8a7f14f2274445b8501189a318c126864307aa1f8c56787f4858b0cec144845f0cf6017437c837d06f604d4162842f92c61cdc65842c588d6154a126c88b1959074e1868db6806300c451881d3058907ae0d08ef883a71cec13a803c8297074c539408b9f021dca018c73b007a09d404580310aba2bfc3dd8341187617bc2f881eb0012052a0f5c5a30db9052e2f885ef1bf103463588c9e8063022c39d803d04ea3324634814b099217bc2f880d10062199c33480d7042610bc66482130be20a2475782ad01460d0c3be857d1e0d03460a5873b007a022c6348275199206840688a37141228ec51c89db0cfe27043608900806317c42f7873b007a09d4664803103d60934217c307126a016c4348c2b159212a4238424d8be217bc39d803d05123abc1568e210e9e028c1a1853f0efa0fd46828619091638420f5c11705123be41828bbb06861df42d085a30ef600241978245049a07aa018c5f10bde00c401a8213060a07ba068c4c90be2052c39d803d011631a413a8cc90342084c068842e842717c42f78d69002a21e445b88511192084c42b40d18a02068c39d803d0512045c3be87470afa168c1558099015603442738df7111a2b4439b8f6a89931cec61d803c87db016402b86bc84271b0434b890082971cec01e808b18d20a24178838f07da2d9c0a585ef0be201e47d58117050a384c197414b8e762a2401e40d7946e28ec1098a3e814317b4544408b8e7600f413a8289107e248c045866101ae028428684c9029617c449b8117126a377435981a310d20d0c5a88f7d130924de2f885ef1ad2223c43288b71142))) (q (q (ReplayFast.packedGroup 6 0xc9617c89470b9e339a07fc02702ea164c29c836b008a03fc48183071a6d09ae3e385b70ec503fe29c8d2d05f6175407f80bd00f22a2212cc2350c22121402e417584b2009c0ba87d519a201141358565064a0de422883011e22208a192c02704d62dcc2b485650062215413d426b804e05d43ea8cd112e60964018826b06ba0df41bc837b159201342a5890d1e7909ae564802702ea1f54668897304b200c4135804d0a9630ec22d85ef1ad221e445b801510ae223c42886c10d2e351c6e2867684d72b241614259804e05d412c845f0bda15a45b98c85040a336c7bc854904d50c7e01382f38aca15a45b9827b834613420bac0270062063c13d8175004e09ec018818f10aa013416182f286170d7443c8867002a215c46f888f0806190441f42f385e617bc61d42f390f2219c00a885711be232444788c70806190445042c3809a0a3c54485ef00f23a9a13dc027006217b413d856916e632147bc820519b60134235854908da3a7c42a806b0e0109ee013825997222b242f68fb90a9e39c402685b3064a1aa472042358c2a08d430842259f020ea20e9c183022a21541068068830701bc038822482eb0d747f34081822a153a018c7c70ace2fb41618063069638dc2458ae30bca177c7f6853902e9009e01880810b3a013c013852f1e3613dc209840f12fa1ecc3dd81d312f20e4442a804d0065009e01880810b3a013c70280270f76305c0c1874884470dfc3c141d380e22b341c9853b1e95009e01880810b3a013c2fd804d1992074c111825904f6009c26683fa84f700c4040859d009e17ec3b98c3a804f16cc013832116c509662fd859d072211f442a8229842630ea111c0310102167402781d3009a17ec334830f04ea00fc111822900e6072411687451d3212ac2578486845316741fd839111a21e0c49c824b183d088e0268071099a0c7a0e9c04d0bf616741c78a8910aa2b7c2f78036836b01041fc8404810304040188229020224cc0da82230062013c2be81010fae02040e9839c8103040401881b5009e167c2cd82f5010217fc61c85ef18f1020617a8ce719a219a429984ef007e0bcc16880810785088e0188101044608a61808c1a844706d4018855f006217b43988d4d020206d4027859f0b36088c1808cef051a096411486b7190a182c1a782b5026a3e5c236806b074609ea12cc031020206d40278c330bda1cc412c828d19de0c042cd874f09da0c2c035846d0d0a3f941f9860f1ce60ad46d08f968617167c2cd842e84b30c0444182291c761ada111c1010062074e1858ce70a66255a0dac03104b2167c2cd8223036a04042978c1b009a074c33384d50e920a5c08b8009078a0e3212cc031044614bc63481b50202074c1c14223820206d4111825918d20e2c2be8933073b3b744b9844b1ff2239c47488eb176622fc61f8f5b0f163b2c4b883e08717096401881b5073a21a46348101009a30ec2f78033022e21542aa837b0906084419e86d0852b124435e4033806e00cc27e41098a5e13d427b8413081e0a540848fab10f60dec573427b8e0200344af8f270e820f2a12cc7d70201088e6508100836b00c40c2803102020bd45b780cb06f21bec415828f1a92115c1c58b3b01021ad423484190aaa152c08982590af61224246849109661a142bb87d304f619bc3964101836a013c2be81010062189c1df82230cc2157c1db83c714be284453989c9135a27ec3c78a70878f338c34f82d5078e2a1c3368bc919f11a7e021866119c6306c64089cc8cf727e45c38a0e8cdb280c6ca8a188abf19842f6869d1c961cc4309852f05362f5a111c3bf020200c43378b2f04460c14297803f020d0efe0808031036a013c2cf859b077e0a1c178866118821d3c2778020877f19bc3d28b2e844719bc18741b5820206d433680310a5e1d3c1118289077e1cc2264c289124a044c1c643bf860e0a2429785ed03c217bc1c18f270b36167c08b8009071a365c15283be871b33941964223806206d429781010cda13820dac1010abe112c080855f0446132401881b5030a0a243988ce3071909f63968723049609f21c6c70b0bde17c43b9857d071a239c4758bb3187e19ec50889d7140e26f432486f88cf71a7c3be86df146e28e44e0867b13b51df652f89c70c9220b236fc2b10ab61b7c2df81651dc626b433d899c8ee717c42f7803112ba00dc40b469f90ce1a7c2be895c8e1729c450c89d1145a3cb453c89eb0c9230541b48f00844700c411181008dbf26e45ea899a8d3f288c58889d913460ac45ea44c980620404299830719290616144873109920bc42ff8e6d030a17bc162467f8bde17c446d467b8c92351a2afc7c5058637842b68ad48a4b032c4bc44d59666033465444878892155214ac2951b4d115e17c838b10ca0be41c5855e836b00c44c381b4871b40047f98770870713d427b867f08262512158c2b1143a14644d142b18a2a148c4d2427589ea13dc20a867a844717b43a8869d1eba1b7c7fd85550aa640545b541b58202189c01881b50cde0c3c01f8b84836b0a3c17c8a89071617bc2f882c5022e032437d8099071a14944c2859b172504063be869f04ea171c1c1877d0202010c34f803104ea013c2cf859b0afa171c3b988e711d223ac4768845176622fc61f87fb0736247c158852f1836199c16a87490fba077c1118d03135e) (ReplayFast.packedGroup 6 0x113e62b80348893195c2f58234888b129c1f1893682330164231806902310c9e1c8832683ff07fc71640e182ca0b64070442f8bd61cc21fdc39505a50fde39885f50bee01aa1f2c1a30c250f862a284ba87a3011407b43cb901e1e845d043c78606378a1e2c6d50e1908962ce8073083e0e2c74e822484b317ac04083e70c220fb412c43c38c1201421bac071029e0e5c49b8555002617d41f1837486ff1bdc0dc863506fe18e21dfc5a10b46021a1d4ca6713d6293c4e88a03136a099c5db8ba51b810e9e6f4899e87470064238893700b225fa1cec5a10b460c821bec3450efe1e042d1839904a60df41094343851238741a1822706590e2e37a8e1686ff17d4210437d8c7217d4285437b8dc22ba21bcc3951c7d08964c4890d044a2c5a1aac5a10b4600321a6c8a51c610d2e57487810b460e621a2c5a117a10cf66178706866b100c19a42c38cb60b0a19ac511035e386a197c7bf0b46371a192c6ef1b910c86210812485f306ec17c895919110c7e3e38748861702041f1812485eb195401342f393ea27cc4ea8df3133d065e0cb8a0885a315542a5812b1f69091e08a839300de0a2412342c38dc2380a153c30712a9051e1828146852f1ec400a4179825e05e2142c39116b109ee51a8513147509ce27984ed01320a9c3a7426b895a12c4319424d89ca292a125c5ad1d420492123c841065d091612582470c6908f62e685d30e9106160c28a3a8443045c1108ac8845b28fc5338501149d08a61868954844b12ac253891684433e1461e4213824a020c5758634841719dc19a876e806b00d401b8636840f106c54f41d38f922d7a0e7c00d001600ca0cfcea10891066631b863304aa1bfa0c2c6c31471052e6bf8a6881af15ac71b89290ada1aac10280d6828f1d3c22281f082831cc42938ae10d5a1d92092c637127218ca084c02701d717ac61d40818956129c319404f8c6a12bc31b40278062009c3de83550062009c2c8804f087e0e4c1c783911c0a1ef43bf87eb00fa00fc483819f0956019a03ec30715e9019e2aa8117064205d43984031804e019c2c6852b009e00c403e87d51ab2372c13a8109070501f601380670b1a013c29584f7132e00c403e818f05121cc41f2808108262e2c0c287310b663c541094081804e16340278289132e14ac2ae84150aca15a45b985551b2e045c4928199006d01f62c6852b09ee265c3e888e30e9a01f413a80eb0bce13146028c3a80fb16344cb88e3082a15543e8852b151209346028147098a179a033c0270102019c6b6814080cf009c03387d501020c041664067804e020429a80670fa22eba033c06700fa074c0e78081004e049411083ed0296365c35e827b04561b420a5c0270102073c033807d03a604940a58207031e199c1ae8535098e0fd422783f904150886092818f0cce0a2411285f1042637dc04f8117126a0d0c0d1838d11f9052e0c7814a84173e0466688e717661cdc51b84a30c51074e01385ed08be074c3548b7312a2082c3418fed074101f603381cf004e0204092818f00fa0882112c6130c22066c0d183f50a11088614480271bee027c110800f022e377449a4221804e04941144207831e29c45438a7f143227444f58a79044a2f1c55d407d88be01f2033c027010214d403341d39e16336c1d08b730b2639c20e7c027186a02020e4c5ef0be201aa0cbca0b13ae37cc4d041758bde17c40364173852e2d5a092c56704d503fe3648ba6814308b40e48197197224540f94081804e02840408933028102060508933004e02843e8866101fe02042c78593024a05cc0cf81750b3209241278b890e4a1acc4a8417582ea044c6ab8b23050a0174265890b171105d61448b81065e365c1228b8882e7009c0ba80a0824b028401380ff0fa2198443b8956810303fc050802704421f44040812500e613141d0885502ea0bcc2f281470a9d049601380a10102049407f822102e605d40cf81cf0aca15a45b98c3d04f5073e3e88ac9039e13240cd81a303a507fe564820703fe074e5ed806a839f365c1a284cb0e39067e0ae8e91198608f46bb8cf1074e20220bac6610fa223ca0b9c0270cc21f4443b803f085e09cc5c481730ad2044c2a7417384e61984591805d11b2067c49c81ec824b1f443a8869d1eba2aac5b583f70996177c29c81248103198401382210fa201c4037874902e6020438185690bae2c8c39141738ea2060c0e98f5d16d63b9207fc0a10cc2009c3e88e5c8143009c050804f0282163c2c981cf004e050418087d5009e164c2c7857d0fae05cc01f8f11120e03fc78c8737188903fe2f680ff02ea0b0c1248f0b07a605c464242c38bda0f341e5817104960914642868c82eb0e8c380895f079503fe2f68e73069a119c3538c768143009c05087d502ea163c2c980ff058605cc5d485930b1e15f4792800900163a44661823d1aee33c400a84eb10f105ce69a830d02e614e4722866900890b0e01380a10faa117c19e828919d20c046508ba903463a14157805d025a0f4a07fc7d51b960de417a85d107a220ac12382d08143009c05081750aca151c2c9858f063e0a246cb838d00110286013826b02ea15f407f80a118d23d4a050c02704d6063c050830b058630ac72e8f5d0bc50b0e14787310bde0134161430b804e05d419280ff0b9e0bc4736874f0c022a22161c30b0585)) (q (ReplayFast.packedGroup 6 0x314436e8dd907ce1544142c10d16c1084e50482db13e6234c46588d7117e2aa43fd82bb034a282416d813b146a252c48985eb0e62078414688db038a1afc0eb89c104ce352c0d587f10242122a0ebc5eb0cb2230462841c5819e03e43c38ea906e906f655c83b2836f01d4156809b060603844d24145845a12ea067c0f9019e009c0a2865508bd051606780f9028a009c03786f702122d64129837f0efe01cc1d184f70e8217ac109414580e6033c01386f701f22d64129806f0212075a067ced901f2033c1c387b90f05033e0a281c501f206dc0678a4d00de01cc1428fc1072a1bcc37b8939000e21bc4c481bd08fe0f9c1f18b1d09ea03142a184531d16010a142c0cf028a293414286f311a217b43528f0a850b05140e28a01142e27a41af80f9036e29f40678a4d14ca01bc0398a77050a001c53786c10722076c1d18937163a13dc1fc843d0a6226cc16c8eb11bce04445b086190342273c32185ae872329bc0038a7700e628ac32084c107220e8c21143918d8201bc03980110bde262422d83e70c221a541e28cfe850b01bc5ac86f70bd6094c31d837f1d61076e0088284828b051476c41c98bd62d020dec073074606f40354145872203e40db81c903b6001c0a2424f925206fa0edc0f9036e07243798b590be6093c352868c839301cc03780f90752076c1ca8fc1127221bc0e48c7883b709bc78480f900e60e441d484d50842076c3dc8735146e27cc5048fa9152a276c16d847d0e7d135627f851b1e3613dc20783a288fb234c4658ad11552308415e83f91cad10861d4839100de01cc07c8b590dee094c1bf83a3163a10262f58eb08753033c1fd4391838a3b62193c92917b50a162078d7a819f033c76c42098b063852100c2db152d033e06784df050a071439a803c828b01bc03986f30bda1a9465a820115e608240a2429d850e0b2c7c382d2847712f43d440cf819e3d8450440cf81f2033c0dbc6e915b1033e0e289f3050a03e40038a35036e15fc51b894b12f6244c51e84df151a2a5451d81df1472033c360839503fe276a067ca3b147a2a544f980f9146e252c4bd891309be2a34037807314721b040ff89db1f820a1c49c82d305960bbc78a80ce83ff0b6c39f88d311962b44554879d18dd071607c8289068e07fc1938928836f07140db8285146e28f426f8a8d047603e41d284cf152a28ec2628fc1072a1afc3798a3918e23a2c2048407053a3f820dbc1b7038b071450441b7850a28dc26f8a8d147a03e41c883a9152a28ec23e8a390d8231c4203840900de01cc1d2829d05120d1c5c0873f1fc206dc54843a98dd21ed43c2428589be01bc03980f916b20a1437b825303af0dfc0eb407b80f62ae455b833307590dfe00885f50c760d561f1898883af17ac72440f98b42168c07c83550012002c01b81d7004e0bd632a85eb0249075e07c81d6845b1cd465841d78b4616846588735101d03e62ce81d701f2009c26684b70f660dfc1d482f50e6e08b21d4c0270be61bcc0e08c6685eb0dfc39b81d701f2009c26884cd096e1ecc3df8cd90be61bcc23e859d0afa29fc5278a19140627ac4e8835f05ae099c1d482f507f213944488c910ff60aec15e83b3034a02ac0ad8635054e0c1c3a08e7e85eb009c2f985a30b420bd4092437f81f2009c1bf80f9004e075c26684b70f7e282466c8a3b09a22704133847d13e61ecc51f83370be61bcc2d0859d13b6121c4a981f50d2611b45ae8df7084113462f9865f0649133601385f30de6168c2d0859d04a6093c109849d0d2619744c940f983ae03e47d68ed881f303e476c44c594622a5425989f281f3075c24f81d708fa167407c803d0e6a1312264c6a5085a0f0c30b44c583ae11f42ce80f9007a2a3451b8a950bda15f411d859d146211f44f98c79096728244bd891313b63ea416d873f11962aa43f982bb057a06c405b80b9100e139207cc1d701f23b6424fc6f30f6a127a245c3330971075e0eb848b004e1efc6c1448b838a075e2d081d70dd2122c0138cd90f76196c1298249095b2f1431c872b08822d22245c1d7099e3b62243c9f307db233c51f41d7846a075a1cec99b088626e211ac0270dee04242d185a10b3a19542f5848716ba084c1ce8f311c7e0c2c30882350f661cc41f682950ffd0dfe17882871d05075e07c859d03ae00f41c885a305121cc41bf8de683af16740eb83fb8e6a28c20ebc0f903ae0fde39a8a9483af3c24137873503ad0dfe08b817315de1f8471a41d78b3a03e4546857d141228dc3608c710812101c14e8fe10e7e3b6416d821f03ae276a14ec97b12262a3446988cb15a21fcc55981a509ce02ac56789db050e0fea07cc3f70916280453e8a170b3a29345328a8d0b4616842be85eb090e14f451584c118fa1cc44f4835f088626cc14e89cf008a099c16b80f902b6170445183b2853b19641bf40f9851a034c07c829d1c89122e24587350b46168451d864b090e2872245c3f70b3a2a3437b859d0afa1cd45188a0913e617ac63e89db1f520b6c39f88cb15521fcc15d883509c9121e2f58657024a10ae2088eb087ef1bdc1c882890f021f84577811707ed0936514842b049912162e28a3a88cf28c451d8a1d1bde28da231ca5f146a288c4b78a4488bf01bc0398eb30be6084a222c4450aa9115e0dc804103d911460d18618837b0e540de829105a5) (q (ReplayFast.packedGroup 6 0x194c31940338066007407c80bf02fe35843bf80eb08d617b46d840eb81f2007401980bf02fe153403880cf01d62b042d2846108d22c5a075c0f9003a00cc05f817f1ec206c4003854d1e6a104c253841909e203ac2a585890fc612820d8c071083e08942308ac082ff39ec14784ab030d02fe7b08033003a03e405f81759ac2322c46840bf8066007407c8071009a062458e84f5017e076c2988d7b1f560ed456489290ad60d0a05fc01d01f200cc0c48b1d019e01340c1817f017e05d461d41959422289471889c8831312bc253806711a1060e20f86f51d5905fe2a1827482e70fac26e413b8a3e269428b89aa81d7150c48440339db203e4067801d027600cc075821c82cf19ec52f40eb81f2033c00e813b006603ac75985f306360e0209dc0f9003a033c075814d02763b620a6c153029e111458e413b81f2033c00e80eb11a2027437e813b1d023a5c58e8c4710de3a8209dc735019e007446880f9013a1bf43c187b90d7e04ec26a80eb13b6282451d82db029a0e8c58e83f90c5a105c3178485143a192c39f8db911a5053620e8a6b168e13d47d380c3029a05062a78543089224a2075c009039d00ce29386ad040a0d243688ab101d632ac019413b803a033c07c8221039e04541238013126d03ae1c98f13001a00ca043c4490a85007600e80eb01f2021c01e80cf1db202de2f98eb30dd605ca043ced9003a021c2f686a519c1021e1fd801d01f203ac06780b7043a3acc37585f3072e021a05bc01d01d602dc375821c816f1cd407c801d02823eb406780eb073237d42aa845b02760d740b38a8d122625ec51a8a0913e6276c16d817f146e2a5439f88cd11962aa455782bd036606c405b84c5100e15fc56783db07d6331a0bfc5f302e71a946f683c307dd050607c878681d7007406780f902e6035c1f086f108d62bb4553855510d2044c08b805d02fe225206bc1410976060c1c980d701d505fe2fc872882e73b6400e873502fd050637881890efd035e08a820d01ae01a4343817281af035c0a0418988d62a9c2938757040a1a3a0bfc0cf01f205fc378845d1962060c08a820d067601a4564832b0d12035a0bfc0f9019e03ac3c3877f196211ac55385550eae0c8a00ec01d1db101865e881890f0500767b0801c80bf1ee4111401d82fe033c02f801d007a03e473d82b71e960e3c030417f80be05fc07c80cf0e6a06520d6ce7b071e027437e41959476027456d8189872e32c20bfc3fb0e6a2a3400e805f03123bf407c80cf000e07145498a391412087c0ca878706ba05fc16a82e513823e240d081b7163d05fe10f86c11296244c31f87050e7e234c46588d7117e2b443f987fb02fe2acc23381a503a206dc4e082670fe206b409084b883a3160c0af84e7076602ac1338b391381065610f8287032a24a42b6856b0eb6068c51382b3011e079a0e2c7050dfa1e1c1cb822c836f06844b48fbc832b12ac2a54189819e017c1c7801d0e0a03e473d8f4b00c1061e39881890aa901861a38e3d15de044c08b829d198a061c113821080bf007402f803d00c215c453e40e18d4207a2030c01d00be00f44f48a17019e03e4382815900c20b5416c82d71366273c14483471e56028c156819d032a24a42ca406181f2033c00e805f007a1c140ac8a4d14de27a450b8a7714ca2a34030881f114e2aec4e78289068e03820c4c11702e9018624a803d14de285c5268a65151a22cc144834700c222344488ad1102a2aec4e780e1834201d4156809b060603844d94061868e0a245378a1714ca08240308643139e068403a82ad01360c0c4d98d57016a038457784e9103a0d7430e82c080c31b041898a17132225840c48847117e2b440bf8ab306b61e7406f806110fa20f40fe847883130d1c14486c1142e176c0c48ac7057626cc0d789cf03420c0c1564189851226444b0835d06ca38f4577888b01be07d408b8e5b10fa11e449483d504c1056637e80eb0975017e02f8735099e28ea02fcf09003a2a340ac83fb0e6a1c14489897b129628d451b89f31412276c54a86c103fe017c2bf84b282b305641fd417f84ca1a6c38741598e0a00741fb8347051200745468a910e7e234c46a8ad1104a1cd41a38289146a28dc50489db1566128c0d081b681d70e4c3c3401d819e03e400e87b90f062f441c4822d079101ee3638d2e803b31f400e402f83763aa2015c02f005613a44a7401d81f231cc76980f9019e03ac1c581450426285c4f4801d05ae0a144e7401d842629dc0758a01142e27a41af8a3d14ca26444b0892d01f2033c639838b028a2a3410f82850506273c133801d00f622f445d88c5108a209c3fd8aaf057a0eb41d981a501560cc40ad81c50ef20564081810d06322d840fa87651252068c11c407b939e099c50085eb00f605ec2608a2b0cae10ac31b417b8e2a1c4c31e864f0d2a1844515861307ea068c127407b939e099c4f4835f034a070c0c4817f0576210c4228b3510ba0eb473185b9066226cc159809b014e0dd426e401d84ce0d7c067814502761afc36386c5038a204c54e81a50386200441882bb02f6211c42288bf16ca21741d68e63024201ec19984bf0d32007438b81d10c9e00a2109c73504250dd65b08d74850b17ac32c86dd1bb20a142a742138bd603ac07c838b151a033c65889f314123ea44ed82db04261cfc31e864d1382) (ReplayFast.packedGroup 6 0x24fc36189e9016e28ac05cc351017229bc55d89cf03420bf4156872f045d02e64f4857d000e17ac32b806119e6293480984e51be60fe44d9863905fe030c62081c2816f299453e84c118261c342ab869506a21d92041c0070b3613b40cc404784de00cc023893f1db1011e76c80330e6a011c31e864d152a01fc4e04047800e00cc39a8a410afa28e45fc88eb187e23a445f88e7173e06144bd8913146a011c50e80830e7e2a342cf859b00c232c40298a370fea069425182711655020e4ed82d505c20b7c4d289c1008219ac083807f8bd60d446288ca11d721b746af8f9680c317ac32b804d800e02da023c5210982224c38685c102461a6434d8562806715f4003803300a6011c53b8a8513d22a0c53e8a6f0116239c48d8bb31576273c02686411456033c2c6858f149a28f46f989b30a6e01046ef85d3043d0136003857d150a022c4738bb3108a29dc5378a171936014c41f80cf0b1a159c47d8a4d0db2101c45581631401011e13780070066011c5438a7913d6286453881c706d20b6c31f88e7107e24ec42283f909fe368c05584e309f2293a023c0470c7e3bf2023c57d019e163439a80471f02022c47388e9108a2ecc45f807f122628244ed8a3714620da416d879d0db23262023c007148100ce7698ec90bd615f40038047009a03844b08991147a29dc54289e91936285c3618bdd11ce239447488ed108a246c45988bf0ff6087c3ef85d50b9e16c42c6858f0b2629346f989b300c22e9c15e80b90106273c133812102f600cc38484970ced020e2f580c318a23cc404140e1809a18f4003857d0c9a192c067858d0b1e164c39a873d148228244ed8a311892269465889c1143a06e402081a1060607ba067c0070fbe087a05bc59b082e0662026c0070bd615f40268a77150a27a464d8a1714021b0c5ee88e711d223b4422891b117e1fec10f87df0baa173c2e485b10b1a163c2c98a4d124e26cc0308b83057a02e405b84e51b3228ac06189cf17fa383454540c3860608ba05bc99112c20fe404189cf04ce048438a84990065020e2f586590249018650b89e90bd60b5416b8e45139e19640208c511e620492026c5eb0afa001c10f87df0b9216342c78593009a2f7447388e9108a2e7c45f8f090e6a28244ed8a31196227cc16d8a750e7e143c50e86570e3e195c3618c3117fa096c7b381a108ad01360038f02808f001c2ed87df0b9222aa00aca090f4e28ea003c04d008e001c2c887bd0efe009c1a280150f86020c5f5873700c1013602380070b221ef40138345002a165c084832f0099020e0038047087e16443de8027002a04246fa85970f860dec32a82590aa9017e09e811f02d101360038591001a002c02f40479db2001c2c8898c8067099c0d581690765005637b877e800f001c3c480150066009c25b86eb0be61dfc26683be8067013400a80070f1200cc68880470db500ce00a80070f1207342d085a3177200ca026ced9002a001c0e68fad093e2e5200ac0070f1200540268027068a020c05b85a3065e0dec66440b7801200340058ba105863ffc4b140838f12360c71f86f704a60924664865b0959013600a8ed8808f001c2d085a3079500560038789008e020c0268027068a0de41618009001a002c5d080150f6234a40ae404d808e3d84003878901062e541a0804d0065020e2d18870809b1ba47a84047800e1e240618027068a01341978d9b001200340058046809b001c3c480c3004e0d1405b804d0cb638cc1bd86e106fa168c1a58781010609245a484410c71013600387890186009c05b80cf0f06317c37b8df50099033e0618027016e168c06782350731035e27f8d2b197d033e2d180070f120d1471f821502ba002400582971741030e7b08007099e2e5205bc0070f12176a019c4bb1d1e2e82003c0f9000e009c08480331d661bac2f9831b1d622d72050c737090d00ce07c8007004e0dec01981090caa17ac12c87310a96155405081d8802f28fc4f989db1476270419b886d002e1d52050c007004e00cc32a82590bd603e42a5855510d20a5408686e700b902760068320810f197c5f840679ede249202fc009126e2624004811908e100ce003802701f21ecc3c18033029e013632a85eb1796085c2a7804b0b6900ce0198007004e03e43d98bd105e900ce003802701f2317c37587b30f06064c0a78444803b203427440079db2007402680cf01f202dc00381de803b00cc026801d019e03e402f80711ac223443bf87b902ea019c58e8ac10b4a0b1c2348add1129019e6b0877f0f7206c40038413094e10642a589290eae2dac228405f8066007406780f909760534468809d0dfa017c0658e97163a311c1498da880bf00cc07c801d019e12ec0a688d1013a1bf4026805f163a13d453580c3076a0f9c0a0405f8bd61074758404d8066007406780f9009a3b6406b817f051e39ec25d81ad1d2e0eaa026ced90066299400e80cf01f2035c02f8a7701c229f402680870312060c58e8a6f0d82019c23084691c6e2c5c7d586d1022e0d0c1084067809a060c537818909ea2c740388a7d142e27a42aa8067030e045c1da88d10e5e35ec07680ef1ef628ac1e186410142273c1a68c14810f007402680f9019e00cc07080d7097608840ac81151d4222542aa8b1d09ea0c9c1f380c3010d03863da80e0806700cc76c40bf8bd6))))) (q (q (q (ReplayFast.packedGroup 6 0x84060811b170238a41ae8e090d15058e183834702121f1c3e48289055a0abc05180c50f66348c3e28789014e026c47388eb157a246c61f82c91bee07ac0cd8b6110760b1472d85ef07e6155c308865508c63ebc01084dd015609342738c13143d03161db853302f203140f2816309f107c619f8e3c83df347c202412b85120d1c3b08763161a2d8435d812b1ede066c3a341318f660c0407783511ca207bc49f813083df0d44077830103d32d843058e0e826307a41e68783026234520f4c389070e23c41e9823104fd079e15c8b13135a398c50841e3804e29520c3c1650a46170a0a2c3b70a6605e40d480c503c6058c27d403785be34e2006c0090289002e48e87668013061c004800b001a00dc17a41db8c321d2c1528760830f009c44f413994ce04e40b5c00714b504e62d88a4f19c604e2069c5291759006e39a8a950d5e090a000c61b1f9a076c649882109be05ac671865500220edc3ee8d71010e2c441588001192e130451f8187136a274426b8da480030ac42ad89131296282451d80d3128626944308165090a270461f801b0c9e00020edca410ab62a1a0ecc2871bc505e61838287184a35240a4817883a31ecc52e41cf8bd62d740e6ccc10c6d013e54c841d037619642f5804f005e21bc01a8291188e1fbc29241c986a21abc3e68760838f12347b78574838b07240e381c50a0e270451b8d5d147507164d681c5133507264e18a471aba292a0e3cc49073a26b40e2cd5d1361070e4f68a51148226dc50d8a050a0e110a0dccc1b1c3235aa0d3c2010a421cfa0c9c2670c82130401d81650b86226c44e8837192622fc60584370c3e218a0c5cee3142504e609c89b48313283c4f089ab176e27e209cca19027227aa0c3c9b513a2299c50c8bd9145905ae6dd89ea82732a1c77b892b0b7503962fa8138800300ec0b28821108a324c07281a7086e35946a880ad07ae000209cc3dd1c01034e2ad8b05134902fe22189de8143259c274409d84821f947d2401183c217ac32d8193002204e43e880a109c20bc414382f9017e2d740e48d1d083a0f7420d81c10a7e0114308809d02d62c8a05fc1390fa2064c38c818a8143064c05f841d032602fc1ee8c51027217ac32d86110e3207240d287c50f760fe40dc87d1160e186c0698dc3060e073408481c7014227ac0e28a4e817f17ac32d80bf031206b2069c1390fa2196c0c981b90a7e1d1465f87bb0f8a1e2400885eb160e314430881ad008a2c8c3588719014e15e40e481c300de33cc06980f702b60d5408a8d23030e16fc44b8b2519f2112a0dcc3f1082231440d641398bd6064c32d8bf11cba06b41ee861116461abc20d83e308221d2449e82b90a7e04e431a86e50e3602740d88569063906c652d8737146504e60c9865b17e239740d6841105721d2449e853f0bd61d2c1ee8b310c222c8c35782a505520fe416a84ff160e186c0d281c30c62094c0d8823d0bae17743c28139020630ec0dc41cd94ba290c4ef89c5141a28844d48369178506e60dc81c7945e39f44f68a51136e09045e141b9837207340e389d70f2227aa0e6ca4f0f22282a0e3c1c50f22268450389ef137a1f945e141c5945a26d44e88f8b178506e67f88dcf0372213c473817f19f21dac0e282bb190e212440684e9016a268419b89b4838b267c4f889f5178626ea0dcc845123606d44cf89f118da27d20dac7e5057506c61228b48835b17ac70041ab860e0a9c0bc83d08327196c2f5844e82170a340858b8c831717ac32d86110dca1b8c6ec877707ba0fc41f9800d0c6e011402e81c309c20bc4143812f0326062c4a080cb02ae2d9a0c9c0c1032505ae060816b0327029c07b418b87e214fa0c4cb430e3237620c3c5eb0cb60f7430886af1c3e299a0c1c6350e4e09140e140cd819a055427a417f99063e943b74175834601720b4c2b1144614744d54163888e01120aec48d0ae9056620883f108a5053e02e8b61193d053639783e8828316a400385ac824729f45378ab314ed046608c8a328243001c02941198e6a2962011ce730046017208bc1b904e207c208ac97714b504063e2800281f304042f58655166204140cd873118ae31f473c8b3f07c6081c2a5882f049503be1a887c90ec103b63e387610ebe15bc64e40eb93da286c4db82d902ca16c43138a810b8e03ac0848a05176e0944422809b10ba398c1d789d306620c1447b40eb82120902070c5ed0d4a03f407084af0c5a1c0420a8ea481c317b434583e31d6102e600386930316312c62e807300de393205bc5ed190a185c0d1819b18ee120c02e407f80fe239c7818f8115463d5a03fcefd17661cd455d89c0808f3a8427e4033800e00cc3cf8047150a29f43cc879b14ca018649f8a16808f001c019879f0f122afc1de40338afa001c019804714ee2a144f48a8314fa1b0c5fc893f11ce29945d98a3d016e18f403f8a8d0a3214542cf859b136628ac25d806114de2aec4e7827101c101fe05b8a3d000e2a1453e857d14ee2fe44738bb3123624fc4f480b900fd03862988041061210140f883f9034a18a203fc63d14fa28ac320864f14de01fc4e740b7947a001c5428a7d0afa29dc5fc88e7176624fc53289e9016e13fc54685190a2a166c4d98a2b00c2014c5378abb17c606d44e740b7800e2a1453e857d14ee2fe44758c3f11d222fc4738bb31236) (ReplayFast.packedGroup 6 0x8163c6864f05c6099c19b836316da2a9200bc017017300440ce4017802e081c14680b90cce37dc10240b982ee005c0cd8207051a01a4151829b050e0a2451f8e5502a6068c02e81a1146a17b4022819d0caa2d4c0e7874b09fe0fe475083e3146214fc10487dd0dd602e2104c68102da290407b8b1b0b0202ac131420795860672102c19b00d206840218153033a056420884d3094a2d72054c289051a31dc1ef806881230c1c73a40178bda010400b86950c26185c0288a32808317b434e8d3a802f05dc2f68a3f02a628ec72a820713e6000405482b5055a0244143828b00d2276c0208027146e04541028df7014e2874242805d190a19046b383610c262a6c00b87410d7e28243ed8c751481081651b89db147605dc2f689a503fe270400b84a305ba28243df8a410d922c6c5d341ff8cd2041c6738615089a00fa020c1771476081c4f98001055a0a2c15a809100d20a1c51f8e550bda19543098b310d5232141ee83df040a029c0e780411f2e07fa103ca3502ee054c0848ce90af238841448e1d022a28244d28d5705aa0bc4182832913b627041ae8e6310ba21844228c3f057a2b140ee80ab012a28dc096cafb143902a60bb8a3f1caa28ec0a98001056a0ab43a58091051604b431e86670caa01a402e8c85015228742428a371ace2e3c54d8a310d7e0cf2000c2f106020002096c057040e0c0466882b5025a0f341e9824904fd081e1438313147e395451a8a0900022eec3a580170caa009c6c84001947e282419b89db0626395451d8a35060a0c1c4e0801704f6233c6928d9110ba28dc0038000840b155c09a8f6f056a0a1c1808305002e28220bbc17718aa28ca0bbc7890f661f143e487c7148228ec5048177040a1afc3648a370be619746d9863307f228d4518858100120a9c4f9850d160236ba102c1770f8e28d43e48a090f8a28ec3d98a410f1200244f98c4f11ce23b442287fb033a00965208a0913e60d8c15389a51cc627041828025194a29d2101c10913e505de3e38153033a195407e86a51c6e05dc3b241bb8cbe0c3a0a9c153033906a6333814e833b009c51941538be61a9c32a86110c2612041f9819b00d23fd46e94145850e0bec6a481a915ca05120a3c7d714b903ae52880090b62070c0758d22804b00441538671050e1c8474981bb183a054c0ce839f004a095c0a3863883cb079451a42018f6228320fec109146507763d884c1030d05de08480090ae503a662082871e7205dc01080e9183905de2f58b310c26123c099412f825e05da0aac16f0e61033606684f8824b077428281fd09fe13e427a8155024904ee09d8f94824b17ac32b826b024901062f986eb008212720fec505082e07760ee89b3147a147451541d383a607f448c800d029a06c20ffc09b022a197c3a784ff09a21a54143828d18960a8c03486bf18a20fc41f5803f03e6096c51984dd1102221c59288bf089611ec3898a210982294a006c65f09a217cc0848c570e6201a4006846d105e124447c8f6883fb0d3c64241f19456140c28a82031499079624285bc83a732140dac34f014e3ae20a6c3511d7205340538b6083033a843198f7b033105361a882fd03020d4475c814d11f2217a0c0c28d1689053632c87cd0f720d4417e814d0d4a2b5c217872f050e0a340368ea1033201c41358c7a829b1a940a6400d8be600341858dfc829b1f3c3e687b90f12074c17e8695029a17ac6f1414d98a206843978289050e0a34036814d07e23cc40cc414d8e5e01c4040826b08362624319814d1a46296435f83f1007e07cc12d8f0317ba239c474891b117e1cd426c84850e2501b6397828b051a3d7a035c7c9162501a6034806d00d600320b1c72f000e1ee42398d0d0efd04c668d8ba5036901e62f880791659046e52880071485043e4fd8a1113c62edc4d640c5800e2962027c6af1131010621c8692806b0c0c020866b03420f1c620810716620a341f88034805f00bc02781bb15322bac0a982cf083a0bda060c1311625024e3278b6510e6302c6698434811714ac18f4075995e28ea037cc8b0f0212c43c1400f884e2a02004c1090012003c09587c7051201bc2d980c080df042403a812b0f8e01bc28687b3018a186c6918347051207ac02180090f8a1f243c4810f011e2d841578e5b05e21d0c3a285570aea122424684590b6631847a6897301163ba447388eb12362ecc61f84630ef63fba03ac06f068e0a240f5804302120024007812b0f8e1cc42d980c1021e024c0478b61055e01d472d87430e8a181c2ba848908b23ada060c289068e0cb43a380570181031608482890e6217ac52a40c180b608ac2ba8e5a801303040048e5b0d761a941a3828900de355c56e874681830a240048e5b070a01d2033c9ad14da297c43a8a2480130a241a3810911ba019c0c080090bde1cc2037c289068e0c1c15682af0212029c05180c5044e0174037876109221d8a037c289068e0c1c15780a70212028c06282ad0302089c3e487b30182046c03782110d5600242fc805d1cb6123403887c508ca1a2c3808b530e82184208dc28902360e341d08b80801301b4035806900110316144834703e103063d9810914ba0a241a38307055a04243e387b30f920314691878902c60a241a38307055e028c0538109055a0b240f5819b03462d841628e5b0bde0fcc24186110caa)) (q (ReplayFast.packedGroup 6 0x4943f689a4803317ac14c89c106a21d843b287b91482006432b8129812e03964948a32803312342ab83eb0c9a28d43d58a1d0b8a146c7ae8b6b07ba31f44ed82df0e7e234c46a8873187e359444987c1134a15f451882ff146613f41648018817302e401240df851a029415940b9874a00bc000806d0e76090c3b487df043e28ca057c12b0d4a314c5868003026e02da036c02f147600042f5824300da19644e080af06620d1c1a8835706b227cc504891d16c21eb43ae8a4106c6352c42d8859104e2c9418a8c4f03ea1afc6c68184815f00040368659138200bc121893f141201f43db8a4101221a8c3b2407d8ec21d8c35d891c80db00042f58243012e247403e89c105321ae464e88c30002090c2f58299029a282435c81a11cde276c16d802f14761eb43528a41030a0da45d381a5085e075c036407d8002090c2f58097123a01f449f8a08812f1aec1f2407d805e0004121807d0d72327404888c31481024600082430d4a28e434a8a3b0f5a19340c28bfd117622e44598b250cf2313c3b781f51a1e27ca03ec02f000217ac12186110eba396c520804f93e61d941b18a3b00021eb41218331193a352c240885b10b2209c5928315189e07d435f868f030900be00085eb0486194c357804f0eee00bc3e5891d0ece0d4464e8b7f04f900be2f58c79000228d40178a090f5e17ac32982430d5e184c0cd804f138218443bb89db035a039403e827d03061ed435f8a4106d21dbc4738b9f012228741078a3281231ebc32881a680fb10ec762402f800207241214001947a01f4000801114750006000802580822902000c07d147a195451e80af00fa00940458a35012223ac61f802f1412000405c81bb134a025c47a8a1c812f05942f5879b0ed21c142148523098207745ba85c10aae15f451987310a9e152c04b8f5d030102e651e80af00fa00940458a35012223b43fd88e9117e239c422802f14121e6c0008a390d86270405c89db05ae368c0558afb143a036e3278e3081730f3c4e0808b146a28244d28e6306c600244f94025946202bc3a9809111da1fec4758c3f11d222fc47288b311ce21140178a090f3628f40008a390d861da403e891312f6252c00480b913e61f1c51a8581004a287465f85c507fe303c2e0815f0476193c39c89c10bd6037c14c81f90d2a19e2057c09111d222fc4738845005e28243cd8a3d000228e4361870500fa28fc34b85eb0caa02bc51880db01fe269449389db05e2076404f89c1143a193c5fe40ff860e14e45a940db94621da450487dd01730ae472e89a5124e276a057ca3d00fa19540008a39147e1a5c04888e9117e1da40178705015e14ac2978a350fba28745f78bf1138102be51e807d0caa0edc0008a39147e1a5c04888e9117e239c422802f14121e6c3618b2f09c227044ed894317fa0da415e864f015604b2048c02f14121e6c51e800114721b0c62781fc805f28f403e800114720104520802f14621954048883319f628d2048ca3d00fa19540178a31008229041d2800114720244114830d1a6a32fc02a8a35147e160451980b9040502464d288e51166239c48d8a3d00fa19540178a31000228e40208a410d86186c489830116262d4c02a87d509fe28fc51a853f0d2e160421486790cee139460184e71b9e02ac0578b6f081607ec4f9402f89be28f40008a390082290436183a500fa186c4bd894b0caa2d6c51a8799012228fc18083b70d2e306c4d2803f056228742e28a33021227cc05c85870b0a036c45e88b919262c9455183711b9e037c017886b1382193c6a840db8f321b0c5f78713156a270205cc5c5143a1a5c51a87990d861c14489897b17f2239447488eb116622fc61f867917de1c4c0f280db03f2086c2b04091947a1f5c519407d833a28f201ac7b30f061e047a584b10281005e4e089db094609e200ac0f5056900062f68017000200541b081a10cd2012c642861502523d74665401582ee17b400a8c791b9d00560bb8153002e39cc51f819d0022005451d89c11412365c4f985ed05ae21b442e8859108a2c9455781a518ce1afc3758c4f148100060a981770bda005c7398d9713e600d44e08667141228fc6fb89a500fa28d40008c1b0e96024400887bb004e2904691878e81231f74020c007146500060a98177002e365c4f985ed054a01043098695000101f60bb8153002e39cc50485ed1b2e27cc01a89c11bee26941718667147e14d40ba84e10e92290404e89db0f121f4451d826710da03fc0484035860a0d840d08e6f006a329404f83ec802f005c03e80b90a6a2f8400b807d0172199c29a8175138204c40fec1fd13e503fe4ed84a301fd05d63de87488263005c03e80b90a6a05dc3338b55141228fc19b84e10626276c4a185ed14821e443a487d114763494133886d012328dc0988859034a2c9463386bf02fd01f600b8177147e054c03e83070af227cc102809102ea0ab2102c539060e2d4c51b82870e9a381c67389db09461e243e88a09138228ec13382d7026102e650e801702ee17b44d2803f017228ec1038289050e27cc1048655040a0c141b081a103a60c940f986a9050108162cb8a4102ee1954145828d00d20a244f982870bda270459f820507ba39a2104c9db1476287451f8a37120e26fc25189c100760cd46328a31081a2822102ca3f033a19541028cfb1411) (q (ReplayFast.packedGroup 6 0x358c53783eb1052198c4b483f10c2610b40db82ad05661d9403185f114ee0bbc04d8fab0aae24a409d84dd043222041698b25120900de14380010e6a1abc00c810100061ed454287891ac629bc0e48a17105229940148613085a17bc6f38a7716d61b4c3b28e5b066228041b18c4f11f6239c47680c917661fec311843305aa0bbc47089b28053000439a86af003204046b1801680331abc6b180010e6a221430c801782422962000c0010486005c39780371482006451d86af0f6a2fa4001829f0c2d00660008243006e290400d8a35000e005c145828d00d20a1c4ed872f003228dc382863f0f56010450482db00520684027806d0d2a01cc335890e80e728d43d587050a3612140c6406d834228d46ec86170cd60fcc50e851b090a32740df85750e7e155c09a88d5056a30fc18181871349013e35f80750d4a2a6c00240298002005c14389db0082282416d828913e63ea412180371482006c51a87ab003228dc31f897b129627042518f7f04ce0b9c423884519222d94568885d11ae302c60a8367034e00a436586cc8083000412180371482006c51a87ab003228dc31f8705002e0a1c4ed828913e6244c4a583510f7239440578761147201d434a8b61023a04d475c89c105be2aec45388af176622cc64888bd005e3dfc1b6825c806f000400b828b051a01a414389db051227cc3978019146e090c489897b0ed22c6c0278a3b152a1e4c364876f11ce23944748845176622cc45f80370c42188c4e083f90366068402086130c2a10b434a8b6107e228e4387811d143a3b1c01784bd00da09a2020c01900021cec020406d8d921e4c3b788e7108a0e9416d8981127602ac27f84f8809f000400b828913e61cbc00c873b04861abc0e4804100d9005e00c80010e76005c020c121146500be34d81f70cf100b6401880b06e61fdc42981f906720c52012c7610ec62d843058f6e8037013c1ab835916c20092005c7cf05d60ab430581a30015005e00c8a370002090c489897b005e282400b86950d4a1abc35c801b147201d451d8c9d0f5a01040278a41012227040d08e6f0266276c5488303134a2e641b48ba711ce20fc105884507b2126c15e80b1015a00b2027c7b700f90106020800104861cec00b86b9193a1abc51d802f1412006451b8a410fbe024409589c113e60684737836302662a4449d83030275005e01780010486005c04b804f00da27cc0728e5a80db00041218019146e28246ec89c1012e00e403f8a4105ca191c309819b0c220c4c1b1806d03be03f46e980d107e211bc2558073028501b6504800114821e5c00c824300da3dc40df88e707ea2e7c28d873e80ff1f2c48e827d0ece132c64e404f8002005c6ec89c10c22090c04b802f00822904504800104861cec00187df123a396c027403997d22f9c3da8c9d091a122430c81a104f9009648e875c802f00bc01c80170049018e0e38764802f00042f68a391412006451b82430f2e1b4c00b8829123a28ec72d81bf0eca27cc1988363189e239447688270ff60c5c6a581031382068430c84811995005e00c8a37000217b451c86d314121e5c33f824300da396c3b289f306620d8c62788e711ca21144138317020628cc2a785530952357c30c81a105560a9400b8c090bfe050201cc0010bda28e433f802f1412006451b824300b6015c0d18357103206fc15682b30f120b5404d80a3011e02344d2807f148222c4031873d0c8e2a544e087cb1f7a09dc51a89db02ca0da45cc8ba711ce069441081ed0072039a03fc0070f6e15d2031c0630d4628d2031c5570b6221fc2ba857d0b02111466a402f803200041218351005e07243b0876514761e243dc80630bda19fc51c806d00b6068c3ec8f59055a276c04782fd0782377403f406d8002039412140638002090c017835102521d92017c001048624fc00082430e761aec35c895b134a1a9400c8a370d5e01d451d8a3900362d8434a8a3502761eac01781a10c1e2704174873f11a6232c57c804318420fe445f870d096a114c242402f94761eac51c83510fb23d641568f6f13b6049c17e8e5100fe1f9c031401980021cec12187330bd600bc51d806d146a1eac05c8a0906a2006434a86a5029a1ae45b086bb14722704326812d11a6232c45f8873164a02544ad8125134a010c098813702a60294034819b18821f647ac8f6f024e1d8c72883c114822bbc58d8e26814b17ac3528b610e762da4052860f0dae28cc08281110066153a0a9c5eb07e210440ac8455194e15042528bce826f28742e2803b0e1a10dc35f8cb6826305344e086a514722d8434a86570c1628747b78bef1ca2290204ac00100da00bc51d8a350f5602e4504824306a200640a686b916c21aec4e0864d025a232c5548b2511a622fc35286950bd60a241458287051a27cc4ed806905be025459f88ef0cae182452085c507d21c3435f8162812b000439d806d017228241218351003205345b08131024a0a1c4ed828d051600bc51d8a350f561ae435d89c10c9a04b446587f307f23a84518809509d104c6145828d00d20a1c17f816d014e0ad43058b3f1d42104429e8dac825b270439d812d05fe256c053828b050e0a3415a89db00d2182c16f8b3f0e7e3a8454640198002006412180b914120d442f58765020a28ca00cc02f1476000412180b9141201b400c412d8e76) (ReplayFast.packedGroup 6 0x139c521401f850e0bc41a887c9162a1b5c4088cd1055a1954333819b12ea14fa00ec01d060e007c1a887c900d607a43b0401f803e00746fb80350ed2005400887050b8e282c5078a07000214042c08769001202745ce88e7123613941fc8307002231345088d53141a310410f8071039d007e01a87690012027400a80110e0a171c00f802717a6348c4738845123600ac3338669197e3fbc7b989c5167a2952015c015006a1da400887050b8e002404e8bd311d222fc4738bb3123621140138d23003a0c1c0158df701fa118c7c08047034232cc1b5810701ea3abc15a875906c1011e008870512e603c40ca8d3d0b9500ae18384ff0e9d007e00e8307006a1da400a8009002217ac32a82a7012e0ae46208cbf01fa01c40e783f9003e15f469189291cca102200fc7690e0a171c67c88e711d2246c45f84e5148a287c52489c30d86036a00ec0350ed2005400480110e0a000439a850d00da01cc2e3809d003a16045ce88e711d623b448d8c3f0ff600ac6c0819709ca15646758983003e0fe402385eb0caa2d7431b8097034a09541408077180e26742c5816518b206f203bc65505aa25ac5a981a118a207cc226853e808f00d40368011001200542868073003a16043b487050b8e02745ce88e7123613941798197108a009c08780bf080626744d180470cce0c140d085a712d207fc39781ea803b1da404e87050b8e283c0c489f9003a21141fc88e717a6010403ac6bf16b901ce03680150a1a00d43b4800900221c143e487d7015e348c039814b135627844fc836f0eea300a039c7691a46004438280010f322f74473891b12ce3602036c9dd00da1f24261406d806a004400a8a45134e282c0368027148501b600489f506de17ac32a806d14921a9421681df0c22374c040823680db0b640b287990d86389c5d388ed034a1fec73183b31386096c1828b28806b046c01a8c7d006a195400a806d0f921ecc5348edf01d60c1c6208071039e297407c83dd081101c62f581a105322d843ac8e0e80db00d432a80150012087c15c8b1300da348c0e1406d8bd6195404b8b0f002a0ae429f81a906b21d2c16a8b13010e035c10f800900221d8c2ab81e1039e0fe400e806d06ba1e0c2be89df074e28343d88c36803b26ac0c489e1109202d400e406d938a02844488c910ff601b44d08ac713ad01b673189a8806b005400480110e0a01b403880af00e600d44a480c100de25b462f8157028101ce0048a691dbe051c0078cb301d501c601381d080db009c00a80110e0a01c433481a1128e06dc21687b300da28bc3208a7280e3009c0e882f100323972036cd231241015626d80e2808f25ac0e240418f36313a00ac7c701da01f41ac8b608023000439b8735002229f453f801514c6097c52b401580021cdc0088a7f0e6a29f42d8801514ae15f4004800700623bcc2f586550e6233b404b81df051a2a8449481811eba152a01cc78304ae00e4178806f13161bf42f581e118ae011a01cc2570e9619547a580190731005600880010e6a29f400a8655008100660b78c78802b0004008873514fa010400080110e6e29fc39a8a7d001200e407e8015136214642d889ff0bd601b478880550e9e1d2c29f87b3150200642ab8a57010631e42a78c57033d01b600080110bd61cd453e80151362146439b8a7f001227fc18082f1060a28544f3844314960784027cc571d42073a01cc001002200544d885190b621cdc53f873514fa00244ff80391502013c03687a3142a36bc0b288e711d6246c61f85c1096a01c470c82f118321362038c5eb183631e426c406d8602399a027c01100021cd453e8041804e295a01cc00913fe1ecc3a48e5d162614bc4f38a150886292a00cc7a3142a2bdc6d740158b620044000873714fe1cd453e800913fe00643c487c90f6628545408daf11ce211448d8039076e292c28084e709ca02ac6fb83f9076e292c1838c410f661f240048ee10bd62d4c5ae8637012e095414080fd033201c41cf8b67039e0a640d081f30eb2005201cc6550cce19a45368a29073625bc0a28a4a80330004008873714fe087c52b40118032000439b87351506004401bc02714b500a65698ac480331abc00c87c50cc204040ed40198d5e000439a8029003229bc2f58c428033000439a80190342273c014803714ee072450b81a310521abc30d80410c02379c01c8a850f2a046436989290eca396c1528a01007a313c2ff88e7108a37fa020c61b00021cd401486af002e184201bc0010e6a01dc3298016805300640008735005229bc35781a3023224a43b2829f085d00a600087350d5e072400c81a30c1a00e400187890c0e06844e78c790c362a1450b89e9193606bc16b8ba70da629dc52c88a9016500660e488290d5e000439a8d6300320fac080800314de1e243da8a85006e27a464d80290eca155c3228a770da619f44738abd17660104309872f1bce0acc04d80a302761372020c63d0cca3aea014c1c900021cd4357801900061ed4080803719362a143c48d6314de0cc41a38c9d0eb6280424080290e6a10b453b867d11ca209c18b81030aa6296201bc0010e6a1abc00c810100061ed454287891ac629bc0e48a171052010451580370052192430989cf0be217bc6f38fbd06220d1c7d580a31402150c1b18eb71fb9010614386af0202000c3da8a850f12)))) (q (q (ReplayFast.packedGroup 6 0x339c04f8c1b0f1226d427f8a67149e003c3408ca108963bdc00a84e71236239c5ce88331f2229e42f681d8802b02ac05a8dcf1f7a0eec5b3400f80021cdc2d380110e0a00360b587dc800f00240088705001e003400a85eb000e021c18281a11c4a0a646288af1091e0f74593801901fe007401487dd01ea1bac6c986bc803b17ac40d828905323144247830503b2389434081d31ed206d470580f300450066043803f0a7e1f540144007802a000439b8009001a293c0078013145a00443828019003e042400389b5003a0bc414384e11a9a14fc2ec85cf04b21f541198550800f00240008737145a004400c8789001a293c281801f000e112c1ff81091406003c00a801313a2259438280d501fe299c3ee8ef7074a00ac53c8d4d1b9e073c4258cf68057130432785031066239c47488eb123622fc61f84e700f61704607813e803b000439b89d10076004432785031b9e073c05a82dd07f213a4446889110e6205402a84348033000439b800913a200542f58a2d001a293c281800f0026004472e874b05722c4c6e781cf05aa26d450c83f9016a31b401d888d1122024c40a8054802b002400a400d80120054006800100121cdc00783b7007e004c00887050052274400f800700320bc400e40298bd60c140d0829903e608c401540258a5605d200fc0010e6e002452d40198e9e1d2c29587dc801b0004004873714b600240008737145a003c00c8a7100221c1400689d10c9e007a006c3010d0204242f583b7007e004c0d0829918a2045c0068af111123d7480982d10dfd007e00783010d0200240008737145a103400c8a710bd6004453384c108961c1476e874f076e26d428e80130396007414380e91a9a068c53c86c3003e1dbc1ae8b670df60b2c065818100d239dc09783f31a01007e47388e9192622fc6b288ff0e1900760e580248033186c00ac0270361003e00087370012195401b40098022002400c800f003e18f432a8669002a009c0228307171e14cc3c487c90f8e1ecc0bc801d00523674023815d016d011e0538d8e805317b4352809d0e0a0cc464e8f650052119476d85b280531a2c34886bf03ea05fc47388e511d2211441388bf02ce0c5449189ee803f003c00c80110e0a0edc01f806b003e0bc401481a11f7a0d5c01540298052007c14382f10032003c00985ff13320082014cc7d003f0064035800f00260edc01f80110e0a00a400f85eb012e013c015c1a11be1007e00c83b7001e01ac014874b0f6600fc00480fd0116009c483801c801f006400480110e0a199c6fb8c1b0a5e022c16a83011c320bc4182801f0f121ecc01580350072104c2078edb0b66003c05584f70b5605447588079181209cc08582a916c2018c30c400f813a0044382800f199a239c422898113bd00e60f784f4806b14bc3338c19082e367c25284048057306c178852f1bee199c004803103be17ac02683828053007c3d98305002a00640098029004a00c2014c019002a004c045800901fa007c3d98305003a00962f5804e803f0c1400c8015011600240088705043e02bc3a4852f003e17ac4b9802b003a00a42be820100221c1400483050e9214bc4b9808b005613fc16a89c5004a27ec5088d4100ce228c0f340258022011c01a8a0c803f18ac00f401d80221c144b9801c803f006400a87490a5e004c27f80af043e0c1416a808b00120044382861315e2185434a86b907d60f7464e81cf12e600ac3b18557003e109c014857d0402004438289730056277c02380110e0a25cc0008025108e21245688c3f0ef500a605780090072317a012c0110e0a25cc07882bd0576130405584fd0afa16f444d889d192622fc2188a550c3e1c3200ec01f0bd1004e00985f1177d005600a85f10516066c7888743004a0d645b080030c2d005632a80270cd218f400480110e0a007416a874306020bc4057801500520804015c16715a63d6a014c655004e19a4015804700522712023ca0d13be0d7c4fb40298c7a004401a802913ad00d613389df035e2b14423884515a22174559818b076500ae32a8a54805300445098d53137a00a43f4401d803202ec00c8655004e19a4333863d0012004400e85ed0bde17f4300816f129a3abc7d580ef06623adc3a0875f0aae007c213806f180a13f42be802b0402294a015c02714aa00440048035000205a436080471fc600240088001005622b44578c3f1922304c078404793f227bc4cf89bb13e225ac0c940359e4627f2015c02703c600440158dbf13b100ae00880011826227445f89c501b630544eb401f80221c143b485c7013a00aa00ec0190caa009c33486670c7a0024008870518f21cc41468069003a007c3c487b30e82297404e802b01c20332015c0110e0a3e0466688e711d221145d988bf02ce06544e28c1513bd007e146802b003e0a8447c8762803f0ad400f835916c21d7a015c60b053e1d8200fc2b5193a012c1f98616803b0d443e4885f01de23e430582b4803300741788287003219a40aa4019803a0bc400c8f11002a007c14380351cba138429f81b718f21da400887050b8e20ec2f585ed004e3e040108d230eda02ac0154019802a007400f82f10032310402380a701462d8403485ef012e18441f9805c808f0bc46208065050e0c4402282ed00422d9c07b81490355006600e82f10cd20062015c8e71236) (ReplayFast.packedGroup 6 0x1f7c00f400d800e000439a81a31db20d4452c89290771002e00380010e6a066c0d18ed900161a9435c850914b1002e0008735000e3b640d18e5b001324a452c4003800e000439a8ed90006280400486cf1cb500260038ed900021cd40018a0102562d843c4800914ee006c5428011001622d44748e2706ba2bbc0898a588017001c76c80010e6a000c50086bb0d721a54008801b150a002453b86c30cf207d44a88a58800700440008735000e3b6400d8a85001229dc361800311ce010400e4003800600440008735000e3b6400d8a85001229dc36185b1001a003c30886170c7a002c0d081a3139e247400a88e511d223b441388b3117e1fec0178019142e1e6c5fe869917e6004413380010e6a001c4968991062e0eb41d882e3023e04f4402401986a21f3c3b3400f800e000439a8ed900362a145b0800f00320d741b1836f142e27a43e7817116f100660008735000e06844e78ed916c2047434a80190f12007e10f8a58803300440008735000e3b6400d8a85001229dc36185b1125a2644713820b11ca23a445988bf005e00745fe82670c9e0064389401d800e000439a80611db1003e0038ed90d2a0034001801100021cd400d8a85001229dc36186150c7a002c0078c51139e007471388e9117e2ff4030401d800e3b6435c8c9d0f1201f2007c0010e6a001c76c801b001d00360008735000e3b646f3800d0d722d843028c9d01bd00360008735000e3b6442286cf00021cd40038ed900362a1449f8a1706c6002453b80110f3617ac00186c30082239447687fb104e379c397876506620c5c081800d0c32003e0298a58801b0cc40d082ab139e02641338dff017a0eb417189b2800700440008735000e3b6400d8a85001229dc3618961125a2644382800d123a007400785eb1bce180c00181bf0eca29bc04480150f1211d41fa833111ce23945158bb3104e22cc3208c6b02460c5c18a802f07fa10040be823f04d9003e0008735000e003c52c401d80362a141b18060802b1b0c0208e27142e1e245e0400b80362a141b1836f142e27a41a882870015003e0038ed9001a247400880010e6a006c542800914ee1b0c2d8892d1322087c49f8789142e010447288e9116622fc017800f0d2a2d843ac860f0cee047422d8015139e099c5fe817b0c9e006623b84970091005600080070012004438287371f7a00cc2a5400f8022000439a80071db2006c542800914ee1b0c49f8a17008223b43fd88e5104e239c41b8363043e1e241e1800d123a16c44b08991037e1d946ec861307ea120419889cf032228ac0f88fd3062e0c54133864f154a29340fc83b107fe017a006c3eb00021cd40038ed90d76003404b805114b100360008735000e3b641ab81a30d76016c008801b150a002453b86c30e5e17c42f78de7127e06fc40c82b31f56028c50b85570bb2172404d804109ee239c28284248013000439a80071db200243678d9c8013001c00087351db20d4c50b80af0f1217b400d8a8500220cc41a3835914020d8c00489b3001a273c13382e3075a216c42c8827164a0c5462781f50d7e24ba006c0010e6a001c76c834714020d8c19885ed0d4a00440d082991bb20014537866b0029002600380010e6a3b641a98a1700362a141a38a0106c602bc3ad835906621e242f686a50022002400689e9001e273c0d0830300e2001453780159eba1b24348804103ea356a007c33104ce2a2c4a9885903ea2c9449786bf189d003600380010e6a003463e8a6e801b000439a800705de0a1c76c83470022006c54280af0f120d4c50b875b001203f45158a0106c63274382861b18d619cc1fc840317f629341f9852d1f4500261a38a0106c632741ac8357066217b43528537029e0fd426380c30cae001424989cf14de066c15282ab08ca099c69286c900d227a402080bd11da03ec3fd815b0761001e00087370012001c00682a7006d003600087370012003c4e880070cce00440068c1b0a5e0b5418082f10e9228646e78789002a00942258369003202ac6d1884511ce1dbc35f86c91b3e29c200cc3690022000439b8019108a239c3b8876f0afa1b240698a7080330da45628afb14e100560038667001a14bc3a487890012306c1788dcf00021cdc1808a1905aa003c02189b513a200443828a67006a00e428c816514e2009c1fc8643035e045431288a7115a22bc59a8c3f03aa32442e18c0b057e12d406c81730371003600480010e6e26d4003866700221c145278015003200740068e5c803b000439b81388033000439b80091432141c003866700221c1429a84e102ea373c225818f016a0da44938849108a20344738a5b09d21dbc01883f900e9005600480010e6e26d400383011e2200543ea82cc802b0024003866706021a040008737149e00443828a671dba3bdc00480070cce0c04340844b074a00042838737001e27444b289951262004400a8dcf050e006447388e511d6246c41388b3187e1394273858b02c215641fc80ab00422d9c5b78b5d1d36280c35f84950dda29e4017802c8033001c33380090022000439b8b9d10661db41ae8a790d7e1b247278b670bda29c40e08d1d018e037200ac0010a0e1cdc4b28995002202d460182dd1122246c64888e71a6602c456382bf0eda0ddc0d286bf107229c2007c0070cce002400880010e6e0c140d085a71bb6)) (q (ReplayFast.packedGroup 4 0x1c76c8a591daa014402985eb020900360038ed900021cd400c83510016000c53280110e0a1cdc216800d003a184c30c872f0bd6379c1fa876100c63d64156808f011a1f641e0803315de111427e803c803b000439a8011000e3b640018a6500160064006842d06a21a5435c8b610d761f6406f8de70c2a0fc4034828b18823d647b7895b1aae004c00dc7e70255004e008800700021cd453b8ed90032394454286c3000629943cc89e90e0a1cdc500836f14b2082c0198bde801b10b453b83511456004c2608515003a1a5435c8b6101be379c034861507ba0fac3ec800d003e273a006c351001a00fc00d401f93d2072c327801f14de1b0455d88ad17661fe445e8d650e1a1c444d9878904b60bfc66f401f839a18ca00ec6130c3217bc5b5876480370d4417e8fbd055a041c397814d0c25006600380010e6a000c76c80110e0a033c52c401596c21cbc30b815d0ec9003e1ac80570d4a36740028f6f051602a2006c3031c1d002e00380010e6a0314005800700021cd476c8011150a0034361800e801b001c000873500163b64006800f94ee021452c400d8cea004400380010e6a000c5328a850f32002c50081a31db21c1439b800f06a200341438a5913d200cc494836f0a961d9422d86950415003e0008735000e000c76c80110e0a) (q (ReplayFast.packedGroup 3 0x1782000c00d000e3b6400087350016001435c80030c2e17ac00b4003800e3b6400286b900b2003400c83510016000c1e1801500c500160038ed900320d440058003000a1cbc0048d9d0992003c2ba400980021cd400380050512280414689e91db200641a880110e0a1cdc53b801d0d2a2d840048e5100261d8c54287890d860dbc1058a5908b600cc08689888013001c00e8ed90d76000439a8008800b001c76c801906a2002c0018f59055a0bfc6ab80050036007a002c6a50bda00142648062803f0064003800b1eb23b641a882ad05fe355c00e869516c23dbc009401d800e3b6400c8351169e003400c80010e6a) (ReplayFast.packedGroup 0 0x38ed9001600641a88001050e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1095575 : (runProg 6 (evenMask 217) (s1095575,get4 s1095575 0) p1095575).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h45 h58 h90 h105 h106 h114 h123 h125
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1095575 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3353,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1034,Z4087,Z1034,Z1034⟩,Z1752,(R u114 Z2571 114)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3707,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1213,Z4164,Z1213,Z1213⟩,(R u70 Z1938 70),Z2729⟩,⟨⟨Z579,Z3906,Z579,Z579⟩,(R u90 Z1414 90),Z2224,Z2857⟩,⟨⟨(R u65 Z824 65),(R Z3998 u45 45),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1565,Z2388,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3434,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u6 Z1074 6),(R Z4104 u45 45),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1794,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z448,Z3763,Z448,Z448⟩,(R u90 Z1301 90),(R u71 Z1988 71),Z2782⟩,⟨⟨(R u6 Z647 6),Z3924,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1466,Z2240,Z2903⟩,⟨⟨(R u114 (R u90 Z886 90) 114),Z4019,(R u114 (R u90 Z886 90) 114),(R u114 (R u90 Z886 90) 114)⟩,Z1585,Z2422,Z3276⟩⟩,⟨⟨⟨Z187,Z3572,Z187,Z187⟩,⟨(R u7 Z1129 7),(R Z4122 u106 106),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1830,Z2653⟩,⟨⟨Z506,Z3830,Z506,Z506⟩,(R Z1347 u59 59),Z2028,Z2807⟩,⟨⟨(R u7 Z697 7),Z3950,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1511,(R Z2272 u106 106),Z3095⟩,⟨⟨Z942,(R Z4037 u106 106),Z942,Z942⟩,Z1620,Z2460,Z3299⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3618,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1174,Z4142,Z1174,Z1174⟩,Z1880,(R u114 Z2684 114)⟩,⟨⟨Z550,Z3880,Z550,Z550⟩,Z1385,Z2177,Z2837⟩,⟨⟨Z752,Z3973,Z752,Z752⟩,Z1537,Z2345,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z986,Z4069,Z986,Z986⟩,(R u65 Z1676 65),Z2483,Z3316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3376,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1043,(R Z4091 u106 106),Z1043,Z1043⟩,Z1763,(R u114 Z2579 114)⟩,⟨⟨Z368,Z3716,Z368,Z368⟩,(R u121 (R u90 Z1249 90) 121),(R u70 Z1946 70),Z2745⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3912,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1418,Z2228,Z2871⟩,⟨⟨(R u65 Z832 65),Z4004,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1570,Z2399,Z3264⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3443,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u70 Z1091 70),Z4109,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1799,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R Z469 u106 106),Z3787,(R Z469 u106 106),(R Z469 u106 106)⟩,(R u90 Z1309 90),(R u71 Z1999 71),(R u114 Z2786 114)⟩,⟨⟨(R u70 Z667 70),Z3931,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1477 u125 125),Z2254,Z2909⟩,⟨⟨Z902,(R Z4023 u45 45),Z902,Z902⟩,Z1604,Z2430,Z3280⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3578,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u71 Z1144 71),Z4127,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1837,Z2657⟩,⟨⟨Z516,Z3854,Z516,Z516⟩,Z1365,Z2049,Z2811⟩,⟨⟨(R u71 Z720 71),Z3956,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1516,Z2311,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z950,Z4042,Z950,Z950⟩,Z1634,Z2464,Z3303⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3645,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1184,Z4146,Z1184,Z1184⟩,Z1889,(R u114 Z2688 114)⟩,⟨⟨Z557,Z3884,Z557,Z557⟩,Z1395,(R (R Z2194 u41 41) u59 59),Z2841⟩,⟨⟨Z761,Z3977,Z761,Z761⟩,Z1541,Z2359,Z3211⟩,⟨⟨Z998,Z4074,Z998,Z998⟩,(R Z1687 u105 105),Z2487,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3384,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1053 u69 69),Z4096,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1775,(R (R u114 Z2588 114) u122 122)⟩,⟨⟨(R u65 Z402 65),Z3724,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1257 121),(R u70 Z1951 70),(R Z2751 u125 125)⟩,⟨⟨Z613,Z3916,Z613,Z613⟩,Z1426,Z2232,Z2882⟩,⟨⟨Z845,Z4009,Z845,Z845⟩,Z1575,Z2411,Z3268⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3491,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z1099 70),(R Z4113 u106 106),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1820,Z2639⟩,⟨⟨Z480,Z3801,Z480,Z480⟩,(R (R u90 Z1319 90) u122 122),(R u71 Z2004 71),(R u114 Z2791 114)⟩,⟨⟨(R u70 Z674 70),Z3935,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1481,Z2258,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z913,Z4028,Z913,Z913⟩,Z1611,Z2435,Z3284⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3596,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u71 Z1152 71),Z4131,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1847,Z2667⟩,⟨⟨Z525,Z3861,Z525,Z525⟩,(R Z1373 u123 123),Z2060,Z2815⟩,⟨⟨(R u71 Z727 71),Z3960,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u90 Z1520 90),(R Z2326 u125 125),(R Z3104 u122 122)⟩,⟨⟨Z972,Z4046,Z972,Z972⟩,Z1638,Z2468,Z3307⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3654,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1194,Z4156,Z1194,Z1194⟩,(R Z1901 u69 69),Z2693⟩,⟨⟨Z564,Z3897,Z564,Z564⟩,(R u90 Z1405 90),Z2205,Z2846⟩,⟨⟨Z781,Z3986,Z781,Z781⟩,Z1549,Z2371,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z1002,Z4078,Z1002,Z1002⟩,(R u114 Z1722 114),(R u121 (R u114 Z2523 114) 121),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3390,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1057,Z4100,Z1057,Z1057⟩,Z1783,(R (R u114 Z2593 114) u122 122)⟩,⟨⟨(R Z417 u105 105),Z3759,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u90 Z1296 90),(R u7 Z1965 7),Z2756⟩,⟨⟨(R Z627 u69 69),Z3920,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1454 u25 25) u61 61),Z2236,Z2887⟩,⟨⟨(R u90 Z876 90),Z4014,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1581,Z2418,Z3272⟩⟩,⟨⟨⟨Z141,Z3512,Z141,Z141⟩,⟨Z1105,(R Z4118 u106 106),Z1105,Z1105⟩,Z1825,(R Z2645 u123 123)⟩,⟨⟨Z493,Z3826,Z493,Z493⟩,Z1330,Z2019,(R u114 Z2796 114)⟩,⟨⟨Z682,Z3940,Z682,Z682⟩,(R Z1507 u26 26),Z2268,(R u58 (R (R Z2972 u26 26) u50 50) 58)⟩,⟨⟨Z931,Z4033,Z931,Z931⟩,Z1616,Z2450,Z3294⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3614,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1158,(R Z4137 u45 45),Z1158,Z1158⟩,Z1851,(R u114 Z2677 114)⟩,⟨⟨Z529,Z3866,Z529,Z529⟩,Z1381,(R u58 Z2136 58),Z2823⟩,⟨⟨Z735,Z3968,Z735,Z735⟩,(R u90 Z1526 90),Z2340,Z3199⟩,⟨⟨Z976,Z4065,Z976,Z976⟩,(R u1 Z1653 1),Z2473,Z3311⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3663,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1204,Z4160,Z1204,Z1204⟩,(R u6 Z1915 6),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z575,Z3902,Z575,Z575⟩,Z1410,(R (R Z2220 u105 105) u123 123),Z2853⟩,⟨⟨Z789,Z3992,Z789,Z789⟩,Z1561,(R Z2380 u106 106),Z3246⟩,⟨⟨Z1019,Z4082,Z1019,Z1019⟩,Z1746,(R u121 Z2531 121),Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3372,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1035,Z4088,Z1035,Z1035⟩,Z1754,(R u114 Z2573 114)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3708,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1214,Z4165,Z1214,Z1214⟩,(R u70 Z1940 70),Z2736⟩,⟨⟨Z580,Z3909,Z580,Z580⟩,(R u90 Z1415 90),Z2225,Z2858⟩,⟨⟨(R u65 Z826 65),Z3999,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1566,Z2389,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3436,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u6 Z1077 6),Z4105,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1795,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u90 Z450 90),Z3764,(R u90 Z450 90),(R u90 Z450 90)⟩,(R u90 Z1303 90),(R u71 Z1993 71),Z2783⟩,⟨⟨(R u6 Z648 6),Z3927,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1468,Z2241,Z2906⟩,⟨⟨(R u114 (R u90 Z889 90) 114),Z4020,(R u114 (R u90 Z889 90) 114),(R u114 (R u90 Z889 90) 114)⟩,Z1586,Z2424,Z3277⟩⟩,⟨⟨⟨Z188,Z3574,Z188,Z188⟩,⟨(R u7 Z1130 7),(R Z4123 u45 45),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1833,Z2654⟩,⟨⟨Z507,Z3831,Z507,Z507⟩,Z1354,Z2033,Z2808⟩,⟨⟨(R u7 Z704 7),Z3951,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u90 Z1512 90),(R Z2275 u106 106),Z3096⟩,⟨⟨Z945,Z4038,Z945,Z945⟩,Z1622,Z2461,Z3300⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3619,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1176,Z4143,Z1176,Z1176⟩,Z1883,(R u114 Z2685 114)⟩,⟨⟨Z551,Z3881,Z551,Z551⟩,Z1392,Z2179,Z2838⟩,⟨⟨Z755,Z3974,Z755,Z755⟩,Z1538,(R Z2354 u45 45),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z987,Z4071,Z987,Z987⟩,(R u65 Z1679 65),Z2484,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3378,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1045,Z4092,Z1045,Z1045⟩,Z1769,(R u114 Z2580 114)⟩,⟨⟨(R u1 Z379 1),Z3719,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u121 (R u90 Z1251 90) 121),(R u70 Z1947 70),(R Z2747 u125 125)⟩,⟨⟨Z607,Z3913,Z607,Z607⟩,Z1419,Z2229,Z2878⟩,⟨⟨(R u65 Z835 65),Z4006,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1571,Z2401,Z3265⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3463,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1093 70),Z4110,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1800,Z2623⟩,⟨⟨Z474,Z3789,Z474,Z474⟩,(R u90 Z1312 90),(R u71 Z2000 71),Z2787⟩,⟨⟨(R u70 Z668 70),Z3932,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1478 u125 125),Z2255,Z2910⟩,⟨⟨Z903,Z4024,Z903,Z903⟩,Z1608,Z2432,Z3281⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3579,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u71 Z1146 71),Z4128,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1839,Z2664⟩,⟨⟨Z519,Z3858,Z519,Z519⟩,(R Z1370 u123 123),Z2051,Z2812⟩,⟨⟨(R u71 Z721 71),(R Z3957 u106 106),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1517,(R (R Z2323 u105 105) u125 125),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z951,Z4043,Z951,Z951⟩,Z1635,Z2465,Z3304⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3651,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1190,Z4153,Z1190,Z1190⟩,Z1892,(R u114 Z2689 114)⟩,⟨⟨Z559,Z3885,Z559,Z559⟩,(R u90 Z1402 90),(R Z2195 u59 59),Z2843⟩,⟨⟨Z766,Z3978,Z766,Z766⟩,Z1544,Z2363,Z3231⟩,⟨⟨Z999,Z4075,Z999,Z999⟩,Z1693,(R u121 (R u114 Z2516 114) 121),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3385,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1054 u69 69),Z4097,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1777,(R (R u114 Z2589 114) u122 122)⟩,⟨⟨(R u65 Z405 65),Z3746,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1258 121),Z1952,(R Z2752 u125 125)⟩,⟨⟨Z616,(R Z3917 u106 106),Z616,Z616⟩,Z1428,Z2233,Z2883⟩,⟨⟨(R (R Z870 u26 26) u50 50),Z4010,(R (R Z870 u26 26) u50 50),(R (R Z870 u26 26) u50 50)⟩,Z1576,Z2412,Z3269⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3508,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z1100 70),(R (R Z4114 u45 45) u106 106),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1821,(R Z2641 u123 123)⟩,⟨⟨Z481,Z3803,Z481,Z481⟩,(R (R u90 Z1320 90) u122 122),Z2005,(R u114 Z2792 114)⟩,⟨⟨(R u70 Z676 70),Z3936,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1483,Z2259,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z916,Z4029,Z916,Z916⟩,Z1612,Z2444,Z3291⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3603,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u71 Z1153 71),(R Z4132 u45 45),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1848,(R u114 Z2674 114)⟩,⟨⟨Z526,Z3862,Z526,Z526⟩,(R Z1374 u123 123),Z2061,Z2817⟩,⟨⟨(R u71 Z729 71),(R Z3962 u45 45),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1522,(R (R Z2327 u105 105) u125 125),Z3158⟩,⟨⟨Z973,Z4047,Z973,Z973⟩,Z1639,Z2469,Z3308⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3656,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1196,Z4157,Z1196,Z1196⟩,(R Z1902 u69 69),Z2698⟩,⟨⟨Z566,Z3898,Z566,Z566⟩,Z1406,Z2214,Z2847⟩,⟨⟨Z784,Z3987,Z784,Z784⟩,Z1550,(R Z2376 u106 106),(R Z3236 u59 59)⟩,⟨⟨Z1003,(R Z4079 u106 106),Z1003,Z1003⟩,(R u114 Z1725 114),(R u121 Z2525 121),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3425,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u6 Z1060 6),Z4101,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1784,Z2594⟩,⟨⟨Z421,Z3760,Z421,Z421⟩,(R u90 Z1297 90),(R u7 Z1971 7),Z2757⟩,⟨⟨(R Z628 u69 69),(R Z3921 u45 45),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1456,Z2237,Z2888⟩,⟨⟨(R u114 (R u90 Z880 90) 114),Z4015,(R u114 (R u90 Z880 90) 114),(R u114 (R u90 Z880 90) 114)⟩,Z1582,Z2419,Z3273⟩⟩,⟨⟨⟨Z161,Z3515,Z161,Z161⟩,⟨Z1110,(R Z4119 u106 106),Z1110,Z1110⟩,Z1826,(R Z2646 u123 123)⟩,⟨⟨Z496,Z3827,Z496,Z496⟩,(R (R Z1344 u25 25) u59 59),Z2022,(R u114 Z2797 114)⟩,⟨⟨Z686,Z3942,Z686,Z686⟩,(R u90 Z1508 90),Z2269,Z3052⟩,⟨⟨Z933,Z4034,Z933,Z933⟩,Z1617,Z2455,Z3295⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3615,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1163,(R Z4138 u45 45),Z1163,Z1163⟩,Z1852,Z2678⟩,⟨⟨Z533,Z3868,Z533,Z533⟩,Z1382,(R u58 Z2137 58),Z2834⟩,⟨⟨Z739,Z3970,Z739,Z739⟩,Z1531,Z2341,Z3200⟩,⟨⟨Z977,(R Z4066 u106 106),Z977,Z977⟩,(R (R Z1661 u41 41) u49 49),Z2474,Z3313⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3665,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1207,Z4161,Z1207,Z1207⟩,(R u6 Z1920 6),(R Z2724 u61 61)⟩,⟨⟨Z576,Z3903,Z576,Z576⟩,Z1411,(R Z2221 u123 123),Z2854⟩,⟨⟨Z792,(R Z3993 u106 106),Z792,Z792⟩,Z1562,(R Z2381 u106 106),Z3247⟩,⟨⟨Z1022,Z4084,Z1022,Z1022⟩,Z1748,(R u121 Z2532 121),Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3373,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1039,Z4089,Z1039,Z1039⟩,Z1757,(R u114 Z2574 114)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3710,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1215,Z4166,Z1215,Z1215⟩,(R u70 Z1941 70),Z2738⟩,⟨⟨Z583,Z3910,Z583,Z583⟩,(R u90 Z1416 90),Z2226,Z2859⟩,⟨⟨(R u65 Z828 65),Z4000,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1567,Z2390,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3437,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1086 70),Z4107,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1797,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u90 Z453 90),Z3784,(R u90 Z453 90),(R u90 Z453 90)⟩,(R u90 Z1306 90),(R u71 Z1994 71),(R u114 Z2784 114)⟩,⟨⟨(R u70 Z661 70),Z3928,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1471,Z2242,Z2907⟩,⟨⟨Z898,(R Z4021 u106 106),Z898,Z898⟩,Z1587,Z2425,Z3278⟩⟩,⟨⟨⟨Z189,Z3575,Z189,Z189⟩,⟨(R u71 Z1139 71),Z4124,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1834,Z2655⟩,⟨⟨Z510,Z3832,Z510,Z510⟩,Z1356,Z2045,Z2809⟩,⟨⟨Z709,Z3952,Z709,Z709⟩,(R u90 Z1513 90),Z2304,Z3097⟩,⟨⟨Z947,(R Z4039 u45 45),Z947,Z947⟩,Z1626,Z2462,Z3301⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3620,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1178,Z4144,Z1178,Z1178⟩,Z1884,(R u114 Z2686 114)⟩,⟨⟨Z552,Z3882,Z552,Z552⟩,Z1393,(R (R Z2191 u41 41) u59 59),Z2839⟩,⟨⟨Z758,Z3975,Z758,Z758⟩,Z1539,Z2357,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z993,Z4072,Z993,Z993⟩,(R u65 Z1682 65),Z2485,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3380,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1048,(R Z4093 u45 45),Z1048,Z1048⟩,Z1772,(R u114 Z2583 114)⟩,⟨⟨(R u65 Z396 65),Z3721,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 (R u90 Z1252 90) 121),(R u70 Z1949 70),(R Z2748 u125 125)⟩,⟨⟨Z610,Z3914,Z610,Z610⟩,Z1420,Z2230,Z2880⟩,⟨⟨(R u65 Z837 65),Z4007,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1572,Z2409,Z3266⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3470,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1095 70),Z4111,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1801,Z2626⟩,⟨⟨Z477,Z3791,Z477,Z477⟩,(R (R u90 Z1317 90) u122 122),(R u71 Z2002 71),Z2788⟩,⟨⟨(R u70 Z670 70),Z3933,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1479 u125 125),Z2256,Z2911⟩,⟨⟨Z905,Z4026,Z905,Z905⟩,Z1609,Z2433,Z3282⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3591,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u71 Z1148 71),Z4129,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1840,Z2665⟩,⟨⟨Z521,Z3859,Z521,Z521⟩,(R Z1371 u123 123),Z2054,Z2813⟩,⟨⟨(R u71 Z723 71),(R Z3958 u106 106),(R u71 Z723 71),(R u71 Z723 71)⟩,(R u90 Z1518 90),(R Z2324 u105 105),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z957,Z4044,Z957,Z957⟩,Z1636,Z2466,Z3305⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3652,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1191,Z4154,Z1191,Z1191⟩,Z1895,Z2690⟩,⟨⟨Z562,Z3886,Z562,Z562⟩,(R u90 Z1403 90),Z2201,Z2844⟩,⟨⟨Z777,Z3980,Z777,Z777⟩,Z1546,Z2365,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z1000,Z4076,Z1000,Z1000⟩,Z1695,(R u121 (R u114 Z2519 114) 121),Z3324⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3386,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1055 u69 69),Z4098,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1778,(R (R u114 Z2591 114) u122 122)⟩,⟨⟨(R u65 Z408 65),Z3756,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1260 121),Z1958,Z2753⟩,⟨⟨Z622,(R Z3918 u106 106),Z622,Z622⟩,(R (R Z1450 u25 25) u61 61),Z2234,Z2884⟩,⟨⟨(R u90 Z873 90),Z4011,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1578,Z2414,Z3270⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3509,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z1102 70),(R Z4115 u106 106),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1823,(R Z2642 u123 123)⟩,⟨⟨Z484,Z3806,Z484,Z484⟩,(R (R u90 Z1321 90) u122 122),Z2011,Z2793⟩,⟨⟨(R u70 Z677 70),Z3937,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1484,Z2266,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z926,Z4030,Z926,Z926⟩,Z1613,Z2445,Z3292⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3610,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u71 Z1155 71),(R Z4134 u45 45),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1849,(R u114 Z2675 114)⟩,⟨⟨Z527,Z3863,Z527,Z527⟩,Z1375,Z2062,Z2818⟩,⟨⟨(R u71 Z730 71),Z3964,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1523,(R (R Z2328 u105 105) u125 125),(R Z3182 u61 61)⟩,⟨⟨Z974,Z4063,Z974,Z974⟩,Z1640,Z2471,Z3309⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3658,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1200,Z4158,Z1200,Z1200⟩,Z1905,Z2700⟩,⟨⟨Z568,Z3900,Z568,Z568⟩,Z1408,(R (R Z2217 u105 105) u123 123),Z2849⟩,⟨⟨Z786,Z3988,Z786,Z786⟩,Z1553,(R Z2377 u106 106),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z1004,Z4080,Z1004,Z1004⟩,(R u114 Z1731 114),(R u121 Z2528 121),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3432,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u6 Z1069 6),(R Z4102 u106 106),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1786,Z2604⟩,⟨⟨Z425,Z3761,Z425,Z425⟩,(R u90 Z1298 90),(R u7 Z1976 7),(R u114 Z2780 114)⟩,⟨⟨Z633,(R Z3922 u45 45),Z633,Z633⟩,Z1460,Z2238,Z2890⟩,⟨⟨(R u90 Z882 90),Z4017,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1583,Z2420,Z3274⟩⟩,⟨⟨⟨Z162,Z3524,Z162,Z162⟩,⟨(R u7 Z1116 7),(R Z4120 u106 106),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1827,Z2647⟩,⟨⟨Z503,Z3828,Z503,Z503⟩,(R (R Z1345 u25 25) u59 59),Z2023,Z2803⟩,⟨⟨(R u7 Z688 7),Z3944,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1509,(R Z2270 u106 106),(R u58 Z3066 58)⟩,⟨⟨Z935,Z4035,Z935,Z935⟩,Z1618,Z2456,Z3296⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3616,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1170,(R Z4139 u45 45),Z1170,Z1170⟩,(R (R Z1874 u5 5) u45 45),Z2681⟩,⟨⟨Z534,Z3874,Z534,Z534⟩,Z1383,(R Z2139 u41 41),Z2835⟩,⟨⟨Z745,Z3971,Z745,Z745⟩,Z1534,Z2342,Z3204⟩,⟨⟨Z981,Z4067,Z981,Z981⟩,(R u65 Z1670 65),Z2479,Z3314⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3670,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1210,Z4162,Z1210,Z1210⟩,(R u6 Z1921 6),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z577,Z3904,Z577,Z577⟩,(R u90 Z1412 90),(R (R Z2222 u105 105) u123 123),Z2855⟩,⟨⟨(R u1 Z804 1),(R Z3994 u106 106),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1563,Z2382,Z3257⟩,⟨⟨(R Z1025 u5 5),Z4085,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1749,(R u114 Z2568 114),Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3375,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1041,Z4090,Z1041,Z1041⟩,Z1760,(R u114 Z2577 114)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3712,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u121 (R u90 Z1246 90) 121),Z4167,(R u121 (R u90 Z1246 90) 121),(R u121 (R u90 Z1246 90) 121)⟩,(R u70 Z1944 70),Z2739⟩,⟨⟨Z592,Z3911,Z592,Z592⟩,(R u90 Z1417 90),Z2227,Z2869⟩,⟨⟨(R u65 Z830 65),Z4003,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1569,Z2392,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3439,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1089 70),Z4108,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1798,(R Z2619 u59 59)⟩,⟨⟨(R u90 Z459 90),Z3786,(R u90 Z459 90),(R u90 Z459 90)⟩,(R u90 Z1307 90),(R u71 Z1997 71),(R u114 Z2785 114)⟩,⟨⟨(R u70 Z664 70),Z3930,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1476 u125 125),Z2243,Z2908⟩,⟨⟨Z900,Z4022,Z900,Z900⟩,Z1595,Z2427,Z3279⟩⟩,⟨⟨⟨Z190,Z3577,Z190,Z190⟩,⟨(R u71 Z1142 71),Z4126,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1835,Z2656⟩,⟨⟨Z512,Z3849,Z512,Z512⟩,Z1360,Z2048,Z2810⟩,⟨⟨(R u71 Z714 71),Z3954,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u90 Z1514 90),Z2306,Z3098⟩,⟨⟨Z948,Z4040,Z948,Z948⟩,Z1628,Z2463,Z3302⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3623,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1181,Z4145,Z1181,Z1181⟩,Z1886,(R u114 Z2687 114)⟩,⟨⟨Z553,Z3883,Z553,Z553⟩,Z1394,(R (R Z2193 u41 41) u59 59),Z2840⟩,⟨⟨Z760,Z3976,Z760,Z760⟩,Z1540,Z2358,(R Z3210 u122 122)⟩,⟨⟨Z995,Z4073,Z995,Z995⟩,(R u65 Z1685 65),Z2486,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3382,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1051 u69 69),Z4094,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1774,(R u114 Z2586 114)⟩,⟨⟨(R u65 Z399 65),Z3722,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1255 121),(R u70 Z1950 70),(R Z2750 u125 125)⟩,⟨⟨Z612,Z3915,Z612,Z612⟩,Z1421,Z2231,Z2881⟩,⟨⟨Z840,Z4008,Z840,Z840⟩,Z1573,Z2410,Z3267⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3472,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z1097 70),Z4112,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1804,Z2632⟩,⟨⟨Z478,Z3792,Z478,Z478⟩,(R (R u90 Z1318 90) u122 122),(R u71 Z2003 71),(R u114 Z2790 114)⟩,⟨⟨(R u70 Z673 70),Z3934,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1480 u125 125),Z2257,(R u121 Z2943 121)⟩,⟨⟨Z907,Z4027,Z907,Z907⟩,Z1610,Z2434,Z3283⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3593,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u71 Z1150 71),Z4130,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1846,Z2666⟩,⟨⟨Z522,Z3860,Z522,Z522⟩,(R Z1372 u123 123),Z2059,Z2814⟩,⟨⟨(R u71 Z726 71),Z3959,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u90 Z1519 90),(R (R Z2325 u105 105) u125 125),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z970,Z4045,Z970,Z970⟩,Z1637,Z2467,Z3306⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3653,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1193,Z4155,Z1193,Z1193⟩,(R Z1900 u69 69),Z2691⟩,⟨⟨Z563,Z3896,Z563,Z563⟩,(R u90 Z1404 90),Z2203,Z2845⟩,⟨⟨Z778,Z3982,Z778,Z778⟩,Z1547,Z2369,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z1001,Z4077,Z1001,Z1001⟩,Z1704,(R u121 (R u114 Z2522 114) 121),Z3327⟩⟩⟩,⟨⟨⟨⟨Z35,Z3388,Z35,Z35⟩,⟨(R Z1056 u69 69),Z4099,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1780,(R (R u114 Z2592 114) u122 122)⟩,⟨⟨(R u65 Z411 65),Z3758,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1261 121),(R u7 Z1962 7),Z2755⟩,⟨⟨Z625,Z3919,Z625,Z625⟩,(R (R Z1451 u25 25) u61 61),Z2235,Z2885⟩,⟨⟨(R u114 Z875 114),Z4012,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1579,Z2416,Z3271⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3510,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z1103 70),(R Z4117 u106 106),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1824,(R Z2644 u123 123)⟩,⟨⟨Z490,Z3823,Z490,Z490⟩,Z1322,Z2016,Z2794⟩,⟨⟨(R u70 Z679 70),Z3938,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1485,Z2267,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z929,Z4031,Z929,Z929⟩,Z1614,Z2449,Z3293⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3613,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1156 71),(R Z4136 u45 45),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1850,(R u114 Z2676 114)⟩,⟨⟨Z528,Z3864,Z528,Z528⟩,Z1380,Z2135,Z2819⟩,⟨⟨(R u71 Z732 71),Z3967,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u90 Z1525 90),Z2329,Z3198⟩,⟨⟨Z975,Z4064,Z975,Z975⟩,(R u1 Z1644 1),Z2472,Z3310⟩⟩,⟨⟨⟨Z315,Z3660,Z315,Z315⟩,⟨Z1202,Z4159,Z1202,Z1202⟩,(R u6 Z1909 6),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z574,Z3901,Z574,Z574⟩,Z1409,(R (R Z2219 u105 105) u123 123),Z2850⟩,⟨⟨Z787,Z3990,Z787,Z787⟩,Z1558,(R Z2378 u106 106),Z3245⟩,⟨⟨Z1013,(R Z4081 u45 45),Z1013,Z1013⟩,(R Z1741 u106 106),(R u121 Z2529 121),Z3335⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3433,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u6 Z1073 6),Z4103,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1789,Z2613⟩,⟨⟨Z434,Z3762,Z434,Z434⟩,(R u90 Z1300 90),(R u7 Z1978 7),Z2781⟩,⟨⟨(R u6 Z635 6),Z3923,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1465,Z2239,Z2896⟩,⟨⟨(R u114 Z884 114),Z4018,(R u114 Z884 114),(R u114 Z884 114)⟩,Z1584,Z2421,Z3275⟩⟩,⟨⟨⟨Z163,Z3546,Z163,Z163⟩,⟨(R u7 Z1122 7),(R Z4121 u106 106),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1828,Z2652⟩,⟨⟨Z504,Z3829,Z504,Z504⟩,(R (R Z1346 u25 25) u59 59),Z2025,Z2806⟩,⟨⟨(R u7 Z691 7),Z3946,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1510,(R Z2271 u106 106),(R Z3077 u59 59)⟩,⟨⟨Z939,Z4036,Z939,Z939⟩,Z1619,Z2458,Z3297⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3617,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1172,Z4141,Z1172,Z1172⟩,Z1879,Z2682⟩,⟨⟨Z537,Z3875,Z537,Z537⟩,Z1384,Z2170,Z2836⟩,⟨⟨Z749,Z3972,Z749,Z749⟩,Z1535,Z2343,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z984,(R Z4068 u45 45),Z984,Z984⟩,(R u65 Z1673 65),Z2482,Z3315⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3696,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1212,Z4163,Z1212,Z1212⟩,(R u70 Z1935 70),Z2727⟩,⟨⟨Z578,Z3905,Z578,Z578⟩,(R u90 Z1413 90),Z2223,Z2856⟩,⟨⟨(R u65 Z821 65),Z3996,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1564,Z2387,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z1032,Z4086,Z1032,Z1032⟩,Z1751,(R u114 Z2570 114),Z3351⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1095575 ok1095575)
