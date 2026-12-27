import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s1835598 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3440993) (lf 548883) (lf 548883)) (lf 7315234853) (lf 128106595147913) (lf 1908841)) (node (node (lf 47832447049751) (lf 105564391079976) (lf 47832447049751) (lf 47832447049751)) (lf 103366442524820) (lf 16040730831) (lf 131407411994831)) (node (node (lf 10805813397) (lf 131954818023496) (lf 10805813397) (lf 10805813397)) (lf 35738222026797) (lf 53332287348809) (lf 1720442135784570942)) (node (lf 30239321546787) (lf 12953575601) (lf 9298167940976811344028) (lf 3195179))) (node (node (node (lf 1417373) (lf 3342701) (lf 1417373) (lf 1417373)) (lf 3154468903) (lf 58829979607107) (lf 59930565173323)) (node (node (lf 84628054252200188107210772) (lf 117659824472116) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 104465954168982) (lf 12396716465226540220488) (lf 16175194289)) (node (node (lf 10805829783) (lf 138552827412566) (lf 10805829783) (lf 10805829783)) (lf 106115557187765) (lf 15101272217) (lf 3227907)) (node (lf 127005338427555) (lf 1630403) (lf 123710025195727) (lf 3506491))) (node (node (node (lf 3422773267) (lf 3375485) (lf 3422773267) (lf 3422773267)) (lf 8781505959783715651750) (lf 5436448843) (lf 62129722712109)) (node (node (lf 7969822190145161560200) (lf 126456051843126) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101717107974297) (lf 1794263) (lf 974951)) (node (node (lf 10625612834976808796184) (lf 128658296356966) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 35738356244535) (lf 999920078253801626) (lf 3326221)) (node (lf 128104447402149) (lf 56629748359235) (lf 53332555735073) (lf 3227975))) (node (node (node (lf 10182836931263069331474) (lf 100065759117336) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 3557187603) (lf 15906480325) (lf 62129856929895)) (node (node (lf 981871590655615122) (lf 116561118134336) (lf 981871590655615122) (lf 981871590655615122)) (lf 1531963) (lf 12618104422856315822150) (lf 1007707)) (node (lf 11476967587) (lf 106115691372703) (lf 68725718556749) (lf 3424537)) (node (lf 58827831861283) (lf 963883583378350274) (lf 1892455) (lf 3539285)))) (node (node (node (node (lf 1597603) (lf 3539297) (lf 1597603) (lf 1597603)) (lf 12684992683) (lf 128106595131529) (lf 62129453998121)) (node (node (lf 100615985504407) (lf 119858042454056) (lf 100615985504407) (lf 100615985504407)) (lf 34638441930775) (lf 14966972615) (lf 1080995317913600174)) (node (node (lf 14832607389) (lf 123159530176596) (lf 14832607389) (lf 14832607389)) (lf 68723570860085) (lf 53332287332377) (lf 14093861976347205419070)) (node (lf 56628540153895) (lf 7121298999747529801888) (lf 53332690034767) (lf 3391797))) (node (node (node (lf 385055) (lf 3408241) (lf 385055) (lf 385055)) (lf 7449600047) (lf 120410416455883) (lf 109412288176133265261609034)) (node (node (lf 88520954929301) (lf 126455917625396) (lf 88520954929301) (lf 88520954929301)) (lf 35737953558581) (lf 132505178595529) (lf 958563)) (node (node (lf 12819095707) (lf 128657491050586) (lf 12819095707) (lf 12819095707)) (lf 103916399665309) (lf 52233044189211) (lf 3416479)) (node (lf 1035923583082487970) (lf 46734412161093) (lf 122610245099727) (lf 3277119))) (node (node (node (lf 1220755) (lf 3473789) (lf 1220755) (lf 1220755)) (lf 35737416605737) (lf 7315529805) (lf 68727060930605)) (node (node (lf 50029859659795) (lf 105565599039546) (lf 50029859659795) (lf 50029859659795)) (lf 12953526455) (lf 1794195) (lf 7986798647)) (node (node (lf 1008911880453079196) (lf 138554169589866) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 4362592303) (lf 68725987057755) (lf 3260687)) (node (lf 128104447385737) (lf 47834057990211) (lf 12986944728738332016672) (lf 3162443))) (node (node (node (lf 117110136283283) (lf 116558433779736) (lf 117110136283283) (lf 117110136283283)) (lf 3959840787) (lf 5436465227) (lf 7584210991)) (node (node (lf 4093878299) (lf 1572928) (lf 4093878299) (lf 4093878299)) (lf 94905178115550791936065562) (lf 103367511432038939215052822) (lf 8255135803)) (node (lf 29139809902627) (lf 864796144299327646) (lf 123709890977997) (lf 3244315)) (node (lf 129204227498147) (lf 1646665) (lf 108203214755541699262988326) (lf 3473751)))) (node (node (node (node (lf 110512261243017) (lf 3457383) (lf 110512261243017) (lf 110512261243017)) (lf 15906250925) (lf 8560226109437932765320) (lf 15638257833)) (node (node (lf 118209782145171) (lf 128654135607336) (lf 118209782145171) (lf 118209782145171)) (lf 93696104703966975552176150) (lf 1712209) (lf 62129856913489)) (node (node (lf 4228128799) (lf 131955623329876) (lf 4228128799) (lf 4228128799)) (lf 35738221977629) (lf 123709622509769) (lf 1974497)) (node (lf 10847144912193109418018) (lf 6644342851) (lf 53332690001951) (lf 3408183))) (node (node (node (lf 1433759) (lf 3359091) (lf 1433759) (lf 1433759)) (lf 12819243183) (lf 129207314784459) (lf 130307900137643)) (node (node (lf 119307280507017) (lf 102266795671606) (lf 119307280507017) (lf 119307280507017)) (lf 35737953558553) (lf 1080978823360118984) (lf 974899)) (node (node (lf 14966841503) (lf 126458870415456) (lf 14966841503) (lf 14966841503)) (lf 106115557138605) (lf 12765696389844702937114) (lf 3547567)) (node (lf 26940786663461) (lf 117111478853827) (lf 1008928926708908190) (lf 3440961))) (node (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (lf 132503030849705) (lf 14027432139) (lf 132507057873069)) (node (node (lf 10404368998033204142098) (lf 119859250413626) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12953526453) (lf 12544308438262711230484) (lf 1777849)) (node (lf 2617548835) (lf 4228341791) (lf 51133398294557) (lf 3195157)) (node (lf 8560118005452542083208) (lf 113812943986883) (lf 15101304993) (lf 3342667))) (node (node (node (lf 117110136348821) (lf 1245208) (lf 117110136348821) (lf 117110136348821)) (lf 93089501971846011145191444) (lf 5302214727) (lf 7449927759)) (node (node (lf 6241394717) (lf 138551351017536) (lf 6241394717) (lf 6241394717)) (lf 105015911211163) (lf 14967038151) (lf 14020088513050675216444)) (node (lf 99517145063587) (lf 35738356260897) (lf 139103053766861) (lf 3227941)) (node (lf 129205167055019) (lf 99135754527527676485877768) (lf 131407277777063) (lf 3391835)))) (node (node (node (node (lf 368669) (lf 3391851) (lf 368669) (lf 368669)) (lf 1433647) (lf 1663051) (lf 15638012073)) (node (node (lf 963870386017198226) (lf 102266661453876) (lf 963870386017198226) (lf 963870386017198226)) (lf 105015777091735) (lf 62127843418185) (lf 13577312605488510795824)) (node (node (lf 6375596059) (lf 1753174) (lf 6375596059) (lf 6375596059)) (lf 68723570810925) (lf 15101272277) (lf 3162371)) (node (lf 100617059377319) (lf 13356277955) (lf 6376087631) (lf 3522871))) (node (node (node (lf 1543675923) (lf 3252619) (lf 1543675923) (lf 1543675923)) (lf 16040452267) (lf 129207314768067) (lf 130857655943338)) (node (node (lf 7969714099905612644488) (lf 117659958689846) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339638497305) (lf 1761493) (lf 13651140118578578866226)) (node (node (lf 53330676293663) (lf 1884262) (lf 53330676293663) (lf 53330676293663)) (lf 7084401006900703232156) (lf 121510733373595) (lf 3195149)) (node (lf 89464347790445215167578120) (lf 116561924366530) (lf 53332690018385) (lf 3195205))) (node (node (node (lf 29139004497941) (lf 3506559) (lf 29139004497941) (lf 29139004497941)) (lf 1080969475564863656) (lf 14027432133) (lf 1135039063399415980)) (node (node (lf 102815008776339) (lf 128655343566906) (lf 102815008776339) (lf 102815008776339)) (lf 12953526441) (lf 14832803989) (lf 8389615723)) (node (lf 3422871587) (lf 106115691405495) (lf 68725987057749) (lf 3227927)) (node (lf 32438747504683) (lf 127008023060679) (lf 6913024067) (lf 3391829))) (node (node (node (lf 1237015) (lf 138548666662936) (lf 1237015) (lf 1237015)) (lf 93091568025196665124454420) (lf 7449862223) (lf 132507192090831)) (node (node (lf 10805813403) (lf 123158724870216) (lf 10805813403) (lf 10805813403)) (lf 103366643761306) (lf 1777753) (lf 16980353213)) (node (lf 94569275629730) (lf 11806208975238779502624) (lf 139103053717709) (lf 3309863)) (node (lf 3020251173) (lf 110514274869385) (lf 130857454854310) (lf 3342685))))) (node (node (node (node (node (lf 141841429446674) (lf 3473761) (lf 141841429446674) (lf 141841429446674)) (lf 7315365933) (lf 128107132035269) (lf 62129454243913)) (node (node (lf 10256632915856673923090) (lf 109962437656616) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 101167217803412) (lf 13893198023) (lf 131407411994799)) (node (node (lf 12684894365) (lf 138551887888456) (lf 12684894365) (lf 12684894365)) (lf 68723839311931) (lf 53332287348761) (lf 1720442135784439870)) (node (lf 56627600613411) (lf 12953559225) (lf 9298167940976408625308) (lf 3309867))) (node (node (node (lf 1679517) (lf 3285391) (lf 1679517) (lf 1679517)) (lf 7449468971) (lf 12175256455500821782594) (lf 59930565173291)) (node (node (lf 84628054252196339615170568) (lf 119858847760436) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 101167352037526) (lf 114912858317001) (lf 8892402629997261095088)) (node (node (lf 12819112095) (lf 123159932829786) (lf 12819112095) (lf 12819112095)) (lf 106115557187757) (lf 14564270233) (lf 3260675)) (node (lf 127005875298467) (lf 1663171) (lf 123710025195679) (lf 3522875))) (node (node (node (lf 10109040946669330530323) (lf 3391869) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 1450033) (lf 5167996997) (lf 68726792478797)) (node (node (lf 1269787) (lf 128655075131446) (lf 1269787) (lf 1269787)) (lf 12416639157) (lf 1761475) (lf 974935)) (node (node (lf 10625756950164884652056) (lf 131956831289446) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 4362592315) (lf 1810525) (lf 3162383)) (node (lf 128104447402121) (lf 47834058006599) (lf 12986944728738600517712) (lf 3342663))) (node (node (node (lf 10182981046451145187346) (lf 102264782405656) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 3959873587) (lf 15906611405) (lf 7584211051)) (node (node (lf 981886983818403986) (lf 117660629778496) (lf 981886983818403986) (lf 981886983818403986)) (lf 34638576115739) (lf 12617996333166656798742) (lf 1007675)) (node (lf 11476983971) (lf 105015911309487) (lf 68725718556701) (lf 3522841)) (node (lf 10994520702001000833058) (lf 1035941177416278210) (lf 61029808365607) (lf 3359063)))) (node (node (node (node (lf 13020446866) (lf 3359079) (lf 13020446866) (lf 13020446866)) (lf 15906218155) (lf 119311039013001) (lf 16175145191)) (node (node (lf 118208171548823) (lf 123156577386536) (lf 118208171548823) (lf 118208171548823)) (lf 65425170161703) (lf 16040714439) (lf 1080995317645164718)) (node (node (lf 8117414157133615939732) (lf 1736788) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570860077) (lf 48933972287513) (lf 2072817)) (node (lf 56628540137507) (lf 1597507) (lf 6510338139) (lf 3424565))) (node (node (node (lf 647199) (lf 3441009) (lf 647199) (lf 647199)) (lf 91277957943850287122169894) (lf 129206509478091) (lf 109412288176133265261609002)) (node (node (lf 119307280507029) (lf 128654940913716) (lf 119307280507029) (lf 119307280507029)) (lf 31339772813353) (lf 123709085556937) (lf 958515)) (node (node (lf 14966579355) (lf 131956025983066) (lf 14966579355) (lf 14966579355)) (lf 139100906021045) (lf 12765696389844770185290) (lf 3449251)) (node (lf 1035927981531660455) (lf 1459208065542299714) (lf 122610245099679) (lf 3350935))) (node (node (node (lf 10403111059) (lf 3506557) (lf 10403111059) (lf 10403111059)) (lf 62125695672361) (lf 6241755205) (lf 13429734148749316948012)) (node (node (lf 50031738740763) (lf 109963645616186) (lf 50031738740763) (lf 50031738740763)) (lf 12416639145) (lf 981902380739608722) (lf 7986667575)) (node (node (lf 1008911880453079192) (lf 138554572243056) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 4362592287) (lf 53332555816989) (lf 3293455)) (node (lf 6789194545579406164104) (lf 56630687883331) (lf 12986944727638820388896) (lf 3195211))) (node (node (node (lf 99516339658901) (lf 117657945423896) (lf 99516339658901) (lf 99516339658901)) (lf 1482805) (lf 5436465223) (lf 7449960551)) (node (node (lf 6241361947) (lf 126456722931776) (lf 6241361947) (lf 6241361947)) (lf 105016045559979) (lf 12618104422856248573974) (lf 2072701)) (node (lf 29140078370853) (lf 864796144299262110) (lf 139103322218715) (lf 3277083)) (node (lf 129205167038635) (lf 44535120453701) (lf 108203214782563847118569510) (lf 3490135)))) (node (node (node (node (lf 11275534473) (lf 3506535) (lf 11275534473) (lf 11275534473)) (lf 12684992677) (lf 8560262138234951729288) (lf 128108608430249)) (node (node (lf 118209782210711) (lf 131952670539816) (lf 118209782210711) (lf 118209782210711)) (lf 93696104730989123407757334) (lf 53331750412361) (lf 62129454063665)) (node (node (lf 6375612447) (lf 138552693194836) (lf 6375612447) (lf 6375612447)) (lf 68723839311925) (lf 15101272279) (lf 1974465)) (node (lf 96218610196643) (lf 5033746499) (lf 6510338127) (lf 3424567))) (node (node (node (lf 1695903) (lf 3391859) (lf 1695903) (lf 1695903)) (lf 16040468655) (lf 120410416439491) (lf 130857723322570)) (node (node (lf 119309428007061) (lf 105565330604086) (lf 119309428007061) (lf 119309428007061)) (lf 31339772715033) (lf 1080987069898670284) (lf 1007715)) (node (node (lf 8191210140627843104918) (lf 128657893703776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557138589) (lf 122610379350171) (lf 3383707)) (node (lf 26940786663433) (lf 117111747322053) (lf 1008928926440472734) (lf 3522881))) (node (node (node (lf 29138736029715) (lf 3408255) (lf 29138736029715) (lf 29138736029715)) (lf 864788446912544936) (lf 13758980293) (lf 139104127639757)) (node (node (lf 102815008792731) (lf 123157785346106) (lf 102815008792731) (lf 102815008792731)) (lf 101716973658265) (lf 12544308436063486509076) (lf 15638143161)) (node (lf 2885984291) (lf 4228309039) (lf 68725718605901) (lf 3227925)) (node (lf 8560118009301034123400) (lf 127007083520195) (lf 15101206689) (lf 3178833))) (node (node (node (lf 954848893111279762) (lf 126454038577176) (lf 954848893111279762) (lf 954848893111279762)) (lf 93091568025198314593337380) (lf 7449731147) (lf 7449927727)) (node (node (lf 4093878293) (lf 116561655005256) (lf 4093878293) (lf 4093878293)) (lf 104466222637226) (lf 14967038103) (lf 14020088513050138345532)) (node (lf 99517413499043) (lf 35738222010401) (lf 139103053766813) (lf 3309861)) (node (lf 129205167022243) (lf 99135754527527676485861384) (lf 128108608413863) (lf 3440987)))) (node (node (node (node (lf 630813) (lf 3457387) (lf 630813) (lf 630813)) (lf 3288719399) (lf 58829040083011) (lf 1080992019110232232)) (node (node (lf 963870386419851410) (lf 105565196386356) (lf 963870386419851410) (lf 963870386419851410)) (lf 101717107859607) (lf 62128917192781) (lf 13577312605488242360368)) (node (node (lf 4228112407) (lf 126458199326806) (lf 4228112407) (lf 4228112407)) (lf 68723570810909) (lf 14564368585) (lf 3187075)) (node (lf 127005338443943) (lf 13624713411) (lf 6376087583) (lf 3359035))) (node (node (node (lf 1812111379) (lf 3449251) (lf 1812111379) (lf 1812111379)) (lf 12819226791) (lf 981897982156300482) (lf 1941613)) (node (node (lf 7969822190145161576596) (lf 119858981978166) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953443865) (lf 1794261) (lf 8389566549)) (node (node (lf 35736342732825) (lf 1917034) (lf 35736342732825) (lf 35736342732825)) (lf 9298023808194401632412) (lf 14967070923) (lf 3244301)) (node (lf 89464347826474012186542088) (lf 116561924391109) (lf 53332690018337) (lf 3227973))) (node (node (node (lf 46731190542357) (lf 3539327) (lf 46731190542357) (lf 46731190542357)) (lf 3691421747) (lf 14832771277) (lf 1080994218401956012)) (node (node (lf 120409073901723) (lf 131953878499386) (lf 120409073901723) (lf 120409073901723)) (lf 12953526425) (lf 14295802005) (lf 8389615707)) (node (lf 6644097059) (lf 106115691405487) (lf 53332555767837) (lf 3277079)) (node (lf 32438613270563) (lf 127007486173379) (lf 6913024035) (lf 3424597))) (node (node (node (lf 47830836387863) (lf 98967321215016) (lf 47830836387863) (lf 47830836387863)) (lf 93091568025198314593222676) (lf 14027448523) (lf 132507192090799)) (node (node (lf 10537361557) (lf 1638472) (lf 10537361557) (lf 10537361557)) (lf 104466155389082) (lf 53332287348821) (lf 139104060407996)) (node (lf 98967590576290) (lf 11806208975238511067168) (lf 139103053717661) (lf 3408169)) (node (lf 7315234859) (lf 119311039013063) (lf 127558852591782) (lf 3318163))))) (node (node (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (lf 11879686315) (lf 128107668906181) (lf 62129454243881)) (node (node (lf 10256777031044749778962) (lf 116559507521576) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 103366241058964) (lf 14966972619) (lf 1080995317913796814)) (node (node (lf 12684861589) (lf 117661971955796) (lf 12684861589) (lf 12684861589)) (lf 33539064504365) (lf 48934106505241) (lf 1720442135247568958)) (node (lf 30239724216359) (lf 12953559217) (lf 1826911) (lf 3522863))) (node (node (node (lf 1679533) (lf 3309935) (lf 1679533) (lf 1679533)) (lf 4228243495) (lf 12175328513094859710530) (lf 61030076801099)) (node (node (lf 84628054252200188107210760) (lf 123157382692916) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 104465886920854) (lf 123709085573325) (lf 974965)) (node (node (lf 14966595743) (lf 1785946) (lf 14966595743) (lf 14966595743)) (lf 106115557187741) (lf 8265118743802991411352) (lf 3326211)) (node (lf 127005875364007) (lf 1613893) (lf 123710025162959) (lf 3277117))) (node (node (node (lf 10134659219) (lf 3416479) (lf 10134659219) (lf 10134659219)) (lf 35737416622121) (lf 7315497035) (lf 68726792478765)) (node (node (lf 50029725442067) (lf 131953610063926) (lf 50029725442067) (lf 50029725442067)) (lf 106115288719529) (lf 1761427) (lf 974903)) (node (node (lf 123705863954585) (lf 138553901154406) (lf 123705863954585) (lf 123705863954585)) (lf 35738356211743) (lf 53332555817045) (lf 3211535)) (node (lf 101716168319113) (lf 56630151028807) (lf 12986944728738600517664) (lf 3424585))) (node (node (node (lf 10182981059645553180693) (lf 105563317338136) (lf 10182981059645553180693) (lf 10182981059645553180693)) (lf 3691405347) (lf 8707854109071898132676) (lf 7584211047)) (node (node (lf 2214830107) (lf 119859653066816) (lf 2214830107) (lf 2214830107)) (lf 94905178124558541550665770) (lf 12618104422856315822102) (lf 8255266907)) (node (lf 93469629776035) (lf 105015911309471) (lf 105180088500219139439820828) (lf 3162395)) (node (lf 10994736874783114616866) (lf 1035945575462789314) (lf 108203214782563847118798918) (lf 3408215)))) (node (node (node (node (lf 40134926082057) (lf 3408231) (lf 40134926082057) (lf 40134926082057)) (lf 11879686309) (lf 8560262142083443769540) (lf 132506789404873)) (node (node (lf 118209782161559) (lf 1376296) (lf 118209782161559) (lf 118209782161559)) (lf 93696104730989123407855654) (lf 16040845519) (lf 1974385)) (node (node (lf 2214846491) (lf 126458065109076) (lf 2214846491) (lf 2214846491)) (lf 68723570860061) (lf 53332287234073) (lf 2072801)) (node (lf 56628540203047) (lf 4765294659) (lf 53332690001999) (lf 3506485))) (node (node (node (lf 647215) (lf 3457393) (lf 647215) (lf 647215)) (lf 11879702699) (lf 120410282221763) (lf 109412288176132714901618730)) (node (node (lf 119307817394327) (lf 131953475846196) (lf 119307817394327) (lf 119307817394327)) (lf 31339772813337) (lf 132505178579145) (lf 1007735)) (node (node (lf 12819095703) (lf 138553095848026) (lf 12819095703) (lf 12819095703)) (lf 139100906021037) (lf 12765696389844770185242) (lf 3482023)) (node (lf 1035927981531652258) (lf 1459212463857246274) (lf 1008928926708973774) (lf 3375425))) (node (node (node (lf 1237139) (lf 3539325) (lf 1237139) (lf 1237139)) (lf 62126769446957) (lf 7315497029) (lf 13429788191944845393964)) (node (node (lf 50031738707987) (lf 116560715481146) (lf 50031738707987) (lf 50031738707987)) (lf 12416639129) (lf 1744981) (lf 1908953)) (node (lf 1008911880453062808) (lf 4228341815) (lf 51133398294605) (lf 3326223)) (node (lf 8560118009301034123428) (lf 56630687948871) (lf 15101321425) (lf 3260747))) (node (node (node (lf 117108525703317) (lf 119856968712216) (lf 117108525703317) (lf 117108525703317)) (lf 33538661834789) (lf 6376005711) (lf 61030076833839)) (node (node (lf 2214830101) (lf 128655746220096) (lf 2214830101) (lf 2214830101)) (lf 105016045559963) (lf 14564384967) (lf 14020088513050675347548)) (node (lf 1315075283132653602) (lf 864796144030826654) (lf 123709890977949) (lf 3178785)) (node (lf 102816082649251) (lf 48933166964805) (lf 108203214782563297027211302) (lf 3539287)))) (node (node (node (node (lf 13423018121) (lf 3539303) (lf 13423018121) (lf 13423018121)) (lf 15906218149) (lf 8560262142083443769480) (lf 16175145161)) (node (node (lf 819742003801809042) (lf 138549740404776) (lf 819742003801809042) (lf 819742003801809042)) (lf 93696104730988573316399126) (lf 62128917192783) (lf 13577312605488510992464)) (node (node (lf 2080595991) (lf 119861129461846) (lf 2080595991) (lf 2080595991)) (lf 68723839311917) (lf 14564384969) (lf 1843393)) (node (lf 100616656707747) (lf 6644359235) (lf 6510338079) (lf 3473719))) (node (node (node (lf 1695919) (lf 3424627) (lf 1695919) (lf 1695919)) (lf 11745452199) (lf 129206509461699) (lf 130857723322538)) (node (node (lf 101715631349897) (lf 109963377180726) (lf 101715631349897) (lf 101715631349897)) (lf 35737953542185) (lf 1080987069898670280) (lf 1007667)) (node (node (lf 1318945) (lf 131956428636256) (lf 1318945) (lf 1318945)) (lf 139100905971885) (lf 14832853195) (lf 3227913)) (node (lf 31339370061861) (lf 112163609419970) (lf 1004422578034032798) (lf 3547567))) (node (node (node (lf 46730922074131) (lf 3441023) (lf 46730922074131) (lf 46730922074131)) (lf 1080961229026328744) (lf 14832738507) (lf 139104127639725)) (node (node (lf 102814874558611) (lf 1523770) (lf 102814874558611) (lf 102814874558611)) (lf 12416622761) (lf 12544308438262509764628) (lf 15571026104)) (node (lf 6644080675) (lf 4228309023) (lf 68725718605853) (lf 3277077)) (node (lf 8560118009301034107016) (lf 118211393167559) (lf 8302034753247350751392) (lf 3342673))) (node (node (node (lf 954862087250813074) (lf 128653061865496) (lf 954862087250813074) (lf 954862087250813074)) (lf 93091568025198314593337364) (lf 6375989319) (lf 110620845065368920025317422)) (node (node (lf 6241361941) (lf 117661166649416) (lf 6241361941) (lf 6241361941)) (lf 104466222637210) (lf 14430036119) (lf 16980484317)) (node (lf 99517413531813) (lf 11806208975238779568176) (lf 123709890928845) (lf 3211559)) (node (lf 837765199746654370) (lf 119310502125765) (lf 131407143297191) (lf 3490139)))) (node (node (node (node (lf 630829) (lf 3195245) (lf 630829) (lf 630829)) (lf 4228259887) (lf 58829979623499) (lf 1925227)) (node (node (lf 1253401) (lf 109963242962996) (lf 1253401) (lf 1253401)) (lf 105015642742935) (lf 62128917192777) (lf 13577312604388730732592)) (node (node (lf 6375596055) (lf 128657222615126) (lf 6375596055) (lf 6375596055)) (lf 95507501207548606221221916) (lf 14564368537) (lf 3195139)) (node (lf 127005875314855) (lf 1614019) (lf 6376054863) (lf 3391803))) (node (node (node (lf 3422724115) (lf 3187075) (lf 3422724115) (lf 3422724115)) (lf 16040452263) (lf 1053955576194228418) (lf 68727060930667)) (node (node (lf 7969822186296669536392) (lf 123157516910646) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288719541) (lf 1745091) (lf 8389566517)) (node (node (lf 53330676293661) (lf 1966192) (lf 53330676293661) (lf 53330676293661)) (lf 9298023808193998979228) (lf 14967070875) (lf 3260685)) (node (lf 89464347826477860678582280) (lf 1630279) (lf 53332689952801) (lf 3342661))) (node (node (node (lf 46732801155093) (lf 92369177608216) (lf 46732801155093) (lf 46732801155093)) (lf 3959857203) (lf 15906513101) (lf 1135039063399170220)) (node (node (lf 120409073868947) (lf 138550948364346) (lf 120409073868947) (lf 120409073868947)) (lf 12416524441) (lf 990910679573102740) (lf 8389615675)) (node (lf 6644129827) (lf 106115691405471) (lf 68725987057741) (lf 3375385)) (node (lf 58827831877675) (lf 127008023044291) (lf 7181459523) (lf 3473749))) (node (node (node (lf 47832447000599) (lf 100066832859176) (lf 47832447000599) (lf 47832447000599)) (lf 103916265447589) (lf 14027448519) (lf 132507192058063)) (node (node (lf 12684861595) (lf 126457259802696) (lf 12684861595) (lf 12684861595)) (lf 1548349) (lf 48934106603593) (lf 7449862207)) (node (lf 98967590600869) (lf 11806208974138999439392) (lf 9298167940976811344076) (lf 3424553)) (node (lf 3288703013) (lf 114912455614601) (lf 1071984270166769830) (lf 3375457))))) (node (node (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (lf 11611234469) (lf 119310502109321) (lf 57731273269289)) (node (node (lf 100615582834835) (lf 117659019165736) (lf 100615582834835) (lf 100615582834835)) (lf 1499191) (lf 16040714443) (lf 1080995317913796782)) (node (node (lf 14832345237) (lf 119860995244116) (lf 14832345237) (lf 14832345237)) (lf 33539064504349) (lf 53332287332425) (lf 1720439936224313406)) (node (lf 56628003282983) (lf 12953559201) (lf 53332690034775) (lf 3375413))) (node (node (node (lf 13691617436) (lf 3375473) (lf 13691617436) (lf 13691617436)) (lf 7449468967) (lf 12175328519692063703115) (lf 61030076801067)) (node (node (lf 84628054252200188107194376) (lf 1474612) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1515577) (lf 123709085573321) (lf 1007733)) (node (node (lf 10671579287) (lf 126458467762266) (lf 10671579287) (lf 10671579287)) (lf 103916399665325) (lf 1794139) (lf 3350935)) (node (lf 819750800968704162) (lf 46734143692867) (lf 123710025162911) (lf 3162431))) (node (node (node (lf 10403094675) (lf 3441021) (lf 10403094675) (lf 10403094675)) (lf 62126769446959) (lf 5436448837) (lf 68727060930637)) (node (node (lf 50031738724379) (lf 138550679928886) (lf 50031738724379) (lf 50031738724379)) (lf 106115288719513) (lf 1794243) (lf 7986798679)) (node (node (lf 864779649745649816) (lf 131957099724906) (lf 864779649745649816) (lf 864779649745649816)) (lf 4362592311) (lf 53332555817037) (lf 3244303)) (node (lf 128105521160357) (lf 56630687899719) (lf 12986944728738600452128) (lf 3457353))) (node (node (node (lf 99516071190675) (lf 109961363914776) (lf 99516071190675) (lf 99516071190675)) (lf 3691405331) (lf 1695823) (lf 7584211023)) (node (node (lf 1946378261) (lf 123158187999296) (lf 1946378261) (lf 1946378261)) (lf 94905178124558541550665754) (lf 12618104419557713690646) (lf 8255266875)) (node (lf 1351717) (lf 864796144299327662) (lf 105181121531399715726917660) (lf 3195163)) (node (lf 102815948431523) (lf 1035945575865442498) (lf 108203214782563847118798886) (lf 3424599)))) (node (node (node (node (lf 145140366901257) (lf 3424615) (lf 145140366901257) (lf 145140366901257)) (lf 12685025453) (lf 7969930299079227113608) (lf 15638257865)) (node (node (lf 100615985488019) (lf 126455112319016) (lf 100615985488019) (lf 100615985488019)) (lf 93696104730989123407855638) (lf 8781650092566125297862) (lf 62129856946257)) (node (node (lf 2214846487) (lf 128657088397396) (lf 2214846487) (lf 2214846487)) (lf 35738221977645) (lf 14564384981) (lf 2072769)) (node (lf 10847144907794660253730) (lf 5033730115) (lf 6510338135) (lf 3359031))) (node (node (node (lf 148439304618014) (lf 3482023) (lf 148439304618014) (lf 148439304618014)) (lf 11879702695) (lf 129206375243971) (lf 131407546245291)) (node (node (lf 101715094462601) (lf 138550545711156) (lf 101715094462601) (lf 101715094462601)) (lf 35737953558569) (lf 132506252353737) (lf 974947)) (node (node (lf 14966579351) (lf 1835104) (lf 14966579351) (lf 14966579351)) (lf 139100906021021) (lf 12765696388745191309338) (lf 3514795)) (node (lf 1384489) (lf 112713432342723) (lf 1008928926708973726) (lf 3408193))) (node (node (node (lf 1269907) (lf 3359103) (lf 1269907) (lf 1269907)) (lf 62126769446953) (lf 7315628109) (lf 132507057873101)) (node (node (lf 10404224882845128286226) (lf 117660227125306) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115288703129) (lf 12544308438262711230532) (lf 1908921)) (node (lf 1335331) (lf 4228341807) (lf 68725718605909) (lf 3424531)) (node (lf 8560081976655523119240) (lf 12027736546106405347394) (lf 15101321377) (lf 3293515))) (node (node (node (lf 117110136316053) (lf 123155503644696) (lf 117110136316053) (lf 117110136316053)) (lf 33538661834773) (lf 7449747535) (lf 7449960527)) (node (node (lf 4093911069) (lf 131954281152576) (lf 4093911069) (lf 4093911069)) (lf 103916399583387) (lf 122610110881991) (lf 14020088513050675347516)) (node (lf 95119098552483) (lf 1581121) (lf 139103053766869) (lf 3277089)) (node (lf 129204361715875) (lf 99135754527523827993837576) (lf 131407277777095) (lf 3359067)))) (node (node (node (node (lf 13423149193) (lf 3359083) (lf 13423149193) (lf 13423149193)) (lf 15906349229) (lf 8560262142083443753096) (lf 16175145129)) (node (node (lf 963857191877664914) (lf 100067638165556) (lf 963857191877664914) (lf 963857191877664914)) (lf 105015777091751) (lf 53331750395977) (lf 13577312605488510992432)) (node (node (lf 4228112411) (lf 123159664394326) (lf 4228112411) (lf 4228112411)) (lf 68723839311901) (lf 14564384921) (lf 138554573062336)) (node (lf 127004935774371) (lf 6644392003) (lf 6376087639) (lf 3506487))) (node (node (node (lf 13825851550) (lf 3506547) (lf 13825851550) (lf 13825851550)) (lf 12819226795) (lf 129207314800843) (lf 129758144315562)) (node (node (lf 6789122479188201341064) (lf 116560447045686) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953542169) (lf 1080987069898653896) (lf 811059)) (node (node (lf 53328528793625) (lf 138553498501216) (lf 53328528793625) (lf 53328528793625)) (lf 139100905971869) (lf 14832853147) (lf 3178765)) (node (lf 57728185999397) (lf 116561655931074) (lf 1843297) (lf 3178821))) (node (node (node (lf 46732801122323) (lf 3473791) (lf 46732801122323) (lf 46732801122323)) (lf 1080969475564880044) (lf 15906480331) (lf 1135039063399416012)) (node (node (lf 120409073885339) (lf 126456320278586) (lf 120409073885339) (lf 120409073885339)) (lf 12416622745) (lf 14564368533) (lf 1024123)) (node (lf 2886000675) (lf 96111964126363120197550110) (lf 53332555767885) (lf 3211543)) (node (lf 1400875) (lf 127007486189767) (lf 7181492323) (lf 3375445))) (node (node (node (lf 954862087519248530) (lf 131951596797976) (lf 954862087519248530) (lf 954862087519248530)) (lf 93091568007182266614972436) (lf 7449731143) (lf 132507192090855)) (node (node (lf 6241624093) (lf 119860189937736) (lf 6241624093) (lf 6241624093)) (lf 855787295844155546) (lf 999917878962077846) (lf 16980484285)) (node (lf 810742502202319010) (lf 11806208975238779568160) (lf 123709890928797) (lf 3227943)) (node (lf 1053937981860438178) (lf 128106595147973) (lf 130857454854342) (lf 3277149)))) (node (node (node (node (lf 147339658756124) (lf 3309933) (lf 147339658756124) (lf 147339658756124)) (lf 7449485359) (lf 58829979639883) (lf 61030211084363)) (node (node (lf 18143619768341) (lf 116560312827956) (lf 18143619768341) (lf 18143619768341)) (lf 104465954168998) (lf 12396644407632502292552) (lf 16175194349)) (node (node (lf 10805829787) (lf 131955757547606) (lf 10805829787) (lf 10805829787)) (lf 95509714816837451367415836) (lf 15101272265) (lf 3219847)) (node (lf 100617059360931) (lf 13624729795) (lf 6376054815) (lf 3440955))) (node (node (node (lf 1812127763) (lf 3219847) (lf 1812127763) (lf 1812127763)) (lf 16040583343) (lf 1679437) (lf 62129722712141)) (node (node (lf 7969822190145161576584) (lf 1490998) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107974313) (lf 1745043) (lf 7852433461)) (node (node (lf 53330676293657) (lf 2064508) (lf 53330676293657) (lf 53330676293657)) (lf 1564735) (lf 14698504347) (lf 3293453)) (node (lf 89464347826477860678565896) (lf 47833655337027) (lf 53332555800609) (lf 3162439))) (node (node (node (lf 46732801187861) (lf 98966247473176) (lf 46732801187861) (lf 46732801187861)) (lf 3557187619) (lf 14832738501) (lf 1957999)) (node (node (lf 837756402579759250) (lf 109964048269376) (lf 837756402579759250) (lf 837756402579759250)) (lf 7084382990303170461848) (lf 1761367) (lf 1007723)) (node (lf 11208532131) (lf 106115691372719) (lf 68725987057693) (lf 3408153)) (node (lf 58827831894059) (lf 127008023109831) (lf 7181459491) (lf 3490133))) (node (node (node (lf 47832446984211) (lf 102265856147496) (lf 47832446984211) (lf 47832446984211)) (lf 103366442524836) (lf 14966989007) (lf 132507192058031)) (node (node (lf 14832345243) (lf 128656283091016) (lf 14832345243) (lf 14832345243)) (lf 35738222026805) (lf 48934106603545) (lf 1720442135784570974)) (node (lf 1368103) (lf 12953575613) (lf 8265136760400524181660) (lf 3457321)) (node (lf 7315267629) (lf 119310502125705) (lf 130857387475110) (lf 3408225))))))
set_option maxRecDepth 524288 in
private def p1835598 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ee2573c04701f601da572c16102f52b8e2488ae1877a105256fc16305e52b760088523017d2b6e36d8ad98a921bb256bc07d10d12b564cd87e292a325444a9418b8d92062c2ed85e695a719ac37f4ad183e60bca567c15f02f52b363ae80a4904f0ef4248840e90171a54413880a95971a5c3778ac9908620a232cc2fb05e603f44b546578cae009432c47bf907a1efa563c19d053d2b16131834d05cd2b0e4af870115830d0c4594abf8d8a1b0c45c4abd8d86246a55ac1a3054929e601180210cb50da635586a500fa29e455a436786d200c41b34abb908e20042af86f101de171255cc355156f167c3814ab580fa14142734a8d8d6a1adc54687008147028c050813f1116003447c4ab387c211f424586a295630d944c94aaf8af615e401341c7838e071420b438387060dfc14f43398046009419c4aad82620daa555c4fb099d2aa6141827f020a01ca553c2af04c60d04146483390661ae2552c25d04b622c2551c541074610f23a1c83d0e852a861cd843c953f146c47b4a3d8d7228f42704a9d914e2a6e35f890a953300bc041874910461d6a54bc25d04e52a263638a88952b096c4bf4a278dae289a549c6d70dd92a4637689cd099d1f6e41d87da951f140c526476190761d82546ca8d10ad1f1641d87c48f331ed43cc4a8d90221792545c6df0e012a2627085e5150f20443f44a478a02291a542ca3f0dfd2a0e18986bd0de12696417882c8fbf1f7c4d2827495030d0c3804a7f8cca0f1c53ec9e50dfd29ee03e82b10fc60d1c53cc797051d132e0028009099529de147898905191d1e3a3802e94eb27042e24805900e2012539c6d90c7a1bb2538c13f0fc629be53485c494db0bf43784a6b8dba0c24378477f8dba1dfa534c9e10ff9299e33286fe94cb1a54427c84f104f21444134a6380de0302530c9f10de1297e4f886fe94bb17143788a5b90861ffa52cc6d505921c5a52bc2cd017d295612d827294a7030c2964a338dbe28ca528c5150da9293e2848a4d827e1712525c1890bcd29262838a47893a170a522c34713d6290e1468a4190aa1e4e41d8792947f2154407c83b101d1e5e3f588070f2d28f63f288451065278e4f184d08fc71b2c3f14a3b849e06f251cc6bf0e351f8e03e84e48e671f5c365807d0e661f8c2724a35946a09d251bc24f0d2d28d64f087869467198c37f4a318992037a517c3bd082128b616582a29457068c2ff49d7834617ea3d9c13f13ad1cc639887b2945319ac2f24a278b1e1bfa512c2c304fd288e24e8694944319ac2f34a1f85fa09fa38ec83f0e391ce639c802e943b0ef42734a1b84b60a3a50cc05904e9134e02e84d28e6f1cdc00f471b80ba134238cc71b0e3120961e384e08ceb017413a41e1805e19d43a587fb104907760ee81e10a5a14ac06380cd142f108420e8966942b0d0c38247c9907a1f22509c39b08a60ee2508c15f05360a0a507c6d70de22104399884f12bd28360ce81d2941706842fd467f8cfe06842fc42c5858a0a7a504c5f70bf619fc0d34a07925e144c48c4a0588be0ee2501c93d11f62806304888c92e315cc4b8478987ae17da3bdc77b0f11263633f898c93ff1b844f549fd832a0a8a3e3c82f0f8d27ee0d182a293f30d344e349f7868e1c024fac17f054527ce37689f1933e21024f7c63b0d311dee422877a93db163c4f5c6c513d30d1c38149e78b1e271c4f2c99b09c11f9e41d87e693c725ec27049e190a21f8a4efc24f037d277609a80be8f5300bc1ab874910461ea24edc4a508c911be1e385e488db11b4237474d864209fa393c02f0e4e1d324ecc30905cd275e24e85c88fb31f6442287fe93ab1b0433886fe93a70b0c36a477d90761df24e8c13104760daa4e7c6f112ab25543c549cd92aa1f6a4e5c359054127260ce85f8938f163c3618702938b0f642fb49c38dfe27064cf87fc937f08ec01b497792ee213a4dec9bb0f5d11be23786fe937721143c449b98cd617b23c7c78f10a21eb23b2c83d0ec926de30c89a0936b04c41b644798e0611e43804767907e1d9a23bc4e108ee1bfa4d9c2c305411dfe18186f08e5b1cb43bf4843908a210a394c72910861bc24d8c99f0f0d26be28786d4935b25943c349ab857a0a824d4c2bf05451cbe39787de934f09dc3ef89a5900e1e324d1c8450fb1268616a86d4933f214442747778a921bc213dc8390eed09c613886ab04f52676172879b8e661e6a4cdc7e7107621523e0c8390f81266616182a2932f0974184827286630cc4013472b84b6213c42a87330e561e1c3d6879304ea0ddc04f828e932b1f2441e87b69327122c4c5499183e618e24c7c1970c2217ea4c6c67d006d205e4288816931708fc01b495d8d7a25724c4c08100fe26124c3c795102320bc4084985831606344acc9590005260e02884d093030534099497f80fa0a3a4bec189051925ee4bb87e292f31ca43ec84d092ef1ccc3eb4975899225ce263800a92e315c4013496f865e258a4b6c32f065a009a4b5c6350c72085c22b80268e8b035c4b147398e8a1c7e00f871f0e7125a633085e68e331c6400149678006007c38c883d0e6d2596428878e92c71954329802692c30c8417a495f8d8a0d34380495d86261bba4adc6c70bc92566017871d107e1d124abc745005d2556395884692a7130c262800a92a3065c2fd494f82e20a0a4a6c0fb004d) (ReplayFast.packedGroup 6 0x2e8439d405995f2255402c478784ba1e1a5eec84b100a171224bc55d092d2f6e01c84e497b305ac13c441b869e0d4412e83090b261bf43a389570e421c7c5cf841b0c86177431446238c4607925ebc73f103e192a5eac4c112092f4e54b8bad02d2259a5e8c03f09c92f3e12e8bad04ea1c9401d876b01a12f3608885c48c4f097442388410f161d243cd82e705ca057431381e5003205ac068805704f12f2612e8309133a11e442a88530f16210c3ce8ba3175a29ac173856117921d9439b499d84ba0c2439e87430ed62f3453586ef0ac2158c39b8787975a07ec4ce8786979b097442388410f161e6c5e482e6979713044714bc984ba2e8c13a805701a12f1e02b84d088ef167423b4bc58b3a27944ea446d8b2611b25e1c8ad0cca22a25e0c05b014d2efe2c784e4977b24d433189329777058c0fa4bb986be00da4dec2ff13791f7e3ef84d08eb30f7c01b4227851e089c3ac808488db11b42e14bb7893a23ea5dac66511d52ece49e866312752ec616d82c910c12ebe1a188e8975b0c140b58a9697572d4c2e24ba98bba1d224dec05d161a26f413a4ba782720dda5d2c07d10b92e8e12e830700be09d25d0c77102d92e7e3b3878103ca0ba401d80d087e700341f94b9d8282171a086c85b0e62214c3ce88550f1609741a182ff02192e6e33b85f6973324c43328934972f156c2ab871e972b0e441d549a780ba269c5c74b93949221da5c8c49d0a1a170a5c7c5090e350fb62c5892487d70fb41f585c2971b061c0c189589717151c24bc4970b852e261278374970f023415041bf837e06f40a88190970b093c3fd4b83831228825c0c947093a23fa5bfc4250f921cda3dfc4fb10aa21643ed87e70f7e1d225bec8050b851d6e33289c314911c8e391875a96f729a45234b7996f2242427e88f896f313ec28088f296ef266c37f4b758e62216a5b9c3c715112dc612782b506e9043613a82e7161a0ddc072803b021a034403187530ed12dbe1a6828e96db175c33587eb16d7214c37f4b6989160f825b3c16b0e6d2d961a8834f0e712d8e066896696c3119c3a147bf900a13843df85c296bf13ec48c47f5849e1fd25aec3ab00061ef23dfc39508d61344267805707d6111c3df481784ba1faa0eec7a3102e07743154b5b8d8624125acc6c312311efe1d587b70f7e1c642ed83ce8eb31d643a34b57963e2d563f5885296a705045a8c7250edd2d3e23883cf00061f0a5a6c909120e161c4824b4b8eda05025a4c76712ad2d1e3e58424968b2b045a1c6e30dc223425a0c6e315812cfe59e89230b2e245a59ec58b0b1e2452590c26305192b065608b2088ff11fc244841496770d041818374967307cc32c4b378936125439c4b3580fa13a2599c239047a0592598c1a10bfd2cbe0f98b010c692cb630685f696571b7436c88d8965314143f14a218bae1b045104b2796422b0458f86c111812c961a1834d11652b063818b1f15812c8e58f88c51466230a590c8c913d622c258acb1512792c7e362834d0e052c76246868b0b5f00c42d945ad8b5e00cc2d64b1b825e025a58ccb1710fa0ac442e4b1785760abc4304b158c7a24ea587c83b137324bc2a4892490a321b403e88ba907f24542a489168fe320f441f87f0908b0244150483f90761bbc18488a50a92228a41ec6db0dba234241ac005106920ee53588a6907318cc403865c82ef05840bb4837917e0b34438483580d220ce14182811063084c0bc47f18fe2234436d86ec905b146c411c60f0da920761a082af06e9201e319820b0c711fd636487f48ff704fc15d837c82ef081c0bb47f584c60d041578189051a1e3c1ba47f191a61524468469d8b8e20b434e47ab8d8226e2116c22d161d007e3d5801e80071eac001402f8ff600ba3e7c7fb0f9d1cf6411873c8e4b208c392472390461c8a3e6c8230f991c8641c87208ee320e43b8475990721d623a9c8390ea51cd641c87348fdf20fc40e47cb907e1f2a3c0c83f0f011d4641f87508f4f20f43d3474990761d22021c83b00851fae42288328f6b21143f8479d908a1e723a0c8510e811e8e42887ee84571ed411547858f6a1e8a3b1c7b50ec51d3e40387f48e97201c3f546b9906e1ae23a4c8350d711d0641886b884571e1411540438e9e010a017c74b005d1cf63a4802e803f1d0400f473b8e76007a392c73d003d000e39280028e471c8c00147218e42000a53bc6c914ed077637381dc8e570ab43954a658d86299253dc6cb14f529163628a44951b1ac454640598d7a016257bc6c515ed2ae63628ab895f31af457c4a278d86289a50ac6e3142927e637189f89373175c4dc4add85ba2b72535c6bd14d5265e35e899692bf1b8c4af4b138dae2572572c20715c92c46168874c9543114c5504a1d852605fc50e85fc961f081412b4b0d827e0adc1bb4b0b8212160c584c02506792c1e1ef85fe960b10dc3408632905f27042e4481b905e206a3c5c83b0f1520664228818960704ac17a4b018c9e19440134aff83d60bca3a1c743005d2bf6215863295f7082c0fb4af98abe0c6c37842278452089c1464af786aa2bd62ca870280b3016418d82748e7f007c3fd873e95e7165c27040d981b2002a578c63d0ddd2bbe2a4890694cb12745328a26905b20b4417880295db210c3f24aeb93e229ca574c6d70ddd1c7638e80028f7720e43dd47b9907e)) (q (ReplayFast.packedGroup 6 0x1b8c1a786690e01189e2eb87ea8c47127c00f87d48b8f1b8c1a1854b16ea1c0a2dcc4310961014e3d887af0f5a1e2c3ce899f175a2a5c173805305c9152e17f8b8889431404412441b8c161b521dfc2bb17d50eb62af830d0de10c2e1d687bb0e750c1618582e98c921bba13dc7e70fb6139404f84d08447215442c87db0fce20142688be709c9087600788a6837b0aec09f837a8373062459041838bb6060c2f341b7900a171a0dac3bf09c1064610e81bc82871db40a1410d82ba188a02cc78b04e9003e007892e80a711e438081690232088c00ec9570cc62862007c88d180a014c00786e317c60c2402c85950b2600742ac8a6b1082267c380825d10821e6c1728223005e1cf43c1876b0c4d007602c858f0dc62f8c00e40598dc61c0c42988430219006e4aa8a6a801f0c2437586e304ba0d441a78343001e1c5c4708b250ab229ac423884110961f6c3c5899f100a006c432805909a22d2c2c5858f1796239202cc2cd09f2141c46f86150da9006e15c8674801f1c4c007858b0b1e006c00e858b0b1e1ee412e830914d6211c3c588410f36212440d89a50fb61bf42c9834f06a21b8c5f687470ece01640c8805700be034417481b50c92092c0ed86990e4216e43a48391099d06d612e8a6b10821e6c371830906a2017c2c98bed0ece162c02b80d105d2211c424881b083605743a4419184f206dc0da84d10b721a6c49e405984ba0c242c586e3132e09d45d68ba302d2015c20d401d97aa241a00dc55917aa2bba00cc95504e9003e1848059021a003c2a486e31082267c37f825d108e212c40287a30f360d0c1a783510032152c3a4852b0fe21e841cb8625003a2d1c5f640198dc61bfc3c58343069e0d4412e89111466199c3c0400f821a212c40286e31082267c37f879b108e1f9c3c5877d06860d3c1a683510612097400d8019003a05ac182879f16961d4402b84fb0a0e296c5f687270e8e2f7c3b387d50e6a09ec2e380d1001e1284174866504961a440ed81910371296e33387b99256130448f475186860d3c1a88911120e199c3328bed0e4e2f7c3a887c30b8e130424e8c0112091e7e1a783510ab22bbc48886670cca2fb439387510f8613040318905180214045ed401b821a212c40286e31082267c37f825d108e1f6c3cf890b14b6006c02f8b0f0f721e845f647b98fb61ee43a48b9509a92c3e28384d094b71b8c37f8343069e0d443f8483f97be17123f8c7a1173a24f23cfc55f0f3d1e86333893c8f3f15742ac8b650cce2442086ca6b0ab2242a02cc30904ba0ae402c88470f1609d402e890a80b31b8c12e82b900b20d3c1848a6b0dde15742ac8549122218f43248b650e7e199c3c186ff10aa214c3c5879d132e1e7c60c4053980a014c3b784cd0dc62ebc5f1810d0e05014e029876f897612e459f43078496192434b41418c021b52029cc0509762c3c18386e30dfe19943338703069e0d445198c050976014c3d0836f061209743f888471082212c3c5879b0f4620140a0876f0f032fb43c087cb107e306c5ef483f8b8e126c3a4852b072e10923b7c7f1109620145cf84b911ee291c48a41418fe2212c402834f06a215245cf873d097223dc3b7883f0a0205023f8c6e305c229ac57c87f10aba19245b247a18dc62ec416d834d17c621b2183c7131279014e38983090dc6097415c805917ca307c183885510a61e2c3f3884304ea29ac029855d097220fc5e9850317f61d22183c6e30e061bfc5198667182a1e841a783510dc6097415c8059182e1e2c5d68b37060e15245358a5b0b85307e1648c1d161f214c4218b0e983b1b8c58f88be97cb1b8c12e82b900b224ac2a48be314d60d441a6834f108e210442588c50f161e8c4cf880505922eb437f8c15120214345f24c1b8032097407680e504f23066174816903c92e7e41689388f43143447d43078572265c0b48bad0612097413a834f06a21b8c02c8bed166e0c1c5cf855d16fa1e8260bc34f06a21b8c12e82b900b20c244238a6b0dde1d0c2ae86490e6d30564168c13927a30463328938937b0adc4de4c0f817a02fc0808148980b2234602893e981b183c4e24c058dc60974387870b127a23a41a182ff056a093c1ba87b10f5e1eb43c5879d133e09d454b8bad05ce1c0c380847901ce05a408c858b0cd2198c5cf89569047148c4114a57811a145c52b4b9d92ae1cf45cb876f1739050624e85c9180a05024eec07913b90c1e15c8307175a1c7a605c34316e30bfc5b84c0986861c0a5ecc4bf0015043608688e8860b09741828bd898071c3c474454b8a96300a5a8c5c50b86043c0a0849b16a1301e1a18b0d85fe2c32086c6e3056a0432602c49d148e03c42e44c03818e14b2600c063000200e41e784ea97ff1ed42984b9d966e2e725fec1a50bfd2fee1ca84e097f3067c14f4bf78bee246a5fac79d0f5d2fce227871e94331e040f2430784ba0c1c50c49bd84ba26f25f8c1d70c692fbe18586ef03f60b925f6c351069e255a5b7c26316dd2fae1a18be9860604fc1bb4be7813e1712577c55915dd2d2e23685c50e8603b45a54be58b1611b42e189570e3e11042954be38a92162c5358be193e21c0a5efc1410edb1d0c3b64bcf822a00fc06847f782360444052479f822e2f3a3c3c25d061229ac377844f0f0e159407580f505ce09d43c5879e8acb159439287f69743) (ReplayFast.packedGroup 6 0x33ce1818bd293ab164c4ea4cf180de0b4c1414cef868e31fa676c16102f11e9619586fa863f1e9418f4ceb83e618d2674c195053d339e30c841699cb00140af8aa899c7096c14843b589ba12f41da4ce194c21c0266fc5591525337628e841a99b707fc101837c99b305f40b24cd7859a025a5dfc4fb177d33560af817899a71f9c2724cd1848a1d0a667c54913fe27c45494acf83aa2b3c0e949ff8b1627fa666c39f07c5332e3f3885513d933262cb882482371c0c08d84e4998f1aec18b8cc58ac61bc21d4c6bb0ac20ea42674cc3859a1b52639c24718e53306324824d0d2d32fe1b6816305f532f615886bb00ba0c4c12d89ad12fd01ee03d859f09c911de4f0899f08ed32ee30489df801a0aec4ef4cb98dba0c0c3774cb7862a0dd24bfc34712fd32d60fa863892cb267c4b287030d6a25fa659c283008a2aa2658c1370b8932be0ff8374995b037417c4a918c7a1aec5484cab9022215c5134ca9827e29d2653cb5518ad32961a986690e0d328e0bf85fa9943030405f804501351f5620a87d5082d327e1ac8c9f01f6258264fc2bd0501327619582f2993722c45c188d899331cc41ba4c4b8546312c1504c978d822a2a5fac00700e520761a08263103a2fd41724c9183e618da082c28304fe04146484c9584fe324e1938329004d324610b8026991f18444d04c8d85aa0b5c0094a3989fe28e2645c74f10b11e9e2318109004d124e0cd85f886af0c2418c83570f4e1cda077c4970b86171424980ef0e71077637281dc843f1c0423c8113043e255a644c5f90bee0f4c0d1800a990f310c1328720990b01a403880e0990713ec35f805f18f61f6426847cd884a1f343b54c81809a2c6a63fc25b05520a3263ec49b0aae265a63dc13d0ab6171263cc29f054604b404b4969882e25a42094075809201d23d0c6a90f4131de0dc86cb051a0a3c0c4807d10e506e648d88cf0d9206e263ac28300922aa2639c24d0e710e361c684e098e311841da4c6f8dc2165c37f4c6d88a610ea107c20f04ad31ae10381f498d303fc0704c6785020a1416a817898cb167c1a58706932f163c2e1447589ce11d427240a180fa028200dc01b132d2fee3418bfa98c7049c04b4c61824e038262fc597146531762c384e0878300341e04c2d835208f461649f580f227d21f7c59709c90f061e083ee98b715645c74c5986961ce262bc6e10b2e1c0a62ac58709c9314e2ac84ce977f1b0c5df473d8c221cf2089c11102261c0a628c23104ad313e163808d139531360188096989708ec0d44c498d7a093c1898aca988f210c3d742258dba1bba10dc225043531160ac815104e5086e10d83749887099c3f54c418072259a61fc3a712cd287636587930fce287261ec4ff0fc530ee35d854f0db61bc261cc54f09a130de127849d0d3530d6187816b04e507f6187827303fa0dd2619c55914d530c60f882fa985f1ebc4218a82985b08d431a4c2b847e0db2614c313068e096c154885510b61e2c3c9873104e60a340d8c1b1184d2f8636b854f0b2e2f845f34c2786260dd21a2c6cb04b60aa41a28081051d16762ce83c309c10486090809a984b184436a47df86261af402e85590a121f7a399c6bf09fe1c6c2cb87329847069c2ff411d8d8a0d54147811d0e050ba618c82e89843162c37087030a5a0cfc06182f48f4b1c943d24c1f8ac21bb24d6c9ad04e9306e1108742979b16445e64c198102139218ec7250f4a0c7260bc05d0f0d2bd619082f286a31b8c1a88af4982b0dec0778374980b30141bb80f101da1342602c0f701e61342016c59d005930062c38a4697f707c431a4bed868e0a32540c6e315012f9e36b8a8297cb04ac17b4bdb8dae19945654bd58d9a17525e9c24f1039256e1e385d712b528d635f84ff00ba28d43f14bc98dc229125d8c6cb12fd2eb606080bd024205225cfc82514d229225cec9c1148d2e5627d813f0e362d2e3ec85c4968f183c1f04b0f8c321b5253ec741108125ee27d87e312f62e3a412c6c71049256e330895a94b70b5c50cc06f0501267654385e892d30e8423e83e68fe30f2c1e689588fdb0cd419b80268fa70bec17982130fa512be25784148fab0e641f347d381fa0cf2104c2f504120bea3dcc2f505f208dc57d47a18d6e09ca3cfc2c313320a7c0228365012d1e6e161829e8f0f1afc184854f0fbd1e0609380948ea30a3c11282908e7b067416581d08acb175c4b4454b8b3227521a7c6770bf107e62cb891883cb0074446405382a607e40f2402d8cce0f0c53e401d80a608743c0893d0f3e007415a876c805703ac2b2401d869e0c24371825d005600741a7802d0f5a152c3b6402d94d6153c39e402b8dc600ac016859917910d3e18486e304ba16dc3d08751003b211c420878b0f36267c4cb8bad05ca0b9c1a7870102d2046400e47518dc61d443c347a18dc6166423c89f10f0d1e7e38a8bae8f0b02943b187ec8f0324f42e3876d8e2a23a23a8c59b0b320c24371825d14d60c1429485530aaa0b9c38f878512ae216c1a7473d86121b8c12e879b133e0b9c1a784790232267239ac8410f4614aa029c05311191bf639786b88ceb0adc33a40538dc6097410e86fd0e2a1c344a588f106860bfc15a80528a970d0c2a546fd8dfa24f447485c7856a171a37ec71504391a4637f8a330cca250224fc7d3093d014e029854a869f))) (q (q (ReplayFast.packedGroup 6 0x24326adcd5b111537664878a851219375e0ff82bd04fd36e66dc803500660024002833f0772284c1db802301be0dac30a860f0a8216142d485a1091a2af4319870f127e1b5c58a8db10e06214c42186ed1b5b36b44854db9897636e26eac855101e374e49d8919127223ec1e386849ba31b5c36f8948859f0b3c50c4dcf927619ac49c4db99b72002430a83b69b7312ec6dc4d7b85aa35ea6e6c95b11f5372e16a827e9b9324842c789369b8f36cc48c4dc59262163c48d4dc3923e163c49a4dc19026256a6dfc943150a251a6dec943078e24026dcc0090c020ee450983b7004a116464883f70c1e18646da85850b5216846dc893f0f4a1bec0be82eb02ca05fc55e893b12721b7c5424abd8d822af26dcc585067e1bac6db8abf1b7136ee49d85d7127136e636b870310aa203c49d8939111a2e0c45f4db786b21c5a6dacc910b02123a6d9c58f125d36c635d890a9b5f36bc6d888690a0624226d8c4fb09fe21ba6d7c917120a14244354dad8ab224ba6d5cdab0d961b2448d4dab91721b1c4604da9865e009a6d3c4630c65369631a864f160234d66498d349b4704b409382fa9b4308ec1b642958d8a0a52697c9450a9e249a336c1870cda179a695c1711a552d8e697837a818f031c5b14d9f8c7a31226cec545171d1e1e02e88c90f0e23c26cdc31306ed36661ef8d9786c60d9401b4d9586b20bd25e0c48d0262262a09dc13b17812ee61b08bb89b271a0c34080369b232ad44a94c99993221326c7c2bf158d36361278aca9b17040c0a34d89857e0cc26c3c30317d21ebc42187769b0b041c0394d8383a6074410682569b030afc68a44b18206042425885d49aff2aa40398bf3804205e223ec47d07c1178e00b80be86670f5427b4255845e0952163c2c713950cc60ce82a2843f153c29741ff86660cc207ac6d7068e1b142f185d901e903c618986d70f62211c42a8c2706ee2c4c54181ff043e03c45f94c458c72201c5dd4c418992002a57fc32d15fd07f630c851b05961b5207ac3130d7a0aa412d870110aa214c42d878b0f26210c398828d051e2a0c4ae81fd04ea311407a844f18812a163358a85144135f612781bc9af705c413f4b698bf22da42fd4d79897224620f7c1ef006d35de17c812901c10c961928323004d107620e87389aeb264431a896f042e115c32e4d7386b20a7a657c203195d35c6157826503022fb26b7c0e1004e04a419681e705e535b635e88a68eef149c41e8776863b080c18e4d6b85f20bcc634c12918d135a617982f503d6035c0134d678c1a19f41eb85fc9acb161c4124d63820628626b0c21302f5357e10a82849abb0d1c4774d5b917a06244984d598d561a941a3828e9aaf1af40f24d55898a02526a9c21302120cea623cc47197135463078411081a148c0094d4f92c618d26a6c32f065a0bb401389710862150266fc6bb19bd33fe15185fb19fe17e2564cac90d292c0e0988b029a970d1c1a688f1162223722bbc23d034d15d62ba8577004d30a635a8c289a930d1c3834d478d6a163c53d4d458dae1b844964d438dae252a6a0c1f318cd07d631b8633047207d2409c8130e9614042c788249a7f163c53f45e98312181c2f44d3d89060e7c21d4d3b8c2217e269cc007012d346e0938d1a9a6f153c5494d3581ae0be2126c315049a0dd2699cc290fd50a561a68263052934c636b8a930d8a297a697c139166d34b654089f1197134ae0cb81d09a5306942fc4d278fd6214c3844d259972348e4f88c0883c3267c3d187030dfe14ac114847303c1348644c8263112d347e27d85870b85347653e86ec8b0700842c14d1b8096037a68cc2b106822fa2577caef1212153c49143f987f20ff423241cd8486073268bc13515b92d2e284813f16962e3a68ac199053d344e0a4814b0202004405e4d1185960bec0b181a8935b26b45d84d0f8826105422c83b89a1b18ec3198b1499ff04b44c94c878022074a62dc23d006d30a63588c8686af0c4c1ab401d835e0072007c26b001d2db63608b6c92ff0ac44bf4a958d8a30a251ac6bf18b528a612d8a348d0f0ab454a46858d8228a22c0c685006a1a1a2bec57d00461602643c6b7190d0d5e18d835695231b6454849658d962592250c6c709412e5635f8b948f0f09743c3427b89fe09ea0f2c26b03c92fbe36e8bee934f1afc4d34be38dba2f8a5b6c6df16d92c8e3718b2288ef1b0c23b497f8d8625fa60bc25d182d2f863618be092f71afc4bd4a35855a28d24dec6bf13792d061708b4095871b8c5614ca58d8633fa64bc6c5194901ee361807a98131b8c6044bed8d8a2fb254ac6cb15291f7e15b87de8b3b1b0c2ce42e98d7a0ba261ac2b518690eb636e83ac860b1b741824b8f8d7e2e3a5a7c393169d2cd63658b349453175c514495b8c06256a62bc66b192d30e63618c56978f1aec61c43ef8d860fba2a5c6e10a952e8e35f8bc6963f1afc5d14ac58dc62c7a0fdc6e3158904360fd810c977708d45dd4ccd89063332635c16118d51e0602587808f131e2401b4c638096318a685c913177e2482570cae109c134261a68b209a0f0bf4028828083771d843be80a513ea06ea52ac2a914a934161a3818918fd30a635e8c289a07162c2a485c29a030e8c21d4cff8b1e28ca67ec99b138d33ee04682c1054533e65548cb3000a312a67bc6d713d933d602e82ad04e9) (ReplayFast.packedGroup 6 0x324470083211bb1380617981611d4d37666fb8db1127224fc49e888d11d224ec6d686d90cc2093c70d8e009b7313243d284c11936002c55e8c911b7637442c08e41006e07b417982fd064209647238939048205fc2f3893f101a210c2014d1b806e067c3484c9b81b6168c2a046919b7200da15ecc910015037e15e8e490df61c3c06f83391c7d037e25d82bd1c921bec19b87ed08a60cd4387870d0e161b3c1af8601076e186430786910c1e186430080df175e37d2348c9b30f3601e468d817f19aa150474b8585163a2af46228de11b7636fc7238dd90d2221543f3880f0bce39e45c1cbbf123521fe74880968b5f00d42d742bd89760af2373c1a5053d0af66d883b70c32183c15e86e707ee389206fce690c6607d431b84c91c3200cc06f46e78e2a0af41db860f0c32185420283b9004a008c50983bb140a0d7c72f86e70c02326c43f8b829cbf18cc0fa8637099239b406f4c9b8d9e0a847488d1b0a8216842648e56857b0edc30786190c2a102420283b9140a0d7c3008e5f004a284c38b82bd05a2326c13f817902c218dc757c8d5117e0d346fa4c9b9be636c417e8eaf1bee2e0c72386ef108e2104407899f117e257c64d4eaf85a239a431b84c1099231ac7588aa8857b0b445098db113661e6c748817f19aa0af474b827f0b0a2c7455e82fd0c661b9c49f8dbf080621044cf86909cbf0edc30786190c2a10141dd835f0e2a281450983b9004a008c19d82591d5e05e40b0815f000a18dc7368e5f0b02168412080369b3f231443e8b71116521fe6f7887f1aae388c45688a910f6226c3fa889690ff21fc46b88db1132232446c86651b3d3ac6168838719423a4405f4eaf89923a9a756c6cf053d3aae3678c4a9d53242c4978559127d3806414869696f32de447a8e01120939ae735890c9ceb39d44904e6b9cd62512753c28504fe0b5c0394d239a461dfa752c6d70de13a8e3bf89f115013a863328a809d3f1b5c74e4aa783122a9a74ec6f11c46226454188c89d07388c74188989d37022401b4e9996ea2a02728c6e318122ed437f4b83970628fc7284e4d9262234c72688e69d2f2e1c67c4e4b8e06392c3358e929d1f18f434b4b2396463a3c46c404b8096002a74ac8dd11a615644664e9391ae0d0c4754e91825e049c2a04e659cca1bfa747ca3311b52ed65da88ee9d1b0afc13f4e8b92361f8c4394e89806e39fc0054b8590d222145c288e09d0f233c73a8a6a9d0b227c62988a49d070c4c46441b9919e22e4471834103713a0645a8825118139fe0cf82a49cfb01f44374e7b921a241448484a111e539e64998565126139de59989749ceb245c2ac89049cdf39bc45b4e738d2e37ee6fd888c9ce300dc598800a9cdf0d044704e6d8b46397a735c5591261037e06f81ef091a1502734c633047218da733c8d512be22fa732ce650cca231456288da9ccb235c56288c089a7244c45784d310f1398e0b781649cc300c43454e5f8a82175408f80de9cbb05d413f4e5b91920d1c4584e5983de18d20f4c1e90c6d34865528d209caf0a7c005819f006d395646e834d118d394e1a688d48243030441a81210179394646e89451292231c335895e975f2ebc46a4e4f91ba0d0c4784e4d8cd62a02725c8d9068623b2724c56f1409391e72386650cc62502723c9430cd6251a722ca4911bd390e16882809c8316842474e3f89760ee271ec1eb0c6d38ee49088af118e1a1c43c4e399bd607ac71bc6350c6e10dc3454e35825a00da719c8c30c7a2312718c9c1149138be2b680269c5b23340f2889e9c57041c08482849c53233c03e8862915722ac456495b9292240c490894512b6252a713c2c10505387625d8e1c9c4b08746f288dc9c470c24181889a9c4323543bf88e886bf12ec1af4e1f82e6002a70dcdf71c350d7e1af8e1d898e281270dc8430dda24fa70cc6150c1e1a2a70bca3f18ad2e0e4a488c7128a2e0c44a4e159c2a244c35f88ae9c2b1af435d889e9937235c64d887e9c2712dc2474dd791ba07944574b2b91ae199446d42bd9bae0af42298283165615020dcc8b90372221a6ffc935126224cc45e8dff1115384647188df11d6256c4774e0f8d822512706c6c5117d382e10e8e099ada24fa703c04500153816034800a9c0702440054df99bf23022169c2d30501308e3088c229c03141c48b4dff831215921afc35f12e9378637186df11b12cae0238de08dcf2cac46e86e71291100e58a86ee87ef1b0449c43bb880611641dd433b8046009419d439987ee0e641db4dfd91d20c4c4534dfb849e23a26fccb75077d37de58a893e86bf12ec1af4db983da05921afc35f1b72002419f860114260edc64883f71bf204c401b83630c1e37da6fccc91067e18042a080db006e08fc1b18b311bef18646fac88d127224ec45f8c57147e2e0a6f9c6d70dc623726f8c7030e02370c3328dc49bd708fc11b863486bf36e46f583f700120ee45098de90046001401b80df047e1504319858509822cc455e85b30c2a1c541b3870d1b62374419f835f0e06214c42188d5127624fc474893d06062bc26f7c6c10d8a23026d8cdb1127d37b643e8d7d10c137ae00483b69bd304c409485409bcf24fc6f2cd6d1bc7087446a4de181f6037a6dcc4bb1b71276612e89d8915722a445088ab12b622726efc0bd017e040403b4ddd8bae179a6edc90f0bae)) (q (ReplayFast.packedGroup 6 0x378447188e111ce23b45e58e4d09f6381c42a807919a53cbe3fa870f1e561c2c30088db122223bc3608e47150221543f3880f144205fc4cc84c100f2247c5df8f2d8e1a24d2795c7f509821c3c367870d1dfe3ca646a8f1b91d222346e388bf0dc6098c0c482af14893bfe387870b0992131c77f800b0ca6258c37b81050502057c0358c788feb1fd449c4f1585560ae443047f589763ca430c87f51c123c5430084c11e361c5449f8abd0dae24f448588fb123213f42f5c3c714fe00b42cf85ea9e533c543fa8f279c121b046eb88d51e4b355c4534f238cca252a790c665127939860198e609e3f2374489893710f223c44578e4f13793b8e77188789e3b118c32e4f1b875a24fa3fac4bb0fe9381e4cc89b302fe0cfc70b85648feb13043fa4c1b8e2a24ba575ce0710651fd649f8aeb1b623c543fa8df7157a23546e78d2d0ed91fd65758db11216246436388d50dba3c5449e86010fea186447d84fd078e29fc016859f0e2a17ae33288d50dba23a45d783031a5a2a047518a8d0c92191c42a88530ac6203c3ce87370bd6306c17247f59e2a24f433288d50dba1804446871511d20c0c6c687f50c763bfc45f4ac995921bb277fce3713321e6c0968cf99bd60daa575caeb127d2d460b3805105052bae78a83ad0c320c1446a43ad96f223ec49e890b125e36b46e38b9f12310c3649e893b125e36b448c8aeb19490c163608db11e261b046d8836f060a24f4485892f1b5a371c48c88bf0cca13ec5628d31141e215442c8649061a1f9c40287e31dfd0c1616884c9098e002c1828cf902be31e2182c36f1b62027449e890b125e36b46e389190cca13ec513885510a621643f38843100a2efc18283ad16a13c5649c893f09763c52090c06f05ae14740904f158e223c5278cc74b0d7115b62b680769e2f057c0054f159b621b0438984c111aa3c4e6d689e791d2371c691466b8d820f1c4f345358cd6243a0f4c9710a6a19540f44da78a6a369c41c4f11890e10f2787c933027e21d2786c34117613c2e45e88b7112e2e3c4304e8d92e21be40ba8e8c9e1310dc41c4f07824604b405f4da78862369a771c913124228e44574ed3919a3b4c59088b699731b747714bf186061b74421879d19720b9431d8bf09e0b3c1447d40a191d224bc48c88bf014221c2782c939104a2462781cdad1c41028609f80a09e032ce400542259c46089277fcb5109c932b60f58cac9dfb1b8c5b588178dc6205a77dc349166d1fe6214842d07cd0b4e37d82d300d6258a2b3c01f0ff2159a77cc1f302c93a864a588f11d422372080c10102060a0277bc64f1de13bd60bc81611ddd3bce11b82f4946328c42a04ad38dbe2b4a6b4c3251ad13bc62188c909ddf34d421886369a6b34d40134c5986923162338c671079a17926d4cd6915fe36a2776c7ed0df52f2e473858f17953bae2b48464998b10c42324cb7849232da5d3c31b19890c7e38f831f174e255a676c20719d931666638c58828f047c07c81469443250c51089469703251c4998b810d293ba601985a31545206e40d88569c9b392c5408e4d0b1e238a6c6c3031b193b9e043800a9dcb17642f24e37985a3b940cf8e369dcb058c6164ee3861209741724191830e06426a1cee11a861b5c4a288c711e219946a44ee18e061bfc6ae86651c7d3b7e5768a8293e727cc3804e2f8ad238ba18cc3190de110ce21980368b0700942c14edd84260cf270ec2d11065037e70e80de81671fb40594edb910e246c48e88b90312377276cc53704113b5e484849d11e53b566498ea69da722140c488b69da3214c4218e209d9f0b0c1404dbf9bde224c4a188c5031236fa766ca471279378e54e8de2803b225446e88af16b20072765c3f71bc53b26465888311fa22d455388de81bf131c06f4ec7859a21fa75dce251d761b0446b830911513b1624686889c2338444764ec3917a156445b4ec19222247c4628a2910ed3afe55e8db89d7b24f449d88a715e223a275dc8dd1c1e087275ccdad0de13ade75a88f50a1621aa75ac4fd09fe219a759c8fb1216142c4384e4b9c961bfa758c7031d2228cc6ae4e9791d227ac45f4e9191da27ac4614e85917e292c4464e7990a6210c201893e9cbf0bbc31b4db99c8e1bfa6dac8c3068e23b2202c0db05f50eee244848d0bfd0e6634881a1006d0d7e0f3816481bf037c25d84c914260af425d83b91b720edc30c8409080a008c5098e49099213041af860107321c3c367870d1b6a3a441dd4db580ee0524060809707770a846fa4399874a130425d83b70c2a397c49f8dd1099239240058df71b72382455e83b9004a18640be802300ee1024202839914260eec06f835f0d9e1c5c6da80db05ea150417e85850dde391c52f4db589822af46dd84c9097636d417e83870dde030442380971b5e1f6c3a482a1117e096c7424e5f899212ec72483b70c2a002c1dc80251b7218640be80230732284c1dd80df06be326c6da8715067934fe47f89471a7e24ca6dac2f515be14f46da86909c93183c1db4d5d9aba231271fc8eb068e230270dc6d911d6250c578c31315e138660f982fa9b7312ec6dc4df5917e23a41a38df49c030c841674dd982e2065c3484db9940a36e2369c6d30a422aa2059c285016609fa6dcc0df06be284c26487a50c020ee41db83bb073236c401180250c2a18643078db90016) (ReplayFast.packedGroup 6 0x1cdc39d87190ee2015c13a8279056a05b202fc6bf00be156c2684e8b8cca3bf22dec6c70b79016618980589b0f0b846c340e3800a038a653c6e1194d2f163638bc4935b096c4d64c79898231e2048c00501212a1636f8a849cdb195471e4c5389f6314a64fc329193d078637081e08f7f1afc3df40598d76016262cc6d718b139a635f8f5097d31af45f44e1b9c123aea703c6c11c0d37c664d8e6c9b832af46f84a7f8d8629fa6c6c6ab1e7935d63608ea08cd714043354d6f8dba36326b2cdab1db5351e35e8e1a89a7385426940e39ade038a653c6c3194d00b6361802c973f141c5cf4bc5879a2f124d6c6bf13592bc636c8af0997b07cc6ba4a858d822a12614c6ab1851320e2ad8c8298fb13ec63e46078d9632f21e0c607078119ce360867290271b0c40946758d7e19d2338c6c30ce1292e3648a4a974f1af45d34c538d76314a336c5d70cd911be363846e843f1b6c10f45e98d9217a269bc6bb1a6d347e2a28d1e99031b146a44c6d8a06351a632c6c318c92b4e3608ad2979f13f44124aa78d922a9a4ecc6dd13b12dbe2808d6494d71b145b74759834a1d6246dc36f179d13ce2798c8087370e6c63647a7842e1e9a46cc25d0d7e156436e8a7d14d516f609c85bd1e75232e2c881390b8919ce1a486730e0d204e2c78ad2831b063438684c112723d2c0c6881311961fd473488d511b20b5c7978e8d1dfe131c16983b70dee1fb419b8f2b086228c401984b491b33d2c0c6870f119623647348f591b8123665bc88db12861b8c46c4e69957a24f449c8dcd92322a745bc86651b8e23ec4538a7f11aa1acc77e48cb8fea232c6e682d71e9137360c688cb157a1c3c7a58daf127a3d646e088d711a6233c4648863116219942c78ad51a9137066d78abd0dc62c9469f8df11b8a230442a87e71d1534fe3328abd158621543c98f5f1232199456188550fce1e4c69f88651ec622ca69fc79310e23c3445f48cb957a1fd469f88cb1bc534fe7a9818c91970b747a4481389823d540c6870d0e1e3d2c3fa8e69059a1b5427c85231272378446c88cb12322af46f088d91026391c5408855101e373469f48d9926a236c48f88ef12020d0c33548cb91a6233c46c8dc11195204e47388e31c22204c46f4e6992721fd40c68f551eba06343868d211eae233444c86bf1cd13d5e7a5818d0e1e3d5a7b1cf0d00fa2efc4734f5589823d547ac818d0e1a2af43878f4b1c8e3d8c56188550f2623a445f88711e1a24627b1cdaf11a6233c46d8863116223642c78ad519493d8674588c09ebf241447088691e1a22da734c8d711a639a44674e8d85ae1be44b88e8d0daa09fc14081730156312a7aec2d71e923cba7adc50910e13d661618c789eaf391c6f78a9d1b7634846f08b5515853d560c6870d1ea71c3c4de4f4b8e16063256bcad71209375e7078dd69e6f3cdc303860311253cde480860511053cc653589cd1471159e2258566935b017415689ac9cd339a446c4f2792be22f2734c58f16d931ae2908cc297d30d0c7a54bcf9da60ac442f49e79cd231ac31b478f90de219443585591e6117ae73788b711c221a41588909120a238445b886917d21e3c786418d927e13044f387151e6e279c6d8890b127224f446a89190dba1b1c0c684f90a3e23ec30185ea831b24e436388d511d20c0c79b893d0dba36c43fa85271e422ebc3808d2d1d46215442986470c92158c3ce87250e7e1dac3c1818d117e3c9c36a418d8f26098c0fd874905ca2f3c086818d05293d2e181825d00b13c3613182b11e193c9e16582c31e4d3d0e1de849108193cde38889e69da70aa4156886480572fbc01582e69c4b1f7c4314cd38d8e24625f5c60311f5279e6d889e71e8638945f584c119a52fae49f8db11c4a24bc46a8beb1e6e3c9a5f5c2a71b620b0c16a82d71bde2fac7694f439e8624ba712c2d105b20b246f78e249e8724e47a18f4a9ea3372477e4f4f8a2e1b527a5c4c1127e279c6d8890b1e9636bc7a6c5591e4224644388dc70446289a7a5c9e7075a1fd47a4c5230da92fae2ac88e90efe211c42687930e622fac4308aa710b939ae3a480f099a72af46694059856e017402c80f099a739ac6694f479812205e40b885293cf13044f34f458426009a4f3c93f1b5a2af438989e698f313242638c791e2e2aa2023c04701f601ca7a1c4c115793d0628b8f3f85ba1b5279ec98305013cee3f884e09e7322844578f3111353cde16e89bc9e6b273451a4ed3922639bc442886911c23b4c3c783be9e67098c53d4f318b1e348a669c8d7128a371469188ea93cf23546d889e7127d2a6e303888c8feb12ec3fa40918122312a3fac7f50e1a130454d49bd91d22354453890b125e21c41a189bc980f2dd46034a9b953618643fa8b791272235447d892f12321b8c3878baf0cd52a6e7988cd309822af434688d5114e2a6c0f24f319e62185c49e46fd8dfa133a798cf310c2a24f2798c7f50e16186a007c8a71536003a669ccd312713cbe7948def0e1a2de446a88fb1b8e24643718a7e99a7334c26087f50e1e18643868b7911aa23ec5d7892f12321b8c3354f2b998a3bb2794c70b1279334e3fa8cd30e1e1c342608f289c9b085413f4cd39e561fd438684c11e5e2f2e55e870b1c8e1c3c30088d5179636ec3008a8110aa1f9c40785e702fe266403c890b12322efc4974bcb957a)))) (q (q (q (ReplayFast.packedGroup 6 0x23a445f893f1b8e30d44384a6d8b7a3204385867b157a0b0c536892e9b4b36ac536c4fb1ba236ec497893f1b9e15645368a268cc324e4474888d127e24ec302824f0db219845654d3584ce1c82640c67b157a3204497890b1ba237dc723858f0dfe214c4218cdf127d32064ba867b001e16f41958d7b1a9225d42de800f065619ec2c08abd058609fc0b9816102be25c469a8c9d05f226643d28457067e365c29e807908ba242c2478c81077a139c3f388551b8e31926c6c8550fce3c126a4c939127a22343028df498cb391c383467b801e16f463289750cf307cc33d8da50cf200dc06d82f91dee324a58ec6ff0dae2c72640c4fb125d19ee33d81f11b492c764788b1d118d319600785bd12ea1c5c0f98005065632746bd82f901ae258c7538e391de930d62ac8a7094db214c29cc6bb14d90bde29c82f693df097c5ae45c18a860dd41bd82fd0b8227bc37d4b97841207da5cac58f1a912c766e48d4894ef1b1c1e58ee49057035c17d40f584b60aa407a84388d6b00c46894693856e04fc2e4869306fa0dec187831106963bea2dec8a7163a2af46c686eb153a003c4858939123223a44978dc71e4224f453b888d0c0a093c2de882b10aa1a5c65287070c7624ec19f8da90ce73bc44ba45bd849e181415a8c8309f61f6c3c587e7101e13840c183cb0ce6215c42c885b134a2014398869b0d2e31f435a8caf19b630d41a482610b791ad639f8737103e1c64326826116d919ce1e684fb18ca19cc37f87f112ae1ad45d18c35172d29de53b885519021c1c45f833f1c9d29de48c8c8309f624e43c987e71e0a2efc270861900f20f341e58a77117e0b2c36a82a10a460cfc4388707056e04fc5ca807b10b6155c639873106f529de12d8347055229da6c6c8a7163a24fc497890b0ab224e448c88e91e422f9c4f88a269a7f036c688ce1912e933f62918bdd8c323cfa2c1c5831e392c763858b1c979736344004b57854234441524b1d914e24fc48c890b0dae2af4474892f1b8e36b427d8b4b150621c4423884b0fb61f9c4028c531e0a13842e183a50c2a148c7a14b1b8e061bfc19f878f8cbe2ce221cc6d704b60d1c1548e6a875b18547a4430584b622fa117c43903e6002a0e8c9051212238448988b719ee27c45f3418d91aa229c3868919031a1b8c6d88abd0b0a074435b8dbb11d224fc1818d250686302431d88530f3a0b940eb853b0c6d07464858db1031a2af42d085a30b0a1c440e8893f1ca2214c42188550fce23a4161803706063494201863b17ba131c11d823f1332396403c800b15d6139404384f9136e3ad20e8cdb1157a22fc0d6c6e304c62d5a092c1d503a208bc0d6400f8056003c49c88a711aa1c3c389893f12321c3c0c683ad0f1e0494182478f921624bc27d86bb157a3d32007c93911aa003c35786b3031a00ac3c788a70b5e2ab42c2890b123224f45d788e9125e3024335885511f61f9c5df8079136634fc78d478f8d5e1aa40c685850e16242c49f88e9125e1564691400f92722354015890b19fa24640c685af155a1e3c58e8abd1b9a39a400782c30f3626cc0d4800502c6284458d806b01561b5438b8d4f179539a60c685af155a393e1658ce912e9373645688ef126a26cc3718343138e01e442a8d8d8fce2efa67ecf1b00560634485878f19fa24f47978d3f824a34fa67ec78f0e2d334e4388f33117d2f765fc897494db268c42187eb14da363241dc13f17b91e3e0c6870b0b5e2ab455e883b0f1e26cc03c8cd3124224dc7278d0b0dc633f2669cabd0d76334a3c7c5850f1e37340928e6911e2231c44a8b4114822a9a734cb250d7639a435d86dd0e9221543814dcd964a3734490893712061b8c3354dcd8dba1aec7468dcd1cd3098c734478f9b5e1e3c49088f1118e3ccc43c478f9b5e1b7435d878f1d1a2364734c8b31d86348a46cc2631e321f8a41dc8a5115e38542ac8f38902f05fc3cd402b831a236440b802b11a90ba61898b13198e2a0c174844f0ee100ae38a802a8ac71acc48c893d11f613f453f402b8e1a1adc35486b3157a16842d185b70b0a149c015883b006e23ac4a282191d26348c69287030ac2158c42988430f3a2fbc65c873f0f0604325d3cbcf120520ee29385850b6e2af401587111ca22154429878b10861e742ed85d90d6e1aa4359826b127e2ebc474883b06122e9c5f785610ee103d607a8bec902f235446c870d102d373635c87eb0e96214c5e78dcc902f063446c85850e2a09ac70a8abd0e22205a6e6cc0911bd2bb6474867510e100ae1358e1504ba238448982ff0dc6348c1a18d251812113c42988430f3a00aa46cc18d11b224e46e6870f11aa1abc6e687130d661614576891f1242199452f8e8695db1abc354826b043a242c2c28e69024a2de449f8dad1e0a0c245768ea49cd324fc6d68f3110e1373646a826b0d521abc734821d1d1604946e6893c9d1709ac4de4e698d5e1aa43858cd39e2624fa46cc8d9127129f64298c0891b3063453e88d512161c4c2c28abd0e1e1afc66988d91d1624d2669cf231cd129f666988d5031a29f448585850d7e205a092c5230022186423f85b3025e049456e4817902e394253ec8d5031a242c53e85850e161afc7a388f09d4311742594a7d94fa2352746c6eb1cea348c4714a3d879628f253ec6dd04ba1af453e8f0299eb1afc67a47718d7e) (ReplayFast.packedGroup 6 0x1c3479a80370b42129c264809716ae0a9406b814703522b7c19e8ed90ba9129628f8e87059a1c3414f82a11e6a06a456f8087094a0bf406b8a6d1c6e1982632c8e3116630f4432482b9152351c4a047f98ff210320bbc17710563b720c6c00f0e2206324f9c9f311f52e9e64982ed0f4e115c2a04a9b85ea0bcc06b80dd19da3a9a4f9ca9b127127c66fe8ae891571b5c38187cf93e22ba2342c0d714d9173610a8ed48ac7288445f45618dae3382299c07d10c9108e0f182fa87cb00c401a823918b60bec17981cf01ae3b721abc921122622bc4d6887883c713240f68972831b003c0f1802b80561c540c641e3801e1c5400783570b4616842c281e30a8614cc2b58e2f006e36c449f83e519020bf477943e59b2e08220f1c00f06ae16842d1858505c22af429383e50ac636ec7238c6b006e36c44858dd11bee22fc34289190432319445589f31a62215442982fd0ac21fac3f3880f10323bcc1328ba71c22035c06e86290c560c5475381e30f061f3c211800b02e23522211c38b084611c4734456386ae16141f2800f0e1a36c4485893f0ac6246445f8abd1a8621543f38c3d10e20b5c29085a3098e0edc2e685cf0daa328430d81c91b96325417e8cc50c7627ca2b1c8bf121636c455e8d430dae2154453825b0e92158c49c43e5801e0d5c2d185a10b0a2af41f28c6b006e365c6e88df7127e36e445588551b02203c7a84c6b8e1a003a5d3c90f12822f3c47f49f3957a350c42a88530fce210c574892112262e9c4a248ab9b722154429880f108622aa1f2c00f06ae168426484c70a7a3ce21abc00f0e2a0f920c8c19106ad256e36b89f29293096c67a48ab91563842342c921128a252c48188f112921a1446343e59b4e003c3868abd1b6224fc1f288bf18d637446fb8f3f08060bf4510895b12ea35ec6a44c6b917e36c449f84c70992002c0f98c6b18560db431c8cbd0a7e3bca635c4c9098e2af470c8b3915a214fc32f82fd057a18ec36b8ae91082267c3808a21868e23a21f2c00f0e1a36c449f8da7157a3d346e885811bee391c26384c900160f9419f895b0e020b0c4298c79108631ac7a9840287cb1324252853f0a6e0f92252c2fb03da058c5ab8cd7053d0f9626383e50992391c2a080d71e92390424884a5004e079c17982fd0426100c1af8847109205fc0ca880f134a39ac34a8a209ea339ac6e94f4d801e1c346d8893f157a131c264800b03e63d3419f8d97086e0af431c863b0cbe1b5c3808f5110a60b0c4218c7915d231ac7a9c2fd1af6186a7a8c6d70e02214c42188a712ba23a27a6c4c90016003c70c8ad101ae14fc15e8a6d0f360b0c0ca8c790c3631aa7a5ce470e01256e723870110aa214c40788431c22256c455cb1311553d2672b8e89059a318a342c3c70c061a1279ccd971e71369e007870d1e6a036c55e8db1117e24fc6d38b151ba236ec7238f3f08062a4c17e85430992326c774842d0046002c17a82f902c20cfc75387011e8f21543a4825b114d3cfe4238841101e267c70889f79c8e27da79bc0db1e6e326a6d3c03300621a2c007870d1a7e369c620c4c701b613246f48c41045e3cf665e82f88b73048c0198de90b72175279dc25b0552006279cce1900153cde2ea84511dd13cd606d803106ca2d5c17d820909920bd40448e2f098e21fc005822f02c63ba43cd8023067919866fb866112793cc601180210cb914d629a890c86b70d741ad80369e5f34c445f4f1b8a2a2c3a128c2510332074a781c85310863c0c49f4f198c2e3d02748c5591d213bce77982f89a0b251445788f1112a34144634f1391c2221454a889e8e530bf43944eff99521c0a77ec06700153bde2ac8ef69df7156444b8ef710c13ae66d88eb89d233a44474412582f6049277bcf3517cd3a465f388a69c7f3a4471f87029dcb3b94479850910cd3b96283850d10d13a465698e908d43231c541889689671a840e94459882a104c22c84b2954f23a445f8aa711193b6e16b8f4e9d6b26f4752c6191e813a4e4708869056222da746c8e11436227a745c2c30c361b52743c2cb161d39ae79b8943111e182447e4685868e1a12734ce47127223a449e88bf11f60d1c3018e68950b24e4542893a9c2f280c497893d127623ec4468a33109e30da68ac3631a291a1670b86849cd324e449d86c10d0a28fc5454e5985520abc43d4e4f8df611944b64a1b8552286a6dac5c913822b4a632cc651c7e31945698db49c7b084c0be4dcd83e638dc6488635053e10dc11f868a9b4b08540be4c819bde1bac36b8a611a8529b610b833c93fb02344fe400f8982003a521c9a5146d0bde17b8e3c801f003c48c45bd94861c0200cc0190de1003e00787130b79003e49c85bd14da1c3c485892f09f60b440078321050201446d88c810ab213443eb899f1ad33c845134c818b7a1c3c49f4a6d99022a7455e8d691bee24bc485893f1ba215643768841133e29b26b4c70f0b7932062de870f125e242c49f8abd153a003c6408abd127222fc49e858f0dae15643328a27114e096c3df4c81925e0dbc170828706b20b244e58d6900f210fc2ac84fb0dae163c5df87e50fce210c40088551576337c37885c5144e271c18e811304520d5a536c58f1b7125de35d86d70ab2163c381897709a119ee3ed8a388b7b246448585bd19021c2c33d8a6d125e369416b8c3589f6)) (q (ReplayFast.packedGroup 6 0x636264802b1a7e17444b9409b8982063401a80330056026c30783d70f1212041dc89750012263c5028d508773063401580350066026c307878909021a040d5817f07ae1324263800b16ae263c6a883b908c208bc3d2871688fb242c61a892e845f229c45f825b11d2371c49d8e590dbe291204dc18d0056026c17b822f080736c44f242f7960a0bdc2c1409b898e026c6d8802b031a27c44f2409b805606344f884c900160edc04d847d0906393c2a08403065635ec54d4403806629e40a48ae70ce618442f980170d9a1b3c060829f080519ce0d586f715bd026e264800b0056263c04d832b1535026e0c68033099200ac0058b5701362d544c780170ce6121c2a080d715ce052436680b90807100c182c305114d19ce0c68033099200ac4f8800b16ae026c55f8b55131e005c2ff8adf05fa0cbc0a4807780ee1b3405c893b0ce61a1c33189f696af068c5158ab5053e121c7634b55805613240c6800b131e27c42fb89d70cbe2afc514c8e913ef371c70b49f189921a042638f0093cb0c3449f41d183a2227a4a4cd3f17f600da0c6c18d0e2d20ae2fd85f7047a1a220f1c02b00160edc2b986890846078c73b80d70a7e0bcc2328f448ba3174459c478f87c2197673885d18d0600da0c6c22f031916061a385bc831b063401584c90b02174430784c70016101434481e31cee0bcc1968c9d02f910162fc81a102c6101401b45d180561604264818d096a131c1f083b7001615cc344842303c639dc29f8e4f193a36922b9c5ff1ce2058c2024571834628ac55a829f0d120b34626440391d22de42e8418d845e063217bc57112da25c42b9896303d60bda0c6c02b09ce100c30884c90b02131c005898f032e0ef42fc865f0d1200c40f182331bb20bcc0c682fd1b5e1a1c32e8685957e1a1232ec65d094b2afc48c84a5117d1a1e47088e311ce226c45988650b1e28a2342c9051212129445b46739b863b04456465d922e229445e886f068e26b2252c58f0949174648c8dc7117e29ec43845cd8daa0ffc0e945819b52194c21886fb1cbe15022b3c6550df5139e1658ac68807100c01544a593ca2e52219c9191b8e1382201c4c9098e0eba1e8c5fb18b617da1d7c3e1131e002a15ec487090617da117ced912e106ae2fc848b0bf5063630c82dd190d05de043803681bb214c4218ebc810f0b2c68a402b898200aa03dc94910e100ae007802b001e1c54007871100f605dc04380dd1a92003c386818d0356324c32e8021195a17320d5c5690862326c615836d046e18e20c6cdeb1c723bbc1b68e2f099208bc64d40dd810e05dc03d8abd15360bf41958c931b62352449f84c90ce618ec45f86d714421bbc42084c7133e002c3c787008153181451b408782ee01ec007818d0a3e2af43868f351b62021c19f83631b2e168425380dd0b0237dc6e883d1127e0b0c7a588531086100c54982fd0a8609fc14084c90baa3c5c3cf80a91331037600785a10586131c21b84c918f225d415e81f3174e09fc17c828102be14dc4cc80a90ba9021e007818d0a3e0b0c36a870d053e0a8454d8c93064e15a42558cd519660a0c04380a917aa168401b8e5701ba0ebc21686571dd505de03d800f031a147c4db41478e1a24fa03dcabd001e01ec19f8a9d028e1c340bb4147801e063403d84a50ace06ac54e833f157a1c3445f84e70dae1744342814717862ed4219895c8d0b18ec6f545d1957a0db4019868b1882150c71781eb0ba22a4c219c433108d174631d86348acf129403d833f001e16dc293870d06ae37f42e844e7928a252c47888c7115e341444a8f231cb2096c3ca8605031220442f386b30b79134e2d181231e6d0d5e490891311e2231c457887906ae1a1c27f8311061e1e444d18ee30ace134a0d5c51f00220b74783836d006a06aa252c07b067e003c0c6851f157a3a1c3868e1502ee0d941b18037067e131c21b84a5099225d414b82bd03e636940b241779bee391c0bb44a5886e25d44c88dcd0cbe18ec0bbc93f028f1b5c3808853108627c203dc4a5001e05dc38688bf1216051c10c8a9d157a24643428dd11b7627dc4388a2100fa13fc7a5885510a61f9c3a48843188601ec23a84e704ca20ac4ab83cb0e3927de6e888f1115e27dc3fcc25b16a91a160bb814703e212942e882fd05e5174648c88bf121621c451089ad114d05de0a38031006a129454e818d157a003c63588bf035624fc51086d702ee335a219c79311d224e407a88a682ef07c417984c9098e002c0bb8b33167106ae28f861900220b743ea85d31941051e252818d001e1c340a3861903562fe46a44147801e06345ab870d094a147c34285810ba200dc2d084a709920f44005843305ea0bcc0a381e71c5e1752219c2fd1b1617542a188bf153a2af47238357144215821abc8f1068e0d5a1e8c4a707a210cc72045d18a3e00cc2d180db0992026409985d10ba615047748aa10ff11a16007870d1a7e00dc21b84c9098e002c5688e190d0a32425abc4a5153a063455e800f0e1a22fc5ab81ab127e288436b8bf919af36ec7a38f4a97f313244b98ad103e605dc0b24b57801e147c5ee44a5953a003c0c684a500622fe43868b570992025a5abc0dd001e147c7438a9d054a08d45ab82f281bb00c401a81f1098e0bec06e8f4897f30b341508bf9010e25ca5abc2fd0cc1129628f8e87094a) (ReplayFast.packedGroup 6 0x1dc01583bb006a00cc4ba853d034632fa03bc0770e2201dc38a8975001200ac03b809b031a00d4019870d016a18447248657038a02e406e8c9315360db433982c30a8209fc14081731299037621489da817300ac03b809b12ea02d4260818d0e1a02e406b833f1b622ecc48c893f1ba21b0c06e870081af068c75640b9805601dc04d8033006a25d40e2870d031a02d432b80091c92183c30884c106da02e406b8e3d02ca0bbc2a08483090e17fa06bc2f305ea079c06b853f13b6009a05cc0b915bd0716717853703ce3b6417c836d0426068c1af40b5898225d4004802b00ee026c0c6803500661c340d582bd032e068c0b1836d05f62b7c29b8657016a0edc05c89db192502e650182fd1b6237dc6e88abf127e2ecc05c40b58a3e0f5c25386d51a1e175405a8012831b10dc4ba409b80ee1c4403b8715098225d4004809b0056071430783e1031a07441cc803101b61a2417c81630bfd07460af8161048a17fa0c6c4c112ea002401581c50c1e0f8404d80770e1a1844002818d073200c4344857314560cfc55f893f03a2324c369856909a5063617e84c112ea002401581c50c1e0f8403b870d0136195c6fb8db10c0200146e8815f042617fc717865f07f2078c2b88491157e24fc3778849108226944cf86951aba06320e2c975013600ac0e28249073200c406d868905f2058c2fc424982be05842fc824587f20bca0e2c02b00ee13044ba8009013620ac1f0851f0daa001438681c519260ca413e8c8d0ad212ac1cc8df11542105a0e2c00910560f8400281c51c7a0e640188689080a322419f8abf127e07465d98244838b065c69d868904662ccc1fc81c507c906365d98700817309146ae8dfb1595026e0158975000a00240c6860f09820f8432e802b00ee25d40c684c10c1e184404d8d9703e6002400280db05f20bf465e85f1017205945d383271de9063601580770e1a25d404d81f3098208bc1b2835d01b60be417e818d0cbe07445d38ef11925074655f802b045e048c096833f001200142db85270172147c36a82a703a224fc122c8a711d222fc44686d7094907466d88abf032e2b740b2835702ce1b5c38088550f16229c18282728173048c096833f00560ebc00b81d10a4216e42b680b883a3242c48c88a7117e26b4438418d83e6026c11780db1e79026e69f85d080ef00ac03b860b013625d433f818d006606ac0d1871306d906360e8802b00ee182c4ba867f00121c2c04d833f05c208bc6cb835d01b61304211824907c2063418f8c93064e2e9c21f84ad04a609142fa86a2848b0bf4135814f0bf2197c122431f800a0be40b08ea7004638ac551418d800a0b540b8818c849309ac0a7860b05c217dc4c785fb0cbe058c17c82fd192610fc122cabf1ba21c0442a885310b2216c3f38843100a1cc475c8dc9126e248448988c7112a23c4685868718f61384157837500fe0914124831f0e6e0f2438c442392ea026c6cb80770e1600ac305822f06ba130455f8123025a036c0e88dd100120cfc33b82f902c617ec2fc83bd07c2197c33c892f0e02214c42184230d0a1a1c7488f128d0f1d1448946859ba20824748868511c119e630585f90cbe17ec1de8add1b5e042233bcb0b154616ee0118b0883a325d403b870b0056182c04d833f0cf219dc5cd81f3165e10dc2fc83bd0c6a035c1178d9702fe18ec17c835d05fa130455f8e150dee074434384f908360a9c3a286d70dda22ac423884d0f261cc4350858f0b760ddc4714745926e13ec4904687957e1a1c6e388aa8d43239c35088bc8d0f1a1c49046f7957e385473a86f7126e244c27d86868def1b5c37788ab1d86211c3c9858f11ce1a8663f88a48d0f2afc6e488c7115e23c4270879718fd129654a8700821323a4252892e80ef01dc01589750212130421b84028cfb0b6c4114437886e1a044c841098e1e026c4ba802b0212130403b803500660db40d181ab0c22183c5d98b59145119ce24384831455160e0f382f880ef01dc6d88583127e130418645838056160c307861112ea0024002809b03e613043c780db05f232f42f88165042605f45d38eee8b07026c03b802b045e0d7438b44239166231c76186a0845f0f444df89930bf101de04d802b099225d40048d9709822afc08483f9045e1844307801707c239c42ff835d01b604b4091816305f20bf4197832b00ed08be04d802b12ea04241fc85f9137e0d7406d822e87f308fc344422f8056026c4ba84c10212365c0bf819702c60be4195822e867b1b7c314881b151504266a681e903e61bec3a282f88137130404d870b099200ac3058109006600d433e81ab0f1217dc1ed800b1672068c56f871305fa0ef455f8dd116f2082475c88470fce10ca192c905121223844f688b684132afc6e48937124223c44638ccb09c10426389870b099200ac3058975001219fc20280370cee036c10482f505f605840b185fb07c20c94011810915450c9619e879b031a0b5c17bc099130106361d68aa881371304015809b0e1e063419282f708050ee61eb8d50864b0c94191809a864b0634015809b0e1e160c4a4418d813600ac0c689f106471c3c201418d81361c3c264802b098e063400586570772183c41584050bea1a241198e770472108c179853f06420c9419183f902fa0b640e943b981361c3c0c68657098e132425a83e103c5))) (q (q (ReplayFast.packedGroup 6 0xa4e305806513420a4c28e87111b590a4e45f860b0e22019438582930abe01dc3f6455f85aa0e6400a855d9a561a1a259cad519ed0a4e30587130e220194385892f134213e41498e750a7a3a542ac887911e2372479942938c16268427c82d50e161c4c1cc8015052621c46f984b3119e163c56a89ec896737cc48c89ed14823c32149c86511c623242c7807d13f221543c987e7052a2cd40bf83bd096617f2052c879112a24dc47888c7125a240c490813f1156003403e878480cb164c38587110e26019420d82a705ae264c2ae8879112a23c446384b9014906ce4cf89fe814b1b1409f83471b9224844b2850300fa31b44e387ad0eba21541bd80a50f2606cc149455d80ca264c20d82d70e261c4438585490aba2afc2af8d45167e22ec48a886d13e21c0c2818ad48abf12ec2c9455d8972164a032c7130e22164c38584f90a3a143c28d8a09153e24bc2878abf0a92019425d88e480cb152428e8b1900ca12ec45d40658aba157c28d850f0a3a13e4266826b1232010e1a386d713da163c42a885b0f261f9c39887e310ba219c6b88cb7036a1cec3a9872100ca099c03f8bd100852a7e43c8895126e23c44638dc91242240c6a5813f0562003403e8965159928262c9850f0a36182c25e8b6919aa057c10682151566282254dc00916d1214645d886d11ca27c415884f9153e22ec48a886d11ca2224428800d12ca04fc56643f38f8a0fca2c9c70b016f182c05b8edb0e221c4c4c98a9b0fda3514550871311d2182c76d88710c163b6c58c87110fda36c445f890b068e04fc284859313fe24922c9c85310b2216c42188050e62331c37685c50b960dec2248cdb0b16164c2ca873719a22222550c87911e2231c489892d027e14242c58a7513fd2a6e26080b78e2224bc48c8713153601dc3888b3f0e162a844748d45157e22fc4f6887110b2201442a87e70fb61c443f682d7048a2de400b84e50b8a01e409a80b700a22494502890a95432a6c03b870b1a8a1c443f68713167e264c47489e9813a36bc55f813f0b8a1ff44cf8aa113d222e2550c09d08f92a6e38887130e1624644978df31b62298478189c695330be4179812918552a2e19f82f314c32c9472d4a3d964238a41494a2990a22452502cbc7127d27de38086ff03f227c645d834711c927964358917149a238a4edc8f10a9e23824d6cb251641264e388892e9303185c4d0494d9a8a3c8c37f431d8dae2a4c378844501d20c7204dc9eb068e026c42a49499586396c38048b1914a239c45e8347143522ae03e86cb0a06315244cc08d1bbd206e48589250a8a24ba3fdc4c31e2e09fa3f6caef125a24dc2a289128f873b9447c850b10dd1e3e4538925125e15145a544018802005a199c5a5066517762ee864a8e4f097c32585df0fd503061668a5b00de147467886d50382072414f83830e4e03023bcca5b00de1be43f683b309b91dc630883568ea330940ce83310c2202c46c1474581561e6c50888328e4f3c1c08046f78c02280c29189d2887b0af421e46d38e4e1f0c27284e1153200041e7469789a22bbc2a2892c8d0f12f45ec458d80e20b5c28e8d6301810f261408c9500e20854013418f897601da017c18f0eea1de438e802f0b1a0f2427046858626093c617837483630c4c35e834717ce03c4426878b0f261cc413981b117d916a63c980f089df05fc2f641118b5213bc415410f8222043c14746839ade223233fc07711a919e653b8b8c8cef190c322873a8cc3191c60f465d85fe2c7c3b845eb91a6389444c45e39c563a9a1cfc39f07c1174674688b68b73058c0d345b39212238444f8b0d10d116ae4088a4a88eb1cec39b872108ea01fc3a845a3982a2d8a2d0c5ed051a0f2c61444938112124a125c64104961a5a23ac7430e3201fc23a4591827e219a2b9c197035515c62c88c188adb1b342f145698c220d7a29ec8cd0bd6244a29bc8d51232334c474419b8c26066a269ced7122112b6498890911f22f3c48b44ab927a24bc438888d1bf61fec47444a7826e2cda225ceed0fda357a223c44b088e170a252c5d91479124e16082a089131b2c48c419b833617f21bbc13d06ed10fe09f8870886f0e7c2fb4423925e23ec5c88870880b06746c14403856a21721f2c3131e750ebe7048dfd0cc10e6628d89b680331af400c435f8d06124a1abc19d059633fc563431f9132233446488b10c0e218a177c2bd073e0f4213ecd7f1065094e63288e084931a0c31c424585ae208a104c2d50b990406080814883cf37ec1ba418d92122e14488412f834a17f204dc793143501de04d871300ed02e601880b881b719fc01b407780ee04bc06d81311a2206320f1c6d714c21bfa0c6c077025e16ac09880db01361c3c4b08e150b462792097c077005604bc26384c90982063400584370b65063629e84c1098e00ac2d0818d12e904be04d870f00ee00ac26384c9098214f4005818d0b42100a04dc0770b0a00ac04d860b0e1607144ba867f006e168c2d580db026204bc58182fb1c32101455a82fd02c6197c2fd83bd157e374458e885310863ae4343820883a323c41a388c6838b122424685f6813701dc015809b099225d400484c10a7a063401881311c321a242028b470ae5063601b81ed05f608bc11f860f07c22cc20b9c841133e3a5a06ecdfd0de102e65cb82fa816b08d411c85f88137) (ReplayFast.packedGroup 6 0x319a169c56f00ed041e010810718cd019e19582d70502019c13f8a1900ee01ac22f81610016081c013870d0e1e0b4c3838b3f157e1ee401881f712c610bc319865f08b61bfc35686e113e1116e386892f06560b5c140806b143201dc033845f04fe0584103870f05a61ee401881f712c61e9438585430e1a1c1c59f89250dc2116c49e4851984a33b23dcc0e11de60db417a470785ae0a0403387058986002a22fc32b0f710b4e19582d7050201ac13f8a1900ee019c4bb8207004e0584005870d08be2cfc4288ced010e07dc4b182d3085e18cc32f89a705ea0cfc356c7070d5a1c124d3cc69092603824bbc32b193a0be41b280e090a31c34497870b127a0b5c1958a1900ee1c34140806708be2cfc42889250dc2116a428c70d06560b5c50c807710351fee55e8a671235117e16b87fb19f5116e42c880510a61ed419582d7050201ac13f870f0e1a14b406182f91de60bd46768161040e07dc169802708be116c4bb85c3093a23ec291885092ef0b5c27c885116f23b6c0e081c919f62326783836c90a300446734835865609fc140883519da01c43dccd77193901a619582d51af6397414083c900d201c432987b901c200c409481f7193911fe23f84588b972da41d085fa880304fc28685ca83873b6c28b810119f602340e1840109ed20fe2c58c088e3f198438f46278dca189a108c21104ad20c610281ce904312d4662481792c61bea3dec46d107d1d762a289a68eab1b0c1f7859716ed1d16370859714fd1ca603e8c6d19962efa192c58f064912be28f84ae8e4f165c5e444af8c2a12ba310c02103d6353a2eec2d50085164e36a86170e2d1446288857787b213da0e5cae5045a072a2aec3d9073a343a276c2d10f3626ac0d1804489670bf461d447d867e205a226c58b1491112602182c30b25040616b8a57170e048c080426f988e2cea10fc5770bf503ce42189a30db630ec37684cf040603cc22687370e4a007c3aa87bd1042087c23e806104de11242ee87ea88fb00041d5421f9346133c22686db0f6a0e9c325844900c200f401d87eb0c42087a224c9a3099e11345d187270e3104f609e80e906f911065be8858887f23046f786650b161b8437f43798dae14042c78a7e852732ac23740b78dd6010c16b82d505861c4438980b713261dbc149891911d221c445f83258a0612ca149c04305aa0b0c37584b9016d090e17e81e2815722ac43840659da22b02021c70b127e1c4c474829311aa182c0558edb10e21c2c0218db10c1601943bf884d0e620c0c1a18711083624bc76d8515002a04fc1df8d1906f2090c45f8a0d111902ae3888dc701550a4e055804300ee0fb44c941bb8b1624b2055c04312161c44497871300ca106c3858043127e36c427c81bb13461f6c3ff88470b8a170c54984491c42182c389871100ca106c3858043015624fc36b8db10fb6211c37882030fae1e8c4cf807712323b6c1928925052614ac20f861f11d2316438243258c1613b45cd42939e1e23b20ddc0ab1232182c389806508361c2c021893f0dae13e476d8db1037601dc4748871124a04fc5e385c500a21ffc3948280837736c4076c8e910e220ec71040ab8e1624fc389871100ca106c27c80430e1636c40dd892f013a137c2f086d70d8602ac423884110961f6c3f3899f100a11b451389c704520cfc076832513662b1c3a240ed979a171436184e118a613441f580ed0da60d1c5ef40ab8c161b5c032870b008636c437882fd0e261c4420d84f9037624bc14080510156242c36184df09a2278c4bb87d7077a0cfc4cf89b30eb906ee4c9871311d2182c389871100ca1c2c20d84f9008606ec14984df087e218436b89e8887f182c389871100ca1c2c20d84f9008606ec14984df0a4a36c421f85c5027e21a43618d2310c611f42208d8f033a021c1b28d67006d11f60d18cff053d11063618045106626cc028833f12ed10fe021870b1b6201943fe899f0ffe210c36b86f1138e0bf419f827f158e1e6c4d9815f00890a4e26f8db110f224dc47888c7122604fc36185c510021f6c3f384d11a1613840288079077a0a0c1408d8913ae20c20ddc4df050e11f2021ccdd105a0054305855d00850396272887100fa22fa021c711125e106c28789190e2623a4305826b0e261c44032841b0e163374416850f0976010c59f8d4509f2039421f85c481cb1b0c40087fd0ec21f9c4cf8703067e1e6c4d981a300f220cc1f780511191029e00685c510021d840dd8b51014d010e4978b3f099a13e4428804311c622e44f280a5938227fa021cabf167e35144748b19014a0a4c3f384e1077a1d7442988590f6a2014295852d0b8a170c22080e5027e010c430475d957e2c741abc65f0bed0a4e40088550b8a33dc09f88608147239c45e886f1e1a234a032c29309760194161829306ae20d430589d30a1e20b466e870b0e221c4c6a28b3f0f0a028c67f81a3097a002a051c6c313a613e4161879b1366068c03c883300a2028c3ae899f13c21bfc27489658cbe0ef42fb40a3919225942a48879112a028c478496591ce222c051886e919321b4472888901470aec0514785922e24842a4891486af0194305835685271c2c3888ea884fb131c4ba81a316d10116419804504f9019638880650e16182c4d082930a1e13043f642938e160a4c49f455f898e1324005819716d1)) (q (ReplayFast.packedGroup 6 0x2734033854305ba017c44f88ad114a228c44d88a109f61b0c09289ff18de30e444b8bc3067e2b1a092c85510b21f9c40284e5148e171403c8d171139017e16e80770afa2cfc385854300be081c09288230d6a2424488890511e62e7465246b580ee15f455f8b3f0e1627342a1892f0d6a021437288ef14ae24aa042c915010a1eec47a46e58e461b9446f4723948e1ff44cf8a328d6b2afc46288bb117222d43a88a46824b081c02f80770afa1c2c4e685430d6a24bc67e8abf0c3a2cfc09287cd0dca1c8c5388b9f11891c8e4938a5711811b9647b8a5711690db617c82f302520db235acabf05ba2cfc4708907122222dc482890d05521b9412d89e90e4e026c30c80110a4605fc03c80bf0d6a360a103c05f00ee15f459f870b139a150c0438cfd0e462de4103891113d22432103cabd167e1f34103892b126a24044a18813133633223e6cabd0c3a2cfc48a891711ea1b946dc87bb93822a82103c92f040e249c47e8c010ea3270462f42078d7e2e7c47b8c5f16da215442c826104be1f6c3f38805155631f41c68b5c824b238c47387bb11dd017e03b857d167e1be438589cd0a86017c0438cfd024a1c8c3a8820711c6239c3ddc8df173e23aa3a8c0771e5215f2391c2dd0ea1081e59f82e1157a081c3918915122e23d43708aa113821fea391c72312462e7c47b4723925e0f0c21fc66518dd081e55e8b3f05c224c4493891b11fa30041e187ff0f6a3082092c91113d21dc4486405f85ba01dc2be8b3f0dea1c2c4e680670a86017c4708909120e244445b8905121e1b844ff885310b21ed4402852b148e10644798c911cda208c30c80110249017e03b857d157e2cfc37a870b139a150c170892f00be231445988bb1172230c1e1843f040e184432f86330bee115469e43c38dc213ec64186bf10aa214c42c87db0fce1ed44028aab17460e34296852b18fa232a02fc077124a01dc2a189cd0afa1c2c4978abf013a2cfc02f87e50ffe214c04284fb09ca171403c813515ba27fc72288ee810b27fc471405f84b61afc03b8abf167e27342a187b500be238c15486e101361fac296852b148a00fc08a8085072e056c391405f939a23a417080770a8624bc55f8b3f0dc2268c27d805f17461afc55587b504b61fac296852b0722110c46588010f261f9c1a284e1019e1eec1e187cc9197232c2e180cf08d21f3252bc25b0d96295a4bdc8e3113622cc4bd88649547225c5a588608f1f21c43c788e89543292448f4a7184b61afc5b6892911da29c448e4a9f971e268c3ff8b4b1c8929c612d8a5793fe1b843df47bb8f6a1afc3f5852d0722033c3b487bb0755282645188e512462d2c43649e991e6241c484890516f2300453488248803127420049cd80ee1c3c2be48458b1634c2382c8450e0926c601185bb18c20bd24d3cdd11b7125364a6894492ef1f9c3ed8b79095a1a5c73d48359212241c2698d02906334dc3eac9cd178d1f061618c4b006204b40d4879a8f731aec2858bc7099e0ea402d8055187d1e960f982f88e6b152439a8ada881b17643f5416f82de20c473143b187a60ec4206479f83422ccc2fc43bb806e069c1dd4761838a0f42383c86d0eaa21aa318c0350d0232d22bfc58b121113662c588f8897f0fb4497446b86ba0bca230c5f903561a2222fcb430dfd05c60b8868688b7165c496444b85822e1a1e7c17f0b7903be2c58af7042a03ba195c15f034d08b661c899b07dd08a63638c5c842b1bfc1148702841712742a48ac8840f22e455f8c6e83ef2a944a489b104e5041e17f8aed1215019e03384bf020d070601a836c820f019c024810682f31b0435681f70e05041e0c78067000a1c341958c67004a00842bf844a8143140c538406998f6151468f88cb0a5a14ac2e2846b019e0e4c09f876910ee1f0460083ce80cf1c2c38680670656041c3d2806900ee300c050827f050201cc0238a7905f20bd431781f30c6233b419f800b02f20d940bb84c307421e7c2d6848f03820674248820b124e24345fb82071261082e59f8919041624ac49a8911040f081c61c420b8cca1ab4485892f124a081e42c88051a3d05e603b82070d9a130c1d085f702f1081e42884c302f324641038daf125e05e44838911116e2b5c37086650ea905e645f872910e10286601806900ee041c3d2870b0e1e1c34033832b054e0b5416186cf02f20a147538051008e29e417c8ef305ea18bc0f981a7067e17e400584c30142081e439891b121a2304394893081432cfc6f780a11dc21ab40fbc6e10cca24aa050cdaf10aa1d840504179865608546768179193a0be454c845f001204a40118a7906da18e401a843a80d3081c08387a50e160cac10581f7045a116c03480270cb601c46a0406980ce118422e84bb00d2004c41a86cf082d116e3d2870b0e1e116c25c84bb00d212f441a86cf13a62da46a4445b92c6194c03883b4845b0cac11a816315f6319c038896283ef1c2c387822d00ce0cac36886cd0a3609fc1e4801502c233b432981f7046a074a105c1070f4a1c2c387870d0656327417c812904160a0425d8c8485a721cc4a189310f6623f2105c2f902520b0c64686cf0da22a641b68da1006a3a8425e84b9097617e43ea8c8518e21372103c1070f4a008410584bb08bd041e033832b05a635ac0838aaf040e136414241078bc60584103810700e6) (q (ReplayFast.packedGroup 6 0xf8e4a5824f128a1994707892d1a8a1f5c3ee899f134a1cb44a687010a961a6c4ef859b06921d0c24c8b66827704ec2a889790ebd0a6625c84c1098a130c4a983e309ee024c14c8e568ec7130426284c31362254a0c8ce6b098235144a9814f0972131426188db03222444470890d110a1994624863b0c7a26c44874191898212e44a9814f1a8a236c735801100ba267447788df11ca23ac4408bb50a16276c360800d09a21f5c3ee87e10fb6267c3968763108e1c043308c3b0fee06424cec4c10972254c0a78d4511b639ac00884c5098626742a78d2f125622243328c490c7618f449489b183e6324431a8751199a10ec345823f136213da4cec05d1506211c3ed84d10a1623ea46dce6b002222a444d88ad1146227c44e887b17861b042a7824f08061ee43eb87db133e211c2a587010cc23162201c649062a2f6a083c10705730ae4432840310bd0ae646d82b9056e220246dc89b057621ea3e9c86d10be218c2a7801a853300dc1538299020e346c0f687d2820f00446eb810710be21cc43186c11aad041e46d80111bae09644688e9f108e1e2c453810711a9236e008890d0d8238b2468c54f1a5e228c46886c117d10966470886511be142c12c483d907a3a7246cc8e111ce2e3c43247879dca24ba105c6db04150966470886511361e1c472424184820594106825883df254c0f787229053065c69d47d987be025427b426d849e0adc380885510b61df43a4873113be09b41ba476b91d621cc4938943121a24c447e841f0a8a1f64200472591b63b4c44d441f90e6249c4988d9d1151107620f841c84931b0c4714237846e2ff41cf82488def0f1c4ce88248cf3141453d410784ba041a2bfc57f120d19c61a68bb08c47271c48c45c1967e14da2adcb4b10e5023e047800a8aaf137c50341f983f22492253c011119a241445b8ddb11b10e264528a4d11350b9e501861b028e21c447482bb127a093c260892505ce12e4008890b0a9e0e24253833f068e364445f44a78a9e1b6c43882bb049e1a1445386e505fa326461d438991d223545d78e2106063262173c6eb11d224f41278df712762ecc7478829108634dc12ac4b9121508161c48255040a0bca12ac255053d087e10f85f6837b0d0c41f8b750379076e2e284a70b8504e62348622802336c4386890b154a23a409c88fb153a36c403388d50d4a24bc0ed89390056249440d84bf107e215442c87930fce201417388710a46155c55386191d4a004448c84fb15e62b8c68f455792162a746d88067154a24bc0ed802b103628e409c88fb097e0b9c438892511aa1a9c35288e9107e214c3da852d019a032c42a880f12721a3479086a9038633f437b8919111a179c338867885cf142450441db921624bc09c88fb153a091443885090c1e36c455288e900ce28e434681db0586274c28a8c791b8e206c50441db90e2183c49788bf0e52246428a83d9136e004c23f41399b621c346d8890b15522a740338aa5175e23a451c86a71502246427e802d11aa1a944978dc7093a271c220885510a6215c42c885b0aae156c3f3879d134a201439881b50b9204e463981db06020dcc39c86690b81076e35586a50d4e0b9c1728bd101a21da43b5872103b61c92554ca9d1b62019c5528baf14722a0448c8527187221644028aa9125e206c6004aa98e1a36c2552c70f1b612a066d8870f1b622a04551c70d125d2a0651c890b11d22a746d8806711aa1a9424e850715022a862608924888311046044a81907e162c2a284408f2f01f415987e30f2e29aa51fca3f149529c62c38b9e88ff11fc22c84f70066355252bc609139916462c888de947328e449e4a4791de32a46044a398e1636c2504c6a50d4e23a45d78efe93d3182461b49d180f21d524e6cc37109e2a024c3c6111e81232e03c89a883eb00241d181f488df1aa4352846f147e31ba1f9c3f31001230e35286a90679230636a86150e2d070e1668b8719f627440e1448b800a275c644848b0d11204e28f87168e3f1ec4423824d198e1c7a3fdc07d09fe08b23fcc5610f9b153c49241c1806607023ddc98714951e3e69688e88ea318d424386368e4f1a0458346e58dca00d40f882f3047e1c8e26184c10e0b18d431c845708751b9638286e504fd1c1637c82c306da07cc4a946f996220c8416886e599da0a0417c84b9008d1afe3fc89ea8d6b0d8c61844e7858631e21f6c033006a0daa1f5cb7b16dd0f0e29180110c32377c56e80071a2600cc1f384588413010c12286191b12363c0ce8cb3025a05d41b58c51047e08242fe420780f226620bcc8010ffe1f6c4218a051a0e30ea02fc92f00ee15f403389cd1216017c1f6878e80bf242c02f80770afa1c2c4e6854305ba3a9428b8c25097e01dc49286e1024a24e436081791b723b8419f8b1b0e09049649e8859100a01a652488fa80bf01dc2be86f90e1627340338543167e017c6d7820700d22384484890716b621a409f812480d32cfc504892f00d2238c5a5886a80d31b8435f82e10d86139c42a885310b21f6c3f387b5100a28e45d18aab09c221dc432838d088e01a41f583c313de2db2273c6c318de30e419f84e7050e0d1c4bd44e78d6a22cc2738bb48d6b2d2c551887705962b1c3328872840f36bc42f88a51146226c450813f0d8604962e287ff0ffa1ed44cf8c2080bf01dc2be8b3f0e16) (ReplayFast.packedGroup 6 0x422136c93d11aa23ec7068a0311d224bc5d98227939a223210bc2cb18490426387870b097600ac0848077044e1c3410b8a790df603f42a084f30982131c2d7800b1d8a2ab455a8abf1052378a10bc4bb00ee089c386802b02121304136887f042e131c6f1800b157e2ad46f4836a84db1c2c25d802b0c2201dc260821712ea15cc0cb86891a7509661208972844f1c3425d8077098236bc273892f1232163c29b4217806216bc51841098e1612ec0158077042e1bec38782270396008c216833900e6002c084824185aa253a084c70b097600ac11381cb085210b4005882b077a085c38686fb00ee1c3c19c84c11b5e14fc29d802309ce0d9c17b8037016a0684120865f0211089e10b86cf0e1612ec01586110c1e1bec17e870d0e1e01dc0dd81f71dda0cdc216842900e6002c14184c102be31e41f085ff157e197c4a4885b0e6212aa10bc70b097600ac22b81cb0cb6085c38686cf1c9a1c3c0fbc4bb00ee26f20e5c1cb086e10f20e7c3dd0bed072e24386891e2200c4177409b8d8a026a0ddc6df127506462e48a690fc505be387868d00ae050c25c84c1121623a42db881b127a22fc2db88fb124a12fc71889fe80af306c02c805702de3c6449e416f80ae05bc3858f2c82df05bc02b84b9098224bc38888ad125623bc488894b0322224a0b7c0570286231438888bc828701644a982cd02de27f400b405780ae01640a181bb002e05bc45e887d0e1a22cc1278897056a130445d84b9116e016428b88c70db6153c34284b9116e130445d88c70a9e22cc44b83130d1a2fac2f0801114c22f6c640863b1c6616143b141bb92a60b744fe88be82872a8c0a141938d9219942c0414380ae13044a984b90022053c6a288a71216096c36488e90cca0d1c380885510a61e2c3a488430bb20ba449f405780b2015c4c3893880af24bc386892f1836015c453411d868e1b14420884d133e1cc44f584790e020dec60a859b0cd2050a02bc88d00b2005c0b788bf00b2005c0b78711032623a42608d4500b2027425c893f068e093c36282ab04b6004426f8313152a309c23c87010f621e2c3c98275023a089c02b890a832712e4260892b11de24444a588c50323153c0b5416f8a2e12e426282cd113105ae12d82b50d8a06c202cc059125e12e448584c1124a041c45380590a8a162c06b89a30ffe108c49e416595de1f54541410780b212e44a9814f09821c2c6a287ed0e26041c0b288e710de24244918937150601743e187d482cb053c38581070fda3514772816511c221a42bf891310762a0a0b2c14f0e16041c3f6816511e221e40dd8b4a82cb1c2c0a781070fda035c3ed88471d21041e3f68d450022226c42f88a3114a227c44e88af0a12162c1c488010ffe1f6c42187b9062a1bc206bcb8f10e102566e786fe80b31c5428984b909821314261805909e213cc2d385a502ca1c4438687610daa025406b8106812b0b2c04a416580b216942d3803709e6254c0b286110c2e064c516816e82cb1c4402c84f302d5035e16f8d971d11016602c816501ae1c4430d40d782ca016406b861702df1c3404ac8bf0e4a21c445384b9121613046a28def002202520b2c0d700b237bc28984b900221304388870d0daa3514153890b114e21c445f809582ca23a41a380951bde254c7a5870103e6197c39181c10cb105964858871114e017445f8d451bde00445308259012a05946fe88d11e7505966ba8944812b23ec285805d10aa1cac3ed8dfd140a24b202cc0d70a2612e426084c512a6059404a87110e1a1b5415382df032e34ec32f816f07f21a2405a879f02ce0644179805882df254c06b8513012a1b5416f81971a76197c25c801502de0a9c3868711098a0594260856904ae073c0b3816103220db402cca8b04b23514008805910f222bc46e88c712be0bfc362872a832316ec2588edc80b334840e587d300b2153c0c84059914622ec36280588397004445b889f0d8a0c4c0fb419180223a7c420899f1ccd025628980d70c161844386809509ea05ae173888c812b184425c860b098a0594260895309ee02543c08031025a05ac2ff81630e462ecc0e5416b8572249432f86891c32298412c893f0dc20ae4008890b114e153c189893d0ac21a14362887c82cb00cc3ec40d78982254c0b281a30ee205ac30580d70322365c1ef87271456197c38681cb9a8a37dc44688a7127e18044748c491279035e06b89528323254c0d183ed0d9e0a8c27a8093131628aa0b5c1650ee20ae44a981a309721304388870d13ae17e46a284f50cbe2ad419f8d9904b224fc0b5887710d221b442f885d0a9e1a120b5c2b9067e096449f8d450022242c453831300ba1fe435880190cea153c46a89bb125622243d78c0a82cb144c00a84b90982254c388870d02d60b2c0ca81cb02ca059c49f88a7121621c402e88e911f637f415b850b04e21e343978bc7124905ae2608d4509720044735810702d6219443b885f10e621e442e83130cca093c565863b0c7a1d8c43a416b898212e408382b91cd60a1c0c8894b11e222bc4898903112a0174136830f02d6277c3bd827084db130414382b90972041c0c8892d1226240c28588af00ba004473588f1112a003409d83e309a215344a2894b0cca383c6a287370e7e207c14c826d0e02175c42b864d134a02a214cc8f1067e0d241a58b610531)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x106c58a4159813a2c543468dbb07ee056445f83170e261c4430b82dd11d224bc37b8011121600ac6d68925087227fc45388531db62d7c079415987ee056458a86eb059a1bdc008890b005624942a78561079e37f44c086b28ac31c4c58a43cf9b9e078c2b081f9067e2e1a18bc88d07ee24e445f831703120b6c16b88a711d222fc2b183ce8713153c0794159927236ec49d86430c8a1b6427c85210a2e1474291892f1b5a2464008890b005623ec2c786c7078e249435f868913c61f943f4803d13461ed44088c530a560e2430f81590bd90c5e58a87131b9e24e444686eb117e062436486f7121600ac492854f1b761a14008893b11d2158c6fa8c570ac2180442a8853062e3d3c3c9880f0cee168448c46f7962a337449c8dbb0aba0eb4388860111f6373c49782931af11b7e015844900ee01cc6f346b9897636b21eec3dd07be024c06d8e028b3f24ec32287388237167c08d468996f2004435c874b0d7d1a1634286888d7f2cfc7824689927e1a241538df7111a23a415782b5117e229c02186b3875a005c4f988fb127236ec6fb87111b9e24bc080869785262462344c88d10e20aec47486858e2637da093c685024e0012342c04b024e001a2cdc59b06961c0a33ac313187519c616688228cc301740b2447f8c1e29621c3c51507b21c5423f801305b2309219dc24502410526161882d0222147403783f914b6005c05e82130b1a298c0448027070e0524386833a8cbb0b0c14f8999025a34e232dc2c303460a7c4cc864d825a025a2fec71f12ad023628b808c8bd7151453845118cca181428844e98d8e2b4c42a87e7101e13a44fa87aa8bc715242c38a6f16dd16ae16585928b4f31b44f685030b1e2b522aec51d0da9153625d802a8a230ad412d8347031215342b587950d6616aa209c515136e004c30783d9082612e42ae408b8b4e022c28845d98346023a2ebc34b156d16f633483490e0116562ca8cb081e7268c0798bc68b5f068c34344758d9611d22d0c6c90b4116a612e865c894f36ac25341b1855606c207ac6c901e9023617b808c879f0aa41e7431f8d8a0c7a21cc6bd087104ee02d813a8b4b00444bb420983fa08222c2c4cd0d2d115e26f845684e71af413941918a0606422c0c6c70ded15ce6f78e648ae337bc71f43af8dd60eba2b5c6c50b7915a615a86848abf0a1c4d644a58d8e12921f2c6bd07c906b636281ac887f1b0421f455184c619c22a6c6c912f915063618af284fb130413e453d8d76198227ac6cb0ae102e606c80b889e71b0c63744498bba11220f4c4bb18f1038635e8af081ab07a44ba400b81aa002a027c04f00150126024800a809b01340054007800e0382002c00501c1025e002809689e30fb41b5823f03dd139e43b886510ba2dc443144c991422454435805d10611316282874482071bfc7288b2a81f3040c07c87a4885b219c437842d172512c620f890c8933048c0854479944628dc46f4099809a026222bcdab1ec23a04272882500fa219a225cb1910ca220415988b2888300444898907119a21a44708d87121110f64a188d7124e223c43988eb126210de12781bc885b21bc2c5886c885323744638921112a1e5c43c435f86be024601b86810f11023604682cd002e02440808dde884716340134121802e12e409043f980de389a1f1c54910890f3e2d48c7e871314b429580e7071e259a1c0c2cd0a4602342258d970666230219cc6e10d7d0cde19b828084e7273c139431f8c1e0f644e285fb0cbe0f3a17bc2cd011a27ec4a94131826208ba177c3d913ae254a174c06f17590b9e2878980857337dc6dd8e4711f60a4c5328942853324f41bc893884db0e6447d4259941a0e046c74227931a17f20bdc611059605ea112c72510c2225c15b88b2841b22f42c788b883ef382406e41cb897601ca088c51d05ba3092039c02b00e60b74411802b09820ae2039c1110e2601ca0bdc73d141a08340bd407380e6044403b87111379044626484c7005604246fb80730c2201dc0dd800b0ae6065c4c785f90d1208cc1fc8031039604441ec8097156a07dc11282d90b99089669088e90a7a3c7c71185ea822300ac3088573032e17e4344823300e601dc08841cb898200ac308800b032e17e432f80770022025c38a8ab514c22afc380885510a61e4c4218e3b044a0c7c4674111802a074c16c89bc80e700ac30885dd191e0b54264826d00e60714088882b0a4a0ffc1e98d2b001501ce264807305ce15046c2825880e700ac2ee86110396089c011807305310b9e264804704b10a66120800a84db00ac64786110a3e144c2af4227885a072a0fbcabf1bee07dc6e180111b921bbc420899f044e163c5de8f2711a5089e00888b9123a233c73a8663141d07de0088e791645042625d810912e207dc19a826c83ef1c3c084856b03ee1c3c113426d898e132470f85e2844f04242b582990a861c2c25d807709822d6449e8b7911d224bc47d88d51b8e127422041098e1a12ec0848299044e1304166870b005601dc26384c90016068c151829f011209b438783ec84db0f841fc8e70844f12ec03b8109044e1c3c385802b130e0a6413642278976042414c802b044e0ae6308855e844f1c3c08482990e1612ec03b88d514062afc49e88e9125e2ecc11388fa853312ec0158077048a208c67e82cd09822afc6f141098992) (ReplayFast.packedGroup 6 0x24f42898dfb127e22fc59d826f0f620c5c3c9826317da29ac0bf80790e4e02fc2e7814509ee17bc0f742938b6e015a128c23f1c6908c64198c7500922fcc5fa42298a9e1dfa113cf1510be0acc44b419b8a9e1ee20acce3d0d21007670488d5003a2d64792413b8c222722097cbfb0d0e32440f986731b2e00dc6d18ab4823328dc083c84f09e504062a487350c4a347206dcdbb1272373c47d8697125d01ce039812f10e101ce06d890b00e62c54388892f0a0635e206dc073162a14244c940a78b162a82039c073121612e42b088e9162a1c44497813f01b624640cd80a7092236d449d40a7962a029c47d807312161c44497856111d2246419288bf03fa185428d89d301b61b04453809d0026066c0dd8415077a161a039cb150e22029c47d81010a2a15844748073099a00ac492854f162a18540dd892f0cc2162c09f88a70b8a274c3fe899f0ae104062b088e901b61b0403984cd005624942a781bb1b762c5448c85970e2224bc330813f0e52229c2e288bf0ffe0b0c29c40b985822862053c3e9162a056448c812f020e036c05388bf0d92089c4928159123206ec2b088e900e636ec08084f90a1e144c48580b9125e2bbc16a853910a627fa080cb15130201cc1f489f3014e15846fa40b9825e21c4446800d014e22fc2b088e90562036c3648227124a06ec0398dbb01720044485854f0a1604ec49d86450cee1cdc08083a7023234cc4064119844e2494485854f01b6029c45f86c903760044097887101722234006856111d20ac4285813b00e636ec49d8645079e1fcc1f489f30bd2292c33683c50c3e167c29581190a5d040628586c90dfa133c13282670fba1c643e383c0814f029c3758227124a056448c81bb0ac223a427c850f0a2e144c4858871125e2bbc09f8661114e0b0c0bc858b0b89029e0ac891907d2050c3758227124a056448c83e90ac223a40398b1505862604388888d0d0a005c4f9892f0202162c2a48871027e1434053422782b207de26089188367373c38041598ac2036c0398dbb078e056445f81b3124a158c0fb8855101e17a40e5888c83ef036c36381bb03361c0a0d9c1b304a224ba0d9c159117e036c1e381bb0ac223a4280858f04521f9c42a89ea82b32c544c980db127606cc1658159078e163c27441b387d201cc4f980db00e636ec58a87111b9e0a4c497419b962a1c446d94159962a14044c9412f80e6056206dc93900e72c5406d8711125e1c4c4748073117e04bc43883251af104be06d8b150e2201cc389856311d222fc362860b037604442ae888d05ae229c54a876f0e05036e3758b150e2224bc38988e900e622fc362890b08921b7c748892503662102039c56100e502e6321893a80e72c54305812f0bee2c542d088a70c1623a403989190d861b5c05c83e9077a1c444978db30a020ff406d407380e6066c0498d90833701cc0cd8b150eb20a9430583dc80e7066c1ef81f7006e0d9403941f786c601ce58a8993162a168446a8073114d066e0978a2b12a504be58a812f123202e41f482f70b42041a097c251162a168430586eb0dae197c05c83e9125e289c42988430e2607dc2a480db84fa249205ccb15017223ec25483d7033618342d087110e2619c4453892f11d221c40098ef7082a146c48540b991f6036c118891903362c5430686eb01720f4c2fb83d10cbe1b0c2d08711125e36cc7058a2711aa214c42c83651086201415082cd059221c44748e910a0604fc48585c90a3612441d840b9962a23ec306829b0172263409780368173066c1138013052e229c05c8b15095e2354039892e81732c5430689d706ca02e214bc5a11629089e58a860d13ae066c1138efd058220ca113cb1501b6089c118891903361bac12886c31bcd089e1138d970541089e30689d7044e0a940d280b9006d089e14b8365044d0a6e47d8671077a23ec4388251046224644978503162a06ec2d088a705361c4c47486c31b66161e1fe84e3897624921fec5491dbe138214dc07311aa140c4858077146a24943eb89e10a8109463888b1481b708c458a860d04a20ef41eb83d30ac223a406d88710b42229c38881bb00f22464497850300e623540c789250b0e152476f84e281b7022406d8ee684a301e411889190dd6066c58a860d04a2022443880130bee17ec32f829b0dae1b0c257892f0a061d54492882d0dbd094658a898d165908c658a860d05dd066e31d8b15059606746b3860d158e0cc40968037131a08c4128819b07fa1a8a039cb1508361bac0398685111a0c2412e86bd0b6e0b846f085ed124a15243bb8273108e210410081690f161e8c49d86430bbe242c2d48421097e14aa2f6c07304ba09ac2db86eb1c161b0c3628919117e177c2db890b001e1f7c17b88708bbf1bac039826b0b6e382c3618d7880e71a2448c856111d2177c49284b900e5177e2f685df056e21c2344c5b71b661b0c34485490d722492359c1cb12491a2658a86bd1a46106a2efc5df11f617b4438850d182e09522f6cf191629177e2a4830904ba0b846f08515003212e4485805d17ba21c22d0c2c3008510e652089f8879f1f6c3a482650f710c5e45f8b1502b224ec32186450dee010c008890b114e0c1418b84f90a42145c4978dad1232163c1e7841b8e2623a21e7c6cb0db20aa45418c83108e1e4c3f38ba90e920d142ef8474862f)) (q (ReplayFast.packedGroup 6 0x74e1c281d303aa065c6b042ad821a037213cc9f700ee2522136c26d114d05c60b88cf08453005c38781dc844f0ad41be416d88aa18da0a9cd930bfd04c64a983a107c2120c4038630821b1f344854053838a04c2014c02900a50386135822710fa0ab442e405390861af4184805305c224bc068c77709c5014e4218029121630cc49740298e2a23a4014868d10862f9c3ce834313b203ac589844f0d7a09745f7873f103e192c30e80728053210c5f3879d068627640758b13089e32e435e825d17de26ec36e830904f200ec39f873b0e6e1dcc3c187530eca014c54b82b700c608a40688029021a1fac5508b5880a7054c0b68be701d60d0c49e80e116e2014c3d680290cd2267c0688529142909e635e827504f20ad40a98ba0860f12542c485c283a31b9c74d82a0834300241fe40998462026438b41398a4612ba04cc93d0272091420980130462183c269851f060e197c5d985f903a201dc4ba8367013206846228091142614fc29d84170ba604ca0e8c3070cce19a432f8139048a104c118860f09a62afc29c890b11d20d8443c81d1118e24843fd892c86c3242c00889190646112c2eb83610b2e3a5a1b0c9f1117621b451484ff143a17f2183c139048a104c118860f09a62afc29c830713ee242c191c8550fce07e443888bf187a2462183c30708962afc29c807711aa29844a4885b0e6223a418181e6860f2afc29c891311e221e40e888c712421c0403e84ff10aa1d543c9892d1e1a19fa09cc5b7046214e41f4802b11d2242c183893d18220fdc37f885310ae210c3da89a5127e0044663853d124a24e44468dfb0a9e1814201869b027214aa183c93d005607e449f8939121608c4474802b0a721b043328925111a153c3028307117e0d1c15781890e02064c42a86b7101e3a12183c8e900223a8c46a802b0586254c1c08ce50f360cfc3fc895b05fa1b946fb42e999ca13c43cd42318e2a08c4300860f00561c3c29c890b0fda12fc49f893d00560dbc1358011124a24e444686c10cca078c37f82fd10aa214c42b8e430fb6203c42187b5134a01440c1853d0a5a14ac18384d5063a0e3c06342318e1e14e41688a510646004436a84f90a4608c4015890b10e20ba41b0879b095226ca174cb3f123224bc55e88bf0fc61f943f389a310aa16142b98b1b05d108c616886d50a462944191870f046221543ed87e70772197c34083fb1b8e21543f38abf05a21b5427c83f512ea33942fd83bd08650fee5dc84ec87eb1fb40088abf07ea014472182fd0642078c21443f58fda21543ed801109a2242a1dcc2d10daa148c27c8a510e1e00442fb85f9077a0fd41fd8ce5077238744ba8abf00a22cfc3f684e109a22412118c2d10daa148c387853914a213a432f85f919ca08c2274c52f09d114e66a280771be514be59f807711aa111c4af820c89d31bfc3568abf067e13b226cc87711de2314786891e89a7204c4e944af955613ec1d285c31e8613821c6c859100a21543f387db155613ec63e838d174627bc3df44a999ca01121b0c2d106c212a469c846889530b441518c4b02be0dfc5124469812e2baa232cc3b03fe2f1a1f9c4bd0d0e07cc1fe875107e5111e161865b046110ee0948004880b1a1c0f9896b0f490ff631a8637090e10ea1f9c5bb07b90fc6599868a820f041c34d423b85e62a641b6823b0bf10f766cb82f2846700d401885b4827704ec506823308090ee61648d5107720f4c5dc86e7053e0a842ec80368203096c08043d18c7a2b621e7c2cd0ab90b6e16d855c878b301c41f43c18fae27841f743b18b1e1b0c4cb85c50d1e09ec4238cde861714143cb42e980a238720eec2d70a3a1634174401f9e462512000c9250a2e21c449e84f90a1e145428b8513062e155c00083c10dd6351424e80110b16340c40087ff0fb61f1442187b50de21bb453982030c8e0bf4296852b01d20e3c185849d1b3a2f1c0288ecf10f6007c00686090fa20fc4238842480031bac2be8d450022240426c88f310ce00040ee88010ffe1f6c4218d9d178e1bc444e81ff80a20b02000c8f312022a4400041dd8b8a04fc46f85c309220e941e287db1b3a2f1c44e80511d9e0bf419081ff18762354420899f0f4614ac20c84650c760ec43318a330d5e07721e2c7f3108e29cc1d840018dd6351400883c1120213644798867099e1f5c4d187db133e1e8c3ff8847157614b429585c30b2a1bc4376853d08d21a3c10187370d5a1d943e48b65084a000406743c180220f0443484d31222221441a860907e50f0626789a30ffe10b42c58b9112790ec62c5852b1a062e44223838f08d20eac4ca84248633127468143178a26143c6d642c185fa3b3a15cc41d0a5e14ac067859916910a6e50182b8852b01f41de8ca305290a4e2a4831883df1c34704411d89721c3449f829b05ee0a4c76d86110a261c340f780771a8a1c5449e807700220b5c04e85b711d237ec44688bf12162494157854f023a1bb461d863b062e0bf45fd827f10a20db214dc1ef00ee0a4c0088edb05ae1c5430d890b053637bc45f88e9068e051c49c8f210ff20bf414bcd7b12a507be46a81ef05260b5c76d861b053637bc485802b0e2a24f44748297028d0a6e4fe8952852f0d0c008830318221fe20f7c2931db60b5c38a88e905ee184400b801103de22fc157888c83df0bdc30888d50e1a) (ReplayFast.packedGroup 6 0x4435286a70c1e18443058497026e24f40b6806f02420fe476781490b5e33b41c1829f067e365c2278bb31bee1c0442b888d148623a20b6c0110972004427a816d0e2a0c220b6c01109ea0c2400884f50616063c190874d050233b417c816d19090c2e48c88d510e2223445f88fb1b8e0c2a09bc0a30c1e184400b80110e1a1c3c0ee84d9026e13d632d8686826f005c008870f03ba04da26cc4b90021125e36780a38146125c26c86d513a6323c16882d709ea004425c84e7127d13d64e984f48613004425c891909761aac273890310f2231c184867911e1139e4388511111904de09b891889b3125c008851b0a1e136434385cb09ae057c14144d985860b44252c0110a1e246428e8519026d125e0518e0888b724dc35e88a4889f1a0431c4427897206460c8891884b309dc438418590d6238c3d988f483031c3c37584a91bf6223400883cf00262464386892f10e2140c474870b005a106435286a709762cfc49281bd11aa0e7c08386ff0922127442a88fb0fce2b82051c0110e1a1c2c35286a70d0e12e405183cf0e1e196c3b881a313ae24642fc81ab077a197c3b786ff10aa216c3f3873109c213ac03c8ab5067e365c497850309ce217a051c70f002212e4051851b0b9605fc1e3851d09761c3435586a708962cfc45f8a4511d1028e00884b909761c34385802d0d4a1b543b7870f054e09640c0806705ae23545308b451af2215442d87930e62028c26c81851bda22ca0c2c551147a2194436885d02fe06145e9824f0bf20c0432f85a3020d02ae49280ab117d060612c86d5054e1c3c008870d097212ec25e870b0bc21aac48c82df127a249445f88e9111a229c6fd892f095e06040bf83e916d1096600884b90d0e129412c891885730ae444d430f818e14b215cc89702f7113c450404390de245c45e807d116100b601686eb0c02106400880430e161c34254892f114e04ec501888d1402146c30286d50e1e0a9c4748dfb02f6027441b8d7903030d1c37584a90832004435586a50d4e163c4f6809b148a2154429885b00fe02040c081850fce1ed43988b4f18160c741bd837509c2235409a82fd061e16fc25d8925057214b449d80c31cda2abc22d881682f71c2c008870f11d21bac25488a70e1a24bc3528871097612e44928b3f12320f1428188d5073e13cc42c885b100a1cc4349413b8022180438686eb095212e448c825911f6180c49c8111094a21c400a817b027622fa12cc0110e1a146c7438cfd032322fc438813b8e1e09da021c02d002212e4300870f0e1a246402186d513a60b5c09bc87104ee22fa021c70f11d20044386892f0dd612a403388d50d4a13e428d851d11f621c424e813f0b1e20bc604402d8c02004449f8e09027622fc02182d5073226844d7855d11f613e428c891910e200b43898276805b24bc353893d093a163c01687e303221f9c09b880110aa125c6818ca5192e109c3e58956808704ec704888d00860b4416b887104b224f450186051272104c288c919127a23a445f86ab0d4e25fc3c987b110aa33cc74b88d5031e07e212cce0900860b5c43882d1027622fc12c801089eb22fc00882d105ae21c412cc71104ee35e2021c60100221b5428d89f30086280a09dce090c02004416189d3135e146c48c813b13e61684501413b802218044e9851b11f60f3c00a88710a3213e416184f1127a180c49c8259027513c649780110bba1c4c49c88e9027e178c27144e98d0e12e40d185ca878f12943434369878e0da2269c8f50c12247a257c9ff14822fb2252c1971535116e036810a873f004432f8bb313221a1a192c65f0c6a2eca149c0730dd90a2640284ae84ef116c47440f580fa0c9428180f518a906d633289c31721018e266851b0a3a219c43785490d7a140403187e50fce210c40088550de20a4c077406384b61af42a4850109a606d42ce8c5509ea018c42988591086201457c829317162eaa031c07f0d7a096c4e38215073e0a243a3878b0ea61c840aa87a104ee0c6c031439f90020e7a1bec37d178a096c35e84a509a6176c3df8721157208543a344d3994e1fac3a483550fca1ffc42988ab073d03d63f380f4895b0e4c2388b7e86ef2cfc77088550f261f9c3ed8085078601e442c8805127a0ddc5bc8e7b095a134c2a28c010f7e2272269c927104a23da1bbc93d06ee12121e1c4e5116213ec47083470ba1021659f8917122a246c48288e3123e22846ce8545068e286c288886b010a01e4443837785ba0f0a18ec31106ed03d63f9884710aa14b42958ac5063903c615480f10f2603d2254c93d0e1624fa24ac34700fa181c11688a2890b24e4474888d0a22229a086c10d0361120e03e887088ff10fc49e445b8b4e24ba22ac92f11d224642d38870889f169c42f443385662232214cb811282180c47f44178cbe090a0b5c8a1110e238c490816b117106c645388bf060a23a444681b1127d05b6190846a82c305840b681a087f7324422a81a087eb0a8c326829e878318e4242870487731b8c2b9435f8c260d7a1cfc21515761ef21c3c61307b225421c2c60f0cfa11fc1c3426584ca34d21c0c2c3088e0114625423f920a151448b423787da0dac11f8236857f06746c782bf19fd0db6018803307ba0db21becba300fe0f021b0c02910a50c2622d8920841b17dc784839f107107564af820d0dfd))) (q (q (ReplayFast.packedGroup 6 0x2de43a289168803162c53a8ac48563100415884cd00220d046c384a8880323ec2a280a50801106e6fd869a870b0e1438b440f80ee0f1404c801c836b21540da885887cf166c10a8956878b1dc401543b3887229aa1c1c51b161d0de60e0870486db148c6614235846a16e21b4c0290fc90c7620484dc861303f4093417b8dd605ec22d42b3803e230a144c431188903ee23c8a231105038e2bc8aaf0ade25b40718582800f0a0413f8ced05f20db402380fb000a001c77e428580ce04bc3438655034608c60f98cd883ff07fc37841b58fb61f9c14441918e26272c118801c82db0b742ae4105933e27b2036c7e7094100b63c98550803f05b400f88bf00da24e40828191005a004447d81b509723c8448c846f09c506d64388e0912720044388892f0a1a35e435486a70b1e19ac23e8580820b004428d801f02da01b401684191c1224e445f839913a6223430a893d09b2246434384bb124a04144cc89b302be058c512830906fe04dc4744105802201b40c8841902da007c70488bf0732136425e86870a36274c30a893d00260b0c49c802d0d4a025c019812d07ce0a7c0bf815f02c6284418484db081e12440da863708ba04120dac93b1766202c6ee41939c0a1f0469c401f82da38240c9801f032201b40088939111a0e6443888fb097223a41588919068e0da20c9c193003e06440368011111a0e640da816d127d06d649c893d0e2a24bc47d81b506f224620dac8fb0e2a21c4260892f0d4a1a9c25f89b90369064e389819103260a120bdc6bd02f6226a142c91904b31c4412c4193803e05b4008850f1c122604446401f8326106c0c98191035e05b4036802d0d561aa4352828510f223c44a282b303120c74490807d05221e54408801f14950c7614386ab0d4e007c2b58e090df23952142c19311d206bc0c8816d00da1aac35382851272062470488711e420acc2b5834d0df22352142c06d127200b438a86a9125e24647908a3f1ad1064e0c98191050e2c5c036802d1272062435586a91b9e1eec5f64193832606441438b17035e05b4036802d0832004435586a91c1224e418e87910f2a1e744088a4b0cbe18cc328864f160201c41a38e090706235435586a7050a0bf417281d70c710a161428ced0c710e0e4c88c9318cd0c760c48bec83270644036893d12720a1c35586a7162e06240c9422983e61a1a0dec303103906460b6806d005a05860088e0900de064470482d70022058449e87110e260eb400b81dc82c3004470482d70aba147403784bb0d1a186c50c82831066084c0af818109ba3c742ba81610d1a382438b838306423aba0c0c2d70aba0ecc204842282db1c34497870b02da24f4387806d040e23a4114888d049e00b435486a50302229c49c8f21056a06f442a885710b6203c4d287310bce1a6c51b8187195e168a114c06d02da004428e86a709722f7448c88fb0e1a24bc0c0866b1271081e008839f0e1a01bc114819184821a1a0b6c6eb09521c340b6892f0303004438788e9067e1c2c036802d0d521a943538347117e12ec492858b12723c8437f8855101e179c0bf829f0d9e1b4416584b9030105b6386892f0d4a0644036870f063a199401686a90d4e1c0442a880f0bce05fc3f384d902da0f1447288e310ca140c4558755040e22ca1e2c87100221c340c8806d0d4a1a9c387831d0cca1c0442a802d0d52203c26c8b3f0bce05fc42c88050fce0f141cc84270cd6140c20e88f711961d52213c8f5030b14340c2441d8a06115a1e2c6a50d4e1994380885b0e6235f4446431d80ce2354008870d0d4a23ac498831d107e05b4493431d90e624c4385885910b620143988d7d111e12e41cc891b1b8a140c16941918e1a01b40c88938837b1a943538700832324bc00886a7037a12e448c81910cd607f447d41bd8cca1a94353870110ae2694387802d037a39ca185ce6106d506f622281bd0e1e1874385802d0d521a9435388a711d221c415b870d1e4224bc380885510b6203c39885e5063a32bc25641ef873e08a20dec70d09b204243858bb300da00b400886a90d4a1a9c59f830b0e1e3afc42a880f03de019c1cc839f087a179c49e88d50d4a0f1449488ed10ea224412781bd12650f160bf8df50586381c3cd865d025a11a21cfc51b0ef107be353870b00da3afc42d873110ae269442a87e70e1e004428d810917661bac01684a91276249448c892f078a02745ee888d0496229c242893911d237d45428dfb106e061c1cf82b502fe07bc2d143c5925e0424492893b0dd61c2c2548bb300da00b400880ab03fa223412588a7127223a454288710956061c6be831106961072185c109167e1c2c036802d0d4e375475f41ef867e0a7a09bc6650231041e0c484ae81471aa45b9406d81461b3409b80a30c1e23ec6b6860b09521844446830b11d2093c704802d0832004424b81ef125e109c1e282f7123212740b68925020e197c5d986330dea194c4b1806d07690e7e127802d08321a94083839f11aa2ebc5b88b75107d0f164468d6d0952004435284bb114e24942c588fb10e2127428683c5027e23542e4839f100626944f444279c1207bc6b684a9111a093c00b8011117e396421381ef125e004422789ff09c5113e1a3885510b61e4c3988d5913ba0dea185c1370e1e3822184c63b0c6e37da0b6c4bb002104de051802d0832) (ReplayFast.packedGroup 6 0x1564053809901de03a449e40ef899a00ac6e38047125e1bac29c85590d76215442985a5108607fa074cabd1b821bfc19f8665136623f448d807917962922053c001157a371c49785590d76246427d80d719fa21c4111892f014e246206bc10d014f35a449c4001808e24bc37584cd0a72156406b82c3014e00ac492858b00023c6c47d89390d821d6c49e400180561bac04c80011d15029e02380d7058624bc37584cd0ab21dc417b84230f0e029c2608925021a05e438b85c309da0cfc1bf86ad1d9e24f434780511061029e053892e81af03bc42387db01d2229c02382f7125e156406b40e981de21044cf88470fb603a4023892f0dd6133429c86bb0056249449e858b024a107c3608a66824b1bac38b8c4f1d9503d61fb821c81df03a4023892f0dd6133429c85590d761bc407a80ef0e2e313c75d40f5808e1bac211814281df24bc2ac86bb0dd6133429c86f105fa011c01589250b16229c4388e1b1506367447487d71b2a1e8c52940e9808e0b2c78d8142814b249449e842d0b163674524889c813b00ec07380ce808f011c07a8925014a37bc45f892f0b161bac26685390ab21aec077885310b2210c3da880515260a4c378852b0a5a111430e80e904060272077c92f0b161bac26685390ab21aec37f865f01de1f5c3ed87a3108e041e2958a930526106431d863281df24bc2c586eb099a14e437f8c13125e15642c586eb099a14e437f8dcf0c3a2bdc10a86bb0d1a23ec49c8507075227542678957074e1f2c3f784250a561cd43a7864b1096080c37840a5925e03d449280a5008e1c4c077858b0dd6133429c8e0d021a1bfc10a8107127a156435d86f11526080c333853d117e229c57b8af90e71041e2c58559020e212a077c58b0dd6133429c855905a21124706810d0e060cfc49e80ef1082212c3d188050a5a292406188b512c2394a077c5590d761bac26685390de22a4c10188fb117e141c0bc80ee821b15640924107900a01a449e41059766297c14940f5899a01dc46a802b008e24bc2ac88fb01ea214c42c8029100a229c224893d01c2292207ac8bf099a01dc46a8ac501c313046e340a5808e24bc37584cd0a720294070892500ee29844e381f681c3029437584cd0a72162c74b40a58ab2214c42180e1014a2492070c6bb099a01dc71040a58dd6133429c85590d76214c42182930c3a1bc4549820310b220143da858b0a5614b422280e9013b23ec5248bd6808f24bc2ac86bb099a03d40158def124a162c08680471a4623a2023c10d125e03d4266802b124a162c375853911aa05cc08680e1125e029407a809d0c2a133401589250b1637bc37585390ab21aec61d82fd008e148c74b81b502d60b5c0034047899a03d40158925125e30ec17e86eb0a72156435d8293021a0384052809d0d1a162c6f78daf020a041c15c870316360cfc54582f503d6011c633410d81ea24bc05287130139041e2ac86bb099a215442988590fce201412980ed8b8a04fc1c440e1925e029407a809d099a00ac4928def0dd6038445f80ed0e260432076c8710a12162c2ac86bb0e2623a407686bb13fe333c4298073108612cc37240e1813a1854266802b1bde1bac3898edb02190276266802b124a162c6f786eb0a72156435d8099117e229c12d80e1013a24f444682ab127219940c481071e5e078c37f856b0c92191c18d885906a60d545a98b37036d038645f825b0b1637bc2ac887101c2142402e8b8f0eba20c400c87d71346080418d899f0ffe076c49e40f58dd603d40d385150e260e120d3c0f50c1e029449786eb099a14e42ac86bb1b8e2afc0e9830d0132007403b821f07ae0f4c12186ff1636197c2fc870503e2069a121c4cd125e02940e986eb0132007403b8abf1b8e183c2ac86bb0646148c0da8918843f087c2fb85fb02c6197c3408c5b048611aa0e9c71301e904e60b1870481eb183c49786bb0dd603d428a83d9070a13046068b9b124a197c03983e3117d03d6052892f0dd613342ac8abf01ea02640d840f5957e1bac2668559089206c2052c0a502720e1c1be8139157e24bc26680f500ee24942c580a504d61864375853905b21c4c186835f19fa1b541ae83230dfe2c6c32f85f707a60ffc06c81d305e90c3635d84cd06190df609c8abf125e133407a8077124a162c05286eb0a7215641dc836f117e246427d837d12710ee609c80a5070f33f40824139925e133407a8077124a029409c88550fb6367467e887082730e1c6f7892f099a03d403b89250b16186437581391a860b6452841398dd6133429c858b0e263a5a07ac0a5125e1bac266853911aa00a442980f5014e04e43898387164d04e628a88d5070a0ee207ac92f014a30cc42387db099a00a442987ff0fca09ac30c85590d76371c55f8ac51e1604e445c40a5899a33f4052807711aa13046e3891910e222fc562899b1879029667e8619125e1bac2668539124a162c05282d914a22afc1918703067e109c07a88a6884f162c60e88d481eb258419080471c8502964928cfd125e156437580a501ea1c5a052c58b10be225c44d80a5149d03d649789250b1633f430c86eb099a14e42ac86bb089226846f78515084e219445980f511c5109e45f832313fd041613586eb099a14e449785591b8e25ec5418ef71df62104082886a83b708540ed44238a2a0e1220ec93111f2)) (q (ReplayFast.packedGroup 6 0x1334156884710e21f6c38d405d80f602bc0458001099a1bac1e2892510e223ec453854f00ba142c50287db108e2f9c3b640af811601ec26680010a421c4449e811d015e0f1410b892511f6246427e8745127102be03d80010e22047438a86eb01ba0072045c0010e2a000438888a700f61bac26680010a721aec0458521023a2afc0768077124a0ab4057884105ba267c61281f91a8503b603d8001114e022c08e85210dd6133429c88d5003a00a416e8853184a2c9c01581f881171334112808b005601dc46a8d2114c200a43c88853117e1b14146895f01da355a045c07b0dd6133400085390b6e249402b808a81db197c0bf8d3a81331c44000408b8a4e022c44d88a110be225c27f84948117022c435886510c20d1c5f0408b8a9e0174045867507ca211c33d88b88117238c39988b280f7000438880010e2a000426680ed09822494375851f0132022c46a86bb1d0630ec426873101de01ec0f286c50d8224e430782ef164a367a03dc08b01de000426680ed09822494375851f01323a0c03d8c3a81df000426686eb0a3e026445340ed8dd61334000851f0132229c37584cd0002147c04c808b01da235400e8bdd10e223a45ac8be881db1c54000408b80021c5400086eb099a022c388851f013203762668077124a153c37585390d760374420899f0f4624642cb86c3187213cc082852b0a5a0cfc32f8419018618cc17a8f3114d902be2a786eb157e06c204cc9b70131022e00087110dd6133400080ed00ee24942a7851f01161c5445388e917ce0c4c03dc8470f163a1c752807b117d022e37584cd000203b404580af0e2a0eba057c51f0c1e0f6438a82ef14a2130c41582df1a1e02bc199408b8dd6133400080ed01de183c1ec871505de29444e285fb05be1a040458c5a81df1bac266800101da01dc492854f07d214e42db88a70e2a23a449e8be71082267c42489a5111a093c2b489391e420d2c1a486050152152c3a1869b0c8e127a076c51f136e1c4404c40d795a207cc066c43b05f1029e2668daf0b8627942488a2f09c102363f3804680c30aac44040478156246201dc5c513ca09ec438400180761b0449c80470002182c04682ef008e02340308142811b2d6401d406180761b0402380010b4224e201dc0010e26000434680470dd6133429c892f019a035c49280a7058600ec27c85070a1216ac4608867011a2de201dc26b0b16156435d80610e061bfc10a859b0cbe03b43ff85c508da0dc43a38c3b0ea600ea076c58b0ab21aec42187b5020d01862ac86bb10a6216440280ec8077211c420884b0fb61e8c40284d10a5a293c63d803b00c1029e49785590d76033406b89250b16348c37584cd0a72029c45340d78002011c35d84cd01ad033600080470d761334066892501af00ac03b844911aa0f1410e40cd80021a3449786eb099a14e42ac86bb0a4e162c06b82e101de267c3d187030dfe08541a8852b0a5a11cc06682e312ae1d04312839703c2176c38e40ef808e24bc37584cd0a72156435d87d710821bc441e82fd01dd035e497858b008e0a1c37584cd0a72156435d80a50fae210437882fd01ae226c077c2c30502014426884f90a0e230446f40d7925e156435d884115261bac26685390de2080c3fe87d70b16000434680471b3a236457c82cd075a237c28383a901e61714429811316a502964cf87a30e06029437f40a78b16156435d84cd17ce0c4c423884103c61f6c4cf87a3042a166c295852d08e61d0c4ab87b70ece02740b284d50a0e0e3c22183aa814b0854295852d022e11cc3d44001808e24bc0008dc7014e029407784cd0056249455e82870dd614e42ac86bb114e246406b810509f60fa408686ff042a049442388410fb61f9c23b893d1b3a046c21f86d2824b156435d86f118662a0c17e88d5176a0bcc56882c9139635cc0f882f5035233f4631410d899a1bac29c85590d760e3449e40ef8002029455e84cd014e371c49786eb0a72156435d833f1b822164402893d149203a6453838d123102b642c8805149223d41c6889c814b02940238001014e03a43758db70039029626680470002029c07486eb0a7202b4307801d16f201dc49280ef0592272c03c80a517660492052c0ad008e1bac00084cd125e156405380e9003a03bc1648d730be617c40d189cb00ee16b4492860f0d7601341d18d0d107218cc56d845d108e212c24787db100a074405240ef925e183c0008dc7099a011c3758559014e04345bc85e1050e14e435d893d16b2037448c86ff042a211c420884b08ee1f9c402811b14920ec436940ad8dd61c5c02386eb099a000405380e905920a7c0d181a50daa13e429c80ad0cfa103c0c8892500f203bc04783d30bee197c092c755123103be3c480910cbe01cc3aa84c8815b011c266892f0002029c2ac8dc701d20b2414f81a30daa1aec2928b59043a235416381d11dce02b41ed8205082e17da074c6eb033a1c5c1628611033a06ac5dc40a7808e029c0748611057d03a60008047125e1bac26685390ab21aec04c8b7901d2215442987db10861bc417e89831d9d03a600084cd0dd602645bc80a7008e0b0c6e3892f0a7203a45ac87030dfe0cfc32f8bb313661e6c0e881a312ea3b9c49285ad086a0f6c247849102f2340a074c2c30cb601144d9833f0c45029e02380011b8e24bc37584cd0a72) (ReplayFast.packedGroup 6 0x1c2c04382cb124a00440b5833f19d22bfc17a8257159e25b44b78407081605147278037085e023a0b5c6e11b8208b442a8859122e246c01dc8050075059608e80b119fa1bac0a3805f0ee201dc59f80ad02a21b3427c892512161b8438780670e16021c165801105420cfc1b28dc102ee052c42a88530fb61ed40a2896312de206c268852d00a2030c08541458df60cb44b6820f159e128c21584071c9d02c608e86eb028e1dc403b8b3f015a0544366870f00ce1c2c04382cb0a4a05140588d83053a2bfc12b8ace82a3047437581470ee2242c03b870b124a3a1c09d8abd167e2de40a2807902a2107449a4151924a24e479485450dc21d6c332875511e905165bc89250dc20b2c150833f1b1a370209dc06702850476003893e815b1bac0a3892f0022242c492858b0e161bac5d981470e1e1b8449c85450d821bfc42a8859100a24f452488fb00771b042a2858b059633f4743861914a213e401d4083800224fc3858bb30e1e019c0a38925099a1b8404186710c1e028c59f8daf015a0b2c19880790eaa1c1c48b88e301d7228411f8b4a815b000449f870b1766051c009892f1232029e2a284cd1b5e004436184f310aa21643ed87e7100a133c1d280a68147183c1774083800224fc3878067028e020c17b88a710e212fc000893f0e1624f40a384cd103600040a38a9f125d020e000893f0e162ecc0338147099a004449286e1167e246436184f3125e24f42a280ac807b09ac084892509be20643da836f1b761c2c5d981bb0dd6051c01e801f125e24ec3148b3f0c7e18b432085310a5603ac39b8765010623ec08e80a30a0616fc4388cfd1bf6089c446411d8c0a04ec44640a38d8e2a241e6873903be08840678565150e2f42041c5010c06028a01ec6c70212249426f8dbb0e162ecc0dd86eb028e1fac12d825f04c22cfc6dc88550fce049408e84f90eaa13841e5803d0e3a0d24123875706ea0adc041412580da24ba08ec6c7037636ec3f5825b117e097446a870b024a04741ba8145067e0cbc53c82f501fe1bea08ec8bf056a04720a2c6c7037604246dd87eb04b622fc12e88d509be1bac0a38b3f0e1636e442a880f04be051408d892f10360e3448541459b761c2c5d981bb021204941ba833f069202fc01e84ef05490496127811d91f63a1c446411b9b761c3c08486eb028e2cfc55e870b037636e4429881910ae269408d868701520bf442d873102c60bac14f82cb059a12aa054c70b176606ec08486eb028e1bec31d80cd03ae18ac4768947128202a421481fd1121033606682f28237038c34341178dd6051c293811309722cfc7948abd182223ec370892f12721bfc42a806d1231044e3b88284821b215c4d280fb125d041e188827481e70a8c6728c4a807b1fc413087ea807300f401c40f192a607cc3a840e38af6038a077cad11c3204ac07e800481db123473085b081cf0f7418482fa81bb0d644d58c9f024e258205fc2f305f60cbc09340af847208f435a82f306120a9204cc001127d022e31b86351cc2121c62d401b8dc22a0c4aa831304e6006c13886b10a5a14ac0f180e708e6006203dc61702d900665f388410f461b5c381834b06260f9c3b3852d013a006413080ce80bb07cc56885bb03410036474800d1271016e0148a7c80ab266c2a0400d800e1c443608055062612e448c800d117e12ec49281f900b611fc36b86bd04d61bac42988430dde18ec1f9405b8dae23541b08102801b0d1c360800c80ab001c3758073162621044cf89390d82015438881cb134e12e40fc405584d61c441d7400d8d7a03c2003c90b0003000438a80071542017403d80990002001c08e85130dd6133429c86bb0a9e022c4238849108221343ed877d134a267c39888fb11d224f47598871099e28141d483a700aa016c0068c8f134224e430086c11e42152c2cd85bd19821ce2006c93d11d223ec35d8a03111a37ec15d800d197628ec0a8819b0e3a100c660824d0eea19a41a381be8117153c02e807b01320004003811d0dd6133429c86bb18760a4c71082fd052e1b92003c919013224f402e800705861334045833f054201e4057892500ee2eba057c07b015e13f447d40af87de02fc3f2408b800e01ec47d88e909fa022c4928c39017e214a045c0070132017403d80010d7613340158077078a23540458a0300e62ecc341408b802e0b0c03284470a42022a032c23712ea068c3cd400780ba133400080dd01da148416b80070056309445f86eb099a14e403b88d5157e026435d88e9111a37ec1578cf3037a09bc3d681d70c76267c1928278800f001c48c403980720a3a003c9250a9e0004290805d05ae1b5455f86eb099a14e435d859700ca001c42980ae800f153c26688430f6a30ec29682fd0186001c13f8ef305ea072446440ed80f63adc0768925123222fc5108483045903b655f8099099a1aec03b88d501da01cc5d9878e81db22fc47484cd00ee23541318a610056037404c807b0dd61aec076865f17e21e443d78cf301de112c42e8bb1110d03be3088d3b05120832076c263157e1bac266853904f221543c9887112fe246206ec099127902fe02e89a310861192057c1f91d2d022e0a28089017d0176000871100f600042db84cd0dd60174045807700ae0072045c0af00f6133475989250a9e02bc37584cd000214e445387150d76)))) (q (q (q (ReplayFast.packedGroup 6 0x1c2c36080890106023c043888c8107215c4d288531032000c07180670df6020c32a8230811f0cbc17681270549022658d8db8810f012c00a893f00ce021c3d28e3d1df1021e00a893f00ce1c2c49286e11b72214c42b885b10322694398808305fa0cbc04382fb067e229c15a8b891279021e00184b90235020e6dd800301c61c3c38586fb14f202a2025c015127e1c3c3858147124a1b84001817f0346058c0ca876f09722af400d80411636022c42988570c7625bc3da89a50f4a030c29884190c72197c73984a880832a1400dc4a912721814446401580821c4c02080dd1ada005400d8925000612fc497854909720b244e5835906de1b84001828705c22af408284bd014a210437882fd15a2012c6ca404180361bac38b801b002a2494020892f0b160fdc49286e100e601d4429809480eb210c3da854915b6013e00f852a809b1404286886a80831bac001804107e601046b680030036005449286e10c76017c420899f0972000c55e8dc716361a1a020c003058601043278c930791010600182290ea2365c07389b28043215442c87e7100a31544f240158006005416485af1ae50056001804d0c1600542d7834e802b2494370801b004201046b6805f109620144208003009a182c1e78771050e0b840278dc7125e1b842a480150492029200ac5491ada005442f8a8f114100562a48b59111a005449d405f95b61bbc452831311cd013e25c8002809b1bac00d87168083006c37585a101ba1c5a00dc6eb124a000c28c87150082085c38888e90042223449e801b0586050425c89190232197c5d9812f04521a1c798896b0199006e49e88e90042000c25c801a8083000c38a800d0a32249445388e912721c444e9893d0c020104446804d026e35e2026c0030c7601cc343822919d61d4402f4041914e1c4449e893904da05c425c8871098a2462010c0030c7604bc039401b8d1a1bac4928003123200645d9812f1e621a1c53680d6803313cc42988431626229a001c0030239005636d8be706260ad442081e3133e1e8c33780190a5a14ac00d83e7018a10840b4871c80071bac0a3892f121600840018f290e161bac0a38bb30376019c03b89250022151400a8b3f157a1bfc49c875b01d1005600180770105000e03b80210dd6051c38780670e1600544928003009e132c020804d06da2cfc55e893d002636bc497890b0a8a01d45da8bc30cca156a03ac6e10dfe2704053854513c9013637581470e1e019c385801500ee24945bc804d067e021c48c822d004e01e46de8c4b0cca0b343b5404d8e161bac0a3870f00ce01dc59f8abd009a022414f82cd00ea24f2044c015035207c432c40758cca1daa026c9250dc22de46c686fe808301dc01084cb009e1c2c00a865f00ea06a40208087054a0a7c166804d1cc234e2043c6eb028e2de403b833f167e36343564041802a01dc01084cb009e01d40d4800306da004c0208365156200dc240841508220e7402686d1189501d61b180ae80830a9400a800306da004c027802118c63864020804d073a1b444b4404f800601dc01086eb028e1c3c03389250996013c59f85ad0dc201d43388daf010e197c04480790eaa1c1c48b88e301d62412044c70f0dd6051c00180770042132c02785ad00ea19c40438681002a004c38582a1054a17d43688458810f34a42fb878907a6036402682f502660cbc0a640758dd6051c5bc80770e16249459f891900aa206c49785c3176e24f202ac6c30dc220043fe87e7133e15044b286fe809f01dc01084cb00061bac0a3870f0e160054492833f06ca0d8c1178091167e1a0415e8a0316f217dc3198639077a0e8431d896312de1bd41788049021624f409a8027122e238c11f888711ea093c24e869c804f015461c40038042000c00a860f002e01dc26586eb028e1c3c033870b124a1b3c3668b3f0b5a1b8404382a3054217c42f9833f06ca26fc3108c0f123201d40a58c3910a61ed4027896315fa009a027c023065e12dc2478419074614ac02785430215021e5bc804d07420e8c043808902a6364c14e863303a2194c709408780f21b8448c8c631a721d54096865f05ea25bc3194003802a01dc01084cb1d5601dc01084cb00061b3c020c01500ee02fc14f81f10351000e03b89250dc2008455e86eb028e2cfc265804d071601e438580150c021c3c19f836506c6370401b885510a6215c42d893d0fce1ed44d280410006206c2964003921622343328467067e1b8430e80c3010e075c17580030a56150c2a2823f0df6239c31d8118810f1d444b782f8808324c45c1890c8007203c44688e9049e060c51b8445084a1f443e580030192255c0c3822a80431bac0a3870f00ce1c2c00a8077124a004409d80a3004206ec5d98dbb125e162c4a9814f1216151449c86c10dfe2154429885710b61d243da89a50e6224f4296852b0082229c474893b111a37ec15a8605049604f450b40218276145405186eb028e019c385801500ee008438580f112a633ac02fcd97015e1a2a010c65512de05f44a984c303e63be45688d97053a0f5427b80ed0781005603b82cb010e0474375870b00ce1c3c0a3805f0ee202b40a886cd011e3c6c7a080150162205c37d802104222b3a058c32d041e2b3a047c11d016233f40b28c6300f21bac0a3805f0ee201dc05681510d9a13e4485870f00ce) (ReplayFast.packedGroup 6 0x1c5a025cdc71652245a01ac00b006a323c287861107320f1a01ac00b006a184416c89af00062afc00481bb0e1e24fc38a8dc70e262ecc37f88531086309427c836f022222fc6b681cb052624940318784808f12e40054035801612e401a40438b86171424e8590806b000c021800900161c445d98abf0376011c4fb8853108600d449f80731ada2ba417e86110d0e08ec0cb81ed08c1011e00481ca808700240e58003117e002c0888225006a24fc00481bb02f62494039805f109a1cc4023804b02fe211c3f38dc70c2224642fd83bd008613aa025c6cb0516228448b88e310d604fc6cd4047801206ec00188bf127e05ec492807300be211c6e3822500961224023404b924a226c45288a110be152405040478f26338c021c08d1cfa245a01ac00b02221c3425c8025800600243858bb302122afc0dd809113ed002e4858001127e1c3c474890b000224fc00188bf0d8a019c03b892500220b8400585450b1600fc453400b921600040a3892e801300240a38001004a242a004c009004a0472004c00b0012254a005c00b0e1e019c385802500ee249400188bf008e012c2a186fb05fa1b8402b834713d624f442d8731006a39641ba824f111615144424035924a1b8445f805713d6216c39888550f261e2c1a3823f0d96004401a88a500861a8412d8a5505520ddc16e817f02ce0dd430881cc806b06bc492823f117e1b2c370805713d621543f38793078601fc040885b0e621e2c0088545113e2b5c12d8a5505520ce46778cfd006a055410d8b79005d015e470854511cd012e0248047004a01dc4928011000622fc1708abf180600fe370825b055227ac04d8339148a2154429815b0f161ed4296852b007e04541cb87210ed2027408380ce8093019c4534047804a01dc59f4035917e1b242f089250022015c370840d10a63b82005c70f12de000c005862f1531002e004896f12c6254c38780670e16009403b8003009200d40e0804700160bd2024c6f512c625bc0048025009607c401b80d300b20bd4024849880b31c3c033870b00ee000c4a9804787162494023830500ad011e45f8047077a0f4c5bc89191442009a02bcb3f124a1b8445f86c506ee3b846d7822510aa1f6c3c987e70962021404384e5178a2622025c02500ee1c141d18638808f308c2fb4009804a01dc001800903e6011c4b7896315a21e94069870f00c1011e0128077099607cc033870b124a000c45f81a1192233ac3a8870f0736114432f86e1008e162c45288e700ae096c1a382a90a2a0c7c2b583f11ab6071c78d4047804a01dc49281f30dc2000c45f86c5192210643a88ceb0996019c3858b1b10a61ed449e8531018638646f58bc104a21a2c02380590a2a15da023c51709ee0f640b7402580060094041865f097212ec492868715a2386407e80c30096011c3878963157e1dbc64886e113ee10645ff8852808f012c01286871c3212ec56880c305fa249425c8083000624fc36d8dc7008e2afc04a808f1921025631d8d6d0f9e2c6a047cdc70db6197c20c80950a61011e012868715a207cc57a804b1c3203f40238b010e2d011e012868715a20c9c0f98af5009612e449f8dc70976249436d8e1901fa001401980c3097a000c64884190a621fcc3da87e70ffe011c27c851b0a3a135c36886cd07c209041418cd50bf6115c3c289e4808f00943438e19018612ec49286db009612e46e38c91083214c43f987e715a203f400280330736023c00184dd00de011c497404b804a1a1c70c84bb15a203f4002811f011e03bc28c870d0baa1c540258c9308ba1144648404b9c322b4407e804a812b322c37f409190aa1e4c3f380470085021e5f682910a66238a031c0630ea9020e0128b390d0d018e36d851900fa018c42f40258d0e009425e82f1097610ec01183fd01061c3c04884b90006020c55f84bb0e1e3514012843b06b603fc07c8925097a0bc406189910782106423d8089167e14c43da88531635020e01282f1097612f4094800300c330ac1bc4025867e000c45f84bb124a020c34381f30f4a12e40478095034232446758deb0ea2009422984510cbe2f0401b835b024616ec55f80890e161b8459f893d18a21a2c384885510ae1e4c4d280a5014e021c0bf85f51aa202a412d8cef00c20a32054c89b113a27a443d40a7897200244c781970c220f842e68ef90a36071a052c4b90006010c350811102fe021a04ac6870f4a0dfc34387a512de020c53684bb03e6002400181c10e0a024634f8f30811f07cc3d383fa810712f404183211c861e94024408389762494033893f0db60cfc0018687097208a43d282fd19260ca4202865f178230ac0918abf0e02214c42187b501060fec648841908a202246e389b90a55022628c85d48107249449f86db0c76118c22e8ae90de626e425285d4802b00344534003800612ec00a405d927e21c448c84f111f5012e536805c802b000c343804b0006005449f870b028e24940418113176612e40448003002a24fc041811300961c2c307848b03560d8c05a80e71cfd022648c892f0dc213a436788fb054614044e840838096000c00a893f0e16051c49286e1010612e40fe82cb157a2cfc1fa8089079e2154300880f022e374a041c015028e2494497858b010624e2043cef91c7a159c0be4083802a24fc38788e90096005449f89250dc2)) (q (ReplayFast.packedGroup 6 0x216c56b807d01021f6c3c987e7100a1cc42708865127a217460281ad18fa35c45e98395060211d2016c0050e2d0066001801900470524088833a8033003400c850310e1006626f84f5001a163c26f80030a6d005641981931895004e1e7851d000a000c0ee806f07f2005c7678d5306390036002892e80171c2c011400791d224bc4468871097e37e2002c005000e051a002c7110009002600188d5117e098c63b8a6b174a06e2002cd790976000c46a85190012001464788e9073223ec492800b0a0a05c4438400b868630e442a87e711f6332449c4005801214640a3800311aa00143b88c25022222fc5308d21054e12ec4928c3910aa214c3c980291762217a004c8e9127a002425c800311aa051c25d892512320c0c1a18c3910b61cc40f3400991d200244468003028e146415386d50c3612e437582af057622fc00e814910e1002628c81470dd6000c004800b11d2223415782bb117e21c41fc80b900de354c109818109b9002e0a3800b105a23a400188d5127a0c0c1a1888d049e24e41ba86c11e423a62005c93d0006002416188bf05ae23540a384b9123223a44468cf310e200b43d84009828e1bac00184b90039001600a81468007004c3898019127e00240dd8047000a00346e38ebf0016215435e8003117e096c6d58dbb0e91007e485870f0131006600f8c02801b002c00281470e2a0032005c01f11d21c5400587130027007c474400b803e23a43878009114e002c00c86b2801724fc00481bb008e00146e38ebf10a6210c00582d10062004c36a400b800200240dd8077121e002c483401380060014023893f1b8e00240dd86011b7e2ecc75f8855101e35946d58dff0062215c4d287e7117e3804009803500e6006432b88710d2a249406f8503104e2cd201ac0050c3500c649f8001008e0014004890b125e246428d829a803f011c48c801f000a24e200fc003117e00240dd8031127e04244928005008e36ac0a383470e163704429804904b62ecc00f893b0566189a00fc067114e18ec0048109124a011c00281bb000622fc1a3870b1b82216c39888530f6a21543c9893d167e36ac1708345003e150c37d82fd007900c6018800900e500c600188bf068e00d4429884310aa203c0008005008e36ac0048031006e00fc0088077120e243c48689051bb62a4c5748ca703160cf42aa831504ce285a01fc00903760dbc00188bf068e00d4429884312ba00c442a880f008e00146fa88a70732374a01bc0050012373a01ac0050006011c6d58009037606ca018c031000622fc1a38005001224ec6e782b28063214c4218001000622fc1a38005008e36ac0048a9315d203dc18a803100ee14d4483890f120a376c19e85530842329c132873a8063214c4218ae905fa00240dd895d000622fc1b78047114e296c018851908a900c630086d505aa296c02380050012000c45f891904b23522012c70b0239008e49f800104a900660048bb3127e01cc00281bb000637bc031400b9222242400883d0800b002c00c863b000a00240dd8003117e0b84039893f028e1c2c084870f0df62ecc45389250a8624bc2c586c50dfe214c3da801f11d1002e01a800b0c1e002400c8073127e180400188bf0d8a06ec3858bb3021224940a3870f125e162c37f8857134a23ec49e849d0835002e004801900e624fc0058003117e1b140dd870b176604244928147006a0014387892f0b161bfc42d873105fa12e4012893d0aba23a4153834703cd006600188bf0d8a002c27180230e1600c400c803f06de00dc497403f800a00d400181b0806f008c3898003117e0014011870b1c1224fc1f1858b001206ec453810111d900c629380230e1624fc00c89b8803f14ac00f803e8047011c0018abf003200240118109167e06ec5d986ff000a00d445f870f127a229c12d8a210062280c086403180122ecc0028035001606ec00188bf105a183c153856b02fe06ac2308031016a1a1c0ac823a8047002c25d8047003224fc6e380051c1200240dd8003157e26e40824019801612e40c7892500121c445d98147000a1c5448c801911d10016005800900ce24fc03984e300be1c4449e8003117e017c004803500ce24fc00587110e2a2ecc36281bb00ea3ac44298857134a1ed401188e9068e00dc2938543000a216c398833b0896020a002c0090016017c38a8711000622fc36281bb1d62216c39888550fce00d419d84b9000a238c43288df0a0a0392002c003117e017c1a3803500160cec38a844b0e22001417e8375127a093c4464023809e34c2002c00300be002c38a84b9046626d428c803505ea04ac1dd8c85000a008c1da40378012019c005805f0e2a1c4400188bf0d8a06ec03a8eb110a6210c2938035067624fc209860f09ce1bbc17e88e9010a08cc02981c508c200dc11a8be4810b017c388893d00ce24fc004800b00be1c543888003117e1b140dd80751d6200d419d844b0826139c1a381050a86216c3988857134a2ecc041cdfb0d320dec2488135011101d6293800b000600d419d859700ea215c4d28083082607e2041c05f0e2a1c440048bb3006a011c4718887123e134c51b4075800622fc02f86c500161c543888009176606ec25c89f680bf019c49f8003001206ec45f805f0e261b145d9818f124a1584031c92f00c3162c03a8b6a80bf019c02cc93f016e) (ReplayFast.packedGroup 6 0x64004802b124a1ba4009800d000a00cc385804f00a22af459f8103004201e44d489b303320fb41858c7502ea2eec04586531a0218e2010c8550fce36bc1f7823f0041014601584cb0701013e009800900320b0c0018f1b01e6024c174804480670044002800311aa24fc3f6800111c20c0c3bf884d0e6200cc78d8a510c2a0632019c011000a000400188d511c21dfc4258805001a21a409f8daf1b8e1712004c0130032000c01983990a3612e400482c313a6005430a83f502be058c0cf8283144a01c44b5830b1366398404b4009803200cc00983990972013c00980330732112c25c8019000a000c46a870b14c21b8c0048dc0809f24fc0028dc70006235436e8042800f37bc0018005127e001c46a40338972000c46a80330dc61c2c0098019001a001455e876f02062164402804f11d623f448d850105a5013e00680190066004c385800311aa1b8c55e80050ede3ca447d810310aa21640368805030a21aa019c0050e2e002c474800311aa24fc1818019157a00146e38717002600cc027859309f201444298843001a017406840518006235460488e880670064009854d127e006455e80328087000c530844b008500265208008809f000c46a86dd0032001415382d50586002c5308dc7008700245208b26807b2014021893c806f01bc28e82d70aba00140ee8003081228641418d5309b9004e00188d50dc6006400680130a9a33f4492858b006e2c9c42a88590fce201401e870b127a05c4024c90b0a8a01a2013c027124900f600680190a9a24942c58cfd05ae001449f85930002145c28e8e7a806f003400c854d124a162c67e8005000623540e180c1157a0044013870b127e1fb4000803c804f00145bc8abd001a162c00188d50dc63634081401385ae00640028003004e2af401b854d167e004c0f780550996258c61687c119f21e6a009c0050006235449f80130fda0004008803d9a46238201bc02700062354371800505ae006401b893f0002371c5938853108600b41d68121002200ac47087ed0efd00de0018a610032009c55e88d50dc6001416b800d0e16081c0f7893d1b8200ac42a8859124a2cfc3ed8793100a242c48c84fb0a8a292411684d10b8a3b2403c8051026a148c05d402780062354371800505ae006400681c300161c5c45f8a6103de098c01589250b162c9c429879d0f6a01544b1890b0a8a14ac20c804f0c6d00660068003004e1c2c00c80370cbe2ecc0248611007a0b5c17b84c1117e29844928b430d8a162c5a288530f3a014c6a7805580d60cda029c00311aa22fc131804f83ae33b450f82e4807b009c00c80370092197c3858bb3181a12e401e86cd0d9e1304492800d1dca004400188d50dc6162c4858545008620043ff87db0f6a1344295805108320a0c42886388093197c3858bb3181a000c1ab81cf0bf20f7c26081390261011e00689250b163b94002800311aa117c42c8805008e15142168043148d011e0248910806f009c3858037127900f67948026806f0064006800311aa00dc01e8245130e0bdc45f86c512be216440284c1124a01242a28046809323844798a571109011e2c58068807f042448588fb124a1514226403d8032104c01b800d1dca000c46a84c1124a162c485854500861ff44cf8a1511d100de25c801980322462019c00311aa00140034031927e0004002800311aa39bc2204027800a016200cc0370e1624f426f8019000a009c6d78031124a00342c7800311aa00cc01e886911c23ccc45f82c316b6082421b8884807b00cc3078031124a00342a284df003200140138daf0b1e23a44388055149d00ce26f8019000a009c6d7870b00622494008800d0b1e1494647890b0a8a010c40088090fb61f9c39884d100a2003400280ab058212aa013c6c30032001426f824516f21c2c49e82d700622494008800d0b1e000c46a8033117e29845a081ad004e08b442a885310b20e541de807900fe02043c9879d100a00d409a803f0bf605fc684803d1056119c4748373008e126c2a38996808f098c37481fb05ca057439080c703b21d1a01ec2d7048a00c44928019000a137c5bc8003006629841168079001a163c385893d11aa2d0442c8805006a04d401f88530f6a1e7442a8793004e0ef445f83670b5a00f201fc6110ad900f609a800311aa1ba400285cb0bee05fc3408c5b1a1204cc061852d03f60dcc02b40358b9217142a28ed68067006400284df048a2de416b870b0006235401889250dd2132c3b8801700662ecc279875510aa01e43f38999136615040d283ed06d60ef478386cd105500ce3b882d7000620cc0358efd12c60e8c0fa89e7066a2892018c01909be000c2248031006a0914019811d02121dc413e8065002e1b3478384928067006408e800d0b1e1b0c00188d5000a2d0442b89a510aa1f9c00c84df006a09145bc8449006204244ba80d5098e138427283b7077a01e44c78017140600f43668c0f017a00cc03584b512c63caa01ec975131e042406a893d048a001400686d50b96282c1ab85f7065603ec34080b30c76208201ac019089200c4361800d0b1e000c46a81e9006a2d0201bc019089200b201ac8550fce1e4c26f8019001a163c00188d5117e3d7c61e887080631b0c0028011001a163c26f800311aa0a9c16a82d7058636bc45f8a611682098c1d9885510b2))) (q (q (ReplayFast.packedGroup 6 0x12003c007001f007c0024007800e35e2006c70f0009001e003800998360012003c4df000a001c16488fb0e260e0c28d882d0e1e1b5455e8601001a249449e800911190036002851b0592000c41687f50da9002649f8c110022289c030885510a61924323880f0f6a24e453b81830b1e004400188d50a920c3a003c58f0022000c46a88bf0d96001c1a6870310a6210c47d800505b61804387893f0b6e000c33e86191bca0b3c25d82fd124a05843bb4007800e22fc00188d510e201f421983b2800f001416c8006800b00144744007870623ea002c015117e1b1400680130552000c46a82ff0682003c0d78009000e348400280111232371c13b89f907662914438885510a6216c040807f0fce1e7439882e50436055c67e88fb0a020494017401180061b8c46a400f801e002600188d5097200442f0802b124a1ba400a8017001200342c5893d164e21644028048802324e425c80110032005445f8007000a000c46a86c50439006625c8007000600144c389bc802f12e400a88bf0d8a000c002800711aa004475a821c802b001c002800311aa005400b84cd0022006c00c85151d0e03d200cc0190029006e00a80070146050a00cc0070285005e48584b9002b00544858017157a005c49c8919002a005c0158925001a002449e800311aa004c008858f0bd61514374838d1ca1005e00a80110ee2001c002800311aa2d6410e40158006235400a800f0ee207f4004800d157a12ec4928b3d1ca221543f3891916de23ea00ac00f0ee224e2009c007114d003e00188d50012001c006893d1232163c361888d11d2171c453400b80160054435400b8a02004a004c70b0006235400380050016382c00280090e1624fc00080070006235436288bf001e227c4708b5b00520d0c17b87af0b65003e36288bf00160024305870b127e001c006800311aa0f3c25c86c304922284443886b00521ebc1df400b8012002c3628771117d002e002870b127e000400188d5000e0034005889f11c200a41a1885317c630240708924801700243b8800902221c2c00b893e80131c2c49f8025001201ec005800f002f12e4003800d000a000c46a8dc705720d845a0400f801600140038003127e235436e800d0b5607f42878dc7001e226c454889d11420d0c335400f8006235402d88e8801712e455e4009800a1c2c003800311aa382c0058abc800f0034002800311aa006400382d700121c2c1d6893f001e0004008802b0fda243447988e10efe249442387e716de002c4824009800e005c004839f006d00260038019002e33f40048dbb03760034002800311aa00440158925121600042c581ad117e070c0208ebf02fe21544cc87e700f22efc48c40178032003c0158007002e3b6c01340178c0224f40068009001e00640158925002e2ecc00188d511d2162c50a8859100a00fa00bc011176624fc6fb8001041623ca007c007000a07740b88016800f003c00c8007003612e4019400f8036003c00c800500062354385898105ce24fc18b80110056000448688e10afe1b04691401b801e001c0048019000a000c46a8abd003600843858981127e13e4039805d1a4a23a2010c00900322af400181bb001e006c7258859100a215440787e7000e00340028e110396249447d804d12323324169401b800a371a00ac50d11e9003e00c800713e600640048007001e24fc00a800b000a036a00ac00f0059004e2818866801f003c0048109124a001c00c870b176606ec0068def0b16011c25c8042801f006449c800902122494007800700321c2c7358014801f00243858bb30212001c00c870b07ee011a003c019127200640048dbb0376003400188d5001e249400984cd00021514008893f0e162ecc00382c3004203cc00d8045029e33943cd833f025a0dac10c858b0d82040c693885304d22a343da852d0a56032c1c9847112b100861618001127e1c2c2668011124a003400481bb003200140018f1b167e2af4081885500762162003c009001e24940098001127e1c2c5d984cd002200646dd81bb000a000c46a88bf04c61b243a48855000e0b5478d81d4800f003c0038924801f006400284bb001d004e00980211216146c4e986010c2a00560048bb3058600646dd81bb001a000c2c586c10206215440785e702fe26643cd812d0972025c00a40218732242a009c527001206ec00c80050006001c16a8399136e3c6c43484f9169a129a003c88d0a4e0064009870b000d004e45f8019001236ec5d980131496181449e40138006235440a8799154d0026004890b002600347ad8019001200ac4928035002600840188011001a151400188d5117e098c3748a611bde162c0d684010e063ca442a88590fb61e4c40284d1099e157c535810f060e00e404f8391130a21ca01ac019001200ac01a80130042001400182a708963c6c6d785c0806b23a400c8013001200ac492802110e200d445f800311aa0ac400640358012242a018c93f0062000474940218006235400c80090056249437480110026003400280211dca00d4385893f0fda00044708869060604fc2c58a5c806b008400c8009002600ce0158925001a001400188d50066162c77286e90a8a015c486886912220d0c360813f006a27043814033801a00ac492858b1dca000c46a86e912721b04081803d10b10086161800311aa) (ReplayFast.packedGroup 3 0x3c38a82d10006371c4d787f5097d0006002870f00020472006c04b10dd000625c8001000a004c08886110ee21c3c38a88bf001a24fa009c00909720014001870f003900366e38001000e000c46a8ac510aa214c3c987e700522284452885f0a020a5459a4001800a1c4c00040098e260012000c01300022af46e38009000a1c3c49f800705322462004c0050e1e24fc008800311aa2e6445283610dfd000600084b900550006000890b124a00242c584b9000e001400188d50e1e1c4c49f8549001a24641f58b6f06d222b2006c92500121524003800311aa22a448d894300521ffc60040018002003449f40138e2a)) (q (ReplayFast.packedGroup 2 0x14007870f00021c5400b800311aa0d343818859100a24fc00c89250026008c00a800707d2245c48f800b0631006e000800f0006004c011801509e9006625d800e8027004c49c4017801e12e400287151b8d004e0078d790bc2004c004893d000a1c54003801114fe140449740158972003a009c0050002) (q (ReplayFast.packedGroup 1 0x1b1438188550fce00340058011003622fc3628009000a1c3c00b800311aa0d343818859100a24fc00c8925000e1524766400b8022006c45f86c50012) (ReplayFast.packedGroup 0 0xd88bf000a003c00080030026008c00a80170e2a001c00888d5069a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835598 : (runProg 6 (evenMask 217) (s1835598,get4 s1835598 0) p1835598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1340 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h50 h60 h63 h105 h114 h122 h123 h125 h128
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u124 := (R (R (R Z4150 u50 50) u60 60) u114 114)
  have good : Claims4 f s1835598 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3760,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1076 6),Z1835,Z2647⟩,⟨⟨Z493,Z4035,Z493,Z493⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z1994 71),Z2844⟩,⟨⟨(R u70 Z670 70),Z4109,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1483,Z2228,(R (R u63 Z3233 63) u64 64)⟩,⟨Z900,(R u128 Z1622 128),Z2378,Z3519⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3817,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1122 7),Z1869,Z2706⟩,⟨⟨Z550,Z4053,Z550,Z550⟩,(R (R Z1371 u89 89) u123 123),(R Z2034 u8 8),(R u128 Z2894 128)⟩,⟨⟨(R u71 Z717 71),Z4130,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1508,(R u124 Z2268 124),Z3321⟩,⟨Z937,(R u105 (R u65 Z1681 65) 105),Z2410,Z3595⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3873,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1158,(R u6 Z1909 6),Z2757⟩,⟨⟨Z579,Z4071,Z579,Z579⟩,Z1404,(R u121 (R u105 Z2102 105) 121),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R Z760 u8 8),Z4153,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1535,(R Z2326 u125 125),Z3380⟩,⟨Z981,Z1749,Z2450,Z3645⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4017,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u57 Z1226 57),(R u70 Z1950 70),Z2807⟩,⟨⟨(R Z628 u69 69),Z4091,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1428,(R Z2191 u41 41),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u65 Z824 65),Z1566,Z2346,Z3434⟩,⟨Z1022,(R Z1794 u67 67),Z2594,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3764,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1091 70),Z1841,Z2666⟩,⟨⟨Z506,Z4039,Z506,Z506⟩,Z1328,(R u71 Z2002 71),(R Z2856 u127 127)⟩,⟨⟨(R u70 Z679 70),Z4115,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1488,Z2236,(R u63 Z3237 63)⟩,⟨Z907,Z1634,Z2384,Z3564⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3827,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1130 7),Z1880,Z2721⟩,⟨⟨Z554,Z4057,Z554,Z554⟩,Z1376,Z2043,(R u57 Z2916 57)⟩,⟨⟨(R u71 Z726 71),Z4135,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1513,Z2280,Z3331⟩,⟨(R Z947 u67 67),Z1704,Z2419,Z3610⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z3877,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,Z1174,(R u6 Z1921 6),Z2768⟩,⟨⟨Z593,Z4077,Z593,Z593⟩,(R u124 Z1408 124),(R u121 (R u105 Z2109 105) 121),(R u57 Z3014 57)⟩,⟨⟨(R Z789 u72 72),Z4160,(R Z789 u72 72),(R Z789 u72 72)⟩,(R u63 Z1543 63),Z2332,Z3386⟩,⟨Z993,Z1757,(R Z2460 u64 64),Z3661⟩⟩,⟨⟨⟨Z457,Z4021,Z457,Z457⟩,(R u57 Z1235 57),(R u7 Z1962 7),(R u63 Z2815 63)⟩,⟨⟨(R u6 Z641 6),(R (R Z4095 u50 50) u114 114),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1453,Z2195,(R u57 Z3124 57)⟩,⟨Z847,(R Z1583 u127 127),Z2357,Z3445⟩,⟨Z1037,Z1799,Z2618,Z3721⟩⟩⟩,⟨⟨⟨⟨Z187,Z3789,Z187,Z187⟩,(R u70 Z1099 70),Z1848,(R u124 Z2682 124)⟩,⟨⟨Z516,Z4043,Z516,Z516⟩,Z1346,Z2011,Z2865⟩,⟨⟨(R u7 Z694 7),Z4119,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1493,Z2254,(R u128 (R u124 Z3307 124) 128)⟩,⟨(R Z924 u3 3),(R u1 Z1650 1),Z2389,Z3574⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3833,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1144 71),Z1886,Z2736⟩,⟨⟨Z562,Z4063,Z562,Z562⟩,Z1381,(R Z2060 u72 72),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z732 71),Z4141,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1518,(R Z2302 u41 41),Z3339⟩,⟨Z952,Z1721,(R Z2432 u127 127),Z3616⟩⟩,⟨⟨⟨Z421,Z3881,Z421,Z421⟩,Z1196,(R u70 Z1935 70),Z2783⟩,⟨⟨(R Z602 u5 5),Z4081,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u124 Z1414 124),(R Z2140 u41 41),(R u128 (R u124 Z3097 124) 128)⟩,⟨(R u1 Z795 1),(R u63 Z1550 63),Z2336,Z3413⟩,⟨Z1001,Z1773,(R u128 Z2477 128),Z3670⟩⟩,⟨⟨⟨Z466,(R (R Z4025 u50 50) u114 114),Z466,Z466⟩,Z1290,(R u7 Z1971 7),(R u63 Z2823 63)⟩,⟨⟨(R u6 Z648 6),Z4100,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1468,(R u105 Z2207 105),(R Z3181 u64 64)⟩,⟨Z873,Z1590,Z2363,Z3491⟩,⟨Z1045,Z1824,Z2627,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3803,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1110,Z1852,(R u124 Z2693 124)⟩,⟨⟨(R Z524 u67 67),Z4049,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1354,Z2023,(R Z2883 u64 64)⟩,⟨⟨(R u7 Z701 7),(R (R Z4125 u50 50) u114 114),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1499,(R u124 Z2261 124),Z3317⟩,⟨Z929,(R u65 Z1670 65),(R u63 Z2396 63),Z3579⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3854,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1152 71),Z1895,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z575,Z4067,Z575,Z575⟩,Z1389,(R u121 (R u105 Z2093 105) 121),(R u57 (R Z2929 u41 41) 57)⟩,⟨⟨Z749,(R (R Z4147 u50 50) u114 114),Z749,Z749⟩,Z1528,Z2311,Z3373⟩,⟨Z974,(R (R Z1744 u66 66) u114 114),Z2440,Z3633⟩⟩,⟨⟨⟨Z433,Z3885,Z433,Z433⟩,(R Z1215 u72 72),(R u70 Z1944 70),(R Z2801 u114 114)⟩,⟨⟨Z618,Z4085,Z618,Z618⟩,(R u124 Z1419 124),(R u105 Z2150 105),(R u57 Z3110 57)⟩,⟨(R u1 Z806 1),Z1561,Z2341,Z3425⟩,⟨Z1006,Z1780,(R u57 Z2502 57),Z3708⟩⟩,⟨⟨⟨Z474,Z4030,Z474,Z474⟩,Z1294,(R u7 Z1978 7),Z2835⟩,⟨⟨(R u70 Z661 70),Z4105,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1479 u89 89) u125 125),Z2223,(R u128 Z3200 128)⟩,⟨(R (R Z894 u66 66) u114 114),(R Z1611 u64 64),Z2372,Z3505⟩,⟨(R u6 Z1063 6),Z1829,(R (R Z2642 u113 113) u123 123),Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3761,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1077 6),Z1837,Z2653⟩,⟨⟨(R Z495 u3 3),Z4036,(R Z495 u3 3),(R Z495 u3 3)⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z1997 71),Z2845⟩,⟨⟨(R u70 Z673 70),Z4111,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1485,Z2230,(R (R u63 Z3234 63) u64 64)⟩,⟨Z902,(R u128 Z1626 128),Z2381,Z3524⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3823,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1126 7),(R Z1874 u5 5),Z2707⟩,⟨⟨Z551,Z4054,Z551,Z551⟩,(R (R Z1372 u89 89) u123 123),Z2038,Z2908⟩,⟨⟨(R u71 Z720 71),Z4132,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1509,(R u124 Z2269 124),Z3323⟩,⟨Z939,(R u105 (R u65 Z1684 65) 105),Z2412,Z3596⟩⟩,⟨⟨⟨(R Z391 u41 41),Z3874,(R Z391 u41 41),(R Z391 u41 41)⟩,Z1163,(R u6 Z1912 6),Z2761⟩,⟨⟨Z580,Z4072,Z580,Z580⟩,(R u124 Z1405 124),(R u121 (R u105 Z2104 105) 121),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨(R Z761 u8 8),Z4154,(R Z761 u8 8),(R Z761 u8 8)⟩,(R u63 Z1538 63),Z2329,Z3382⟩,⟨Z987,Z1751,(R Z2456 u64 64),Z3651⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4018,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u57 Z1229 57),(R u70 Z1951 70),(R u63 Z2808 63)⟩,⟨⟨(R Z631 u69 69),Z4092,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1440,(R Z2192 u41 41),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u65 Z830 65),Z1571,Z2348,Z3439⟩,⟨(R Z1025 u5 5),(R Z1795 u67 67),Z2607,Z3716⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3784,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1093 70),Z1843,(R u124 Z2678 124)⟩,⟨⟨Z507,Z4040,Z507,Z507⟩,Z1340,(R u71 Z2003 71),(R Z2857 u127 127)⟩,⟨⟨Z682,(R (R Z4116 u50 50) u114 114),Z682,Z682⟩,Z1490,Z2238,(R u128 (R u124 Z3301 124) 128)⟩,⟨Z913,Z1640,(R u63 Z2385 63),Z3566⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3828,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1132,Z1881,Z2722⟩,⟨⟨Z557,Z4058,Z557,Z557⟩,Z1377,Z2048,(R u57 Z2918 57)⟩,⟨⟨(R u71 Z727 71),Z4136,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1514,(R Z2297 u41 41),Z3333⟩,⟨(R Z949 u67 67),(R (R Z1716 u2 2) u50 50),Z2421,Z3613⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3878,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1176,(R u6 Z1923 6),(R Z2776 u50 50)⟩,⟨⟨Z596,Z4078,Z596,Z596⟩,(R u124 Z1410 124),(R u105 Z2112 105),(R u57 Z3015 57)⟩,⟨⟨(R Z790 u72 72),Z4163,(R Z790 u72 72),(R Z790 u72 72)⟩,(R u63 Z1544 63),Z2333,Z3388⟩,⟨Z998,Z1760,(R Z2461 u64 64),Z3663⟩⟩,⟨⟨⟨Z459,Z4022,Z459,Z459⟩,Z1269,(R u7 Z1965 7),(R u63 Z2817 63)⟩,⟨⟨(R u6 Z642 6),Z4096,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1456,(R Z2196 u41 41),Z3158⟩,⟨Z856,(R Z1584 u127 127),Z2358,Z3446⟩,⟨Z1039,Z1800,Z2619,Z3722⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3791,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u70 Z1100 70),Z1849,Z2683⟩,⟨⟨Z519,Z4044,Z519,Z519⟩,Z1347,Z2016,Z2878⟩,⟨⟨(R u7 Z695 7),Z4121,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1494,(R u124 Z2255 124),(R u128 (R u124 Z3308 124) 128)⟩,⟨Z925,(R u1 Z1653 1),(R u63 Z2390 63),Z3575⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3835,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1146 71),Z1889,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z569,Z4064,Z569,Z569⟩,Z1383,(R Z2061 u72 72),(R u57 Z2923 57)⟩,⟨⟨Z735,Z4142,Z735,Z735⟩,Z1519,Z2306,Z3341⟩,⟨Z957,Z1730,(R Z2433 u127 127),Z3619⟩⟩,⟨⟨⟨Z424,Z3882,Z424,Z424⟩,(R Z1210 u72 72),(R u70 Z1938 70),Z2787⟩,⟨⟨Z609,Z4082,Z609,Z609⟩,Z1415,(R Z2141 u41 41),(R u124 Z3098 124)⟩,⟨(R u1 Z798 1),(R u63 Z1552 63),Z2337,Z3415⟩,⟨Z1002,Z1775,(R u128 Z2481 128),Z3689⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4026,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1291,(R u7 Z1974 7),(R u63 Z2824 63)⟩,⟨⟨(R u6 Z650 6),Z4102,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1476 u89 89) u125 125),(R u105 Z2209 105),(R Z3182 u64 64)⟩,⟨Z876,Z1599,Z2365,Z3495⟩,⟨Z1048,Z1825,Z2630,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3806,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1116 7),Z1858,(R Z2696 u114 114)⟩,⟨⟨(R Z526 u67 67),Z4050,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1356,Z2025,(R Z2884 u64 64)⟩,⟨⟨(R u7 Z703 7),Z4126,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1500,(R u124 Z2263 124),Z3318⟩,⟨Z931,(R u65 Z1673 65),(R u63 Z2398 63),Z3589⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3861,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1153 71),(R Z1900 u69 69),Z2753⟩,⟨⟨Z576,Z4068,Z576,Z576⟩,Z1392,(R u121 (R u105 Z2096 105) 121),(R u57 Z2952 57)⟩,⟨⟨Z751,(R (R Z4148 u50 50) u114 114),Z751,Z751⟩,Z1531,(R u105 Z2313 105),Z3375⟩,⟨Z975,(R (R Z1745 u66 66) u114 114),Z2442,Z3635⟩⟩,⟨⟨⟨Z434,Z3886,Z434,Z434⟩,(R u57 Z1220 57),(R u70 Z1946 70),(R Z2802 u114 114)⟩,⟨⟨Z622,Z4086,Z622,Z622⟩,(R u124 Z1420 124),(R u105 Z2152 105),(R u57 Z3111 57)⟩,⟨(R u1 Z808 1),Z1562,Z2342,Z3427⟩,⟨Z1009,Z1784,(R u57 Z2503 57),Z3710⟩⟩,⟨⟨⟨Z481,Z4032,Z481,Z481⟩,Z1295,(R u71 Z1988 71),Z2836⟩,⟨⟨(R u70 Z664 70),(R (R Z4106 u50 50) u114 114),(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1480 u89 89) u125 125),Z2224,(R (R Z3209 u122 122) u125 125)⟩,⟨(R (R Z896 u66 66) u114 114),(R Z1612 u64 64),Z2374,Z3509⟩,⟨(R u6 Z1067 6),Z1830,(R (R Z2644 u113 113) u123 123),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1086 70),Z1839,Z2654⟩,⟨⟨(R Z496 u3 3),Z4037,(R Z496 u3 3),(R Z496 u3 3)⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z1999 71),(R Z2853 u127 127)⟩,⟨⟨(R u70 Z676 70),Z4113,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1486,Z2232,(R (R u63 Z3235 63) u64 64)⟩,⟨Z903,(R u128 Z1628 128),Z2382,Z3543⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3824,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1127 7),(R Z1875 u5 5),Z2712⟩,⟨⟨Z552,Z4055,Z552,Z552⟩,(R (R Z1374 u89 89) u123 123),Z2039,(R u57 Z2914 57)⟩,⟨⟨(R u71 Z721 71),(R (R Z4133 u50 50) u114 114),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1510,Z2271,Z3327⟩,⟨Z942,Z1693,Z2413,Z3602⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3875,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1168,(R u6 Z1915 6),Z2762⟩,⟨⟨Z587,Z4073,Z587,Z587⟩,Z1406,(R u121 (R u105 Z2106 105) 121),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z772,Z4156,Z772,Z772⟩,Z1540,Z2330,Z3384⟩,⟨Z991,Z1752,(R Z2458 u64 64),Z3654⟩⟩,⟨⟨⟨(R Z447 u2 2),Z4019,(R Z447 u2 2),(R Z447 u2 2)⟩,(R u57 Z1231 57),Z1952,(R u63 Z2811 63)⟩,⟨⟨(R u6 Z635 6),Z4093,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1450,(R Z2193 u41 41),(R u57 Z3122 57)⟩,⟨(R (R Z840 u89 89) u113 113),Z1572,Z2351,Z3441⟩,⟨(R Z1027 u5 5),(R Z1796 u67 67),Z2615,Z3718⟩⟩⟩,⟨⟨⟨⟨Z161,Z3786,Z161,Z161⟩,(R u70 Z1095 70),Z1846,Z2679⟩,⟨⟨Z510,(R (R Z4041 u50 50) u114 114),Z510,Z510⟩,Z1344,(R u71 Z2004 71),Z2859⟩,⟨⟨(R u7 Z688 7),Z4117,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1491,Z2241,(R u128 (R u124 Z3302 124) 128)⟩,⟨Z916,(R u1 Z1644 1),Z2387,Z3569⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3829,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1139 71),Z1883,Z2726⟩,⟨⟨Z560,Z4059,Z560,Z560⟩,Z1378,Z2049,(R u57 Z2919 57)⟩,⟨⟨(R u71 Z729 71),Z4138,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1516,(R Z2299 u41 41),Z3335⟩,⟨(R Z950 u67 67),(R (R Z1718 u2 2) u50 50),(R Z2429 u127 127),Z3614⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),Z3879,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,Z1178,(R u6 Z1924 6),(R Z2778 u50 50)⟩,⟨⟨Z599,Z4079,Z599,Z599⟩,(R u124 Z1411 124),Z2117,(R u128 (R u124 Z3095 124) 128)⟩,⟨(R Z791 u72 72),(R u63 Z1547 63),Z2334,Z3390⟩,⟨Z999,Z1763,(R u128 Z2469 128),Z3666⟩⟩,⟨⟨⟨Z460,Z4023,Z460,Z460⟩,Z1274,(R u7 Z1967 7),Z2819⟩,⟨⟨(R u6 Z644 6),Z4097,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1457,(R u105 Z2198 105),(R Z3179 u64 64)⟩,⟨(R (R Z868 u2 2) u50 50),(R Z1585 u127 127),Z2359,Z3469⟩,⟨Z1041,Z1801,Z2620,Z3724⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3792,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u70 Z1102 70),Z1850,(R u124 Z2690 124)⟩,⟨⟨(R Z521 u67 67),Z4046,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1348,Z2019,(R Z2880 u64 64)⟩,⟨⟨(R u7 Z697 7),Z4123,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1496,(R u124 Z2257 124),(R u128 (R u124 Z3309 124) 128)⟩,⟨Z926,(R u1 Z1656 1),(R u63 Z2392 63),Z3577⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3837,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1148 71),Z1890,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z570,Z4065,Z570,Z570⟩,Z1386,(R Z2062 u72 72),(R u57 Z2925 57)⟩,⟨⟨Z739,Z4143,Z739,Z739⟩,Z1525,(R u105 Z2307 105),Z3353⟩,⟨Z962,(R (R Z1742 u66 66) u114 114),(R Z2434 u127 127),Z3620⟩⟩,⟨⟨⟨Z425,Z3883,Z425,Z425⟩,(R Z1212 u72 72),(R u70 Z1940 70),Z2788⟩,⟨⟨Z612,(R (R Z4083 u50 50) u114 114),Z612,Z612⟩,(R u124 Z1416 124),(R Z2142 u41 41),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨(R u1 Z802 1),(R u63 Z1553 63),Z2339,Z3417⟩,⟨Z1003,Z1777,Z2483,Z3696⟩⟩,⟨⟨⟨(R Z471 u66 66),Z4027,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1292,(R u7 Z1976 7),Z2829⟩,⟨⟨(R u6 Z651 6),Z4103,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1477 u89 89) u125 125),(R u105 Z2211 105),(R u128 Z3198 128)⟩,⟨Z882,(R Z1609 u64 64),Z2366,Z3500⟩,⟨(R Z1051 u69 69),Z1827,Z2639,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3811,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1118 7),Z1860,Z2700⟩,⟨⟨Z527,Z4051,Z527,Z527⟩,Z1365,Z2028,(R Z2885 u64 64)⟩,⟨⟨(R u7 Z704 7),Z4127,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1502,(R u124 Z2265 124),Z3319⟩,⟨Z933,(R u105 (R u65 Z1675 65) 105),(R u63 Z2399 63),Z3591⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3866,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1155 71),(R Z1901 u69 69),Z2755⟩,⟨⟨Z577,Z4069,Z577,Z577⟩,Z1402,(R u121 (R u105 Z2098 105) 121),(R u57 Z2953 57)⟩,⟨⟨Z755,(R (R Z4149 u50 50) u114 114),Z755,Z755⟩,Z1533,(R u105 Z2315 105),Z3376⟩,⟨Z976,Z1746,Z2444,Z3641⟩⟩,⟨⟨⟨Z437,Z4015,Z437,Z437⟩,(R u57 Z1223 57),(R u70 Z1947 70),(R Z2805 u114 114)⟩,⟨⟨Z625,Z4088,Z625,Z625⟩,(R u124 Z1421 124),(R Z2169 u122 122),(R u57 Z3112 57)⟩,⟨(R u1 Z811 1),Z1563,Z2343,Z3432⟩,⟨Z1013,Z1786,(R u57 Z2505 57),Z3712⟩⟩,⟨⟨⟨Z484,Z4033,Z484,Z484⟩,Z1306,(R u71 Z1991 71),Z2838⟩,⟨⟨(R u70 Z667 70),Z4107,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1481,Z2225,(R u63 Z3231 63)⟩,⟨(R (R Z897 u66 66) u114 114),(R Z1613 u64 64),Z2376,Z3510⟩,⟨(R u6 Z1069 6),Z1832,(R Z2645 u123 123),Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1089 70),Z1840,Z2657⟩,⟨⟨Z503,Z4038,Z503,Z503⟩,Z1322,(R u71 Z2000 71),(R Z2854 u127 127)⟩,⟨⟨(R u70 Z677 70),Z4114,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1487,Z2234,(R (R u63 Z3236 63) u64 64)⟩,⟨Z905,(R u128 Z1629 128),Z2383,Z3563⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3826,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u7 Z1129 7),(R Z1876 u5 5),Z2713⟩,⟨⟨Z553,(R (R Z4056 u50 50) u114 114),Z553,Z553⟩,Z1375,Z2042,(R u57 Z2915 57)⟩,⟨⟨(R u71 Z723 71),Z4134,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1512,Z2276,Z3328⟩,⟨(R Z945 u67 67),Z1695,Z2415,Z3606⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3876,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1172,(R u6 Z1918 6),Z2767⟩,⟨⟨Z590,Z4075,Z590,Z590⟩,Z1407,(R u121 (R u105 Z2107 105) 121),(R u57 Z3013 57)⟩,⟨⟨(R Z786 u72 72),Z4158,(R Z786 u72 72),(R Z786 u72 72)⟩,(R u63 Z1541 63),Z2331,Z3385⟩,⟨Z992,Z1754,(R Z2459 u64 64),Z3656⟩⟩,⟨⟨⟨Z450,Z4020,Z450,Z450⟩,(R u57 Z1232 57),Z1958,(R u63 Z2814 63)⟩,⟨⟨(R u6 Z638 6),Z4094,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1451,(R Z2194 u41 41),(R u57 Z3123 57)⟩,⟨Z845,(R Z1582 u127 127),Z2353,Z3443⟩,⟨Z1035,(R Z1798 u67 67),Z2616,Z3719⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3787,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u70 Z1097 70),Z1847,(R u124 Z2681 124)⟩,⟨⟨Z512,Z4042,Z512,Z512⟩,Z1345,Z2005,Z2862⟩,⟨⟨(R u7 Z691 7),Z4118,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1492,(R u124 Z2252 124),(R u128 (R u124 Z3303 124) 128)⟩,⟨(R Z921 u3 3),(R u1 Z1647 1),(R u63 Z2388 63),Z3572⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3830,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1142 71),Z1884,Z2730⟩,⟨⟨Z561,Z4061,Z561,Z561⟩,Z1380,Z2054,(R u57 Z2920 57)⟩,⟨⟨(R u71 Z730 71),(R (R Z4140 u50 50) u114 114),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1517,(R Z2301 u41 41),Z3337⟩,⟨Z951,Z1720,(R Z2431 u127 127),Z3615⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z3880,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,Z1181,(R u6 Z1925 6),Z2782⟩,⟨⟨(R Z601 u5 5),Z4080,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1413,(R Z2138 u41 41),(R u128 (R u124 Z3096 124) 128)⟩,⟨Z792,(R u63 Z1549 63),Z2335,Z3405⟩,⟨Z1000,(R Z1769 u3 3),(R u128 Z2471 128),Z3668⟩⟩,⟨⟨⟨Z463,Z4024,Z463,Z463⟩,Z1275,(R u7 Z1968 7),(R u63 Z2820 63)⟩,⟨⟨(R u6 Z647 6),Z4098,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1462,Z2201,(R Z3180 u64 64)⟩,⟨Z872,Z1587,Z2361,Z3472⟩,⟨Z1043,Z1823,Z2626,Z3733⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3801,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u70 Z1103 70),Z1851,(R u124 Z2691 124)⟩,⟨⟨(R Z522 u67 67),Z4048,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1353,Z2022,(R Z2881 u64 64)⟩,⟨⟨(R u7 Z700 7),Z4124,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1497,(R u124 Z2259 124),(R u128 (R Z3314 u127 127) 128)⟩,⟨Z928,(R u1 Z1659 1),(R u63 Z2394 63),Z3578⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3840,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1150 71),Z1892,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z574,Z4066,Z574,Z574⟩,Z1387,(R Z2063 u72 72),(R u57 Z2927 57)⟩,⟨⟨Z746,Z4145,Z746,Z746⟩,Z1526,(R u105 Z2309 105),Z3372⟩,⟨Z966,(R (R Z1743 u66 66) u114 114),Z2435,Z3632⟩⟩,⟨⟨⟨Z431,Z3884,Z431,Z431⟩,(R Z1213 u72 72),(R u70 Z1941 70),(R Z2800 u114 114)⟩,⟨⟨Z616,Z4084,Z616,Z616⟩,(R u124 Z1417 124),(R u105 Z2147 105),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u1 Z804 1),Z1555,Z2340,Z3424⟩,⟨Z1004,Z1778,(R u57 Z2499 57),Z3707⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4028,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1293,(R u7 Z1977 7),Z2833⟩,⟨⟨(R u6 Z653 6),Z4104,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1478 u125 125),(R Z2221 u123 123),(R u128 Z3199 128)⟩,⟨(R Z892 u66 66),(R Z1610 u64 64),Z2368,Z3501⟩,⟨(R Z1053 u69 69),Z1828,(R (R Z2641 u113 113) u123 123),Z3746⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3816,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1120 7),Z1866,Z2703⟩,⟨⟨Z528,Z4052,Z528,Z528⟩,(R (R Z1370 u89 89) u123 123),(R Z2033 u8 8),(R u128 Z2887 128)⟩,⟨⟨(R u71 Z714 71),Z4128,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1506,(R u124 Z2266 124),Z3320⟩,⟨Z935,(R u65 Z1679 65),(R u63 Z2401 63),Z3593⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3868,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1156 71),Z1905,Z2756⟩,⟨⟨Z578,(R (R Z4070 u50 50) u114 114),Z578,Z578⟩,Z1403,(R u121 (R u105 Z2100 105) 121),(R u57 Z2956 57)⟩,⟨⟨Z758,(R (R Z4151 u50 50) u114 114),Z758,Z758⟩,Z1534,(R u105 Z2320 105),Z3378⟩,⟨Z977,Z1748,Z2448,Z3642⟩⟩,⟨⟨⟨Z440,Z4016,Z440,Z440⟩,(R u57 Z1225 57),(R u70 Z1949 70),Z2806⟩,⟨⟨(R Z627 u69 69),Z4090,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1422,Z2170,(R u63 (R u57 Z3116 57) 63)⟩,⟨(R u65 Z821 65),Z1565,Z2345,Z3433⟩,⟨Z1019,Z1789,(R u57 Z2506 57),Z3713⟩⟩,⟨⟨⟨Z490,Z4034,Z490,Z490⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z1993 71),Z2839⟩,⟨⟨(R u70 Z668 70),Z4108,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1482,Z2227,(R (R u63 Z3232 63) u64 64)⟩,⟨Z898,(R u128 Z1617 128),Z2377,Z3512⟩,⟨(R u6 Z1073 6),Z1834,(R (R Z2646 u113 113) u123 123),Z3759⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835598 ok1835598)
