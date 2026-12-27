import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 129758144315562) (lf 286739) (lf 286739)) (node (lf 88253503491431971867082756) (lf 3195173) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 103366643761306) (lf 16644472884) (lf 103366643761306) (lf 103366643761306)) (lf 186922882859028)) (node (node (lf 1450129) (lf 1144045712696983726) (lf 1450129) (lf 1450129)) (node (lf 8560118005452542083208) (lf 3375433) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 9371810785588751548574) (lf 125359358771296) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 122060489179290)) (node (node (lf 101715094462601) (lf 141303956054201) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819243183) (lf 3506539) (lf 12819243183) (lf 12819243183)) (lf 918844288368394372) (lf 70925010313297)) (node (node (lf 2080595991) (lf 3162371) (lf 2080595991) (lf 2080595991)) (node (lf 34638307581975) (lf 15033491552) (lf 34638307581975) (lf 34638307581975)) (lf 120410282221763) (lf 130857454854342))) (node (node (node (lf 303109) (lf 139104127639781) (lf 303109) (lf 303109)) (node (lf 56628540153895) (lf 3260715) (lf 56628540153895) (lf 56628540153895)) (node (lf 103916399665325) (lf 105565599039546) (lf 103916399665325) (lf 103916399665325)) (lf 122609976533143)) (node (node (lf 1677893651) (lf 111225898279995991730552880) (lf 1677893651) (lf 1677893651)) (node (lf 129204227498147) (lf 3211601) (lf 129204227498147) (lf 129204227498147)) (node (lf 96718788228421268288176160) (lf 16913317990) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 139103322218653)) (node (node (lf 50029725442067) (lf 69826975227999) (lf 50029725442067) (lf 50029725442067)) (node (lf 62126769446953) (lf 3473779) (lf 62126769446953) (lf 62126769446953)) (lf 98531217785703672605851654) (lf 141302345474257)) (node (node (lf 14966841503) (lf 3211529) (lf 14966841503) (lf 14966841503)) (node (lf 31339772813337) (lf 15033573472) (lf 31339772813337) (lf 31339772813337)) (lf 7315628109) (lf 62129453998121))) (node (node (node (lf 79790579942186610048679940) (lf 62129856929895) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005875364007) (lf 3408183) (lf 127005875364007) (lf 127005875364007)) (node (lf 35738356244511) (lf 125357211287616) (lf 35738356244511) (lf 35738356244511)) (lf 53332287234073)) (node (node (lf 47830836387863) (lf 141303419117745) (lf 47830836387863) (lf 47830836387863)) (node (lf 3288703013) (lf 3391835) (lf 3288703013) (lf 3288703013)) (lf 9445602264933595545776) (lf 52232909938767)) (node (node (lf 837756402579759250) (lf 140754602934462) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8855234388183685070992) (lf 3211649) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 99135754527527676485877768) (lf 7181459523)) (node (node (lf 123705863954585) (lf 3522835) (lf 123705863954585) (lf 123705863954585)) (node (lf 101717107875993) (lf 126454038577176) (lf 101717107875993) (lf 101717107875993)) (lf 7449747535) (lf 136904835899561))) (node (node (node (lf 1679533) (lf 110620845065368920025317422) (lf 1679533) (lf 1679533)) (node (lf 89464347826477860678582280) (lf 3375425) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 106115691405471) (lf 139651399532616) (lf 106115691405471) (lf 106115691405471)) (lf 1794139)) (node (node (lf 118208171532435) (lf 1876149) (lf 118208171532435) (lf 118208171532435)) (node (lf 15906349229) (lf 3391845) (lf 15906349229) (lf 15906349229)) (lf 111063963566275) (lf 140202699612319)) (node (node (lf 10805813403) (lf 141304358904033) (lf 10805813403) (lf 10805813403)) (node (lf 33538661834789) (lf 2031621) (lf 33538661834789) (lf 33538661834789)) (lf 7969930299079227113608) (lf 13134568226422339960868)) (node (node (lf 6644097059) (lf 3326235) (lf 6644097059) (lf 6644097059)) (node (lf 9150449853405299277976) (lf 128654135607336) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 101553310987325458780586000) (lf 59930564976683)))) (node (node (node (node (lf 1204357) (lf 62129722712109) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 3211559) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738222026797) (lf 105565330604086) (lf 35738222026797) (lf 35738222026797)) (lf 52232775721031)) (node (node (lf 1812111379) (lf 62129856946257) (lf 1812111379) (lf 1812111379)) (node (lf 58827026571307) (lf 3490121) (lf 58827026571307) (lf 58827026571307)) (node (lf 1581121) (lf 16644833376) (lf 1581121) (lf 1581121)) (lf 53332555816989)) (node (node (lf 119309428007061) (lf 17249050845) (lf 119309428007061) (lf 119309428007061)) (node (lf 16040452267) (lf 3285391) (lf 16040452267) (lf 16040452267)) (lf 1026932878649892996) (lf 106390194929471084095537184)) (node (node (lf 6375596055) (lf 3227907) (lf 6375596055) (lf 6375596055)) (node (lf 93696104730988573316399126) (lf 16107233392) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 119860459299010) (lf 1071984270166769830))) (node (node (node (lf 1351813) (lf 139104127639725) (lf 1351813) (lf 1351813)) (node (lf 88858040197222780681601030) (lf 3457327) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 139100906021021) (lf 123157785346106) (lf 139100906021021) (lf 139100906021021)) (lf 999917878962077846)) (node (node (lf 1946361877) (lf 132507192107185) (lf 1946361877) (lf 1946361877)) (node (lf 129205167055019) (lf 3391829) (lf 129205167055019) (lf 129205167055019)) (node (lf 106115691421873) (lf 16913350762) (lf 106115691421873) (lf 106115691421873)) (lf 1135028616763637916)) (node (node (lf 10404224882845128286226) (lf 14093889002893308969054) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 91882494649641645356941328) (lf 3449251) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 127007083520195) (lf 8302034753247350751392)) (node (node (lf 53328528793625) (lf 3195149) (lf 53328528793625) (lf 53328528793625)) (node (lf 35737953542185) (lf 2064401) (lf 35737953542185) (lf 35737953542185)) (lf 14832738507) (lf 128108608659657))) (node (node (node (lf 6198790635083801870468) (lf 69826572574823) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322024707295297670) (lf 3522871) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 69823350956087) (lf 16644571200) (lf 69823350956087) (lf 69823350956087)) (lf 136903762043081)) (node (node (lf 47832446984211) (lf 9445818464107209818288) (lf 47832446984211) (lf 47832446984211)) (node (lf 7315234853) (lf 3195229) (lf 7315234853) (lf 7315234853)) (lf 9445602263833815416992) (lf 69825364451359)) (node (node (lf 981886983952621714) (lf 70927023743073) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 3691421747) (lf 12080685108) (lf 3691421747) (lf 3691421747)) (lf 119311039013063) (lf 57731139264581)) (node (node (lf 123708011454621) (lf 3227927) (lf 123708011454621) (lf 123708011454621)) (node (lf 136902151184565) (lf 16912678936) (lf 136902151184565) (lf 136902151184565)) (lf 6375989319) (lf 132506789159081))) (node (node (node (lf 647215) (lf 132507192090799) (lf 647215) (lf 647215)) (node (lf 101716705222823) (lf 3522881) (lf 101716705222823) (lf 101716705222823)) (node (lf 140200686117047) (lf 126458199326806) (lf 140200686117047) (lf 140200686117047)) (lf 1558297154291458074)) (node (node (lf 7895918115861830975622) (lf 8523800631) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3288719399) (lf 3539301) (lf 3288719399) (lf 3288719399)) (lf 5167947843) (lf 1144037465621479582)) (node (node (lf 10805813397) (lf 141304224751809) (lf 10805813397) (lf 10805813397)) (node (lf 31339638464533) (lf 139271) (lf 31339638464533) (lf 31339638464533)) (lf 8560262142083443753096) (lf 1892455)) (node (node (lf 11208532131) (lf 3490077) (lf 11208532131) (lf 11208532131)) (node (lf 34638576115755) (lf 139649252048936) (lf 34638576115755) (lf 34638576115755)) (lf 132506252353741) (lf 13355938164705535475754)))) (node (node (node (node (lf 1335431) (lf 62129722662957) (lf 1335431) (lf 1335431)) (node (lf 8412526037914533249156) (lf 3408169) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738221977645) (lf 123157516910646) (lf 35738221977645) (lf 35738221977645)) (lf 12618104422856315822150)) (node (node (lf 3422773267) (lf 62129856716849) (lf 3422773267) (lf 3422773267)) (node (lf 58827831894059) (lf 3244363) (lf 58827831894059) (lf 58827831894059)) (node (lf 35738356228129) (lf 128658162139236) (lf 35738356228129) (lf 35738356228129)) (lf 6510321693)) (node (node (lf 7969714099905612644488) (lf 141304224522429) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8781505959783715651750) (lf 3408241) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 47834058006599) (lf 123710025212113)) (node (node (lf 10805829783) (lf 3350935) (lf 10805829783) (lf 10805829783)) (node (lf 104465954168998) (lf 2064519) (lf 104465954168998) (lf 104465954168998)) (lf 5167996997) (lf 57731273498697))) (node (node (node (lf 319495) (lf 139104396091597) (lf 319495) (lf 319495)) (node (lf 100616656707747) (lf 3309873) (lf 100616656707747) (lf 100616656707747)) (node (lf 139100905971885) (lf 131953878499386) (lf 139100905971885) (lf 139100905971885)) (lf 5973401673)) (node (node (lf 86321931657363) (lf 141303419363537) (lf 86321931657363) (lf 86321931657363)) (node (lf 1053944579064430763) (lf 3539285) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 141300197744817) (lf 139654083887216) (lf 141300197744817) (lf 141300197744817)) (lf 53332690034767)) (node (node (lf 102815008792731) (lf 115457138711701987074490430) (lf 102815008792731) (lf 102815008792731)) (node (lf 106114751783081) (lf 3359103) (lf 106114751783081) (lf 106114751783081)) (lf 1035937878814244998) (lf 9445746396616225063072)) (node (node (lf 53330676293661) (lf 3326221) (lf 53330676293661) (lf 53330676293661)) (node (lf 11511056563710617518104) (lf 100065759117336) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 15906513101) (lf 132506789404841))) (node (node (node (lf 630789) (lf 69826572574767) (lf 630789) (lf 630789)) (node (lf 26940786647049) (lf 3391803) (lf 26940786647049) (lf 26940786647049)) (node (lf 69823216705583) (lf 119860189937736) (lf 69823216705583) (lf 69823216705583)) (lf 123709622395033)) (node (node (lf 84023517546408279781031942) (lf 974899) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11611234469) (lf 3375457) (lf 11611234469) (lf 11611234469)) (lf 6644342851) (lf 123710025195735)) (node (node (lf 4093878299) (lf 1729453182927241280) (lf 4093878299) (lf 4093878299)) (node (lf 3959873587) (lf 12885991488) (lf 3959873587) (lf 3959873587)) (lf 119310502125705) (lf 59930430971973)) (node (node (lf 8265006124671624773776) (lf 3424537) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115288604825) (lf 102265856147496) (lf 106115288604825) (lf 106115288604825)) (lf 1712209) (lf 8855486620552901755048))) (node (node (node (lf 1433759) (lf 140203773485287) (lf 1433759) (lf 1433759)) (node (lf 101716705222821) (lf 3424579) (lf 101716705222821) (lf 101716705222821)) (node (lf 105015911309471) (lf 16913186902) (lf 105015911309471) (lf 105015911309471)) (lf 122610379350219)) (node (node (lf 18143619768341) (lf 17249018089) (lf 18143619768341) (lf 18143619768341)) (node (lf 4228243499) (lf 3457383) (lf 4228243499) (lf 4228243499)) (lf 55530505183301) (lf 53332690051161)) (node (node (lf 14832345237) (lf 141303956250849) (lf 14832345237) (lf 14832345237)) (node (lf 11363464594523139899412) (lf 12080701492) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 58829174300739) (lf 108202919607636519910162470)) (node (node (lf 1351717) (lf 3211553) (lf 1351717) (lf 1351717)) (node (lf 11584825526706189451290) (lf 109963242962996) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1080987069898653840) (lf 13355938164155175485482)))) (node (node (node (node (lf 1597603) (lf 132507057873125) (lf 1597603) (lf 1597603)) (node (lf 30239321546787) (lf 3522857) (lf 30239321546787) (lf 30239321546787)) (node (lf 106115557187765) (lf 131953610063926) (lf 106115557187765) (lf 106115557187765)) (lf 103367511432038939215052822)) (node (node (lf 10403111059) (lf 111225898279995991999184976) (lf 10403111059) (lf 10403111059)) (node (lf 10994736881380318609451) (lf 3440973) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 35737953509409) (lf 139653278580836) (lf 35737953509409) (lf 35737953509409)) (lf 123709890977949)) (node (node (lf 7969822190145161560200) (lf 1153060608667254972) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 62126769446959) (lf 3506545) (lf 62126769446959) (lf 62126769446959)) (lf 56630151012419) (lf 141302345490641)) (node (node (lf 12819095707) (lf 3514795) (lf 12819095707) (lf 12819095707)) (node (lf 104465886920854) (lf 12215001142) (lf 104465886920854) (lf 104465886920854)) (lf 6241787981) (lf 57731273269289))) (node (node (node (lf 1368199) (lf 8855504637150434525356) (lf 1368199) (lf 1368199)) (node (lf 127005875314855) (lf 3473717) (lf 127005875314855) (lf 127005875314855)) (node (lf 9298023808193998979228) (lf 109964048269376) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 48934106505241)) (node (node (lf 1237015) (lf 132507057856721) (lf 1237015) (lf 1237015)) (node (lf 3288703019) (lf 3473751) (lf 3288703019) (lf 3288703019)) (lf 106115557105825) (lf 69825498701911)) (node (node (lf 102815008776339) (lf 141304358756543) (lf 102815008776339) (lf 102815008776339)) (node (lf 132503030833321) (lf 3473791) (lf 132503030833321) (lf 132503030833321)) (lf 44535120453701) (lf 6778806307)) (node (node (lf 87046201075363972919820304) (lf 3260687) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 136901614297269) (lf 117657945423896) (lf 136901614297269) (lf 136901614297269)) (lf 8707854109071898132676) (lf 136905372803301))) (node (node (node (lf 9887797121271134814212) (lf 69826438324303) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89462576903014139050622984) (lf 3277117) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 96111964126363120197550110) (lf 128656283091016) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1008925627905540248)) (node (node (lf 100615985504407) (lf 2040037) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685025453) (lf 3490145) (lf 12685025453) (lf 12685025453)) (lf 11880144576919061954627) (lf 123710025162911)) (node (node (lf 4093878293) (lf 141304359002305) (lf 4093878293) (lf 4093878293)) (node (lf 3959840787) (lf 15301640197) (lf 3959840787) (lf 3959840787)) (lf 128106595131529) (lf 13134568226422340206660)) (node (node (lf 2885984291) (lf 3162395) (lf 2885984291) (lf 2885984291)) (node (lf 7084382990303170461848) (lf 119858042454056) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 53331750395977) (lf 61030211084363))) (node (node (node (lf 401425) (lf 1144046262788374758) (lf 401425) (lf 401425)) (node (lf 128104984289417) (lf 3162439) (lf 128104984289417) (lf 128104984289417)) (node (lf 140200551833775) (lf 128657491050586) (lf 140200551833775) (lf 140200551833775)) (lf 122060556427466)) (node (node (lf 84628054252200188107194376) (lf 16712016057) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 7449600047) (lf 3359083) (lf 7449600047) (lf 7449600047)) (lf 112713432342723) (lf 70925010329689)) (node (node (lf 2214846491) (lf 9482770506747171700960) (lf 2214846491) (lf 2214846491)) (node (lf 1499191) (lf 12886007872) (lf 1499191) (lf 1499191)) (lf 12175328513094859710530) (lf 131407277777095)) (node (node (lf 29140078370853) (lf 3424547) (lf 29140078370853) (lf 29140078370853)) (node (lf 105015911211163) (lf 125356405981236) (lf 105015911211163) (lf 105015911211163)) (lf 5973254165) (lf 131407411765419))))) (node (node (node (node (node (lf 548883) (lf 130857655943338) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 3227941) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 104466155389082) (lf 16912908340) (lf 104466155389082) (lf 104466155389082)) (lf 186923151294484)) (node (node (lf 1712273) (lf 1974385) (lf 1712273) (lf 1712273)) (node (lf 8560118009301034123400) (lf 3408201) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 9371810785588751483038) (lf 126458870415456) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 1810525)) (node (node (lf 119307280507017) (lf 136904835801273) (lf 119307280507017) (lf 119307280507017)) (node (lf 16040468655) (lf 3539307) (lf 16040468655) (lf 16040468655)) (lf 8412634141899923931268) (lf 53332555735073)) (node (node (lf 4228112411) (lf 3187075) (lf 4228112411) (lf 4228112411)) (node (lf 93696104730989123407855654) (lf 15301640199) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 129206375243971) (lf 130857454854310))) (node (node (node (lf 565253) (lf 130307900350669) (lf 565253) (lf 565253)) (node (lf 56628003266595) (lf 3309867) (lf 56628003266595) (lf 56628003266595)) (node (lf 103916399665309) (lf 109963645616186) (lf 103916399665309) (lf 103916399665309)) (lf 122060287959238)) (node (node (lf 1946329107) (lf 111225898279994892218925104) (lf 1946329107) (lf 1946329107)) (node (lf 129205167038635) (lf 3244369) (lf 129205167038635) (lf 129205167038635)) (node (lf 96718788228421268019740704) (lf 139653412798566) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 1135030266232520908)) (node (node (lf 50031738724379) (lf 69826975227967) (lf 50031738724379) (lf 50031738724379)) (node (lf 91880723694654925561987088) (lf 3506547) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 98531217821732469624815622) (lf 123709890896033)) (node (node (lf 8191210140627843104918) (lf 3227913) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35737953558569) (lf 15301640209) (lf 35737953558569) (lf 35737953558569)) (lf 100344827939109294114947140) (lf 13282160193960348811304))) (node (node (node (lf 79791760533807327459983364) (lf 69826572574827) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6715398561535624495238) (lf 3424567) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 69823350956091) (lf 126456722931776) (lf 69823350956091) (lf 69823350956091)) (lf 123709622509769)) (node (node (lf 47832447000599) (lf 9445818464107210014928) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094042157) (lf 3440987) (lf 4094042157) (lf 4094042157)) (lf 9445602264933595545760) (lf 69825364451415)) (node (node (lf 981871590655615122) (lf 1153061708313116862) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8855301943827497320592) (lf 10201636888) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 99135754527527676485861384) (lf 7181459491)) (node (node (lf 123708011454623) (lf 3227925) (lf 123708011454623) (lf 123708011454623)) (node (lf 136901614297257) (lf 128653061865496) (lf 136901614297257) (lf 136901614297257)) (lf 5302214727) (lf 128108474212521))) (node (node (node (lf 918828892453732484) (lf 110621361574202983892762670) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89464347826477860678565896) (lf 3408193) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 140200686117051) (lf 119861129461846) (lf 140200686117051) (lf 140200686117051)) (lf 52233044189259)) (node (node (lf 118209782145171) (lf 138555109966004) (lf 118209782145171) (lf 118209782145171)) (node (lf 8707709976289488486564) (lf 3424613) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1613893) (lf 140202699579551)) (node (node (lf 10537361557) (lf 141304358904001) (lf 10537361557) (lf 10537361557)) (node (lf 33538661834773) (lf 2031749) (lf 33538661834773) (lf 33538661834773)) (lf 8560226109437932765320) (lf 15638241477)) (node (node (lf 3422904355) (lf 3375389) (lf 3422904355) (lf 3422904355)) (node (lf 1531963) (lf 131952670539816) (lf 1531963) (lf 1531963)) (lf 101553901283135817486237712) (lf 61030076801067)))) (node (node (node (node (lf 1335429) (lf 59930565189709) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 3227943) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738222026781) (lf 109963377180726) (lf 35738222026781) (lf 35738222026781)) (lf 52232775720983)) (node (node (lf 3422724115) (lf 62129856946225) (lf 3422724115) (lf 3422724115)) (node (lf 32438613270563) (lf 3539273) (lf 32438613270563) (lf 32438613270563)) (node (lf 35738356260913) (lf 16913268832) (lf 35738356260913) (lf 35738356260913)) (lf 6241869901)) (node (node (lf 101715631349897) (lf 17249050813) (lf 101715631349897) (lf 101715631349897)) (node (lf 12819226791) (lf 3309935) (lf 12819226791) (lf 12819226791)) (lf 1630279) (lf 106390194929471084095471648)) (node (node (lf 6375858207) (lf 3260675) (lf 6375858207) (lf 6375858207)) (node (lf 105015777091751) (lf 2031623) (lf 105015777091751) (lf 105015777091751)) (lf 128656552321218) (lf 130857387475110))) (node (node (node (lf 1613957) (lf 139104396091621) (lf 1613957) (lf 1613957)) (node (lf 88859811084653856798556166) (lf 3178801) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 139101174472885) (lf 125356808634426) (lf 139101174472885) (lf 139101174472885)) (lf 122060220711062)) (node (node (lf 3556974613) (lf 141303419363561) (lf 3556974613) (lf 3556974613)) (node (lf 129205167022243) (lf 3424597) (lf 129205167022243) (lf 129205167022243)) (node (lf 106115691421857) (lf 139653681234026) (lf 106115691421857) (lf 106115691421857)) (lf 1135030266232406172)) (node (node (lf 10404368998033204142098) (lf 14093889002893308969022) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 97318524526761) (lf 3187075) (lf 97318524526761) (lf 97318524526761)) (lf 127008023060679) (lf 9445746397716005191840)) (node (node (lf 53330676293663) (lf 3244301) (lf 53330676293663) (lf 53330676293663)) (node (lf 35737953542169) (lf 2064529) (lf 35737953542169) (lf 35737953542169)) (lf 15906480331) (lf 128108608659625))) (node (node (node (lf 7379382255801213173892) (lf 62129856897103) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1384489) (lf 3277113) (lf 1384489) (lf 1384489)) (node (lf 69823350956079) (lf 16913006656) (lf 69823350956079) (lf 69823350956079)) (lf 119311441666201)) (node (node (lf 47832447049751) (lf 9445818464106941382832) (lf 47832447049751) (lf 47832447049751)) (node (lf 7315365933) (lf 3342685) (lf 7315365933) (lf 7315365933)) (lf 1597507) (lf 69825364418639)) (node (node (lf 1286173) (lf 70927023743041) (lf 1286173) (lf 1286173)) (node (lf 3959857203) (lf 12214255621) (lf 3959857203) (lf 3959857203)) (lf 128107132035271) (lf 57731139264549)) (node (node (lf 123708011454617) (lf 3277079) (lf 123708011454617) (lf 123708011454617)) (node (lf 101716973658265) (lf 139648178307096) (lf 101716973658265) (lf 101716973658265)) (lf 7449731143) (lf 136904835670185))) (node (node (node (lf 9961593105864873607174) (lf 140203907735783) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 97318121824393) (lf 3547567) (lf 97318121824393) (lf 97318121824393)) (node (lf 140200686117039) (lf 128657222615126) (lf 140200686117039) (lf 140200686117039)) (lf 12765570287955624935450)) (node (node (lf 7896026205551489900678) (lf 7986798679) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4228259887) (lf 3359079) (lf 4228259887) (lf 4228259887)) (lf 55530505150531) (lf 1144037465621446814)) (node (node (lf 12684894365) (lf 141304224686305) (lf 12684894365) (lf 12684894365)) (node (lf 11363464596172608782372) (lf 10201653272) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1663051) (lf 61029942616135)) (node (node (lf 11476967587) (lf 3522845) (lf 11476967587) (lf 11476967587)) (node (lf 11584834534455804051498) (lf 100067638165556) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 132506252353737) (lf 109411845445267746617638954)))) (node (node (node (node (lf 1597575) (lf 13429734148749316948012) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 3424553) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738221977629) (lf 125356540198966) (lf 35738221977629) (lf 35738221977629)) (lf 12617996333166656798742)) (node (node (lf 10109040946669330530323) (lf 62129722499121) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 58827831861283) (lf 3260747) (lf 58827831861283) (lf 58827831861283)) (node (lf 70922862583865) (lf 131956697071716) (lf 70922862583865) (lf 70922862583865)) (lf 12839366271999406604316)) (node (node (lf 7969822190145161576596) (lf 16980484317) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1450033) (lf 3441009) (lf 1450033) (lf 1450033)) (lf 56630151028807) (lf 141302345490653)) (node (node (lf 12819112095) (lf 3416479) (lf 12819112095) (lf 12819112095)) (node (lf 104465954168982) (lf 10201735192) (lf 104465954168982) (lf 104465954168982)) (lf 6241755211) (lf 57731273498665))) (node (node (node (lf 581639) (lf 139104396091565) (lf 581639) (lf 581639)) (node (lf 127004935774371) (lf 3375413) (lf 127004935774371) (lf 127004935774371)) (node (lf 139100905971869) (lf 16644522042) (lf 139100905971869) (lf 139100905971869)) (lf 5973401625)) (node (node (lf 99516339658901) (lf 141303419363505) (lf 99516339658901) (lf 99516339658901)) (node (lf 1053944578930204834) (lf 3359063) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 141300197744801) (lf 2064632) (lf 141300197744801) (lf 141300197744801)) (lf 69825498701915)) (node (node (lf 120407194837147) (lf 14093884494345342271550) (lf 120407194837147) (lf 120407194837147)) (node (lf 132503030849705) (lf 3383707) (lf 132503030849705) (lf 132503030849705)) (lf 1035945575462789254) (lf 6913040483)) (node (node (lf 53330676293657) (lf 3162383) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115288719541) (lf 102264782405656) (lf 106115288719541) (lf 106115288719541)) (lf 14832738501) (lf 136904835915977))) (node (node (node (lf 368669) (lf 69826438324327) (lf 368669) (lf 368669)) (node (lf 57727649128485) (lf 3440955) (lf 57727649128485) (lf 57727649128485)) (node (lf 69823216705567) (lf 123158724870216) (lf 69823216705567) (lf 69823216705567)) (lf 136904298930329)) (node (node (lf 87421443301523) (lf 811059) (lf 87421443301523) (lf 87421443301523)) (node (lf 12684992683) (lf 3408225) (lf 12684992683) (lf 12684992683)) (lf 5033746499) (lf 140202833862875)) (node (node (lf 2214830101) (lf 141304359002361) (lf 2214830101) (lf 2214830101)) (node (lf 3691405347) (lf 13422862408) (lf 3691405347) (lf 3691405347)) (lf 128106595147913) (lf 59930430971941)) (node (node (lf 8265006124671624741008) (lf 3473689) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 136902151184553) (lf 105564391079976) (lf 136902151184553) (lf 136902151184553)) (lf 53331750412361) (lf 9150634525732254580904))) (node (node (node (lf 95668115996806) (lf 131407411994799) (lf 95668115996806) (lf 95668115996806)) (node (lf 128105521160357) (lf 3490115) (lf 128105521160357) (lf 128105521160357)) (node (lf 140200551866551) (lf 139652339056726) (lf 140200551866551) (lf 140200551866551)) (lf 122610379350171)) (node (node (lf 31337759301653) (lf 17249018073) (lf 31337759301653) (lf 31337759301653)) (node (lf 7449468971) (lf 3506535) (lf 7449468971) (lf 7449468971)) (lf 6778593349) (lf 53332690051153)) (node (node (lf 14832607389) (lf 141303956250817) (lf 14832607389) (lf 14832607389)) (node (lf 11363464596172608667668) (lf 12214255623) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 58829979639883) (lf 108203214755541699262988326)) (node (node (lf 29139809902627) (lf 3244321) (lf 29139809902627) (lf 29139809902627)) (node (lf 11584834533905444192282) (lf 117659824472116) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1080987069898621072) (lf 131407546245323)))) (node (node (node (node (lf 873787397950718084) (lf 139104396091627) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56627600613411) (lf 3162411) (lf 56627600613411) (lf 56627600613411)) (node (lf 106115557187757) (lf 16644489270) (lf 106115557187757) (lf 106115557187757)) (lf 12618104422856248573974)) (node (node (lf 84672462880915) (lf 111225898279995991999184944) (lf 84672462880915) (lf 84672462880915)) (node (lf 102816082665643) (lf 3490125) (lf 102816082665643) (lf 102816082665643)) (node (lf 96716463925156082222497824) (lf 128658296356966) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 139103053766861)) (node (node (lf 1269787) (lf 2089087) (lf 1269787) (lf 1269787)) (node (lf 35737416605737) (lf 3359091) (lf 35737416605737) (lf 35737416605737)) (lf 56630687883331) (lf 123710025113761)) (node (node (lf 14966579355) (lf 3547567) (lf 14966579355) (lf 14966579355)) (node (lf 1515577) (lf 12482723857) (lf 1515577) (lf 1515577)) (lf 7315529805) (lf 62129454227529))) (node (node (node (lf 1630343) (lf 9298226494919463764140) (lf 1630343) (lf 1630343)) (node (lf 100617059360931) (lf 3506485) (lf 100617059360931) (lf 100617059360931)) (node (lf 1564735) (lf 117660629778496) (lf 1564735) (lf 1564735)) (lf 6510288969)) (node (node (lf 30238247673875) (lf 132507057660081) (lf 30238247673875) (lf 30238247673875)) (node (lf 3020251173) (lf 3490135) (lf 3020251173) (lf 3020251173)) (lf 141300197728417) (lf 53332690001951)) (node (node (lf 120407194820755) (lf 140203773386943) (lf 120407194820755) (lf 120407194820755)) (node (lf 132504104607917) (lf 3506559) (lf 132504104607917) (lf 132504104607917)) (lf 57729259987013) (lf 7181492323)) (node (node (lf 88521357631641) (lf 3293455) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115288719529) (lf 119856968712216) (lf 106115288719529) (lf 106115288719529)) (lf 5436465227) (lf 132506789388489))) (node (node (node (lf 1417361) (lf 69826438324271) (lf 1417361) (lf 1417361)) (node (lf 89464347826477860678582308) (lf 3277119) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 96114251522628260181950494) (lf 131954818023496) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 1117015867454570648)) (node (node (lf 118208171548823) (lf 2039989) (lf 118208171548823) (lf 118208171548823)) (node (lf 15906250925) (lf 3514795) (lf 15906250925) (lf 15906250925)) (lf 13356277955) (lf 140202833862815)) (node (node (lf 6241361941) (lf 141304358969585) (lf 6241361941) (lf 6241361941)) (node (lf 1482805) (lf 15301910628) (lf 1482805) (lf 1482805)) (lf 128107668971721) (lf 13134568226422340206628)) (node (node (lf 3422855203) (lf 3195163) (lf 3422855203) (lf 3422855203)) (node (lf 9150449853405433594024) (lf 123156577386536) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 62127843418185) (lf 61030211084331))) (node (node (node (lf 663569) (lf 1080995317913796782) (lf 663569) (lf 663569)) (node (lf 6789194545579406164104) (lf 3211591) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 140200551833759) (lf 16644784218) (lf 140200551833759) (lf 140200551833759)) (lf 999920078253801626)) (node (node (lf 101715094462613) (lf 16711884985) (lf 101715094462613) (lf 101715094462613)) (node (lf 91277957943850287122169894) (lf 3391851) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 125907571876035) (lf 53332690018337)) (node (node (lf 2214846487) (lf 9482770506746634698944) (lf 2214846487) (lf 2214846487)) (node (lf 31339772796951) (lf 13422878792) (lf 31339772796951) (lf 31339772796951)) (lf 12175328519692063703115) (lf 131407277777063)) (node (node (lf 55528357437477) (lf 3457315) (lf 55528357437477) (lf 55528357437477)) (node (lf 104466222637226) (lf 126455917625396) (lf 104466222637226) (lf 104466222637226)) (lf 6241689621) (lf 130857723322570))))) (node (node (node (node (node (lf 548899) (lf 1941613) (lf 548899) (lf 548899)) (node (lf 95119098552483) (lf 3326245) (lf 95119098552483) (lf 95119098552483)) (node (lf 1548349) (lf 139650057355316) (lf 1548349) (lf 1548349)) (lf 1531274456746983444)) (node (node (lf 1204243) (lf 62129856946281) (lf 1204243) (lf 1204243)) (node (lf 8560118009301034107016) (lf 3424585) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 9371810785588483047582) (lf 128657893703776) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 6510321755)) (node (node (lf 119309428007063) (lf 1153058409375531192) (lf 119309428007063) (lf 119309428007063)) (node (lf 11745452199) (lf 3309933) (lf 11745452199) (lf 11745452199)) (lf 1026930679425286276) (lf 106390194929471084095537232)) (node (node (lf 6375596059) (lf 3195139) (lf 6375596059) (lf 6375596059)) (node (lf 93696104730989123407855638) (lf 15301927012) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 129207314784459) (lf 1071984270166769830))) (node (node (node (lf 1122437) (lf 130307900350637) (lf 1122437) (lf 1122437)) (node (lf 56628540137507) (lf 3375405) (lf 56628540137507) (lf 56628540137507)) (node (lf 139100906021045) (lf 117660227125306) (lf 139100906021045) (lf 139100906021045)) (lf 122060287959190)) (node (node (lf 3556941843) (lf 132507192107241) (lf 3556941843) (lf 3556941843)) (node (lf 102816082649251) (lf 3342673) (lf 102816082649251) (lf 102816082649251)) (node (lf 96718788228420168508112928) (lf 131957099724906) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 1008927827197264028)) (node (node (lf 50031738740763) (lf 69826975096895) (lf 50031738740763) (lf 50031738740763)) (node (lf 91882494582086001678942224) (lf 3539315) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 98531217821735768159698950) (lf 123709622460577)) (node (node (lf 1318945) (lf 3293449) (lf 1318945) (lf 1318945)) (node (lf 35737953558553) (lf 2031633) (lf 35737953558553) (lf 35737953558553)) (lf 14027432139) (lf 132506789404901))) (node (node (node (lf 79791760605864921497911300) (lf 62129856929871) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486285992611741450374) (lf 3473719) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 35738356211759) (lf 128655746220096) (lf 35738356211759) (lf 35738356211759)) (lf 136904298930391)) (node (node (lf 30238650327059) (lf 9445818464107210014896) (lf 30238650327059) (lf 30238650327059)) (node (lf 7315267629) (lf 3490139) (lf 7315267629) (lf 7315267629)) (lf 9445602264933595480224) (lf 52232909938719)) (node (node (lf 981886983952629915) (lf 140203706269886) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8855301943827497287824) (lf 11275378728) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 128106595147973) (lf 106993846205060452603936802)) (node (node (lf 106113677893785) (lf 3162391) (lf 106113677893785) (lf 106113677893785)) (node (lf 136901614297241) (lf 131951596797976) (lf 136901614297241) (lf 136901614297241)) (lf 6375989323) (lf 136905372803273))) (node (node (node (lf 385055) (lf 132507192090855) (lf 385055) (lf 385055)) (node (lf 97318121824421) (lf 3440961) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115691372719) (lf 123159664394326) (lf 106115691372719) (lf 106115691372719)) (lf 1558297154291458122)) (node (node (lf 118209782210711) (lf 8523800679) (lf 118209782210711) (lf 118209782210711)) (node (lf 1433647) (lf 3457381) (lf 1433647) (lf 1433647)) (lf 4899512387) (lf 1144037465621479638)) (node (node (lf 12684861595) (lf 141304358772929) (lf 12684861595) (lf 12684861595)) (node (lf 29140480991253) (lf 2064389) (lf 29140480991253) (lf 29140480991253)) (lf 8560262138234951729288) (lf 128108474179749)) (node (node (lf 6644129827) (lf 3391773) (lf 6644129827) (lf 6644129827)) (node (lf 34638710399019) (lf 16644374568) (lf 34638710399019) (lf 34638710399019)) (lf 123709085556937) (lf 61030076604459)))) (node (node (node (node (lf 1597573) (lf 59930565189677) (lf 1597573) (lf 1597573)) (node (lf 6641602578041397330052) (lf 3309863) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 33539064504365) (lf 117659958689846) (lf 33539064504365) (lf 33539064504365)) (lf 52232641372183)) (node (node (lf 1812127763) (lf 62129856913457) (lf 1812127763) (lf 1812127763)) (node (lf 58827831877675) (lf 3162443) (lf 58827831877675) (lf 58827831877675)) (node (lf 70922862583869) (lf 139653010145376) (lf 70922862583869) (lf 70922862583869)) (lf 6241869853)) (node (node (lf 119309428072601) (lf 141304224653533) (lf 119309428072601) (lf 119309428072601)) (node (lf 16040452263) (lf 3342703) (lf 16040452263) (lf 16040452263)) (lf 47833655337027) (lf 106390194929471083827036192)) (node (node (lf 86441664369572614550798358) (lf 3293443) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 105015777091735) (lf 2031751) (lf 105015777091735) (lf 105015777091735)) (lf 1679437) (lf 1908841))) (node (node (node (lf 73735) (lf 132507057823949) (lf 73735) (lf 73735)) (node (lf 88859811120685952352403462) (lf 3211569) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 139101174472877) (lf 126456320278586) (lf 139101174472877) (lf 139101174472877)) (lf 1777753)) (node (node (lf 3557007381) (lf 132507192074449) (lf 3557007381) (lf 3557007381)) (node (lf 837765199746654370) (lf 3473749) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 106115691389089) (lf 16644964464) (lf 106115691389089) (lf 106115691389089)) (lf 1826911)) (node (node (lf 10404369013426501156891) (lf 14093889002893308837950) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 106114751783085) (lf 3219847) (lf 106114751783085) (lf 106114751783085)) (lf 127008023044291) (lf 9445746397716005126304)) (node (node (lf 35736342732825) (lf 3260685) (lf 35736342732825) (lf 35736342732825)) (node (lf 31339638497305) (lf 92369177608216) (lf 31339638497305) (lf 31339638497305)) (lf 14027432133) (lf 136905372803303))) (node (node (node (lf 7379454313395251101828) (lf 62129856897071) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26940786663461) (lf 3309881) (lf 26940786663461) (lf 26940786663461)) (node (lf 69823350956063) (lf 139650862661696) (lf 69823350956063) (lf 69823350956063)) (lf 136903762043033)) (node (node (lf 84022336846697872777953286) (lf 9445818463007429755056) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 90673421238059478307651620) (lf 3318163) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 4765294659) (lf 69825364418591)) (node (node (lf 2214830107) (lf 70927023611969) (lf 2214830107) (lf 2214830107)) (node (lf 3557187619) (lf 12214902838) (lf 3557187619) (lf 3557187619)) (lf 114912455614601) (lf 59930162520133)) (node (node (lf 7084274890716363292816) (lf 3375385) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 136901614280873) (lf 98967321215016) (lf 136901614280873) (lf 136901614280873)) (lf 7449862223) (lf 9150666052579048063176))) (node (node (node (lf 1302663) (lf 132507192058031) (lf 1302663) (lf 1302663)) (node (lf 128104984289447) (lf 3359043) (lf 128104984289447) (lf 128104984289447)) (node (lf 140200686117023) (lf 131955757547606) (lf 140200686117023) (lf 140200686117023)) (lf 1558296054712582170)) (node (node (lf 7896026205551422750854) (lf 7986798647) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7449485359) (lf 3408231) (lf 7449485359) (lf 7449485359)) (lf 6778560579) (lf 1144036915530088606)) (node (node (lf 14832378013) (lf 141304224686273) (lf 14832378013) (lf 14832378013)) (node (lf 11363464596172608782356) (lf 11275395112) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 50032947060803) (lf 108203214782563847118798918)) (node (node (lf 11476983971) (lf 3522847) (lf 11476983971) (lf 11476983971)) (node (lf 11584834534455804051482) (lf 102266661453876) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1008921229187940496) (lf 13355938164705535279146)))) (node (node (node (node (lf 1335443) (lf 13429720636300764741676) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855876) (lf 3457321) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11658630518499585654812) (lf 126456051843126) (lf 11658630518499585654812) (lf 11658630518499585654812)) (lf 12618104422856315822102)) (node (node (lf 10134659219) (lf 70926084153425) (lf 10134659219) (lf 10134659219)) (node (lf 10994520702001000833058) (lf 3293515) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 35738356162593) (lf 16644866148) (lf 35738356162593) (lf 35738356162593)) (lf 123709890977997)) (node (node (lf 7969822186296669536392) (lf 16980484285) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35737416622121) (lf 3457393) (lf 35737416622121) (lf 35737416622121)) (lf 56630687899719) (lf 123710025212065)) (node (node (lf 14966595743) (lf 3449251) (lf 14966595743) (lf 14966595743)) (node (lf 101167352037526) (lf 12080021521) (lf 101167352037526) (lf 101167352037526)) (lf 7315497035) (lf 62129454243913))) (node (node (node (lf 1122439) (lf 9298240007368016167116) (lf 1122439) (lf 1122439)) (node (lf 100617059377319) (lf 3391797) (lf 100617059377319) (lf 100617059377319)) (node (lf 7084401006900703232156) (lf 16912957498) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 53332287348809)) (node (node (lf 810733704834072708) (lf 132507191877809) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1053944579064422562) (lf 3408215) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 106115557171377) (lf 17047683198) (lf 106115557171377) (lf 106115557171377)) (lf 53332690034719)) (node (node (lf 120407060603027) (lf 141304358887647) (lf 120407060603027) (lf 120407060603027)) (node (lf 132504104607919) (lf 3408255) (lf 132504104607919) (lf 132504104607919)) (lf 1035945575395639430) (lf 7181475939)) (node (node (lf 87045020344130017658339344) (lf 3211535) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 101717107974313) (lf 105563317338136) (lf 101717107974313) (lf 101717107974313)) (lf 15906480325) (lf 136904835915945))) (node (node (node (lf 630813) (lf 61030076833871) (lf 630813) (lf 630813)) (node (lf 31338833158153) (lf 3522875) (lf 31338833158153) (lf 31338833158153)) (node (lf 69823216672815) (lf 125357748158536) (lf 69823216672815) (lf 69823216672815)) (lf 136903761928345)) (node (node (lf 100615582834835) (lf 203417570787378) (lf 100615582834835) (lf 100615582834835)) (node (lf 15906218155) (lf 3440993) (lf 15906218155) (lf 15906218155)) (lf 6644359235) (lf 123710025195679)) (node (node (lf 4093911069) (lf 141304359002353) (lf 4093911069) (lf 4093911069)) (node (lf 3691405331) (lf 14362386518) (lf 3691405331) (lf 3691405331)) (lf 128107132035269) (lf 57731139018789)) (node (node (lf 1335331) (lf 3490073) (lf 1335331) (lf 1335331)) (node (lf 136902151184537) (lf 109962437656616) (lf 136902151184537) (lf 136902151184537)) (lf 62127843434569) (lf 9150666052578913616040))) (node (node (node (lf 139273) (lf 140203773485231) (lf 139273) (lf 139273)) (node (lf 101716705222793) (lf 3178821) (lf 101716705222793) (lf 101716705222793)) (node (lf 140200551866543) (lf 123159932829786) (lf 140200551866543) (lf 140200551866543)) (lf 121510733373595)) (node (node (lf 84628054252200188107210772) (lf 17249018041) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228243495) (lf 3539303) (lf 4228243495) (lf 4228243495)) (lf 6778626117) (lf 70925010329693)) (node (node (lf 8117414157133615939732) (lf 141303956119745) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 101716973625493) (lf 12214919222) (lf 101716973625493) (lf 101716973625493)) (lf 58829979607107) (lf 108203214782563847118569510)) (node (node (lf 55528088969251) (lf 3277089) (lf 55528088969251) (lf 55528088969251)) (node (lf 105016045559963) (lf 119858847760436) (lf 105016045559963) (lf 105016045559963)) (lf 6241853509) (lf 131407546245291)))) (node (node (node (node (lf 73733) (lf 132507057873101) (lf 73733) (lf 73733)) (node (lf 30239724216359) (lf 3195179) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115557187741) (lf 16912924726) (lf 106115557187741) (lf 106115557187741)) (lf 122610110881991)) (node (node (lf 1220629) (lf 111225344864161882050265136) (lf 1220629) (lf 1220629)) (node (lf 129204361732267) (lf 3539279) (lf 129204361732267) (lf 129204361732267)) (node (lf 96718788228421268288241712) (lf 131956831289446) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 139103053766813)) (node (node (lf 50029859676187) (lf 70927023792239) (lf 50029859676187) (lf 50029859676187)) (node (lf 62125695672361) (lf 3391859) (lf 62125695672361) (lf 62125695672361)) (lf 56630687948871) (lf 123709890961617)) (node (node (lf 12819095703) (lf 3383707) (lf 12819095703) (lf 12819095703)) (node (lf 35737953558581) (lf 13422362641) (lf 35737953558581) (lf 35737953558581)) (lf 6241755205) (lf 62129454227497))) (node (node (node (lf 1122313) (lf 9298240007367613317292) (lf 1122313) (lf 1122313)) (node (lf 127005338427555) (lf 3522869) (lf 127005338427555) (lf 127005338427555)) (node (lf 35738356244535) (lf 119859653066816) (lf 35738356244535) (lf 35738356244535)) (lf 6510288921)) (node (node (lf 47830433718291) (lf 141303419314385) (lf 47830433718291) (lf 47830433718291)) (node (lf 4094009387) (lf 3539287) (lf 4094009387) (lf 4094009387)) (lf 141300197630113) (lf 69825498701903)) (node (node (lf 120409073901723) (lf 140754603065566) (lf 120409073901723) (lf 120409073901723)) (node (lf 132504104607913) (lf 3539327) (lf 132504104607913) (lf 132504104607913)) (lf 99135754527527676485877828) (lf 6913024067)) (node (node (lf 123705863954589) (lf 3326223) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115288719513) (lf 123155503644696) (lf 106115288719513) (lf 106115288719513)) (lf 5436465223) (lf 132506789388457))) (node (node (node (lf 1417373) (lf 69826438291535) (lf 1417373) (lf 1417373)) (node (lf 89464347790445215167578120) (lf 3309887) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 106115691405495) (lf 16644636744) (lf 106115691405495) (lf 106115691405495)) (lf 1117012018962432152)) (node (node (lf 118209782161559) (lf 2072805) (lf 118209782161559) (lf 118209782161559)) (node (lf 12684992677) (lf 3195235) (lf 12684992677) (lf 12684992677)) (lf 13624713411) (lf 140202699612375)) (node (node (lf 6241624093) (lf 141304358969569) (lf 6241624093) (lf 6241624093)) (node (lf 31339638579237) (lf 15704563818) (lf 31339638579237) (lf 31339638579237)) (lf 128107132035209) (lf 13134550210374361710628)) (node (node (lf 2886000675) (lf 3244315) (lf 2886000675) (lf 2886000675)) (node (lf 9150449853405433594008) (lf 125355600674856) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 62128917192781) (lf 59930565173323))) (node (node (node (lf 1187977) (lf 1144046262788374702) (lf 1187977) (lf 1187977)) (node (lf 8560118009301034123428) (lf 3227975) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7084410014100092207262) (lf 16913219674) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 122060556427418)) (node (node (lf 101715631349911) (lf 141303956185305) (lf 101715631349911) (lf 101715631349911)) (node (lf 11879702699) (lf 3441003) (lf 11879702699) (lf 11879702699)) (lf 125907840311491) (lf 70925010329681)) (node (node (lf 4228128799) (lf 9482770504547611443392) (lf 4228128799) (lf 4228128799)) (node (lf 34638441930775) (lf 14362402902) (lf 34638441930775) (lf 34638441930775)) (lf 12175328519691929477186) (lf 128108608413863)) (node (node (lf 55528894308389) (lf 3522851) (lf 55528894308389) (lf 55528894308389)) (node (lf 104466222637210) (lf 128654940913716) (lf 104466222637210) (lf 104466222637210)) (lf 186923151458372) (lf 130857723322538))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 62129722712165) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905424130211) (lf 3162407) (lf 125905424130211) (lf 125905424130211)) (node (lf 35738222026805) (lf 102266795671606) (lf 35738222026805) (lf 35738222026805)) (lf 1761367)) (node (node (lf 1543675923) (lf 70926084202605) (lf 1543675923) (lf 1543675923)) (node (lf 1400875) (lf 3457353) (lf 1400875) (lf 1400875)) (node (lf 9371806279240076607646) (lf 131956428636256) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 53332555817037)) (node (node (lf 101715094446217) (lf 17249050861) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819226795) (lf 3342701) (lf 12819226795) (lf 12819226795)) (lf 1026932878448541828) (lf 106389051217826615441096736)) (node (node (lf 4228112407) (lf 3219847) (lf 4228112407) (lf 4228112407)) (node (lf 93696104703966975552176150) (lf 15704580202) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 129207314768067) (lf 127558852591782))) (node (node (node (lf 1220741) (lf 139104127639757) (lf 1220741) (lf 1220741)) (node (lf 56628540203047) (lf 3457325) (lf 56628540203047) (lf 56628540203047)) (node (lf 139100906021037) (lf 119859250413626) (lf 139100906021037) (lf 139100906021037)) (lf 118761685827734)) (node (node (lf 29139004497941) (lf 132507192107217) (lf 29139004497941) (lf 29139004497941)) (node (lf 129204361715875) (lf 3375445) (lf 129204361715875) (lf 129204361715875)) (node (lf 106115691421881) (lf 16644915306) (lf 106115691421881) (lf 106115691421881)) (lf 1135030266232520860)) (node (node (lf 50031738707987) (lf 69826438225983) (lf 50031738707987) (lf 50031738707987)) (node (lf 91882494649641645491191824) (lf 3252619) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 118210990497987) (lf 9445746397716005191888)) (node (node (lf 35736342749209) (lf 3178765) (lf 35736342749209) (lf 35736342749209)) (node (lf 31339772715033) (lf 2031761) (lf 31339772715033) (lf 31339772715033)) (lf 13758980293) (lf 136904835916005))) (node (node (node (lf 110512261243017) (lf 62129856929839) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486322024707362447494) (lf 3506487) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 35738356211743) (lf 131954281152576) (lf 35738356211743) (lf 35738356211743)) (lf 123709622509721)) (node (node (lf 47830836371475) (lf 8892402629997261095088) (lf 47830836371475) (lf 47830836371475)) (node (lf 4094009381) (lf 3539291) (lf 4094009381) (lf 4094009381)) (lf 9445602264933327044768) (lf 69825364451407)) (node (node (lf 981886983818403986) (lf 2105473) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8855301943827363070096) (lf 12080021509) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 110514274869385) (lf 1876069)) (node (node (lf 123705863938201) (lf 3211543) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115288703129) (lf 16644243480) (lf 106115288703129) (lf 106115288703129)) (lf 7449731147) (lf 136905372803241))) (node (node (node (lf 647199) (lf 140203907735787) (lf 647199) (lf 647199)) (node (lf 128104447402149) (lf 3473729) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115691372703) (lf 125358687682646) (lf 106115691372703) (lf 106115691372703)) (lf 12765570287955624935450)) (node (node (lf 6715326495144419672198) (lf 8523800663) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3288719403) (lf 3506533) (lf 3288719403) (lf 3288719403)) (lf 55530236715075) (lf 1008928926708973726)) (node (node (lf 14832345243) (lf 141304224751857) (lf 14832345243) (lf 14832345243)) (node (lf 33538930286613) (lf 2064517) (lf 33538930286613) (lf 33538930286613)) (lf 8560262142083443769480) (lf 1062977070777794724)) (node (node (lf 87650737709102135901454371) (lf 3440925) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 34638710399003) (lf 16912810024) (lf 34638710399003) (lf 34638710399003)) (lf 132505178579145) (lf 13355938164705535475786)))) (node (node (node (node (lf 1204359) (lf 62129722662989) (lf 1204359) (lf 1204359)) (node (lf 8412490009117514285188) (lf 3375401) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 33539064504349) (lf 119858981978166) (lf 33539064504349) (lf 33539064504349)) (lf 65427317907479)) (node (node (lf 3422740499) (lf 70926084202545) (lf 3422740499) (lf 3422740499)) (node (lf 58827026554915) (lf 3195211) (lf 58827026554915) (lf 58827026554915)) (node (lf 35738356228145) (lf 126459138850916) (lf 35738356228145) (lf 35738356228145)) (lf 6510321741)) (node (node (lf 6789122479188201341064) (lf 141304224653501) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16040583343) (lf 3375473) (lf 16040583343) (lf 16040583343)) (lf 56629748359235) (lf 106390194929469984315408416)) (node (node (lf 10805829787) (lf 3326211) (lf 10805829787) (lf 10805829787)) (node (lf 101717107859607) (lf 2064391) (lf 101717107859607) (lf 101717107859607)) (lf 5436448843) (lf 62129454243941))) (node (node (node (lf 188423) (lf 132507057823917) (lf 188423) (lf 188423)) (node (lf 96218610196643) (lf 3244337) (lf 96218610196643) (lf 96218610196643)) (node (lf 139101174472861) (lf 128655343566906) (lf 139101174472861) (lf 139101174472861)) (lf 6510288983)) (node (node (lf 83417800140907063963435012) (lf 132507192074417) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1053937981860438178) (lf 3490133) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 141300197744825) (lf 16913399920) (lf 141300197744825) (lf 141300197744825)) (lf 53332690034775)) (node (node (lf 10404369013426501148690) (lf 14093889002892771967038) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 132503030849709) (lf 3416479) (lf 132503030849709) (lf 132503030849709)) (lf 963880284776317062) (lf 9445746397715736690848)) (node (node (lf 53328528777241) (lf 3293453) (lf 53328528777241) (lf 53328528777241)) (node (lf 35737953443865) (lf 98966247473176) (lf 35737953443865) (lf 35737953443865)) (lf 14832771277) (lf 132506789404873))) (node (node (node (lf 368645) (lf 69826572574799) (lf 368645) (lf 368645)) (node (lf 26940786663433) (lf 3359035) (lf 26940786663433) (lf 26940786663433)) (node (lf 69823216705591) (lf 117661166649416) (lf 69823216705591) (lf 69823216705591)) (lf 136904298930377)) (node (node (lf 84023517438318590189256710) (lf 974947) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879686315) (lf 3342687) (lf 11879686315) (lf 11879686315)) (lf 5033730115) (lf 105784551419033653416149022)) (node (node (lf 1946378261) (lf 70926084087873) (lf 1946378261) (lf 1946378261)) (node (lf 3557187603) (lf 12482723845) (lf 3557187603) (lf 3557187603)) (lf 128107668906183) (lf 59930162520101)) (node (node (lf 8264866511433774596240) (lf 3408153) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 136901614280857) (lf 100066832859176) (lf 136901614280857) (lf 136901614280857)) (lf 100949364644900102929465414) (lf 9150666052579048063144))) (node (node (node (lf 1433735) (lf 140203907735727) (lf 1433735) (lf 1433735)) (node (lf 128105521160359) (lf 3391811) (lf 128105521160359) (lf 128105521160359)) (node (lf 105015911309487) (lf 16644751446) (lf 105015911309487) (lf 105015911309487)) (lf 1558297154224209946)) (node (node (lf 1253401) (lf 7986667575) (lf 1253401) (lf 1253401)) (node (lf 3154468903) (lf 3424615) (lf 3154468903) (lf 3154468903)) (lf 5167980613) (lf 1843297)) (node (node (lf 12684861589) (lf 141304224555201) (lf 12684861589) (lf 12684861589)) (node (lf 11363446580124630417428) (lf 12080021511) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 58829979623499) (lf 108203214782563847118798886)) (node (node (lf 93469629776035) (lf 3178785) (lf 93469629776035) (lf 93469629776035)) (node (lf 11584834534455803985946) (lf 105565196386356) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1080978823225868432) (lf 13355929156955920744490)))) (node (node (node (node (lf 1597587) (lf 13429734148748914294828) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 3506473) (lf 1368103) (lf 1368103)) (node (lf 11658617006051033448476) (lf 128655075131446) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 12618104419557713690646)) (node (node (lf 10403094675) (lf 62129454063665) (lf 10403094675) (lf 10403094675)) (node (lf 10994736874783114616866) (lf 3342667) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 70922862583841) (lf 16913301604) (lf 70922862583841) (lf 70922862583841)) (lf 139103322218715)) (node (node (lf 7969822190145161576584) (lf 16980353213) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 62125695688745) (lf 3482023) (lf 62125695688745) (lf 62125695688745)) (lf 47834057990211) (lf 123710025179345)) (node (node (lf 10671579287) (lf 3482023) (lf 10671579287) (lf 10671579287)) (node (lf 855785096552431766) (lf 12080783412) (lf 855785096552431766) (lf 855785096552431766)) (lf 5436448837) (lf 62129454243881))) (node (node (node (lf 1237127) (lf 9298240007368016167084) (lf 1237127) (lf 1237127)) (node (lf 127005338443943) (lf 3424565) (lf 127005338443943) (lf 127005338443943)) (node (lf 9298010295745849426076) (lf 139650460008506) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 53332287348761)) (node (node (lf 810733705035423876) (lf 141303419347177) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1417261) (lf 3424599) (lf 1417261) (lf 1417261)) (node (lf 106115557171361) (lf 17047715966) (lf 106115557171361) (lf 106115557171361)) (lf 53332690001999)) (node (node (lf 120409073885339) (lf 141304358887615) (lf 120409073885339) (lf 120409073885339)) (node (lf 106114751766697) (lf 3441023) (lf 106114751766697) (lf 106114751766697)) (lf 1646665) (lf 6778806339)) (node (node (lf 87046200935750735069642768) (lf 3244303) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 101717107974297) (lf 109961363914776) (lf 101717107974297) (lf 101717107974297)) (lf 15906611405) (lf 128108608430249))) (node (node (node (lf 630829) (lf 61030076833839) (lf 630829) (lf 630829)) (node (lf 57728185999397) (lf 3178813) (lf 57728185999397) (lf 57728185999397)) (node (lf 69823216672799) (lf 126457259802696) (lf 69823216672799) (lf 69823216672799)) (lf 1117015867454570696)) (node (node (lf 118207768879251) (lf 2072825) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879686309) (lf 3473761) (lf 11879686309) (lf 11879686309)) (lf 6644392003) (lf 140202833862871)) (node (node (lf 6241394717) (lf 141304359002337) (lf 6241394717) (lf 6241394717)) (node (lf 3959840803) (lf 15033475168) (lf 3959840803) (lf 3959840803)) (lf 128107668906181) (lf 59930162274341)) (node (node (lf 2617548835) (lf 3522841) (lf 2617548835) (lf 2617548835)) (node (lf 136901614182553) (lf 117659019165736) (lf 136901614182553) (lf 136901614182553)) (lf 62128917192783) (lf 1925227))) (node (node (node (lf 270353) (lf 140203773452463) (lf 270353) (lf 270353)) (node (lf 128105521225897) (lf 3342661) (lf 128105521225897) (lf 128105521225897)) (node (lf 140200551866527) (lf 125358956118106) (lf 140200551866527) (lf 140200551866527)) (lf 122610245001371)) (node (node (lf 84628054252196339615170568) (lf 16712016089) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 7449468967) (lf 3342697) (lf 7449468967) (lf 7449468967)) (lf 97926681079912863791333380) (lf 53332690051105)) (node (node (lf 1302559) (lf 141303419248833) (lf 1302559) (lf 1302559)) (node (lf 846777897163456660) (lf 12482723847) (lf 846777897163456660) (lf 846777897163456660)) (lf 12175256455500821782594) (lf 108203214782563297027211302)) (node (node (lf 55528894275619) (lf 3391779) (lf 55528894275619) (lf 55528894275619)) (node (lf 103916399583387) (lf 123157382692916) (lf 103916399583387) (lf 103916399583387)) (lf 6241853461) (lf 130307900137643)))) (node (node (node (node (lf 172037) (lf 132507057873069) (lf 172037) (lf 172037)) (node (lf 56628003282983) (lf 3244331) (lf 56628003282983) (lf 56628003282983)) (node (lf 139101174472891) (lf 139650191573046) (lf 139101174472891) (lf 139101174472891)) (lf 122610110881943)) (node (node (lf 29138736029715) (lf 111225898279995991998988336) (lf 29138736029715) (lf 29138736029715)) (node (lf 102815948431523) (lf 3178833) (lf 102815948431523) (lf 102815948431523)) (node (lf 96718788228421268288241696) (lf 16644882534) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 139103322218701)) (node (node (lf 32437539397651) (lf 70927023595583) (lf 32437539397651) (lf 32437539397651)) (node (lf 62126769446957) (lf 3424627) (lf 62126769446957) (lf 62126769446957)) (lf 98530627489893313900199942) (lf 123709890961569)) (node (node (lf 14966579351) (lf 3178761) (lf 14966579351) (lf 14966579351)) (node (lf 31339772813353) (lf 15033171985) (lf 31339772813353) (lf 31339772813353)) (lf 7315497029) (lf 57731139051561))) (node (node (node (lf 40134926082057) (lf 1957999) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875298467) (lf 3359031) (lf 127005875298467) (lf 127005875298467)) (node (lf 35738356244527) (lf 123158187999296) (lf 35738356244527) (lf 35738356244527)) (lf 5973286937)) (node (node (lf 30238650343447) (lf 132506789224625) (lf 30238650343447) (lf 30238650343447)) (node (lf 7315234859) (lf 3359067) (lf 7315234859) (lf 7315234859)) (lf 7121298999747529801888) (lf 69825498701855)) (node (node (lf 120409073868947) (lf 140754603065534) (lf 120409073868947) (lf 120409073868947)) (node (lf 7084346957107568115856) (lf 3178881) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 99135754527523827993837576) (lf 6913024035)) (node (node (lf 106113677910169) (lf 3391763) (lf 106113677910169) (lf 106113677910169)) (node (lf 136902151184567) (lf 125354526933016) (lf 136902151184567) (lf 136902151184567)) (lf 6376005711) (lf 136904835899593))) (node (node (node (lf 1679517) (lf 69826438291503) (lf 1679517) (lf 1679517)) (node (lf 89464347826474012186542088) (lf 3350935) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 106115691405487) (lf 16913072200) (lf 106115691405487) (lf 106115691405487)) (lf 1117015867454455960)) (node (node (lf 100615985488019) (lf 2072757) (lf 100615985488019) (lf 100615985488019)) (node (lf 15906218149) (lf 3375461) (lf 15906218149) (lf 15906218149)) (lf 13624729795) (lf 122610245099679)) (node (node (lf 85837127663781805736280084) (lf 141304358969537) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 31339638579221) (lf 16107217008) (lf 31339638579221) (lf 31339638579221)) (lf 8560262142083443769540) (lf 13134568224772871192612)) (node (node (lf 3422871587) (lf 3277083) (lf 3422871587) (lf 3422871587)) (node (lf 9150418326558640242840) (lf 126455112319016) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 62128917192777) (lf 59930565173291))) (node (node (node (lf 1319057) (lf 1144046262788341934) (lf 1319057) (lf 1319057)) (node (lf 8560081976655523119240) (lf 3342663) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 9371810785588751548590) (lf 139652607492186) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 120960977551514)) (node (node (lf 119307817394327) (lf 141303956185273) (lf 119307817394327) (lf 119307817394327)) (node (lf 11879702695) (lf 3457387) (lf 11879702695) (lf 11879702695)) (lf 125907840344261) (lf 53332689952801)) (node (node (lf 6375612447) (lf 9482761497348356702400) (lf 6375612447) (lf 6375612447)) (node (lf 31339772698647) (lf 15033171975) (lf 31339772698647) (lf 31339772698647)) (lf 12175328519692063694914) (lf 131407143297191)) (node (node (lf 55528894341157) (lf 3178789) (lf 55528894341157) (lf 55528894341157)) (node (lf 855787295844155546) (lf 131953475846196) (lf 855787295844155546) (lf 855787295844155546)) (lf 186923151458324) (lf 1071986469458493610))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a9c47780c3133a2acc30a4e8f9d1e0db2749c32111353a4627985fc9d1f37945194e8d908624a26f6c94d1bd9376e39a8807108625246ed875a9d1720fc49e4e8983521c324d3c0590aee2a344d34e87847e1e1a742ce431a3d3a0e2c5868094d32cf424f899b933629a2740c58b0cfd39fe429876c9cfb0d441c24e7b8bbe226273cc94f0bbe228a73bc8530edd13c627887589ceb10f41c24e738e6a202c27a8758947f28fc59989cc835b0d4446a40a7835a029c07a4cf5800e28244c2cb2d1309261e4c384ed19e939c60d88ce799ce01aa737c2c705821292736cdd90a7939ae1a483849cd31fc43f485950aed399e0d5844709453996053836c9cc702ac3004e61880e127a72fcbab11ae2e9a72ec7b70f01396e11c83989cb3269c02c4e578d5a1cb272ac0ab0bfd394e27987589ca30d3c4c049839aba1d624c0c9831301393e28a86109c9b02ac1b64e4b89e639263ac8e4795ca17f2722c06b10c226ec5668b0a9c870a3414986690cca048c09385750ade3372720c8cf03fa38ec71fcd4b0eb538f64a58443125d38ee46880ab03fa0eb41b74a8d96562a3271cc4dd0b4e141a71bc7330e6a327c4328ca69c6b0dbc1b8839b080a13226e4c5e91b9138ce1dd8e3184720a0a6b1c42f1ac538be436823d0f0538b61dd83909c5714ac62e4e2983921a843954e27927a25042368d1a9c4b1e843cb8c5d0a56327a711c5b700c61a8441d4e218b66140270fc52d1c3e1e04315886d01ca01ca70fc0190a5a1e043c3886d048538762d985069c3721b44654e19875a00fc07c4e179c2e315c3cf8bde9c2f1e443c98bd49c2b1acc63d4e138c4a15243154e11832206742624cf18d3a33c2707c469128138361e881cb022d37be328872e946b37bc51a4e0b8f5e1e0a704c21704bd381e3d888cc9c0b0cf42604e03919a0c0c4614a87962e2a1a700c2170f1537fe285878a9bfb085c1c14dfb889e36e26fcc449125537de56f8849133a2cc44994df5842e0e526f9c8671a3137c66bc89289bdf2cbc5084ded8d7237ae4748449125937a669b8610956f2ca455b4de799fa18426f2cb331565378e67989289bc30c841314ddf9a522b7a52dc1a5022d1166035845913722c2452d4ddd8a2a1db2567c9c5165627ba2e0c5bf0b8126f6567899180d626444de4ddb9ba224a26eccaeb16662a026ebc6af0cd12aa65548b2f15a537064728023003a177c3ca88491b82150a6d3cda71509265651b83ed132a294a6eac8e510ba24a26e9c13f080520b641680629433266c50c4a139652284a6e8cd4915bd373e56f875c9b9b14ac3134d43804600846a14dcb906223326e4c82d1199365e4188d969b8f21246e2c7330ed9370e39987729b83353c4954dbf88ba0e4a6dec2390f0536ee23983fc9b731ae4473892c9b6f2b845084db58a561e026d9c9291b6335245684daf8042007c00e80f906e636b66cf89ce9b57085c1cc4da9861601ca6d3c99515a933ce6798b309b4b142c3b64da39b3e298a6d0c70d0b8317044944a5794ae10526cfcb2f1469367632186249b371b443124d999a9224aa570cb2f15c1365e419806293ab2b6c4ea4d958612100a6c9c6d71281364629586288eef214c3bb4d8f947e2ccc53049d9965627626c6c1a10909362e49685cd12553626341867c936b01ac09589b513b72cb44ed4d878c22172c4944d85909e24a26c1c33d098d360621283fc942b0f0c1c94997932e28526bfc8d514662ccc58d4d7d883e0ff26bdc86b127d35e66a48a329aef08e41ca4d758046007c3004d7399b228ca4c9c99315d935c635686249adf0ecc1c94d6d8dbe18aa6b5c3c3072935a62c38680947b266c51e4d6787a60cf41414d658a56190c3134d63885a018a6b0c601133326645574d5f93262b843ae4d5d8c022b965728b171559356e3008d5986de355e5578d5595b628ea6a9ca831aa32cbc5544d4f9a922a026a6c75d1a97340c51c4d4996662cc26a3c6dd0c553516289876c9a871ccc3ae4a0b964e282a6a0cb6111ae2d9269fc3eb149f26745274d3d8042007c1b74d3b93322a2269cc51d0c2217343b64d37956e2ca459b4d358a561e1a699c9b714fb2c9c53e46c191d61b0428e86109a63142c3c34d2f93be28865848a209a5b0d241cf822106de1dcc695ca331a532ccc5754d2789e61d72692c7330eb5348e17382949a4321dc0394d1f8e6a201c3f44d1d84661ed43c34af996662be268dc30f00e534664ad893c9a2f1cd43f84d158b560b540314d138b5619fa688c29b07fd343e4aa893c9a1b032c0648d089a172914578cb1715e134261128227198b33140034d07827e19f2682c46107f9340e4cb8ae49a03030c1c24cff84420e0a67eccf3156533ee484893c99f324ec1fe4cf7930e029467ac985000d33ce4ce8aa699b7001c0ff8cda99e31a6c0314cef8852335a676c7fd10060b842d5806299d70c2c0f74ce991ae322a673c9b519cb01644d4c9871351338e420876e99c3260c05289819302001a66fc587100133760038cdb80b2260459589a699b32ccc51f4cd79052209c0314cd588320ff2669c8e9089e24aa668c52b0c45333e2798c52999b322c665c8d719113326475876c998f24244a04cc580d6261459689b4998726d40354cc189ba1fea65fc0dd0c4d32f611c87869977325464f878f195932e6637862f1911) (ReplayFast.packedGroup 6 0x3d726e3c8e51b8d029e1d580a68eef1cec3bb4f7187ae3e827aac78f1ee13d2e01d8f549e930f5c7c84ec7877a3d2a714c7931d8d38864b78e289a4300ec69040cf805e033a193c079064d0c9603c8324865301e419441b580ee06d20dcc077037106de03b81b69997255c665432380f20c8a100c0210401080e010820281a300bc06840cd805e0332115c031045508a60188228845b00c4116451f8066147a292c0330a49148e01985228a4300cc29044f7804613da2f0c07b0bc1010e00e80428083007402045e380f6178a022c01d008902be00f80ae9c3b0b447ce408181023f5a041c0831e9100ae0158e208be700ac70e45f1810617ca29ac03b0a6914be01d852e8a6700ec2994531807614c2282c02b0a09013601a804c8bdb020c2f645ef810617c205ac0830bdd009e01380b4868302041a0433f81020cfa1a2c08106890d1e0408346839b2524666407f80fe07320e9c07f03a5012601a8048809700d40254d238572348a0e7c07f039d346e01d8d1a81cf00dc07340e9806e03a2075c03701d5091e01c8246848700e412140ed806e03b2280c02b0a0102de01380b6868702041a14215805208520e8c07f03a1092601c8248848b00e412245078056141a281c02b0a0514260158508842700a4109420f8052083a108c02904210836014820c9eff01fc7bf4f9f804e3e7a792c5a71e4938e60158e389fb719143114fd991a60d4c100875a9faf0b3c1a14fd583660eac24f4fd382e61aac7e8c06108713f3e02381169f9b1cb439381cb0cb93f2e598892a9f9307142644fc79b621c3257fcb1715fd3f1629586430abd3f0e02381189a63085c6984fc18fee19fa51bcb29146d2bee5978afa9f7f05842614fbd83360ff27ddc5e90e593ee604f80f49f6f207440f80629f6b0a8c1fd49b3936601aa7d9c2d5055d3b2e28a8eca9f630be417b83829f5f115c7d6c6bf125926be02c8acd135d3eae36186108e4b1c944664fa9918a16c44654b15962a2c5c56b4fa7832a131a30cc34911de030c1d083871d4218627d2c1c9098926164c2800693530c8c02c89a914593e8e15483fa9f431f2c32a89049f3f025c0b180b49f3b07ac1094f9b808e043a7ccc1ed07f53e5e41f8f958a161e027c9cb3111353e460238655022d3e3e6b983869f1b1e1c10b83869f1723b4112873f0edd3e263e5864912093e1e42989289f0b0aac1fd4f838a4e189a7c0c6dd12893b462858ed09eff063c0b081ce9efb06943864f7b838604f40d14f7982c20ff2768c5d10ac12bae44c8ed115d53dde3e589049eeb25dc2f588ca9ee717442b3483788060fec0b28cec905f01ac4d9899e905b20bc4164835906a018441b4a79965629e27b8c73311ca21243b74f6f84720e427b6c79d1d253dae1a8844f07d93da6669892b1ecf110c6044f659eca23a44778c729ecb30344738c1e9ec7301c4778c249ec3328c4738c689ebf08fc1cc448180be017441c447f890201c423f4f5d88ae3d6e366892c9eb33b4c6694f5797b6321c6468c290642110c24e4f5588e2346a7a9c309055d3d4634f86a100c53d3e35b870d0b7a184221ac05f00c210d27a6c62f0bf93d2e23380d907253d262d885ec9c971ccc7254f4787460d447a2c43d0705392631d8e48963b2c7446a4f4391da0884788876c9b5300e46d44f4190de11d449f4f3f866621bc4654f3d984630a479dc63b1d213ce623d89409e6f0d2c1a48c069e6b13cc799c8d50eb2340c5904f3188f61b8c4a04f2f83fa3c9c7634f2d971a01ca795c19d0c553ca6399873519353a7647781ad835a3a745594db79b6e097a4c9c5150f2223544c9876c93672cac4d94f279a960daa792c4dd0b153c8e3b68ddf0eb13c8646a8e9d0c213c7e3578efa9e3b01ac06689b91612272a78dc34b06d53c662fe8ae50eb93c5e05c86169e2b11cc1cc4efb91d63bea789cef90c213c4668583829aa71e3c279853d1aa617f2787c95312793c361a48d009e170c844514f098f1e1d62555cb2915553c1e438893c95c72ca457149d19652274274fcf0716712a2674f8a889d8b1ccc3c98ec4950b2ca45424a4994d62922783caf10ed93c1600b80991d053c0e00b852d01ce18aa780c3d1097d3bfe04c83fc9dfb2554435893c9df718443b68ef995e22ae275ac6351d693bde75589289deb08cc3c14ef3907e1fea778c8431da63a32777cb3911423bb658b8b149dd71454774c5df0a7935564b5872e955f2abc6aa836c9dcf110c4954ee5900e3b7a771cde912513b8606183a51566112475083849dbf1cd43ad4edd870a34341c149b7936e01aa76dcdb10e113b664ac8e0e95b32b6c56c4ed7802e04fc7414ed59bca2b42769c89916632cc4768cb33161d3b3e43f87fa9d9b2104765c73b0ed93b261a4836a9d8f07f46924ec583fa1d72761c83f12513b0640287589d7f17f46948aa69a6734cc0354ebd8c7a06cc3844ebb81560dba75cc2210edd3ade31d8eb58bbe1c12759c22111aa1dbc4c9c99316393ac64a584491bd63abe1c18ead966e290e5948a429d572cdc577cb2915dd3aa60fe836b1a96349a753cb3b133217f2752c0dd077a045a751c0dd022d3a8655d8e9f95b6291a74ecab5165e2c7274dc8eb0a2a13cc74cc61119fa17f26f3cde70bfd37860fe8de0956723bc5594e978a16158274accfd0c292ace0618614933b)) (q (ReplayFast.packedGroup 6 0x26da567cfeb159e3fee46b8be6959f2b3c7fccfed1fef18bc6744ff596be3f8e5388b34959f318c7f68ce915270d2c3428a93156a2b4c30886150e0a1c242de8d4102f63f8c1cf83a9075a2b3c3348ac315563fbc5124acf82f6048c09381b5159e03327f1c07b0b7a00cc0fe8ff50e6e1ce47f78aa7156229ac51e86690cca3c6c09181270b1e3f8a7f7c7390e6e1ccc01985fd0bfe13cc0528fee9feb01ec0fe834b144a289c46a8ac3133228f433486650bfe2cbc78d81230b1e02ac20681b51fe7263c4fa4a938d0a0d2c6a88d9f14de29c46ba85fd0bfe2cbc33486650e661cdc39c873509e613d405680ab014a04947f886111bca2b4438287090b7606d42bc8a9313e93fc601985c31fdf14840038a7e9fdb235c6384feb91ae31f27f4c34b1aa2367c538836f1e361cdc39c80ad014a10344c08e591fcf1a3c27a85fc98eb250463a4fe58af23f864c48a9098eb32e46318cb516c232245f28b8b192a31ec6198cb318de300434288e706963f6463a8b37166a2cec5558a2514de2b647f085fe98eb30cc4738fd918920d2c34281fd174a2e2c5d38b6316c22e4463a839b077a2f1c055836f1aae17fa7f1c40d19b93f8639b87390cd21c24044814f0156260409289ef036931d64738fd906961a140fe892d1252114c2288c75075a3f7c56a8ad315562adc5128a6f0bfe184439b87390cd202242e58cc49fbf1a1438287090b8226b44fa81b5029a054c33485ff1fbb2aac5614c75925a3f7456a8ad3146e29bc63a8f1a9fbb24b4228845306961c1438485c1034a330c2618a73080a358c78d858d146629ac4fe86650e6e1cd42bc4fd988862cbc6bc892c9faf276c6614c7f94e615e263ac3e70cd12cbe2038b2e98c731fc6318c750d863192631c6b30d72318a63fcc8d18e61abc63f4faf86a20e0a5b6cb7b16d93e8614e87fe9ecf1b8c0094f2f855620da74dcb6119122e2c5d28cad178e1c2438281af035239de2ee85d719cd38760cd81429b8f06540e74d7d86120c340f74bad847a1e2a5c8cc1b18662d7c65a4b8d85563edc3fe4b899f6e1fea5c3c7af0f012e1601d80370c4d03ae0cf80ea97031cec4728e7696fb110c2278c0896f724b45af8f6696f32d7c60c8e8d182d2dd642087e696e3066c0a04b6d984237ac6034b6b8e6a1d625afc8e9089e24b25aec0710dd52d6e03686ea916f22ac45b87fa96af067c0744b55833e03b203ec79d1929013603e804c96a72d4c5e783a517592d4e1d783a31761016e00a8305055a016c0074b5181c60e4a5a6c34105b62d2616787fc968b017c0a04b43807600e43c54b338ff62c9c41e4b2383d62c8a597c34b165b0ea40fe836a965710f41d1849c9653161c2704b278ff60b544014b2191da2c82592c1b3075e1292591c2d104192c861a8843d074608841c18b1f9b1e127258ec1fb1a492c6e1a48fd8962f1e4c7974b098c623a6a56ec78f1b8d1dde472877680372d7c00d4adb96aa2b72566cb5115b52b265a68acc958b2d9c5644ac196ae2b1255fcb6315812aee5ae8abe953b2d4c55d4a9b96922a7254ccb431535297e5ad8a9881032d1452f403588ba35f2012c025006900a60148e1c80e70bf4040404d804a0132024c0250091012e012804a808701d4021404180ea0102022c0750089010e0168042808300b40204045805a0112009c01300e500460088072801f003c039401b9712006a56ecb7d00352b6e5bc801a959b2dd400d4ac99722006a562cb8100352b065c6801a957f2e1c00d4abb96f6006a54ecb7100352a6e5b5801a95332e1400d4a5f96da006a037c06f003501b6036801a807700ec00d40398072006a01ac035003500de01b801a80b3297c02c400794be001a502ca5f1409278652f89e080d72b34035498d959a263254acacd1529269656689a4935b2c244d6498f9612263a4c5cb0913152a4e5848a9293132c9c4c44a03964e280a4e4cb271391270e59389c293472c9c4d14745965a1d12547cb2d159129ce5968a8e943b2cb450e4a01965a280250dcb2b1435281e5958a06938b2cac4e24a25965228924fbcb2913ed279659489e494e32cbc58e44d9965e13624f3cb2f13cd270659789c081272cbc0494a6f965e2b02528cb2f14a127f659989fc93d72ccc4f54a6b96662afa4f1ca6b13c50636535818c937f29ac4df49b194d626c252aca6b14a9275e53589d68b472b6c2d149ed95b627b24ddcadb137529b656d8ac494532b6c55d42fb962e0bea166cb170599079e58b81e691ab2c9446a4a2796462352512cb1f11a927f658d88d493f72c8446a474595ba1d122e7ca9d0b9d168e54d85a293f32a642d144d994de13624fbca7109b127b653984d893d729b426c42fb94520bea166ca27059927a651282cc83cf27ec0f349e793ee079a4f2c9f903cd278e4fe81e6831b27b40c6415f93c6057a4e0c9e502bd26fe4f5815e937727a40af49b993ce057a049c9bf012526c64e0809280d726ec03549ad937201aa02cc9b100b126ae4d58058931f26b402c4007931e001a4c6c98d000d262e4c58006931326240034edd91da3b727cec7351e6934b64768d2c9dc323bc7704ea98f3e3aa2758c8e91d613c8e3998f229c971e447254e1f8026387a6e0c9491b8134e64758d389a1b00bc6864d0980623422781c0131e05389e01d8e269f2323a47d74f5d91d2) (ReplayFast.packedGroup 6 0x28dc83b906b069634f459e899b166a2944221840720da12741f683eb1e360db418a81d9014a04ac5c589dd13be26245109073052d420e0528600a10313cc3b04d2f825634bc14b507f8e6a31aa83ec3d5077e2ec283dc4f30c0941e60c08384a0ef10340fc8f1a84a72264129889ea0eb226c44c83171ced41ce3a08a24a0e302ac7ea8da306d941be15087fca0db101c0d5849ea0d70d2c2079069815a0db27ebcb3d13362cd45288b37146e0d2c221840707da0fac1b6849d011204ac1738fd6a0cf065426250658026003c01c5063807e150a830c80f0bba2262818c1fd0e6638a442f9030a0bf244c67887fb0ffa19d42c382cf053a0a845a1800f1c22026a82ec1fd0ec126d617989b483cf079c674cc0311ae30020f3c1e719d2322282dc8650f0133a60f38ce8a0b3295459e41e783ce415e65b903f91ae32d27f4c1fd1fd1163e342834b0c7a356481981f303f22a9c6a88a6b13fa2b4c33486650e0a048c09384d70b1e33720f3c1e7207e40da82ac6910d1e339281fd03f18fa32cc3599055125a2d7c21d844307ce30746258bc9077e406a82ac6b30d0a2d945c7834b20a72cdc59a8b3b155628945378ad9206619943348123024e049481e904791b2325a81fd03f208e1acc82550519092334a827c9d715e9413654389d2a08f411c825c8d718f541261b78d570c09411e496844308760f8c46b8b9118920f9c822cbc7208703741de839287cf1a141a583ad015640cc5538ab114d628f433483e706d941061d68d5981563564819503f86962cdc59a8b3b155629bc56c88dd11ae32545b08b8b18f61a143598a25206619a43328123024e049481ec4d71fb21cd439c8985000e27c454b81b50e16163c2dd8578a0431a3c810503b8f3e349a81cceb7178940de5f388d717c940d606e8112a06718f472a50318eba330c2cf8ce4a05f204c816c059160d3bc640385df1de140ae06e8624a05306d43875027843e086c66250258ba21c12811c68720431764382501f97ca3cf4656501d8642127280dc0dd07250986131826103ae08b253aca7914e940661108b80a02f0c8445041e783ce405646e88d9196514ee3178b3716762aac55b853b1449404655485fca01b32b44218ca6a00f294c5618e4307d536ce4248db31d6d400e317863118a5400669b89289ff31a142ff4ff793362cf2756cb5f089e0e7c1108ead1f5d3fae1a883a307053f9628a8efa9e7b0c841d4849c9a67113c1c24c278e76214c5d1ca7117072cd44944b598f4e1e02372c3171141079e37283e303cd2d1e229845119cd2b3e05c83929527049c66e4a778066114449485cb1a6614823eec07b00ee1c320f3cacf08762d1c0f38539986a235c61941e783ce14e463d8c890d5e31ba29ccfed19d21abc7f541e783ce14e464a453b95b2184479e87048a7332e46378c89180231ec5498be483cf3fe40f3428f86422c820f3cc27192e2d645ee8b8319022fe46338c771e1e1a141a581e71aa229bc53885ff0bfa199426b80a50b220a3c3088de515a21c142dd85391fca323a29ccb8316b23bf44388c9319223adc3a184f7000e29da147c6850bfa16442ff80a509ae2e0c5ac8ff71e7a170c56b8eed1fca135c41f8b59191e3bf44388c9319221d0c3ee8ff10a7622620f3c34b0d0a2e8c5c18b59156a2b4c30886150e0a1c242de817b1fee27f451389fb154e29b42ff85fd0cca02ac05284cd0a72165c27b8a75138a2a344d98981019a15e410e81f3051e079a7fbc6850e0a16f45c18b5909aa3cf45538a6b0cd21994093858f1fee3f9639f873b1fc93fde26a8b59191e3bf44388c9319223adc3a18ff09e7b13542de85ff0bfa029429c85972001309e7f68feb19d240245498ffa968f318c6138b47197232d44968b37166a2cec5558ab715b2322463d8c9518de184430a8a6f1aea1a142ff86650bfa1c143848153010e134c2c884f300f600cc8039005179a31d61a58a70984f318c6148c37169e2ddc6158bed184e3094342862f125a403459b8d5114de2adc79e8f4d0bfe19a4332853709da02b40529010968f318c7f68feb168e2d645c18c8117f23264342862f069624b459b8b3516762aac55b8a2514de2b642fe85ff0c22135433287050b2214e40529002968f3fdc63a8c05179a2fdc5a38b6f172a24b43428b37166a2cec5558ab714de2b642fe85ff0c221854332870909e613d42768153010e401a63acc75125a32345498be898eb0d2c59b8b3515562adc5128a6f1aea184467486850cca170c7f74acf98ea2504567501394d62be472187e8959f318c5678c29186e2d3c5bb8b9b18562fb46138c250d0a239c317900d1aa229bc79e85fd0bfe19a4332853709da02b405290111452379459d8ad1125a24a4384817d0b8e0be47eb8128a023184430a9005030229c4094834d201f26244ee500d985218bc4738c270d0a2e6c5bb8ab515a62cd430886150e0a1c2449689290b7a05ec17c8991135a29fc55289df201e19a45618aab1e7a17f4806853709ea21242f1500f82f602340a68128a01b309c61486851e7a17f429b84ed0a412b3e5678fed11ce402e46b8cb6959f2b3c804c8d71805401e57085c3200a29c41ab89891fe22a444d587930af2203458e50058e661ce47f84acf959e235c64b50038b86400627b8a7514f2260439f85209fff114478e4ffd9392))) (q (q (ReplayFast.packedGroup 6 0xbdc6258443214d0bde65990a905ed411682a903285ef02ac1a583ad19660bdc1b68a3b13aa28cc6a48a39132e18f48228db9125a31c435690af1c3203d462f80b90c921892857c6f7208142b604680d0a08b0eb45d58b6707c610ec2278c1d077e23641c88393192e085c05c80f5034a130c263831305b20bfc12d84370f2605cc0b28ca10cfa08fc0cf90649efb28ec4ea899914722a1c055863d007e13cc7488e190e06150a17bd0a9081a103c20280ab075a18f45b28ba9171e0d2c1b78a39146628ec4cb8d4913322b6446c8c971efa36e4496892b18e21afc35e883f2126217c42882ed05ee328465782590f5a00fc6da8c5e9efb2d945d48b8f0876114c2278451183a424c1df86bd0b823df4261503f83da0ab26d0cbe717562d945c7834b0cc240fc1cd839f075230746598c4b1b42236484e8ec7192e31c40fe86b90c5e41146dc8b37166a28dc55b8a2514a20dc430a87390e6e0fb405680a5131206044ee812aa08b2eac5b3834b08760e441c980b90c2a2ad45388733208a32827ffc4531ffd36865f3903f19660e7c60e83a918960e6c5d58b6516ce2ea45c7834b080a103c206836711b242747638c9718e21ae43178da11b722cdc55b8a250c2a1ccc05c8ca1208a0e526d0c62f0d7210ec229845109860e4c0d280b90c2a2ad45148de51aa22cec5688da1212540fe5f3834b196640fc625844321562cbc82350ab9466367c6a48db9125a31c4356864d0c4a35c406e8c1ca15307f4823503f97ce32cc1ea8bab16ca2ea45c7834b11b2325c81f909918e2193484e8905183a35c47f48a710c761ccc62f87b3194135c65208b35070a24b405c8d70a13318bc84c8db8a13b0f54326909d120940fe5b28ba9171e10ec227903f183a31c41c986b90c5e02e47f48ab50c29427676380dd0c4e0e4c1ca877d08ca427281fc43b089e406c60e45d983ce176481f50a7880e41c2850cc4d087a307a84fcaaf0bfd417e4fe8adf0eb5176646b85d917c92b3e06e8dcc8bb317641cd88d7073e0ea41d68c1b174e31245e3905f159e18b465c863b2062037462e846508ce189c293801121412b3e60d8bc7213e2b3c49650a3a1160e52567cba718362b3c23284671e5942860078abe9b9b192c6e6509f974e2d8c35c8e9518de119423380dd072a422c84ec0110489422e11f9064a0bf423c5e38ba716c6306c1a5843b1d2a40c47638393072202e406e8c6f0c2a2ad45388733193e411611f824120c940c680d8cb8959f2cdc55b8c1b178e3a548218c6f159e18527f7c991136e29fc4e480cd014a148427986009d2b1ae480d8c6e8bb3235c8458be50bb210ec229844f08a2306c74a8cb90c7a411274acc1b174e2d8c848909b213a24a441f8e951baa213c42c8c9f195a329c40d87fb0b0a358c48c869d19e2417c19d80b7077a130274ad0912136427449488dd211e2e945c58b61069626cc03589b71986283458589c91d2a28e45198a3b132e37944cc8ad9206218444fe87390e6e3fbc4c49055014a2182818cba5171601ac5858a0d18362d841a58c6f2062427c430c60113fa1cd439c87330e9208b4430831d04b5427e4d98a9f133e330c82a909321463a4438280550086178c03e889104c53a5660d908f174a2d841a5906b20ee0dbc84f90a11cb202940558c6f09ea033474a8f4ca13b306c8478ba517162e9c5b18b6106961ab435e86b900d631bc50690a1147228cc6818997149e410c5e390a3056e1034678867d0cf2046c1f882b9051a0a2c15f8ca71c5216141168d6304b624643ce909ca147330c82a9040a1430d2c1b79031815641122ecd08f21220d2c33085d90c5a32e4317863b0c7a31745e390a1125a24ac35686bf0d7a189431180dd0a1614ac60d8c9f211a1e4c399840f081a34b45d28b8b16c2188c851852b1482327c5708793206142863168b37166a290c5388733193e14ac31380b901ba0e1460d45d9a122426c496892b1b721ab435e86bf2142423c2ec8a3b13323a4462e8a3319b20d2c2ff90a398de2e945c580a501562f1c7fe864b2056306a2eccc6f211e2e945c58b61069641ac83b836f014a02ac5e390a3142229045418ffd18360374312862b0c96142c62e84f30f3e14f42ec8ce51986429617682f704b5428e8478ba517162d847f450a1974a2e2c5b0834b0d061a44347867d0236427c5198a4f07da0fcc20682f319cd427e3418ba517162d8483b8f1b20aa1014661891910b62144653909d903632b284dd08f174a2e2c5b090999fd22cd284bc9190cfa4256202811b07d9424e4d98cc31cb2415427a8604a117235c8458c4889d313a42fe508b91ae2f9484586b90d7a1afc3568661210a0d2c2218407125641c48498805211e2cbc58b8bc718de423460d8a331b3e327c06e8a4f14c618ac1f6901f0a5a046c40d88311d05424e1a58443080e41c433088d717ca4214495883f21161ae435e86bf0d5a424c78d8a331b3e293c53183ed07d6127c24e814d05e601dc1898321063632b45b08b8b178e31bc84688c91366306c72c80dd0b1a384c2f6509391ae2f94848c1fd211f237464a508d86962e2c5d2908d1466336452783851ffa02341f6508d869641ac1b680a517162e947fe908d14813ff61c28fb11ffa033a846ca5107da26d41f5508b8cc24214496908988863122843c5c10e0942166248d3d966e) (ReplayFast.packedGroup 6 0x2940c289b4849f079c1278e1517ca1bc449683e718f51bc637888618d0a31ea378c92d08861144229892916be0d2c6598c7b17162e9460d8bc7189225b46568e8d109e21248778c9f14e60b3431d8cb9159e3172166cfdf15aa2b4c5558a2514de17f433284d10b2215e2127c1e7049e1bc45f28a77075a24b4221845108a624a45af8661069618f434880ab19662d845c58ba5189225b46568e8d109e21246538cc3136e01ac4ed905514162c2c20681f9063a41dc51c8a331476265c527899910c20fc4166812b110a00048674861907e0a1c3fe882110c2325253bc929107e24b4221845108a610ec5af866106961a446598b6117162e9460d8bc7189240c44b68cad1d1a213c6538cc3135a276c82a89f521e610340fc81b518de29dc1b880a502563ffc30a8ab514a229c41f885d9050e42b253bc929109224b42298a33147637944fe8ad90c221c3426a85df14ed1bc63788be4932b415466146f19c4a2e941d686bd0d7e1ab43418661069632cc5b08b8b0cfa046c378892b214e31244b68cad10a2330c82a840d132a41da378cb8b16c21a3c34883ad0de21bcc35e892721de422482a896d081a41dc6568a39146628ec18e8eed149e27546d7889e9c57287414b4e258cc20c545d286b90d7a1afc6598b611716306c227839f19a64234203840d189241544b68cc310a232b218ac6f70d721ab4341834b178e31bc06e867d0c4a046c7cf864b009a43cc18a8c49080e0fb45278a610752127a18ac0dd077a043c259901a849f079c1f1824f17222f9418a83ad1966306c2278cd3214e31244b68cad10a241047124315974a1ae435e86bf0d5a19841a58cb316c22e2c60d8c6f089e0e7c669908d080e103c2068c4912da32b44248851193e26cc73b89ef036a0944316863b1c56188a128c70f15aa2aac52190c51ff9093e0f38315049e2f941d6892d08861144494834b0c7a02ac8248cb3171631244b68cad109e43bc1288b61075a18f4055904901de3a6c56a8aab2089093e1278be49ccb0d2c2078e64849f0eb435e86bf069618f40559049049e24ac6598b611716429c624896d195a21447128aab146e431483b906b06de07cc85850a78696429a712cb63174e294c35f86bd1c4a20fc1a588491086329c857814b081e335c814d02907d542be5c583ad0c7a02ac8248cc315aa294c5b08661069639dc3879075215d42b63fe8821192941d650e89db069607f40f98297208a0fcc553812b13fa000c3a2504980f601dc03a870f01f2274456a424f888632cc624896d195a093c820caab2065093e35e86bf08a22e2c4db89c9015618f41d686b906f2093c20781af20d626e451d90ad13aa03d2127c6ad0d7e1af42288b61171643bc35c8c6f1c4a2c4c56a8927015618f41d6834b2176273c576824e9c4b0d2c128c1f92081093e5c58b61015618f41d68ce51cee43c405c80e501ee00fc62e824f1c4a228483a82510b3e4122712cba716c61e343cb8c9f0f023a1c3c3830d20c9093e2858e250a56228464f824f0ee943c63158e2520c2423a85dc34b1aa2367c862907706de07cc85d431597ca079c18a892d088610ec8188ba5125220fc496844308a2114c21d837919662d8c5d38b8b178e31241de896d195a3a344278ca7136627bc8788aab156e43147ff901b0c2a31ba878c34b14a62b5438481b50296103c0a68cd707e240a614387fc862b1ab40f3825721ea24ac12acba504a9095e31690f11971095635c86ad06960c5451b8a8519662f1c63780dd0c4a18ac325850b18ba40a420780ad20d60dc41d4825704aa31242a0896d0bbe32b2814c315196628dc81490c7965e423a814c3150d7231bc5e386ad01ba18943258c5d0c56142c5c58b6119662aac8628a850d7a1afc330834b20523124569896d14a232b44288e250bbe330c29e89db09de04ac672840d07d90c5641f86b90d5a0d2c5298315081e0fac1f68cb3178e31bc143811b01ba19f4340862b121a1a6c26f87fd0b150c565e38ad514ca294c35e86bf0cc20d2c8148407075212741f683151716330c4ed812b218e355c86250298d7231bc35e86bf0d5a0374312864b19662e2c6248c5d12da32b442885df136640a286bcc4921ae2f1a818cc4920622f1a87ac6b9178e31bc879c43b20360ef484450f18c4a03745e3502993de40a2372c8510dc943be2298451198543b61a88d32a1d716942f64b97972e003c009801115352da62bc8a9700b22da400350e98302023409550e78e661e4c3ae50e583f241dc1628a3504c5438e0088080a1c3004455f50df810e185286ec33b1199436e4298c9ea1b327c466181b50ba7174c3864fb98fbe0a5a6d7c451089e114c1a586bd0d721bdc4d68cc31b5e277c4e58ce5057e0fc409590ad1f71435e1de8e94a1ab07cc66e50d3811a1852868c1e10459433e116825aa19b06d47a74d3f9a7e28ca865c0ad06e14326326902aa18f0d2c835836d014a04aa862c0a50bfd430e57889fa9b0f1b2c6c350c18b96184285fc6cb1bd2375285ec29707e13a5621d8e94a0630ef481850bba162421e35e9086a16326cc8588cc283cf079c67450b986b2260285bc73517f942d6279853ea1671ebc6da50b19cb213a44c24da194e6330a4c3c5d913fa1d741ab89868bb31ce439b898485ef1ae430a41e7999a0d2c0f385d917ce32dc6d08bc9075a)) (q (ReplayFast.packedGroup 6 0x41dc78d83ed07d624b40f9cd8b125607cc0c282f31986210c715440d875a39321f3c85d0a263a7c6ea42cd80f639da12acde5150109461d590a6849f019c7fd80670696079c46b8b8f1752093c6258443080e0ea48538bc904a21acc35f86bd0d7231c4855853b0c9a41ac60e8fd719a635c452886f084a33f64823424f96ca2e3c1a5824f18fa1acc34290530d0a1acc4b98caf09122ea45c7834b125a2d7c4948e8d0876114c22883e7183a095441f884f109226446508a9720ea3854166424f92e632bc5b28ba9171e094459b8aab13a22bbc12786ad0d7231c42068c5f0c7614945e4853b183a0e7c84d45258c7602ac70c86f7206510364b98caf0c92188c285852b19422b74823424f96762b6459c8eed166a294459b8ab7148612245b28ba9171e0d2c2928bc907aa1034127804d18be18ec2ef87a11d6e4084450870d0d220c5c18e81a519ca4364229817b0c2a31c4326811701ba40c460e424f87aa2adc521834b0e8a093c65088d9192e1ccc538424f86961ecc46c8f3d192e07f43ce8ddb195221cc81e8c710c5e093a81ecacf1b9a40f460e424f97562d945b38ba9171e184484c850b073e1e1c60e823f049d1d1655b843b089e307480d8c71072618bc05c8614881b2f245b28ba9171e0d2c41f884f10a2210c4248ca919421d1479e804d18be18ec2ef8eb720421c3434881a51fde05ec0bc861507da0fcc638840d050e19344d78803022e288c2c380d7052e07545624f3d8f663ffc3c08c710a163a5631786108e8b21246508851109e20fc5e48ba9171e10ec229844f136630744f7901b20ea31c462f862f1e79149659b8a3706960eb405590a906dd09463308973195e12245b28ba9171e0d2c3a286ad0d7e1af435c8c710a4a2f2429d864d183a188c227839f19a642ac428884920ee41ac6618ca11cee41547f7852b04a2385631d8c5e8a4b1ae463886bd0d7e25cc6578b6517522e3c31e8e15125620fc42888431092330c4c88ca114fe3ffc62f85df0f4214945418d9f14a23a52292c03f0a493ffe3d98db49c2b18f405583ad0d7231c435e86bf0d5a25cc6578b6517522e3c1a58451124e43bc7ff8c5f0bbe1e8470a4fff91b2192464b862303fa142c295836f194237d651c8af115b91d164b98caf09122d945d48b8f069624b45af89291d1a10ec2298451183a095441f884f1092330c4d68ca113ea41d462f863b1bea2f2480d8c711e7a2b545558ab7144a18543088fff09aa1d1283acbab16ce1ecc3c087830a5208fc1208ac520ca037c1c9503d817240c61cf83849fe729ec28f4fe989aa148279ec5df0e1a42b40da4525a0c6150427285249d2b02ac1d6834b20d641dc83a836e9c2b3a543d085df0c7a02ac1d68ad51626228418e90550e1e06bc85d8ce5150638526fac7a10bbe00fc31e83ad1252213c8778df51d2b28dc5428d331c2b13bc8314df58f42177c56a8b131d6e415418e90e5114534f63248cd09a670eb4732907719c933de2218a5b880e3cf24dac443125914ee35686b9219231c218ad0310cf109561df89691839093e763906480cf32241278b3715de079c5f28cb30a760e6c1cf83a9075a306c6248bc712da019c35686b91c2a3a5418a8c6f04ae0952033ccad00ce0d2c64f8b35214629c2033cb8b16c22f9459d8ad9166a29bc1a5806718f61a14538908d1369019e3b48bc7189219847f48cb9166e2aac033858f8d220a2e05685fe80cf2f1c5d28b8b16c22f9459d8ad9166a294459b8ab7146e0d2c63786110c2a29c426a80b90b1e019c4ed90e914b610340fc83f106e20a2c67b4a5ba0aa3fca2c7c5370bbe013432b8a5b0e1914ee1278ba517162d846598be516762b6459a8a6f166e28dc1a5906b0a76385463d86850b1e29c44dac6650cd2049c092903d211d14ee1278b3703ce2f946598a43069614ec35686b918de42445e38d3d0c76095c62e8c1b1a66113c4da83829a7b079c127834b17ca32cc59b8661210a25b429d9091178e1ae46378d3d174a2e2c5b08aef2136306c18a90d704ab09546fa8fe981ba0ef45d38b6320363b1c7f4509b8d7a1afc51b906b20ee290c555834b089e0e0c10c821d1986415486290b09d5b14b455f453b97ca1984842896d195a2cdc577834b0a76327c7568849183642445e38df51972426a6fac3bd195a2f9464f879701ba37d4851c733211d37d66fa876e8a772f94330908512da32b459b8a43069642445e3853b0c7632e46998c5c8a772f1c5f286611a7a421459b8a3720d641dc5d28ba716c62d8459d8ad9156e290c1a5853b18ba3adc2ef90550e1a27c40da817708a605ec1c28c1b077a1854637901b01ba3fa623290a28a772f1c3b486611a7a2cdc51b906b20ee2e945c58b6114862cd41a585371a6631bc7f48b37156e2cd4308853b14e2415426a806793e229ec0338520a1232cdc51b80ab21220dba699cdcd159e34ca846c6892119433665387351929019e59d8ad9166e2adc03390cc9fe71c24382817b036a17747f94d33817234cc60d50af88863f562038fd4a15b177c75a81570e19423609186688b2719a42c9866ea09300fc29f5031833619fa7f7c1b51fbf26b44fa4e9b8e1a16643844e2584821e2a6d7c56b0ff52c2e11d839094ef294453149b58442327a127c24f19111d167f780010e8922163d48db48de30d2c1b683ed07d6) (ReplayFast.packedGroup 6 0x1cd439b857e951f25d446c8c970f3a2d945d48b8f06961bbc8268a39146628ec6818d4913fa26644ea908921061ccc39c8737198632844c28a8f014a42445e481cb07aa1cac48286830f6617fc865c63118bd424605286331caa02f484880f4a09b1e740fe8b6517522e3c1a5836f21a202ac66190ef1792072c872831683732d945d48b8f0dde18b432986450c9e2f246388c5f203e02ac36686cb166e420c66189ad13ea413451d899913aa395470c8157037141363d080ab075a41ac69981b90bb613bc70c904d20c542460ab8692937b1e7477246cf937a1b3a676c7351d512d3612e8b4d11ae32bc6768c4aa03f00fc05583ad06962aac4e88a37144a180407b836f1cca41dc27784d1017a435280ec4df0a5d3fde05a873099db0ea47fb4b4d84ba0d2c4b388d711b2325c0fe8b4d0c5a194c3278bc9203a317a5a6cfb911b2325c3ce81fd16ca2ea45c7897506962d3459b8b3515c628dc55b908914e21cdc39c8ced2122013462f839b075a0e7c5e48c1d0396045c75280b918e218c430a4ced83fa2d945d48b8f0e661cdc39c8ca121221ecc1cd8904969b2eac5b3897507c624b45af89291d1a10ec60e883f109232a41df8ca1072209045a684c70982072421b82d319d93b960fe8ee4a03b0eb40558d5b89e6356a7dcc8d7195d097612e8be49ddf1b648324b919ba23a3229fc09d0c01097612e9031069640720f9c1f31fbd097612e8eef195a32cc026834b12ce14fc62e87a1219631bc5c888dd192a1f540fe8fb9194e210c39a8d271d522b7c57c8d491a3e0f944954fb998ba13cc1a587a1219631bc5d28b8b174e2d8c5b086ad203e31ec36490d90d8e43c451c8a331a06293c6a489fd21124174841892b0e7220446618b47143a103c0918fb907e143c60fe8ba517162d841a5836f21a202ac66190ef178e0c5c0e5864721cb174439750d983fa2e945c58b61107e17344248851193e1e0c10b8cc321a228e4681899720ba435e445825aa1a307f41a5907720d60dbc67280a521121764867cd0313f5407e34b901f0cf21cb42c281c91ac6335c48c50cb8d5a181c3618c7b0d2e423c7e685d1203e329c4218735100e27ec7768898a03f407c33c50c783fa097a856c07b00f22282841c451207b21444954f5783960ef4261453f92ce01348418c6f1722317446e8c9503fa1e845d28b8b16c213cc29f8b3715c628dc8448f571a4d2e461d6839f178e3a9460d453f98ba1e84026834b12ce0f8c4948b91107e21247528c9f178e40f41d6803f015618fc285836f0a7e34ec51d508398ba237464a81fd0f422e945c58b61069618c42799083166e2b8c5558a37144a422482e860121321cdc39c881119c1420e62e84f30c622e945c58b61069624b4494845308a220fc424884f1986327c81e850b0c223c8455a85d91aa2420a7abc7370e724242752c1cb0c8e3a9212ec25d1eae32ca12eceef0696259c12e86ad195a32cc8568c6f0c86237464a86230a1614ac64f873321862b7285dcb11113142a67108697214e42a433e50ad974e2d8c35686c318f61a5c84781fd215a19445e383ad01560dbc51989fd0e6a1ccc6538c9f0cfa19e42c285871ac6246466b87f302c204d4099872d157e15245d68010a15b07f45d38b631c421cac39381cb0bca2f1c6b183ad015624641b78cd7146642ae653873513f942a60e181410132366a851c9b3133e010a6edc73b14e109767778cad196614dc1a5896707c6376c5e381cb0ca2428c59b8b3915c6284c51b8eed04ba2892853c6970da21caa851cba716c624b44948e8d172210ec41f8ca7077a130c263842f19da0bf45a6425d84ba1d1c847509b80b22a9212ecbc703962e945c58ba716c62d841a586ef192a01f40fe87370e661ce4844909107360e7c84c909b19ca39644d08a091542260402180a51c6a0dc4189840504ba130c116843b00d2178418b509b856e0c744088f511146174439850998696103c8655091869641dc835836f19c3338472c508989ea203c82e4ddb86960eb46ed90911259376e1d6834b1bb6424449450858e6a414e40387589bb7113c2288453174a2e2c5b083ad069620fc4218849109e327c87789b711ba287450580ab192a01f40fe836f147228cc6818997149e376c8298c6f0a561e2c10b825b111641743ad84f50e7217645a38297023e103c1f850539bca18cc30a80bd130d3bbe1a589671dde40c480ed053203a32b283ac68b0bf9414e8188cad1fee312281ec78111ba1f527fbc4431fbe3fdc496501f8b0a02d27abd089203e367c5318f56a0630ea4624501fa18e312280ed08917162e946248f57080e07ce5328a6314c228dc5288d4920ee3c6c1f681f307d53f7e203901c9faf190c6684f579892101c80f4eef92de32ca18bc851062e3bba73bcab71556185407885fe92cf259c60188d71ced3bbe777892a9e7b203c4514e9f875e06cc2514e7792ce3002715c8111135385639f821b0edd376e18e881103f6096c868875a973f13742d3850292cf019c65b88d712cd2dfe4088969934626aa12ac2550a79259e0338cb48e8b17742cf88988e831d044c445258a1a1842127c1b102b61c220f3c087019d019e0f38067049e149464546f19fbe06da29dca3706d914965ed8b9f16fe0d2c1f1896912ce30fc6438443080e0ea47ab8a6514c6298451b8a511a92)))) (q (q (q (ReplayFast.packedGroup 6 0x28be5058a2ea387224c2524e57834a395a8e0c633156546fe19091bd8bbe22828ddc41103f20daa8dcc47507f546de208836b236b0b0424e51b393c6104414c51b1814a26c28d7c7b10f0546b61a4839d222f10f488b51ab8552100a8d4c6210ac1469e4b48040a34b17243b651a3860a1ff28d0c6470c49467e505822aa33b0aa4401519b861e12128ccc2a908ea100a8cbc8ef06920e7422380cb070941a62099068a32b1b2c28886109cc30e7421e8e60a327210c495519189da2622854c98521512abe0558633155e395283dc63f20f5463e3198e550d8626727bec0ab1ef946364b987c51209356e0fe8d5aa317090c3c1518984861e2a8c3c859136546164cf80ab0085460e0448128a3030fec18282ae817f23a422b80bf070945fe359892d0cd210ec8bec11b07f9105620a8a59931e2962702c96d1c0945ee3998f20a2f30e148bbcd7306d934ce3298d32a2eb28948035173899e15da8b8ca49070d45b646b8abe895b29f4290400d895a1caa005c0cb0c290026006800b001245b455f516f827a1a043fc8402a2db0034005800911ae2b1287ec79d21f945ae2319169883e0fea8b3c8410e763aca8b2c303068141b6220906ca2c7114c7d6516192b2389a8afc6af1d6905562518155093945764ab893c82af165c2cc85fc82a7057424f815702a617fa0aec15d02b217fa8adc64b0c4945661e88dc6a2af0c647d8889a9c9b1b2c726515586620c428a9c1cb0e561cb432880b4a2a31b4c4a0514f8d5e44828a6c23508ca0e5a8a5c7f707fd452615487fca28f11241c1514590ca42ca8a1cd5114e21d342fe514186de1d5c302513f88d235ea89ec7810f0e21b4121513b8e6e1ce44c04f7d83fa3df41b7513986422caa89bc51519931cec6644e8f8c6602ac7478ab29dc318cc770513583fa1e7419090f914ca1272899c8ef1a0144c6317912f836639545548708a25b13cc0fe8f18a2571ecc297512989ea13b466e4cfd8c5e2acc67e9032a24f03640875125833211f2891c19503a144864a78eb49c9f23ac7274cc99082332276fc1ff1dbd447e02f805d1075447647586171df21dca2a0cdd90a81446e3e28568a233146c28e8cc4886710c42198062a22f0e1488aca4911a9444e3198e62a22318cc055910f955e1802886c5eb0acd442e26d8534a21317ac398510787fa0b4c201510585de077414a51038f3a1cd4421875922033db487fcae1162143f639a90cf1dc943ee1c2901f088e26ca87ccae3146e43de3ad90f591a60daa879c94b1c7a2cc47b650f1832a01fa872c47307f52e865d08011001e2b0286cc67d0d0205cc2d48062a1ab1ce41a68a2499b707dc66d50d18e720d3453850b592ca364a855c19701cd42a62e4904d8316330a80fc38505ea0e1a04fc09f069e0db27e6c7c31eaf011c2b24ce38e76338a6f8c011002600da699c1cb02312eae3638dd4974f14043b34b6790ca1e0a5b1c443089e06e41a5896716c6235c60e8c4b16ce10145d3862d0ca6193c5e48c5f0156103451d89990c0213cc8234ba792e20efc48288d90f5a1f1464b8ca118be07f42798733219e439a5b3c8d712e2113c60e844318960efc5d58b6516ce2ea45c7843b069642a426184c1075a06940e4833b00c616340558ba70c5a19143278c7118be407c70c8afd166e273c6a88d9f0c021034699836f09e60f9487781f1192e413436590b4974f02ac1d683bf120a23643e28c9718be07f431f8e191b5a0dba5cecd4b21cd2d8e0dc89671be23d5c65984050c5a110c227843b069625ac5b18ba7183631246b1869f0bd220c446e8c9503fa2e745e386510c8e072c1de8ec718ba31bc7e684c707260e4427986ad066a02e430a8ab515c2439c8458c9e973b18b420680ab146628ec4cc89fd0c021ccc71b84f3193e230c3d78c5c80eb01ec03a854317393d5e7ab8cb2a09b201440c90d119513d5e221844f08760d2c4b58b63174e306c6248f57178e0eb405588dd192a07f41b78a33209a25ac48c881b2155434642c89290b8a1fb2826c71f098a0cec7a84df18886113c21d81b90696259c5b18ba7196631244b5904d080a358c34f85e910621c9c39886ad0972072c4648bc7107e37c4206504d92d6306c5d38b631eae2f1c1d680ab11ba413464a89131ea207f419d836f098a28cc39189fd1c6e232285ec5e90e6142d64948dd5107e32843d2878111861d9c2f585e909b61402826c96b1cbe24646cb81c9209942a660e8c4b179225dc7ab509186762322826c4c511761cc281ac6d121513fee0ec82bb052d393642785111dc526ee09189ba969b0bfc547c2d9068109761de9034837309740dc8ffa930f18042d1c999144d0c5e18c849c83e70eac72641b984ba0d2c4b38b4d0372235c5c78ba9195e312c2218407075207ca0dcc6ad0696122446b8caf0372236464b81fd0f3a0c5c63886230a16168c5e483ad01560dbc51c8a8715e22b74650852b18be00fc31f90b48b4725d40e583d50e561cbc48285af0a9602d22bfc54509b6140a18bc975091206e446c8c970f3a07f45d58b6516ce2ea45c786ad06961b3436586c318fa2a3c1d68bc903961cac39786830d321a542e88063056e0c5c50e857f081e426451c8a331a06293c6a489fd130e3b948418739023e42f218bccc321de0c5a2bfc79d14e63394407908909ea2b7c57389fd0b46) (ReplayFast.packedGroup 6 0x1243198e3b015628ec903899918be1804271856525e611ec1c58d210f054bce72f8941127e34843bf92f1833e0e62977cc1d11ae306a51ac8df1802237464a81fd12aa242c65683fd00fa0c84619825b146a2cba976cbe50472327a975c3c507822f926d4ce5f1b514ba60089064a5cf32dc0bf8c70a5cb275c55852e3887624aa970c44f1f5d3b261ce8ec8a5bf239435c851524c314f49308a809ce306ac73852dd8d723a3296dc47307214b6606e83b7072926564268994a5af005c0a052d58c9615a2969c0ab07420db2968c6bd1ba94b3e2249238a2e30d2452cd17115e9105e52c84169b4b36942b052cd85561ff2965cd510bf94b261188390a58f00540134e7d887a39f287bcae11b3e43da175c49f094a0bac19252c58f9615a2961c349070d2c3639c81d70eb5218e586886299eb33d411452c188d238b2705c86b1c154afe7558930a57b1e7c01f83af03660c842ef870d15aa2b5c5098a851dda098c83187571cf14aee07491d0a217446c88585668ba71af42e952b999ca268402152b78e661dba95ac21503dd4ace1e280e882ff18bc0bf52b190223962957c8e908921ccc3c9822124f61dba956cb37156e18527e5c8431f963db2955c285050607a410952a9929a1acc6f552a789be14c26f6cab7166e37b2952d05513414a8e3618e4ea54300540a0529f925a4a760c38614a5371b3466150d98632436294cc1ed08054a5e5098262a52b03043668614a5270eec7b750c18b9a43026c3cde51a92361a948cb37125116fe2df85cd11314a3e0f88d249a031124680528d8b0e19e265ec7ab19794a2e3c5878104de1f5224cc4991cf1470e8e1870ca5130b1424e5287873209bc1c95285827e1002941c3bb0725426e84d85e2a5032a842f14e538f36394a93fc13f0cfd49f62ef84f3113243fc3ac527b9d5624aa93cc39f162d49de5388a411a0149d67cc8242a4e7142c82d52718232045c04a80eca4df1d74469836ea4db159c8858568a4d728341145269867a2312933c42f19ad38fe3cf81fd1c7e2cba932c8070fcd47461ca91d107252cae472892a94ef10f41a88b2b14ee0faa211c2ab10011086210842300c52c364c88b0c99d71fcc16f8ceb106d498e175903ca4c33794308525f883a04dc0ba525d869e337283ec3c920fa2fac72ac6331ca93a1639a8a2515862bf4742525b94da2cea7e2c30f10f938760b28e1c9ddf18e47f24e53900e394a5ccc5b702e6018a442c16102851e262f587af173214ac3218fc5110a496c77785070b6a1e2492486d90e520644314478990da1e2417f88c6a4b722145cc87af0a56190c2f58fc51dde17ca442cb990f5e14ac32185eb1dde159c442878710da492436c862901b60384024823300493bbe00c87810c461e1c4368eeea4b329bc3328669125a171c0c18089029e0be44d689b71986277c4c485d902520d5c538525795c628dc87a875ca4ab1ec4929c2370f0549462368940a49f2564926c877249711ac49f52499732004400780131591491e4b6833d119949166258c351e8a3072921c5eb12ee1cc2920c02300421d8291ec783247a1e0291fc529007548f6294823f007538062278cd3070620fc700523b8c5e02b491b8aa90bfd2e4e5c980110026003c54c517b869223bc8bd523986920e741c152238bba1a3c911523783621a443844b218642253c59050d9863e339a004c00921b110ce00484329ddf00247774df1801237c2845c009211541960049064971b00245c64f2f80123cba037c00900dd2d6e0048b5a971300245c4406d801201b201bc009006d00e60048038970b00245c2403b801200ea5a1c009168520b6004882c9ea300247a84837801220da7dbc0091f6d388e0048e229b2f00246cb4d638012358a678c00919e134560048d1480c700240314cd78012335a677c00919dd48d605581b3240a03e4822923393420112918c83f0fcd48be0b9816707fd48b63618928a45705940a042b5856a0b8a168c2d1055948a60b484c4a44f05b40e7504d8b7e4132912c6cd089a24c2911c6b90e09336e27a84ed19b5487e17a90a883eb1ccc90e81f5214a487a910c6170b9218520facd25163a07d290fd0271986096c1628ce4a14b087c852876e9caf185472b80f4a43b07ec0fac1f519b9057630081fd243213b41b7837311a60d3c0ae875b13120b2c4d5521b877611747b7521983ee0d341b7521787760e5a90ac0ab240d484e3e38904a42311a485a514990e64522907c871127d48364aa893ea417065c07452098f6236f2903c79f09e635746ad5205882207fc1b952038d5e1842900c6df0c4947fe298862aa3fb02e41cc51fb818247ea0c6c125088206328fdc6c50c2947e618d81fb04b536ae6d5876ea3ef101c8fac34b162d47ce0728398a347468c122516da2da2b128d1c30d2345356e0fe8d5b11a6349a273c4e70e6e1d728f8c217050147be4608284a3db1b0c30a51eb836603d28f4c83f0ff9479e3288560a3cb02e421d8392a3c71b0c49651e192aa25028efc6af0c29447628a911c85ef1ab44a0417f91ce0bda0bec17d02fe24b28eec3010685476e4a288ab128147661de80dd1b7d475e06e86471b35475603880e8a3a723944b351d1861609128e7c3bd039612fa8e6c2450731472e234893ea38f0bd48e351c983be075c1b551c785d212728e2c35514e1)) (q (ReplayFast.packedGroup 6 0x3cdc1ce840725fe2f240559177a2ee44ca97fc7330ca61cac34192ff18be1454318879109e63afc3b652ff8e663d245f38d7f165d4bf646b92eb18e2257446c8c970e662ea45b288db18061ab40d092f905ca11ac23c847518964bbc61a8f37073a46b420388d514e2030c06580c9147a2ad45e48b2f1e362f9c0fb8f712232317c3188610a5f7235c9758c7112ba328446c8c970e662ea45b288db1806348449f8941107e1ab436d92dd1dde4bbc1a492f910de21d46578ca90f1e201c7ce8f3313f629c462f84ed1a062bc455a876d1c524adc5f3851d1a1a3dc430a863317914be672f80110026003c5624eef9cbe1ab446b8c711942236464b873307220e641e188fb11f20f145f3804917922d5c3c98eef002e317c29a92f58aca159c2d68506a5d725749758d929a43235c690814d18e23284476925518394bae72f86450dae189449e8623252b067468d52559cbe11ec23c8da90022004c0078b851be223ec1ca4d21829a234446c88d711b647ec4768d2112ba257c47a9295128a4bac64b8c711916300c60e8c4b0dba495480d8c7d046a2f243428be7075e07f46ac52f3808e0a12975c8ed25d54a5669088f311ea23b446b8935252a4b74975c39125dd4ba60238282a5bb0c34932529598e2307493ec0e50c49348646b8d2118e1499672f92e89a43250449f88ed11b2235c46d925510ea21bc1868c97180630746548caf0f1e0e4440383c3078a34845f352559cbe1b8c7b38011001e492401c8037073147ee46b8ca09c030d447004b6386b62d8a8b3c79722cd06e612581b89efb0eb47be5103900e440a8fbc91b23f5019e1ad8066984f23946134d01874a3402747c3491d1d3c364a491f69dbf0e847864e7f901a3b7a353c8e51cfd1a8e351805f0d4d38064748e00a387253c8e14b6384962d8a90ec79b24f9459e4769166a26b0ea489a41b9923606e26adc79f1ab53df63cf8f7ca417008490e4cdb8042336a88cc0332231440e4a591029cef18cc73b51fb86b606e2033c91b00cd095e31e8256a04f00c48134d8791ce361a680c8e71a013a3e1d08e8e9fdf01dc7f751f791ce4b728f6c73524c9478e4739294a28f23a48a34f0d91de3c328ddc3a923ed46564739194a29b18cc8fd5137875246ea844c79d211142be4a690aea04318ec8104b1d8f262c727f8c4d31fe1401626b90049cff1cec73f50ab8f2a44da729c7351ca52cae4298b2aa0cb21b492a504d91ce478a81fc8e723d901ee03d904c9dcb21c43c54ccb87764532566c305207d0b460f582d0955f02648554a359cbe004400780131599053647588ef25de053451a88d911ae236c64b8ca11806332c2348aaf1895332e72f88d711b6300c46c8c9707260e447b78241047e2f9c665887110d641946548caf01b2201c3ce8d219c822f22665ce5f128a067c8324aaf91a2233c23d847908e630d42038aaf17ce0ea47548c5f0f664bdc72f8d211b521e1a557ce5f04721ed49054a359cbe053447792ef11d6327c65988dd11be30045578c5d1996312451a843b08f611cc619913f1c1632b47728be50f6e482e6de8d210f0d3b962038c9511a2233c0fe8b2f00fa28e45198d03149e3b943ad83eb194e201414388710ff944fe23d8da8946b23bc977814d11d6327c6598ccb18922abc46f8c0111ba181c1c98391042e4bb481892f325f628d40778eff8132482a665ce5f249e11a476c83930722067c8454aaf9cbe32cc46f8c0111ba32544758c9f029a23bc97788cf155e07f43cf8d2715d2286451e8e3b178e332c763924f08d2422c1c84ccb91ba325446f8c0103fa31248188b2f186611cc96d92f3042e255412d832119592abe72f8cb311ba325427988df180223ac64f814d11de4bbc5f292ed1ede0e5496d847b08d211e46198c49080e2abc5e380d51be12abe46883ab2221053647792ef11d6181c97a8c9f1966237446f8c951802053462e863125f210145578be525da4bac1dd8c49080e30cc23983fd0732065c77f80e8955f237464a8c5d09e6237c600839b119e07f489f879f1a4e0ef45738ae1189234ec5888407186611cc979894712aa332c65685df064214f4450850b107e4a2a0a6c8df1802237464a8b6111d6327c5d2839b11a2233c29b8aaf03fa44fc07783bd18924bec21d8473071630cc7058407165e32b451c8a331b3e01f41908d03132e293c531849b0eb6422413183ed029a204495c52fb91ba325446f8c0103fa23ac64f860725e6251c4ab8955120e242c6448cb9195a01f419092fb147228cc68189971bca3b9412d8ca7042e21c41cc878b128a02e428586ad0c254bee5b08ba511a22cbc8dd906918660ff497d8ca7229221c44a2819b25ed4bee19081fd100e3b945748ae114322c441318f0b008617744b452f3992a07f4468893f241e20fc4358ca7195a01f47728adf15d22be451e8d1f06d62cbc143840507f630ca89fc24b11be300446e8c9507c22f1c23489591c76483c89f8a39194e32b4681807d1dc92abe72f88df180223ac64f839b11a22f9497692eb07761edc5e38c490f0e1e0c690847b25e60e644ab89351212242c0cb8c8907fa19f46198c7b080e1a1455752f98736234446784f31d5244449758bc6a5ef397c007801300222d0a97ace5f073623bc97788eb11b2235c1dc88f5078623ec47c83c5192e32846018be71792) (ReplayFast.packedGroup 6 0x1b8c97c8c7d0d0a3d5c1c9862725de142c1a4912f179227f45688a6114663adc62f91eb195220dc61a8b2f1cc22f9c0d28f48a3d7430c766512f8c7a44ba7abc685017218847ab91c3979218f483ed03325ca45d27abc78f0e66406c9778349235a30d441b8ca91082201c90e91671e66317c5f384e31ead378635688d911ae325c657878f1896322c39988db180631c4317825518be41f405c819f0c2a2ad455c8abd156e2b846a88d9f132e275c4cd8ad5246e45d45e4927923d637840d281d102d61c240b083fd0bf630d43ac8407238549e61ce83a9183a2f9c1c8823525f137868f5809d1f8604645f3803d1bc147ae0cf8c710c5e2ea45c78b650bfe180490c92050d1e13b40ae8e5917ce260497c808501da46ce11a8390a2eb02ac1d591eaa0fb235c46c8c97191632bc3568c4b17522e3c5b288db18060e4c44592ee83a707440e98169008e045241bce5f055220da777c16f0871222e1ce83490c5e1e3c399917b11aa27ec5388e850a3a146c51e8af1156a10f422284470c2a26dc03580c91a1a262451192b703ee21048d9836a851f235c97d8c8b1942236464b873317522e3c46d8c031a420a3c445893f128220fc43786ad24f24be4638819f032a1b840cd862f18fa1a145848c5f20fa3bbc46a8a27147a266481985ff1e9a43145e4809d015a336c32a836b0736044a777c8d725f2066c0cf88db18060d241a58c1d186a3bbc1c983c3080607b4122507d880a0ff461a84070696312c5388a2709862ad44cc83bf07aa41f45598bc89117235c46d8c0311164c148ba9307189545d698284071e7f30d470ec47525f1222e46d88d71806236464b87331916222c9778349087638746548f3f127a20fc18792f902ee11b40ce819918960e748ba8c710c4a18ac32686490a162f2462f80ab0f220db4695876ca2eb0e741a4873317522e3c5b2862f1d0a235451386af0d6e28f4524899918fa3b24834836d070619f40fb81ff014a089c34190b09e7f1ccc0d092f90d5a0d2421d8ba9171e2d947a0846b186a312c1ce8e8518e21b7463e868522e93a163178f2111aa147428d8a491db9387646c88d7192e222c97788db180637cc0d092f91e8211ac6258df30342219c1a4873309120e7423e83070ffa201458b8be70f8e3cfc0418f71179202ac6bf836c9117235c23d847925f10a3e46b92fb1916236c6018ca11a4232bc70e828f183a4c34742888b08d211cc97f488b91ae328497d8c8b195e3874690828f183a4c3474284051516222c46d8c03127e250441f8eef25f209140cf8f99072630d41df92fca61b0f0c986893f12820e441c9819f25b94c3654588d724ab11ec97c4e8591ae348465092fb191632bc70e828f183a236c60188d9192e2f9c742843b08d211cc6258c35129e0ea47efcb2f1b463f7a742c8d911ae325c46d8c0317ce07f470e8d2119424bec6458caf051e3074545888b0f1e24fc4a0883f1dde4be410b8245033e066c95b81ed07262bb4201839b1b3e3c6c61a4a8b88f239b2445d255127e21d493c428f91b2235c64b878f0e66236c6018349051e31c47428a8b17ce08841cf81fd162e0dac51c899715e2096c445876e9d0b236c46b8c031d0a49e497c930588da11dc97fcc4b080e30d2742c8751d0a24fc61a846b25fb101c6254a8b91ae236464b88db18060a3c63892fd10ea3a1449f8c3508d62a2c62552fd91b6235c60188d9192e49e497c846d08ee312c5458c34a4f3235c4a086e325f13a1623a8e6d90ea24fa545c94f073a1ccc21e8251179219347b88c5f0c7613cc2ef8a8b0a16189c05c91ac95171e3c399853d15062a045458ae11a52266c3ac876d11161272147c78f0e6618bc7428941127a10ec41f830f25f211b423b8c4b186a253c51f840717920a3c5f38f7118be145427985df1cda1db2742c62f06921ccc35691bb0a3a146c74289faa1af0f542614e858d5a095462f862f0f1e1ccc5d48b651a06265c5788e85156618545e48d0d1ee21dbc5f3839f03fa435c7144e858c5e2ea45b28ab5157a35445248e85087624fc41f8875256e4be40bb86e11a1231f434290c49d0b0d245d48b8f16ca3b7476f839f1d0946ee1a48f209d0b4bf45f342558c5e1e3c28a84f30bbe09547274e1d91b2235c64b8ca1195e1e3c97d8c8b0e66236c6018d21195221044038e85127e2504356887b06120c341818e1d18e23bbc31792ef1df649e428a91bb18bd49e646b88db180610141fd8c35080e3a746258bc907aa13028ddc3491d1e2f247b8927917cd38764a086dd18fa46ec1a4834b183a30d41cc90e50806038c70e51bb8d0a27ec5138d0313324c148198bc89d0b236446b8c97195e32a4650884125f6322c5d48b8f16ca236c6018d2123764bbc1a492ff18e24c2c49e86ad0dba068463e92f90d0a11d47428c34a6170c3c43d530988da4c1e23592f8a5ff0d2421d873311aa27ec5248d031dbe4c145e44a3f873a18bc1a480c3015606cc8998a3f01e946ee21d880710821ccc2348473189630d44a791bb243a09445f38c5f25fb3dc45e452fb91ae3284690895d25f64bf449e830f25fe4be2982c9bd1ca64c0e5f38f7118bd4c061a480c3015618cc1d091331482291c6a889d5145217fc3418e56a5ff257497e893d107e10ec46b92eb18e2236c60188d9192e11b423d819d032611dc62592ef186a))) (q (q (ReplayFast.packedGroup 6 0x3a009ce5f00253d9e72f8f66905b397c4164f4b9cbe3d2a7a8ce5f1ea13ede72f8fb69c3f397c70f4e239cbe388a6cbce5f1b2d389e72f8e269ac7397c6b14cf19cbe33c268ace5f1a29012672f80488097397c0254d1b9cbe346a031ce5f00c5335e72f8cd699df397c67753a991ae32bc5e48c5f18962f9c32a9212a74f40549d2cc9711ae3252470d0091802238464a53a39cbe0fec1fe82a3026e018a9d0ce5f12b2118c49f891907f60ff44a083090b9619cc0078142a73f397c932800f0026004401d87849c1736a47054ea387823a8a9cec2dd04252cb64688b2ca7370f0480d409f8756027a870ce5f00264382796ce5f0dc23cb29ccc98519ca0d3489b5397927e4b741cc53959962112462340eb8c4203aa84dc72b0e5e16bc05a44219cbe1082127c705049e426a9c9ce5f0f66158c2af865500914e4672f8cd70ff94a56311862b0c96039a871ce5f00c633c42c08678a14b397c00990e29f7b397c1ca8787252a1e0a6dbc6811a8e19e452bc16725f9172e0d08fbc891736dc8734387873e088447687930e6607f43ae8adf15d234a466c8a19147a4adc3b98383070e429412d836b06de172c0c382c3091605644d98a56a71f0c34121538d802e0054283806104254e2e31a8e4ea7133aac95b52bf91ca212495f8f54a70f252c2248930a70b20043fd8309055938ae18f8e2aa7070c1c156538195e22ce442488e712921ae4494521387a625cc909537f89be16229bece5f0b0a018c34c81330cf926c63da8782814733944c280a3023e26c269ac7b71a694dee0718398a6f3081c6be537790ee251297ec19725f94dd635f8cc2a6e306849b853738f521e0a9b8c1990cf94dbe0b0872ca6db04dc200536b8f924ba29b4c97724d14d9e50389fe963739644d589b314062c6c8ab536583961cba9b1d105143639628c1c66d0cca06148c153618f9223329afc32f11914d764a0935b8e2a13129acc33b09914d5e0d0872ca6ab397c46288c3067617a47a88d631231402646d9008a6a703840365351833a026a9a7c8050ba2230a885d10b1cbe09d4024534d87ae3f0a9a5c44f06a20e229a4c0d300d94d1e47b88f10e4d4d1609d8f5f00d94d0e1df9341833e06841c9533f859e0cfa99ec8f9098d4cee11a8e2ca6731924953533784660a0299ac0e10276026a98dc4f326354cce1208782a663113c997ca71265b2cd4499532b834236a43c1515583d2455410a532985ba0fea675ce5f0b0e161409b813f00c633ac037532790a64aba722cd4914d624b4494866505f2171c7225325847a07ba991c5870a5d4c8672f87c50bd6193c8c6872707aa0f4c024931fa236159c26d85f2a63b13cc28a931b8f223c8a98cc6311c954c5e3e2864f0abd4c565f6835117d54c4e2d4858aa62318bc35787049ceb0e7473a530f985607f45e8530d873a0ea45e75307833a11f2982c6810cf2059c0a052ff80ba1aaa97ec09902814bee72f8941252a24f2779cc571dd31e6c279863b1dd13a563c8878f18b5378672f800f1be127ae3998f088a8f151c2a685b8851f348446c88d711b6325c6508c0316ca2e3c5d492fb19160a3c4a3895f12b623c44798c4b195e1e3c6f08e9518fa3bcc62f863b09e6177c4f58c710c46142c953853d0cf22a0c34192ca9de7235c97d828f12b634846508de11916251c47888f312be312c6578e9518fa470c46c8f3f192e236c2af85691de6137c29a862525fe19f40cb809925f2009497e805f00c2050421c9296a5fb065c97c80990b1621d44a292fd08ea20f402e8140a5ff23cc31288d712be312c4ad89471916236c60188d90b521aac2c5805d107a4bf449b88750ff248bc97c8c3501ca036c203834b25de2f241ce843d20e14bf64a287fd033a0c1c97c4ef39896322c60186810cf21a0c7e981670d5616dc77986250a4e065c04c92f90282009494bc47524f30a941fd4ef38a1632843c7873318e214d42659279154e34a4664876d1de632a293cc62f007a1e3c3998ba9171e2d9481985ff1e9a43145e480ad19b6011c5f383210752098c5078d291bca1dcc3088d390d76409a8e1d1ad0d0219e40b385af0d5546b62d285ee93d718bc3c787330a2a13cc2ef853d1aa62a0c54086830d221a3c5708d510cf21d74300856b03ee07fc05289eb19b93cfe71c86810cf2059c2d986aa9d2b236446b8c970f1e236c60186851d2a188c638862f0d5e2c248988c5f17923cfc5538aad1aa237946818ad323be1c2438280b9034a17447a4855f17ce138c7624f3fa2622f2491d862f17522e3c7a690c509c6336c2b2855f007a011c2e88be70e0a0c841d4929715a93a56342878f0e662ea45c7850b1d2a307479f8c710c5e1abc91d8efb0c222ad455b8ae11aa22b547a690c50e0a336c4448d249e7f1a14312902b0172470a74ac50b0f1e1ccc1a491eb19523a544a29279235a1abc79f51ad8e660d2493c843b073a2ea45c78b6525fa3cfe6388625017246b479f52fd8d0a1e3c399862f1df618444258ab5157a35445248f4d1dbb13b476e5279833a1894638862f0d5e3c8274ac50b0d0a20fc43a876d25f22bb45798d51145240cc5e48e950d5e31c47abc0db0c493a567ab86251d2a31c27abc0b901b6186c6384de191b2235c64b895b195e1e3c4af8c4b11e623d4478894719161ccc46d8c030d5a24e449a8de10dba) (ReplayFast.packedGroup 6 0x32cc3d987cb292a236c61a8c97195232bc60e8be718060d4487e4097812e522a9d8ce390cfe19e48b38071297a1ab421d84e30f1a32cc3d987cb1e5232dc9d886d11ec252cca6153b1a98a402461a93b11941533e4738c6ea2cf01c4a5e847919661ecc3e59166a99b32bc625894f1915532e52a88d4a2cf30d46548ca1195e30745f3835122cd532603894bd0f8a32caa63c099155e522c08c54c5996e32bc4a48c8aa9573ca4a5554c3925a530659b8ae3295352a464b54bf91a223945ef8c8f18ae2fec6418f7d178152f62828509002e2d12a5dc5550b5a1422a5cc5ad119152de2a284db0a0952d665b94b3995e252c62554ab992e52ac65b5495a92a307c4768ca2a963187429754a786423102a3ed4a7192d4ad64748c1a8a030064a3e92b50eca5294a588011027a068433d8f250b0a0aac28087fd0f521eec43f54b1861652be15281eea94b11d423b8010a56b51f400c84e30a0e38e4282805f00c2108c2ab85590cf206840088da9054a117c23a94a50f961f14a5688df256952b665b8c9719522f9c65791031895524ea498caea95724b459b8ae329531d64a53cca9100e32baa52c1a1002211bc23a845f054a36a435680151966237c01381ef042a09cc3e494a501da04546008cb5189231bc60d8bc706923b82a52c6d10cfe25f41fa8918a9470fd433f54a1996a32b464a8be5194e527e8818c48a93b327464d9103188551f63b1947ca937259c6195499861e0c1c3fe549783723002a3ec0190a0e38e402f947ca927524ca4ac8e511d23052a49c8d117d2328c6559167183d52464bb88c89d3f1d647998ae906a2266c6048c11179e3a7c5d8547da8fa523e0d081990cf551f600a947ca91b259c61a548b82c6050231acc5d18de18d46445489822a045c0b48026a90f1cec3b75485a8fe31baa41cc31188e2ffc6438251178951ae3dc946aa903155c2a28622a8ff23ac64f547d828219faa3dc8db28e1518e6488c67191e315428a86a69ec3518c7b08c72a8ef3ca4a3b90dba1b6329aa3cc7c50f721412a3bc92b28eb2cdc57194738eba3252a35cc5f28d632baa38cc97171e2ea46508be7183a300c1c3c349070d51be65b8c710d72322aa36ccb118da1ae4643546b996e31c46548c8b19424e048554f6191ca3d82a34ccaf196e31c46548c971916201c3ac94679ba23c32794cf2919221cec64754659d1e2f22a31c8eb1ec1518663786b91911517e19b82e2a8bb37443ac545b91be32caa2cc9191965515e71c867897732ee4317863317792ee6632863d177131a6a2b88ef11da31a2a2bcc0d11d63052a2acc1b11de31baa29c7630a0d51462148062a89f04dc0b78400a89b34241c150e1801e4382a25c5b70ff5512603185851711511e3fe881d1f6e10849b65445833a065c201544386161212a20c197013203b29a5c8e9269550fe40387351e6550f628a853d1a76289a21bc05f00c210da9b2c97726c950ee10f88570edd42f64bb90bca87316b42d98730a86f1cec8f55435866211942635433867a1ec4141543189e64b2aa17ccf1085a1a7434b803508ba04f426084c5077a073aa16c8691bc150ae46488c305fa0b3c3de833e9bdf17ac6f7542990e225128d3c7810f161eac1214a5d836206cc8d3445b94ba116aa13c7ab0f052a4e0918a92a79f14ac9e754258616090aa11ce390ac550863719264a83f1b5c77e541d81aa0f82a0dc8cf03fa1d6aa0cc9bd100e4402a0bc19b0806172c16982aea79709041cc93cb0c422eb2a0ac6852065504e06e9411877a0e5aa07c86f24195036025827aa81711e423d8012a81308d41cb54038782500aa03d3df0f15037e23d80df073150163108398a80711eca00c0d9072d46be43591aea7ff161c3fd53f78a5a00ea9e5d3fd07324dec9e593f7006d4ff623d91f2a7f70f0402681109e973d2c237847125ed4fe696e8786a7d7119c23293eaa7ef14b43c553f588ba0ff29f9cd6312314fc64038e40a7df0c0446453ed9bc20e529f5c01127bd4fa64398de0a7cf21b46f053e59196230c16d833e9407280c4d553e38dc603943bf862a815302a416653e18b0e4e121dac3b51edd4f7e29693dd801e00ea9edc16b00fd2b6e009800f00222b6a9ecc3b51aed422e120908aa7af26cc4cf8044a7ab0a0c14082d706854f4e1da91b2a7a31e0c12092f6a79f1edc3c253cd848211e41c853cb90ee37829e4c04d0cae04527b3cf670c554df6239894485771b549be420383ae0bbc15d8202882b33f40618ebb1d1e1a44347917503fe10529e3c8e71e414f1617f8340a7870f4c26084c3066e05b4031518790b6461a9e0c7b1248d4d9e33e8679026e1614031420384564d9c1014da3893a368c1b553bf878a0f0c0244fb5884e3ed29dec9571b2543c639890f10e4d404634284f320224c4274fc94f1d3d3bde4298ef717013a7e1908e9ea7772cbc3998d7ea77314bc3c342a7854e00429dbc7b70a5d4ed63c587830f5214ba9d9c877127d4ec64728066a75f22f4395441d883a106c03153ad8852109c03153ab8ade339a944c45d07210b2e1659288a36b0b1c8da526787460d4c10c914690c321846444e5f9cbe499a5ccce5f1731458672f91608013397c00444339cbe10ca6f8ce5f1be1427672f909ca117397c8454b8d9cbe2e32797ce5f1e5d2e2672f8b888023397c008400f9cbe)) (q (ReplayFast.packedGroup 6 0x19fc283805f03364bf431386eaaaa3066c04b554f9d5624caaa6c86d066a5242761cd491d85552e1208398aa93003c6f892650731551e644863d178d55162278c1aaa8730d42278c1caa83155c2aa8726aa7f30d46508ca9183a214c66954dd985630bca6e87350eb954f661a8443189554ee4298ee6aa6730bc2218c44aa5307f460154d1841e32cc2f991db281e38e437094d0a64f0cd446452bb8dc24be264dc00f0281083e3b1820e927724ec4248843193524ee64e88531949083e49d9529264e37dc95d820f0b66138c3c685090f8a1f2c3d9953311ae004c2378cb71e52542c5769500aa7311c423792f88a071ee43e28502a5771d8c95d5531860e0c0417152bb927654a495d932789ba2004a4c83f90d02068400952bb841e16cc2848557257654a426d893b0d06138c3c68df719661a5ca9c95312a6e4c9c6788427090a0c1c3118673080154c623795312a6d54e6a959537997242167238c95194e421465655358eb22b84588889b195d54ce23a8012a57754a426e893b041e32cc67892bb29cb0a8c40052bb996624ec107869d0d2e16cc28487c90f5e15642ab94bb2a52136c6fb92bb264f117c00952bbaa6a4c9ca9984850032005c23881d111be009ca7283e125754c9e23793ef128e325465a8ca717ca327c60d9327189154d623a8477002537de0d08df6a0ff41fc6335533aa6212140ce81a10c5154c6238952f8022535aa96cc711806307476f8bc8aa571b743115529841e549e3b185f2aa4b5264151952390fe1ff2a90c19d1bc124ee3b1893aaa3f33c4659551d8ce23b3aa05c0170b0e502aa8dd51b2a3a321c4a58c3eaa3b25244a68c46aa373234658894f1899546634c8062aa2f20fc3c5551598de317431895139866329c64f8c010bfa1cec1a585a2aa2332a462f8c71194242ac657550f861e24f2a86cc89195a253c624530198064c045e4549398de306c6009301178d24ee49d820f2a1a19c4a8481a128eb004c2f94b21986a312c601840716414fbe18793eea8d3322c4a68c4a964330d46458c1d189632846578b2117cd3a7e3c58f289bef066479286809277083c2d984e31c7252dca5d85f30a12005c2ab855928d237dc34088d70f1a24ec0d08e9f002551ce19d94a09d3f1a5c678878d061e0c2c180878b1d3e1f3ca6986ad061e0c2c3c5948b1e520c04183843b28e611fc6b182e303e232d4a3a892ca8e70c3c18581a10dd61e2ca4583010876189c1c6827b03e251dc65a4e9f9212232249dc1a10d2e33c4341893b0dba004c6d4830706021e2c794891705c607c446b8cb91c8e51ca6fbc20f0b6614242ac85570be652eca5b8e3909c63a7ca8681a100261ab421d878d19661f143e587b3196e3ca4a498caf295237dc6505493a9262394232949d97be5274647550d841e38e42f98017281751a43404e9f802e51a421d878d0d02068449c893b0dba1b4c6d4801328161aac3c5830108d631a4076817102da3ca4464811128fa32cc3e58c35192e3a7c657550b95c252a2a34c16703320502107c76328d2083c71c880107f219faa47c7c50f6621faa34c76328d2083a29dc53b166d51a671c948f28d2542618787fa841f1d8c10755079d562caaa82cf250cf1540e93f8abea91b5314a46550199523074650901917cd3d0e1cf8f42a9ff18ac311864d155d53f6a4b94fba56a32d2a7cc87d25ed525e6198cb5292e2f92a7bcc35196e47dc601400d895e0032a7acc3318020d2c1f654f398c218c463954f1995631846588c731946145439d88411df553be1288bc8a9db32d46538c5d18de327c595851529d73aac35354e98696101c1f654e79866329c64f8c0106961cec7f18b2aa9cb04441c68118a9c75234a70ccb711ca3282a6fc853126553769878beca9b732dc4738c70a9b3145479154d78026003c5c254cf8a8a136c29754b3813203a2a51cca910a63282280c5550b5a17b2107ce39041e1404a3d88f11c7252cca4790e096b72e145ad547ba9462462280d4b3041e38e4a4785011966533c009947aa3131ed48c4547b87c6138c28287b30f9651eaa67ccb31c72523c00994cea9ab18ec63254cf9c7214143d987cb0cfe04fc47c803723a152ce1078e39296e10ec187830b08be11d4180846f0cfe19e41fa94b311be246446b8ce90f16251c3568cb5194e306c64f8349184d530e60d839d189152cea5d94b709c61ab43c694cf29aa1e2c65b94b30f1a32dc7948f652985535635686d1298a1e2ca4a94aaa99f23244788cb2841f083ca6754d3996a073465654d1968a19faa67ce39291e51a65a28e390cfd2d16009800f168a141a9d8cc9719521cd4a3451678696129e28a93c6841f52eca5b8e390a0201c4187830b060219fc33c94bd0aae15648b393b1041e1194a5094cf0dd6235c25354cf92de24642558730894f1e2c3e794cf11be24649ce84a704f5533e25784b3298e189aa50c96d1191083e8b388d700e238e4280867f22ce4b5c4a38679276211fca5e85570d5a0c0418794bb296e10ec271878d041e5284794948b20a732d44968b3715c6325465390531959528627187b729410ddea678cb4841f025c46487af0f92251c4b586eb0c4e0e3497e805d02ca083c1bb94c9a936522e64f88e519694ec6038846b12724b5e48c88df086a059496b8506a2cf01c471c867f297a53248b393b108ca) (ReplayFast.packedGroup 6 0x15166a6820f2b86575c3b195db0aaa5774792867f026e00543e683151966009c20f83f7080a1ab42a285590aae21e43e7950503a25784ac5862700222abc1178fc304e652baaf0c231072209cc0f75505802a009c35686d1002255241179441062209dca44807f2b154aee49d89288aab576c6a6820f2b1a04f4af08555002221bc152822f06660c422aad5e11a9a563409e95db0ec6575cae1820f0fa61554a8292bb281e004295dd58d026e0f8c27192bb10de0a941fd932708720cbcaf1c311047651c2993c86f12c64c9aaf0cd4d2b1a04dc09e95db002a1d8caeb95c3041e1f3c3e685570ab21514a9595dd0d5a1b4c00882a507f61014659916b03a2009caa4958ba88230040888c1b2b1631baaeed5dd0cf219f42d3813700c5577e60b84491889577614f83fb084e32caaedcd4d1e4a540aaecc13d0805514e33c85a728a53e4e74688431f25575e3b18d4d2b86141c2828e3900c21edc93f8315042a2afcaead4af047a0042a88c29f03dd37668018eeb1bb25442ae9c93f1afa21eaae8c1fd2062214c92b929084cf099c1885529aa522f9aae7c34921f95736037806d29f1572e6578843196d4e569ca8c18ab93310c2248c14ab8f0aac20155c588923122ae1c8db28b54b7e794947d25bd570600894af1afa0bfc46455bf802208eca5755bd827a1b5433d55bb90863062a57d4af002156e665a94ed9836312422494ec9b572cdc57795109a9b36ac46b8d4cab6f23a460e559bab3603a2adaccb72b67328464b8caf17ce312c60e95af90924aba980c241072135363b18d4d1b5614143e287cb0f6656d498095a5a9c25232980d5b51b561d8c28287b30aae141c02f8e39297617cc6a6820f2b5e56944ba8f610e62072cad98cb7183a550c9808c70ab670efcadb55afab6a36ac3b185050f661f2c3e285570a0e017c71c94bb0be6353410794b52b6656bcadbc39325fa19faadac8db1b5556cea4a8cb7262a30d46508caf17ce300c60e954304422124669839f1d5d3b3eac48eceab5f23fc1e290f09a9b36acad78d4d2b631e9c3d98504ab5f235c6d54bdf991e2f7c6218b2f17f52e760fe8b9d165d35361078dab22a2138c3c687630a0e141402f80610f8a1f2c6a6895f11b6250449f84370dc2459426084c507aa073aa6acc8b192e32845f38c7118061ccc0fe94a98c5e3c626a6cc3511b6328464b8be71896300c39981fd1a9a2cba96fd4cd194232bc5f38c4b195252a4190884115c22c4444d5003a0065354627515192ba45426d5c7631b5518d66448c5d0c6a4b7c63755ad90923b9a7a3c2211e8d3bae6508c71195e322c7758c5eab5703646f0553f8da219e2a80d5011d5654faa9dcc83185254ec61f55a9917e131aacbcc23088630e25b1cb63180154ce49695972a65569e9328de1072d565e429959e96f32de4acb8c2eab4b1b44a4055a3986247dc5ff55a1813200da850d0a1186d567e61684431885566e0cf959aab3b1124610559b832e19eaaccd5851251565e7468c30a85750ac3fe5595853a564e19682e2ab230a9c0f75579aaf21b7c33e558f8daa55e433e558d9e4a19faabfc04b07ba09eaaaac8a1058a2262a7ecc6f0c662f1a1f8c3f107da0bc414b54d184f2043a7dfc1651f7d533e13684bea94f08ec1cc522982de48a2a4dc4c1098a0f447bf4a0394060802a2bd4a717b94b5e1a88c1aa0a74bdc5d68b429b5717cc6d583151e4a1614a294ee1986632d46378c1b18922f1c1a88ee09b57414c6d54095812a00da829c5f31c7255fc33c4dab996617cca68820f09c61e34a2b86ad1b561b4c3688f2506ee19fc28294bb2936155c3e78f2911be552496b8377196a414c60d844f1865526e1bb85070a0a52ec5a2805f0aae1edc97e88df2a9653f496bc9470e624b5c0e595549b5732cc2f994570d5a534410784e30f1a526c3e687cf0ab2141c71c805f0cfe4bf4a6794d329163ca465a9053127624a46198b37089e2bbc60d8dab193d533e0a086ad0dba326c46f9549271a237ca6789590662246449f8405061a09ec1e892ef18de3004ac5ce8f178d533ea428c0116c22e2c5d28c951912327c9778c6f195a222c624549ba99e32cc2f994d10a0e141471c94b700be155c3db867f25fa189c1bb88df29a6526aa67ccb30be6515ca68820f0dba3c9433f94cf0a0e14145a280610f6e493c43b8347175a0acc188824128aa237c98a8c01192a329c5f290fd195956263fd83091001561e6158cd318255616ac1884918322d7c6185583985a2d7c60a5581855a1ff2abfc5f30a0e38e402f80610cfe2dc400a93849f4321d47d0557d9806398c5e4557b840a07baabcc07110fe5562abbc8752aeb0a743fe5573827601b2aa4d5492ae308d41c88399078252caab7c877046e1e2aab6c6d10c4555aea618c00aad30cc4263549f992a527c5f255678f921412ab2cc210892301a906c8672419558ea308cb4aac3070c921555fa0b20faaaaec2a70ff95566099813b2ab2018aa0ec3990722507401b555b9d563b9aaa8c6792aa219faaacd06f00d9555e6388ca11c9e317a98acf372629554e1c98391006e08ec6f054d1a9a2083c65985f328ae14142ab85550f5e522c2838e3900be19fc97e819b2aa625ac368873112324b5c0e588df096e0e4caaaccb51866306c2279492aaa717cca2b85050aae53442a285f31c72))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1514137820f002613f447888f918d6107427c9567996e5506a3e8caf29cf32a462f8c972b62322a3e0c50309ba19fc09b83150aaa09bc10791510da2004c3e094b509fa251ca5d86ad002e23dc47c90090e6231ac0e5840516ae36fc638946525dd518e6368c191d1e2f128c0c419079231aa3e0c50309ba0c540098545041e09bc8a886d10cfe04dc2aa86ad09c61e348c094e70f961f043da947d1e523d84a2992bb166e2b8c577875928c5539e8a884e30ec652b29d7cf612575460635684e30f1a13f48c087b52bb9460665b84fd297651f44ba86ad002e138c3c688f711b6402439881cb29ce2d5c3d9954b1eca46049d78adf1a9232a47468caea75f2dac82e8be098d70fec17e84c098b331645f08c6b17fa2f0c9d79214a30332446498bf9177e46047468cf31cc5539e27e84e30f1a577227ec76509fa52e620e94b900c5533e19a84c48aab140c26e855504de1f143dc8017299d5376a998967166e2b8ca6e54cf8a12017c5b8867ea9933efc5b8455584de235c2aa4b45a8d232da2aac26f0f721f1428480610a06137418a867f026e083ca64801311e2236c2aa8b44a99309bc3d687b90a06137418a87c729760f8c10784e312e6236c009833511f2232496e95daa7e332dc7948ca918be3284a738c70a75f18c43198bb6a303315431f8bbe968b10e41fd49a78776533c7164935a75e1ca2137c50309ba19e428184db09ba006400b820f0d5a269c659867f062a1514aa88b71245601740b0891905661d8c46f94bd0aae1564a64826f0dba256449a8b4527e21e2c1209180a7e31f3caa49181ab1630046198407189109be27183150cfe52f4a6489470d5a1e348c0897d04de1edc65a8ca7192a2f946568b9118020ddca7d93f1159e2f1a137c8790f9e09bc5a25181928e4602a64c94712aa25ac3d787c92991539e429950296c7522c61994e716c62f92137c331097e09bc1885533aa6624a24d3c50309b61374107867f062a04dc2a28cb30ec652ec4d389471232109c20f806309f2559c49f801310ee5502ab3d5672b2732d4656894b1891559eadc95672b721e3479495930fa556e665a8c49129a3222ac9c9470d5a1b440098333119220fc64f8c5d18de540e28a86311df5269e28184dd0cfe04dc65988df002e009c3b183150d5a136c00c820f134e1b743698013281e550443b924f2ade1e2c89187d504220c1417f82410aae156427c958b2a06018aaa0d40f0f9a1f3c27c8063084e0cac48c893504cd269e28184dd0ec61514aa084f9134e564c6538cb5192a31746568c89100e56c639a88432439564e28184dd0a8a1d8c4d384e323031ab43c686d106ee37424d3c5032a82018426e8cb30ec652ec2a2831509b6006410789a72302004c436878b05fe242c464556792d6004c43688c905fe1e2a8c0c919115646043c555418a06137433f813719660c541078063084e0fec14d80129ba332d45c8cca7192a32b44038b90934f140c26e867f19661d8c46f8545062a1ab4265820f0f1a3ca4a458dd10b1a13e43e9824b134e107c00982e52a822d845c58ba5194e32d464f8c9518ba30046248c8910a618ec77b8929166e2cd459d8ae315b2349c73f923703ee26ac5058989238a08a2aa0c6d12ae256e24d3c5031ba213e42c6948b09ba151465987631e52237c35684cb041e1e34330891912da25ac1fd828716c22e946538cb5193e325462e8c0118923224429863b07ce24a459b8b3516762b8c57d8ad91cfe1fc491b89a69ba3522c28184dd19661d8c46f85450d5a138c28487c9196a329c64f8c9517ca300442981fd125237448735505aade1f52a81c40505c52e466538c95195a2e445b554f1883652e614d9592a8f3571460d5439846a0c42133c29b04ce0b8a2aac2fd0aa92e7e6228deb182d155614d83092972018a2a2c3152b12004a281c20f0a8a15544a388d7287219e42d3850312825314aa08763173d50e66a6854511ae570c10795671e4a49fc18a9439158a004415295e72ba60feaa1ccd4d0a8a15544a388d72ace3c9418a927f07c6570c10784e3158a56c4a3c94b5298a21e400882a507f610743b194f10fa2155ca1c84b92bc553c61989504a8a753cca7845558aaa540c33c45558a8a235c6a695d728a63c9418a85452b86083c2aa95e50022579cae9c7632b6223c4ae982dd0a0a1f2c10a55e792b63d02af2c54528a656c435684e30f1a51e43b195dd9e5232dc49d94c129c224a2aedc39128e1575ea2985451a9a083c46b8f25062a15541fd82a5002115567928554a8a7514c2a288d72acf083c6a695d10aaa540e3b18e38a8f351e42a24555a4fe2b122a2c5451a9a083c2aa95672a05574621186772b8d540e2a28d4d041e3e142aa8d4d041e540aab3d5c10b4e570433b95c708060a8c154806302de2afcab3800eaa07540c33b83fcab8319fc1fb8800aacf067c04d45558a8a35349b382a30cfa04f410783fb1a0e0b7455f8f2f1afa00422a2cd4d2b861d8caed85450aaa251c792831519662464213850529761f2410a95c08aab15143b195670aa9541611783108aab32cc6a695051e4a0c54aeb85552bb61d8cae1820f0f1a57441fd8f99164652baae8c6ad2916138c202841f196a30046538be5192a574464f55059a9a576c10795dc8a8b1d8c6a695db2b86083c79283150a8a0fec7cc8029295d) (ReplayFast.packedGroup 6 0x1d923d4d2a70c551d9643488368ec7004c6f091fe8a031174a0844dd88be533a1a2c06125fd0ad616e843884df1a0409f829f053615fc01d420f993e1a9c653402b84de16cc13387bf04ce140413785b30d06083c271878d09ba50a48ed8cb30d2e00ac28494812a6d00ae26e8501041e099c4a08cb312b209bc4888cf128523c948ed93770eca1ea43d5802b068a006415a857f802604f434044dd84ce09bc2d98cb30d2e1d8c28487af29a6099c1378cb30b661d8c28487b70f5e15fc6a684db0d3a140426e868125fa005c0a08d6d120515fe1378cb30d2e33c413385010b661a0c271878d0ec615fc71c850929ca155c3d786232a6d15665718ad489fb188c3238f0284cf13f446b826f0a0213f41078cc70ec638e413785b30a0213f434b85090aae15fc34184e30f1a188c65c82671d9e4212133c7631c7209bc2d985070a0213f434080170d3a099c0a0818f00e21a5c2bf85090aae188c97e8cf100321a0c10791811982337c45782d32ac615628c0c4e311be32e4a45951284cf1d8c71c826f0b66141c28084fd0d0233c4107842729ca04f48c087cf10f2004c1958266a3031d8c13785b30a0213f434b85090aae15fc34184e30f92237c311918096e32e2c5d28c9f17ca2dc464a51819972391c2aacc9f17ca32547628c0089fb1d8c280820f196613f48a88f3e89fb13f413785b30ec6142465987cb0aaa141c00c80170aae52ec71c8501041e1e3479f86810d324bf40a08071031e3b3c122872f128e23fc65b83972a0113f613785b30ec6142465987cb0aaa141c71c857f0a02083c271878d1e7e1a0434c8fdb027a018c7b094e500260a6ca358975230213f2a35c87928fa3ca4a5a8cb72a1624eca4e8aed16221dbc10b8311062654d444d8c92a8a72df4850533d993e23b460d51658e461312770c7331bb918a601d80370c5122de19d8cdf116e0b4ca4d4dab883a0a8c7c282110676107417147bf8f4e1ecc284450184de16cc28085550f7e083c6d591510ec614243e588d70d56533402e816d02e645926d5c26f0b6614042aa87bf128e083c6d586970d321c54a5a80630ec6141c6ec832d267936ae46b94c48f7f140413786710d5a138c3c68ee11b561b74a2987bf0f663b3c46b95dca8a709bc2d987630a114d7e20e83fe9b57140446b8dab041e14048a8826f0b661a0c271878d26be14243e587b311b653529afc8d90a0136ae28088d71dc2140413785b31b564d7c5ae85070a121ecca8e946aa75f32dc5f38c351806536c0dc535f9b563b84280826f0ce21ab42d984e30f1a17cc6ec85092b121ecc65b8f2929824eba6d5c5010f7e1e9c770826f0ce21ab43c68ecf1b56514a770c50104de16cc2aac7b90f8a1422281cc2317aa315c6058f47187114061378cb30d2e140477086dd29a6155477086dd04de32cc67885032956140426d80190b66138c3c687630a1237443db92df194e32b465a949f1ac60cb417188df04213746356948b1ba14b7e18483050f1545666b184c522b21302770c26f19661a5c65c85010aaa1a0c271878d0ec64212280c26f19661a5c34e8cf10a06136c2d9820f0a023b84a55832f26be56e446e92df0aae14229afc5550a02083c1378673196633c42818ee12956344419786970d3a136c35685b309c61e343b185090aae1ebc3e4948b25be32d446f94dca5bf25b46b184c50982371c07e86269a23109c6884ee18a0209bc659869719e2155433985b30d06083c770450184de32cc34b8cf10a061b844aa8501002621bc9af4ee19972138c1bb87630a121ebc88388df2a252dc61c38c1a8aab140c00c801704de19c435685b3041e330466f95891bb252ac00986e1033e06542aa938500ba0b4c16786ab0ab23b3c3b185090f6e240c4a384c52b71240e1bb88df292d15669c2805d116e219446e88df098a142401385570ab21f24088824507323b822aac2a32a3d140ea93826f8a06137413788d70aaa19e23e0d5c5180515562aa850309ba15141378017041e138c3c687c112064544ac686e116e248ac02e8161295a53243e587b325be45964af84c522ca24faa64d58d16e2017c28454ada2a21b74a7349038f821554356850309ba1514137820f09c61e3448194c50ec64ec43d995dca7635314ab34903a762137400b84e30ec652eca6487cb0cfe240ca5654c980e252f433f4dab9b564eba481c97516e253240b089030e614ec6271878d1bb252ac9d8546b8f1a138c9d8d46b276152ae36f8012a8d71e9c27d946a9bb31b5400947c18aaa140c26e854504de083c271878d0cfe0c5409b87c11bb2251ca6294cd0dba56c26ecc7c10a06137418a85550a8a09bc10784e30f1a562ca5586dd0026575c3e587b51bb1575ea7384e30f1a575c3e895d391e24ecaae2cc5f17ce325c6458f7d1791539e271878d09f61e9c6ec54abab161f0428184dd0cfe04dc18a85550d5a1514137820f09c61e34ae287632ba61f2c3da94ab078646caa55ccb728fa5254a5594e72729574e375912309b6005c271878d2ba6575e3d992deaba71424026806111ee23e446d8627004e10e408c83fb01ce0c141c855c589ba0c54009558b8f82140c26e867f026e0c542aa854504de083c271878d2b161b744af95b1802646049d984fd0f96376227ec4fd003208443e884f92971562e3e0850309ba19fc09b83150aaa)) (q (ReplayFast.packedGroup 6 0x2d7c494892d1892306c41f843b12da0cf41dd92c9098e0e443fe867d157e063c02d506f89e61a0c678869d0d2e2c246448c6f0c763a9c4da906f18915886b1095eeac2333c433894e491574eb448c44a19966206cac6948b0d5a327c64a87330942518434b896b11be57c49468919180210146b18c492c2230cc1a58443144a47a2250d58d192a327c65986ad1036087c3e4948b09424a3433e86790b0a4a9cb0e88ab2ab250ec55f80990c55587633c85850cfa4a3440d89191ac60594315961125f912863e48c5d0d5a13cc341869b19e21a5c644863b2c4230cc250961d2c2f10ec221844f1892585c60d561d9d4e24aa250c6ad19e21f2462e8697191218ec35f86bd056e1a0c39984f3174a2e2c1258883107e249c42f89ad00d6277c5118a31064a587462484a114a62aac2fe44a1ac4230cc15b87d70cc2237c600834b080e29c41f58a63052e0004250561d8d2e33c434d881b2c39128620394e9094206c409556218672206c4e684272bf1587e08d94e8ac3b17b4a39561b98520d2c5fb5619853a4e42b0bcd6307763812b0ac697251a14c4311506f903e24a44968b5f107e10ec60d906f07762d4455f85871711583649689b516be10ec624960d1835583e20e93a2ac1b0eec19e87c92be225dc26384c10392070c0e5806300960b7413d9601846a4992affc3650c0157c62f495f0abf30a8c94282a1157d50eea1d8010a7c300649f0543b90d25572150c20505420b8a9a8c0410a85479e1e881cb099145c60b5872ca15316142114b63a3024d4400749cd8b0e1efc2bf421fab1a522c64f8c9517ca087c4028cb31036329c42989cd12522cdc5718e2916e12736659821f106633c46cb881b0d5a2734127c1370cf9087e659824f043e273646f8b62843f327c1278ca710a632cc0158be52b1a1f4ca45878d139a3bdc494821f0442086c59b8b3b18362b8c51b8aef15b2083c854896d083e2464678833b285d42a62858c951ce62f9464f8ba517162d8429b8883189242a464488df180215540fe90311cfe13b4728862d197218f465f8bc69ca348dc8b88e590bf639428b8d2370e0a33942de8aa1954257fa854c5eb11be3f6436a960123cd27361278ca719662f9464f958d0fa6522c3c686ad139a25b420f88df1232300467886970676558ca17951f183602e480c839f044245c24e6c6ad2b1a327c1278ca710a632cc64a873317ca2e945c58b610fa6522c3c68c49255e306c46f8c0103fa40c47ec8c892ac6095ca8f80b901ba2f1c0559175139e274c4e68ae11b3e2bc46a485551d764864107943b165613b41a790a89fb31a5c4b585eb0e5a2464393816b0ca219f409e807e849f56343e98cb3005657e4a45824f12da358c46f8919180233c434b80672c2d093ea45958d0fa632ccb0a8be5192a31241278c331fb22dc646f8c00849f522cac687d31966585401595f90a6e220c1f188df18022dc4b068c89049e51440d09600ac1b1b54b064b71996656343e9802b2bf2237c60083e32916585429b88832bda3224127960f28a1093e5f29031192a07f46248c9f174a2d84a458c1b28f22dc41108349255e48e427a885d1482291c6cf8ad906de44dc2fd85f9049d585635695ed005657e4b0a896d1ac6237c48c896719e2585e6d58c32ac2b1ab4af69563005651acb088c332c27237c4b35611abde109c1519285157e3e14837960f080204f48cd53ff9e5e4ffc55f560f88e25802b06c7bf21c1582e09f918108061b7c154800eac13108c7c28585083936aeb018daa8bc701646728aa50bc5581e42e851d0ed9178e66185e31d115816a84819921c1580e22f846121c1580623790e0abff330c2f181ab0e1551ae2c3946aabfb010c131407980ee01e425150a5801e4292afdc5bd0ed957e640d85850bce1a6c2dc417d8e121c140be89b3153e178c27a859b0eb151469d18fb528a157de54f85e2abe3207401595f0abeb087c42f92b6abe716843ac4fa380c607247d155f1903a161434a85b8806700cc0188772abdf33c49b355ed90361a5c4b585eb12323304393816b0ca219f433c818f0b0a358c03f4ec18b0a16e2133c78d09c63b0413355eba0aa06c438755e98b8a45caaf2c41f12313946728836eabc7104c24f55dd831e576e0b0807eabaf17ac3218726ab632f7475c8c12a3cf2e0435382170a160e441cc83e10202479aacdc0e30a4e00eaac6c8dd1965562e6698c1aaa771b5433e553795fe2ce2a99d5331dce54ec35c8c3aaa6b02f488c55278e7a1db2a91c5bf0b922c4c57786a6aa23468ca88823b2a45547e315854f0c49547609a867ca3d3294c59b83eb12560a1c8f45519983a550c67f551183da468a695cd2b06d93c4698a8c9f194e2f946008c1b18660e7c80c8221089e3c42a85c41d27e954066578ca1183a312c4249386a9cf578455f54dd87320e441de959aa9b7106c16a83faa8f351e465a54d58b1649faa67c1370871532633b84e100dd5306238846f002152ee2018311027a0042a56d49903424382a4fc5871d9d527615581ef0ffa0c3443f54818a162bbc107546b8a4e1382a08c67d0cf204dc2c08062a5ff142c76651ff87360e428c0c13f1a0e441c1fe8681120605cc2d486aa9a9b441c6a64fa392063302781c41b1f3254426a6c00907f93306396855b0e552446a4c8fa292071a54a8c47bfa932) (ReplayFast.packedGroup 6 0x214c4998b37146e2bbc5978ecb17ca1f2462e4701903621a43fe828729960faa31ac697275a24542f4802b27de16e433b840306120bf446444b7871a1014659958d192a327c02d894729161e3445c842b083e358c216842f19d2245c48a8c33001219e4a3b92fd0b4a329c25b8c8916be317495384f30c565454380863496bf214c1a58733174a2d843c687c92a3e2f94a308c6f197207f49e38a7113fa147428d8ab515da2cd45198615170224cc1b8808716bd12de3c6872d0396070c25b84ab097248ac870839329220054788830d273a1f24a0648b9871a32cc64f805b128e5634a4595b918921a5c6d58c33088622e45d08ca710a63f6245cc8b922e2365a7ecc8df180230cc1a58697193e1e3433e8679212e059483792fd254e294c62e862b15de3b2c6374ba1974242e26d5cc9511be300434b8c49080a327c399878d084e10a4683891521c600247ec8abf07ee0fd409e87d318ba004411795e103de13cc60d81f10dfb1d746a58ec8871b32ccac68c95193e1ccc02d894729161e34b1188df19d20e343568dab123251dc40288311b2e329c42986fd18664dbc5f287c92c2e317449984f328b94dbe1a58c9f0e6645668678e28a05b1ab40e484c508764cba37ec1370df936ae46f878d0d3633c434e86970ce219cc489833b0dfa36ac83390e1205a3c443e491590bda4fba833c1a120cd40b68708465098a13041de92269b575624a56906721c11bf6b0183fc871b32cca45805b193e563464a8733128e588c46f8ce90dfa30cc1a5838d123251dc33c8805194e15ac42987e7116f289457e438d8dfa016c4a38cb32916327cac68c950e66588c9b78c8911be33a43c6868319e20cec45b838d0fa6317431d93ff28622bb4107850b0c4618ac32f80ff07a213221c6cc9f194e214c3418c33069632243998ba516c21e343e48be51e22095c1c6946118de544c9e384ed0a3a29c44fe8aed166a2a9c5c08933218a2d7e2299026871b547c70880dd244e13241c684c4916f32cc67882b72916016c64f958d192a1ccc4a3962312261a7434188df19d21bf4619834b26de1f5c5af8dab0fa631749ff862b254e14c43409605116d36ae6448733174a2d84441878d0f922f940fe951f18de32e4a5484f513f627f46818aa71c5217fc40980ad20592d7e19d8e11285a58646f046fd9966016c4a386fd1232093c6cb46fd993e563402d89471966522c64a87332c4636ac653885326de322446f8ce9174a2e2c3c6868319e20ceca178c1b20322f943e48c5d09e618ec9ff943116be2a0c5768b35041e2e04499850b0a26089c35f86fd0c4626dc2a1865f134603bc020501986921ccc86190189b57237c40d94772bde588434d8daaa6df1a5c48c88b926de365ab11c9472b72312434b88df1232300445c881b1b2e329c429936f0d5a1b5487096151866110cb0ec34b265d58569b681372c230c1c1fe536f8d2e4dbc33e560d869627f2af8c56b0cf557b623284c0ab830a6c1fd5477903651dc48c867f062a5704ac4842f193553b631694fd039642f2a3dcaf915bd51de40d858527e54d8e419842d123142e6af8881b00c624640b2867ca0df17ac6608727031e194403f4ba190662464213805d0cfa4bf4169928d2bda1ff429888ad10d218ac39687271936070432e48bd80262e8210fc41d08be131202dc05b194e327c429821f0f923174ac68c9517162d84794824b29161e3433084f320de1ab47c38ef707ce2cdc59a8ae315562bbc57d8e731a4e2dac1078ddd03ae20342878c6f0da2322431d88bd217230ca45ecba516c20f8c2fe86911cb2286c54688bca0df1e34ac6821f0f9232cc02d947b18ba32542798ca7193e2e2c5b08f290496522c8378c3326c62cdc59a8ae315de349c5b5820f1702075c406850f217331d410089ff217229c29b1cc3310a63b9c5958cd3189210ecb0b8c1b00be0eec33e92fd072541be3c6958d043e1f24659805b28f6317464a84f3194e327c4298ba516c23ca4a4583e329da322431d906f1f0e3bdc59b8b3515c62aac57d8e7316d6203433c85fd0ad61a449b187f0a0df3174644863b28f632542798ca7193e214c5d28b8b16c23ca4a4595630d7a1afc33e86790ad64a9c46f8c012c1a2caca3b8b37166a07fc5778afb20de2e043f8905505de330ab06c43b2c1a51e44b6841f067a526ab06d39b0cbe188aa76ccb31a0e016c10f87c90f1a25ac1278d970cfa246409e83f707ea107c21393ad282217a455f872d0e4e578403f864729d951ee6538c5d192a327c341869b19e21a5c644863b20de10ec9ff961718662d7c33986df1a2243829ffd461161231ba837c4f31d4e2caa5afc69b275a33c419c869708762d7ca3c896d293635325afd39b220e0fec32f867504de188a45ed1051cd112864d0935080b732cc10f87c92b1a522c2508c9f192a3174399805b117a30cc8378b5f166e371e46f8c01069628925afc8bd1866206c4da8b5f125a58346248c1b087625b419e83bb2682246426386eb203610bc6e348bd903600acb0896150b0a3b0493f88bd115a51ec9ff561590364eb4a5693a280b7087c3e48c5d2b1a325464f84a11966522cb108c3320de016c59b8b35156e2944b0a8e4f18de19f433c811b254e237cb0e8c0112da312422194e8ac2b3174316863b0c623224b0a8c6e80b74a34619881b136a))) (q (q (ReplayFast.packedGroup 6 0x2e2c5b0878d0cc253f47888c4912de10bc7d18fc10d5a46a2788c0ab0e66260c27a88491e222ad45768b1123c63d5444d82e9063e3964b0389b29e230eac0558d511b3e395490286929d971b4432195ef1c4250bc624426799661a5c64f805b195a2124399945b1802024cac687cf0f9a522c01590b904ce527cac790e1293251446198c7517062cd43568cd30cfa55c460d4e9794e601ea6d2c6d11e210f2e202891884cf00ac1e58266934f0bd488c40259ac64e8c2308024895f19f4a8f8f7f155e3784a4c89a6804b358c48c93a3122212bc6d495250022003c01290a6879725bc85c864312324eb481a4267805651ac85c86d10c86563c33e95db1d961ca20b1c2a32509024e659958d00b61f343e7948b0f1a011c1e583d1121e327c65688490126329c4038e970d5a558c32581632056369460d8b2b19a610ec619841f24be19e42b591ad23da2bf45718aef04cd497e678890d066e130274bc80725763bdc7c98b37042e0c4c74b416382c600ac02d8cad0126329c4038c9f109256343e787cd19660f2c487804729161e343258da51f0e1ab433c856b235a47b42b0948115f9058e02d8cad0126329c4038c9f2b1a1f3c3e68cb30796243c1e8804729161e3434d8cf11ac60cdc0b1946125763bdc59b82171d2f2b8c947827a82c700ac4038849008e1e343258da526de3e1c0f886ad05c609ec815812d860a07b41244093993e016c65688490e66516c6008ba517162d84ac687cf0f9a32cc1e5890f1912522c3c6866102c651846378e97100a209c66b814b0d3a07149ff862d1df62e0c28d851d186604dc92f950b013a306c4c18093156a2bb430a8d0d1ea9024e27a83490e662e0c5708d2503fe336c4c780c90126277c0bf812d156e060c59b8930a7ff0f2c659945b1802327c39981631d2e2014ac6805b0f9e1f344879461195a2124023948b1b4a24a274bd58d00b61f3c3e68cb3121e518464f8cad1092011ca45878d00563a5c2ad8b831866107c93f8ec12c064e8a93fc41f19e20cdca4f95f89d2f31bca308c9f195a2124a458e9719723bec2858561235a108c8d4cc33170731d45c14423a4fe108ca4f8abe9d2f31bca308cad10921a6c65c8efb0a1617bc2b04163ab1a016c3e787cd19660f2c48783d1008e192c0b1958d00b61f343258cad193e1f3c65983cb121e0f44023802b27fe46a4a1a8adf1d9e34a48d68e9715b950d602d958d0f9e1f3465983cb121e327c01593ff28d6192c656884907a2011ca458ecf235a1614133957915e2438459c8911293230cc80d958aa7ff51ac3258cad10920f44023869b19e2358c19b82a12bf22afc61980d7022e06fc00785ef1996158460d850b19a6475e7558adc9c1b02e408b4163904e335c34e81c50232045c0b18e0ca353107c6b1842f0b0a19fcaa892fd0229429e109827b066212c443f94512b0138362f7867f0cfa38e48d4490f87a2011c34b896f039619447068cc1214e1b5493894351bc10f2ea2d958d00b61f34a45878d27fe2e2c5d28c9f195a30046248ca7100e0f2c644890f0c5a192ca308b9125762cdc59d8c2715c62b641a78d25246e336a487c3cb00b632b49ff8ca7100e327c49d958d0f9a1f3c023948b1b4a3e1c59586ad2ac640aca3c43cb80b632b49ff8ca7100e312464f893b2b1a1f343e7804728b632cca45878d0d2e19446d28ee71f0e2cac61986ad087651e48eb83c129960fec9d685e50c6a243c01585b907961582a65c28700e600a468f827b15fa085c5778b809b4b1e346d253ffa8b632ccac6805b0f9a522c64f8cad18924ffca178cef295150be4248733285e3002a54c02b275a1a6c2c290a91d8249fc2a584e1157d4ffe02d8cad193e21243998c4928b63004659948b27fe25f48b88cd70d3a3f04a17cc33281b0d2c8f4cfe31dcd45c602d8c9f0e663124a2d8c011966522c48c91e922e14ffe02d8cad193e2124ac687cd0f9e011c659948b0f1a1a5c32893ff100a335c414940d18663b9c6d2cb3716722b8c5778eed1b49503609b93670daa43841548400a7ff32cc34b8c9f0e66516c600805b2b1a1f34a45802b2172527cac790e1122245c6619834b144a45c27e0c1371f824db26d2c8990ba2099e3c687331092099c6d2536f8e6621246928adf15c234a4588876d1da222628f4ccf110521a6ca929450a2e3110c203834b23d10f2e2c08534816719441e580b3038e3f0a85cc5e51d81425e3118527077641be5a892c915892b2e2e888988d27016456586929fb300a413d4f118e4e3b2e2a586229b5732bc62595ad18692e8632186229173466c59946358d2a1794393405b80b632d225bc41f08be526c1fe438d903a42a202dd48b00b6327cac68c950e6632cc25b838d0c6a245c20f8c33085633a44a39477194e214c35688b90fa62d7c499843b089e306c1dd8e2d268258025afcc75166922e6a45805b193e563464a8733196612dc1c686351ac6245c20f8c33085633a41a5894728ee329c42988b9122a00ac216878d0f92179c10a8f110b7216045af8b5d0dd622049a084b529412d7e36f90e1066a4fbc46492dd1afa4dec03748b989121ab45d28b8b11061bbc36886d512a231bca7690e1167e4f1c1728a710a3a2cd44d98453126518d635684050e66251c3c695b91892237c36886d5180231bc87086351866110c1a58701194e) (ReplayFast.packedGroup 6 0x3746a428c9f0e6631bc619835114e22bb455a8a41174a2e2c5b095131a723b722adc9550ab536967a38c1a9b4311ec23c90e09a2b11aca074b918022004c52f4a698dba2e445344b1d901a2c7267ac0170b152e461fb951f23b621bca9048a5927a476c452886f1232237c21a867926e2004c2c54a698dba0fdc8ed886f0f521d8a4d3c479127d243e49e91db10de49523d4c6dd033a0664340951f0f51222e0e4872c905f0f44263460d88ea3cbc037455b90ce24f22a2c5870a890fde36e893c87eb035c01b42738dba192c31480d72a3d093e0128cb4841f2bc4776884d256e0ba444d417b8ab6046204fc36f01271d5c300407b814a336a02dc17b036d0096ac68c95004a251c659958d00b61f343e7948b193e32b4399894b129221246248c8900f6024c240890f049e31bc399884911be300403d8ca7100e2f1c5d28b8b0f1a198405594fd130613d404f8c33069631d45129437156a2bb457e851d23c63d548f68d1f22e60bbc6d0409f921e093c63794fd0d2e2f1c20f960307f60ff41438d15027a347c33c94b315fa1ab49438ab71566306a049d48b00b656343e787cd196600944a38c9f0e6632b4424894b18922524644869711be300403d8ca70056269a03dc8df180201ec48a882719ae20a41398fa318661b541a590e1066240b2012d58d004a325203dc96f0d2e00ac85c93f2804b563402d87cf0496522c3c6945b0126327c6568c01178e0094653809f041e01ec24483f680f71e34a45958d00b61f3c3e68537195a516c6008093178e009404f820f194e327c1258c49191206cc1d58807174a2d84055863d00f63e1c7c98b37166a0c7c4e88acb01f24154919420f87ea322204fc05b195a00946538807193e2124a2d8c012b1a1f3c125948b0f1a198404f8489041e2e4477b8f871f2613d459b8b3516720ba45718afb1dda39fc8f68899064616ec257d173152a28c2107ccb3013e25bc0498bc728b63004055869700b632b40128ca7100e327c4248733171656343e6948b0f1a19843569523198206941278c6f29fa260c27a820f15fa2c4c59b91ed1a3e226c44c892b22e60b9c74b420f993e1ccc57189d115de2894692820f06ba183407a424f8d2e190c6d2409f81262f1ca2d8c01015632cc34b86ef00b65634012809f090232b46538807193e21243998ba517162d843e7824b0f9a522c3c686611892093c257426794d22caa127cc492a7e099c2b58c3323da54dc773409f80b632b40128ca701262f1ca2d8c01193e32ccac687cd0f9e092ca45878d0056093c644809f09120fd41fbcc89100e2e945b0807b1dee3e1c7c98b3705d22b8c5558e7f06464114516407b9912201c4248ba517162d8435686790ad647b457e8aff15f62b8c5558aef16722c4473f8f551256226417a904500f50fd66538c9f0d0602ac31e83f51f0e410459b43f5994e201c64f88490e662e945c58b61130617fc2768aa71a9234a44fe892b041e3d541a6834f243d027e3c6948b2b1a016c3e687cf049632cc0498cad28b63004012802b049e32246538807193e21243998bc7174a2e2c29b897d18920eac4178919080a374433c856b23da2bf41fa8ae3146e43e46198759013e45c21fac67d19122e945c58b61084e10a468390e319ea0fdc1fa8abf28c231bcaf0888b183537461d5948b0d5a37447c38b37166a28dc87c8acb013e1a4466d4cf58852109c33e8d072a3e438c1fb83f529ce2aba417c1b3075621245d28b8b0d0602ac31e8acb139e2b4c5768b11166a45d407c87091eaa226c8438189008a0ba44174acb9aa240ca127cca7193e21243998697049e25bc4d3c9191ac6107c2f285b9186615ac1a5853b916e47b2127cbc70156327c4248c490756093c619834b080e14ec773424f98921a5c6538c9f1092269c368824f04cd269e5e380ab0d2e1bbc6538807193e1ccc5d28b8b16c21984257cc6f29fa3c444c1841309da12bc77b8f93184e3a3c174834d069e33d2257c4130756329c64f8849174a2d8435686cd0cf215ac8f68afd16062aac51b8aef21aa266c0a9809f041e269c7aa4267900e54fc36886430ad619f48f6813d15f601fc5888acb0e51009664f805b195a024c5e3945b180232cca45878d04ce32240128cd70d3a12bc72f880510921ccc7658fc11865108e39984229f830d2c5c18c7513fa2c4455388990de640ca765c1370cfe580c8a544af995a3124a17827399ae1a746778fc0804b429c1338c9f00b632b4424873328b63004659958d0f9e522c7658025186609cc81a44239a4a336c3ac40258846161c012427380b632b476590a70056099c64f88490e66516c6008093196656343e687cf291651ac0128c3304e6017c2179579095e1ab45c142739966016c1398d630b0a3b3a139d58d00b61f34015946b0f9e3b3c2c2957900c6073c25790e1066e52b4aca8273097d0096211858500493b2e0498267214e00ac64f805b195a2124399945b180232ccac687cd0f9e522c34d8cf10d3a49fc6b18337016e30cc150903506963b2c60d91a99fc6334a8b8ce6519b5429e133805b195a327ca2d8cb32b1a1f34a45897d189245c4a54942ea06b51845c14ecba8d62afc071951f0ce6026a133cc9f00b632b4a2d8c01012632ccac687cd2916099c66b88291d9631bc66b814b1052209c40286970dde21243998bc7174a)) (q (ReplayFast.packedGroup 6 0x95c3dc8c970f8a317c61a87c70f1a48cc601952906964272919c8db04ad24d649a9232a9032f5c61d8bf307520d2c754525f9452289a919c9710f8a1f1c02683d50396194c08b872f24e20674ad4509d93fa2b7c6934935877e1f143e3804d0396194c08b8119126a035434c80269d0707a401c490f921e1892281cca104ae3a0c4b988fd128e140c3dc8f290f8a1e3461a8cb71952538462f94a318963b9c59b8aef0d4e3774285862318e13a0e65082571d06140c3e3909d168a476e46d94e2a13b3a0c28182570f723ca43e387c50f1a30d465b8ca918be322ca51863b213a51bc7f28c70a13b325c5f394e1196e427460e90192011427684e907d91b6300c1a595c49d07328412b87b90a061f143c6866114d21bbc7948f6118e232dc6548b651752317c64b86310a2a528c2798f230eda202c4068aed161f354458785fc998319146384b0f961e1802534c6451b36243e31192a7095d229663a90088a07095c4ad893d128229a43e387b90f8a1e34984890f107e31c46508f290a0630d41a88c1c8a0731a44fd88d515e229246ee850284af093c12b8947114a32cc2ad8fe119823a0a7f0c55b195a32244a78c491e0b532c58d4cc785ae0b7426248a59966331c45288dd0f9d2296659824f1e0a1eec64a91db29962292782ccb3198e23743e94cc784ae251c1278cc70f923742663ccb3198e3a0e46e87cc9ba33c1449e4cc79966095c4a3824f0f7a32548ed88a5214e52ca587c15b0d25295e1cf8c00895f19e452b868084e70d2c52d899b11a9095eac68cb3192a3b2c6568cc7194e201c6198257091209cc41f8c9f0e661f3c12587cd049e1e3433089591db2497c99e8c1b18de0d444fe8a25286e27ec7998adf161e2bf428e820f09ea349444d8b75058212ba663c25704e6093c43a90e108da32cc58dc9591281123e403873306965184b069437087e110456f8aa70a3a44646618e7f20aa431212bc24f1d962c6c3c68cad18663124659930b19123254653880704e620fc64f8b8b16c2095c33e8679023615ac5ba887b15fa2c0c57d82e515c628dc52a8b111a4a226c44c82c116e253a4220848f20d60b3212bccb311be1e347658c3318922c6c659869d0d361a0c127930b04e64ffc41f8c950f9a300412b8c1b1d06530c21e8dd084af0d2c330878d1d9632b43418c89192a329c4038c9f0e661f345c58b6104ae331ca428c6f295a421457e84ed09ea50dc5138b751a3e14744cc9173052643147f04cc7aa3e02e406e907d178d2c6e65988df2a2a32cc139824f10ea43840bb8c49193e32543998ecb0f9e092c6198cad174a2e2c5b0878d18020d2c919948518de520434b8cf119720adca568a2711aa29c44fe8f331626331c5148a3d14922bb456f84f51836530c8358d39163552066248c01080e0d2c43a90e102ee20fc3998ba517162d843c6867d0cf24dc4a958133032e16140ea928700c6306ca6182b7087a52048bc91191e461db427684f515da26246cf906b1355545665988df2a2954ae94695730cf954566598273049e21d48708c49193e32543998ecb0f9e30cc600834b2466545433e93710236065c9438c1b295a10f452994e8aa2b3124139824f10ea43846598c012466521464f8ecb195a31bc61984070696325440887d7107e1ccc3c686610d061a5c6638cb91836530ca569143087a427c5298a6515da53a41f59179015a3e2c69754818632089c24e92b71a522982663c87521c211ec663523384e63b2c3e68c33049e48cca8f80db277a03945e38c891836512e21e825084e7093c139944b196551861a588d513f6295457f94e916ea046caf84cfb815a01ea139c24f1d9630cc6568273189232cca308c95194e201c64f8cfb0cfa19e408d856b16ea2c0c52a94e916e1518621d89449ba332e46e84273849e32cca258272a2f30324052917884e732cc46f824f19f632cc33e8c4918663b2c8ae9461183610f41a8933d02364a346448c9f192a1ccc3e68ba517163004a61840704a22f1ca8a87330f1a5204a8f82732aba02e497e8805070a052c5208ae11b3e1d64692807b06d95456a5694ed94a60fb2a73ce4708455186a3094a921c133ee6598cfb049d532e23594b388da4382a56d48514494c2e8ae89571e0b4c2c4a044af895e0c8a741d51f1d06192c78280e6a95311e44a254818f523e02a30c47b1289330634b8cc122ba21d464d867ca8a310f48994d2f893a127c17381791a5d512e4ac893ca86b1674af953ff80e221ea9f9c9651c1d4dbe4b29250a577240c15d8678a51f026478286810b5219f25bac73b16e949fe39989fca4bf48cc4a0525592820c3c92a5233861e1ea46f0951ea43f064c0ce8116a2e31614a254e83aa3e54ac97e85271d05452e19b84bea1f330d460e835113f9438e6388e55180542e66d0893e9d9756347654da5993e4cf46d250a790de11ac4a14c9b831e058464d4fc18b521a02765c24f1d9632cc7e090459e5a410623a940ea06b19cc8834fc192aa3c464a084751dbb11dc8704ecb849e32cc7658d151e5a438423691da9d97093c6598ecb23b6503c7964ecb9892093c659895514d231bca428c33193e32543998ba517162d8421d8da118360d4445286ad0da63224742839d16e13a5e40d9498914b093c4aa8da1183610ec534878d0ab6229434188df1802530c6e886971971) (ReplayFast.packedGroup 6 0x1c488588cd1196207c4404e63875a4852392c33d05060a140f4939d0426132416f8724921f430c73147c183e247c21e6c351222a3d1a1dcc28f0f82243c7608c8b298a30d465b8c4b2a7a0ee4aed907d18050ee61dc83cd2b65243e65082570f82322c487897b120a531446d8c35192e32dca708c4b2a7a5714601873304a250f43268bc89d830f241e983bf292a5232487cca129c21f04a6288db291a30d464b8cb72b8a300c399834b121e46a460e490f8f82531461a943d121e2f2431e8caf196e325c84b954118be487479f91c3100a4b8c9468ec120de55e49a752e3a98a1a0c1a2943127c22cd4971906ea87b32dca378b82921f095c3269245121d425e3248625212e03949a7c46525f1491632a80471e7e470c2b4507d84a20f5c5e447c18f82322a460c35114e2290468047c1a9c241f446d87c1168a230461a8cb7189654f4601834b04a22f24864864d183a0e746b8867d14a2587a83ecca11ec2236c3e08b45186a325c65b946f1896300c3998e3596be26d23e0c8c111b638d41e983bf07aa52546508c8b262a520c3e08625155e19f23e0c6490f8138d671a8c8a9cc71ccc4fd8d0309e61e44770943d0eb220fc9a74e359182398c71a8ca09cc7095c4b989050c9219f433c95ef254e18ac07292fd1f7e11946f04e359ec2095c4b989050c5a230446d90090cfa41f461a8c710696491432a8f7f171e2ea49d38bc90e661a440558c7513fa2ad45538a3325ce398c05e8cdb1d7638d41d6833d17cd49166388c5f0a2a4e9c65b946f0e664f1a83ec9732012241483e8c35274e563c1a5953ea0fb1954a5f93a6918353846508c8b20fa25cc4a388c111b623cc47a9009121e188c3128527095e16a4355817102da30d44b38fc3196e53bc5be9244a9df189407180e52aa610ec922d4ef1895230683e8973068a1a0c12b88f311b623d479f8c35248a251c4b39515008e446c2b288c10a6a0a14ab8c01904254916ab88c02a0fb538492288db20fa095c4828c8b186a2d144b383d70786578465b507d9942402483e864d191630d45a28cb7189654f4a77507da0121a0c83e8c8b2a2a3dc4ab8cb4518e251bc62591311791545664b94bf98e251bc5848c5ea48b402446d82572a2a23447b0949521920efc48295570c920cf4a5f8c8d248a3262a8ad00911b6095caf9839b07a60efc1ea88fb19425454311850b262a55c49d38be72a321ccc88a557199322fa45e58c1f0e661e4cab855f3920a555c19e8ca120fb57cc324864d20fa30d2af9c683186a40241a588db274e31c4a3787331612289c62f89990caa563aaf0cb4516fa2f2462582511805560639984f31be5555ea8f95570d55547e2db951eaaaf05cc0b684c8aa3f16bc46655159916520e65b8c712a864c545b28b8f1752325c60e8be728de300c399839f1d09519e3cc8bdc9aa751bcaab45038a2a177c6a9425784ae235c281539581c6474298ed51b272a520a590d5af164149166308be91efa2f2a919cc4118562fe464c8c81177e110c128507b99e641ea641cc2d1946320c4a48966a147586c5ed8bf721fa32127a1d467137937ce2d185fc9be330ac5fc8c99188232044a680669bbb13cc78c45038a0632826e8c3211b45140e12b88d90a052c7e58f923898d337840079488964332c447295a2932b430c6ee47a983ee34ba281d2330a06095c6f88dd1132a1ea43e5951f0c92188c97d895d12be2c823d4c7a904ad26569198dd1262a37c412b8c69132a1f2c61a8c9717ce3074601839f044237cc62592451d1735cc59749959be2095c281878d0cc22d945d48caf192e317c63889950dde25747458b0e9ba337c412b92330a061ee46e88f4312ba495449e4fa391d64c726e8c2571ba2547c32480e301ca188c29392fb1bc218a447f84791615374612b8dd1121e23f44a08a8b08f61d8a7a1d4cd0f1a3d0c29b87cb186a2e3c5d48caf192e2f9c6458c71180654a462587330c5e0d2c59783a90642101c51c8a331b3e368c4cb8af11bca298c220843f04c634e459290a29e871e34ac04df18a06095c3c686611be21f2c47b890f2bc137c6919850304ae1e34a8a8df1262a3e8c7ed850b2012325c5f38cb7183a550cae287331e8537c612b85030fa2545432792332bb60efc7d18ba11b36149c07180e51be21194aa94fa384ae140c3e892332bb6545480489750c9e18d47d182b70f1a3d84af8cc3516ca2e3c5d48caf192e2f9c65b8c712a5257141a5873318ea23544fe8aed166a28f456f95f52c0e42648448b471cb224cc36689b2abdf19f433c92a729fd5786ac086ef2b29576ea7094b529ed568ead18cb0ab8b32bc4248cb6ab5b324c4248c98ab5330d465b8c8b1792312c60195a5aa7a0942acacb65175232bc64b8c5f196e31c44248b0eab1f438c5e4558b8b6e20f2ac0c995192d55c60fe80ab1a5954fe39985a2aa2b48cc28195a4a9b30d0426354b3927621046554dd184ae243c47e8dd08a8315043b647a9921e23f44a0893d0f520c3c3b1509d89e63182587c8eb09e618c477094d915da20444078b0e9dd7161434a8678932b322c638862f11d61ccc6578ba9171e2d9462f84f30a2a177c12a8eeb1aa61adc35d8a8315022b846948d270eb23b8416489949be7257c98489409723003c5c847b992be383a281cca10a06095c6f98cb704ae1ee464b873311ca)))) (q (q (q (ReplayFast.packedGroup 6 0x10561d084149d0b23bc7424a69929e29a2587c79b161d524ea2a94929ae323a46b8472592ee1c92460c8ef118126564758994a2f323bc8bc501991da4062a63c8e52a312d8e09f8b62a0e30eac83845038c76140a58fc39d163d12de19884b6a2ab00a48aa448b8f26122aa0bc8df19d14af64a792bc9c9b239c72650bf8a3a42fa1f3c8e507cd2afe3178abe841f1e3c10744fd8a5a13f2635c45f18d54f2e0cb94c694bb007452e535d90ee4f2a77bc071282d33ae4728ef68fef1fdc675532192ca4d7291dc9732641488e348923a8e7f18bc91141b986b606e2111c73f044536864728da0972b239c5ca54bf91ce581a770c8eb1dc13ae64768eb8a9671e4cafa4e638c7e398a9fdd3fb022545d631e9174a6231a149884db78dba36da9aac97726a94e8620f93a0a70f23a49c34e75869239d2912c8e7244951de4b694769f0f23947c34e4f8c62393a306c8750c194dbe36d936ea9071da4a595473906651caa05d40b25193d1e4768f46a62f17ac98b50ed91d243b2a29c3e328a548563689214a6c725b49b150a792c6429a8aec6d322b951d62c895e8a2e716448b94885831e22125ccc2e117314dd66728e591986088c4c05163966a2ad435d91630c2a32d40658ed9183505f66448c6f19660d2c5d28b8b16c232b463a93a7156a2b4c5768b35144e27ec69c89991a063f9c4f692f3196a558c6dc892910be05f43488b46a5e7532c8f049ed92da0adc73f8cf128ee329a3b3c3d125e508c63b38b6f001a32e4a4282570cc22d845c58ba5193e32246378c0118922ebc656834b080e253c5348bc7091e08c455f89ed227f1ccc9d34abf815a1a4484f423198020e6c81894c317ca011c1188abf01aa0e4c89f8394957f2afc94685870d3a33c434084af19ae009cabb8c9b1f3508c6964823108f24f524fbc1ab0e11088e42682230edd27b63eb866111ba32b44a78407069631bc64f8ba517162d84a428cbb192a01ec052836d147228cc51d8d9f1a062bc46f2899914c634e4300906d13da34944088773212527b60ff8757041e424a03dc94f080e01ec51c8a331476367c6818af11bca266453184231a723f9c83688111cb226cc3b9c84d238e1dba03dc40706960db478d81ff03ee01ec3b9880f0d1e539a3b9c94f080e39646728a8d1302146c4fb8a6520da27b457987730eda471c807c84b198527b651489ed0c221adc2bd49f78a362adc57789f71a7215ea247c00d180231bc6248c89193e32e4a428ca70e76583455388dd0b1e327c39d960d154e2b7c6568ba517162d8465d8c951b8200048628683091d37066568c9f174a2e2c65d8c95100e108a3b3c00d0ece30ca6d0c44b10be24c23b3c00d16de1d9c2ad8661175f56e465c948516c22e2c64f8c8918de30046248cb52ac60d2c2038443136a2cdc59a8b3b156e28945288ad902fe1cf439f94f5246e43a4869900e8ecf00343b38c32972b1ae47c3476796de0034644800d1892003465c9485193e3004653834b0e7629c459a82eb196a56e4429953285d700346008c9f194e1ceca42834b18de28945298a71148258345198aa7080e2e945c58b6104ae1d9ca618c1b20d20bac21e9197247239d474280c907d6089c11286b70dea0a3485847679b424782175cc9f194e1cec600834b290a31bc5388ab52c1a28cc5308407174a2e2c5b0888306da3c6c83480a50ece544c847868f0696101c1b680a520d23c6c59781ff03ee415472c8a2d13020bac28d86f70c211d9e0f88ba51716138c66d8c9510561d9a5b7ccb3001b235c00645d390921ccc90e88110bbe1e3c472892b1b822d7c59c8b3b16de2e545f78baf1dda2b640d988a10e1e1c342e9831920aa4dd25afc8490e6623945af892a9873565c6298c3917e209445db505988863b9c82c94e8a673189499c862aa8a31924312959b0c4550c661f8c4527c230e25e5cbcb180a094462653e1900e48727eac5ed1199363e7ea8d8f1dbd4d3e1b6960d1465003646c800ca69b2d14ad4531fa5ba0a0a971c59d0d2545de05583a122ed43e632a934ca12f194c6d54f4f8ca60f3c4824dab87ae2412696ca45132e096a534c407069618bc0d980ab075609440f9909f088210fc5198a3b1b3e379456c8a631e9e1294661831f20a92296ac482d110010ee60b681a2801b095c1dc8ca1192e1ccc0068fdb0c8a142c452897523e2236c4828bc920120efc1e980ab183a2f9ca9489938f2634b2452d21529c23f6c28586450c4a325c6508c3504ae22943dc8a68914b312c65b8caf296a5714aad8adc8f7325c42f590971209003664b8ca1186a0ee437782570cc231c44528975001a1ee462f87912b2a243c1a590088f7325d463888eb192e1ccc61a93210c9e32bc482878f07360efc1e483d321f2300caf88be7146641da006c97511d6325c399893d001a236c3dc883f18be4c544c948a598e232844758c970e6630d41dc8257051e32dc97194b51b56229459a52e398e2325c650897120de317c487834b20fb236c601490f8c6223ac399890ea0df25c4327890520fa41ba90ac6450c4a3f6c4ae92faa3e325d432983d5120900364ba864f120a0f541e9804922a2389c9b7846b001a51d42b251a986a20e94a28510b8a1617442af5097a0fa1cbc393816d032201fa83ec9710bd637bc393810b263d41be4b885eb0e5e1c9c0b6890300fe) (ReplayFast.packedGroup 6 0x438419a85eb1eea233441f8d97122a40b2281c0d500f608c436986d521c230cc64f94850d5a14ec65a8c490886101c1a58c75166a26d44998cb31296214c6568701194d08c606a8c9f0a76035465c8c8918660d2c6378c9f290a01ec3568baf211e32d463a8a2713fa4f1c55a8b3513322b7c0bf8cb3046232b44a48502846302e42c7851d11064e9c7f382310ed61e4c4998be50876113c9418c1aa11f0d2ca428c6f0d5a3cb4a658cb311ba2564a078cbb195a32541728c9f17162e945b08a2713fa3c844cc8a2915be14742c78615091e330c06580c7183637045458ca6975f40545d74e97878250225d7c0d5191231bc6198c4900f6327c330835b175e32cc74b8cad0d5a3cb41728cb9192a32ec6198407069631bc64f8b8b290a2e945b0835b295a289c4fe8f2114a626645148adf0a3a18542478cc308820604a7a4e979e5a31241a58b8b174a2d84356886f12aa42e460d94c3087a3a12736ce97281d035673680d49eef0f4c7bb48199a6e393a06ad1fb211e235c06a44a78c9e442206ac34b00f6129c3698f610daa1ab41ad881912ea31c465b8a2713fa29c45148adf166a393c62f864f01aa32bcae289332a860efc46c8905274e1e343e582eb2be1035606a87c50c9e17ac9098e35809249b206ac97523e2072c1ea865328c21f1c02692710232045c06a8de1004e0cd423292288e4b0f4c3929212903331c47b08e35128e52d49818c4b196e325c2218c75156a2cd4727893318be20fca5185eb10314c0e4a3834b2966312c63a89fd156a28cc7278b2f260552ce1a58c4b1792101ca40cd7f03e538d67b08e349c0725c43e285eb1c0550d662081f3177d2dbe1998b6e894f129c736c8d71cd92a2654485429cdb39b4650504792e60f4c19e86eb03423e9a736c8d70e66411a041c8cb01062312690c4071d1d129e8fd807b1a42423c14784a71ec2235ca6295c528792b6e2358e6c894f235c61a88d70d5a2b6ca1a9461200631c41a58cb7094e317aa30c3d50caa4632a1ac8d70dc23bac97c4adb91ae1ab456d943526861baaa1acc7119160d2c5b28ba9171e32dc5e49543183a0e847424adb97721ab43708eeb15b62e4c74e9249285f0efc23495a69dd711aca154d219dd634847b0542b92b621bc49f530b8dd6067c0ca8f48a5e721049f05163801e004c0088a9ca27f46dc03b4eeb9dd6423e46b8c349dd73bac14788d716893bae03d86ad051e235c71acc4b1c6a32da6e5cc4f080e520269cd0c508453326166870c96df1f1c4624b0f8a363c8203dc00d193e01ec29dc7332b1a325203dc00d00f6325446e8b6e814f0cdc105876680f7029c03d86ef001a30cc1a58c6f193e52145d28b6104ae19843a38cb312de1a5cb068adf154e2c3c6568cbb05d619e42b5853b1dd6358c8a98919178e335c8898e55029613d4349453b995a327c9858ca7289a14ea587c69712de4bcca3b8a25121e32d4653867915fa3174429856b0bd61f9c3968805123212e446640a7801a327c89f807b16de0034624948518de095c053908f128e1a5c61984070dde0d2c64f8ba516c219846648cad1a72252c6538cb522ba20fc43a8b0f21c231748418bc703e628cc66c91a91e72306a053d3a700f62dbc34b800d1866312420386ef069631bc64f9485174a2d8412b86610e8e33246568cbb1a72329c6e58cb522ba255c41f8875161e438462e81772a5607548418bc729fa02ac0f983ab147228ec6cf909f1a062bc44ea8a63286a0bac3b687730d2654d405350838ca207043954dcb995a0d6ca174d39995a1a5c6198c9f0fae201c9859461088632d2664c697080e0d2c4b5890f13fa317451985eb03e61c9c3288bc693db13fc031417d888253a203dc00d193e44fc0068cb9191231bc6198c9f290a2e945b0825700f605f44a389ed110625246598cb51c1e583463a88dd1fc2306c56f8aa7156a2bb465d8ca70b1e34e46648ce31b82146c68690c50dea18524f6c94719120d2c6378cad1966583463a88dd25e62b7c5538ab5166a325465a95631fce243c9e3817f18ba14742c782310ed61e4c4998be52c2e0cf4409c5e71b9508c66568b8b174a2d844f68b4719ca01644998b0710a6217c4098cc3018e108a0becc8918de327ca428ba516c232ccb068adf154e05f44418c7515da237465d8c95091e08c2281ccb52ac621245c1448f9fce0bac6729055051508c65c58ba5156a2cd48b18d390462330a175c81103fe3492118d083109a32d43b78ed9044e306a0becc6f19660d2c65692f312da4e9c65a9563121e2e0c9e3876b02f901ee0068c9f18de30cc1ad823118ba14543308c49197232245c59485174a2d8465982eb195a123c3ca87d7274e13cc774850315062b846a88d270c0202940ad836900f50bae330800d18662ebc6248cb91912156c17544158c5e1052808c62f20213f2e4038fca90332064a155155a2aa084a95ec641257942fe47590bea2ef0d248bb5395802a4e5252ec6df29ad01de03b8a5ca6bb11e49ae4ef783423bda39fc9490e7d33de4a58cf69dc31e44770548391ca52ca8d8c34f23615136441948287ef21c41fb920f127a1b8ca2654ef90e22574a73c93d0da624fc0d0944d9b521e2c97b8307100652642d5937ea4b323ac1c280cb019251320fac79303e948d61d592348fbb007c92c415d9aea05722f1c7dd0bc5)) (q (ReplayFast.packedGroup 6 0x3e1c3cb8b372b2e274410b91fd22e9565e6478ceb19210d1e16c8346aa5f1b7ca9751b388de46caa83d5070d4d55e64038f6c979b0e741d18bccaaef5134a0c555b97d6305c6048c1928322f3aa9acf29182e304c60a8c1118324bcc6055431988e50c46204e6b873a39aaa80cc13182e201c60c4db18e1a36c47c354b3827e2b2c071846f01360ff40b780b69b5b36b48ba4bb197d6302460891751761108621095c908423e1caef52ad8c46189426f92a5955e1a02165c8db05954a46a4e8911237b0b7410a51a3a50619f433c813d0fee1d8a871c2df042942a631192a70cf13f96312902d01cd3bae181828288730b8421c4a5d85c2344a165c8d92a3601ec16588d71916325ca708c4b1942300c5b28cb717522e3c65795b517ce1ccc3c795c5220220145658bc9015618f47f28c5f00f6527c52e82ab293a1ff410a887f05ba244252ec649158a514452e846f2c152b2e06e83c5203653048e842cb91b2546c03d824b1dd6235c645897b192e53846258ca118062d9465b8ba9171e32bc5e487330f1e571405583ab0c7a06cc7f28c5f28123e245328ad516262cdc1e190612a024bbc35f86bd06921124a998cc3159641c4165955a9fcb13cc2ef921d101e2044a598aab0c013be66d483949dd7092ca8d80ef07ae235c4bd8c9729c2312c6508b65196e2ea45c78caf1f121ccc3c795c518be322c757c4f30c76177c90e880f102252cc5558a850a86010495285fc9aa746f4a724b1d898e13040b581ce80f701ec7f645a39d5e24aa063c5a3206501ee46d8b1d018e235c4b985031dd6235c6508b1d018e235c46c850307c6354c03d8c8a9aa7235c6458b1d018e140c22e83bf072602e41c882171aa63d8446b888311b2122464b8cb719524b9ca518ab51572354457894871dc21e4c62f93a917ce518487190471dfe36226a9c8d71942235c64580c72152236458e88d70a060f8c03dc62f12e6300c64b8b6528de1ccc77c946118be354c2798791156a51c47f28ae1067a1f1c41f807b0eb142a658e850308ba0efc1c883932c1e017c030881d215251248d1942d208e45ba063c8db051e031a77ccba9183a10545e440c791ae531446c8c8b1ec22c7428183e31942300c64b8b65196e51bc5d48b8f195e571412a8c5f1df2307420a8bc9018e2f9c3e589d7a6164912063c0c7252110561a491c1156a2af46cf89d708293be665b845d077e36fc1c880b9042e4b9c77c8f549dd73baca9a5191a55a3e1a1aacaab144a17f41aa835323214abe65b94a3255d511e4208ca8884324ec498438d8556511c008813d08020e3421052af9942312c64b8cb717ce4abc60e544790d20aa4a234d13907a562c6894b1d91b62c72924c30504f946f633a83fe8e831e548de41e58d6e1aec4db8991152e45cc3f687e703ca1d0278ad2651bc23c54924555b88263392a9fd107055d54d6a6b92f8aa67111418c84a2aa4f177c86c88a0963b236458e551991d6146ca9341f9933e396402181f904c55456a208114aa2704dc20154d78dc2123e23b8940818f1e3c31786b90e663bec28d851d15c62aac55b8aef05d64224247858f02fe520c70a89ab1986031c4c441af8d2206bc38454b395aa2c4c450831927ae1afc35e8cc32bd643629ebcb3716262b543868931092a228274dcae11aa2123a565c3ab0f1e226444d86f306322b2a2f1c1b31d36178a880d1011c5142ae1a48449073a496258ec8d716392bae42085df21561e545754acb836602ac5658709139e45d407c818927ad502655589d1146e48d28ccc31911352c7658e8c028fd7175c420878f0e6623ac3178cc3059a287453980ad2446163c4c19475154e1fac694910519c51836306813f23314c0e2c3857e8c1b21d4154860d24bb161c4014b1d963a53346388c8b1942312c5b28b8f17520a3c9d395c5195e18bc4758733196e51bc3c792231df6146c92e4e2b8e6618bc3c78efb0a3a2b545898b370e7e368491289b31c56396292ec78f0e6624a459b8ae31556435451282eb1fce4972941c3452b1548a623a8875106d42e62e591071dde026a7fac92d125210ec41f8f2e9ca333ec1b54b1d851e235c2818b1d0dd62d742e5819b033e06847e98403220e19fc21c805f02de026c7fa4b1d91ae0a3c5a28f612012220c281902d217232dc97c82e508de44246a68f292a9231c46458ca118962d945c78ba9274e528ca378ca917ce54a43178929184e0ea43c98b3716760d347f28efb15c628dc56c851b1ce62c74728875ca173140c46b902d051e402485c92f922123ca46388c8b1942312c60e8b65171e2ea4a378449073a0d2474251098f7e207c7db93671fa6585285cc8d7051e32da847c1d102d65852816c071027a19f434085a91fa60d14355840102e22d8c7facff50b1600641574ff58b0e0aac0364fa18ca649c25d7c8a1101e17823b5c3511fe91c062b181a50a77174438345038a06009429d45558ce233c44868fa08a77516c6004503804a4022118cb37156e05fa051cab31d4246a203dc8051189009603d80d5193e30cc11885030a761b4c65a8025069631bc64f8b8b290a2e945b086ad06b631d44fe88d5156a2bb459a8adf1c9e317465988dd192a1c046568cbb10923d5456e82eb297e24cc10b851b21de10ec2278c1b1c5a0e642aa8be5017213d470a80a28e0325bc3698cb50daa) (ReplayFast.packedGroup 6 0x36fc072845d072246cc93240d781ae003435688d7179652545a28ca1196e4e9c61a8c1d0e661daa5e5c8d7168a236c06b8bcb29c5323606e83c51df2406a5e5c8d7168a236c03d80d7001a1b7c1e18bcb046a0e5406e95a89797120cad342cb9942325c3998bca81af0b2c06b88d72012236c46c8b45191a32dc95787d707c6220c625930d1a85323646b8b4511b2236c1658d130f8a01ec32480d7159601246468df10d5a54bc23794b31cea149c2b385d1196e32846458c4b19522f2431e8db09ceb4bd45c28621294d37c646c88db11ae514481694c12b7e00a49948214991b320ca978c8c9bbf58442004da18b0e52ac434919c9a8732845b28c0318962f9c5d48c1d28e2325c1a4822109ea451c5208ae11b3e38a48349137205d344e06b83e311ae236c46c80e111ae236446d80d700f62b2c37e4c8388de1d92634c8cd11860c0c19f4b4b9d562e023cbc3491ef91bf65e48c03192e2f9c7318c5e81c3325c62f84f328e1035e805807b05961bf429b824b01c2235c8048c57168a1e5c35686df01ae322c6508b65274e2f246258ba92aee2d2a06bc64911b60f5c0238c690666423c9b58f4902320c1406b944f004d1e5e46b864911b61e5c311862507ae40b429380d71bc22e14199822f26d5038603d82cb0dfa192446d853711b2092c46b9009168a315c6418c8b191a1b7c5e48c4b183a03842248349055650ec8388fb7080a4db2646d1090c4a40b46f04c8391ae192446d83d7008e320c884902d18d1320e02386df18d21d941998da926d5315e1e18c572366310e0728de08bc72e140738f8281c352544418ca116ca2f246018c97189630745d48b8f0c7a0d24224940920e22b5459b84050822104c07086ad1b4224c442e85e281c31894956862901c2582c007830725091bf646b8cb711b61bf260ad4ff0d012f2e3c88d268dfb3054a4a88d90596235c5a2807b0dfa2f2c32690091e52312c60e844906920e745388d7097973284a4a804b168a0b2c3e3807b18861a0c65495ef10a62f246018c4b0d5a1b7c49483ab1795310ea4a8bc91806325c6258c1d18be528c055844920f624aa37ec7c711ae01ec8048c430d5a1b7c65086fd07ae320a37ed3a71896307462f92f90e661e44279876505520ccc3df8da91f6e09f49b681f1080a1bf2621d1091885320e0258bc91806312c60e83ab179637aa60ac07b078646cc46b88db182a310a62bc3c31ad60e4c2388da8982b0f0c8d98c152a5d310e81687629873325c62f8ca90f22349c6ef8b80982b0f0c8d9923497972cdc60e8449148628dc5e48c0325f20d2491c83331d76085c0f8827e9763189495695c8973f18ec31e8bb696fb188c31292a725492dde0d98bc896973e1c5cf4b218f1e42b46a190610e66177c3a08eb70c7613cc69395550a861c341748691049a01dc4d444218c7a06cc386889709450d1e2b385650b5a17ba165d00b068e344c16588d911b610822e9cc4118263d1c5ee4421a92a546cad184211be2259c6418bd11642301a1a3cd13292a0b2c00686ad2a3601ec2e9864911b64c545bb931d17962df459b89d1146e290c5778c1511b248cc1a3839b16963e221a3d315068e2b74285862701722ec4611c38521da56725e5cc3721422f2c6464c15985230fc5de8bf7080e07ca5bed58516f655944984b779ee22d2e46b897a8ba7235c65b88d70cc201ec165800d0d5a344c5a588d91916092c62f88db2a3618ec5bb9495263a0d1c3cd85d2969725ec12594952a3603bc32683d711b2236c4828c8b27621e343eb8b4b196d2dde64795ad19262efc6208c552b0e06cc2ef8fc6868f0d1c62145d38ba62df461045d396ee30e422185d297f732046438c531ca632125bbc849184630ac603863b09e6177c399938727ae487459d8a85101e204456c8b770a852e6e203863b14ca2b54836849d204248dc86c4b4b969630846218c4718822df65f78b7d16bd2d2e98a8b4b191e560cacf8c9d182a315c5fd8b3716762cf41ce863b09e6177c51b8a8515b2266c3868543204244fa5a5d315169630c46498b7b169f1ccc7f14b4ba62a21245a78b7b166e2cd459c8b3b167a28dc5218a8515de29447768ad9133642b45a58bf117f218ec27985df2042150caaa8b7780ee1c325a5c4431092101c82c83eb1696398473a8ec91f160e740d8808d236a34ba5a5c84918262dcc5a58eaf18152d3e4248b4f16ee2e6c6118c2b1d5f1ccc7574d139a26235c165951b23b5344e46b897b00f60b2c00686df07862364acd92f9276208d41ca80dd00960e441838301061e5264401827b05be19dc6894bc1a4ca4f52210cc2123a6310a1a3d59f17822fec1288c2c859701ec16588d7068e192446c93b0868f235c165951b068e236421092aeab932abcadac681262619f2210d51b0596235c46c93b10a6e322c1a3897b00f6092c7b888db20121e5c3568cb7292a108464b8c4b16ca2ea45e49577966e3f9631e94088f2f18949478fe4868f0b2c46b897b10f2546c03d88db11b24ec4acd8acb068e1ab4a9c87971946313464c8cb117d232acabb8c048f2f24ec3cb95b39952300c6258caf28322f9a1a3c62528a20394a608011054a08ec1fd83470621566e1e18f88ab2f201c9798f6d17a936c60d98db0a46b1b7c30f92651ad547f631e92348f2f323c6208c8119262fe46488bdd177e))) (q (q (ReplayFast.packedGroup 6 0xf0c8d94ac591b21b5446b92f911b62d5c1548f612212423c8cd8ac49ec30fec20181370cee10e476749cd91ae236446d89cd20e2297e65b8c1d1e5252d47b08a5ea0e3235ca9c800911ae027c46c89cd11b63534aa48a9ba8fa52d48388cb6939b236446d88d700122a6c80c8a9d139a423c1878ac5907a0b8459987f78fee377a54ed0191a9a460409b93a3153a10e415a949d15894066030869526cd2a6e46b953911ae3284ae28009013e52d446c88db1a9a552480c88052a220e6454d839096af11bc41b82a925ba374c1cc8391078a2d5a3ffd42d1f6e1ffa919d4bb07f6100c16c94cea3a751f4a7091d2a3b751f4a4a91d3996e528c62f8ca12636325a71ac9750c9e3ddc8f88e349797179438d841d1796585403151b58052018ca7892f8a347519463842758f8a09d497c88cb119a0c248ced11f08720fea689d19b1a26121289fc7c504ea4be443488caa2131a542c295bd233612141838802a2031cec3f44a99a96a32dc64b8caf18962f9c7e58ca8939b121436a813d139a2a6495d508fa932549424289030daa4d9a83dc5810b71350e6388b65196e2ea46258c1d18062f246a18edf0c66104c2088a411aa2563c971957ca0e324ec80ccca1192e32bc6258c0322022f9a52fcc4b1806297c7d0c3491fc5350e62584491a853c263998ae51e113e26ad98c969e8f325c65b893b2b653be636a838c9d832c8c757d513056939d639280e09c2f385c73a8c5498b33164648472592e21f1c3929097009539d6a338c8e972f1b5497c4b93972642945c891631cc62e5a732c2df042537e6ae080629b63240ca084da1887257026b5c07106124b7420183fb04fe04dc15a4d4398e2300c8bb8bc89a270c044654c159a0e0a9414d941100dd2f2e196821e8fa31f4413c84c696bf0f540e58fa096b70f0c6b58da907252c765198ec895930d249694ac192064d9a54ec587251a240c5cc94e495370f1477f4a99aa4a0a8c5cc840094bf24ec6fc49cd827a19f2314cca1192e3a54aca8ca0871b035c09e91812b8e01b206bc0712605027e09e8471220e240ca9d4009851e002203dc4631281002603d80d70012003436f88d7201218a4324809f071a484c65b9495139a328204fc64911b6402446b86ad1d824be452f9495291a1f2c6508cb7013e4e9c3c78cae813f5254a468f3719165314acc8c1d166e2cd45718aab146e2bbc9d38caf013e2b74023850b068d027e9d38c3517522e3c5e487330c7a02ac1d08e65238a027c2114a5f8c92323423283930722188411a82ff00920d1c4788b1c8c53402446b807b0012003436f80d70c520e34a4a8797194232dc4e6cf37274e30745f38733073e4454a63479792e60f4c909833d0f8e1934041804b263d0e364b983bf191a0e3493293ec8c53236480488d700f6002400686df01ae3b0497c93b10c5211945a883912aa60c14186925c8c5353146508cb7186a325c657954316bd178e055837089770e842d1438d866a119458e4247861a200a004cbcb0976235c0049009194232dc9d38be71952307404ac793203100de01d80370c55002646b8bcb01ae01ec00486490bc6518404a86df1b42091c1c68b84812b18949568aaf012a353400a846101cd178e03d80090c92235c25d80d70bc61b7c12388db11b24be422f82a9106e583c96e80610b0a085440094af0b6a51ac5ad45e38c92188c3128527012a0aaca2288db11b24be422f9291106e536c10a8d7c812b18a404a960b08be2d8a004c8d709762f2c06b807b11b2344c00486df1b42091c46d8081071b004422f876481032d6c3268080848f1b7cb05845f001d02060408a9d14be2b245608a990f2e2a6a004c07b2bde0d146a185e300320aac1c682150a6207bca7f82470012377a2f1c07b0bc6161440e8c15139a00ea689c8d711b2035c03d8eaf11ae36c22f1c07b1a2657ba25dc8db00f6035c46b83d31796236473a86df09763be432487cb231a21e497c845f06623d1c2f182a5045e52ea2f1c5e3027e441c201821324913d1e0238767050600a40f48df49df30f4c9d89213067a1f1c326804b05060a146d49265060a08bc6fad39d07f512ee03d8e750dbe035c46b83d317963be432487cb1f12463497c845f06620aa441b83fb08064b7425d8f9f04fa43e40f88aaf0c4e142c6508cb7274e32bc6fa8f829df301ec73a86df11b2035c46b83d31d5e484c19e87c71b4219340258283050a36a4b058e829d5f1b7c64592f91e8e117c41b8ef92ba139d646c807b01ae235c1e98bcb20e257bc73a8eaea0e3236403d80d711ae0f4c5e586490f9646343129245155e35347e3c46108be4be273ac07b01ae235c1e98bcb2bde39d46d8c8d901ae01ec6d891a3055658243fe845f10fd3e0e6018c1d0692300c60e8bc91efb0e8475d4f4799164be422f82a92c162b142c38cdf10063be6402883f1942531464b8caf18be1ccc90e4eafa76239d64b9833d0f8e555a6f8c071027a01b42bf82af0b524d7a6d8c07b1796035caf79283293e2b146a1d60b08c21d8e22f87629a271aac09b86812672161c01b4bcb91b6035c22e88d700f60efc6df80e516a20e4480d88d917961884ad392dd2aa60bfc182883707f6100c20e86771efe138426384f912e64ec25e5c0d708ba2f2c46b88d9077e01ec6df80e520361bf4a288b0b00212f2e03d80d7077e) (ReplayFast.packedGroup 6 0x243d687870f0221b496e82af027a236c13acfd307fd08be00487f711ae08bc46d94c511b209d420c8d4d027a53e4aea82a5047a0fec20d82151a6a559a20cc00911ae08bc8c088d9164609d68c0800916ae4a0c33c928d0fe63cbc01b422f845e00243fb88d72302531441188d917622f2c00c800911ae0d1446c883b0a6614bc3bf887d060635f4184827507f6101420c82150a6a2c2a5d8c8230012235c8c088d9298a57345d88bcb8f66559a5d8d4c510762df6294956690f30f4c11b833104f9208e11780090fee235c8c0838d10464a0c3dc91490f6621e2411c8d70f4e1ee4411960e96df325c6578c1d17ce573c6014b5b880a2c2ea378c71183a2f247478c02845f1fdc46b8d07001219e433e856b027a2c2ca7c8c1516b657342c588db07f6575411e806111b210140f8821522aa38b43da800d107e49141178b6f195247b49d34b6f95fa28dc7c14b5b982a504420d83fa961719f409e87f711ae341c004928d26ce106c7c2803900762d0c0378787291e1d8a3fbc0090fee235c8c088d91e7e2c2c9418b5716b6236c8168fd324f253e25adc3452b9a4fdc27085a90d5648bc96f82ae96af46041c6914916a7004c00880369617341c33e88db11ae04dc09e8b0b29f230541fd82b52baa2c8e9fb862311ee20ea585c67d026e04f433c8d07251a161401b93a3158b0ad4aea4a9d996e30746258f651537112454c49cd86422c7a49accb72a36550245ccbf90692304a3fbc8d90012235c46d9181205a22e43d987f725063f4c3dc83fb29f220ec152923e8fef002445c87b31a9a04dc46b88db205a46043fb94f910763054294803b07f60ad499248b991ae2364a8d8935250622e249ac8d711b2546c3fb95668f7346041c691490026004401d87b89173559c8c08009071a452443cc0130ec520ee3c38781061a21f23ffc7b5046e1e1a3fbd18100120e3494687630f661ee401d87d19e5e21cc00847b9a7f2414a3b1c52f20a618d643992f88c5321f48c445338f0608f40f695d9273d09d63d9923d047e09d21ecc78b20a607b4aec42759ebe0e4443e83c523a909be6228b5318b108ee34d93ad19e21a7466b82a31aa508bea36946317fd03861e18f6e81ab310462287352861027e3c392dd0f0100363da852f1a3a14bc01c878680130a3c0049009013e0354368800c813f236446d88d70012027c36886451fb618941ec80e112ea08bc91d86351bc2117c13a422f8da218941ec90a9254e1a54481841d04de1d8c1fd40e18012027c36886450c4a2364070822f0f8a1ee2117c09f0012191436880e10c4a0f646f0823b1fb6149c46c88db11ae52d4117944323360c042998bb11e8e14d63e583d725d114ce80c8ac12a4a2ccc02e84390fed08bea5a86d10c4a0f646f09181153a00dc43c82a5246608bc95743d9827a06746a6423b91b6235ca288c5701ca5304adf8b231d820fea070c09f00121b447ed850b0c8a0f8c46c88db11ae42a4953869501c22df48388681027a476c45c8a9c81c3002404f86d11fb64a9c340813d0c8a42a4481826f0d32142c31288d911ae432403f80e112e21ffc3978f290ba2297c70b94e118be328465b94a317ce2f2401f863f0a810386004809f11ae54e446b86d11fb6142c46c88db153a474a04fd00911ae0024330809f12ea08ec07086ad0daa0f643278c1d25f22f2c71a88f918d6101420e86950e62072c8d143d987c6236446d88d71cea1bbc31440e1813e00244ba88d911b6235c070864f247618d47e38275883a35341ec83fb027a04dc41a91b481c3027c11d83e311b2236c46b827501c10f6680c960e84eb027c46c88db11ae002437786610e4a18a211dc00912ea11741df8dbf072209d411d86d52b4d08ee1df845d001225d4562823b0396194431a841d098509d618282ff0806131c0e58efe84770efc22e800912ea236446d8d4d158a3e7c8f881cb0ca624d43e88118813f236446d88d7001227344b8809f0daa08ec299864f0f8a17ac482926d1a2609d41ec810b094e40d448142758f8a344c89f82748a6708ec1f188d911b6235c070823b0012027c36a89cd12e2236446d88d70dde1f1c7b0804b25f20ccc29985351a26510c8cd85e904fe2dbc16f883a8a6b0ccc3e388d911b6235c6b58535223e2dba299c66115361d9211dc009139a25c411d864f0f8a17ac48293bf24d908ee004809f0daa297c35689cd11b2235c5cb8e1719064fc204fc9cd07c6236446d88d7001208ec04f80e1013e002446c89cd0476235c4b890090f8e14ca29ac3331ad623147d48da1107514ce9d392ef18be31c46508349121d027e00488d9139a027c11dc7c520dd027e46b88d90012027c97c846f230235344e689710a6614d456295dd1dfe23ec397872b073217a433a823b0a12138401c453596ae236470b88d70a6a002404f92f908de3ca41e28b0b23a20e4405c821716b6328c63994f3223a31825adc8d911ae236c79493a7194254a461c4b578012027c52fcb5714bd2b166a68eff0725297e6f08b5a8a6b27341f188d911b6235c004901914be2b04151881f29ca337c3df8e390a6a4c5c562907181c23d864b887c7212d2b1697c86ef0cc20e3454dc43b1a85297e46c88db0012320c04f80131bc2499429a850716b60e5498b83c51725273646c88db11ae00244e686d525f22b1454d8a5f16af)) (q (ReplayFast.packedGroup 6 0x2401b88db083223640b187b5296a0044aea82a514ba46f41fd94c1071a32dc4748c171796304a0b1c16300e204f40d095c710fa14ca0b1cc39002257541528a5d1d5e058a20cc00911b600dc31a87a7083224d452e92f9027a2b140368587062a4a0c3fd802b0ef22ca249ac419001218d43d987a71269106600486350f4e00dc20c8b9714bb452443982a9100619dc52e8dde883300dc36a86d1001218d43d387b529f210643be8a9d11f211bc1c844198c6a00243d38835005600dc96f84191ba6532420144199f8a106254dc6eb27ee027a31ac635006e002454d8b5d0dd6027c61c960b27ed2d7654d86350012236c01b813d1687068456288230b0e0c547e983fc958b067c0d090b895831bac9ef809e953718d401b800910762a6c0388b5d0f7230e46e993f69537002401b94f9027a068454cd53f080518d600480370daa027c61c88251172236431a48b990e60aa44018dd30b0e00ea412c6d51bb2003c4114635801200dc36a8c390da253e43dc8dd30c6a209498092b32a95209601b86d115391fde18182ff0f051ee618283090f0518d601b80090daa53e461c809f11b608dc4d883091ba600ec29483091bea18d234ac69517fd1a665af86fc8d2b324c5e28be31cc6316a2bfd1f112ea193c2b38f77009110e6571875f06ca28921ffc8b92869035e4818678806f00dc00480d70f5a0ffc21c80191c5e004409e95b48873002401b80d707fe25c43d6876310461fdc6d886950872107419d87b9002611847088f7a887300dc00480d70f5a0ffc3b188231b621a643dc857f09be10e23dcc7ad00e20a6c61c83fa88731a6400480d70f5a00dc1ff87630c52235c46d86610f02027c3c3886d027a1bbc21c83fc8d33002406b87ad006e0ffc3b187f7104636c431488d711b625c4377866105b22e64462886d002615fc09e84df1a9a1e1c21cc43b08e2090c7b08d4287ff219456083d98546207c3fe42b580320054038846110fa0f620b1c1e903d61e0c7e283fa81af058c00c803711ae035c00488db11b256d409e80112baa0a941ff87b50f6623c447b88f9042a426c16e82b507f631ac21d8cb725de23a454c43ff803256d409e8011047a0a94aea88d911b6235c41d8c390a660c0c1fd83ff05ba25d48f8821507a60a0c482855100950ffe00c8c3f0b1619e43408699027a2b120b1c03711ae035c00481630f4e20d43da88db0ec60844ae68629087236c403094f1083653e409e950b07fd18a69fb8fda887310e40b143ff8ec657343da87a711b6084446b88350d0219f426f89030c520a6ca9883fe88731ee400488db0f661ed402680d7006e23c447b88f921360ad421c8f9f2a2a577221ccd4d1bbe064ca7c42b5856a10e46a647b980121ecc01b88d711b630fc05a80d70f4e1ed447888f711f24d1c84d890305a62a7415a840308730e44980813d24c90ad67e2846f03264bda0b1c0d7006e235c004883b11b61d8c9fb803b0fee137c2948695120615fc0388c390872236441a816312ea53c420e93c30421058e01b88d712060a6c34c83fb00121e0c41f88db056a058c31ac3031ad609f41eb804a8873236c12082371eca236441a821129e20e3665b92ef1536312a0b1d4b52b664e9a06bc0370012035c0b187b311ae0e3456088f111ee426c0c980112baa0b7c8a4438d871a1f420b1c0d7055600dc46b80091582236c8048163087630e42388461027a52d4200840505ba07bc1198cde82c70e343dc82df2ba9035e00484390f661e9c01b88d720322b0405a80d70c6a341c0b1800f1732452231ac6351686161c59940d79582017446d88d700e2035c77c806d16c6064c05b88f10ca61cba21cc03711ae002480c8ac111b60174412807101ae3be40368b63033a118405b84390c9a366a412cc3923021ee441188250b0e004c4398b328873002401b88d72032236c560805d087252d403880d71df201b49b88b63087606740c981630d06027405b84052012320c3c3852f1e92337e9d38caf25de2f9c625952906920e746e84c83a012090c7a48c7125de312c62f8349073a18c484f4439990630e43dc84392745320e2388ef88ec704fc3b18d0698b31dfc4634c3f80be3f421fccc8b0c5e31c2117cc3f182248e45fb4037806e235c11780090f5a0fe262bc29f08011d8e7e08ed6806f08bc01b876308c2117c008476391ae00243b187a70f665314ab380090ec61e9c3da803711ae002446d8c570022575487191488ec708bc46b800907f330e42308c56806f08bc00483f908c2117c61c803729f10fe646b800918b21ecc3d393b1006f00243d987a711ae08bc3b1813d027e0fe401b928d2506337a3b1c0090f661e9c46b822f0d0219f42d4858725061aaca4c817116c601b401bc0370ec5316646b822f001230e462bc8db205930e604f8da91a361e0a5e5d5bb2ab52ec642188070e6a2d5e3f3953712551066185878a845f106411745359eca51bc6458c71189630746f68610883300243d6841916ae25cc46b918100121eb429a88230fee0d146f8809f002614a419a886d0105106600487ad08322d5e7178011164704f46a6441991ae460400487ad0a6a208c3fb841909be15fc340886d026e1e0c35582ff0b6e16bc4634823807200ec3c347f78cf219f409e809f09be00ea29ad1810f7221947db8b43026e35a220cc8d7068a) (ReplayFast.packedGroup 6 0x30d271ac3dd04f9387626f95b49c2f0f447e7406d80be160403681409bf311d4ae04c15982a46e20d4c1a9059937d62e191729be316742cb87049bdb1edc9294dd399521cd464b4dd18a5213826d8d6151bf1369e3db827c9b4311ac43a89429b1f0e7c60d4d7da51a19e433e858502663edcaac4531a51a19f429881971a8d2c3e39e8b0e9ad70edc1c94d53835643626a6d29700212bae6538cad192a201c62e8c6f194e32246568aeb193d350e09d95b49a0f11b497b4cdfaa0a027a66acc391289320e62e8cad18c31e6c64a4c2d98e2312c8d48c1c980f2bec5efccaf195247b464b4bcb802e137c3be867f0622050402e82b2978b21dc9294bc194a22ece61a94e918952eb637092f6973306fc7804b97965e352c4de4b93895e162cada805f25f92e4637088b8970b08dc3c24b638362127a5aec945033256d43408b4389be1e02594c071128a0664ada86810032137c8c44b0b90d63462562c47927652b066258be7192e30d47ef8c0295772f0496e8eea953b30d460e843d153730d46258c8b183a2f246018d8f18e129765ef8c2c92032b842ef90ba84eb1eb413a48ff92be1b8492848f990e6494a45cc52f013d209611c83c30fa33ef47b7463589be027a299c7b504720f0c4d887871a363dba284cc25180e47045d9450190e6200a01dc03700761b8423b8b22807700dc004803b0f5a579c13ac86b273d00ee01b8275007611cc1bc80090a023c549e688ff2765140613a803b06f200dc0048f1510ee4cca13ac0370012257c23188d727664be201dc0370012140436e82750f660ad401d800f08ea574a15ac019002214bc43b8bac807700dc28086dd01da002413a87b30f6a01343d3878d056a00ec23a93b312a623f447f88db0a110ffe1ff8bf88077004c45e9265146a2e448b190a5003600ec2ef894f1dca2aec20cc8071ca643fc7854275806e00242998275001e11d420c45338022529443b853284eb236401b800904ea254c3e8854788ea4eca13ac2b5006e140436e882501da00243e8887708ea01bc3c0893f09be1e0c3dc88db046e013413a85470df909d613a867e8a8f04dc7cf8547224618d2412c03700121c6c3e8c01310451c6e43b806f0a521e02280c03700121a6438d8501002200243d987a7056a1c6c00480370d32004c45e92f7146a2e448b1801b107e21c44a78abb0f2f1cd49f0471b801200dc007869988ea4dda280c0110a0118d6480810e8a8f04dc7cf81d102211426a4486fc8a0300dc004882318724ddc00942b5806e454446b8e1c842330fc7e994d482c7290c7354081900e44d201bc03701021b5400482110f5a058c36f9047034204f40389343056a2194ae3918a856b00240b18211010201c401b86d50dbe04f40d087ad208e4d0c15a88db11ae106c2e58403080a07b43c3852f28c22c2a20dc07115310ad63d6801904861e0c4328a988103002410887ad0102087e71780108103058c00482110f5a25cc01b809f043e1bac30e8905077e236429587970a5a30e446d8ac10832020210fc21f0022209210fc86d066a386c7d4871b043d084601b8211034204f40048163032a01c415a87b5220e23c447c94d8856b236401b82110dbe235c36a86ad08360ad4285852f09be0c543418508856b00dc10886d50dbe106c80181a1027a0ad4ae3800911ae53140cf86ad0f0214040368dd301361fe404e83150d0632bc6388c5f191617fc5548eb48a03161c27085010629106e01b82110dbe058c9a18f65034204f415a95c70012235c66a86d5033e1ab420d806d0136172cb07809d02de161405b831526161a0c2f985af2726142c63883f91bcd1426a628caf192e31c462f8c8b1dd2369c75a45018b66142220dc2b50b0e00dc108800902c6068418a852909c216ccb07438d966e2aacac742b5806e08440d0813d0dbe01c40b18009153201c443e8019056a44ac299423d859e0aba108c009006e058c10888d7047a0e343d38a5d25f10e3661c809f0dd614b430e960b170a236452e8010847b002446d88d70da208f43da87a70f66297402692651bc22e4c2808b5e847b30e404f87d111722092108c8d7001208f43d387b502c6236c10888f111f253e4aea91bd18d50846004823d0f4e1ecc9d88009047a1ed43d388db042220d43d98163006e1b44a7c845f29e20e34ae6852f25be374a1c6c90302c6002401b94f9047a1e9c41a802b002e0e343be84df02c6002401b94f908be1b4446d823d0f4e1ecc3da804d29ba1a621c6c45f25be138433b858126bd08f60048037187253e43dc8dd30fee027c0b188db071a0064aea823d08060fec46c86730cee107441a91bd07a60a0c2a3800d0a0a1b442f885b8871b002401b8c3929f21ee46e9809f00762a6c29483fb0012058c8f888db0836236410988790df9058e01b800902c61eb446b838d003238bc00886d5027a06842e595c70c6914d61fc85348c6b236c7e98c3f1d010e36004803702c61eb446b88db071a219482d83d9289204dc31a86d5168524d6625844918391de63088c0c8c6b30e445c939e871b002401b81631dee1eb446d88d718720e34411800f08331ee46e9438d8f5a30e400b8013153621b43dc87f712e223648ce88c482c7235c0b142a5996232643cd8c6082c700dc00488db083223640b187b511f20a9436f813d03424d04ae38a9c854b)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x488c2039031165e07f451c8a331b3e340c4cb8de514c642241318611164a010c5bf8672862300ac12088750f16142c3c184790c1a30cc36e8c6f191232e435683b505be1edc6008a8315022a1c32b8c5d0a5e101c1a58d9f1bca2b5c2ef858703e6184c3869551178e02e40d293fa84df1b743068c3310ea1ab460d826f14c22a041888be52ade142c16f43118c1a0acc61942df91f208dca1387b7192a3ba462e42b3887a296c5b8426f9bca336463794551836184421e850b1dca55bc10b8feb17c901d641093730a8a14ba015c02b00ea00244af924c80eb00ac36e80750a0632cc108c95908d6107c1fd8309127d01d6015924f196500ae015886f00ea0024a1580818f5a4caa03ac6dd00ea140c0159041196501d6370802b00ea1e9461c855880eb516c01586dd0d5a01d47608e2f0e36005c040821104de090423c941c84df32e44379315186632546248c6f194e1cd420c8c1a842338bc4378333046e0b541088ed704fe369c1ee854d08f23a3c15988c6842321bc014821306220b7c49c88c48103005c23a813f281e08446ef4075805601d4040826f08f21566a078cb284df30cc36e8cb90d5a0f6c139826f192a515439a8c490d2a156460d46959b962fca2acc1ad178d09ce02686dd0cae1b8493881d102c205a402f816d279219fc67a8b54810311d4a0788e280eb1ec45e2402b8dba00ac004803b11b201d43c6808111b6329464987351862321c636862f188e21dc3568bff0696156420c8c19158a254c65740818dba00ac00488d900ea00ec46d808084a70d44139408181021a5464840818fbe1e34356855901022ee412983c52799020643b80808fbf30ac2ac879d17a101d601588d91f7200ac01d800900ea324446d8695985e31145fe86950ab22f8234ac3210696101c0fe83a91b4632a421d8953276501d6015803b00121b7446d8074890343fc73c407590ee01d480187b30cee4ccc129c25309022fcc61d8c6717ae30342038807087a44d2240c62f1902304447790a284a730a43178c2480eb21dc35680750f66094c2ac8081a6664c5404084811875020634a843d0fbe2fcc6338bd7080e02023efc43d11de106439a878317f2515c10b8407163d1a566098beb172e2f3a20cc43d179a23bc79088d50a1629246fe878484e723bc79042538f6621dc3568c21184a2fb46158735100e15649878bd10eb60ea41908adf15d2379450c825b042e30d43c289530a162b147b1861080eb15641298953158a01d45f98c3b18ce309483f8dca84a7317ca3e827304a6312a139ce53192d094e5708b11191639e41908be680eb4c5403a8bf118aa2f541398c0a80eb120498a841900ea1cd45fc8c8117ba515c6098407261a177c21e913914ee368c53387df0fc63bb41294481a62a2fbc5e98c41181209ce47790fc80eb4c5420c807517f22f7460988ef087a09ca03ac8071ca613cc5738ae113063ccc4cc8d3b15b22c4400f88ef1d2201d45b98c110d1e1a442408ee8883330a46158bd10bbe106233bc237136115663da8bc48057516c0154511974a2e2c1a88a2713fa3c847998a2915b22b7c2858df109da185491b875b05aa03249058be48283329c6568c95100e31bc6248c89174a2e2c5b08cb90a6e394c0a08adf15ce2b8434786911bca2b6458886110903177c2888e791aa61c32015c6dd197200ac6538c89180231242818481202a32ea240c47507c632b464f88410e761ab436e8c6f2446521417286611df60cac80a80008657210439d8efb0a3614745d28b61156a2bb430a8ce30172085c6868399183500066568c95100e327c4208ba516c22b8457d8dc11cfe39cc0008059135e2a5c51182950ced00ae01586dd19721ab443b832b194e32b46008c3318920d2c2038481192a4dcc10b8241046e515460d8be5087a2732240cc6f10ee156434a8a391a0626f4240469590ee2cb4240467390ee506c24045598e6a43f47908be50a160b52195c877005614dc36e8cb90d5a11d449f897f11ba329c6568c89180231bc6248c952446156403e832a8ab321dc240cded17c90cae4038ba516c226f40fe83a906422b7c5738ae91bca266450c8a3d1fce096c131821706562344720913725710cae6ff861085ab1edc5c24279990a32045fb89bd17b500ae36e86730a061b74356802b0d0656340a0cc5d194e32b46448c6f1892325489085591ca500ae659867304f200ac49c88dd0dba1b8466f852f09be005c33f81412456120448c427991ba1b745e2804d0dc221dc32b86ad0f062e44120801701da0f6ca4486948057237436e86e1056a21dc33985f10d5a1f5411b82d500561e2c2978bcb09be41ec195867f00c6058413c42d58faa08dc43b86ad0902448c13c831105670b5415942798faa195c13b8279279a49c46008c3318de312460d8d21178d19ce36e867310ee2bac65946778fda37d45b5467388ea24fc4bf86730cee36c2339ccf10ce634426d8c6dd12fe2bae46e8aea8cef19dc23a893f12fe1ee448583fa8d2b1a5462e8c89189232545f292bd178d19de6598475127e17c477c802b1b6216e433b890b1bbd36c69d68db09df311d4483893e9dd7489c2624e1d9c3a1a0276bc2371d97011c13f4ec18f5e3b2a75ac86b0f5e1e12757c479294d3a3e19994388ba7174c6154e81808e49b273acc9721ce2f9a616cbc9185a) (ReplayFast.packedGroup 6 0x1ade04e8f9a8d3350a44388d068a9f21342a7469583da090a339d42910e211ec97b455383a2000401590e108ee45bc2a942498ece07a4124460f98be1e5c64b41e5935639644c481e50192407a0e8c1d1196515664ac807a83a3074400085030ab232b44aa94d721c11566015800103a2140c44185588c1b104424e455990f6154c87044098a3a10222aac31f1012226a0abd0ad1aea226c44c815721b1154e23b89448a9f089c95b41d180563c140e84419a99625020e8c02b1dfa32b40e88257197231bc65388dd192a10645b845119fce2b947394419986631243b4800100562e5c5f292ed08320eac5e3940321c11066624840719120d2c55f8ba517162d8411c90e102ee11eca018945178e20fc53481b304a207cc21f8a3914762bfc4ea8ad91a3e45d4146860f19910dd611c9426865703646b541d191ba07420f2c9b31302032491041d180563bf465682570056515477e8769197200043308b6117162e9464490e118de329c6248c1b192a30cc0bb83510e6a201c21e88d5144e28944fd8a49133228a457e8d0323523f9c7298bc718ba07441cd83a317ca0cac02387b7107e4f543f487e7042e0a44149856b0712032418a8ff10d0618440f285fc83a30d445128afd144e28a44cc88d51336292421e838506ea03243f487e705220a4c7f881d108131adc308437586a210f47d890c103a10cae3db8b5c856b0ad464442df80ee150a15acc6f1892306c6008a3f178d095e0008edd04ad0ace656807d17c9095e015800116464382081cc6118b901d662e84f3192901be6678c8080030004004802b00e221dc49e88f119a90006659802b000211ac58d400180de30cc01582b3000231bc6448071189201d4a54847910ea21dc96e825726f64c1408191ad1e4a137c6a38623017203745e3865f0ac601249e98c010696101c6d681f2820b2f1c1288b7080eb00ac0008c6f00ea21d47c0893d0147241ca4c407580de00ac159800118de322446e8c33194e306c1a88cad00e2325439a8075193e4cf465d92f318ba025c5c98d470a1647aa04bc017012d01d6653807126ee21dc051830b18ba01d47298b9315ce351c69d80d58a163ba2051c07126ee21dc295830b1a8e01d45c9406f805611d44a08945061201bc48590e480df00ac0518c0100020ad46248c6f0566322460d94c30692035455689d3147241a446e8699267a306c6568c9f0c1a329c420873b0ec62e945c58b6100e2325465d880725e6506462e91fd012e4a545e395b500de142c325811b1a9a3b347918625080a2bd405c8ec92362336a06ac02b0d324cf40008c9f056a31bc1598c891dda2bc446e80d482072e4c757806e81ab11d47c0883f005618343b1869900e23ca465d876d0a16351c311929501ce54d406a87cd0206041475c8abb17c256c4acb8be2812f149c94a400b8d76002a000ccb30c0e025c281802b0566000462482b588ea2c6a159c86f1a1d000630380970002140a0e8cd750566330a000c0970c0e32e4172802b0cc2183423a8c89194e028c60088dd193e32b44208ba517162d841f18cbb192a201c00086bb0d6e330c74d8b1120c2226444d831f21b21fac2c789991601000665d8c9f0e7632b442083e30c0e521477d80010655028e21280a28003354465d858f000104d68d69422814730546fc8cf0812f493c624860710ee00ac9bb830b00e21a6403a93b508f25154183843b127a493c77e8cb905ca322405186bb0d6e2d845c58ba5186632b460d8c9519860d4415a80850bb21064653928f2b6a025c09a89fd14e2074456f8aa714c229047298fe7056646a462e839b07462f1c7cd8be4856b1adc35d82e517162e944db89a31986181c43b830b276a325423c8c1b16c20c1c21d807100de30e415a878d0a6e37b45f2832107460b7c5318b110946055437f8f3d00f10b7e1d1832117162d846a88fe7056629945098a4303de46a40f895fc8567054c03cc07921b23394204849c828310246724075802e01d43c540a39912181c015937708f25154185924f1dfa21dc34c8cb90146005c9da8c33195a306c64a82b30a163b943c28ca71d3e1e3440381410a223172159d37708f2306c34c8c3306a2181c43b830b1dfa028c00b93b5192a32b4a2a861115722af4543899b01da329c16f82b317c903b639a8f208147181c9bb847928aa0c1c185843b10ee1a6403880ed0f1630e428580750c2201bc9da852f156a2af46f6854f0aa6367c4cd8c33195a306c64a8be501460e8c1908b2f178e128c60081a5022e04441ba81ee88331ff49c8890d2a3901d626f930480571b8401592f911ae3cb4015c6dd005601d40048311241e254c2aa83f9083115560048311241e21d412088f10f0515360178f1c883300ac03a800907ba0c44907895312be50ac30686dd0d5a32bc6388c4b186a30745f388ef087a0e8c20c850b0c222af44cd8a5b20111066188942b0012483c4a98caf07ba257c43a860d16b2236c56043dd8f6a23e2188c00910ea1b8436e830b060e30e477288030f664c8a03ac02b00ea32cc137c95915b501d636e802b0c1a140c01580751cda32ca03accb3005621d465680750f1a23e43dc8be50ffa208403e40758dba31bc656802b0c1a30cc6248c89174a2d8465c88750d5a09bc54582410f1615543c180750a1632541888be50faa0c8429b88df1802)) (q (ReplayFast.packedGroup 6 0x6fc087809d0332068423683db1ee208e427d8027007205c42948781026a20fc33d8c6328aa10ec6568cb509fe07342ac4027a62a51540318027002e156c3c0850b19664e4464a8c6f2ac603b4653455b8efe158c2da85f328b1034e1418281066e084a01cd26501a600e2258c3db1ee256321edc4fb008e0f441a295c3128e12c42598e3305061d9c932921f033a118423681a1033218b432a86510c96043c168897907b6237410943db813a018402e820b004e005c9c685630efe4e442c58f650d02318c2ad8b3507b5156e6a884ff90c217fa27dc04707a20d14a30833d28661d9c93281bf09f60b74264896d196513ee02395c3067a0f44a198767046613fc0df8e33068a018c10980d31d0614a427d85630ab6006c264819d02de043a2adc8b1234d034e1e880b101a513fe02f80610bce084c27f882d18b2158a2accaa71a9224c465a455392b211b4261424987a2011c12482828a631b9c00086ea8a0707147e14419995a327c6718ca6849f000412743db96f232d21a2c23706620a0a069c0d3037e3e6a188ced50c290c2e31280db0aa50ad60eb82e9058208ac517832284eb336c30042738002187441d426f8bc208045028aa480db427464c400f8e6a201ca2e8e8c80030004369800f12ba235c49e9255001e2364007803b00021b4c00494ef11ae2c2c0368c35183a0d4490a8c7111de45444ae8011224a24f441f8dd3144a2bf45ef856b0d0101b600780010da62574004801129de00ec47f806c81eb30246208bb506a203d20e8c3a5178d020640f8b491189003e04090e1001e0744659406d80021b4c03642578bc22262108c6510e4d074600086d312821a5c9b840a98642087437884a28103003c65980010da6457418789408057543c6c9401190ee24f2007c00112ae32ca000c001128e003c0088009241e21c449e8311175900460088cb3001e00047968fe0802332cc007800104de39b4a86400f8002251c00786dd127a250418786990aa5003e000800f0022002401592f90dc223fc58594cc8057251c92693b310ee53340408d18803706fc41740119966003e0008947015207440158009158a09d40078013002222f400d894f285e28d2015c001128e02a40e8825708d200ac68a8de1272d00ae00080a904ae3b644a38469127e00ac43d82110a05095e000894703a2543408290e083a31b8479c410590de269a054c8d7020a02a40008947083102a608280a90a0600ae370802a820b0004054950d020a3bf4281410591be02a428180012a1a1b84870894727660c2c21d8e0b235e0f6c13982b4815300ec05485590dc2084487040a9807600044a38f11000200ec822950c8057493c870400181522364054802b00120744438893d12be50a45858105007600043399125260e095c33e8625068a23f43c14257815200ec000802b00120744a148871127a257c0828b0b0ce6449412b87b30f0619f41a2c34525062b343fe4257815200ac00481d110e224f401d9429281614bc478878083a302a446c80a9001200ac12b81d10a6221ac0828d3d0c1d0746054800903a21ecc01d810504ae23fc015855b128211ec49e886b033210ec6fb91c31c3a158c9c9804711b62a6a0e8c2570056156c4a081991b1202a4004802b0ab624f4435810504ae250423d81d08abf0534638455b8ab624dc3b881050152256c12b803b001200ac79f91c30f9a157a3efcf9f02251f363e68b93268a56d23e6c7b30a5220949c9455f8152256c015810523863cfc2ad877104ae23fc01d80090abe2e4cada818f1896236c47a88f31f3e044c54e455f907e1ecc4ad852909c2157c2b58655180e29046164771820a02a44ad855b0c1f20fc3078c8a83a320fc01d8c3503a2183e657860f1951156e0548257005614c64a2847b00122ca45ae4257815200ec000802b00db004c008800f2b6a4c14007806d0b1507466088351200631946088c85190201bc47787351be5041646b80a881eb30ec62288ef22661cd488a40df9452185a054ccb30152095c64481d1000200ac87080df0ce6237423d8f81107e03946a3850b193e3b64624855b1866325465d873301ea1c6c5e388df27fa0e4c60082170736101c055834b1a561dc207ac47b1282242429840dfa1c230cc60d80df1a8e036c0ce8bc71636237c624944b1801037e46e8c1b18664584624843d0a1603d499e8c9f21c2156c6568c9519761ccc06f883f0eda2bcc69d8ee918ba1c6c08240dfa1c23e0406f893c81eb4384a1483f701bf24249b840a983a2000401590e10d323e048f0887b015203949f18d471ebe037c75640a98056074400090e10d3225044ac8c491f02478443d8cad107e329c12b8c89274e306c0bb8b8b16c21e5c62e871b0a562f1c6a38db70c7a0e940d980b9155e15ac33e91ed0d0633c457e8b0116060adc4e88ad9133603d4387953301511ee69f193fc8ec732747798c8e8e37036c8ad4699833a066470e8d468aa7003c5a941d183a2154c0158503191232e40008cb30d3219cca1490e10332502c21d88711866156c3408cad0ad64e9c46f8c0118360d44624945518de530c2038abf0e3645e42038d9f06d60db46a88ba517162d847f38b2f17ca1aec0ff81f719f61a0c72c952b130244ec1198dff09b11c6e1a88a4114c63d1452d821717ca1e0c9db878a8d7735446cf8e510bf9) (ReplayFast.packedGroup 6 0x2fa66028c99186e31345f48aeb19452f665ec8c0e97eb0cec7ea4abd8d0a2af25eccc7718a22f645fa8c29177538d66818d269c67113c8994e2f80e22202622cc21020a2e4204dc09b22d90ffe70d83ff0e6a31140f98bc29843503c36d91e081eb03d46104e1ba16e2fe26ffc93f034224f252ec44f29bd174e98a8a370ba629726fcc52b13a52fc6a0c8ce8952b394c5f845c58b8a0a545118a9500d61b24a3a4df7928211b454d4df5839625dc2644df1820a372a6f6d3c5072137a67a8842d26b137861b486009b974dbc54d4dc1839636de32887308ab34864902855906e525fe4bf878083531c240d487049b6300d460d4dad8856369e4b789189b273cc454d43a781860e9c5598ea121d908c61188f0c9b23496c3344d89834214c26c1c94b1dcd35d65b989409ad71e848df4d678986132418083408db71b6c54d4d5b833e2a6a06fc0df144d1f4611c87b10fa1354e1e094009a9b00649dc4d4790d22a6a15dc2bb062934ee902836f24320dcc1a784132251156e1d481fd0f261ccc5708d9f1c521d74902836f0b3e13b4468855a9a73064c0c883989a571e3c42595fb113134863998739045513ae4c284eb19c92fae3e48bea9a330d4488a8fae9a2b1ff440185ab0b1134467d08dea9a0f068454d4cfb877636fa67ac46f2355324e190879d04b5280e39984ed09ea008c57788e51eaa212456e8a25006624a40ef8b35167229bc57d8eed0cd2199485680910b86262450f8a910af2201c7c98d1f1c86348a3b9c1df0f1e1ccc345868d058226ac8948a0b0eba280c1b0877285831e3c175881105811dce0ef8a0306920d743b982288a9f23b42a74c5b98b63cec649448588020fec0cc848499c321249164cdf95c2354469c4cd588ee11d454d4ccf962a1c125a9c94f0bbe2d4a037c5fd11b201ba664c3491ef91dc63b88ca08e873e7c3a14cbd85561002445c97711153296236846b153512ae25593da95774f540388aba96470814591957a993b14b44e9463998de2f1c31c8c5c97a321c45e88ee499232f1c31f8c5c987b16ac9bf8c3c991f067c9384c8788c20fea640c873153531b69c1830718cf118454d4c6580c61a9419b91e698c3318463284c10662099443e878298cb064c61c4c618992130c1328fc50f05316631586250a56197a62ac1a11e55314e4b781c326ae130a623c7b1067a09f2620cb371bf530f63f98780903b219440e88c7186316943fd4c2f903a17a44614c2d883a11842624c2b84721ec45b34c29815618fc0fe839f06923aec6a58d5a984b0f543268904983321b454d4c158e5a1cac2f5865c98271b0c63e4c0992de358c2614bf7992e1e745f34bf392ca49325f7c6e30a562fb616a8a9a97d73b2c71a4be3859e0d025eec01900c216d49c24bdb876e406a5e9d04d1a6e40fa266c985099a180223cc47917212f46566880283a7011c81580dd1d4606540e94b738dc62a6a018c8eb240500be017803125862dca5e7c92905f224b25e6c7ad0f6a47da5e5c3d11b050fc650e8985024e0fc25e2c6c32a052ed64ba8904975b07cc5648c08972311ec54d45d39486289439985d2970b13cc5db4b7f9d2a1dba5aec5df20212d6602392c496ab2aa479d4b53836619043874b498d6626d2015c6d700552cb6469834d069e262481389b710be1dba594c45d07312c9616d834296470b3c13f4b1b8b0a209c34d94771d9d2c2e3428d5895372a6c8704b03867a1f247ba488f94222bb412d888f256d2c06514861495d70d2c9dd477591d63c4c3ba4ad791ce40fc361900095832aaca0a4abf88d20e5a55ecea725512ae63e38d66953b1eb482d4a698c9e29a254dc8d725f12a5e4a595ae94ef1b0c7584a698f8a4432533c05d05464e42478cb4511e2322a52dc51527022b7251fc6431b2128d60b986a8945f00a4039827a943320942fe4a058c42067c04f49ed8c9214ac3d989d38c46027c0cf8626939b0ea419081fd11d211246f583491d622cdc6d1821915c628dc5128411082642241b7873719c11f763ee892892ff4e3c3c348239b9a42cc06d93e686eb32f429682390f560dd49bd88231ebe4de46214979966e24ca0b6c7270e5e05b403f48558ae621543f3493992ea193c7bb49378d721abc60f8001181d050620581409263322c486ccb711ff1acc63e48fd89b644f2478c6731792312c60e8cb718fa06cc31e86b31db64aa2471c06f0c3a17f245ec6b91bd236e2458c40107f606648cd482fa142514cab2482598be13cc64b482189e6260a40fc5e918d12026607844918791fb6a378b6c8fd71fdc70d47e38db2191431247cda5ca03e23b8ccb72b8a24a23b3c23525811d0e8838eef07f9058e6f5844902c62cda378c34918391bae7b4956512551b9e06188ef0c6e477a370c80f25611b7611c8d348da7143c2898cc48d33133428f42c19a4a226c58682c1049a280a339cc7d0d0a322a30ecb9f18a618fc5de460fa0560e541c986d91b51156e6cf8a7121a20dcc1a785599302104c72c44ff8e8629c2258c7b51049091e566824687b7067c29841cd932229fc30a86111e3a000c2904039814e27b2013c04707a20d1401c862d0c96194401340398ace487c29493dc804f0f6c02383d1068a570c25880d324ca06fc01383370ece0b742644027ab8612c410987670952011c1e8834501a6499423082ad033a))) (q (q (ReplayFast.packedGroup 6 0xb3c0318dbf259202648b682af110a209c11d85448c1f2c9c5e8453381ba0f14026939511b65222284c0dd07aa183a25dc0dd0c1d0d0e361881920990c0e110839f0f26431a158c6690cca053c2678cdc84e70d240fe89fd163909c61a481fd20bd099632a87b31209087e1e2864d205632fc1328b51043d0996326902b03423232117d3eb08ce422c3c3421fa7ee18847af4213834230e20d6cfb9195904ee34284f30f3e3922073c8d9001207bc00683dd1535035e142828100e60bfc1a18b2500c220049bf813480db353406940379cca084c0308fd48027304449b8c0c801b002400680d7002620fc33b80e6802700243da800d01ae27b40008655201612c446d8f71002600dc46b81ad1ec201b2073c7b513da000497b87830f0208cc294916d02761b5498540d780121ed406b86771b7a2a6c00683d700121ed400080e70ca63d840e086d511b620ec70e81970fbd039e0008009001a07bc06b80130f6a00dc46b88db00022d1465b90031eca20bc3c18781042e142c0738b37148608bc45e8c7081cf2d1465b8f650fd9035e009800d0012000401b88d7107e035c7b088db1832039c0d681ef8c9a036c90041ad968a3d9418140e787ae03646bb40d7801212c4009800d00121ed400080371686194c84b900b00db000441788d7296a40240368f650dd62cd46038bc10ad6046c34087130cfd01b63688c9d1726366a009c00d00121ed400088d723e2004c3268c252016484c4a389ed2a81004e00487b5001a47c446b80010026275c46b800d002600243da91f101cd004e00487b523e20f5c000803712e60cf4aab90470cfa419464d8a9b03322f2a006c0090f6a235c00088db001a004c1e98973067a419403680d71272411caab867d1efe131c0cc8a9a81af484c392865880db002483284b1067a25cc1e992130f6a1914324955700962a6c0418ab90dbe1dfca7f867c802700340048013035a01b469e93cf0dbe3062036c00911b6004c00687b5043e0ccc036821f0096035c138800d0666000401b8339056206b40f7421f809606b446d8009002600343da828304ca006410f86df000200dc47d8b930c49099600482650c8a1b446cd928f0c510996000803711ae4d320d6c00911b6004c3da8233046e01b206bc00911b6004c00687b50666035c140823300db0024000803711ae09cc9fb806d13a5035e0068001006e002446d80130f6a235c13289b111662414036c6452699004e46b80130012000401b84b100d9004e0008cb6801b0024000803711ae004c00684b1201601b65e48dd3186a31c462588c11839003600980d7001a236c03686450da24a3c6cd406d91ae000401b95a88027003400a88db00121ed400083d300da004c0d684bb050a21e40258a9b0dbe34f225dc3d3002a236c00487b5273a084c02e80b7266a30e40e784be80270f4c3da89751272012c0098284835b035c0048001006e235c25881ac80db0cc4036897501ae00340048001006e235c25881ad04e72a6c36f813a835b2ee40d6406d86620f4c06b800d00121ed4000803711ae2414258862d00da06b41398a9b0277005c6a1406d87a61ed44828017000224e4322806c81af003400b801511b600243da800111ae251ca6294b507a624e4482804b0c8a004c142806d80da52c441d406d866e240c49c80170f6a19f409d88b880274e74630400d80121ed446b8001001a14245be8b790c6a26c411b80131bb201b44a394b507a6070c06b86810332131a036c001006e00240068b7d0a661ed431a87810a5201b44d882171eca236c98a88d719522f246578c1d2a86300c42184ba81af0cdc06b4635800200240068b7d0a663d9401b88db11ae1ed441f887d0ffe08dc3fb8529009601b414183d3296a20bc31a86ea90fb000443e453380121ed400085331b7a01c443e4b7d80321ed49fb8da30ffe21f25bcc8d70002531400680090f6a00dc5be8bb9298a1e1c11c81ac8607374c61a943d1805003600488d711b61ed4000803722da08cc68e878310fa0c0c7e28071001a53145a1852b177203a47af81ac9687235c073c00127610036004916d04661ed400686451a6a366c02580e707860a0a006c0090f6a45b41198783107e000401b800d01d224e47af94b5201620bc7b2892b0c6b2cdc521952c8a1300042c08634835b32dc7b2946f16f22cdc55b85091ba62f2460e81ad18e10a9626484c10326489a036cf65195630dc60f835119620a9464c806d287d18d631a8b430b15368e29687808c6b21f42c580710c69058e4748162802325040088477153512063d08321100e12044de487b88e624fc9ff887b272e0c248728403085202640a14bbf8dae24f25cfc3490892252c6d14b85973e40cc2fe8b85177d0b4e19d82d320cd3ab60e186d921353a9e1878a9a9d47064c84d4c85979240cc6454b53995e312c5e48c8b16a6317a5e1cbc319092ffe6258bc9183a300c645944b186921d643a8a9a97f30d245854a9597fe2a545fc4c5b8d0a505462d8bbf1ca62eda63ccaa916a52ff63598f8697872f0c63c941517f93a7e1198d349d2b508443e4e8f8ae64eaa183c3071c4a40742804e83a41e36247834e6d8696289a728c44f1a3131de7ee866498a31a7c6b14397866a528207fc0ff072d313621e8d18981f018402e86a526c5301625c81bf1a8e528255ec63b1579) (ReplayFast.packedGroup 6 0xf3c6f68ca3107e3c7413c8347152a2d4c5c28bfa96a735445698b52868f2fbc69e4279879e235c76080010022236c78e8ded19463ee43d3804904f2386c2958649068d3c76573899918fa322c601941517913b0646b8ea1196d12060558820879f235c7508cb71896004441f8ca31ffe0f5c1e78ded1f72322c62f8c0317ce12049d34ca39f723a841478ca29d73257c8e54ea19d423ee2755caa71bca40fa750c8431bdb235c6544d7d91ce308c69b91e2831b3a8489940c1818206323d3c8d70f4e000475547a7995235f43d3947d0f6a37b463e8c971ba62f9c62f95cb002204ec6454eabab9632a270dcbe71896325c62f84811805328ea268ca29bdb1ecc6becca1288e32ba60bd5c5194130361ee88651d8235f454d4c0b89da1d725f0c84323d92f5e3db8e3097a311a41de81cb1932130c16c8dec9207240c7558f5492bb1edc6de4169822a05a48914475927a24fc23a8b72909b1b6c2478a9a8abf00ec29c401191b2004207ac84d201d00462af801101ea2574147886b10ee2f4436d8ea31535157e008855f0db621dc147455f9e56235c0088bd7061e10ec9758be1051e21ac54d847b0abe402429c834b25d6257480488d711b64bbc6388ca91c363dc45b74be1a9de0a3a5ebc95d12812f5618795208023236c008828e94b324fc49e84750db500464ae801114b24c54562cdff134e2a6a52cca5929de4e9c4ae92eb127e24f436d932b158a1e343d687b3181a302c60b9501029a3e7252cca5929de4e9c4ae88d725d624fc49e932b0f1a1eb43d987b528fa2f545f08bd711de3e7252cca5911ae4bac6384cc1873e402252cd0091982235c477895d127a4cac3c687ad14b133064ae893e94b34e9ca77947d1ba609c2523c22114b23ae207ac8db1e3a11e414794ef1e5614e478e86530c8a18b446c88d7201223dc9778cc1148e0e8407a4e1b9ba62f241d083fe948f194c46b8bc887ff23bc93b40f5a62a10ec47780c322663c945208a471c36367c51486170a16027c23680f5080e0ffa6b0c73309e635847364f2d880e45da795c011051d3c9647788d501be29242858f8c977702ac5dd4f1d851e2f464ae8547a7662f42008c95d0022151c36d4f1592364eba789c7b51b792cc67498b3102913c4650e8a2c9e0f11347d64f058db249f2780c05f0bd216cc8784ef992ee0cf4779c5eb26c13bbe47683491afe2b2276ec7570c053b6e36d893c916b070c4bb88b50bd230b276bc8e71f551e163d882390f093b561e282649d9705c43554ec18dbe2a6a27fc881118900fe01f87cc86a70d4c27f4eaf8c4e036c04f4ea78b5e17b274dc651248539e6366929e9ce311942338a9a9c9319cc5844e479c8e065c4594e47ab42065c00b4e33a6ca4c9c36d4e2b86724d82711c7050e12166c7384dd59cb21b840ff876090bb375442e91a48b333ef41c844a180ae16842cc84eb20ba128269ac6471a69387634b86d1215136ce3238cbe9a8b21746a24d9b92c6219c652893e9b0b21945b38081159935d63d8833d24d2231c4bb90ea9ad71b24226892c9a87072c4bb8bca9a6b0ef425d4d2b994a35d25cfc52b173d33fe2f589770fd6306497b4bb5877e2ed2670c0bd0142337630092e501ed32c63658d84995714acab645338c9a14ca30dc0b90c35326e35986850f1e25244818b371556280c2fe4c9983960ef42634c8d8c62391a630cc4510ce206c90694991bfe11f22e6c5cd05da26ca61dc63b0f3613cc408831f25962c4473c41fb8f3620440fd908096070cf42f587c91606233440d882b1066365c711888b0392419c75384c4986f1b6406d8a3e984711347ad4c1f90a2112c49546e9878a087c326901b001240ac0d086e898231ab431095171251301e0f687fc83a70f0432581d297c70d3c052836e8cef255c33b8a8b17a31b6c4a04bc19dfa1ec41098d7a977b283411544eb8bb21d6c3ac81f709d52ede51b81f2973f190c4e94b9b8c8e40aa5c9c953127d1f363e685fe9723322c2ef8cae83cb23bc0f240a9874602a25bfc94f173500ce019937496fb253471542b1803e0ac25bcc94f2a4d0b0602b82c0965b23445964b778f1e3a6a299c21f0a6510864a784208a6b246c29a4885a96a221243dc00110f52d464748d10969325246d9488f8f1e223a45ec62f11792d0e1ce8b9e964f1ccc6954b1b80022c6a2d1c8e90b452c964729190963b23a46114b0f8e662dfa47ec01911f92c064758b0e93ef1cd4979476b91d21daa4ebc34922f124de46b9616926b252c7e5490391ca3382307c8710c1d23ee1a88e3290ab1cec42a48f991da33fa45cc94d169110263178408801723bc005441b8272106a0d7c63d035d153e4a78d6a85d71e3c175414991ce48b20a1c78f0a9d04e609c916c81c7038c8b640b1816245b209fc13f22d90216042916c802f005c0a14147802e052200ac015028d22ce00a814281d300540744885996e57143ff892a90fb1a144fb4771a9c224343b84629976e2ef4314903890f331f460e952d179231c452380c30c661b0c580483b83923fda3ffc935196d1fde04e80b902291fb66458b7718951f7e07283928cef2a2c5c8465998e2322c3578c7c8c6b1b0c6068449187518a65de86b317750e361c689288a8b23e454d42bb966e290caa1952c8477240c15d409988ba45a401a841f18d613042618fbf17c6)) (q (ReplayFast.packedGroup 6 0x30720f7cf371792550c60e83a10b4506ee6b686df155e35a49a941958f6a065482d81bb13a6191432681ee83771ed40ca8787042e12c406b88d720b632bca5a900911b2402c16883f7079e19547b880470ace4bd44bd87210e324a320cac8d701ae12c446d9009201606540dd8f6504f200ec1dcc7ff10f10b468058caf0abe20fc3c1821704f200ec1e742798a7220bc6258c1d17923cb463841bb832a0f743da852d13da2a6c02581bb03de1b6432287e326a60644119909b11ea4f520f7c4b101ae235c46d94b511e200ec5ff41bb87ba2a6c25888d701ae1ed44328b6704664d4c3f181bb00761b7c606957308fe45c41dc86aa8377235c9a987e311e1065628584b101ae0f743da83d703760b443c18217046609e47b085351b464f7c32681ef01b618940cd81950136045c058826b171220749bf453591ae14d4805427991ae402ca5a8caf04f20fde7b288d720120f3c01d8539105e3cdc5d28b65171e312c60e93a718be31c4203839d0c62313458f89d71d6239342ec831925350f3e63e8c4b183a31c41a4839d14ed09e613c93de85a3142c46b9009201620fc43294b5153609e47b2852f05a22cdc59a8ab714a20f3c01d882f0a6a2ecc6ec811b1ad10f3e62d90cb18e10b4631a803b0dd509e646b864d01b624143f1897a83770f5c3da80470a5206ec43282138efe2aea0ddc04707ae19543da83dd1536487c7b888db11ae236406b878304664d247a48115037607043a1897b17123edc71c87fd16b20b448f740d787ba1ed4000801110e209e478987810f06142c11983cf04260fdc1eb861911b2236c67380d71c0700a473287fc99cf00040088637a00619cc6388659183a23bc4128e988c33256c11b43f78f6a21c410983dd1e261e0c1e782170f02142c00880010c3231c46458c7d183a0fdc83e46198f6a21c41098bc887ef1abc31b8618879f21c45b983f711e60f3a06bc04701ad25a65d2801d12d20112016cba5003a00b46734ded92ee13140e18a9a9b43547c7ea4d0583821cc2426c9611e82213267fc33d19fd2c0e77c8b031062358a67fc3d126d52a561c88a950731331e1dd8099083e3812662c2010eb92ea6055863f1c310836663820c85fb3efc723408190ca206c3fe87fb118a230c04082fd0b4a0cfc54d8d6300c624640b38d051b092e965d288d7175132ae07293e89947498c1914c5b98fa3b5c6384ab983861c8c6a3949083d30cdc031403787a625cc19e87c71572236c14281e9006d30e63218caa982753eca4583bb0472311a5fdc10f022619440264be992ee32625ecc0e301352f0e6a387fc97271b5c4b28da11b952d4e5c58b61198911ae49f893d08d61b6a53ad36f1a8e2b6c76d44f78f6249a2268c4d10cca18442c890050b8613dc53a85208b3f267c4d089d919ca16542cf91830c052a561e08efe94d304f46824a058bae1ac438244cf899e15e243ec6b510f9172628f85c30b9219924bcc73906ae27f247ec0dd07320904416c82d153521a698095ab072520b63238f04901339c48e747a790d21ff414e94488c6b24a431a892a8abf52d47b28c4b17921ffc60e8c711256030c3198b3715ae290c63e91a90abd1cbea41885f089649ea354c673166e2aac2ff46358c6a20222f9cf4d0c5e138c382910b0c21174e3d68b668b6f0ea42dac8cf1d5115763d9864f020217aca3088d90afe012467f85290ad217ccab04173a3e20f540e584c7098610dc16c806302e605bc3988d330aba0132283c94712ea259a253cc1318e1091e46d94f682170fec083c47108de2a6a080c7c512e217ac083810100c216d46344101820e1e9c32787c512e2241408084a7021607040e38a691536136c701882d0a0d0406083864f0f8a25c448287a7078a3d3c2f588d7002223642f988fd09b600245348a350202042c31385d30e5d041e3d3864f0f8a25c448285eb11ae446c08587310e5e23642db81070fd64f9454d88650daa1aa402e911f18d1041e3e289710bd6193c48287a72236042c39885b711b24c5c3978101020e0f147a788d7002200249bf8a350d5201740b38c69042a447c2e985270db2026c54d8d132b8e091cac845d3a92a1ab437680710b964f945f4883f0ba516de03085b718d1174e41785d312f11e9e2f589710f8a193c0248a690ad2136c78088d90a0d11ee7f88664868f18fc24041699d4205a4008900a82d305a41a38fec81c311e407043c9846e4ccc97b88f508f64d044a24347868e328c7dc87a7107e0f247608eb911ae32a4625900909624e9c3c0878326664bdc5f38b970a5208fc23d841b0a710f2641f87a71d42328c0b483c884273c3c1098b928793235c46c900925de1e041fc8cb71ba623bc1a4850b00021964790434782d20d1c760800111ae533446c8c711916317c63e8b912022325a1a3cca31d421e9c41f88d7196e09e64af8237927e4cac49e4169994605a411b83d513da23641e983c911ae1bf211bcca30f4e20fc6da87a7194605a446b883f1b463a8465b895f120a1e04a588e2682d3236475088d7196e09e43d383471946402446b88db107e3ffc3c1800100220f3c3718b73140a422c11b804d152a05a408b4a958ce63c745a98bd917f6316c5e143cf8c4a25140ce8c38868f328c41f8fff0f4e1e046d18ea12962235c479893d196d09e646c88db1d82004446b80010ce6) (ReplayFast.packedGroup 6 0x34e02e886510361fec6ba804d11ae2f943fe8c5d274e25b446f8c01083e358c216842f159a160c2d288c90f160cd425a84b91cc614bc1568a9b178e4b1c06d810e8103235c62e896d1036020448c80d3049e1a6c678869717e9034e46b881b12da31740408d9b2916246446f8c0101a60d241a58c1b18664fd43df845d02ce3e146638e472399039e4b688d7049e437467840d38d06317464f879109e61ccc4fe8df315be18b464886310c761d746378c8903fa387434f86a118ca2f92040c8d709e6327c39988df1802107c619834b01a6366c040948b067a27f45f28adf1d89034e46b841f1866358c07388df18020d2c2798c9f0e6617a464488610c76366ca458df281032e9446b841f1866358c073904b1036237c600834b0b1a101464f879109e61ccc3eb8b611716366ca508cb5291620fc63a89fd11aa2bb456f8a551a8a1db43b7875d0a1e075c0ff8a9307e243bc1f6406d9ac6206c46b85e711ba325402e8c9f00da2f943e4924680bb219402e406d8ed2235c6cd948b196a107c619834b00da07f43c9808113fa373a040c1fd00da14dc46b8d63083e30cc1a5858d080a1f5c472808118de27f4519836b01a6363a073c69b28ed034e6b185e711ae107c619834b080a206c2068371178e02743258c0504b902065d288d7186623943c981fd0ed20d2c5b088830c0e52b401289fd18ea294c8258adf14662ad457686c301021d6c84c840d06e2520ca5f902f0bf2029415f861507d6061c2a64081974a088436188e50f260d241cf81fd04e2289c53889fd133228a45368a11148228cc8e0830304b64b841b5836f00860b140ac85fb0b3d01be3e4926880bb25b402e406d92da235c71b87330e6a327c653805d8f5e206c9348080805f43140648eaa8027035c1ee87b511b2235c46d84b1032a00bc0368939153601bc06988f3002620fc3c087830a5208cc073805d016e03ac0dd806103de30f40d441bba6fe2cca075c03b2ae6026c07584af0cfa1614355405d832a01b43da83dd1536034c47980d711b2235c46d84b1005e01bc009883f0f0214a43c1823301ce017c02e883d03dd039e0df93491c2d004e49c94c51eca402c073803b00264c2c79f91c316b1039e49c94c51eca402c6318929166e2aac07381bf21f202741fc86a881cf19ccac740d391ae0654036893901ae01bca6284b1005e3d9446d900b0f6a3dc40698781107e004c01d8278802714e415d801281a71ed40ca83d3120a01b47b888d71272035c03794c507ba2a6c258802f1eca236c80488d92016154411d883f0efe034c1408b2303e207ac16388010ad6039c01d81ba81cf2ee4a628f6518c619cc4948b350d5229bc07342c7907e53143f9958b062a09e66318673071908ee0368529005e065449c88d701ae01bc3da83dd153612c41e988db11b21e0c1198e03050a0cdc0f7883d0b5606a60d4880283df1ed43c1823300da14a401781951272235c06b83dd153612c446d87fd035331b4566813916b60ff2073c665177501be036819507a61ed4432918d12e6416c19e8549119501b60ca88db11b21ed4036886512e60cf4392808280db01b40ca83d3005e1ed446c806f23e225d4482862d0962235c8048c1d18e220945e4899d222501b601780d711ae402c036803b094d01b6356819507a600bc3da88db11b201bc8f8804b12ea035c2588f6511ae402c1ee806d1536070c0d4843701cd06a605a872d146a039e261843b10f101b603682331536070c11d833709924e74142406f805e235c06b946f11ae035ca62900b096200bc7b287b500de20fc3c0850b01ce24b446c81a92a85039e017900301ae12c47b288d711b2402c59b8ab70ef2039c29c81a9807618da073c44f18e222f4645406f974a235ca6290031eca402446c806f007614e40098b37166a2aac55b954316ca2e3c60e93a718e2322ca1e946f18be434445e86150b1e13545c880c9130232bc3cd86e11eb1004e6698013125101bea62900318c619cc4948b3715562862017c19507a6235c06b84b12012236480583dd0f6a27b40178c2523e219344a389731f723abc073852d0ce62a6c06d81bf0c4a044c356809d00de0fdc412860280df05dc339883f10a2213c3c18233010a2e945b28b8f183a4e9c6458c5f104a330c47483490c7617646f9402f8f6a27b40ca84b111b6235c46c80d720160f74025806f0a1614b454d81af005e00ec36f81a903de09e441f8783046655cc340867d0136161476542799f72235ca628539183a4e9c6458c5f19a6353c77441ef81ae236446d81950f6a27b402581af00de0f7454d900b096200bc36f81a911ae531401d852d07a64d4c11989b1050220fc0f895b70377550c7c18d79125506a60e181a8835f1c9401b402f805e070c36c81a98c8a25d484d402f91ae402446c94c51f7209e442886730c3a06ec5538ab11aa2336451e8ad30c5207bc60e88e907422b246648c8b1a8200bc16381af035109e646b900911b206ec5538d49079e07be47f8c8a837719cc5c288e280df1ed44f6819511ae035c258900911b2402c1ee8d1d20b61e1c3c08217107e2a6c4e98c550c5a19142f894c5037619cc0f782d104f218ac35683f7170a01ba1fbcaa71a920f3eadb892885a3172ca7f83fc84f3101433986a3288a10743fa87f90b72138c2fe8ab11aa228f456986291592)))) (q (q (q (ReplayFast.packedGroup 6 0x1c423b8a9897cb13cc6ae9080977b287429a4bbb814a02b44d74bb98b3e2ef2236c00116ed006e236801a8a070f44281418f831e065c08b4ab99572147a16bc28105ae0a0a5d9c7af10d603ac9f24ba58f5a219446242fd877e36fc22e82fd27e92e3e4ba81cb21ad2e2e4278534971318ec8964b8581aa38024e6caab156e27325bfd38912552df622a903c96f3362449f4b77a09631f2480c7a1100e24044de4b6396c2300473689fb14da2bfc332908d07e219a43f48125108e26425aed4cb241d0bee0ef81e305f52d6e2978a0b04512d666b18da696a7358ca2f4b4790622462582c291051a264255cca7d0a5d15e655c8578902b12bc5828814966711044c84b2d95de1062591c14107d92c7ea5a801129992c6e2ef8ccf1cf52aee4a48f58957329cc29a4233846635321c7c38f01352a860d587f495271cec42488e52a4624a459b8b3515de2bec3b685c316e929de0b4900c936323941ca8393042e26c2090ca7f14f60bac0fb80590242157a4a1c96308d2250a534cc8918de558c357800118f5295e8468990946b2f9452b8c1a939b2b642f9460d8fea18324dbc56713bd26ce2098b62936310ec0ac49af8a8a10da4d6c527086d0566aa792b681cf056407349ab974a2d4a250c159174a12824d4cba51ba926760ac8ba51c4503d60ac8ba501e926465d281591d1d13ae5d2815909d517365d281590b9911660ac8ba508b10ac60ac8ba5056117160ac8ba50b890b065d282c0899b05642664141974a05023b9c159174a1dca370cba50dc1263e0ac8ba519bd15665d281590ab1156e0ac8ba50ab51b4e0ac8ba50da526365d281591a751f760ac8ba50fb9262e5d281591659218e5d2815910c507360ac8ba5039926260ac8ba5225109d65d2815904e926165d28159139926065d28b7683cb05645d281e480f3056403c40a9974a056405446bb974a056435d415782b2055a4a9c159174a2dfa20acba5082923fe5d292588a9b2e942a648f582b22e945bc4033974a00ca479cba51351238e5d2902e907b05645d28b7c83f32e940fc482f974a42aa40ecba51fc90d560ac83548feb05645d290d88d272e943494423974a056421147a7974a47f23bfc159174a2a82367cba502b21b3a3bcc159174a2a4a3a1c15922751c960ac8ba5230d1c865d281591d090e1e5d28159070d1c660ac8ba51c89105e5d284168d572e940ac93988d4705645d2901282bb05645d2815c8ce305645d28cda83eb2e940ac81f48c6b2e940ac90fa8c532e9488c461d974a41522ecc1590bb118665d28159212517b65d28159168d179e0ac8fee8b5705645d290b0859b056416645a982b22e947fe459f82b22632003c159000d159e0ac898a8abf05644c24551974a0564803454982b226222a2c159130114d60ac8ba5198514be0ac8ba5136d149e5d28159136513e60ac8ba51321136e0ac8ba5135901ae0ac8ba500d513565d2898e895f2e944d74059974a0162241cba5135511fe5d28ce4886f2e9472c43f7974a409a1f8c159174a390a1eecba51a190f4e5d28d08879f18bc64d43cd9ec25184080438d90ca1ff218acc971ba620943ae430386063252183c8c927de0cfa181cc9f0e66327c6198c4917ca0f3460d42dba67a27f4169d2d718650b4665a8c33193e325460d87330ed50b1e3db8544858b0fac1f9815121d10aee26482db1acd0aae4b286d70e5509e636c8a9a84bb40fc1be904c849f072c74d423ba14e2a6a0f7cec703d730649e841d78f6e14ac3258eae83531ed46d54187927e24f4a4c8b7282b32e2c46b8b8e81d71ebc3f540e7974a18446f38ab50d162b846a88d9f02b9034e241830f060d0206429950709a62d5a036c47707fa0fec02e8f85027204c466b87fb0b9625044ab8953128e219c41f82a300c6065ca14800100e232b463d8c9f1912242446e8c9519761ccc03684db09f23d9c62e8b5d18dd01b664485b909c217c4709850b18de32e478f405d85560a8c09c81310b06018a018c071004b042c24240159036235c4b688df18024e9c02e8c9f01021ccc03689191b361a0c65a948b004a017c0308b1b0b521a7c2d9904b0ff62004ac48c89107e351c35980150556580c1fe811b027219a427085271586142c6378cb9156e00c200acc33055a0d2c00a932f01d65512012c96d1036235c46f8c01274e0174040806d1232034c3fd88011a8e056467880e714d20b4c01284af1c2505664b6881b11ae237c60093a700ba020403680d30ff6351c41f8801193e366ca458cb512321ccc82581590676303c1698ab90992131477c8def08ce0f7a0acc6831ea2018c64481670d6603ac60d8349265e10ec22783fd186503ae01a8ec718662f1c1a580c681a7017446b8c9f103625b446f8c01274e02040368d9b291632d448c86830e6615ac069904b26fe03ac7a880631912059c3598665158629b45128e6d069236c461940eb92da206c46b88df18024e9c02e808100da246419d8c0f157217aca4884c51a8e10ec0d08c5508ce37bca4940d392da206c46b88df18024e9c02e808100da2464678869d0f4e039c338833b153638445348e13004901764b6881b00ba21943fd80d3123216a40758cf10d2e17b484840eb903621943fd896d01a624642d488d700ba35d45f287fd18ba4e9c46f8c0126fe1e2c73181ed060a2f1c1218ec721c1) (ReplayFast.packedGroup 6 0x6a4147864d0ca6236464b8c5f006e2f9c3cf8011196e23a4a94896713ea251ca6288650f5a361482d932310050e1e0d4828f0ca60044326946f18e2236464b8c5f006e2f9c3cf8cb7183a23a433986371612142c650823711b61eb4601952920b60d244fa428f91b2325c62f8c1d006e2f9c5e48c29201100de62f88d9192e0044147804b0a0e0e1c4788037046f08dc6574387870e0e9646c83a48a0f0e1c14781a90c5a236441286450a0e0e9463e45079792307463880c3002232dc81f8ab51aa2236cabe4387851e2f240d4862d183a236441287b4851f06a462f88d9192e0044329864d18e251bc1478ca100123922147c1a90ca618b446c8825002232dc60e88e911b6300c1a4801311b200346e986731be506a60088cb7183a23a446c882518be325c14783870a0e2f9c0d488db1806004c1a48ca9001a374c5bb89fd15be394c657921312e2312c55e8c8a8a0f0e1c0088cb7183a23a446c882518be325c5b2879f20120d241cf81fd0a0e00ec5bb85d318961ffc55e8c8b13ea257c6578b1f064226143cd8b43094e1b243638411082635c429a8ae1211211fa4afc9710f5a2d9c10b895e93eb374c867831492bf236464b81fd073e0d240088cb711d2451c5208a4515c229c44cb905d1ba6096c40283131749174e1c3828f07aa174c4b987ad1209174e00885070076236460e828f192e317c125804d201207f41cf834906b60e1c65b88e9195e2dbc65485d3042e257c11bd4c5046d257e1ea83491a66072c04e811706de02e47c745d3995e004462f88d9192e174c11b897507aa236464b81fd0496013462f8011196e34cc0e5809d022e481c1b78631146631c46a48c112135174e1ea824b009a317c46c8c970022251ca628d330396027408b92070c6231c4756909b1902257a283d00904960e1c1478011196e307447485390ba6312c1ea853906b6141c02689050f5a2f34a6281cb02e6045c90f8bd51b52426c5af895f8c421e2a2e9c8d9192e07f41cf834918be1e7c0088cb711d220942038b2f1d52495c5198dd314ca336467b92e1195e085c2e945f38be606da11bcc8b0ce62d5411b4387983a23644128011192e32dc650895f17ce4024110873311d20e7c728838692bf317c4af863118e218ec645801111b2325c6508733051e32dc60e88e907ae3d846578c1720120d245128a71166e2bb44428add12ea072c2858ead0c461ab44998a9b087655a24afc28f183a257c5f39009002200245bb88d9192e32843998cb711d2209462f8b650692261c538958113fa2bb4339868b15be3d841658caf03fe07dc56e850f1775257e00888d9192e32843998cb7183a23a4412824b0442236c6019471073e3942147c8d9104a30745e48c5f0c7e0a3c3dad07d002232dc47480ab0692261a147c28f20111e6e428821d0b450a3e60e8bc918be236464b8c2917ce0a3c1d2c01300190a3e46c8c9718be30745e48c2917ce1ed41a480ab06b61e6c62583a500221ffc31f8cb711d2209443c8601154e354466c89fd1ae2451c6e9828f29691e6e62f863f002232dc47488d9104a325c4fa8caf0f36257c80480ab0692261c0098dd328fa3cd24c3c8d9192e3284399898692bf317c46c895f192d27d646c8c972426257e46d8be71852300a4adc725086d17062e087a18a4e57da32cccb711d2328460b8733148d17ce26d89f48a9f055429ec5e100b22a9229dd02b197e1ab428591d712510f260d08da8851f085c5b340e1989600440708cb6846f322c339890d1d6d053661c800881c300ecad285388023004414740d791da1e3c5768b111b8a3e2c593855f1fe5004629d8a190a7a0004008854f11b6195460188d90ce608dc07080d7183a374c1a48df91916000432c8c71029a28945388a2715aa2ad44cc85f2846f236429e88db046e257c4ad8a190f4221c41e4800110e21e0c3c085291a2a1a5618286948a9f236c5e48c03046e257c625853b0a7a0044645800113da19cc32c913118e108de29d853d0022322c00089ed0ce6196463882371792153c60e88db180644c462583bf08d2190654c8940846f286429e8f7111b2099446d823707aa21c443587a08a9f00445478c8a8a7714f40088c8b00022ddc4a3853b17ce3dc446d8bc9180619cc8198aa71bca0a3c25889ed0c8114ee14789470a9e307446d824b0a7a004400089ed0ce63b54ac78d5115a614ec1df8eb908d2495454cc3db072514ee0088001128e14f44f6865907f219cc29d8c8a8a9f251c50c853d0a9e328454c8265046e0f544358b1e953314f44f68c710022000432c867319162f24547ccfd20f914ee58f87ed0a762eca50cc53d0f660a3a3d0cb1f02d23e2229ec53d051e256c3d6886b046d14f62a7853d19411b9e54784c28c8330743738c708a7b32bc62f853d11b2325c3cd801119162f243208b91000219cc50c8825155a340c5438e5320c632a406b8be68a7b32bc62f80111916000429e8c4b12be19cc31d854f1942236464b8a19155a340c7298ca92612483a2a7c769051d14f61478011191632bc4a78c5f0a7a2f9c46c80d7192e32a40b487968a7b317c0088c8b0c7600043398caf129e2e445bb824b0f422a648a7870518e21ab410f88d9192e28644128aad1a063bb45438e531e16153c29e8ca9100a20fc2858ee52852301ca124a9995aa2aac46c8a1888ef)) (q (ReplayFast.packedGroup 6 0x129c47383ad01ce142c02480030f660c540b494c50c9e2ed497a801912fd05a66388633002232dc2538b7711ce00dc4948ad70d52030c3278bb51839056601b801111b6000c65b84a716ee31c447383d50caa06540dd81590f6609948f88947191619cc78a82cb029224b441f816908763cbc41b886904850b2e59b89cd167505661ea8caf11b22fdc0088cb711ce325c6508c17120605644a394c50876072c5c78b4d098d06ee0ca800307aa004446d8c03195e23645fb8cb7094e31c44738c970376328460b87331eaa0564576843b14e20e4437841bb87aa004465b8c7111ce00dc3d9826523e2251c1fc87870f06142c41f8ee2832b000c1ea80370022236c5bb8cb718e2239c65788d9192e085c0ca894712ea53dc64583f92512326c60e8ca10f661e1c3c1850b107e22f41c08ad6832b085c01b800307aa004446d8c0317ce32dc2538c7111ce236464b82651942305c3998221183a0e44944843b2c3a14e2001c011196e129c5bb8c71195e00dc46c8c9716ca312c58f81bb166e2cd40018ae315de18b43198bc9032a32844818add042e142c1658be711b654a4601835da1ce17e42ad42cb8f96236c02383d705020b5cab892f4832b004465b84a718962c7c63881bb166e000c3198bc91426239c46c88db18060b2c2588195183a374c68842cb806e236c60187b3163e312c0088cb7195e236464b8b6517ce54a44c283a9183a324c1e282170b3106ee58f8c4b00222ddc65b88e7006e23646f589b5029224b460e8c35107e305c0b4843b1fea1ecc46d8315266614a40dd92f7187e03c609c83fc80072c7c6258c71195e004446c8cb7166e2cd459c8ab715f63bb462d8003109e14742de85c319422f7c0ca8be717ee405a001c8d9192e31c40088b77166e2aac11b8cb7094e03cc55b8c5b0a162cec56c8b391dda2b8c58f8c4b195e00dc29b8b6501e211fc408831f059632843d980030a4229e454f83151eda227c5f385e10dde1a14384897b1ee21fb218ac83f0f01000e0088cb7156e316c5558c7111ce236464b8b65000600142768737062a1332078c8d9192e31c40088b77166e2aac11b8cb7094e03cc55b8c5b16723bb45718b1f11ce32bc01b853714f603c440882cb0a4213b439b8601062b10e483e42cb995e32dc5b295c50582240a11bc4f520e903ce59a8a6f166e2aac34685ff029e19a2078ca7b18e200445bb8cb7166e2adc81f80b918b62cf44cd8b39163e312c25388e7195e236464b8b65086e03c45e48237183a1ffc06480cb0e861fd43b58a251a22105c1bd849c81e310dc55588e71afa02f43fa85350e8621442258a2505f6262430080f301e2128a11bcae3002232bc01b853711b2325c1e282371942148425888db09da1cdca948bf70eb908de6578cb72b8a1e3c4d8403791b600da0d7cd6b179e14d20b9c8e70bfa2a9c6a48de514d635ac5e7903f0cd202342a64037980600dc0d783c511b2325c1ae804d2a5208dc0b9864d01ba406c1ca921f1b5105ce18a817311b2209462f8c97002232dc63884a711ce18c4165867316123a64650850b15390b2e62f8631006e06bc1e2801102e62ddc46c8825196e194c4b88387120a1eb4165423791b2325c62f8be70f3e013401b81af078a00440b98b77104a32dc5b28caf046e194c1b0821f18e218c41c390890eba139c0fd87391776481c30083a9154e312c6f281cb1c1a40fa1c3cadf0a0e2b9a1b0c1af0022236464b8c5f02e62ddc11b865317ce1e7c01b83c5196e328460b8733178a0d821aec037035e0f14008817316ee317c46c8c97196e12c465087330f220d7460b8237178a194c1b0c4bb18e10d760d78173006e317c46c8c9700223d846458673121a2c243748c70835f004401b88d9104a317c64b8cb716ca2f24025863f11b6300c37e8e63015618045538aad156234a4681899b09625384650898705961ccc3c88d61069a0d3c0f881ff06c20d7461a8387042e3d546e1876f195e143c42f81af0abe1b4c6258a2d034e1134192849a870f0f0c1c8828104f64a2421d87c70626312c58f849c862b23641c6838711b2374c008817316ee325c62f838d17ce1e7c18a8ca1196e528c5e28c710a6600da18ac38d006e236446d86fd062a087c638431598be18c401b83c511b2325c1c68be70f3e01346e9801102e62ddc4128cb7180654a489683150ce62b7c57386530a0f37944cc903f0fee18021c6c037096200dc1e188d91ba600440b98b7718be325c65b8ca129461e445e28c71071a193406e902b0d5a26c21c6cc5f11b2325c6508791002232dca5194e111b6300c01b83c31ba620945e4804b0c7e02ac1a3860128fa2a9c55687c71a52340c95b87c105950e1e46d86fc82e700dc62f801111b2325c65b8009007614e446d8c03069606a45f395290f3e05cc18a8ae9147a0e1c10f8bc9075a3aea1c3cc7111ce27d20b9c8d9192e317c008803703522f9c3cf88db2a5200ec29c8c03069600244128cb702e6312ca9e83a9080e2cbc92b8a3914a6299468183eb19ee41741438caf100a0e320b9c3870a0e23dc1c38975006e23640d488db00761bf473881728a0f236401b81a911b647c437e43878012004446c80370352236c01d8539196e1bf410f8c7111ce259c5a294c50f5a2194999828f9d8e2a6a0d4c4b1001100de46d8c1d070e00ec29c83510012) (ReplayFast.packedGroup 6 0xdbc5198a3b13fa26643a68602859713cc3cf8b6a84cb0d24224839d1ae1091e535866883eb18bc1cf834916021ccc8bd81fd14e227ec46a89fd1be614745088ab515da340c51e8aa709ea002c5f1858f03e9087e9ae8b72835321dc3dc8a9a832b1e7c5c4416991ca2d220aec089029e04a2095c12b029b276c29a40e79a9229ac8bf40e191da5602033c68518f23cea01dc8d7000500de1a58fe31b05004e1ac83e90abe24cc364853480232be44fe87e70fd20d5c006c5750ade0a344d740098a92287a001c011196e00dc001800911b6003400983cd0aba27b42588f6502d20ee2009c00d1896004400488db1806236465b946900ce00ec25880130299019e004803700221ab469e946e807700dc0708bc90caa00340088cb728d2322c62580030012236c60187690f8a236464b815d18e2239c0338c3500762ddc33980e682bb03845e4800d002232dca348c4b0006002446d8c03006e23648a2821f029b374c5a88c1c81cf14dc473862f02b20b2c0a48bcf1cf237ac86081cc81c300340088cb728d2322c62588db18060384339890d225d003600880030012236c60180370f8a236464b8cb716ca51844b98bc913da02ac63888e70c66039c645946f001a2f9ca9483ad020230741df814d11a60d2c61a803b1b7e065405c8ab525cd05361b78a331bca27f430892731ba5040631983a70829003601b8009000627b400880e728de322c63894611792236c60188d9002612c40068c1d0ce633f2073c9390ab9002601b80030f8a236464b8ca10e66039c1e685eb0c9e2f2446d9009015600249098bb50afe2f9ca948c1d0a16264a004c0e7000600dc4b8900911b6193c3e28905079a2f242f580110012236464b8ca10e66538465b8c4b02020f0c60e87ff06923bbc43c8a71080e290461a8e6b017218943f186ad1536344c99787652945039e83e814d07f231c40048011191624343398b7711b2325c650873329c200dc00187c5196e0d6c0ae8be72a521e4c78c84ed0352518462594691a2205640738c1d25ce36e41e291e48353322c5b28bc9190a02ac0638aa71bce34a46f2851d23c6262a0aec14d18e200243398c8b00222ddc46c8c9719421ccca708037196e05744a38b451ee22f24642918f018e2a9c60e834b1bca30d497380b919f50576125814d07f231c40048011191624343398b7711b2325c650873329c200dc00187c5110614dc65b815901ce4b9c6dc80b902ba307468891c12751057621d8a14829b00240088c8b121a19cc46c8c9719421ccca708003006e32dc3249009035205749098c4b225e34440a68bc88353402401b8649001219cc645801111b2325c650873329c2000c3e28947168a30944828bc9077e1bc4063415d97ce40241ad80090022322c486867311b2325c650873329c2000c01b8cb729c6057451280c7166e2f24496946115961ffa0aec8d9192e40240fe8ca10f2600240088c8b121a19cc5bb94e1196e2d940ae8aa7155a35246948a6b1a064b44496866921ce060c276898a82bb00446428349029b1ba460e4003806e236464b8011196e32bc001814d191653144f68ca100121dc4498815d0f1e2ddc3398b3717ce236ca948ae31406439a0aec8db1806057460e8349002232dc474814d298a322c46c8c97194200245a7877082bb000c46d8c0300220534a628c8b035212c433987710dd233cc642414d806e000c3248caf0022236464b8cb7029a2ddc0ae8247049624e446d8c4b180609941bc84b10786538465084bb1e0a2f2405583ab05fa0d2c52f8c3485fb1e3c3998a7113fa2bb459a8a3310ba3d5460f8d6b24322d6a132c0370006091c46d8c031272004446c8c97183a0d2413289ed1941099665b8c1d11d21ccc7f18884848f00440018caf11b2325c65b8be711b62fdc6018247183a23a41a482651942305c3998eb284cb27b401b4247800600dc4f68379006e004446d8c0311b2325ca948caf17ee2f9c0ae8003029a2ddc37786490a6e32dc5b294e11942305c8fb873303762b848688e7505d642242768bbb0ab6312c4ba8509032a0eb45e441bb8e662bb45888b3510ba520c494892b0d9211642938f6d06422a7c5d7415d8022000c01b814d0c9232bc46c8c97128e52d44f68f7711b653846508be72a52300c399815d183a0efc2848bc901560eb40ca888f042e39c41c841959b3e31d41b98c35080a0bf20aec733044233041a48a71111d000e01b88d9192e004465b8c710006002401d87b30a7205743278195128e52d446d8f77120a47c45da952907362f2460e8f831ae623ea0cac0030076004465b8c7111ce091c0b4c3a500110576001803b0a7200240088cb718e2239c46c94c528de057460e876b1ba6531446d801312cd057601d81a911b63c52073cb3b15b22cdc0088cb711ce00dc16587090caa39dc5e44003802232dc63888e7195e00dc46c8c9716ee129c00180e70f9624e4645867307f2531464d8ca1096230740ac8c5b2382142c5e483150caa0b2c494415991ce2ad455b8d51166e17f42ff84ed0fb9039e0018011196e129c5bb8c71195e236464b8be711b62fdc6018159179218cc05583ad01ce328460b8169183a0efc4d880b9207e2ad45708d511b3e42240ae4169875a030c1a4865881cf00dc00888db180605645e480ab17ce236464b8b7718e232bc5fb8633196e))) (q (q (ReplayFast.packedGroup 6 0x27d601d94fc93db00eca4949cd807655fa4d8c03b283926be01d9496934f00eca2a4993807652124c5c03b28fd261e01d92ec92fb00ec945497b807640c203ec03b00f925d601d8e368caf00ec32b43e180760f824b9c03b189125c601d897c8cb700ec32d495f8076329a1efc03b07bd253e01d8c5c928b00ec6374939807632e232fc03b0cbd24c601d8bc68fab00ec3ea47cf80761f3a3e9c03b0fa5243601d8cba920b00eca45954b29f5240e13f83d1009523de66584651ade259a478cf07179e149a477cbcf0a99236e30a808f21a6289c5368668860700ec99e830291b340743c0489f88f20e620c3c03b030e32ca433c79304e1061e40d8955113e219c687818716f1227e001889f12c2213463041e58e6e1ce40f248d78f923a0245fc123086d074601d8c1b03a23122454c03b183631bc6198e9d178d229e01d8c6f18ba4c6464a489f92c229d2447c6db27e522165718e2890f300ec59648778ffa01743fd486990de2a6a430c03b16c230cc6538127024615ba15ac351222d093612682b48dcf1b9c26347ab8f561e82390c9491d6d15e658088ef0d0a1ccc3fb8a71144e1c846f980cb06fe2bb453684f50286338c2bc86648c8311a4320894110ae0e441868b7290af24f44d38b72906f1454790482583622a8210fc7e9160a1f9a0d4c21f035211e44a245f394ca2cdc0aa84a31b1635ac2f945418a1615021f3c6bd07cd207e09283ee8fff2ef414a47c185de264226bc69510050e761a4839d1bd6058c6888eb1166e2cd46a081e1146e29bc3348665011a060426b854913ba05743e081288fef497c30a43a5874a41323f6c8e5175606ba3f1c34b024a2894a7647dd8356113424f47cb8ad6138c2dc47c78fea0e742529533082226b22b7c5750ade26ba012c91100491f1642391988f83104c1b647b9880a4eb4252858d036210da3dac47f25010e3e314834f14e104e611481dd000a39a2084c0dd205618ac2968f4b20360e647af8109071e04e484547b3817239f21c3c3870aed1eb61a785488f57493c5b947a192b2493c6fb479b9ce24a4a231c96d083e118c3cd91e080f7107c4ac846300f61e6e49f8531033633e23b8c9590ecb2b6c69543f5812e0fd23a6c3d325851bf63928cd28477258c11d8b7310de492a11dc96324a208ea378c959157e067c266416d8bd6190c0b646e98082157c4d046a983fa324a339c8a7115225dc4188d971ac61a840e484c50e5a0c3c683465d92ee3eec5ac4659a1da02fc05d83d28cab25dc32a8d630d3e17a4418872d0972232232ac9770ca619546cb88bb1f4919562f4897726aa2d6445f91648ca725dc1dc89191116365a02ec2a900ba2a6a327c5b1186107a64b78d63181213040e481e88c9b25bc48c872d0392335a22fc45f18cd19265f98dca8c8b17946e0463f867a37d231bc4470a69174e8cf852e830b255c33b8a5910f6250443b86da8257101c1a58a6514c628dc528836d07d653a417981850112053c09545ab94560c922bfc47923c11236239853107b6066c246455d8632116a299c3d10162043a294c52b0c55000e0018cb2840f081c3d593368a130aa454d445b80d6116a283c73310921e7459b8b3915c6284c5778eed0eba098c56e88a109c600f476844e789ea13b4570855b05d62eea266c5311c1d12c651285508883532c00042f79d163692000d5b908823354220950d128e56e46bd84a7197229a41f1800110c232cc644893f23c2219c29883db02ee066c6c082f7091b3bdc94c839885ef300464f8947127e219c653873b000231eca428c6f1892306cab5834905ee52b4790848d088a2b0c28e909f0a6a19a44ed815c894f3d0454d8b73091d1106adc950d196631244a38c33088212c4a2d8c01080e13342838ca709ce129c39d8c9e8a0f206c4338186894f251c659950d2b721104a2d84cd189230cc60084070962306c21e82d3000231ec4308c8916c2329c273933d05b623545128aa714aa129a273cca71866312460d843d05a6000463d886119122d8477e86ad0dc64e9c2a88e0b15563cec62e44cd899a000463d8c3328aa0b4c5128a6918de312460d843d10c232245b0956b1802101c3908c9f0aa23a0c65344cd899a405486644cd90ce12ee5bc893c896330cc6248441183610f416995b92a1a32cc4a38c8911be55ac17bcd7b193e0bdc60d8b6123c224fca078b7310ce31bc653873b0e411106adc950d128e04146c993a72b7254344a38441092f11e46bd4441986612c4adc800118f632e44308c6f14d254346598c491912327ca428b090e66133456186650ad61104653881b10ce1fea220cac30cca2b5425d83cd088215cc24b44cd9b8e32ca25dc73316c22b0c57e8551079a19a433283f106b20d5c09285730aea1de44d5880d10ae1fa2258ccb31892101c5b84497929e125c21f87a10e0d129e1f683eb0aa2048c0928127051a0a4414986b10df216aa21cc52b1d69105e1138445070500863218416803b007401082628557191c0e582aa882f14ac3d78e87193a038c31343f9a3f6327a1f4c7430eb90f5e77c8d430cb90f560358a30879b15bc3458664878b0f447e443c391ae436a1dfc5eb24860ee6a398f50874f0cf48f343a59a6e3b5a1cfc8e51ad62eac293438d889e0ffa1c3c54915210e06030881e86f71ff499f88c886c3070406c8116862b) (ReplayFast.packedGroup 6 0x202c4a58477146200ec25d83f911be33a43358e6d11aa58344fd932f133228a451e8adf15e210ec204821b103e40dc3c981fd21ce4adc84c82171312504c5f183ad126110266668d41128a24e4204858f0bd9086e39a829303ee21bc81b8793043638544f18af490df0a4c4b6833d103e24cc59b8b3513ca294457d82170fe215ac371481f87760cf44b6843b126e131c02f939b072603940e746e387760fcc1f5811b080a19fc5a682a48cd733a482b8a31007600045c144bb8d0a28949978ac308a2114c52b866488ef0d2ca0b41458336051223acce925de2d0c1a4836c888306c40d589ac887333a4523897b241240da1fbc3eb07e6050418043dd90b2216c3ec866b024a048c4d64301824a14d2158c7db103e1c92045c7470006252c4aa8ccd100a022c49c8aa50c76041411d84a7129e0ac449e893f1bfe2dcc6d48301087223143e48302856321bc5b9871b1535022e666846d0d0a1d1c4af800312962554406880b0e6a3504158883f10de21ac04583f91536251437181050476129c8f08a9925de25cc29c82d3087629c46f988d5144a5604576875109da29545618dc51f1617243bc8b2314f50ac64aa82b10d5a24f2158c955199a2014158893f127a37fc22083dd16ee264a1eec46d0d0a25540828b73153236a49f784390ba2253c3828aa91d210ac6666846d0d0a2554406880b0e6a350440282b1128a041411d8475127e37fc000853908fa25fc9f78ad320490ac64aa86070975022e666846d0d0a18bc3a3895f1296203440587350c0e29a46a0883f10de21ac1fc898b153605dc0458ab515da0f7430888db0d8240dc28d879307ee1dba045c46d12be35046a88a6f14e225fc2ff85fd0cd214e404582b10236075423b43dd8e8e252c4378a9b10d6262c666846d0d0a18bc4af8003101a1cd43038a691a822ad456988db07ba1d442fe8df3154e29ac332866902362ef42318477000225cc0ea92370add2ef629c835710c10f7643583f908da3334317860714d2262c55a86110a36185405c86c115da21bc54d883f0d0a1cd46a088df0ede33a410b83dd25de11e490b9403000225cc897893096ef3bf46c4870292ff29bc4bf85750cc9280e28d84ed1d3125fe5378a710cd20d5c3bc40a1814226224a5c95f035a201c9d2454792ae151a381c9551af51bfeae18ce88d0f21c44ab94e68b2f1a1c4a544cf8b2e06ac38186ff0a6a199453984ce89f3149c37042238a3e29ec53f855f044613e2082c9550afe04145b9494b8d121fd21d1d2ef074640da362c9a725de14e456b8d188787257c1fc83c30e764cba2cdc34b269d139e11f85988943226c2cd88a08653194402385611f9a179451793ad0215014602884a083f31ae40fc41598d860562011c02309cd014e6518328809f014c02741a792961b12060c1a701811bb63198ce0892f255424b44638476118a0c2c4730309198633086ec8d4b198435248b38cc222ca00bc661002d051e33081468b1319842c441458cc2051233fc67f16ed19e633c8b768cfb19f45bb483daae62dda09fc13f16ed1a7634e8b768ceb19d45bb413382662dda09bc13716ed04f609e8b768b0316045bb469b8d362dda36fc6df16ed1b5636a8b768da31b445bb46978d2e2dda2c3c58716ed16162c28b7680330064296897e8f1f00d4001459d910624320f2c8d303c905ce36181728943167425042c18f1e280a0fcc8491079040635c8100809f013c160401d803a07e2476c8ed1d651aee35d909e9663252c598485d91ca2172473c8e71cf12db63cf912c89d74904275496192c22f024c6c02313191b164218bf0804f1edc01340c18d8a03020f7c7af03dd1cbe472872e917b239c45e483b80be20ea375ca750dd5253653a8b6c8fbb25343ee441791da105a5ddc8e719612d4e0308b52803f007c5dd4031990e00c25dac1a11d452ece4728d44974b25945e84b91929a3c1a5c7c8e718452e264a58c1e94bb23b452e4b7b92de37a201cc7c3007113ee3db84fa9313008c4c44b7988ca4cea231c84d08c50616426818491d323a49674b7191d24b825b7c30d1d292c0e4b78b0296cf169c5ee4b6592c637c2053c7c3014d23ae3428f3a881323ac204478980421e225aec3c116b911ae4b2846a958b255c5624b6392aa31125b0c18720ad12ae0c984aa96bf167c9354b5d81ba35da16bc0470f6e0b5a1e4d39b07922d3233dc67b16ed1a063408b7685af08e45eb82d723ba3dba5aacb9b04f208d45a6c0dd07820e525a4c93b035a0fe44af93a51f0e54dc68f4163835a33341fc8741129d023698a8b430a7206b46668ce912e64bbc5bd840702c63ac459a8b3d14a2266c50c83eb1366127404682b903ba34ba5a2c4072abd00ee01d90da888300ec22040018076000217bc03b05ed0f5e01d83d6968700ecab54a35807628d2159c03b056529a601d8a6885b700ec16d4b2d80762d7258fc03b16c52c1601d8c1285a700ec1694b01807631624d5c03b13550b4601d82d095b700ecac94ad780764332565c03b18292afe01d8c828c7300ec31c4abd80763242552c03b2a8d2a8601d8bea883300ec20c4075807601d2081c03b02052a7601d94ac953300ec99e4a8f807651e253cc03b2b7129d601d92b494bf00eca7d4a478076530a522c03b210928c601d948a86ef00ec1bb4a19807653d250ac03b29a5)) (q (ReplayFast.packedGroup 6 0x23ac2ff894f0252297c5128ac30cd2053c26a89df011104a656789310156505a044ca2515862cdc33286690fb2022409481831265090e666868520ae1acc40687351a82251449c83771e421fdc5128a7113fa23546f98ac3166e2ad4553875709e6199433488db0bfe1f643f08ff10302053c49989e305ea26420eac1790a721d1c4af808b20ae252c001880d10161cd46668d41100a0a944a28a6912720ddc7908a2513fa142c56a8b37154e07540008973171e48dc4ad892883ab1d1c46f855119d21a0c2c78f4d1caa431403a898912621ebc5c381d503de1e1c43684fb04850a963a3800302f214e4045894b100a237c152843b0bc6208c3358a8f083e15448b4839707fa1a7434d80290d2a04f403194b91e063064a03466b82120374aa581948bc7201446f8ce9064e24c42f18973132e2a3a2f1c8df19d2107c2f1894f072e398c81b42a58e8e252c193800302f214e4045905712be20344058735199a201467482a514ca2cdc335800112e6247c52f89051262265e4a681950436273c6a88d9f01252536832846f048224f61f08390920b297c08480dd032a11bc482491f92e633a46a0892b1b16207c41f885b088210dc21c95e2923b262c52f481f97221c94495466b99d20c9c20f85510d06178c4a7839716da40da2f1d0b31832117c1e5c13d07f90a961938805155628dc1e589310156024c4b9896d083e154434e869b00c60cec152409381560eac0498eba87972b8c39a8823129e0f2c5ae903703fa40ea2a8c96d2bc912ee0848451832a21b499943cb94be28921cbc96d083e4f047538918864f3334552863b1046253a152c683146e2aac3a38605228201d41cd88230549086e6668931160202e48ba41798e8e257c04590571296000c406880b0e6a333423b81790d5a29a435986bf0d7a237c674821b064e0e5c5718aab146e289449e8a5e872f33a44af8d4114a62bf41e583eb072e103c4ad43cb99d20f8c4af8d4105220a4c29a847f081e286408d811f0cfa1a044d5869b0996162a193c44f0bc64bba10dcce914d2333482b895f0e6a35041fc8a310076086c1938a5315fa2cdc1e5844f123e4bbc40f896687971af435f86b30d5a2cac37c8397052214d423f89fd154e163a1cbc3f30fe2046c2b58680864f257c39a8a311449086e00091e912e505e64af87470006252c0458477043605e4a0b41958dbe2a6a0bcc66b20ae20344058735199a3504193839710b2216c0bc894512720ddc5128e6d14a62664514858f0c2a11fc2f6853503020fca0bcc83f101a202c4038735199a2014228817915ea25b4437903703fa065456f83ca832b1cd4527960d07d638ec202893112321a0c4c5417990b6216441f87351a8228cc51d8a4f2c1a2b641f583f3123a1014203840f12e611fc4b6886f0a6a246481b81790d061c2c0ca87b4879742cc4cb4397864e19ac82b880d101620141cb84510976415c39a932f0aa21a0c1e58adf154e28cc49ecaf5127a25345ae8acf206e265e81d894e927b1d1c4988aa50dc702ac3008e3b00ea1b7481b43cb9a92293c49783eb128e0f2a2a8c735265e1da4666898b126240cc5538ab11a922be45278a3d125e345c57a8e3b128e15ac81b8987067a1b8a25dc735199a350434284bb131624c4a0a8aa715622aac6a48a3d0aa224bc57a8e3b080a251c81b89190f621b7419e8da088a3203439a8ccd1a82114422985e30d0a262c498893d282a264463b493d8d0a24f4561908c8bc7110c4b9843b103e40dc82189311cc6253c3d781eb0dbe145e0728b00872f415c39a8ccd1a82251449c837701da2894736932f15fa266468b858f0b8617b2193c66b20ae20344058735199a35041488293072e10ec22183e512e6178c1939293128a24e481b80ed03fa39b446a8999147a163c1b885ed0a2e007a193c44312e610ec40f903703fa0c9a2f1d057072e110c4b983e508760a4c148866b06ee2534193d043088625cc1bc8769101a201c6668d4112622a9405585e3147228ec52b899713321874300881f141228b43a89037045a0c9c1d6825a872f0a4c3ed866b20ae20344058735199a20149978377072e1014203897312da253448c868314ae262c4988e3b1d7640dc1cd833d0549292e567894e872f0ddc1ad837907c61cd46a08397023628645298ae3146e2bd4244894d21323c6c2f1837109aa24c40528a4b159e26241d8894f0f3e1d721cbc37720ae0e5c57a894d1e36178c1b8839b1262027400f80dd09960e5411f809a95eb3334000897304a22cbc4988b5d206d0e5e6668a331a9224bc4a3800114ae1a0c34289191ac619fc33e85a50dbe30641cb8a9a94af28ec4cc873520662796498898b96ba2b3c81b8195129d25360f881fd160a40da49ec0ad155628dc3018757213119ae82b880d10161cd44028a5f25de113c46f866b0fb64cba335c66b19d24bbc22787351a8224dc49e8933107e216442d886f206e28d40fe894d081e34fc84c494d88fe14d451288d514a6292483c83f2927b2cdc59a907314a247142a283eb081e10da49bd2ef089e0f8c0008973168a2532335cce925de1cd414981f70cd521be4b684f68cd7113c46a876b265e278c4a38001107e086427b903688131a14332421b92be000c045847720ae28c401d821b25de1cd4998421b8e8e000c6a0895f199a1cd4406808b20ae) (ReplayFast.packedGroup 6 0x17f430180ef0c62029404486c9019d0c96405880d069241a421b89d903fa499c18a8be30d710ba6167832f090909ce139849b05d20c9237ec20300064bbc0028805083e25bc46e88df12324e9456b894b19d21a0c7a8869f0dea0d2419d89fd154e28cc37e81cb126202ac76e8cc88dfb13746168a9a8df325bc20f89191ea20cec9aa88cd116a1c8c26e8a9a807f24c44a78abd007d1ae62b791828407080c00145e38c5a3d5c55e43a1874224c226fc4df0b15080e1018005059225dc169853925de257c4029015274a2b5c35c86f50bc611b434b90571232101446a8a5507d63dac3ed811b265e1ab433e45e38d72178a37aca5f0476269a35cc43b089e308482b45e3944a2cdc46a8a55101a202c44184890dde350440285e307e60fac0a88125080a10dc23f8b4112a21ae437e90568d7325dc48c8f510676329499045e391aa29244fd8af11106122437788050fb6178c82b88df04761924674894507f23b8476f894f126217ac3288e328bc71f6c512932f166e1b2436387db0522334c2938b3f12a1080e10182c9a02a252a101c0030a7225ccae18ce9080e2d0c977843d05a6257c101846d14be23749d38ad71016203428c82c903ee0a4c69f8ec88a3333a42cd8538859314e46748407087a3504056801f086e41cc4ec8a53056a43a450c42038a7225ccae18ce9080e2d0c977843d05a6257c6a0820307f22a6439d8ddb05b61f8c2cd8a251a322bb451980ad14a6089c1128ec907d60b243ed93a710161d4c00f84370eda146429342038d72092c29c89732b8633a42038b4325de10f4169800512be35043b4896120ae297c37a8c752c1a289468c8b351466294c76483eb0592080c40585e28deb237456b46b9800a570c67488dd060740dc29c8973080e4bbc9d28ad7060609cc52f941f134d178e1f683eb024a048c3ed8291086e24cc36385268ae3425433e453392b23b64234885716de504a28fcccd12e6000475e44d594d2253c4a29003106d114634093130cf9006600c84511c3d12ee5258930895f0714299448d872e000a245c33d1206311a23bc55100050fd65348c2685e30bc43ff42f58d3a0bd21b1d02b0c4a1c6c1fa4247928a2b545688ab71a92361c4738246854b12342bf405980b22c1c40b424791a2251453488ef0c2908f623b853882f3107c0014005800600140b3c8dd2749022e46886b31b2224a2016c247154d001666688050e8e000c4a5808b20ae05e429c8005005a25b446f841f0aa233a4341834925de00d422e811b02ce0fec09783bd12623dfc81984c5154e0b3c53580630d361acc334412f88ba0fec9448c6b09823e6411e402d800a23440bc853912be022c82b87471296000c406880b0e6a33346a0800112e600b437f8349069a0d3c977812f166e2cd459e8aab146e2adc5778afb13360a941b1836506be02b4055801f0fba127424f84d5095e10dc4c489310e4a272c5119257019a348c3c6817f0fe225142ba857109a612ec22083f9238e1dda152c973199a350415286911312180449c8aa50c76253c19381d307f2156c81b42a592e61d1c66690330bfe180c498893900ea1d5c4c681d312f640da097c35b12e63504595892b1722362c496881f054a0fe442d84410d6610dc4ed861d123e02b4209812f1382298a152c92b10b60a9217ac69b00c50a965c88d8b0a690536316902b127100b682b895f151e00b4a0b8973089a112c21d800111a21cd46668d41069a0d3c15289390c7603749cd901b073240dc1cd821703fa0bd442c86bd12522cdc59a8aab146e2bec0a683d38d2202b44c6860285eb07f40778d410a4e26ac29a899f09da1874021898b09160fe2152c44d08960a94220852709b614d421b89df0c3a163c05684131aa22aac4dc8ad3025e1acc91b42a590b21af44948b37166a2aac57d858f029b12bc21b8a230a8a0a542b88d16805b25cc226844b000223446668d4112622a9446f8ce901560d341a7802d0c3a1a4429a898910b21af46f18600805b1134225912f005a1acc35e814d025d00b605583ab03661134225912f20661f3435e8ab1005a104c4df418391be107c2a8916907fa1a7434d8029027a52e454d409792da0cf425b84fe800b022c82b8183007628c41fc8747000605e429c895f1296203439a8ccd1a8220145128a7113fa2cdc5768aa7054a1ab453486bf0d7a001459580010df2237c37a80971be617fc674845d0ea213b405292ef07a64ada002d057199a257c29c83f9146200ec15286bd0d7e1ae453486ad0e6a1d1c5388aed144a2bf40ea843b012e25cc224844b0a6a14bc50e8a7d05ea0a540ee80050eee2e043c8851e85eb14d453987351a2e39a400284d30d4e1ddc3c98b5a812f257c82b83f9146200ec0ea8ccd12da237c20f855122d233a41fe86830d3a1a6c01480c7027a018ca5c893106760a7c8ec84ff293604fc04b87d2854b1cd40ea8ccd265e309c21d89470002237c20f855119d20ff4341869d0d36031c031893106761304a4d83bd206e090e04a92ee83ab33343598685265e309c512843b00022b0c20f917d0cd1060e3a3800302f2257c045894b0ed2075412183270ed2090c666868520ae1acc29c880d0e6a35040c18aa71aa2352453589fd15a619943348a5f0fb215cc08d8035000225cc497844b1339060e34290570d66203440587351a82))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17a4031814b0bd6253c4418d410222076c1ca839b041a01661e08931157a02ac0f9909f146628ec2d08a4f13320fac30082bf09e60162106c39b19d2253c81b820399da4e9a0edcce90ed2261c11c838b17f6065e46e89311cc64e92088c3990726090411c83e11536013408887170345064e40280af000a25ac01481931192233460c877b1a721cb40d092f0832700144b580af0052065c1998a9b032606840cf8e5a83271cb40c881931cb5065e4028005007e25ac057891900522d8c4af903718d20cfc3d287af115e01c49f78241274a2b5c4a7880b101a03fc0cb94051c49065e3778d41128a18c433088df19d210e45b69207021b056c34940ff8e5a1c9c9ed810d01fd05b62218933166a29bc1e6897e81831b0c72740af800a02bc38887130d5a1a0c01f897312be350440280c10da21b5c13c86d920ae000c7a882b7065e232441f8c1907f228c439d81db11ba4e944058202818300a400280c112be0014014803f12e602bc356820d02da251438887130d063504402905706ee19840bb81a100063d4446e82b7274a2b5c40581db032e14e4221834b06b20d5c4bf8ce9156a2cd4195893313ea20fc42d8859118626ac3d78525129d05b600280af0e221c4c341816d041b1a5c001416d92be0fe439d8993128a1ab401f89731a8220140b690570cc200ec0388e2f1192230c3c68bc5129e1eec3e48003274a0cfc0ed880b101a080e0cb8539088625fc996416d80520014060cb63000502be80a816d128a1a0c01f8973005200144af8d4100064e9456b8b630d2e3d44405880d20ae0ddc36181db032e14e4221897f06960d641ab8b3512661f6c42d885907ba2b0c5638aab14aa02bc1f782b1117d02be20581410906262429a89c30c060304057419792be2034405803f12e600a46a08107084e237c88383fb19d2046c14f829b069e0d343348a9b1586106c0cb8aab146e132c1c9801f07363b742ac41db944a2b0c334866502361f64997843b0886441c29c416d807e00a40028805202a000c5b1905702f200ec7a8896b15ae05b47828e2f0e3a190c46188c906721f4a0b6cb9b16c628c41fc896b274a1a0c4b98a9b02da253c55e87912b0237740f881db040601d475f420387f24e944a787911ea20cbc1728b631462415c34f869712d60de43b692b71766142c311871d27de232446683090fa60b8c12593d3080a4eb45ad8ce90a7211343f141799ea225ac9d286830042253c03a8b9b02f224c455e8a9b183217f41978aad1192231454385d10f1a1ec4831903682f30394010894f0d062e6c782862b0bc624c438e850b0bfa2ab45438179206e0ce470341798f3e4122044c52d09c100fe0028977100a05e41928179011200144bb802912be2014341800316c61a5c7a886a10676080c10681a50386072c38f87231262194c60c8a31066a13041cd83bb076640dc67480ab007e1eec9d281fd062a0d2c29c803522d222cc00b829b048a56845944335838630641fc873b16c628c441f90570876117468d8539282e0d2c99786c30c462512106c00500063d4419d802902f225dc24d420392ee2334391849a82f30014242802902f202240028977100a10ac1018335004207ac23381c301ca0dd43968d6f1ebe387c2f4820d174d0cd6101800512ee00a44028b65066a119425484fe866b080c0148179000a25dc40283d7118a0cd425a840d8fbe2a6a1ebc805000a00a42158b65040625dc7178a9b066a37241eb420388561d1c0bc8405011200144bb80290f4a1ef43dd9037009a253c7528931040614e4470834b081a28ec4ea8ba9034a1cb435c88ad128628c235cd03712be0fe439d80ab075a166a215c02902f202240028977100a000c9d28b63083e10ac6b1865d0a7233a42f481c3039612ac39389310caa18b432180ab1832253c1fc8a311ac11216628800282f3257c0bc8735274d0f5e5ac800282f300a40028b6502f233a4215800282f30ddc1eb81790a710f5e0148e7101120014402834b2c1a28cc001840512ee358c2f4869f0e5a1c9c0e583d71262103481b4089800a00a4402901500062b5c5b188df19d212141bb86b9080a107c29c808915363b1c9a08931073602ac2cd46b992ee24647a887150676126e73884c4890b25dc13c8465066a02249ad89188113237c6748465066a2fa449880ab12ee2d8c202841f1ac614e42f4954d011228c48ff859a88ef08e490b43259232000a101c80508ed022619a830d119100a680a80890052080c00288050006252c34b85508113257c014846d14be4bbc002880512e62a3cae18ce916860d2480a8003274a2b5c4a58697100e202c406896b1232101404482739afe41a2044c3490dde350423f89f1145a289453889fd14ca2904519838301120e12014c2c90dfa25cc101800312be4bbc00286ef1a82220c46e884d11be4e9456b905714be2a3c6748b43101620341a48a7113fa29045318a3311d239ac834847f13e228b4014840501132b2402d82728053213454792ef11be33a44b98a5f069229c45208e6b144e29b44fe8a3315be2d0c82b88dd274a25ac1f18d41100a24643418f5105d20c9481b80891de607c4014894f1a4e22c43c688c4811335049778973274a33a45a1834914e229044fe8a33144e29b41929037101620348348437138a27644748217154e2a844a78075139a) (ReplayFast.packedGroup 6 0x415c52f824b00060c444028ee1113208ac1bf8a08871717544278ed317750c46402885116fa2cd459c8afb1dda39ec44d8ccd06260b9c4b78d1f23ce397c4af40539686046482b8489146a092c9779015274a33a408b8a5f00062afc1a481ad100a0e6c293853514560dfc18889fb144a340c7768b370eb6228c0ff8052862303bc1258527133e01042978a0b0a6a251455f894f1a82122456b85d91a42335c41388290192052c0e285e7062207a41708075087618b45448388862325146668a6920060c44386437f9686046452f9015022e2afc4a792ef19d20d240d68d41274a201451a85df0bb633340e5896f05360b8431680751e662b5c2ec8cd7014a052c5f281ff08fd04660018b4312b204644d3846d202a045c55f894f25de33a41a493a5100a0e6c7ce895f19ae397c59681c50aa60fe443a88a708d61a146664119a02a045c55f894f25de33a41a493a5100a2d0c00187ab15323e743b8895e822f33a480a93a5100a4bbc51a8b43073614dc08c846d022e33341c5895f106a2b5c1d786070f562a644868121835a0fe442083491a821a146ed89fd144e2354799943715da2b7c53684f509da172420c8f8b0eb629ec1bf81212362157a1d7c11908da0e2c80a8ad707362d0c51a8117199a4bbc6748349035a4e944028945134e29a451289fb13fa29c456a8d03154e2ad41d781a512721a142ff87090e0e0da444a875a875f11b41cac6850c5e18542ff80b90d6d0e2e1cd8b430232000c4ac8cd71cbe071465284c286eb1ccc1fc4117808e072c4b2865105360c345c983252b16045a08cca35008e40545a1839b023219441868003064b072c4b78cd71cbe0f144898e21066209e408b430d83960c3441a411994be415c0d68ce9202a4e9440292ef142a0c9408c895f067f29dc56b8315869229c44fe89fb1e662c4459a8adf15fe226c7468cd30eb639fc3f48be124c607dc2e24119864a2d0c51a92ef202a4e9482b8a5f000628540d68ce9100a0e6c66b8e5f10520c5434e8118862b333429b83491a821acc34282d907f2075c4a28939062a00bc965815914de134453842d98e6621245d14119838a285402381ad01620cfc32582d902324f2c310867c867f14e46668d41128a29a449c8dfb05a21dac59b8b390f6e2adc77692ab02fe002c18980c91146226c2ec85d710a214d2192c003142a0c940d64335838a0cae34e80b0864b28d480a859d03ae25146668a5f20ae4bbc6748349274a2d0c1cd83151aa229c456b874919ae397c0e289390bfa1804341809d1f3651040ba4315956a2cd46dc837d02fd0c364b7829b107216c410340b1826e32f40ba80b10b0e19fa170cf5112de081c41d85b100c50b7606d82d98c96385a164c0470f864b5215fc72d056316c405a429b866e0b848f3427f885e0f1213ec96310d249a213bc1370cf909b635f86bd124e2284aaa926307aa014a135c5850cf109264bb8d63085e365c62885e927de341c32e41a38a8a1b8208bc117191e1caa0c7c0db037e487c0c786df0345091634186788233192c08c8f9f0cfe38e48d68560848333fc3e4833d061a13ec1244235837e3062103c96f1ea21cc2087c1370cfd029e02382070f860d1437791ad0ba2029c6e884af00c616bc54d8235037e35440878ad31f3e4c4433f42358dde46b454d85ef037e16bc087809d1f3e17fc342867e805300a4164420d8d8605b2101d3ad07f9076e3468123005a17f20dec6970cf1064e1d783ad12e636b4674416b8d0617fa07fd301081902be23c93bc805340540144059827e19f2014c00311be01644028005007e000c4b580af123203fc0148b63110205ac0b7c5eb1192230c16c87c9067d05ae02c8029000a000c5b180ff11022a6c82b803b100a02bc4b58a3112be4e9448c83f9007e25cc4a780750f22064c0b5816f0bd210d4461847104ee09b41c8416f85b2101439d93ad00c6080c12081bd02de24c4134826b224d05ae4028005007e016400180af12d624649d283f9129e1e44674802916c603fc44090570076257c2028a310e7625cc46485e9275a14e4101834b126220b410640ff80b200a4002800316c6415c01d8805015e25ac5188919274a0fe401f895f01fa01d40c988df066608d440280fd129e25ac0b580711232101439d897319d2076c12093ad0852041c2f4928701fe0e4435683c12a0643c430f8944848333a439d85390696080c4988b4d041b26544a2420399d202ac1d5851883b708d44a7896b02d6101446688c50bd20c3c9d685390696243c4a2939b1262012c0f9827f147207c471a419392d64e941fc8973206e1f4c1c093ad086614e45ce8ce881fb25ac2f593ef03263bcc464830d01f9064e4b585eb27de0ccc17f80fd8bd625ac46f839907220f8407e8db682d71e4c3c89037129e0ccc779405980b2000a0b2ca9b1832389202cc0af100a00144b58919080a00a45b18769007e0de402c842705ba10c416c853911ba33a49d28ad7022240dc4c38ef30f6209f413f83c1009504461a5897312f62cbc7548a33129e58343c4837680b32014057800512d600fc48c895f00522d8c82b840512e6064c2f585e9129e018c9d68433029605940b5816f0a7233a4221834b0222016481b897b04050166674888300b23dbc5ea920880b30d2c4a78d4107360162088cce906962d8c82b89730886)) (q (ReplayFast.packedGroup 6 0x2d0c00180e114be05440518ccd0712358c20f8113054e23745b385048227297c82b8b43146a045c0298389083e14e414e81130c8e251436181cb12de31446b192ef089e1014674834907360a9c46e8075028a1cb42d2864f100220fc143955f12650516323862d039625bc1c48c511ac6107c216842f0e2e05142dc85830cc201c40d0819f098e081c156809b2722027441f860119e624ca103d2c729a208ca089c11700a62d0c0e5896f146a0e246288d63083e10b4217839b0e56081c2d282a72b124e1454d92c7033e044a153c02912be2374155429d968628d408b80530712107c2168d6318a24bbc674834911ba4e9c0818075052e00a456b8f32852f16149c2867f0cf2066c153420b92923bc2051c0e120ae06b44a48a5f0006253c97782e701460a5c5a18a3525de253c173869d0d36018c19b8d630d06014c08b839b064614e4105829d153606fc48484c88417253c31d85df12924bbc674834900a628d45a18b532722082c41f93a50206334c7ac914316690c8e15194e508be19d49af42e78c76252435986850e422b545698ad1155629bc6a485fd0cca3a3449483af09de13942e38c7e81471bbc0a880e114be415c0018053022e4bbc51a8b4307360b9c0b480a30be2246446e8d630b0a19fc33c85b9033652f2173c0e120ae06b44a4894f052f257c53b8797274d028e4a7863b035a252437781690a72113c48588dd014601d414b40a3866221cc05195752b1212fc2c281c500c50a5e54d81bf036a19f43568195033e24b432b8b3702262aac29f41b5833604cc0cc867922960da20b4c41f2292117c1e58a9a82a3038452f90570006253c0d68ce91a82014c08b80ef25de28d41258b4307360fe4173894712de33340a88539083e05a49d389f714b6257c4a28911036a1a140ca867d10fe21da0dac63b0bbe212424481b5052e1d0456a83130e1e069422f84be82d3177c424879519d2350408b80ef25de28d41258b4309121a0c0b481b5052e2b5459b8eb704db09b4495429790921e542ef81b52aaa1d041b3863b15562a145778297218a3e2c05683230e8a13a43748542836b18ec2ef88490f2a2c4c58c8aab15de0a5c56c90c5015a3adc38786bf03690d9e31d85df10921e5473d8b1b16262c6435f8aab15de0a5c56c90c5015a1c3c0dac40d13e606d20b4c8490f2a35043eb873b005205a473d86bf16262c4457791c508150a5e555863b0bfd05464a785df07f221243ca92ef19d20d246a08a3504962d0c244844f20a22aec59b8b35167200a45558aef14a23bb43eb8f8b0e82555414b83f307d618ec0a8836706461a3c3a28604864723cc0a1881485cf0fe40708a5f20ae000c4a792ef19d20d240298117146a2d0c1cd841b080a358c216841f0a72113c1f78c51035a0fe4424894f0f2a0b9c2d28323128a1454a1b8ecf12bd0c8e0e5864721361ab413c8331098e54241e142e783961cb410386ad0c8e24cc40c8944852f3d64450955500520b9c19187d71e220a5a1f7c58d035a21243ca8d41199a28542ef905115762cdc59a8b3900522bbc5288eed1ed6555408d83ef0d36161433f441b81c2415c0d683f9129e000c029811725de28d45a183891232333450a8683083614e48288b3511ba01d431d92ca883706b44a78b43146a045c02980030712333448c868301c2285482b83f910920e6c31d845f035a253c66685df098613040d283130e1e2c540b140e1800606b420d80e107f1106e5a189590f562cb44d3895f00524054155c94f25de33a41a493a502063e72070c46d000606b41558ccd0d0a253c31d92ef19d20d2407093a68557014c5a1894f25de33a41a48117146a23741c48649274a040c62883f90e660aac2358945107e2652206cf8b08161cf42a4440b9f161dbc3b682270da50fbe3ca81250246049c23f848301ea3e2c2a4873d0a1e1db21eec64722920c2a1ebc64706150f5636a867881e3452496687fb0b0e161422f8a9b083a03c21d9c85117150ebe5be8f91171624a21d0c3690ff50e264b791e712320cdc7a8437f8ff60f641b4c58500c50c2e13c830a8623090403742e18c9e081a029cb43146a045c0298119000509fe1b4875e82330cf46cb896d04fd045e97783a119d1014e08c8053202a045c4a78a35168618ec1708ccc8537072c323829b061904660018117129e06b45a18a3525de40549d2811920ae297c02982e1199a177c50a8abf01de2014125831106fe2a0c5888b351cf63e444278527133e01d49a8437fa02a045c55f894f19d24e94402807506fd0a9e1538a9a85c3072c323830d0536000a153c2a70a010a6e41482e080a7046452f9057202a045c55f894f25de33a41a481ad274a201451a8b43073625140018053128e285414d81cb05c23d4431680751e662b5c39b8739104e397c0f484c908760c4c1bf8ab516222cd41b888511266227435685d10c990dfe5708d511bc242021b8d1950586185435691528587032c06489aa80a72d0c08c9057091228d412592ef202a4e94674811714be25140018abf129e0d240d68d41100a0e6c188838b00a6115c3668f5d01962cdc59c8ae3146e290c55b8aef1dda0e2458683af109229dc1158cd71cbe282450381c506fe28ac45183230626093416184c90eb60dc44b785d92006437a1d7cb43146a4bbc80a93a5035a045c4a78abf0232) (ReplayFast.packedGroup 6 0xfe401d8f870e76521c353885d0fce440435f82ef09a62ae2096c9750ff904863f787e910b215da078c13701622e3409f4053907e06b453b884901e20fe2013ca351686009c02981170736000c4b683110242072c089863e8243017c5a180270242269c9778ce9069204b426a83f8825b017c5348b43146a014c01380030242269c9778ce9069221bc1cb883f10d614e499890568243000c00a901515ad006e19e818712c6006c13e87bd0f921ec456b83f909aa32946a1405f9686009c11d8b43004e017c00a80028163161c3fd40a388aa217c1138b7e80bf028c0138053022e28d45a180b1024212345a18a35022e014c01380b100be13dc11a92ef20ae14e42278b43146a045c02980270162048466687b112be297c051833d19d20d2427b88cd1faa2f2c41f8c1921d616bc0d081990cf64e9c3598735265d04863d88d4326d230645ea86d9234102c605180b0822709246a140b1804e2d0c001895f07f21cec01f8a5f129e4bbc674834911ba4e9c03a87911e65028e51a8b43004e014c08b824100de017e4b68002804f009c0014039837e0b72013c117146a028c02381ad25de33a41a4805316860e6c0708ccd0072358c80a93a5004e24644a3895920ae297c02f81130242251449c812d02a2051416880b100c6117c8a541519232251c0708ccd008e1edc1638169037e14e40da844f0cfe22f42858134825b0e6c34283cf02b20fe412e82c7166e06fc55583948243044c52f8947035a075c16c83f88227333402386ad0d6629a433e864b031e3e7c1b18a9b0a062444950405f9686014c01c8d63004e24644ac8a5f20ae251c80a8a35022e028c07081ad02a2048453481d71219009e01c8b43146a045c02980a301c20e6c02f9057142a009a02fcd6301c211b44ac86a5078a071419885531535009e80a93a5168600e451a811700a6028c0708047035a4bbc6748349073629d402f869d00c60cdc01381d70c9604b45a9820502261ab41b14113946a00e408b80a3202a009c0eb81ad00a62d0c53a891b02a2044c1684027968628d401c869d00c60cdc53a891b202a358c08b8053014603840d6839b14d20544150802706460b42089c69d00c30c8c0314027808e1edc1a285ef1536009c5cc405f8d06333435986a505b207140b883f91f863e6c0eb862d017225140ac91de8073237408b80a3146a017c0eb89451686014c0708a690f6e00e44ac8a5f20ae251c0308ccd008e06b4977839b274a4aac25e8151022624e43428159072a33cc12e4151a5de33a41a4895f15ae3f8c746411380c205a42c2811282434e940d68ce925de257c014833e80bf017c5a1803912b2297c82b8a35022e014c05180e1199a011c0d692ef19d20d241fc81210d5a1acc534864b0cf246b42d385850ad215844af878d0a1650da0a2cb4312b2251c51a839b096612f4096916905a104b60968fd882430fe45a1803912b2297c82b8947035a4bbc674834911ba0b649d2405f921200e65a18a35022e014c05180e1199a011c977839b00721a0c2d785b300be1edc0eb83450ac625144d38a691272142c54d8de7037e02747cd819d07b6130c3d0841f20ae285429c844f1179017e01c869b168628d408b80530146038466681ad25de33a41a48d4115320fe402f812111ba1dc49d2859d128a29a449c87330fee45ec1be851d0af104861fc8a99168628d408b80530146038466681ad25de33a41a49057142a1acc16c93a680bf0fe454c869b0d06163402f8ccd25de33a41a480531686257c01488410e7628944fe8ac315fa2dd405393a103aa415a053c57500521fa45538d410a720a4c14683f110c2007c35a85ff043e1bec207815e80732d0c0298919083e018402f8a35022e028c02381ad0736029c27180390b4e4e940908a9907f216740a288a510024e1409692c7050209ec2ab84b91f85051639992ef19d20d240148f3282434e9429c8b43146a045c02980e1008e4bbc674834907361edc0eb89a71272044c0148ad71cda27f44cc8adf04fe1802053c0a71686014c51a81170146038466680470b7215ac09087b703ae158c4a289a714d224e42858611156a29bc0a284090b0905169778ce90692257c07693a68243014c05385b90ad62d0c48c841f0a7228d408b80a301c2011c0d692ef19d20d2454c83f90242257c014873b16ea2bf45778a9d0c960b242b0859d25fd04862b58ccd0b0a4e9c34287331cda29b433286b314d21dc482b40a780c22d0c51a811700a6028c07085d1235a16b40538145037e2a6cac48a991686014c51a81170146038429b8ce902424bba0a2c5ad01462d0c51a811700a603848d685d100c214dc67492ef0736029c54c81450243257c1fc873b035a21040148919083e14e466688dd274e167455d905708da32940908941127e181c9ff8530828b246420f806100be011c4528801270a04b4963817b0501029e5a18a35022e014c05180e1235a246420f804707361edc1a28a9b014e044e4528801159a0a02053c117146a028c0eb8b4300a6038453489a71232107c29c8405199a06b49778ce90692257c01480a708da237400d8685274a2b5c1898b1f13fa0a340ff89e8814f257c08b8a350146075c4a2893914d233340d692ef16860e6c82b8a1504621dac05c80a715ad03864b7838918a237042f28d62814706b40298117146a))) (q (q (ReplayFast.packedGroup 6 0xb5e0ab87f510220b3e29e88a083171a5c1648a6703150b2643982ab953604f433e42a18dc217843fa88a2837b1b344da85388283335c1d0411f828201e408f83ec83171a5c0de85850b0e4eb40318059026e32f20adc95f11ba062c56d8abf035a25cc014894f20ae14e40ad8075274a110c53b910316d640dc56f8ae71a922be44cc91930dd638f48f68a310ad62d7455e8e910cc60a9a0c5c8dd20ae29dc0d6894f12be00a44b982a107c62b6c55f8075274a2b5c8818b6b206e2b84588855511be33a41a38931031629d45ae8a3083172dac5708b1115be2be46a48f33069a062a153c6d103790a8646e815a841b478c498418b9d1a464c42185bf031608320adcabf06ee2b6c4b993a50052257c4a7905715ae25140d680751ca629dc1c58631001e29145738ae110421b340ad89991622055a14fc83f0a161e1214eca5120510a561a687ac82fb04940be428187f21ccc203834b199a35044a28a69132629c451389fb14c62bb45368d0320da0a4c84682eb059a0a0440786e108fe149c07a851d1b890a063998a2714da29c45888aed1e662c9c45185970fea1644332427f8bbe4e940148ad704fe2b4c58884990e1909fe4af80291a822b845288a6f15f61d6c73f908d050207dc13f4293887e0c5a140c065108e087a13fc95f211a350413f812729d22ccc337427f92be00a46a0800d0ade13ac42283010cdd020e4aa8efd10d62ddc3d88b7317de0ccc041427d8e6e2ee213dc945134e46ec977417988821c3c386868902f109760a18d0b082d05e623f817884931c243828a050bba1102121cce90736009c1d4898725b5090640784f0847f04dc1fe42358b061fea119c5850cfe03c6078813d1a8d03661e082d681a7036406941d58dae0752018c063275a00c4368858b0cf108361788d1e80630a7c62b80311165082e38286af0d6631ca103d05706ee082a102c3051f65075631292fb0c4507162218bd2836b167c50641a183164a720bcc6b50a6905c62228636801b1f5c0148d410fce00343f4416d8fae00a46a089fb144a4cbc57f8ac308a61fa410f868d07e10546977891b14be14e41699330822b00244b5818f14ba027635695d6802f110c499816d166a0a3457d910080131f5c014868300120fe400b853902e223749d28ad702f21ec43d79037009a253c03a81510596251457389990c0617f404e862d157a3a9406e8973022a38fc1db8ce882f31f5c46e8ad702e2005c29c800907f21a5c7a888330d0625ac0148d41036a1c442f581a1129e01d481b81790672251446286c30c6220fc3518aa70bf906d63eb88dd15ae05c400b853900120fe47a88833056e1a5c341896b119a230c19d883f12e606d4197827902f106d648d8d41128a0ddc10641a19ea220cc34187110bd605440bc894482e3237400b891b14be00241fc86971ea2505c16987d715ae27f45198a2515fa4e949778539005235041ad819f004e41ac0b8883f183205dc10f4171906625ac462935506720c0a00bc00907f21a5c7a888330d421a7c341896b12361f5c01493ad11ba237c9d28ad719d205c452f802725de0d245128a7115862bf45208017107e067c46286f905d1067e3c687b104e240da00bc91b0fae00a43f387e90ae615d4143803108020fec08d8017116610ec334808507061b240ee82ef135505c646f8ce91ea220cc4b588dd0d3e4eb41fc868302e2067c81b898706721ec446681070e2205e454a83fc833f253c56b93a502a22db44a28abd033b041c47e41718f5e17ac46682cf021500267a88833056e25ac0b885eb1c5640dc0ce823d11ba4e943c988530e761f5c0148d4107c6237c674834d069e38a456f8d2915f2520c35387e722020a542698008833b05c47a8883312d617ac715903711ca1cec3eb802913fa2b7c46e88df274a38a4674417191ca1f5c014894f02e2059c0ccc7911f3905c64a7885311ca1a0c3eb802911ba237c9d288a719d24c6c72583490a162af46d992ee80270fe4009894f02e224c43eb80290e7623749d28791068e505a0c9c34b0a71063e4a793a50f2223943eb80290e7605ee03a8f3280270fe40b8893109121bbc441885311ca1f5c014873b160617ac81b801302f620ac6cb8673274a072444583bf0f261ab43168643128a3bec28e818f184e29c44a88ab515da2cfc8f194830a4d063e3eb802902e224c40bd8d97039217ac445842f12d608f426e85cb153505ee581903712d636b448c855111ba064c67484050a7247d49d2401387f22c0c81b85eb12d6214c472891b0fae00a439d8d410d2e3d4462883b9067620cc46688dd0f1a4e9444082e5061e0c2417181f11a4a2b7c6a48d2915f227f43538e150fce440442a84d3002645a429c417192d6214c39d817b1ac60e9c81b8171129e093c2f58f51031e0cec419878d119905c64b5873b02f6358c1d390370396214c3cc818f123205c441588bb274a237c404824319d1063e0e58b7b077a0f1c9778ce9069223b20b8c72d02e21cc20bdc1cb12d620c42f4869f217a19746d68dc10aa218b432386ad19d2253c29c9167128905c635686472a0625120afc7d7035a285482b8a771e1a2e0c59b853915c628944de8349206e486c97740e988ba08fc1c88399077a03a20a8c02912be253c9d28075191a0b2a08bc93125de045c5fc8ce8828b00a44af90571462) (ReplayFast.packedGroup 6 0x15542dd81d904dd020606f808120ae0ddc56d897314ee2b5c674940d0a71020682b837701be2b6c0728f29121a24ec6a089730052257c0d693a507f214e42218ee7126a020459b8b3915de2a74107841906a206d61ab835916bd03961bb80df00a214dc56d87691a8225cc4af81ad14ee4e9456b89450a72110c7738bb1126a2cdc81b8ab7144a0b4c1ab835901b24f647f889f51e2d037e82b802900a2037c46f8257121a3ca40e281ad12e64e9467480e507360eac5238931236620b2072c95f07f235041258a3115b6039459b8b3516722b8c43c8ddb21a2083c3ac8349069e08a427681b481cb2b6c4af83f9152625cc6a0824b127628c430386ef12563a345c48a8f089a112435686cf0a5e2e6c49880e501562bb417e8419069a2d6a12bc0e3038b06b40adc97312be4e940d390368273007c1b740e38a56190c7eb8e9f0f6e1b6413c8c9d0c4e0b54ad080e30612466c20140df91be1bbc028802906ee14dc56d80df1e5224346a0897312be415c0d68a77274a25141fc8ce9034e2a4c09c8b37166a2ce457180e51dda39cc55182568273257c0d68a77062a0fe45498d41029248945c4853500d614bc5398a0d01ca2bb420c8b5b0272435457e40e595c229c45b584ed0529037e1bb83e315b625cc4af9057035a29dc9d28ad7128a33a40d3903701ca043459b919301be2a3c06c89f4821b25cc5558a37144a0d2497780d9126202ac1d591130eaa263206fd03720ae06b44b98d410a6e2b6c8c98b891776489421d8a8f0a4e3dbc72d80d901be267c1cd80b9126213b402280ab19b903964a281ad12e6350418a92ef01b227d44988d7d0156260c27680df166e2cd459c8a2521aa2bec77682951a3e226c50f8d2281bf1da429b919317122eec21d852f1cb629f414a80b90a42037a069ca9f0541014646e81ad20ae253c4b98d4102b62b6c55f8075274a0144069843b151e1134221844b0a723ed407f88df19d2039451883f9109204340e2862d0a762af20e2c849038a0b64ac086c70d1a13e20e2c733069a0d3c3698dc515da2b846a881c4821b1ccc7918f350a26143c1a6834f1355034e02893a500ea2afc0d69057129e25cc6a0815b15b6034c51883f91092237c67482650d2e1b4433e811b20b214e4086816084cb1ccc424892b166e2ce459e8ae315562bbc5128eed1336349c587834f06ca07f43b9860282c31a5c15380ff0da219f42c38427054604f454d813f07f60c3caae410d909220144f58d9915bd034e02893a500ea2afc0d69057129e25cc0ad8adb0ed2043429c88df19d20d2c20380d302c20afc16e862d157a2d54977840706960c2c132887305390afe29c8ce9080e0d2c4d785b7206d0586203834b0d2e1b4433e811b29d2294c5288a37165e07cc81b89310c8e2d5413292ee81a7043429c897311be33a4203834b20ae1da402893a500ea2afc0d6894f1a82056c56d88051052335c89a8f51206e058416e862d157a071c5aa82b114be4bbc01387291e6a1ab413c87390e6e3ac417280d3177228cc052847482c3056c4148f5119ae1b4433e890702c20afa16ecce90dde0c045aa8235926202ac1d5910e821b056c3b48051274a01d455f81ad129e25cc56d86ef05ba237c07283010c5a2af41ee8cd7038e20a47a882b1120e1cc2072c107021a03948a492cd10ee09e41fe8109275a10a405b823517b10c0667490571a82297c977802706920c047998b5111aa289c5128df3101e1b243638a3d13322cdc34680930fea2e242f9430186921ce439b82c91a9233640698d8b171235ac7359207010e26aa164c7370e722a9c5308a330c0208dc8db801e81a7352466c8d8b171235ac2e988e880a34e9403a8abf035a415c4a789731a82056c56d8377128a18c4028843b151e1134221844b0a72237c67480d307f221243998ee115da2b846a88a71038b57fc69340d38c622afc0c586c31c9a149c08681c5029220fc3fd901d01a623620e2cb3701e62b8c55582371351043666b8cef07fa0fec098850881a725f47b787d480a3253c4a28631274a01d40d690571a822b6c377805107f221241a18ee11f462bb4408880f1aa217f4086860080a3253c4a2863106ee4e9403a8abf035a415c4b98d4102b62b6c180853900a241340e286c3074a2cdc0ed850d15c62aac3008237010e237c67490d50591014656d815b129e415c0d68abf00ea4e941bb8945060214e446f8ce9135e06e40698305101e20444a7905706ee2514180853912e633a4203834b0c623504377910f00a202b43498df2860b253c82b8377128a0c0429c8ce906963ccc0698051929e415c1bb894506020142069c97307360eac5238d771ede034c49840518a7225cc67484070696253c4a2863106ee415c888910f126202b40288239078235dc069839080a31cdc39c853919d2101c3188e4d1a824bbc01391770606275c56f8aa7150215142fe805113510c0e39b87390a72352466c81bd171214bc1618a0b1a424d2a180c6311a82237c674818b209a1b0c1d28b3701e614345718aab156e4354300823721be0b262a289a883171a5c0c582c90daa299c0a08a9b085204dc6ef42e9938a149c22280cc85bb1b440c540ff9ea21b44153867d0b0a04dc03140e590e603fc54d88fd07c2039472d42c990e60b7416442e38fea1b8444d41578dc2055a16ec6d51535)) (q (ReplayFast.packedGroup 6 0x15c069405b8632471c20982ce80ab0ddc040805115b61bbc0348973035a251429c80551b062cdc02d839b00e606bc1bc81ad1b062ce47768b3715de2b8c59a93a51a8214dc125807d121a0fe43998f552a32013ca5f8a7118ea0d5c1ac85450b3e27fc54f8a0d040208a46928319175d01f63db82390b3101ce1cd93a512e60b4c01381d10746289403e8651008e1ccc66b83f90f6e01cc3fe88011c72084c2b2407380e60a0c14282091599016e1bb81ad12e601a429c80551b062cf44cd8945274a014429b8adb0dde016c0d780b30526101ca0b40b386f206b44b98d83167a266c59b8aef166a25149d28d41049602cc48683f90e663d54a8c81b514e102ce1258ab715562b8c4b98443128a06b46a087b7047203643c389f51262039428586110c2e1b2c05c80bd0a6a149c9ec85d902a60434674405b92e614e46c18b3d13362ce47768b371486284c2218d4105a64bbc2d18a25163a34040f087330e6e03242ec89a113e2010c02d8bb90f3a0c84749874f04c5016e18c953302aa016a02ac945035a01a41bb8051107e2124427885107f2015459b80b3128a4e941bb8adb041a290c16992ef144a2c7439c811e80ab06b442483f9107e014402a80b38542505a03ec1d101660e8a02ac1ad10a2213c56d8973037a149c4f7852f134614e41d98443109220fc9d28d4100a214dc377822b25de055c02a8a6100fa2234251815500f201140db84f50dda1764460422b87f2014456d820d92ba06ba02ac1ad10a2213c56d8973037a149c29c83b3136a015412581af91be26ba0abd2ef05a614e466c897913fa2c7408fc7370585015697782d313de280429c84431a821bbc0ab8adf154e29840a986330c1643b415a8a410e721764528811f00ae015427a880f036e1d84730820082a728040a986e100f2015c27a87590c021d8439c85d9014a08020abd2ef05a60c0c4fe406b83c208aa034c3770102014429b8adb0dde35044b981ad274a25140d788df19d2055c59b8b3516722cf45718a4315de3bb44cd8069121a0fe43998dc51eaa5464a5f850b042e20bc977820d05fa01ac8688a9d05ae0d3c328855f141208a419081fd0a0d083667493a512e60e6c1d5897b126240dc0238329145e138c71c8759100a2002035c97319d206b43eb85370dde01aa072c94513ea0832035cd4115de25141fc8733297e0bf4a8c8a43105e3d5457182eb21a2098454e844d069e157c504822906420392034c377128a06bc46f8157166e28dc6a48b3519d24e940d6897307c602040288adb0dde062c36190d1053a0b5c03482b3021a0364469874b0e922a3c977836f059217dc1ce406992e60ddc4a28b3521a20a7416b80ef0d861da459b8a43142606b429b8adb00d601a413e837901b240dc19081fd1926098c1168043134a283216bc9450d862cdc55b8a37155627d4498903f01e602ac88980bd240a262213ec9731a822a3c9778e6b247226145a880c904f90a764b983ab148e25ec14e893080d72cf44cd8b391dda2cdc55b8a43128a06b44b98d410a6e01ac2269197229a4bbc49880d9206e0c84598815505b901ae29b8d4112e606b459c8eed167a266c17e89450d862cdc5218b3505ae01ac4fa42fd88960c640aa889b05bb2044167406ba1a21da44b9853500d609bc50681fd206e08ac06c88e925dd0b5e59c8eed166e2aac11b80f305ad055e67493a5035a25cc6a0808100a22b6c0a4818b121a0fe4399815707360eac523897b126240dc328804706c20b7436594bf0a3a041c54d8af31d2e28a430d42dd95b6014404081490736291c0c5890d0d2e0b745768dc51eaa142c10b83291c72043c66b8ece85bb48940a487d7171209820abc14903160fe46a087d702ad0b3e25082ce85ab14d4293847f0dc213d44f541578e6648940a4892917122eec293852f04c22bb45888dc52a32182414a89fd154e28cc834815684c314d4539852f0e662b848688a71071e0a5427684d90eb216542bd41af928a4e940d689731a820f8c1bb808100a22b6c377883f1092213c42883f903161b0c0d78b37146e237c67490d505420984159807d021a257446987370e964bbc7588be317710a86523897b12ba40da130c945166e33a486a8b3d13362adc5218a1315c606b442483f910a220fc4b9853704c211348cb914d25de257481b832103fa42240aa8c93003a281c116426199d22ce47768b3514de2cdc51b8aab128a1b0c0d6884907f2214442789731a8214dc1d9826104de104c07980ad03fa27d423a829d81b240da130c851109e0ecc29389db01a613d4345859302ba180a0d7c6c307f24e940d689730a6e2b6c6b5904d1bd606bc035852708762a3c506899f11be257467482b3206e0c840fe83a904de28441308c930086085c077893c84df35045708d9f21a22f8c2ec8c0b1355039645084a10a9d037e27684ac8103014406f808112e6257c82b81ad14ee4e9456b853901ca33a45cb9037006e099653a86dd1461039602880df0102415c4b9853908862b5c9d28a77035a257c014853715b61bbc1ad826f176224d4072856b206e24347eb8265054e1ab4169816c84df415c4b9853914ee06b40148a751462099481b90f30d5a3f5a132c3b51f8a095a072c4431dce2ec449a8b37166a2ce45718afb1dda39cc072875a84af14ac16a820f84f23f5a072cd1f1132) (ReplayFast.packedGroup 6 0x237c6748ad7274e257c004802912e60de44b58945019e1b0c81b897b031e284455a8ed7207e142c032878d1d0e1e047a9810a80cb142c0fe87691a821d6c56f8af914d627f41e6834f069a01944a78ff124622e1a032c50d1cc6481c2b3859f003e272c50691f9019a0194116418f83fa2b846cf82cb0eb61d7c4a7878d131a17ac05587eb153624c42e5908282cb3d4448b8025854600920b0cd4702dd03f63218f0512d617ac54d846f02c21cc407e8d97122a3de20b0cf51122e570209fce7f086d049e346828a82471a0c7a8816b0bfa0adc276801e823f1a5c4b58093115504763e98380822b1a5c049805501fa2a6a086c6970f6208e490487871832137c1ea40cfa412033c2388c18819f25ac904823920ca30641cc8d53152a34e46ad91071ea22b2a060c7b1047247cc0f540a391be25ac34b8055183248240498919084e4eb48de85e9070256fc0b283070efa52dc4d885810b71024e02a8d97122a04dc6ef8a9a8063008c52f9057151e00c446e92ef11be33a41a4802710361f5c4b9896b274a017c1fc8733012614e420382f7206e028c7368a2511aa313415a8eef0fc628a45298b37147a089c50c83eb00fe3c6c09380cf1ff628844e540a38a724bbc46f8ce90692206c0518a9d14a60fac0408287013b1b545e14093a74a1ccc46f8ce90692206c4b580730f7e289446a8a7113fa2cdc51e8a49156a2a9c47c8385206e02e403f894504f23674312894f0c5a191c3c88f35012624c203fc6c3018224cc4a7883f0bd61f24461405fa74a237c674881b12e625ac43280690ffa14e41438d85080e0fac3c687af0f62294c03a903703fa495a018c8dd12be4bbc82b897314be008c56b803107f200ec02f853905a601fc4a28ddb166a045203fc2d30a720024977896b118205440c789310d5a17ac108405f87f2415c011800925de2a3c52f896b11be33a41a4805f128a063c04e932e80bf4bbc82b93a511be33a404a903706922a3c52f818f265e1b0c02f4031a74a2b5c82b895f00524bbc54789731a82297c0118769006214e4169810d128a01fc53889fd11aa28945208a3314aa2bf446f8ce9004e101c83594e902fa2eb410f812710b216a2086c2d30a724bbc53889fd11aa289c5208a3314aa29b408688df19d2009c2038e6b11d241ac59794e907d647248748291233e2772086c2d30a7235043618151079a216442d83f7051a1f941f8866f0d1a04944ad4031a74a2b5c82b895f00524bbc54789731a82297c01188df19d2009c1a4810d128a00c40cf8a7113fa28945cf8a4115be28cc57e8075228e41a43af821703fe1e0c41f8c190fce1fa40bb87c0821b237c6748349274a2b5c014819f14e229048a382170f0620fc60c932f0d860152051c96b0d2e1b44153867d2bae4a9c051407f92d6237c34b86d1054e19f405484df00fe188a054c435168d028e08f807f8c56191c5574031804625ac34b86d100aa19f427e8137027e00c42f487270e5a191c03f4081903625ac34b89190ae214e2039c81b12d61a5c11988aa80d3219440d896b22920f647a88919275a17a461787b106f5017e01187c90bd625ac02a8d1315360ccc40988cb275a0c241fd405b92d618b44fa81c11aaa1cc448b85ca80ab1a5c09e86d50cf9008e46e802280a34e6c237882c804701540118051282e25cc1d5897b12622d5481b40518046015446f805e80474e940d6905712e63504028808100aa034c32186070a6e2b6c37780a306f203fc51883f910921ccc01185391dce2cdc59a8b3915c62bbc7768add1eaa142c10b804f023e31d45128ce925b2016c12583210f9e01247b988a080b70d644248ee7166e2bbc7aa8add167a266c59c8eed166a29bc57187730245008e9d280ff07f21ccc0d68d4101a614dc37783e300e6237c6748023144a0b644fe8b13166e1b1c3648adf14662e24834806880471ccc42483790dde0d3402d81bb004607f46af405b869e0d341bc8d410dde40dc5aa89310156016c7aa8aed15e22bbc5708d5116722c4c6b58bab171201a44d5868d0219016e1a7834d109202a459b8b3516722cf45718aab15de29bc776899b05d62b743b981550c06016c5ad86c9058102a66b58bab17122d6a051d3a5035a415c4b9805100aa020456d8a5f151e4bbc051853905a602a41fc873301c73f8c82840a985a614e482b92ef14be02a449585a3166e085c52187b302ad02a652f883f04ae06ba051d2ef151e297c9d281ad20ae25cc6a080510102015406986070a6e2b6c039816112562cdc59a8b39167a2b8c5778a6f1dda266c05483f90e662a5c0518add1eaa3e2c51291c50ee6013c1a4815501c61b2433286690582134c08e81a30eb1038e3998527044627fc2768cc481532a3c82b8a5f010201540398adb00a2034c0d693a525de05844958b3d13362cdc5218a3712e6350437780e311be40dc67481fd130a0d2483488e919921b1c36480a882c3415c4b9883f10920fe407188df02a640dc6748217064207f469688e88247055409186c9024a19a20aac6c70b861992091c35906ae2d6c111831909a60b3c091866c823f1b4431140ff81fe055408f4157947e054c0aac87304f1054e295878a823f03fc6558a3e821b13b430140ff8a56389410740d38c861e346fc890c816707f41ae407381fe20a40b0405580aa415a034c52705aa)))) (q (q (q (ReplayFast.packedGroup 6 0x40dc4c389310bbe18ec3c58b5d0a160ddc4a28a6924c101960089057001e33a44b98a7900aa003c0d6801120ae21241fc8851109e20fc666897314f237ac97780650876110c22689230a7201a43428073225e24c4567894f11d62aa43904073999a1a1449c8945225e05640e684f302e501a65338141085208fa032c973002229e482b8deb25de333449688cf06ee016c02fc685225e279202dc1ad002233344b98d41001e29e4018853904a22bd44988a37159e254c4a7405599d206b442483f910a2213c41f8ccd1a8229a435989210d7e249c01883b30a4e14e44d7899f080e09440dc812b0082127424f8931136601e444688910df61bdc0eb84f5129e4b2c5418542808b04244398c43160100c653381410d3a10a409b867d1bbe0652011c78d1b7a0aca007c8dd12be008c1fc873b1462004482b8a77005206b466689731a8229e49d2890d0f2e2a4c007860700622cdc59a8b3916762b8c5778afb1dda2dac739875b1d9a338c8808b752af2226c2aa81d90d32209453d8a01143a29cc23f861d040244148b980ad082626ea018c01114f2415c4b98023001e181c0d6895f199a29dc9d28797129e0fe4014890d152628c46a0801717122e4429388df133e33a40d3815b008a074c4988aa5036620741d580ab15fa03e48278144801f24349d2895f07f21cec5188029035a33344a28a69172a33ac5a48f93001e2cd459d81dd063e2b64018402391ba1da4008905712be29dc01481ad199a25cc53c8ad7274a1e5c4a78023166e2cd459c8b3b167a2b8c55b8afb1dda2b644cd87e70fd255e42b5903700aa016c0eb8aa50dba25cc49881b303a22a3c2518421112e1ab435982450e1d016e6668d4106ee24e44a28a6904621844538808f03c63fc202ad579206e2bec3f3856b0fd233343cb894f16d61d6c2aa87c51132138c27681d90b7600c404481d71d3e021455289ab13121afc91b4031999a0ddc49c894514d208c491b8a71011e2622011c011199a06b482b895f1e1a251453c8a77002e4e943cb894f0dba237c0e2401794be2a3c4954011804600c44b990570022237446f93a519d2005c51883f90e66015429c834b080e016c57588d5206e28f45aa81f31261016e46f8ce90a72101c1a5844307f21ccc40d896b128a2a745298b3718ea2bac1f58ab5206e0a1c03f809d0101015601190570022005c51888dd103600c44b587bf00be24649d685e900ca251402a863100b605844a7406592d624649d685e901fa09e45cd811d0e5a4f6c2558d3903224a1c1c982691199017e01180111036059202ac94510361efc039801707f2237c67488dd274a1f5c4b9896b1106246420293ad0b1a17a402a816f107e351c0bb805f0ca2341202fc7331262520449880ab075625143618d41069e0d3416b8933089618a476b8de7156a1a346a88d9f04ea0dca02ac6c3274a1ccc6a0894f00ea4a8c5848791156a1a3457081a30eba01460ff88e2802f237c67488dd12e6219403484390a72110c1a5805e8023415c4b98031004625ac4af8009002218b402a8a3107f200ec02880650a72005c35686c30e4e25142f58b9b1579019682b805500760fe45188011005200c401193a700ca03f44a78abd01264c6a032c0230062415c02a8a3100a20044316895f001225ac4a28631129e17ac393805b0cc1014601d895f001200a44b980a900a214e202ac01120ae008c4af800900620de402a85390146008455e88df16ba33a481b8065274d028e316896b128a27d4318894f0bd61ebc39881c1038e30646cb88c280ab25ac46f93a719d203044a28631129e17ac3d787eb00b62a6a008d05712be008c004802912e63504018896b00aa14e40518a3107f200ec05480170d5a1b0c4a295d7129e059c39d8791033213cc725875906b21a340088ade802f257c39d84430052350400b932f12661a341ab8359166a2bec00640a992be0fe439d803b001200a446f8ce90696101c05482a70da215ac5cd87e712622edc57e40a986960fe439d8443153a294c57e932f29d21f9c356811b0ad619ea051c0550a72008c4af80310146505c05493a70042253c4b9840706960de403284f3206e2d7411a40a9a0ae008c0188377128a1b0c9d3834b20ae25cc22183790e6a0194076932f053e40da051c53920ae008c4af800912d6237c054802311ba4e9456b897311be33a4203803106f20434088903680cb25cc20387350221015682b802312be002401489730062237446f93a715ae33a40328a3107f200ec028805501fa253c3c88347263624c4049c50b1b65015646f8ce911ba2b5c9d3895f001200a46a0896b128a1b0c7d1894f0bd6015448c8405275a024c55a8aed166a3b5c81f86c1029224cc28d80b908761134225849307260e642978217052a2e0458b878d206e09a4409409395f6068c3e587e680ab2514361891500aa2ad459a903f126602e421d839907f607b410240558052257c57d9101050e042a028c3f9274e23744b581150126047c02a894f123217a408e8fa3128a1b4402893db0e59019601188df19d2237456b93a720ae257c004802912e600c41bc896b014603041bb8945019e063c3619037123225ec0fe8405275a0e043c690f714222ad476b8065207d0306010894f033a24c47319037020e03020d1cae11aa229c4aff875e831f245441988dd0146) (ReplayFast.packedGroup 6 0x53465f81d30d5a142c81b8f870f2653aa00bc01114f2237c00b8ce8806f415c003803b07f228c49d28ad712be00440028ccd12e629e4012860711be33a400b8379006e24c402286ad1f0e2cdc57183c91c5240da022c0dd205618ac325850b2636253a01bcd410156015401b8f87166e2cd455589d1146e068c2ad804480ab02ac53889fd139e2b7c5538a331c521804022c4f30f4d00de35f86bd0d5a0eac0d9834d008a112c5958b5704ce2cdc2b58413155600dc33c4045869a0d3c29789ab139213b406881a3139e45d200bd05725de3e8400b40378d061a7434d85fd0bfe018c15b80a0804b33346a0894514d20fd45928b95217e023c59b8b3515562adc57d8fe70c2244043f3851b03c60e1a003c00f0022001c1938938800f4e9456b895f001e0044002905712e6001c53a837711be33a401289cf14c600dc5678b5d120a253c81b8e3f0a7100de6748ccd12e624c410d90af032a253429c4025a74a2b846a88d9f00aa1b8c4984007804a4e9456b895f001e00440029057199a25cc53c800711be33a402f8045166a26d44968539087600da022d3a515c235446cf8a7121a2068c02a858f069e01d44c4893102520eac90240078ed2415c9d28011199a25cc007888314f2251446f8ce900be2d440038ab5166a239c0bf8611125224b45e7850b107e216421d84db08721e1402289cb206e03bc06681cd010e481a003c94512e633349118b511a822b846a88d9f15f629c486881a31fce0d3c27684f30ce2262414a80070b3e15142af875b15222bdc50687a3024225ec18d82890ab208b42fd80ab230a091c12c877f1b0e283a012d3a512be003c008800520ae33344b98a790d5a29a40328a75124a237c0128ce90a72094457a89311472340c02a4065802229a435693a515ae257c82b8ccd12e6003c53c88df19d2017c0128539088658345198af480bf33a482b8973151e4bbc013834914e227f45318b35154e28cc8db8fe7123d01564118b5d129e0b2c81b404f94de17fc0ae8668808b05fc30880b90a160e4c3c283e0806f0094335894d032900960848b01129a310a011ce73027d003e46e802307f228c402a81ad002233346a0800f0fae415c53c93a5121a00dc012868512520b6459b8b351672022c0488ae315562bbc1608a6f1dda3d5456e86030cca418402781df02aa053c2698b68804b00dc02293a500460fe45188055035a00446668973001e1f5c82b8a7911be33a40128539135e110c6c18251257e023459b8b39167624c45718a851dda2b640e98b21129d0096011800f002225c4018805f275a009434e810f0fe6246202fc8270b0a3b3a01bc023274a0fe45188055035a00446668973001e415c35686b311be33a401b853900b6009434e8276804b4eb40078cd70049016e34d826a806f1ccc01b404580460fe49d28733121a28c402a81ad002233344b98d4120ae29e449c894514d23bec46f851b19d2488c0fc8ae315560bac7f38483052a0b62011c8dd008a017c59b8aab11be33a49d2876900aa06b40088ccd12e6350400787d720ae29e4011868511d6505402d894f1262075c81b8985159e4bba011c04500be2cdc5428a3713a2237c67493a5035a00446668973001e1f5c0118069006221cc640819500ca086a034cce912e6415c53c853908862bd403f4023808a017c59e899b16762b6459b8ab7148628dc59a88df19d24e940d68011199a25cc007905714f20ddc49c8945246e05fc39f90d5004601a4547844300f214e2034cc8102ee29446748d4100d201e429c94e918ea434c8748737136d01e6640813d020e0212034cce91a824bbc013834916a246dc0f24023801e25cc82b80230876110c03485388047004400788df0ed2008c022805f167a266c59b8ce9274a06b4666897320ae29e403c8319093a128c2028407034a06cc29c893114ce0cac0a0404580be2cdc54289d111be33a49d2800f035a004466689730d5a29a410d806519020112032c0db0e3618ac06a894e808b004466690570d6629a4022805f167a266c59a8a51166e28dc46f8ce9274a1da44b9800f0fae29e40118031136614e4032834b080e53a423a91b706d60fac05287a880ab237402a405f91be33a40078055274a06b44b9801120ae29e4040892f1c7a10ec547853900be24a2042c3fd08064eb43fc869b0cfd017e66688cf06ee017c0188873032a2a6c33585168103237c0078055274a00444b9905714f201140404025804a018a022c011199a415c3598a690d5a25cc0078a8f0886011429c4081999a1acc53486ad125629d40328045808a00c2032cce90a7209444988b5d159e0afc4a7405b999a1acc59a8a6f0cca19a459b8aab11d62cec56c8ab7167235041bb8939128a03cc11b887d04163b5c38485fd140a434c3fa9005099e3fc4512844b05f501569d281ad002233344b9800f20ae29e441f8849109e21441fc88df19d2008c02a8065166e2cd45558a6f00b610ec5478443089a1124491853900d201cc47594150975016e555801120ae003c1fc8ce9035a333453c807900b61a1447594150cca253c498856b0a56054c72e8acf09ad016e674800f0fae004482b8a7900b600c403fca5f011901e65218a1307f225cc1bb8945117a4354285827d0f16085c3548986804733a41fc81ad199a25cc013829d12f60eac011894f00ea)) (q (ReplayFast.packedGroup 6 0x1543ad82b303ae269c8684055900a00a443887fd050e279c10b82190f061edc81b400f9f62218a006c00711be33a42368d4112e64e94006818516c62b1433b800f0a7206b4486883f0052257c56b83f90696015c4a28993153a0144a1b8f3315862bf402a4057815e001a028c34b1a82264c54e89fd14a62bf4553817d024e087a006c007274a25cc6a088df19d24bbc0138349001a1f5c0c3868700b206b448683f9153214e412e873313fa289421e840715be28cc529836d1e360fac83480a51ff6108c50d86e0801b001c46f8ce925de0d24013846d274a25cc4ab802912be2b5c006862d00a20fe454c8ddb033227f44fd8a41129e2b7c5198aff082e38a4834802b10aa40dc0ea83f90c5a25cc6a088df19d225144fa919705aa06b42f588d680a318b446f802712e6001c4ab8ce908da151c028843b0a72015c20392ef069235044a289a7056a166c30585f709610036003846d12be2b5c01488df19d24bbc1a48027274a25cc6a0800d07f22a646ed89fd144e27ec5208aa7146629b457f8417024e08dc42a802b086e11fc31a852702e206040628189070619bc112856e805707fc2088ec8801b2b5c01488df004e001c23693a512e6255c674854700a210ec29c8407001a1b5c5df802b283e2f5423e8a3f129e2afc5da83470c8e24c2006c53912be2b5c9778349274a35044a289a70d8a275c53889fd13f61f8c2cd8a41156a2a9c5198aff015a08dc78d91c9001a07fc7d890c1135901664ab922914b21b6c247887480af1b5c5df802b283e2f5423e8a3f1769015668f85f50c120fc2028ccd50a8d013e4aa84a6808b061c0d6846d0d0a4e944a78075157e23ac2ef8c3b155a35445558a8715a63ba42a1870f0a1601dc307880f0ad627e201dc8eb15ca394a01bc5cb0a6100463e2887d0a5d003e23c8546800f004453c800f000e00ec02288df12e6333482b8ce90d661a148978931006e24e431d80dd129e45140e98a3107f240dc4bd93a71a8207f40278b37166a2b8c1ae404f8f2607f43978d6b125a2eac3f6839f087609bc4cf83991422010c7044037a74e33a482b8ccd0d661a148978931006e233c518891d06ed00de82b8ce9199a35043eb888300a200dc29c896711720d2c6158b3506ea29c201bc6850d660f8c02a8b35167600dc027405587c61a143598d6b179e24b40278a6315a6421c384870511e212542e08057046e2a9c07384910f71013e6a890c5009d014634286b311d62a9c5568d511a92340c5698d6b179e421c38490230e321104399879103fe349a027cd510bfa13b486889b7002d011646e803b001e001c40d801111be29e44b98ccd20ae4e949778ce925521acc3428b3516a229bc4ba8daf0cc900ee46e80070fae003c441801114f235044b98ccd20ae4e9401d804f0a72110c46f8ce9069609444988055008a25ec81b8c2b14620fe44968733166e2cec54e8ae315b2074c4a780750c7640843c892370eba01443ac4045809e14e4203834b20ae110c0228a3107f22d3c4964045809e14e402c804506ee45144a740558022333482b8973001e001c01d804f0a72110c53c88df19d20944498834b274a1ab453480dd029a40ac315864b129e017c4bd90371856015202fc94f009e14e4203834b008a015651883f9254e19e43419580808b013c29c834b185601642da903680774e9482b8973001e001c40d87d7002229e452f8a8f25de237c6748027069200ec0228539080e24b449b8b37166a2cf41438a3714a2266c0968ec920d246dc7b591c50f510116007800710360154003800f103603c402282032932363201dd2ef11be33a41a48027151e297c9d29057002233344b98007001e220c53c86ad14d21afc02f803b07f21ccc022853905ee101c5128a5314ca2cdc1f5849d1dce0bcc15c85cd0b55011640d80f1275a011415184008077297c00780071036004453c8865007645143fe87fb0a7243ac4b387b120ca3bd446383390559017e356805a80b330acb09404f903603c402780558d3608ca027ccf5275a0ff42388a9a808b016c33e869d00c500ee003800f103621943fd8585016203c48a492cd06fe4eb41fe8d8d0d3a016201bcad910f9001e46e8006802f354402740078022333482b800512be2b5c9d28007002e2a9449c863b129e00dc53a8acf146100de4a78011199a415c3598a79006e074c81b8acf07f21e4c01d8bfd19d2221459b403b97b64b6421d8217169624b201bc011199a1a1482b86b312e63504007888314f22a3c977892d0ed62d4459a8b3b0a7233a45378afb238a0d4c56c8425079a19a4332811b0aea15cc200855f050e1dfc42d87e8802f004466680070d0a415c359895f274a2b5c007800512e6220c53c8037002e0ddc46f8ce9225e247449840378d0a1acc4af8d4107f200ec5fe8c271c96022c59b8b35167603cc0488aab15f62b647f385fd10aa440443e870509da1ed40f182891355005e0088a79199a4e9400b83790d0a415c35989731a821da446f8ce9225e24c44c5894502b2184446d8037166e2cd455590d514de23ac23d4037999a1acc5c88929179e216403940178d0a415c35989731a82297c54792ef125a1dac59b8b3516762aac1aa8a6f15b217fc4ee866910fa0572003d05712be4e9456b801114f2001c51883f9007600dc00b8ccd0c76253c49c8aa50c5a) (ReplayFast.packedGroup 6 0x16c33e8b590266335a003c18d1565000646e8000800b22dc3f44001800e237c674846d001a35044b98001199a1a140028aa5127218ec4a7800f030e0414027895f15ae4bbc29c9315087a101c4118a99008a12c453186fb1cc1003e666863b129e18bc31e8939154a18b400093a512e633a40d6800f121a0044508801d03a6037481b897b03fa0c8412d8217113d00761fc873319d24bbc0138a99069209cc011834904ba2c445768ad3148211b43428d4100560b3400e86b110961c2c6e288a1092a142c1c280b90c4d00ae1a48aed15a6298c52086850d6a06ac2238e670e160e144488893030203146e280d70846134c56f8a6b0ccd007634282d5059a14d4293852f15ce2b8c23f86e11392266427a89f90c0615b405281e70e9900461fc8ccd0c76253c49c8aa512e635046748ae10022074c059903680230fe4674873325de2a641a48a70801f06b431d894f0c7a4e944b98d4103520a740eb852b25de40dc159834903fa0c840078a1114c62c4412d82631cce085c10e80431dca267c01485270bae3c2a007c1fd15c235446cf908907a644dc1b78be3086e17e41f44005801a333400093a512e6001c46f8ce908da003c00e8883030e00144af805514822b4c0158027002100ae0068ccd000225cc003846d00aa2b4c43e8ab5003a061c4af8005274a003c1fc87330d0a350446f8ce906f204144a2899314d20a9489886c111b6477c29c854d0696101c02882f9096100461fc86851c961ccc6a092ef15320d2420b89fb11aa00446f98aff147a13d442a802b0f6a05e202ac007003a061c4af800f07f2003446f8ce9008a04144c982a50326376a022c3f925de2a641a48dda803b4e9400783f90e66001c236800d199a1a14000897311be33a40d6890d003a018c022839b12f60eac81b893100aa2a0c55a8ad315da01640e9894f0bbe015c3874059999a1a14502887d07f2018c3998d41128a264c534938b1406488c384894f034a0e545568d0305d6236c0194055800e237c6748973008a0eac498897b206e11b49d2800d0002333400781ad121a00741fc87330d0a354447585ff129e0d7c0e9899314e10116003846d11be33a44b993a5001a0004666800f035a243400e83790d0a246c0228a1114c62ad45698aed162221f4502805500b206c44d98413002212941a5855c80b333340d6846d0d0a0004502897310fa0fe40318d4100b21fd402f805d090611fc49889a301ea23d40b1804303a640dc0fe826280c7203c27a8f09046d017e17581ff08223c9a02ec685036602ac58580670f9a39bc0fe896880b311b450283791a82246c1a5853900b24df43568b730e0a0b942ee845b0c1a092202cc8d11a8220fc95b9061042e1fd49fe889b10ea00a202acccd08da1a14502887d1a8225144c98a69050244c491191df262214e449880b90bba11cc1c983990fea0f0410b903703fa096a022c00708da237c6748973274a00340008ccd001e06b4486801d07f21a146a08ae11aa2367c1758127046e43142fe8483131e19c42768295100a00a41b58405080e14e46dd90e500da017443a87fa803b0fe43428d4125de009c54c834904ba004400e8ad310fa28142938023086e0b54572823680470bac6a5802a803b0d24008825d0e6635045708d511bb61aec4c782eb218a17f420386e1131219c450d82250532279a007c00708da0034666800112e6237c6748769001e090c013897b075640dc29c81a91262125c53480d9035a253c55f804504fd003e003846d001a33343428001274a237c674800f12aa1c0c4358efd1bfe1ab400e8ad30e0a174424b8007030e257c43589551bfe003477e93a512e6237c67492ef069214c40278b730a72020c0758407206e33b44a7401d88da33346a888eb1c16253a007c46d199a1a1400093a512e606b402a89cf142229045318a83156a2b4c588800f03522514534922322be44c400e894f12620364159401d999a06b43428001140a25cc43e8d41128a29a48af913126221c244a789310bba209406c903703fa098c00e825b0086149c8e389a1082211fa007c1ad08da33343428001274a25cc97783490022003c3c681030566008c0eb893104361ab428f4023999a1a149778349002221f46a08945134e29a48e093110c2224c42e885dd0a16011c2b184e31e9a2ac451e802b03ca37ca008c0ad0826427a007d2ef199a06b42368685140a21f43b493a51236004400788cf00461f5c43880590bba203c83088a305da218a02ccd410f8e06cc4988057129e054c0eb82170d5240da02bc4f316da177c61d82de80473504014895f0a2200ec3e287f50f8e253c29381b3003a24c40eb9036801f0d243b493a51a82246c01187d710e2003c83088f505c6253c2938153088a37f2011c349274a3504014895f15ae455c29389fd15be008a008d2ef069233340d6846d0d0a281443e8769274a350448d8945134e29a48e0931123be18442ee80c90a1600443eb8ee5001e085c17182e92471004634281ad128a457c50293a50052257c52280df002101560d6876908da33343428001274a25cc6a08d511b3e049c11b941511d643142fe8931129e19c4276805506f2036481b82b306421aac4d089c714f606a4021894514d2098c5078a171bca2b6443e8a05019a14843094055a74a19c46cf8ae125de0d2401589890e72))) (q (q (ReplayFast.packedGroup 6 0x415c011804312be00243d8833d12da419413c8a9b03861cb432e85e90ce6245461687831bda14e410b843b1a31010e000896d10ca206c27b402391be23740368ce900024e9402b802300b21e6c01392ef0692010c03a808912622af403280ab0c022a9c5568ab113fa340c51e874f24dd0226000804312de072c14d864707123ab46b1842d19020b82032c00100da015c01180590086253c03f9057274a33a43cd92ef06923cd403a80270ed206b46a0848912622af4055910f0c022f945538aad19b2340c77680bf00a214e48768089017601941d9408983fe103c5b890ed049a02ec44e87430bb610da02cc00100da4e944b78ce907f202241dd8b5516f20264498805d0a7202ac02c8d61129d0166321805881134e941fc8733035a01b403f90571092000402b802319d2009c977834914e2289c4fd88d515da26646818a3d15ba3e2c175850b0112253c03a8f350482143c402801f0c020db455e8405071102265d086ad00a2054202bc05715ae00a49d28ce901121b745ae894f157e0d1c498408980ae01b403f905715ae29dc01493a519d24bbc1a48089129e2afc79a40898c86075c2958fd704ae189c3568279155e2f546ca815080af01b44af8029274a00044b78ce907f202241dd80990a720d2c0cc894f0c86015a044c90d07f201b403f905712be2b5c53b8029274a33a40d68d41004e4bbc1a48ddb14822bb40a18add1eaa3e2c2858199129e190c02f8931017e02240028a251e663bbc57e84ed057a21545ba86590b8a0bc499740898da22e8203fc001194a42d2036c8dd035a000401e87ab07f225643b2895f108211b439d8ce9010e4bbc1a48029199a4e944868685000a28944fe8f33050e2b0c57e84f516ea45ac053403d91ba415c0188a7712be285466681ad274a1e5c4a78265035a4e9482b803114ee28544af8ccd0f2e253c1258ce90002122401e86dd00720fe44868931008214e41a5808a808300041dd841f08ba00d48d992c922d23dfc8a582ae807b06b49d29057006229dc50a895f199a1e5c4a78ad7005233a401392ef007a243418a403da5de0d249d29057199a06b40eb87b70a5624c4055803700fe2a942958b0101722abc340856b026a2f8401e8afd13a203da01bc685018d00c646e8037142a33346748031008228c481b93a50566181c000876900da2b3c3ea822f208501b646888cf03fa1f5c50a9057199a06b46a08931154a390405583ad1cc62c2c75d8d59101e20440398a39146628ec51e86910c3a10dc29c8d031dda35244cc8ad914f62a343ae84ed0a4615f403686bf0d7a1bcc372861880db01b449785ed0bae173a036c8891d120eca020d05719d200044d7841f23b201cc0308931154e5052018cce9006e40dc9d29057035a297c977834900620fe4110873321863d52018d057006e285452f89af25de009c6749037274a07f466681ad00621acc1738685022e253c325852b0082320406d8626808314ac1598153042e1a54401856b235a38e43328561158600f4509825e806301ac34e8030806f23740d69057000200dc3cd83f9109228c41bc824b142a33346748489274a2434399808900e614e4036808d01de00e406e853b0762253c47b862d149a177c0ca89a50c5601042a0406da0ae00dc6748ccd142a00043cd8a3107f24e9404480730a721ccc48681ad10923504046803901ba253c47b921d07ce0654407881100da28e459c906b0bda24aa046cce9006e333482b8a1500021e6c51883f9274a02240398539069624340d6824b091224c4045c73310920b6451280c70de62c4c59b826c81131ccc0d6884900021acc34280891706022c29c811b006900de6748a5f25de00dc46e81ad20ae0fe41a48a15199a4e943998089001e038c29c40898d660b6201bc02719d22374977834914be285482b8ccd035a35049d2803703ae253c03a8abf05ce18ec007853900ce29045418b351709019e5708d5114e23f9c2c7802a806f4bbc1a48a5f142a415c66681ad12622a940558067006e003c03a865f0a72113c6b88d510c01019e35982e7282a253c5538ec300cd021e000895907761902042c00107763b643d582390de1020e000846b26de21d2040c001249e25644388dff153500de01b87b70a5601fe36f809e80f3000422e91688073037401c8ccb153501b606e8af1150e40ac315864b0a1601b203bc239125a24a421d883f08ee1e2c05c850b0c2a3ba462740738002117401a9169055204f454d406d95ba1d8a035ccd702d20002034c001083e0cd2007c001083e003a00bc6851f220ebc4ed801680c31a1407340379d3e14a41638aaf26a6161c340400f80c2003c48882ab032a00da033c7b71b69003e0308001120e12dc0078a9a80c3000434e869b19ae0182018c00102d2241c0078c81006101962ec875880bf00041e8804701c20c94186405d8c5a27d402ccf051535015e02e8001077625bc02c87270d3e015a02ec00116f209e202cc0010776179402bce7103d10146000896f08be3ed48b48f5100a101565218ab716e234c476b402b80561802028c00f0a11013e0dc806b16e1010e3db8b9e805726a405287428047034c55f401d80021a5c15386d10b0a3f5c05a8d630c9900461bc84890d86239c8268bcf0876116494991f6801b0034000400f8002107c230891907fa04c466b400d8daa) (ReplayFast.packedGroup 6 0x3e0038001002a2b5c9d283bb001e1f441fc400f80020eec0118945000e00544af803f067a25b43b488531f46004c4a78a690f92204c6b18e050876117411e932e800f2374000801f000e415c0438767111d001e0d6800707f2212448d93a50e66008c4a2800f0052257c0198024801f008c4a281ad000e0fe4424891b274a1ccc0198ccd14d228541e7800f0a722e0c37f4033835a001c1fc88490002007c1dd93a50e6624344b788df013233a429c8c7515da4adc10b8038803f4e94003890d00462514019802912be00f482b8005a5de237c6748349004e06b41fc88410e6635040008045286e27ec46a80051e662904576851d0a36340c51e828709ea3e2c47f8e7f003e0db41f2916b0a7100f648d81ad000e0fe4019895f108200a49d287330046251401e8025999a24e450a83cf004900f60118945006600a49d281ad000e0fe44af88411f46253c399804112be00a401188df00774bbc6748027007900ce97793a5000e0fe4399890d004625146a081ad000200ec82b846d010601ec6668a69127214e416980630d0a094c50182db14e21fdc28e95c315be2a9c57680cb019233a41758127006500ee48d800707f24e940118945035a00ec6668a69142a0f3c00782d08077008c9d28007121a005c97783f90e66237c013804111be33a41a48945126201441c68538802f0fe44a281ad129e005c82b8083199a29a412a40178c62145439980011092296c7d18efb178a333440286ad0d2e016c5ac4007800e008c00b8001077601f48018abf010e415c90d8539142a29a466693a51a8206b403a803b11be33a41a5806680772a0c55a8b3500ed005e00393a50076005c4af8ad70f6e4bbc0118a69199a251400089390096415c23688df19d21a141a4827b018e29c45138df30a1624c455a8ad31332138c1e880470e020e52025cccd1236057c37f4017800e020450a9057007614dc977802314d233343b493a5128a350449c801702fe184406495c319d2009c1a48043001e14e46fd844f0ed62cdc59a87390e6e17645218a510a9228245b889dd009e0bbc16240439a8206b40008685008628943b58ac3166e14e420f917e808740142ec866524b60eba00bc023127229a46668945035a2ad455b8b371bf614e400b800e8077008c0038a69199a4e940d68abf129e010c4af8207007611b2021d2ef000e020482b8a15009603bc66681ad129e177c0119003157e29a49d289451a82092c03a804305ce032400785391bf61dac59b8743150a267c9a8404b800e0204977894f20ae285401189451262030c021cccd004625140d682e702fe003c55b8c410a71001e0038239000200e67388e2c800f001c01c80418ca2017a01cc8df19d24bbc1a48abf007200a456b817b274900e655f8001000e0f440e5896f274a01d401c8697001a2a6c19884c9098e397ca4c4039929e008c4a280010c62237c67492ef0692192482b81ad0d8600e44fd89fd1e664f1c6818aa7101e20442868d270c0207dc00f40398002192446f8ce9004e0144011894520ae1b0c4a7863100020f440e592ef12de35040d68539089e076c01c91e709860e2419882b11226314c24340398e6e1ce41a48001080a358c4eb910f0b1a1d0c00f89a903fe2ba451e90f4800f4bbc46f80270002192482b8ce9274a008c01c80070052257c56b8a77007b251449880c3069227d40558a7111aa0ffc0028ab5147a0684227922124320db415e82f0800f24c446f8ce925de0d2401380010c92415c011894513ea02ac16380510a7223ec2278a41000e3544361816b001900e64a28931274a2afc31c894f007200a456b84808073030c000864920ae01d48898aa719b2379447d903f031614e2011c0390046000419e86f5011a28c43d886dd009500e601c804111be00f2020c0230002021c3d58a988073008c00080390f561e6c52f4039800228c49088a988047237c46e8023011a415c021806d00820004011896d023200e47948ce9007e257c02c83f8807300e41884059a74a253c03a879116d62b7c6948b81042e2d34977834913f90106011808d00860224047809100ca20cc000833d0f9225b44098d630a6e010417a806f1e522a949d28059126101be1dd8b79099206547bf867c80b333a4666824b004e0164977406580020cf43e4896d1026358c03784ff123238bc1878eea8083010c011808f01223ca40448ce9199a24c403280370082064a048c001067a1f244b688131ac6206c03792471a8e38448338e12811f01b4021802300023ca49d28ce9129e00fc49883f90f220d1a044c08900fd023611d800080ff01fc82b408b8002107c09740898086008c03680138002004c4af406d8046015e00a80008087015c01187b100020cf44b6804303ae14ac4098d6300da30645f6406d9c22419c580406599d22b5c9778ccd12620d2401b405981560d2451388d5018e26644ea8a3d0d1e1a443008cc903fe19c44b480bb01ed010e0008023067a1ec4025802700ae010c3d593a519d2415c03a803f15ae4bbc1a4806502320e5c29c844f00b10196000802300860cf43d8804b25de0d24666865f126200dc3d8906513a606542968b01155e114202bc00100460cf43d88b030096010c56b805680970eec5ae804b1c61015e013805725dd01663d889fb1a32340c10b875f03e2122a02bc0010f56)) (q (ReplayFast.packedGroup 6 0x140098cd70392397c4b78007001220a46b382150296209c4028ce906960f8c0419057274a40dc0fe82b3035a006c97783df04e2003c39c873707f2008c323883b1c4237342958c3704f203ec96f932502ea051cad04023a0ae113c9d28007056606b4000800b12de2514361801f0faa253c02a9081166e2b7c4998de510a20dc200fc00112de001c3288e210cc201c41a0906680370d2c0fe8d41077a24c475d8e63147228cc4a78d031dda37944bc89fd1c5241741fc80ff128a039476b903f017a17644c48a7b07660c747f485bd1139004e0048ce90696002c002808320ae00049d28007206e07f46a082b3035a25bc48c8b59080a10bc2c6836b147228cc51d8d0319b2293c6f28a6b12f227f44cc87330e6e0fe4009801b003e4bbc5b890ed1ed6085c05c877902ae07ec4a7401f81fe34d455e401b928a27d43188645129d004e9d2873307f216346748d41024e00ac27180750c8a179405b85b90ad6160c00992ef089e43b44f680b91ac9004e07f8e71128a1b0c81f866f0172046c7af809a800b00249d28ce9000e40dc15981ad0002002c4b7802912be2b5c4de8adf0026415c03f8649128a0014b06887b0a71004e0d68007206e257c4de8adf15f200a453b8d1f050e001c81b89bd15be09c4b0692ef00f214e2004c001002a4e9456b895f005233a400390370016000400f90570026002400d8027075a24c4127804d129e3a943cf80a31f3a0d7c410401f800e40dc005800116c61924977886707f1006e4af8029000e40dc000800b12de004c004801b0a72107c2a886731b2e072426e801f25de067c3c1845f24e9007e000841f12de365c0e484dd0ce6117401a8079018219540cd80e91f65006e0fe834b2c1a2b7c519903b1d76253c12789308017237c005400f90921ccc476400b91ba002c49c8ce9001e4bbc1a48007206e00049d2801b12b202343b281ad21fa257a00dc00b1272000400d80150061006e82b93a5001624e46748007206e003c977895f0036025419383f8801723746748ccd000e40dc00792ef1a8200049d2800b08da2564342801f01021d941fc894514d207d200fd3a519d2003c9778349000e40dc014895f15ae43f413881ad0f1a1e4c04683f9128a29a44358f9501d9002e9d28ce9199a001c81b800f25de350400090570016005401881ad056628544a28a69135e0404498801f00d2335c035805307f2088495f8f550eea115422b8aed0a3a260429a401f86921a141738159005e010c308400ba0ae4e94674800f25de0d240039037004e00a44af8ad7012a0fe400d800b0a72113c00f894514d23c84997819f1f2d007e13881fd0f1a1e7c4a788230a5624c43c38cc9042e28cc66c8b708037257c81b93a5069243f40d6400b801e4e944af8ad700523334005800108be006a005c3e325de33a40039037012a0fe40fe83490d0a045c359813b1be6289c4a784ed133228a453685ff0cca19a42b98823128a09ec005852102ba278453f401b8002107c0c183fd026e365a007c8df11ba0004007896d000e40dc00a8ce9274a00fc56b801f20ae04142348ed9128a35ec00d83f915be38a200fc00f0002333401186b3003e009429c803523b2046c49894150d0a00b2012c001002a00fc0039037069600cc342803713c9007e011800f00020054666896d128a007c29c80350236022c34283bd1bae24c45608ac2803f008c4a28ccd0d66003c000801512be0de41a58c752c1a39b455a8aa714da05b400f8685006e05fc42d8859014a375c092854c8047003c0008015007e001c81b80250a72008c0198019129e398c49880399ce2410a00cc7af0a56027c00c8e870dbe20f42284033869645641fc4025800225b420f845d006a022c09b813d077a365c0e78551098a0cec17a40238002003c4a2893914d2001c81b81fd002a257c01f834b2c1a03b456f850b1c520b2c3af875b07f2253c271878d03de012432d8564801f2374007401f999a24e47fc400f999a001c81b800105664e94007846d12b23b6446f8ce903fa00440148ad70eb62b7c57389990036251429994151261006e30384cd2c1a066c3c78538802300044ac846d199a001c81b8a8b0eca0a3c03d89310d0a14e41d6834b1ab1003e46f9057142a4e940039037035a33a44d78079050e003c4a2803114ee257c4de947b1a3d003e6749057274a33340039037035a003c7a1895e801f4e9450a8007135e01cc82b8607000200d408d841f19d233340d6800f07f224e4342806102b2375c5688a6f140a2cd4008400f879e01ca003c0010046001c4d3837713261924042400791ba237c00f80070002006c581800f00ae415c2318649262a4e9401f895f129e06641fc401f800e006c0078b6320ad006e46f8007001e007c5b080230002415c5348ad719d24bbc2318349127222a408c801a803f003c011800700020cf41dd9057000225b42bf84691f4e1332007c001000e25b40118945002a4e9456b800f25de007c58188df00ea33a41a48a271332444c49881cb02260e9a00fc01f07f24bbc0118945000e00046a0896d199a29a449c8025107e13dc08c88df126233a474e8414804b008c534801f07f2001c000801512be00fc0a888df0076046427d8396803f008c4a28007000200544af803f12361da44298fa30026253c53487c902a2025c46f81190075) (ReplayFast.packedGroup 5 0x6237c46e8ce9000e40dc9d281fd001624c40068009000a001c0008a311532264c5d280110a650036002800b126200240038001001a256432487ab249e269c1de8469099a06fc373400d800a002c49893a519d200240d68007206e297c1bb9057001a333450a803112be29dc4808a4a801b001452f800b12620ddc69a8000801700146748007206e4e940fe80090566398c720894f00520034041800b146100360028ce9000e40dc1d6800911a23334585846d00620dda005c0050106297c07f83768013237c0048005146202344c940098002001437a8009001600e41bb400b800a000437a84690e05002649893a7000a33a4003903703fa0eb40048ccd0002005437a88d11616398c236894f146200641bb4009800a33a400086f5000e40dc5b18a3106ee0084026894f1d4a065a002c8dd11be0004005896f000e002481b8ce9000a00341cd8027075a24c40e5800f1cbe0aea007c0011d8e34d400d896f01324e9400382b312322d6421686450faa005c2738c8111b24e12006c00500124e9467480070566004c00f92ef0016014429c834b0d2e003454d82e50106415c0039037035a003c1fc801d128a008c40282710e721cdc0128cd9005643b436582c2804b1cdc39c834b03fa2b7c519908920ee04e2011c697001a320454d805100022d64aba8296803f002c34b800d153600044b78e71003e0ef464c82ff0721007e000800b1ce2014429c834b0d2e003454d8007206e07f44b7893101563aec7318a331476253c6f289fd13aa1ccc1fc801d1902552c4a289f52666389405c854b1cad004e00580050026014429c40138012002c002808320ae4e946748007206e0acc0d691f70696004c7a88913056e007c01192ef001e0fe4016802f25de0d2c1f181fd0d86009439c873700562b7c5199089027100b63168f51000231444b7800713ea2af41ef8cd10e2a09e419684c88047002c7a8800118a2001c81b81fd12de006c55e805d00460cb4af6401f8016244c7a8834b000e020c82b91f7206e07f40d6801f1262006c977800f07f200b4017c94507ae21ccaba402da5de0f8c003903700161b0c01287390e6e00ac56f8aa72112048a015c44f1a92336449990ed10a2213c1614025a5de09c44438150803f02ac75d8d5702d5006e0008c5112de072c1de8e710985004e0048ce906960f8c00580050106415c00093a5000e40dc0fe82b3035a25bc0098e5f104e335c41481c91ace006c316883b1c42008c97783df001e007c1fc8dcd0a5630dc13c80fb25be05d428081470b11008e1de893113ea3aec07f8a3324fe0fe200dc0010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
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
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1594 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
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
  intro h41 h42 h60 h61 h62 h103 h122
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z2751 u113 113) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z866,Z3489,Z866,Z866⟩,⟨(R (R Z1479 u89 89) u125 125),(R Z4060 u60 60),(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R (R u42 (R Z2141 u41 41) 42) u58 58)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z2858 u103 103),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1001,Z3652,Z1001,Z1001⟩,⟨Z1583,Z4140,Z1583,Z1583⟩,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z561,Z3097,Z561,Z561⟩,⟨(R u71 Z1144 71),Z3808,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1741 u106 106),Z2449⟩,⟨⟨(R u7 Z697 7),Z3317,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1339,Z3964,Z1339,Z1339⟩,Z1883,(R (R Z2641 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2784,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z907,Z3522,Z907,Z907⟩,⟨Z1512,Z4077,Z1512,Z1512⟩,Z2214⟩,⟨⟨(R u42 Z425 42),Z2884,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨Z1037,Z3690,Z1037,Z1037⟩,⟨Z1611,(R Z4156 u62 62),Z1611,Z1611⟩,Z2371⟩,⟨⟨Z587,Z3228,Z587,Z587⟩,⟨Z1181,Z3839,Z1181,Z1181⟩,Z1769,Z2475⟩,⟨⟨(R u71 Z732 71),Z3352,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1378,Z4000,Z1378,Z1378⟩,(R u6 Z1925 6),Z2666⟩⟩,⟨⟨⟨Z162,Z2807,Z162,Z162⟩,⟨Z942,Z3574,Z942,Z942⟩,⟨Z1537,Z4095,Z1537,Z1537⟩,Z2241⟩,⟨⟨Z481,Z2905,Z481,Z481⟩,⟨(R u6 Z1069 6),Z3735,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1635,Z2393⟩,⟨⟨(R Z627 u69 69),(R (R Z3260 u123 123) u125 125),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1212,Z3888,Z1212,Z1212⟩,Z1824,(R u57 Z2505 57)⟩,⟨⟨Z772,Z3410,Z772,Z772⟩,⟨Z1409,Z4026,Z1409,Z1409⟩,(R u7 Z1968 7),Z2688⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2829,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z976,Z3614,Z976,Z976⟩,⟨Z1563,Z4112,Z1563,Z1563⟩,Z2276⟩,⟨⟨Z513,(R u122 (R u121 Z2981 121) 122),Z513,Z513⟩,⟨(R u70 Z1103 70),Z3776,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1687 u105 105) u113 113),Z2424⟩,⟨⟨(R u70 Z661 70),Z3298,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1274,(R Z3933 u60 60),Z1274,Z1274⟩,Z1847,(R Z2567 u58 58)⟩,⟨⟨(R u1 Z808 1),Z3449,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1427,Z4043,Z1427,Z1427⟩,Z2033,Z2710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2757,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,Z3500,Z882,Z882⟩,⟨Z1483,Z4064,Z1483,Z1483⟩,Z2175⟩,⟨⟨(R u1 Z373 1),Z2862,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1008,Z3658,Z1008,Z1008⟩,⟨Z1587,(R Z4144 u60 60),Z1587,Z1587⟩,Z2333⟩,⟨⟨Z569,(R u122 Z3196 122),Z569,Z569⟩,⟨(R u71 Z1152 71),Z3823,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1745 u106 106),Z2458⟩,⟨⟨(R u7 Z704 7),Z3321,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1348,Z3972,Z1348,Z1348⟩,(R (R Z1900 u69 69) u103 103),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2788,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z919,Z3540,Z919,Z919⟩,⟨Z1517,Z4082,Z1517,Z1517⟩,(R Z2221 u123 123)⟩,⟨⟨(R u42 Z434 42),Z2889,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨Z1045,Z3708,Z1045,Z1045⟩,⟨Z1615,(R Z4160 u62 62),Z1615,Z1615⟩,(R Z2380 u106 106)⟩,⟨⟨(R Z601 u5 5),(R Z3232 u61 61),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1189,Z3861,Z1189,Z1189⟩,Z1775,Z2483⟩,⟨⟨Z746,Z3373,Z746,Z746⟩,⟨Z1386,(R Z4011 u62 62),Z1386,Z1386⟩,(R u70 Z1940 70),Z2676⟩⟩,⟨⟨⟨Z188,Z2811,Z188,Z188⟩,⟨Z950,Z3579,Z950,Z950⟩,⟨Z1541,(R Z4099 u60 60),Z1541,Z1541⟩,Z2257⟩,⟨⟨Z490,Z2909,Z490,Z490⟩,⟨(R u6 Z1076 6),Z3743,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1639,Z2398⟩,⟨⟨(R Z632 u69 69),Z3272,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R u57 Z1220 57),Z3908,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1830,Z2544⟩,⟨⟨Z781,Z3425,Z781,Z781⟩,⟨Z1414,(R Z4030 u62 62),Z1414,Z1414⟩,(R u7 Z1976 7),Z2692⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2836,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z982,Z3619,Z982,Z982⟩,⟨Z1567,Z4126,Z1567,Z1567⟩,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z522,(R u57 Z3012 57),Z522,Z522⟩,⟨(R u7 Z1116 7),Z3783,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u42 Z1698 42),(R Z2432 u103 103)⟩,⟨⟨(R u70 Z670 70),Z3303,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1283,Z3939,Z1283,Z1283⟩,Z1851,Z2594⟩,⟨⟨(R u65 Z821 65),Z3456,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1439,Z4047,Z1439,Z1439⟩,Z2051,(R Z2722 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2766,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z895,Z3509,Z895,Z895⟩,⟨Z1492,Z4069,Z1492,Z1492⟩,(R Z2191 u41 41)⟩,⟨⟨(R u1 Z385 1),Z2869,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1019,Z3665,Z1019,Z1019⟩,⟨Z1593,Z4148,Z1593,Z1593⟩,(R u42 Z2342 42)⟩,⟨⟨Z575,Z3200,Z575,Z575⟩,⟨Z1158,Z3827,Z1158,Z1158⟩,Z1751,Z2463⟩,⟨⟨(R u71 Z717 71),Z3328,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z3976 u62 62),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u6 Z1912 6),Z2650⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2793,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z926,Z3550,Z926,Z926⟩,⟨Z1525,Z4086,Z1525,Z1525⟩,(R u42 Z2225 42)⟩,⟨⟨Z448,Z2893,Z448,Z448⟩,⟨(R Z1054 u69 69),Z3715,(R Z1054 u69 69),(R Z1054 u69 69)⟩,⟨Z1622,Z4164,Z1622,Z1622⟩,Z2384⟩,⟨⟨Z609,Z3236,Z609,Z609⟩,⟨Z1194,Z3880,Z1194,Z1194⟩,(R Z1795 u103 103),Z2487⟩,⟨⟨Z755,Z3380,Z755,Z755⟩,⟨(R Z1400 u60 60),Z4017,(R Z1400 u60 60),(R Z1400 u60 60)⟩,(R u70 Z1947 70),Z2680⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2815,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z963,Z3591,Z963,Z963⟩,⟨Z1549,Z4104,Z1549,Z1549⟩,Z2267⟩,⟨⟨Z500,(R u57 Z2922 57),Z500,Z500⟩,⟨(R u70 Z1089 70),Z3758,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1650 1),Z2409⟩,⟨⟨(R u6 Z641 6),(R (R Z3290 u60 60) u62 62),(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u57 Z1229 57),Z3914,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1834,Z2553⟩,⟨⟨Z789,Z3434,Z789,Z789⟩,⟨Z1418,Z4034,Z1418,Z1418⟩,Z2011,Z2696⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2843,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z988,Z3625,Z988,Z988⟩,⟨Z1572,(R Z4130 u62 62),Z1572,Z1572⟩,Z2304⟩,⟨⟨Z528,(R u122 Z3089 122),Z528,Z528⟩,⟨(R u7 Z1124 7),Z3789,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1705,Z2436⟩,⟨⟨(R u70 Z677 70),Z3307,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1294 u58 58),Z3948,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1864,Z2617⟩,⟨⟨Z845,Z3470,Z845,Z845⟩,⟨(R Z1453 u61 61),Z4051,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R Z2061 u103 103),(R Z2726 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2780,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z900,Z3515,Z900,Z900⟩,⟨Z1508,Z4073,Z1508,Z1508⟩,Z2195⟩,⟨⟨(R u65 Z405 65),Z2880,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1028 u5 5),Z3674,(R Z1028 u5 5),(R Z1028 u5 5)⟩,⟨Z1604,Z4152,Z1604,Z1604⟩,Z2359⟩,⟨⟨Z579,(R Z3208 u125 125),Z579,Z579⟩,⟨Z1172,Z3831,Z1172,Z1172⟩,Z1758,Z2469⟩,⟨⟨(R u71 Z726 71),Z3337,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R (R Z1374 u89 89) u123 123),Z3986,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u6 Z1920 6),Z2657⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2802,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z933,Z3568,Z933,Z933⟩,⟨Z1533,Z4090,Z1533,Z1533⟩,Z2232⟩,⟨⟨Z474,Z2897,Z474,Z474⟩,⟨(R u6 Z1060 6),Z3721,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1627,Z2388⟩,⟨⟨Z618,Z3247,Z618,Z618⟩,⟨Z1202,Z3884,Z1202,Z1202⟩,Z1800,(R u57 Z2497 57)⟩,⟨⟨Z763,Z3386,Z763,Z763⟩,⟨Z1405,Z4022,Z1405,Z1405⟩,Z1952,Z2684⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2820,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z972,Z3602,Z972,Z972⟩,⟨Z1555,Z4108,Z1555,Z1555⟩,(R Z2271 u106 106)⟩,⟨⟨Z506,(R u122 (R u121 Z2974 121) 122),Z506,Z506⟩,⟨(R u70 Z1097 70),Z3762,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1661 u41 41),Z2415⟩,⟨⟨(R u6 Z650 6),Z3294,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u57 Z1235 57),Z3925,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1841,(R Z2562 u58 58)⟩,⟨⟨(R u1 Z798 1),Z3441,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1422,Z4039,Z1422,Z1422⟩,Z2022,Z2703⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z2853 u103 103),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z996,Z3642,Z996,Z996⟩,⟨Z1578,Z4135,Z1578,Z1578⟩,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z553,(R u122 Z3093 122),Z553,Z553⟩,⟨(R u7 Z1130 7),Z3801,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1720,Z2441⟩,⟨⟨(R u7 Z688 7),Z3311,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1322,Z3954,Z1322,Z1322⟩,(R Z1875 u5 5),Z2626⟩,⟨⟨Z856,Z3481,Z856,Z856⟩,⟨Z1468,Z4056,Z1468,Z1468⟩,(R u42 Z2132 42),Z2742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z2752 u113 113) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z868,Z3491,Z868,Z868⟩,⟨(R (R Z1480 u89 89) u125 125),(R Z4061 u62 62),(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R (R u42 (R Z2142 u41 41) 42) u58 58)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2859,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1002,Z3653,Z1002,Z1002⟩,⟨Z1584,Z4141,Z1584,Z1584⟩,Z2329⟩,⟨⟨Z562,Z3098,Z562,Z562⟩,⟨(R u71 Z1146 71),Z3809,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1742,Z2450⟩,⟨⟨(R u7 Z700 7),Z3318,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1344,Z3965,Z1344,Z1344⟩,Z1884,(R (R Z2642 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2785,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z911,Z3524,Z911,Z911⟩,⟨Z1513,Z4078,Z1513,Z1513⟩,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u42 Z428 42),Z2885,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨Z1039,Z3691,Z1039,Z1039⟩,⟨Z1612,Z4157,Z1612,Z1612⟩,(R Z2376 u106 106)⟩,⟨⟨Z590,Z3229,Z590,Z590⟩,⟨Z1184,Z3840,Z1184,Z1184⟩,Z1770,Z2476⟩,⟨⟨Z735,Z3353,Z735,Z735⟩,⟨Z1380,Z4001,Z1380,Z1380⟩,Z1926,(R Z2672 u60 60)⟩⟩,⟨⟨⟨Z163,Z2808,Z163,Z163⟩,⟨Z945,Z3575,Z945,Z945⟩,⟨Z1538,Z4096,Z1538,Z1538⟩,Z2254⟩,⟨⟨Z484,Z2906,Z484,Z484⟩,⟨(R u6 Z1071 6),Z3737,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1636,Z2394⟩,⟨⟨(R Z628 u69 69),(R Z3261 u125 125),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1213,Z3904,Z1213,Z1213⟩,Z1825,(R u57 Z2506 57)⟩,⟨⟨Z775,Z3415,Z775,Z775⟩,⟨Z1410,Z4027,Z1410,Z1410⟩,(R u7 Z1971 7),Z2689⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2832,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z977,Z3615,Z977,Z977⟩,⟨Z1564,Z4123,Z1564,Z1564⟩,Z2278⟩,⟨⟨Z516,(R u122 (R Z2998 u106 106) 122),Z516,Z516⟩,⟨Z1105,Z3778,Z1105,Z1105⟩,Z1693,Z2427⟩,⟨⟨(R u70 Z664 70),Z3299,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1275,(R Z3934 u60 60),Z1275,Z1275⟩,Z1848,(R u122 Z2581 122)⟩,⟨⟨(R u1 Z809 1),Z3451,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1428,Z4044,Z1428,Z1428⟩,Z2034,Z2713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2759,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z884,Z3501,Z884,Z884⟩,⟨Z1484,Z4065,Z1484,Z1484⟩,Z2177⟩,⟨⟨(R u1 Z376 1),Z2863,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1009,Z3660,Z1009,Z1009⟩,⟨Z1589,(R Z4145 u62 62),Z1589,Z1589⟩,(R u42 Z2334 42)⟩,⟨⟨Z570,(R u122 Z3197 122),Z570,Z570⟩,⟨(R u71 Z1153 71),Z3824,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1746,Z2459⟩,⟨⟨(R u7 Z706 7),Z3323,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1353,(R Z3973 u60 60),Z1353,Z1353⟩,(R (R Z1901 u69 69) u103 103),(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2790,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z921,Z3545,Z921,Z921⟩,⟨Z1520,Z4083,Z1520,Z1520⟩,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u42 Z437 42),Z2890,(R u42 Z437 42),(R u42 Z437 42)⟩,⟨Z1048,Z3710,Z1048,Z1048⟩,⟨Z1616,Z4161,Z1616,Z1616⟩,(R Z2381 u106 106)⟩,⟨⟨(R Z602 u5 5),(R Z3233 u61 61),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1190,Z3866,Z1190,Z1190⟩,Z1780,Z2484⟩,⟨⟨Z749,Z3375,Z749,Z749⟩,⟨Z1387,(R Z4012 u62 62),Z1387,Z1387⟩,(R u70 Z1941 70),Z2677⟩⟩,⟨⟨⟨Z189,Z2812,Z189,Z189⟩,⟨Z951,Z3585,Z951,Z951⟩,⟨Z1543,(R Z4100 u62 62),Z1543,Z1543⟩,Z2258⟩,⟨⟨Z493,Z2910,Z493,Z493⟩,⟨(R u6 Z1077 6),Z3749,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1640,Z2399⟩,⟨⟨Z633,Z3273,Z633,Z633⟩,⟨(R u57 Z1223 57),Z3909,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1831,Z2545⟩,⟨⟨Z784,Z3427,Z784,Z784⟩,⟨Z1415,Z4031,Z1415,Z1415⟩,(R u7 Z1977 7),Z2693⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2837,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z983,Z3620,Z983,Z983⟩,⟨Z1569,Z4127,Z1569,Z1569⟩,(R Z2300 u61 61)⟩,⟨⟨Z525,(R u57 Z3013 57),Z525,Z525⟩,⟨(R u7 Z1118 7),Z3784,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1699,(R Z2433 u103 103)⟩,⟨⟨(R u70 Z673 70),Z3304,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1291 u58 58),Z3944,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1852,Z2600⟩,⟨⟨(R u65 Z824 65),Z3458,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R Z1450 u61 61),Z4048,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2054,Z2723⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2777 u62 62),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z896,Z3510,Z896,Z896⟩,⟨Z1493,Z4070,Z1493,Z1493⟩,(R Z2192 u41 41)⟩,⟨⟨(R Z391 u41 41),Z2875,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨Z1022,Z3666,Z1022,Z1022⟩,⟨Z1594,Z4149,Z1594,Z1594⟩,(R Z2353 u62 62)⟩,⟨⟨Z576,(R u122 Z3201 122),Z576,Z576⟩,⟨Z1163,Z3828,Z1163,Z1163⟩,Z1752,Z2464⟩,⟨⟨(R u71 Z720 71),Z3331,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R (R Z1371 u89 89) u123 123),Z3980,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u6 Z1914 6),Z2651⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2794,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z928,Z3563,Z928,Z928⟩,⟨Z1526,(R Z4087 u60 60),Z1526,Z1526⟩,(R u42 Z2227 42)⟩,⟨⟨Z459,Z2894,Z459,Z459⟩,⟨(R Z1055 u69 69),Z3716,(R Z1055 u69 69),(R Z1055 u69 69)⟩,⟨Z1623,(R (R Z4165 u60 60) u62 62),Z1623,Z1623⟩,Z2385⟩,⟨⟨Z610,(R Z3237 u61 61),Z610,Z610⟩,⟨Z1196,Z3881,Z1196,Z1196⟩,(R Z1797 u103 103),(R u57 Z2490 57)⟩,⟨⟨Z758,Z3382,Z758,Z758⟩,⟨Z1402,Z4018,Z1402,Z1402⟩,(R u70 Z1949 70),Z2681⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2817,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z964,Z3593,Z964,Z964⟩,⟨Z1550,Z4105,Z1550,Z1550⟩,Z2268⟩,⟨⟨Z501,(R u57 Z2927 57),Z501,Z501⟩,⟨(R u70 Z1091 70),Z3759,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1653 1),Z2411⟩,⟨⟨(R u6 Z644 6),Z3291,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u57 Z1231 57),Z3916,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1835,Z2554⟩,⟨⟨Z790,Z3436,Z790,Z790⟩,⟨Z1419,Z4035,Z1419,Z1419⟩,Z2016,Z2697⟩⟩,⟨⟨⟨(R (R u71 (R Z314 u69 69) 71) u103 103),Z2845,(R (R u71 (R Z314 u69 69) 71) u103 103),(R (R u71 (R Z314 u69 69) 71) u103 103)⟩,⟨Z992,Z3629,Z992,Z992⟩,⟨Z1573,Z4131,Z1573,Z1573⟩,Z2306⟩,⟨⟨Z530,(R u122 Z3090 122),Z530,Z530⟩,⟨(R u7 Z1126 7),Z3791,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u42 Z1707 42),Z2437⟩,⟨⟨(R u70 Z679 70),Z3308,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1295 u58 58),Z3949,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1866,Z2618⟩,⟨⟨Z847,Z3471,Z847,Z847⟩,⟨(R Z1454 u61 61),Z4053,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R Z2062 u103 103),Z2729⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2781,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z902,Z3517,Z902,Z902⟩,⟨Z1509,(R Z4074 u60 60),Z1509,Z1509⟩,(R Z2196 u41 41)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z2881,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1032,Z3677,Z1032,Z1032⟩,⟨Z1608,Z4153,Z1608,Z1608⟩,Z2363⟩,⟨⟨Z580,Z3211,Z580,Z580⟩,⟨Z1174,Z3833,Z1174,Z1174⟩,Z1760,Z2470⟩,⟨⟨(R u71 Z727 71),Z3339,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1375,Z3987,Z1375,Z1375⟩,(R u6 Z1921 6),Z2659⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2804,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z935,Z3569,Z935,Z935⟩,⟨Z1534,Z4092,Z1534,Z1534⟩,(R u42 Z2234 42)⟩,⟨⟨Z477,Z2901,Z477,Z477⟩,⟨(R u6 Z1063 6),Z3722,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1629,Z2389⟩,⟨⟨Z619,Z3257,Z619,Z619⟩,⟨Z1204,Z3885,Z1204,Z1204⟩,Z1802,(R u57 Z2499 57)⟩,⟨⟨Z766,Z3388,Z766,Z766⟩,⟨Z1406,Z4023,Z1406,Z1406⟩,(R u7 Z1962 7),Z2685⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2821,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z973,Z3610,Z973,Z973⟩,⟨Z1560,Z4109,Z1560,Z1560⟩,(R Z2272 u106 106)⟩,⟨⟨Z507,(R u122 (R u121 Z2976 121) 122),Z507,Z507⟩,⟨(R u70 Z1099 70),Z3763,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1670 65),Z2418⟩,⟨⟨(R u6 Z651 6),Z3295,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1269,Z3926,Z1269,Z1269⟩,Z1842,(R Z2563 u58 58)⟩,⟨⟨(R u1 Z800 1),Z3443,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1423,Z4040,Z1423,Z1423⟩,Z2023,Z2704⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z2855 u103 103),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z998,Z3644,Z998,Z998⟩,⟨Z1579,(R Z4137 u60 60),Z1579,Z1579⟩,(R Z2324 u105 105)⟩,⟨⟨Z556,(R u122 Z3094 122),Z556,Z556⟩,⟨Z1132,Z3803,Z1132,Z1132⟩,Z1722,Z2442⟩,⟨⟨(R u7 Z691 7),Z3314,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1325,Z3956,Z1325,Z1325⟩,(R Z1876 u5 5),Z2627⟩,⟨⟨Z858,Z3483,Z858,Z858⟩,⟨(R (R Z1476 u89 89) u125 125),Z4057,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R u42 Z2135 42),(R (R Z2747 u113 113) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2753,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z872,Z3496,Z872,Z872⟩,⟨Z1481,Z4062,Z1481,Z1481⟩,(R (R u42 Z2143 42) u58 58)⟩,⟨⟨Z368,Z2860,Z368,Z368⟩,⟨Z1003,Z3654,Z1003,Z1003⟩,⟨Z1585,Z4142,Z1585,Z1585⟩,(R u42 Z2330 42)⟩,⟨⟨Z563,(R Z3103 u123 123),Z563,Z563⟩,⟨(R u71 Z1148 71),Z3816,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1743 u106 106),Z2456⟩,⟨⟨(R u7 Z701 7),Z3319,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1345,Z3966,Z1345,Z1345⟩,Z1886,(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2786,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z913,Z3527,Z913,Z913⟩,⟨Z1514,Z4080,Z1514,Z1514⟩,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u42 Z431 42),Z2886,(R u42 Z431 42),(R u42 Z431 42)⟩,⟨Z1041,Z3696,Z1041,Z1041⟩,⟨Z1613,Z4158,Z1613,Z1613⟩,(R Z2377 u106 106)⟩,⟨⟨Z596,Z3230,Z596,Z596⟩,⟨Z1186,Z3841,Z1186,Z1186⟩,Z1772,Z2479⟩,⟨⟨Z739,Z3357,Z739,Z739⟩,⟨Z1381,(R Z4009 u60 60),Z1381,Z1381⟩,(R u70 Z1935 70),Z2674⟩⟩,⟨⟨⟨Z164,Z2809,Z164,Z164⟩,⟨Z947,Z3577,Z947,Z947⟩,⟨Z1539,Z4097,Z1539,Z1539⟩,Z2255⟩,⟨⟨Z486,Z2907,Z486,Z486⟩,⟨(R u6 Z1073 6),Z3739,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1637,Z2395⟩,⟨⟨(R Z630 u69 69),(R (R Z3263 u123 123) u125 125),(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1214,Z3906,Z1214,Z1214⟩,Z1828,Z2511⟩,⟨⟨Z777,Z3422,Z777,Z777⟩,⟨Z1411,Z4028,Z1411,Z1411⟩,(R u7 Z1973 7),Z2690⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2833,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z978,Z3616,Z978,Z978⟩,⟨Z1565,Z4124,Z1565,Z1565⟩,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z519,(R u57 Z3010 57),Z519,Z519⟩,⟨Z1110,Z3780,Z1110,Z1110⟩,(R u42 Z1695 42),(R Z2429 u103 103)⟩,⟨⟨(R u70 Z667 70),Z3300,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1277,(R Z3935 u62 62),Z1277,Z1277⟩,Z1849,Z2583⟩,⟨⟨(R u1 Z811 1),Z3452,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1430,(R Z4045 u60 60),Z1430,Z1430⟩,Z2048,Z2716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2760,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z892,Z3505,Z892,Z892⟩,⟨Z1486,Z4067,Z1486,Z1486⟩,Z2188⟩,⟨⟨(R u1 Z379 1),Z2866,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1013,Z3661,Z1013,Z1013⟩,⟨Z1591,Z4146,Z1591,Z1591⟩,(R u42 Z2336 42)⟩,⟨⟨Z572,Z3198,Z572,Z572⟩,⟨(R u71 Z1155 71),Z3825,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1748,Z2460⟩,⟨⟨Z709,Z3325,Z709,Z709⟩,⟨Z1354,(R Z3974 u60 60),Z1354,Z1354⟩,Z1905,Z2647⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2791,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z924,Z3546,Z924,Z924⟩,⟨Z1522,Z4084,Z1522,Z1522⟩,Z2223⟩,⟨⟨(R u42 Z440 42),Z2891,(R u42 Z440 42),(R u42 Z440 42)⟩,⟨(R Z1051 u69 69),Z3712,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1619,(R Z4162 u60 60),Z1619,Z1619⟩,Z2382⟩,⟨⟨(R Z604 u5 5),(R Z3234 u61 61),(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1191,Z3868,Z1191,Z1191⟩,Z1786,Z2485⟩,⟨⟨Z751,Z3376,Z751,Z751⟩,⟨Z1389,Z4015,Z1389,Z1389⟩,(R u70 Z1944 70),Z2678⟩⟩,⟨⟨⟨Z190,Z2813,Z190,Z190⟩,⟨Z952,Z3586,Z952,Z952⟩,⟨Z1544,Z4101,Z1544,Z1544⟩,Z2259⟩,⟨⟨Z495,Z2911,Z495,Z495⟩,⟨Z1079,Z3756,Z1079,Z1079⟩,(R u1 Z1644 1),Z2401⟩,⟨⟨(R u6 Z635 6),Z3274,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u57 Z1225 57),Z3910,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1832,Z2547⟩,⟨⟨Z786,Z3432,Z786,Z786⟩,⟨Z1416,Z4032,Z1416,Z1416⟩,(R u7 Z1978 7),Z2694⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2839,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z984,Z3621,Z984,Z984⟩,⟨Z1570,Z4128,Z1570,Z1570⟩,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨Z526,(R u57 Z3014 57),Z526,Z526⟩,⟨(R u7 Z1120 7),Z3786,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u42 Z1701 42),(R Z2434 u103 103)⟩,⟨⟨(R u70 Z674 70),Z3305,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1292 u58 58),Z3946,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1857,Z2615⟩,⟨⟨(R u65 Z830 65),Z3467,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R Z1451 u61 61),Z4049,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R Z2059 u103 103),(R Z2724 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2778 u62 62),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,Z3512,Z897,Z897⟩,⟨(R Z1505 u62 62),Z4071,(R Z1505 u62 62),(R Z1505 u62 62)⟩,(R Z2193 u41 41)⟩,⟨⟨(R u65 Z396 65),Z2876,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1025 u5 5),Z3668,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1595,(R Z4150 u60 60),Z1595,Z1595⟩,Z2357⟩,⟨⟨Z577,(R u122 Z3202 122),Z577,Z577⟩,⟨Z1168,Z3829,Z1168,Z1168⟩,Z1754,Z2465⟩,⟨⟨(R u71 Z721 71),Z3333,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R (R Z1372 u89 89) u123 123),Z3983,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u6 Z1915 6),Z2653⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2800,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z929,Z3564,Z929,Z929⟩,⟨Z1528,(R Z4088 u62 62),Z1528,Z1528⟩,Z2228⟩,⟨⟨(R Z472 u106 106),Z2895,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R Z1056 u69 69),Z3718,(R Z1056 u69 69),(R Z1056 u69 69)⟩,⟨Z1624,(R Z4166 u60 60),Z1624,Z1624⟩,Z2386⟩,⟨⟨Z613,Z3245,Z613,Z613⟩,⟨Z1198,Z3882,Z1198,Z1198⟩,(R Z1798 u103 103),(R u57 Z2493 57)⟩,⟨⟨Z760,Z3384,Z760,Z760⟩,⟨Z1403,Z4019,Z1403,Z1403⟩,(R u70 Z1950 70),Z2682⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2818,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z965,Z3596,Z965,Z965⟩,⟨Z1552,Z4106,Z1552,Z1552⟩,Z2269⟩,⟨⟨Z503,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u61 61),Z503,Z503⟩,⟨(R u70 Z1093 70),Z3760,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1656 1),Z2412⟩,⟨⟨(R u6 Z647 6),Z3292,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u57 Z1232 57),Z3920,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1837,Z2557⟩,⟨⟨Z792,Z3437,Z792,Z792⟩,⟨Z1420,Z4036,Z1420,Z1420⟩,Z2017,Z2699⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z2847,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z994,Z3632,Z994,Z994⟩,⟨Z1575,Z4132,Z1575,Z1575⟩,Z2311⟩,⟨⟨Z550,(R u122 Z3091 122),Z550,Z550⟩,⟨(R u7 Z1127 7),Z3792,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u42 Z1710 42),Z2438⟩,⟨⟨Z682,Z3309,Z682,Z682⟩,⟨Z1309,Z3950,Z1309,Z1309⟩,Z1869,Z2619⟩,⟨⟨Z849,Z3472,Z849,Z849⟩,⟨Z1457,Z4054,Z1457,Z1457⟩,(R u42 Z2128 42),Z2730⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2782,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z903,Z3519,Z903,Z903⟩,⟨Z1510,(R Z4075 u62 62),Z1510,Z1510⟩,Z2201⟩,⟨⟨Z421,Z2882,Z421,Z421⟩,⟨Z1034,Z3688,Z1034,Z1034⟩,⟨Z1609,Z4154,Z1609,Z1609⟩,Z2365⟩,⟨⟨Z584,Z3216,Z584,Z584⟩,⟨Z1176,Z3835,Z1176,Z1176⟩,Z1763,Z2472⟩,⟨⟨(R u71 Z729 71),Z3341,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1376,Z3991,Z1376,Z1376⟩,(R u6 Z1923 6),Z2660⟩⟩,⟨⟨⟨Z141,Z2805,Z141,Z141⟩,⟨Z937,Z3570,Z937,Z937⟩,⟨Z1535,Z4093,Z1535,Z1535⟩,(R u42 Z2236 42)⟩,⟨⟨Z478,Z2902,Z478,Z478⟩,⟨(R u6 Z1065 6),Z3724,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1633,Z2390⟩,⟨⟨Z622,(R (R Z3258 u123 123) u125 125),Z622,Z622⟩,⟨Z1207,Z3886,Z1207,Z1207⟩,Z1820,(R u57 Z2502 57)⟩,⟨⟨Z769,Z3390,Z769,Z769⟩,⟨Z1407,Z4024,Z1407,Z1407⟩,(R u7 Z1965 7),Z2686⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2823,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z974,Z3611,Z974,Z974⟩,⟨Z1561,(R Z4110 u60 60),Z1561,Z1561⟩,(R Z2273 u106 106)⟩,⟨⟨Z510,(R u122 (R u121 Z2977 121) 122),Z510,Z510⟩,⟨(R u70 Z1100 70),Z3767,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1673 65),Z2420⟩,⟨⟨(R u6 Z653 6),Z3296,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1271,Z3930,Z1271,Z1271⟩,Z1844,(R Z2565 u58 58)⟩,⟨⟨(R u1 Z804 1),Z3445,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1424,Z4041,Z1424,Z1424⟩,Z2025,Z2706⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z2856 u103 103),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z999,Z3645,Z999,Z999⟩,⟨Z1581,(R Z4138 u62 62),Z1581,Z1581⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z559,Z3095,Z559,Z559⟩,⟨(R u71 Z1139 71),Z3805,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1725,Z2443⟩,⟨⟨(R u7 Z694 7),Z3315,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1328,Z3960,Z1328,Z1328⟩,(R Z1877 u5 5),Z2630⟩,⟨⟨Z860,Z3486,Z860,Z860⟩,⟨(R (R Z1477 u89 89) u125 125),Z4058,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R (R u42 (R Z2138 u41 41) 42) u58 58),(R (R Z2748 u113 113) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2754,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z875,Z3498,Z875,Z875⟩,⟨Z1482,Z4063,Z1482,Z1482⟩,Z2170⟩,⟨⟨(R u1 Z370 1),Z2861,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1004,Z3656,Z1004,Z1004⟩,⟨Z1586,Z4143,Z1586,Z1586⟩,Z2331⟩,⟨⟨Z567,(R u122 Z3195 122),Z567,Z567⟩,⟨(R u71 Z1150 71),Z3817,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1744 u106 106),Z2457⟩,⟨⟨(R u7 Z703 7),Z3320,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1346,Z3970,Z1346,Z1346⟩,Z1895,(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2787,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z916,Z3531,Z916,Z916⟩,⟨Z1516,Z4081,Z1516,Z1516⟩,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z433,Z2888,Z433,Z433⟩,⟨Z1043,Z3707,Z1043,Z1043⟩,⟨Z1614,(R Z4159 u60 60),Z1614,Z1614⟩,(R Z2378 u106 106)⟩,⟨⟨Z599,Z3231,Z599,Z599⟩,⟨Z1187,Z3854,Z1187,Z1187⟩,Z1774,Z2482⟩,⟨⟨Z745,Z3372,Z745,Z745⟩,⟨Z1383,(R Z4010 u60 60),Z1383,Z1383⟩,(R u70 Z1938 70),Z2675⟩⟩,⟨⟨⟨Z187,Z2810,Z187,Z187⟩,⟨Z949,Z3578,Z949,Z949⟩,⟨Z1540,Z4098,Z1540,Z1540⟩,Z2256⟩,⟨⟨Z487,Z2908,Z487,Z487⟩,⟨(R u6 Z1074 6),Z3741,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1638,Z2396⟩,⟨⟨(R Z631 u69 69),Z3264,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1215,Z3907,Z1215,Z1215⟩,Z1829,Z2541⟩,⟨⟨Z778,Z3424,Z778,Z778⟩,⟨Z1413,(R Z4029 u60 60),Z1413,Z1413⟩,(R u7 Z1974 7),Z2691⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2834,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z981,Z3617,Z981,Z981⟩,⟨Z1566,Z4125,Z1566,Z1566⟩,(R Z2298 u41 41)⟩,⟨⟨Z521,(R u57 Z3011 57),Z521,Z521⟩,⟨(R u7 Z1113 7),Z3782,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1696,(R Z2430 u103 103)⟩,⟨⟨(R u70 Z668 70),Z3301,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1281,(R Z3936 u62 62),Z1281,Z1281⟩,Z1850,(R Z2590 u113 113)⟩,⟨⟨Z814,Z3454,Z814,Z814⟩,⟨Z1431,(R Z4046 u62 62),Z1431,Z1431⟩,Z2049,(R Z2721 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2765,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z894,Z3508,Z894,Z894⟩,⟨Z1487,Z4068,Z1487,Z1487⟩,Z2189⟩,⟨⟨(R u1 Z382 1),Z2868,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1017,Z3663,Z1017,Z1017⟩,⟨Z1592,Z4147,Z1592,Z1592⟩,(R u42 Z2340 42)⟩,⟨⟨Z574,Z3199,Z574,Z574⟩,⟨(R u71 Z1156 71),Z3826,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1749,Z2461⟩,⟨⟨(R u71 Z714 71),Z3327,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1356,(R Z3975 u62 62),Z1356,Z1356⟩,(R u6 Z1909 6),Z2648⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2792,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z925,Z3547,Z925,Z925⟩,⟨Z1523,Z4085,Z1523,Z1523⟩,(R u42 Z2224 42)⟩,⟨⟨Z442,Z2892,Z442,Z442⟩,⟨(R Z1053 u69 69),Z3713,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨Z1620,(R Z4163 u62 62),Z1620,Z1620⟩,Z2383⟩,⟨⟨(R Z606 u5 5),(R Z3235 u61 61),(R Z606 u5 5),(R Z606 u5 5)⟩,⟨Z1193,Z3875,Z1193,Z1193⟩,(R Z1794 u103 103),Z2486⟩,⟨⟨Z752,Z3378,Z752,Z752⟩,⟨Z1392,Z4016,Z1392,Z1392⟩,(R u70 Z1946 70),Z2679⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2814,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z957,Z3589,Z957,Z957⟩,⟨Z1547,Z4103,Z1547,Z1547⟩,Z2266⟩,⟨⟨Z496,(R u57 Z2920 57),Z496,Z496⟩,⟨(R u70 Z1086 70),Z3757,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1647 1),Z2404⟩,⟨⟨(R u6 Z638 6),Z3284,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u57 Z1226 57),Z3911,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1833,Z2548⟩,⟨⟨Z787,Z3433,Z787,Z787⟩,⟨Z1417,Z4033,Z1417,Z1417⟩,Z1979,Z2695⟩⟩,⟨⟨⟨(R u71 Z309 71),Z2841,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z986,Z3623,Z986,Z986⟩,⟨Z1571,(R Z4129 u60 60),Z1571,Z1571⟩,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z527,(R u57 Z3015 57),Z527,Z527⟩,⟨(R u7 Z1122 7),Z3787,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u42 Z1704 42),Z2435⟩,⟨⟨(R u70 Z676 70),Z3306,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1293 u58 58),Z3947,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1860,Z2616⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3469,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨(R Z1452 u61 61),Z4050,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R Z2060 u103 103),(R Z2725 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2779 u62 62),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,Z3514,Z898,Z898⟩,⟨(R Z1506 u62 62),Z4072,(R Z1506 u62 62),(R Z1506 u62 62)⟩,(R Z2194 u41 41)⟩,⟨⟨(R u65 Z399 65),Z2878,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1027 u5 5),Z3670,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨Z1597,(R Z4151 u62 62),Z1597,Z1597⟩,Z2358⟩,⟨⟨Z578,(R u122 Z3203 122),Z578,Z578⟩,⟨Z1170,Z3830,Z1170,Z1170⟩,Z1757,Z2466⟩,⟨⟨(R u71 Z723 71),Z3335,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1373 u123 123),Z3984,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u6 Z1918 6),Z2654⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2801,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z931,Z3566,Z931,Z931⟩,⟨Z1532,Z4089,Z1532,Z1532⟩,Z2230⟩,⟨⟨(R Z473 u106 106),Z2896,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨Z1057,Z3719,Z1057,Z1057⟩,⟨Z1625,(R Z4167 u62 62),Z1625,Z1625⟩,Z2387⟩,⟨⟨Z616,Z3246,Z616,Z616⟩,⟨Z1200,Z3883,Z1200,Z1200⟩,Z1799,(R u57 Z2496 57)⟩,⟨⟨Z761,Z3385,Z761,Z761⟩,⟨Z1404,Z4020,Z1404,Z1404⟩,(R u70 Z1951 70),Z2683⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2819,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z966,Z3598,Z966,Z966⟩,⟨Z1553,Z4107,Z1553,Z1553⟩,(R Z2270 u106 106)⟩,⟨⟨Z504,(R u122 (R u121 Z2973 121) 122),Z504,Z504⟩,⟨(R u70 Z1095 70),Z3761,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1659 1),Z2414⟩,⟨⟨(R u6 Z648 6),Z3293,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u57 Z1234 57),Z3924,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1839,Z2560⟩,⟨⟨(R u1 Z795 1),Z3439,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1421,Z4038,Z1421,Z1421⟩,Z2019,Z2700⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z2850,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z995,Z3641,Z995,Z995⟩,⟨Z1576,Z4133,Z1576,Z1576⟩,Z2317⟩,⟨⟨Z551,(R u122 Z3092 122),Z551,Z551⟩,⟨(R u7 Z1129 7),Z3800,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1716,Z2439⟩,⟨⟨Z686,Z3310,Z686,Z686⟩,⟨(R Z1316 u89 89),Z3951,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R Z1874 u5 5),Z2620⟩,⟨⟨Z854,Z3479,Z854,Z854⟩,⟨Z1462,Z4055,Z1462,Z1462⟩,(R u42 Z2130 42),Z2736⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2783,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z905,Z3521,Z905,Z905⟩,⟨Z1511,Z4076,Z1511,Z1511⟩,Z2203⟩,⟨⟨Z424,Z2883,Z424,Z424⟩,⟨Z1035,Z3689,Z1035,Z1035⟩,⟨Z1610,(R Z4155 u60 60),Z1610,Z1610⟩,Z2369⟩,⟨⟨Z586,Z3221,Z586,Z586⟩,⟨Z1178,Z3837,Z1178,Z1178⟩,Z1768,Z2474⟩,⟨⟨(R u71 Z730 71),Z3351,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1377,Z3999,Z1377,Z1377⟩,(R u6 Z1924 6),Z2663⟩⟩,⟨⟨⟨Z161,Z2806,Z161,Z161⟩,⟨Z939,Z3572,Z939,Z939⟩,⟨Z1536,Z4094,Z1536,Z1536⟩,(R u42 Z2238 42)⟩,⟨⟨Z480,Z2904,Z480,Z480⟩,⟨(R u6 Z1067 6),Z3733,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1634,Z2392⟩,⟨⟨Z625,(R (R Z3259 u123 123) u125 125),Z625,Z625⟩,⟨Z1210,Z3887,Z1210,Z1210⟩,Z1823,(R u57 Z2503 57)⟩,⟨⟨Z771,Z3403,Z771,Z771⟩,⟨Z1408,Z4025,Z1408,Z1408⟩,(R u7 Z1967 7),Z2687⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2824,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z975,Z3613,Z975,Z975⟩,⟨Z1562,(R Z4111 u62 62),Z1562,Z1562⟩,(R Z2275 u106 106)⟩,⟨⟨Z512,(R u122 (R u121 Z2979 121) 122),Z512,Z512⟩,⟨(R u70 Z1102 70),Z3775,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1679 65),Z2421⟩,⟨⟨Z656,Z3297,Z656,Z656⟩,⟨Z1272,Z3932,Z1272,Z1272⟩,Z1846,(R Z2566 u58 58)⟩,⟨⟨(R u1 Z806 1),Z3446,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1425,Z4042,Z1425,Z1425⟩,Z2028,Z2707⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z2857 u103 103),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1000,Z3651,Z1000,Z1000⟩,⟨Z1582,Z4139,Z1582,Z1582⟩,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z560,Z3096,Z560,Z560⟩,⟨(R u71 Z1142 71),Z3806,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1731,Z2444⟩,⟨⟨(R u7 Z695 7),Z3316,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1330,Z3963,Z1330,Z1330⟩,(R Z1878 u5 5),Z2639⟩,⟨⟨Z863,Z3488,Z863,Z863⟩,⟨(R Z1478 u125 125),Z4059,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R u42 (R Z2140 u41 41) 42) u58 58),(R Z2750 u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
