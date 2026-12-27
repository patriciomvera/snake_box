import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s2471399 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (lf 4094009381) (lf 6241755205) (lf 16175194347)) (node (node (lf 1187977) (lf 17046757502) (lf 1187977) (lf 1187977)) (lf 104465886920854) (lf 1777753) (lf 1153061708313116862)) (node (node (lf 50031738724379) (lf 139649252048936) (lf 50031738724379) (lf 50031738724379)) (lf 68723839311917) (lf 68725987057693) (lf 3211535)) (node (node (lf 2885984291) (lf 136353669906516) (lf 2885984291) (lf 2885984291)) (lf 13624729795) (lf 123709622460577) (lf 3424585))) (node (node (node (lf 1122437) (lf 14362001413) (lf 1122437) (lf 1122437)) (lf 11745452199) (lf 14027448519) (lf 17248952529)) (node (node (lf 29139004497941) (lf 14362001425) (lf 29139004497941) (lf 29139004497941)) (lf 66524279119897) (lf 53332287234073) (lf 70926889525313)) (node (node (lf 6241624093) (lf 109963377180726) (lf 6241624093) (lf 6241624093)) (lf 1564735) (lf 9298167940976811344028) (lf 3277089)) (node (node (lf 99517145063587) (lf 138553095848026) (lf 99517145063587) (lf 99517145063587)) (lf 125907840311491) (lf 15973531814) (lf 3539285))) (node (node (node (lf 7379454313395251101828) (lf 1187975) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 106114751783085) (lf 132506252353743) (lf 140754200232120)) (node (node (lf 7822230220957683957892) (lf 17046683665) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 136902151184565) (lf 119311307448473) (lf 141304224751809)) (node (node (lf 6375596055) (lf 128655343566906) (lf 6375596055) (lf 6375596055)) (lf 9371810785588751548590) (lf 123710025162911) (lf 3309867)) (node (node (lf 12282290339) (lf 139653681234026) (lf 12282290339) (lf 12282290339)) (lf 14430036163) (lf 16712081609) (lf 3424613))) (node (node (node (lf 647199) (lf 14362402902) (lf 647199) (lf 647199)) (lf 101716973625493) (lf 120960776315076) (lf 17249050813)) (node (node (lf 84628054252200188107210760) (lf 138548666662936) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12819341499) (lf 1558297154224209946) (lf 3195139)) (node (node (lf 53330676293661) (lf 116561655005256) (lf 53330676293661) (lf 53330676293661)) (lf 106115557171361) (lf 106390194929471084095537232) (lf 3375425)) (node (lf 58827831861283) (lf 58829979607107) (lf 7181475885) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (lf 11879686309) (lf 13758980293) (lf 16175194287)) (node (node (lf 1204243) (lf 11275477032) (lf 1204243) (lf 1204243)) (lf 31339772813337) (lf 48934106603545) (lf 70927023841377)) (node (node (lf 10404368998033204142098) (lf 109963242962996) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139101174472891) (lf 123709890978005) (lf 3227925)) (node (node (lf 11476967587) (lf 123159664394326) (lf 11476967587) (lf 11476967587)) (lf 55530236715075) (lf 9445746397716005126304) (lf 3162443))) (node (node (node (lf 73735) (lf 15033475168) (lf 73735) (lf 73735)) (lf 16040452263) (lf 16040714443) (lf 1040505)) (node (node (lf 83418980732527781374738436) (lf 15033171985) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 66524279021593) (lf 119311441764553) (lf 70926620958785)) (node (node (lf 14832345243) (lf 123157516910646) (lf 14832345243) (lf 14832345243)) (lf 69823216705583) (lf 1826911) (lf 3227941)) (node (node (lf 99517413531813) (lf 131956428636256) (lf 99517413531813) (lf 99517413531813)) (lf 125908377247941) (lf 1876137) (lf 3490139))) (node (node (node (lf 9887797121271134814212) (lf 11275395112) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 132503030833321) (lf 8265082710607389065360) (lf 2072763)) (node (node (lf 100615582834835) (lf 100065759117336) (lf 100615582834835) (lf 100615582834835)) (lf 136901614182553) (lf 136904298930329) (lf 141303956250849)) (node (node (lf 10671579287) (lf 139650460008506) (lf 10671579287) (lf 10671579287)) (lf 1581121) (lf 140202699612375) (lf 3391797)) (node (node (lf 10920724715757726105608) (lf 138555109113976) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 12101460469257547055112) (lf 1925227) (lf 3391851))) (node (node (node (lf 1695889) (lf 15033491552) (lf 1695889) (lf 1695889)) (lf 101167217803412) (lf 120960574849172) (lf 8658083951)) (node (node (lf 119307280507029) (lf 102265856147496) (lf 119307280507029) (lf 119307280507029)) (lf 35738222026805) (lf 1810525) (lf 3449251)) (node (node (lf 87046201075363972919820304) (lf 125357748158536) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 9445602264933595545776) (lf 106390194929469984315408416) (lf 3506497)) (node (lf 102815948431523) (lf 129206375243971) (lf 8389435469) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 11275378728) (lf 1597575) (lf 1597575)) (lf 1433647) (lf 14832738501) (lf 17114718415)) (node (node (lf 1234000593027235859) (lf 12215001142) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 66524816023607) (lf 66526426882073) (lf 70927023808577)) (node (node (lf 981886983952629915) (lf 123157382692916) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115557138589) (lf 139103322218709) (lf 3408153)) (node (node (lf 24741763391523) (lf 136353804124246) (lf 24741763391523) (lf 24741763391523)) (lf 55531042054213) (lf 6778560549) (lf 3440975))) (node (node (node (lf 1122439) (lf 15704563818) (lf 1122439) (lf 1122439)) (lf 35737416622121) (lf 8781650092566125297862) (lf 1040439)) (node (node (lf 117108525670547) (lf 15704342545) (lf 117108525670547) (lf 117108525670547)) (lf 136901614297269) (lf 136904298930391) (lf 141304359002337)) (node (node (lf 12684861589) (lf 136351656640566) (lf 12684861589) (lf 12684861589)) (lf 106115691372719) (lf 69825498701903) (lf 3309863)) (node (node (lf 8412490009117514285188) (lf 128658162139236) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8412670172896167501956) (lf 2040009) (lf 3375457))) (node (node (node (lf 1417373) (lf 12214919222) (lf 1417373) (lf 1417373)) (lf 8855234388183685070992) (lf 51132995510293) (lf 1925339)) (node (node (lf 118209782145171) (lf 116558433779736) (lf 118209782145171) (lf 118209782145171)) (lf 1531963) (lf 9150593986187843141784) (lf 9482770506747171700960)) (node (node (lf 14966579351) (lf 119859653066816) (lf 14966579351) (lf 14966579351)) (lf 96718788228421268288241712) (lf 140202699579599) (lf 3522869)) (node (lf 11879653541) (lf 14564270279) (lf 1630363545428901930) (lf 3309933))) (node (node (node (lf 1433759) (lf 15704580202) (lf 1433759) (lf 1433759)) (lf 105015777091751) (lf 122610110881943) (lf 17249067247)) (node (node (lf 119309428072601) (lf 117659019165736) (lf 119309428072601) (lf 119309428072601)) (lf 33539064504365) (lf 53332555816989) (lf 3383707)) (node (node (lf 123705863938201) (lf 138551887888456) (lf 123705863938201) (lf 123705863938201)) (lf 9445602263833815416992) (lf 141302345490649) (lf 3424579)) (node (lf 1053944579064430763) (lf 1053962173398221003) (lf 1957999) (lf 3187075)))) (node (node (node (node (lf 873787397950718084) (lf 13422362629) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449468967) (lf 5436465223) (lf 7584211025)) (node (node (lf 84672462880915) (lf 13422362641) (lf 84672462880915) (lf 84672462880915)) (lf 35737953542169) (lf 66526426865737) (lf 70926889590897)) (node (node (lf 4093911069) (lf 136351522422836) (lf 4093911069) (lf 4093911069)) (lf 139100905971885) (lf 139103053717709) (lf 3522841)) (node (node (lf 55528357437477) (lf 125358956118106) (lf 55528357437477) (lf 55528357437477)) (lf 97926681115943859833552900) (lf 1958087) (lf 3391829))) (node (node (node (lf 1122313) (lf 16644087928) (lf 1122313) (lf 1122313)) (lf 62126769446957) (lf 62127843418185) (lf 8658034745)) (node (node (lf 117110136348821) (lf 16643981329) (lf 117110136348821) (lf 117110136348821)) (lf 101717107875993) (lf 136903762043033) (lf 141304358904033)) (node (node (lf 2214846491) (lf 116560715481146) (lf 2214846491) (lf 2214846491)) (lf 105015911309471) (lf 123710025195735) (lf 3457321)) (node (node (lf 25841275035683) (lf 139653278580836) (lf 25841275035683) (lf 25841275035683)) (lf 13893181639) (lf 16175112393) (lf 3490145))) (node (node (node (lf 253969) (lf 13422878792) (lf 253969) (lf 253969)) (lf 1387141674337476628) (lf 1531274456545656852) (lf 2072701)) (node (node (lf 7896026205551422750854) (lf 125354526933016) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1414164371881811994) (lf 51133398212635) (lf 9482770504547611443392)) (node (node (lf 53328528793625) (lf 131954281152576) (lf 53328528793625) (lf 53328528793625)) (lf 96718788228420168508112928) (lf 9371950412022486253726) (lf 3473723)) (node (lf 1400875) (lf 7969930299079227113608) (lf 7584178253) (lf 3375473))) (node (node (node (lf 139273) (lf 16644104312) (lf 139273) (lf 139273)) (lf 104465954168998) (lf 122060287959190) (lf 17114718431)) (node (node (lf 7969822186296669536392) (lf 128654135607336) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 68723570860061) (lf 53332555767885) (lf 3260685)) (node (node (lf 8264866511433774596240) (lf 123159530176596) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 5033746499) (lf 123709890961569) (lf 3211591)) (node (lf 368683) (lf 630859) (lf 69826572574767) (lf 3416479))))) (node (node (node (node (node (lf 548883) (lf 3408255) (lf 548883) (lf 548883)) (lf 499757) (lf 630853) (lf 140203907735787)) (node (node (lf 1319057) (lf 10200743953) (lf 1319057) (lf 1319057)) (lf 1515577) (lf 53332287348821) (lf 2105473)) (node (node (lf 50031738740763) (lf 100067638165556) (lf 50031738740763) (lf 50031738740763)) (lf 68723570810909) (lf 68725718556749) (lf 3260687)) (node (node (lf 2886000675) (lf 138552693194836) (lf 2886000675) (lf 2886000675)) (lf 111063963566275) (lf 9445746397716005191888) (lf 3457353))) (node (node (node (lf 1220741) (lf 14362386518) (lf 1220741) (lf 1220741)) (lf 12819226795) (lf 14966989007) (lf 17248952497)) (node (node (lf 46731190542357) (lf 14362484822) (lf 46731190542357) (lf 46731190542357)) (lf 35737953443865) (lf 66526963769369) (lf 70926889394241)) (node (node (lf 10805813403) (lf 116560447045686) (lf 10805813403) (lf 10805813403)) (lf 35738356244535) (lf 9298167940976811278492) (lf 3391779)) (node (node (lf 99517413499043) (lf 139652607492186) (lf 99517413499043) (lf 99517413499043)) (lf 125908377182403) (lf 1974501) (lf 3359067))) (node (node (node (lf 237585) (lf 10200743943) (lf 237585) (lf 237585)) (lf 132503030849709) (lf 132505178579145) (lf 2089213)) (node (node (lf 7822230220957885309060) (lf 17046839422) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 136901614280857) (lf 136903762026649) (lf 141304224686305)) (node (node (lf 10805829783) (lf 131953878499386) (lf 10805829783) (lf 10805829783)) (lf 9371810785588751548574) (lf 140202833862863) (lf 3211569)) (node (node (lf 12282355879) (lf 136355548954736) (lf 12282355879) (lf 12282355879)) (lf 14430101703) (lf 16712081577) (lf 3457381))) (node (node (node (lf 9961593105864873607174) (lf 14630469639) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 103915996881045) (lf 990910679573102740) (lf 16980353213)) (node (node (lf 84628054252200188107194376) (lf 139648178307096) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12819325083) (lf 14967087323) (lf 3219847)) (node (node (lf 53330676293657) (lf 117661166649416) (lf 53330676293657) (lf 53330676293657)) (lf 106115557105825) (lf 106390194929471084095537184) (lf 3408193)) (node (lf 10994736874783114616866) (lf 12175328513094859710530) (lf 8389533797) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1597573) (lf 1597573)) (lf 12685025453) (lf 14832738507) (lf 17114718443)) (node (node (lf 1543675923) (lf 12080021521) (lf 1543675923) (lf 1543675923)) (lf 66524279136309) (lf 53332287348809) (lf 70927023841345)) (node (node (lf 102814874558611) (lf 116560312827956) (lf 102814874558611) (lf 102814874558611)) (lf 103916399665325) (lf 139103322218715) (lf 3277077)) (node (node (lf 11476983971) (lf 125358687682646) (lf 11476983971) (lf 11476983971)) (lf 55531042021443) (lf 9445746397715736690848) (lf 3195211))) (node (node (node (lf 188423) (lf 15301640197) (lf 188423) (lf 188423)) (lf 16040583343) (lf 14966972615) (lf 991319)) (node (node (lf 83418980840616371454885892) (lf 15033573472) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 106115288719541) (lf 136903762043093) (lf 70926084087873)) (node (node (lf 10805813397) (lf 125356540198966) (lf 10805813397) (lf 10805813397)) (lf 69823216705567) (lf 53332690034775) (lf 3309861)) (node (node (lf 125906229469349) (lf 136354475212896) (lf 125906229469349) (lf 125906229469349)) (lf 7822338331541218279556) (lf 2040049) (lf 3539291))) (node (node (node (lf 1286289) (lf 12080021511) (lf 1286289) (lf 1286289)) (lf 132504104607917) (lf 8855378520966094717072) (lf 2089195)) (node (node (lf 100615985504407) (lf 102264782405656) (lf 100615985504407) (lf 100615985504407)) (lf 7084382990303170461848) (lf 9150593986187843240136) (lf 141303956250817)) (node (node (lf 12819095707) (lf 109964048269376) (lf 12819095707) (lf 12819095707)) (lf 35738221944865) (lf 122610245099679) (lf 3424565)) (node (node (lf 10920724719606218145800) (lf 139654620758136) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 12101460473106039095304) (lf 7449960523) (lf 3441003))) (node (node (node (lf 1302663) (lf 15301640199) (lf 1302663) (lf 1302663)) (lf 103366241058964) (lf 990910679573102740) (lf 8523735135)) (node (node (lf 119307817394327) (lf 105564391079976) (lf 119307817394327) (lf 119307817394327)) (lf 35738222026797) (lf 53332555817045) (lf 3482023)) (node (node (lf 123705863954585) (lf 128656283091016) (lf 123705863954585) (lf 123705863954585)) (lf 9445602264933595545760) (lf 123710025212113) (lf 3522881)) (node (lf 129204227498147) (lf 120410416439491) (lf 8389435437) (lf 3473785)))) (node (node (node (node (lf 1335443) (lf 12080685108) (lf 1335443) (lf 1335443)) (lf 3288719403) (lf 990906280989769924) (lf 17114718383)) (node (node (lf 10134659219) (lf 12483436602) (lf 10134659219) (lf 10134659219)) (lf 31339772715033) (lf 53332287332425) (lf 70927023743073)) (node (node (lf 1286173) (lf 125356405981236) (lf 1286173) (lf 1286173)) (lf 139101174472885) (lf 123709890928797) (lf 3424537)) (node (node (lf 29139809902627) (lf 138552827412566) (lf 29139809902627) (lf 29139809902627)) (lf 55531042086981) (lf 195719848296484) (lf 3211601))) (node (node (node (lf 1237127) (lf 16107044869) (lf 1237127) (lf 1237127)) (lf 62125695688745) (lf 1712209) (lf 712759)) (node (node (lf 117110136283283) (lf 15704662122) (lf 117110136283283) (lf 117110136283283)) (lf 106115288719529) (lf 123709622509721) (lf 141304359002305)) (node (node (lf 14832345237) (lf 138550679928886) (lf 14832345237) (lf 14832345237)) (lf 106115691372703) (lf 69825498701855) (lf 3375401)) (node (node (lf 8412526037914533249156) (lf 131956697071716) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1630279) (lf 2039977) (lf 3408225))) (node (node (node (lf 1679517) (lf 12885426183) (lf 1679517) (lf 1679517)) (lf 8855301943827363070096) (lf 1531274456747122756) (lf 1925307)) (node (node (lf 118209782210711) (lf 117657945423896) (lf 118209782210711) (lf 118209782210711)) (lf 33539064422427) (lf 9150593986187708924056) (lf 9482770506747171700928)) (node (node (lf 14966841503) (lf 123158187999296) (lf 14966841503) (lf 14966841503)) (lf 96718788228421268288241696) (lf 140202699579551) (lf 3359035)) (node (lf 12416524453) (lf 13490512009) (lf 130857655943338) (lf 3342701))) (node (node (node (lf 1695903) (lf 16107044871) (lf 1695903) (lf 1695903)) (lf 105015777091735) (lf 119311441649815) (lf 17249067231)) (node (node (lf 6789122479188201341064) (lf 119858042454056) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33539064504349) (lf 51133398294605) (lf 3178765)) (node (node (lf 123708011454621) (lf 139651399532616) (lf 123708011454621) (lf 123708011454621)) (lf 1597507) (lf 123710025113761) (lf 3178821)) (node (lf 1053944579064422562) (lf 1053962173263995074) (lf 69826572574827) (lf 3219847)))) (node (node (node (node (lf 172037) (lf 13422862408) (lf 172037) (lf 172037)) (lf 11879702695) (lf 5302214727) (lf 7583965233)) (node (node (lf 1220629) (lf 13422960712) (lf 1220629) (lf 1220629)) (lf 66524816023605) (lf 48933972287513) (lf 70926889590881)) (node (node (lf 6241394717) (lf 138550545711156) (lf 6241394717) (lf 6241394717)) (lf 139100905971869) (lf 139103053717661) (lf 3162395)) (node (node (lf 55528894308389) (lf 128657491050586) (lf 55528894308389) (lf 55528894308389)) (lf 117111478853827) (lf 1958055) (lf 3424597))) (node (node (node (lf 40134926082057) (lf 16912523388) (lf 40134926082057) (lf 40134926082057)) (lf 62126769446953) (lf 62128917192777) (lf 1693423836756377656)) (node (node (lf 6641530511650192507012) (lf 16644186232) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 136901614297257) (lf 136904298930389) (lf 141304358904001)) (node (node (lf 2214846487) (lf 117660227125306) (lf 2214846487) (lf 2214846487)) (lf 140200551866551) (lf 140202833862875) (lf 3506473)) (node (node (lf 10846928735012479320070) (lf 131957099724906) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 14430052551) (lf 16175112361) (lf 3514795))) (node (node (node (lf 385041) (lf 14227767303) (lf 385041) (lf 385041)) (lf 1387139475112755220) (lf 121510599237781) (lf 8658067517)) (node (node (lf 1253401) (lf 128653061865496) (lf 1253401) (lf 1253401)) (lf 11584834534455803985946) (lf 1558297154291458122) (lf 9482761497348356702400)) (node (node (lf 53330676293663) (lf 136352327729216) (lf 53330676293663) (lf 53330676293663)) (lf 106115691421881) (lf 1843297) (lf 3506491)) (node (lf 58826892337187) (lf 1663051) (lf 7584178221) (lf 3408241))) (node (node (node (lf 270353) (lf 16912449543) (lf 270353) (lf 270353)) (lf 104465954168982) (lf 118761685827734) (lf 17114718399)) (node (node (lf 7969822190145161576584) (lf 131952670539816) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35738221977645) (lf 68725987057749) (lf 3293453)) (node (node (lf 8265006124671624773776) (lf 125358553464916) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1450199766641705027) (lf 123709890896033) (lf 3227975)) (node (lf 3288703013) (lf 5436448837) (lf 69826438324303) (lf 3441021))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3441023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11611234469) (lf 761933) (lf 17114734831)) (node (node (lf 1450129) (lf 10201735192) (lf 1450129) (lf 1450129)) (lf 35737953558581) (lf 48934106603593) (lf 70927023841401)) (node (node (lf 50031738707987) (lf 102266661453876) (lf 50031738707987) (lf 50031738707987)) (lf 106115557187757) (lf 68725718556701) (lf 3293455)) (node (node (lf 1306066984232058915) (lf 139652204838996) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 1613893) (lf 8302034753247350751392) (lf 3490121))) (node (node (node (lf 1351813) (lf 14630469637) (lf 1351813) (lf 1351813)) (lf 16040452267) (lf 13893198023) (lf 16174948529)) (node (node (lf 46732801155093) (lf 14630469649) (lf 46732801155093) (lf 46732801155093)) (lf 66524816023593) (lf 66526426767385) (lf 70926621089889)) (node (node (lf 10537361557) (lf 117659958689846) (lf 10537361557) (lf 10537361557)) (lf 35738356244527) (lf 9298154428528259072156) (lf 3424547)) (node (node (lf 125905692565667) (lf 125359358771296) (lf 125905692565667) (lf 125905692565667)) (lf 117111747322053) (lf 2040037) (lf 3391835))) (node (node (node (lf 368657) (lf 10201653272) (lf 368657) (lf 368657)) (lf 132503030849705) (lf 132506252353741) (lf 2072811)) (node (node (lf 1237015) (lf 92369177608216) (lf 1237015) (lf 1237015)) (lf 136902151184553) (lf 136904298930377) (lf 141304224686273)) (node (node (lf 12819112095) (lf 136351925076026) (lf 12819112095) (lf 12819112095)) (lf 9371810785588751483038) (lf 140202833862815) (lf 3309873)) (node (node (lf 1384489) (lf 138554572243056) (lf 1384489) (lf 1384489)) (lf 1646665) (lf 16711753897) (lf 3506533))) (node (node (node (lf 1302673) (lf 14630838362) (lf 1302673) (lf 1302673)) (lf 103366442524836) (lf 120960776315028) (lf 140754468700348)) (node (node (lf 88520954929301) (lf 98967321215016) (lf 88520954929301) (lf 88520954929301)) (lf 855787295844155546) (lf 14832853195) (lf 3227907)) (node (node (lf 87045020344130017658339344) (lf 119860189937736) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 141300197728417) (lf 106390194929471084095471648) (lf 3440961)) (node (lf 96218878664867) (lf 113813212455107) (lf 8389533773) (lf 3408249)))) (node (node (node (node (lf 1204359) (lf 1187973) (lf 1204359) (lf 1204359)) (lf 12684992677) (lf 14027432133) (lf 16040943823)) (node (node (lf 1812111379) (lf 12080783412) (lf 1812111379) (lf 1812111379)) (lf 35737953558569) (lf 66526963769431) (lf 70927023808625)) (node (node (lf 837756402579759250) (lf 117659824472116) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399665309) (lf 139103053766869) (lf 3162391)) (node (node (lf 93469629776035) (lf 128657222615126) (lf 93469629776035) (lf 93469629776035)) (lf 46734412161093) (lf 9445746396616225063072) (lf 3342667))) (node (node (node (lf 319495) (lf 15301910628) (lf 319495) (lf 319495)) (lf 8781505959783715651750) (lf 16040714439) (lf 991287)) (node (node (lf 99516071190675) (lf 15301640209) (lf 99516071190675) (lf 99516071190675)) (lf 101717107974313) (lf 119311441764505) (lf 141304359002361)) (node (node (lf 12684894365) (lf 128655075131446) (lf 12684894365) (lf 12684894365)) (lf 106115691405495) (lf 69825498701915) (lf 3162407)) (node (node (lf 125906229502117) (lf 138553498501216) (lf 125906229502117) (lf 125906229502117)) (lf 8412634141899923931268) (lf 1974473) (lf 3277149))) (node (node (node (lf 1417361) (lf 12080701492) (lf 1417361) (lf 1417361)) (lf 132504104607913) (lf 8855446076609906966672) (lf 2089179)) (node (node (lf 118208171548823) (lf 105563317338136) (lf 118208171548823) (lf 118208171548823)) (lf 9150449853405433495704) (lf 8265118743802991411352) (lf 141303956119745)) (node (node (lf 14966579355) (lf 116561118134336) (lf 14966579355) (lf 14966579355)) (lf 70922862567457) (lf 140202699612367) (lf 3473717)) (node (node (lf 10920724719606218129416) (lf 139654889193596) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 12101460473106039078920) (lf 7449960491) (lf 3457387))) (node (node (node (lf 1433735) (lf 15301927012) (lf 1433735) (lf 1433735)) (lf 846777897163456660) (lf 1761367) (lf 69826438225983)) (node (node (lf 101715631349909) (lf 109962437656616) (lf 101715631349909) (lf 101715631349909)) (lf 35738222026781) (lf 53332555817037) (lf 3514795)) (node (node (lf 123708011454623) (lf 131954818023496) (lf 123708011454623) (lf 123708011454623)) (lf 9445602264933595480224) (lf 141302345490653) (lf 3547567)) (node (lf 129204361715875) (lf 129206509461699) (lf 13429788190295175299116) (lf 3506553)))) (node (node (node (node (lf 1597587) (lf 12214902838) (lf 1597587) (lf 1597587)) (lf 3288719399) (lf 1695823) (lf 9372026984762365821102)) (node (node (lf 10403094675) (lf 12885426193) (lf 10403094675) (lf 10403094675)) (lf 66524279136297) (lf 66526963769429) (lf 70927023743041)) (node (node (lf 4093878299) (lf 128654940913716) (lf 4093878299) (lf 4093878299)) (lf 139101174472877) (lf 139103322218701) (lf 3473689)) (node (node (lf 55528088969251) (lf 139652339056726) (lf 55528088969251) (lf 55528088969251)) (lf 97926090784102505085681668) (lf 15369543845) (lf 3342673))) (node (node (node (lf 1368199) (lf 16107217008) (lf 1368199) (lf 1368199)) (lf 62126769446959) (lf 53331750412361) (lf 2039929)) (node (node (lf 99516339658901) (lf 16107044881) (lf 99516339658901) (lf 99516339658901)) (lf 106115288719513) (lf 136903762043081) (lf 141304358969569)) (node (node (lf 14832607389) (lf 139650191573046) (lf 14832607389) (lf 14832607389)) (lf 140200686117047) (lf 69825364451415) (lf 3408169)) (node (node (lf 8412526040113757855876) (lf 136354743648356) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 43435608825923) (lf 1646761) (lf 3440993))) (node (node (node (lf 1679533) (lf 12886007872) (lf 1679533) (lf 1679533)) (lf 1482805) (lf 1531274456747122708) (lf 1794235)) (node (node (lf 6715326495144419672198) (lf 119856968712216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 34638576050203) (lf 1794139) (lf 9482770506747171569856)) (node (node (lf 1318945) (lf 125357211287616) (lf 1318945) (lf 1318945)) (lf 96718788228421268288176160) (lf 8265145767599913156766) (lf 3391803)) (node (lf 12416589993) (lf 14564270277) (lf 7584178277) (lf 3162479))) (node (node (node (lf 1695919) (lf 16107233392) (lf 1695919) (lf 1695919)) (lf 101717107859607) (lf 122609976533143) (lf 17249067199)) (node (node (lf 7969714099905612644488) (lf 123156577386536) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723570860085) (lf 68725718605909) (lf 3195149)) (node (node (lf 123708011454617) (lf 117661971955796) (lf 123708011454617) (lf 123708011454617)) (lf 4765294659) (lf 141302345490593) (lf 3227973)) (node (lf 1417261) (lf 1679437) (lf 62129856929871) (lf 3375485)))) (node (node (node (node (lf 303109) (lf 14227767301) (lf 303109) (lf 303109)) (lf 12819243183) (lf 100949364644900102929465414) (lf 13577380161132323012656)) (node (node (lf 29138736029715) (lf 14227767313) (lf 29138736029715) (lf 29138736029715)) (lf 31339638497305) (lf 66526426865689) (lf 70926889590849)) (node (node (lf 4093878293) (lf 139650057355316) (lf 4093878293) (lf 4093878293)) (lf 7084401006900703232156) (lf 9298167940976811344076) (lf 3178785)) (node (node (lf 88255274378863047984037892) (lf 131956025983066) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 125907571876035) (lf 1630375) (lf 3473749))) (node (node (node (lf 6198790635083801870468) (lf 17046683653) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 91882494582086001678942224) (lf 101553901350691461298487312) (lf 17249018073)) (node (node (lf 7822122132367603810436) (lf 16912449553) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 136901614297241) (lf 123709622493337) (lf 141304358772929)) (node (node (lf 6375612447) (lf 119859250413626) (lf 6375612447) (lf 6375612447)) (lf 140200551833775) (lf 123710025162959) (lf 3522857)) (node (node (lf 12282306727) (lf 136355146301546) (lf 12282306727) (lf 12282306727)) (lf 118211393151171) (lf 16711983305) (lf 3539297))) (node (node (node (lf 647185) (lf 14228185172) (lf 647185) (lf 647185)) (lf 1387141674136010772) (lf 119311307415701) (lf 1711438235534327868)) (node (node (lf 84628054252200188107210772) (lf 131951596797976) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1414163272302936090) (lf 1558297154291458074) (lf 3162371)) (node (node (lf 35736342732825) (lf 138551351017536) (lf 35736342732825) (lf 35736342732825)) (lf 106115691421857) (lf 70925010313297) (lf 3522875)) (node (lf 58827831877675) (lf 58829979623499) (lf 8389484645) (lf 3441009))) (node (node (node (lf 401425) (lf 16912539772) (lf 401425) (lf 401425)) (lf 101167352037526) (lf 999917878962077846) (lf 17114587327)) (node (node (lf 7969822190145161560200) (lf 136350717116456) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35738221977629) (lf 53332555767837) (lf 3326221)) (node (node (lf 1335331) (lf 128657088397396) (lf 1335331) (lf 1335331)) (lf 13356277955) (lf 141302345474209) (lf 3375433)) (node (lf 4094042157) (lf 6241787981) (lf 69826438324271) (lf 3539325))))) (node (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (lf 12684992683) (lf 14027432139) (lf 16175194319)) (node (node (lf 1712273) (lf 11274616849) (lf 1712273) (lf 1712273)) (lf 31339772813353) (lf 66526426882133) (lf 70927023841393)) (node (node (lf 10404224882845128286226) (lf 105565196386356) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115557187741) (lf 105180088500219139439820828) (lf 3391763)) (node (node (lf 11208532131) (lf 119861129461846) (lf 11208532131) (lf 11208532131)) (lf 46734143692867) (lf 9445746397716005191840) (lf 3539273))) (node (node (node (lf 1613957) (lf 14630821978) (lf 1613957) (lf 1613957)) (lf 12819226791) (lf 14966972619) (lf 1153054011731607728)) (node (node (lf 46732801187861) (lf 14630920282) (lf 46732801187861) (lf 46732801187861)) (lf 66524816023577) (lf 123709622509781) (lf 70926621089857)) (node (node (lf 12684861595) (lf 119858981978166) (lf 12684861595) (lf 12684861595)) (lf 69823350956091) (lf 9298167940976408625308) (lf 3506467)) (node (node (lf 125906229436579) (lf 128657893703776) (lf 125906229436579) (lf 125906229436579)) (lf 125908377215173) (lf 1876169) (lf 3440987))) (node (node (node (lf 630801) (lf 11274616839) (lf 630801) (lf 630801)) (lf 132504104607919) (lf 132506252353737) (lf 2072795)) (node (node (lf 84023517546408279781031942) (lf 98966247473176) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 136902151184537) (lf 123709622395033) (lf 141304224555201)) (node (node (lf 14966595743) (lf 138550948364346) (lf 14966595743) (lf 14966595743)) (lf 9371806279240076607646) (lf 122610245099727) (lf 3375413)) (node (node (lf 10920724719606218145828) (lf 139654083887216) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 12101460473106039095364) (lf 1117024664285675688) (lf 3539301))) (node (node (node (lf 1433745) (lf 15033171975) (lf 1433745) (lf 1433745)) (lf 103366442524820) (lf 118761551593620) (lf 2089087)) (node (node (lf 84122774184073) (lf 100066832859176) (lf 84122774184073) (lf 84122774184073)) (lf 1548349) (lf 999920078253801626) (lf 3416479)) (node (node (lf 87046200935750735069642768) (lf 123158724870216) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 7121298999747529801888) (lf 106390194929471083827036192) (lf 3473729)) (node (lf 129204361732267) (lf 129206509478091) (lf 8389533741) (lf 3424633)))) (node (node (node (node (lf 1335431) (lf 10201636888) (lf 1335431) (lf 1335431)) (lf 846773498580123812) (lf 14832771277) (lf 16040943791)) (node (node (lf 1812127763) (lf 12214255633) (lf 1812127763) (lf 1812127763)) (lf 35737953558553) (lf 53332287348761) (lf 70927023808609)) (node (node (lf 981871590655615122) (lf 119858847760436) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557138605) (lf 123709890928845) (lf 3211543)) (node (node (lf 1351717) (lf 131955757547606) (lf 1351717) (lf 1351717)) (lf 55530505183301) (lf 1876069) (lf 3408207))) (node (node (node (lf 581639) (lf 15704342533) (lf 581639) (lf 581639)) (lf 1450033) (lf 16040845519) (lf 1040471)) (node (node (lf 117108257235091) (lf 15302008932) (lf 117108257235091) (lf 117108257235091)) (lf 101717107974297) (lf 123709622509769) (lf 141304359002353)) (node (node (lf 14832378013) (lf 131953610063926) (lf 14832378013) (lf 14832378013)) (lf 106115691405487) (lf 69825498701911) (lf 3211559)) (node (node (lf 6641602578041397330052) (lf 139653010145376) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8412670172895966150788) (lf 1974441) (lf 3318163))) (node (node (node (lf 1679505) (lf 12214255623) (lf 1679505) (lf 1679505)) (lf 7084346957107568115856) (lf 1744981) (lf 2089147)) (node (node (lf 118209782161559) (lf 109961363914776) (lf 118209782161559) (lf 118209782161559)) (lf 9150449853405299277976) (lf 9150562459341049888920) (lf 141303419248833)) (node (node (lf 12819095703) (lf 117660629778496) (lf 12819095703) (lf 12819095703)) (lf 70922862469153) (lf 140202699612319) (lf 3506485)) (node (lf 11342766217) (lf 13490512069) (lf 7181262891) (lf 3506539))) (node (node (node (lf 1695879) (lf 15704342535) (lf 1695879) (lf 1695879)) (lf 1499191) (lf 122610110881991) (lf 14093889002892771967038)) (node (node (lf 119307817394325) (lf 116559507521576) (lf 119307817394325) (lf 119307817394325)) (lf 68723839311931) (lf 68725987057755) (lf 3547567)) (node (node (lf 106113677893785) (lf 136352864600136) (lf 106113677893785) (lf 106113677893785)) (lf 9445602264933327044768) (lf 123710025212065) (lf 3391811)) (node (lf 837765199746654370) (lf 981897982156300482) (lf 13429788193593710182444) (lf 3539321)))) (node (node (node (node (lf 1597603) (lf 12885991488) (lf 1597603) (lf 1597603)) (lf 4228243499) (lf 5436465227) (lf 1974385)) (node (node (lf 10403111059) (lf 12886089792) (lf 10403111059) (lf 10403111059)) (lf 35737953542185) (lf 53332287332377) (lf 70927023611969)) (node (node (lf 6241361947) (lf 131953475846196) (lf 6241361947) (lf 6241361947)) (lf 139101174472861) (lf 139103322218653) (lf 3490073)) (node (node (lf 29140078370853) (lf 123159932829786) (lf 29140078370853) (lf 29140078370853)) (lf 97926681079912863791333380) (lf 15369535652) (lf 3375445))) (node (node (node (lf 1630343) (lf 16643981317) (lf 1630343) (lf 1630343)) (lf 35737416605737) (lf 53331750395977) (lf 8658034777)) (node (node (lf 117110136316053) (lf 16107315312) (lf 117110136316053) (lf 117110136316053)) (lf 136902151184567) (lf 119311441666201) (lf 141304358969537)) (node (node (lf 1302559) (lf 105565599039546) (lf 1302559) (lf 1302559)) (lf 105015911309487) (lf 69825364451407) (lf 3424553)) (node (node (lf 1368103) (lf 138553766936676) (lf 1368103) (lf 1368103)) (lf 12027664488512300269574) (lf 16712081637) (lf 3473761))) (node (node (node (lf 918828892453732484) (lf 13422362631) (lf 918828892453732484) (lf 918828892453732484)) (lf 1387141674337476644) (lf 1531272257522401300) (lf 1144052859522465978)) (node (node (lf 7895918115861830975622) (lf 123155503644696) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1414164371881812010) (lf 52233044189211) (lf 9482770506746634698944)) (node (node (lf 35736342749209) (lf 128655746220096) (lf 35736342749209) (lf 35736342749209)) (lf 96718788228421268019740704) (lf 9371954918371161129118) (lf 3440955)) (node (lf 6789194545579406164104) (lf 13490495625) (lf 8389533803) (lf 3285391))) (node (node (node (lf 927837191354318982) (lf 16643981319) (lf 927837191354318982) (lf 927837191354318982)) (lf 105015642742935) (lf 122060287959238) (lf 141304358756543)) (node (node (lf 7969822190145161576596) (lf 125355600674856) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 68723570860077) (lf 51133398294557) (lf 3244301)) (node (node (lf 7084274890716363292816) (lf 119860995244116) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 5033730115) (lf 141302345474265) (lf 3342661)) (node (lf 3020251173) (lf 5436448843) (lf 62129856929839) (lf 3391869)))) (node (node (node (node (lf 565253) (lf 14228168788) (lf 565253) (lf 565253)) (lf 16040468655) (lf 14027448523) (lf 16175194289)) (node (node (lf 46730922074131) (lf 14228267092) (lf 46730922074131) (lf 46730922074131)) (lf 66524279119913) (lf 66526963769417) (lf 70926889525345)) (node (node (lf 6241361941) (lf 105565330604086) (lf 6241361941) (lf 6241361941)) (lf 9298023808194401632412) (lf 8265136760400524181660) (lf 3211553)) (node (node (lf 88255274414894044026257412) (lf 136354072559706) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 117111747289283) (lf 16040648871) (lf 3490133))) (node (node (node (lf 7379382255801213173892) (lf 17046741118) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 91882494649641645491191824) (lf 123709085573321) (lf 17249018041)) (node (node (lf 7822230218758660702340) (lf 16912621692) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 106115288703129) (lf 136903762026697) (lf 141304224751841)) (node (node (lf 2080595991) (lf 125356808634426) (lf 2080595991) (lf 2080595991)) (lf 140200551833759) (lf 140202833862871) (lf 3195179)) (node (node (lf 11745419427) (lf 138554169589866) (lf 11745419427) (lf 11745419427)) (lf 13893165251) (lf 16711983273) (lf 3391845))) (node (node (node (lf 385055) (lf 14362001415) (lf 385055) (lf 385055)) (lf 103916265447573) (lf 121510330671253) (lf 17249050845)) (node (node (lf 84628054252196339615170568) (lf 136349643374616) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1414164371814563866) (lf 12765570287955624935450) (lf 3187075)) (node (node (lf 53328528777241) (lf 139650862661696) (lf 53328528777241) (lf 53328528777241)) (lf 106115691389089) (lf 53332555735073) (lf 3350935)) (node (lf 58827831894059) (lf 58829979639883) (lf 7181475917) (lf 3457393))) (node (node (node (lf 663569) (lf 17046683655) (lf 663569) (lf 663569)) (lf 855785096552431766) (lf 122060220711062) (lf 140203773386943)) (node (node (lf 1269787) (lf 138549740404776) (lf 1269787) (lf 1269787)) (lf 68723839311925) (lf 68725987057741) (lf 3162383)) (node (node (lf 2617548835) (lf 131955623329876) (lf 2617548835) (lf 2617548835)) (lf 13624713411) (lf 141302345441489) (lf 3408201)) (node (lf 401453) (lf 663629) (lf 13503521126143666798638) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p2471399 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12c027862b117612ec374852493e3021404182c113e128fe2d288ba8f73012c027851f0a461b9c45d84ab11461ba63218ac28dcf18a432188c28cff1b1431346778c5e228a2acc1630d52158c51f863a8aab1eec3dc45498ec60d4a25fc4e900ca210429485590a92228c576867f157622dc56388bb1556225c57f8891097e0ac458488850aaa15b433b88ab1452123c58380d70f6602cc37382670fee2c122aacaff112212fc56388bb15da15642a4806900ca28f425d864d0aa912fe576888d097e17163278892897f2c0445f8aab112e0bfc57f8891158e22ec2ac8abb116e19fc2a488a30a5213a451387f70ff61b9c37487350f661d2c25f88ab097615b43208283057a0aec4428acd111112fe0418081161615842b1843b02c6226c44284bf0b892c2e04180810902123c24588851136171615e80fd0b8a026c444829704b12c2604180810586130c57c4b07810602042b085630876058c44d8885097e0b0c57c4a6594ca1fda555c54911462bb456388bb16062aaa582c2e70cfe2c0445f84e90cb92c0e35b808501060cd415b836e95a30bd432e4ac78a922a42148c291054e2b444488885019202dc5634abb8a92228c3158aba95ff152431988a28c07180c459467f8a92228c36f8683160222fc5768559010e02140418aff0c8212ec45586a30d3e225c33f88b695ff2c0457f88be960315242ac806900ca1434288855495ff1524451863311220adc556c5ab155a225a57ec5e3116d2bee3fe875104ad1ffe3ff88010fb12be605b80fc95eb175c45945498a922bb657688c30c5222ec2d58af495ef28743d94af5917e2bce45b85e3159d2bc60418081019e2bbe15e80fa95db156403480650a1a14442ab4549809e012c29f85490c86148a575c6a50876127c2b04ad381362b4a574c08301020a0c14882a71122221406784ad01f52b9e0678a6e9543021c0428aa095a70e142334559809e012c2ac8ad30a7e152428f4ae58972298a571c45307222b3a570c49715bf058c2b14add814a096a56dc49308761582569cad3152622ec2d588b70b4a22bc2ea864511652b660cd8257140227aa56bc0cf056a03ea56ac04b101a033c06880bc95a71564027804b0a4e14e4292455980d20194027804b09c61494321855895a3020c0408283054e03ec4424a3f947e1f9a567c5a5115d2b362d885a50b56226c45788b70076066c5304acb8336164a564c23b03952b1e041808100ca210406b80d9055e03f2301c6030c4d2b161c88452958718bc4614ac1952222ea55fc1c10b4129760b18a5c8ed718a445d46ef8dde1daa55ec2b104c92aee2d588ba957318c44484ab78c8e156233fc36f0cfe189a55ac4fd08a92ace274838508d12ac645985d5155f16ac45b4aad8d4222da555c63311212aa6002872f0dc31fcc370416182c21bd637a8062954f08040fd8358954b028412c4aa385360ba412b4aa18c0a189a379c6f300912a7e0cd89ea953b197454dc7fb0dd21d2c12c4a99866a2a5e0de8a82952b029422a46df8c5622ea36ec6df0db92a4e31488c2952318ac4514a8f8fda1bb422a4a8d814a0962545c1dd03c2137426d8101020a0f841ee89dc95131a54193866e950f02940cd829d04b51e263f88788875f0dfc20483ae950b061c13a826894270c5c5094a83856609e2540c411075529fe4d284b1131529f620883ae94f7020c04388a3115612c42c54a79916e1a4c4614a77853a00ec0714a758c86191c4e5852d133d29ce34f86931392190c4e54a718626099a512ca2504b529be256847a94db14f42c147838fc21e0a535c1c104f929a631d8a6794061f92532c7f90e69298e161864094c308ec0e64a5f85ea0b6252ec43b0acd296e141864094b31e643fc87b294af0eec23d4a558fde072439ec6ef0e791cde3f4873694a7054c113834494a3275432e4a4f941627aa526c335143127564ea874a949727543cd4a49865a09ea523c5930f7e1cd2522c2f513f9290e0de8a109483089c03b4a3f8dd21ed251ec2b10c8128ee3a4876294730b0432047498ff21d2251bc53908f11efe3fc87be8e731fb438bc7bb0e2d1bae39c86eb06ad28d61dd847c94671ba43f3471b8fe21c6a4fac9f5079928c61f28382945f0c4c155836a945b098c2cb46eb8dd61d9a515c3a900ad28a6158827a944f0bbc32e4a258e9a0724511c6eb0e7128861e0847e943f1f9450ec7f90fed286e255864094330aac13d4a178a7e11e23a9c7530e71285625384788ea31bbc3a84a13862a015a508c2ad04f91bb6376879e941f1b043204a0d8d7e1902505c4570f871f0c3f0879c9413096c3cf8a078f761d3a502c77f14071fe43cc4a0193c21d324ffc8010ffd27f6277865c8ea71f843f546f18de21d4a4fdc2ab04f927e600e801b04b527de15b864093e70eec4f949f58e761e1637687848ef71f8c3bd49f3895211ea4f2c9e50e9127c6189837093df0ac413e49ed85ea095a4f5c3910b2527a6255847893cf1e243f88772885b10b4115807693cb1fe43f249e3813611524f0c6eb0f851c06373879908a91bd638086e380921b8c37a49df8baa269a36ec6dd0009277600280490dba1fc437949db877611da4ecc70100c5275e07f809b0131275637487fa93a7033c23d49d1831e165a4e7c9cf13a225d4246897893a312542438988939f26044c884831355) (ReplayFast.packedGroup 6 0x16841e885c6891f26ac4c8848f11bd204601b80350b41203e0cd89ec901b02cc400c26904ce08340d847f9875a11823f9c2970336095a3f8c323051a0d421acc16305460d6200cc83500311fa641187f28fc7207c3f847d7902e1fa23ddc8150fc51ebe41d87d68f5320a43dd47a590721eba3d1c83f0f511e4641887a48f1f206c3d1478b90261e423b8c80f0f1d1dbe416878a8ebf20443b84077904e1dba018c80d0ebd00860108030807b008401e403f804200fa008c01100ed003e0078076801b003403b401990ea00623f9c86100311fc642e80188fd3215400c47e390a200623ebc87d00311eee43480188f5f21e400c47a9910200623d2c87100311e8e42c80188f23213400c478f908a00623c5c86d00311dc642480188edf219400c475f90820062036c06d003101ae0358018806f00dc00c4035806a0062037c06f003100ce019801880931d7c02440638f5e018a37cc7d70df11b963eb86e4800b1f8c00247298fc61ca2384c7e30e111db63f9878a8e7f1fcc39f472d8fe21cb2386c7f10e191c163f487048dfb1fa437e437b8ff20dea381c7f90e0502463fc80908ebb1fe43d247558ff21d52393c8010f451c963b6875c8e331db438c47238f761ea220ec78f08391c1e3c8841c86f71dbc1bd47058ee20dea0c2c72703091c0e39181848dfb1c940c240918e0e0242031c70500c51be6381806280931bf402446f78dee0122372c6f9009100163728004950300dc587443d856a2bca11fc07d047d08f603e823c82cb01ec0b2416980f605a20b3c07b02cd02a600d80a88157006c055419f803a067a0cec01d0339031e01580c6837700b40dd43b7805e0eda1cbc01f072d0e5600f83948733007c1cc407f80fe10f24f8c6c113e129f625c8af094e7009c540444d804e29f2020c6a514e500c601880408893021c224444b810e113205dc0870895008e01180ba817f008c05f40bd804602f2060c023018109460428250849f02141274253810a094a0bbc08302ed00f6018803c807f00c401f4179810605e2216c0370859035601980d481af00cc06b40d9806603621d5c0270755030e01180c2836b00940da417b810605ea1d6c02707590ec601383b0836300940d841b3804a06ca0d7c025035d24f6576893c875f009c1d74b3982c60a641a947e1878616823e6c7e10f991d2e3f4874a8f931fe43e44b37888a162259ac3c308611bfe37f80629667150c3404b3182aa15a2597c3cb079a0dd41cc4b2d8a020c0c32e46fb80921ebc37d4b2b89de25da370c6e100091dd63f187749653026c12c4b278c62248a592c5dd12f92c8e2ea897c9643175c4be4b1f92fe2c644c14b1d877a11da58dc3ed07052c662f1897a962f06f413c4925924a18c43198994924b24943178934962b07041404343829e054c4f44341868601c41a04b138ff61ed4280865d0232158a588c0df01ba058c47a803b12cd2c3e19c842c8a37146c28c8056961b145428b80569617014c02a831c9613054c1a24b0784d2099409880bc95e70ccc065827a95db193432a8948927b268c327893c95d31a8c5554a05940a0f22520c03514812b562498ac495630e443e14a9b843a189a53dc4ab08c929e60a7847e8dff1fc437f47d58fe21f523e1c4530f86164a3fbca4b08a51e6e3f4879a8f3316942d588af116e1e643e0c5e3117d1e662d8889b0b4a22bc2d58527052213a4285850d1156227c245839108a61e643fc87b30c8622dc4618a790a5e2b6a389c7e90f81149e14886470a4d15263f487128a4f2ac445d8291097e22fc293868314f61a243fb45278522149c55c87f68a4f228c55888bb052212fc27485270ab614242588a7b113e11e457886cd15aa221444b88bf009a012c2a4888d0562099c32a831e8a930bfc052829915362aaa293c8bf11462ac445d8291097e012c02784e90a4e12ac4f4847701a22ba42a487f78c9a230a2a4c8bf09562bc444288ab112e058c333889700ce01944068841078200640e0865511260d1451382ef064e09e43fb82830ff21522574c4ab056e19043658af28f031fa43c04ab195622a4a561c4a913b52ac63268290951f0ba456c47e7951e18ea2bbc5dd11650a4625f80870106012c02785770522147c29286e9140e1b9e3b588c285231f9c45d86e705211d9e3ef87668fcf0a443f388af0c8a2ac2148c7e7115e15dc25f80870106012c02788bf0a46162c5618afd0d9e1b2444b88bb05362ba41484ac3897e021c2bb80830096013c291858b15da2b0a582caff115d2c06519863a95db12fc04385770106012c02785230b1622fc3f388af15da22ec57fc6c915f92bb625f80870aee020c025804f0a46162c34188bf09d218a4316847708f2230c44883bb0d7a193c067889b112e224c44284a5158f289c533ca1f0c751f9e2bb804b009e299c2918525158e1f9c4618629147d1f9e25f847908ee021c041858b0d0622fc27486b50d7a193c45d8897112618b45748a2711221fec06783bb0fd2221444d87e7159b129431d4ac7897e021c2bb80830096013c53385230b162b0e4518abb8c5618bc45d86b511852aae17f865c94cf169455547df8fc21f7a503c6bf0b151ee6533845285230a4444646e98d62162a2bbc4bf0096013c3dc855b0aee1ba44518a7b094e2aac292479f88aa1e7c503825895571b9c45d46e98f72)) (q (ReplayFast.packedGroup 6 0xd7e189835f13b9282e18983690f4b0b043d286430c521e8a0ccc649068d04be0978178806300c415587bb05823012018c0070062191c362831300d600d4019803700da01bc505824b0c8619943248b0d0332155c140847f1249282e36283130c9206641b449dd8256099a0ccc64304fa0d1a0cac199032a277241fc0a5001520c63668bda905b2e844f647938f2600ec5af841907911ebe2d785ab059d009631d87e50e922a1a005c39114162a7a004c0d30501001e012800b0012001c41687a50c5220fc321864b10621eba416c00b000e0024012882d0b5600642f187af0baa19143c84c298712164a613c16301b93096253846698472c043b24c218b4209dc23f4c1f856a033c5244c1d819e12cc51b4c1b943a1d8a20cc41900fd30661c389dc982f13d432e4c1589ea11525a0c23b0876187217dc2fb1681304e0fd835098231a8c27d8ad08e1f1b8c3874b6389d2161a17ec2fd16c5303e0a180d8981b05fc4ee455f814a157a605c6270b8d30262fd86fe97bb13245ee4c07814a2f8a10fc21f04a1301631687a48aeb15d407a4831905a17744184c038c521e92600c4b117ff1b3451c4a0d896228325fec0cd02f5157e0cd855f04b52fee25c82c98592190231ec5890c7a16123a7c74f04b51fc611d87f097f303f407c814302f52fde2ea801897eb29642b147c383361f0a5f9c0f3028e05ea5f8c4a708c92fbe1618bed816e099a18dc3190636015a5f5c46713092fa611d861c97cf051c0bb47a99156003c00687a897cb0ac413c4be385ea13d43cf4a2b88ca119c09a8a2a97c316542094bdf801e00440194bdd82ea03f2536c44114d92f6e25d89f697b30e145d64bd782ea0ad407e4bd58126008a5e9c24b0c4d07de0c081f703c52f4615088c4979f1b344fb4bcd8bae26f25aac17516a92f2e082810101512d5615a8b54951b0a645464bc994f6119c28783cf879e2f1e1be83ac978b17544c64bc38a8214f45b04bc18baa23e25dfc029005a21ac5dec19b03912eee04180870a4e162203cc079033622b25dcc13b02d12ede095858c897f2edc0418087097e163256bc51108c9009e0ba84b315ad009601280270b2d2ede04180870b1508fe0e681c9042a08fa5dac29f052e256a5d9c2e91689276e25789da96a312845a842f98a020be432e439987321dd437b44378f6a2c4c21b86f286af0a8c0b1835697631184204c37f08120eb25bcc32716f12ebe2f189b8975b026c2344bab8baa27025d4c6f70eea2cba5d3c4ad08c92e962f189a49747178c47b4ba193aa2b425cfc29d15192e762f188d897372b445cccaf70ac12e5e2d28b958bc625a2577c0cf09722bba5c9c7270f612e4614e8aa505e21b8a5c7c327161f0ba45874b8d88762d7a5c3c4f1170d2e2e2ea89bc97130c9c59cc2e916712e1e08084dc8e4300ec1e446f982ca1be439043fd8ace0ff42b14b85838616825c1c7550ec52d4601d83cb16a20f3243ec02f005221f442b4b818326096a552c2f315490bde17b81f905ad2dfe2fc8af096fb0c9c5bdc2ef16f3058c1a9478b911a0034008800f0f152cae27d8b2a96ef141c37287ac8ebf003c3af44ff801e1e9221bc4ff086d1d3e3a7871701bd0e9e1d3846096eb0e8c2304b73965211925b8c9150be6245a5b7c0a301c5023e04780c68abf1d3c38b86ed0e9a1e0c052849700760e445628a770abe0f320c5c18b03dd295e0678a5696db01f40e0847f0a8e2d8252bc4b714ad01f60e083c316c101e603c807d03992dae3d98ada94fb22444428a7d11452da64d985f313612d9e4ab85f312b1274616389d096cb28ec12c4b63814e09625b0c011001a00d21fcc3f90ba12d7e01d83cc93a312e432044fd870a274227cc4fd09f21b8a504c0a514122d4a5aec4f9086d2d6e56d88dc96b316944aa4b57887612842b04b55819e03da5a9c49715292d461ba83b6969f17544ce4b4d8f7e1d242c98ad304b52d2e2568b49819e11e25a3c4330c4d1dce0ac86ff0ee52a8e0c78aa289db13b421bc4370ac12d1611d83509687033c13d42f185e22d060cb8256967f07340e5817f03752cf611d835889171d5c3d38a8b05ad120e2418979090a259a241c4830916258259dc6ef10152c3e11d829706a12bce1d18382889310842244af184661872576c32b06521bd253ac4c3114f0af43204881820a277243ac4c310e921f621d83ca90f326944c5852b133101de4538011001a003c03b4875858e1902438c5d5138921b64dc88698c5e262a432c1650dca1c821c9c4f90726114a430c64313252176305898c852b13ac22a428b85160a5414f89028517239414588e690b30ba43f9453590b221744cb853513112176296852f130d21664d789950a56268a42aca75135521464d584ef133d21362a885530021212605c831104cd211649685dd12552106154803b039920ee0a38178844b0894114818c907306fc2d048358856109c1c14829806e00cc23d4823904626ec2ee89b2904f10ec01d83ca891f123c413849f094a235a413c9670946233a247c9ab11be12844b7448d874a0f62147c39b07b10206246848e80430204010428d851a239c14788c4851b0a8c14688c89047175c2f189b0903f24ac4078902891b12344c4849111ad206e233813308c1205e068827a891b123425188d2901b004c406481595a2204e2f1891287a3) (q (ReplayFast.packedGroup 6 0x2b8e4d5869f13852b5e34c869d12b12b3e23c8ac1812603523b9cb2f0ee6159a50bc4b1142d2aee025850f0a26015a55cc01313de0ac40498800884b2db44e44381884a0e041f74aaf81a20a02556c12b02ed26fe48b89bf12252a8653e891695271ca40cf4a918786308253ec5d5122929062b7836c947f012c5e987a4942718c448e4a05807628124f8c4b108ed26fe2f1891a932f10ac3cc48c38c62240a40fc81f11cd22fe142829711cd22ee4a185e3127d22de025800d160d22ce595897909ea265a225c41f080e112a066c0cd08f122be0528299184d22ae17489469147262c2f1898e913f08a43b5487181a611e23b5c04b0ed5157e43889b68ab30a742af45218946156228ec51d00a614820cac01d0329226e34b8b78912f1a8c5be46f98d462dea03dc07b0df1156615385588a4f1a8429342fb852e0bea449c6a717d1223634b8b889113124c5ae460b8d162aaa110c60b0b4104fe2538ad6811f04fc047418b8442062a442c813122d1f5e025800f001a00443eb487190e226fa408c04b001a004400788108ff3054414047c1857a0ae4478862b11f91e660258a408ed7003c509473f8f7218ea373c9cd0dbf18bc4c946b58e321e82357c2ab066a09e22dcc013034e1aca033c2ff050a095a025c5b9009622bc51f8a93116622dc2eb806682c3056c0b046778a5a13bc2b0460380760a8c0e645bd867609e22dcc04b0b4622ba2c8c0cf055e09f22bbc01300450a26052828904b1149e17787f0898b0bfc57d44bf840207f40e3434781361c5c0714309831206c2148c0b708d102160de8077819e09f2025c04b1186190c57e80770096230c35788bf0bba22ca041c6e50e1602aa03bc04b1542230a033c643117d019619a8a82809f026c1738266809b128c352863a80971dac2d88065113e1e6402688970b1e012c027808500ee11940338082810b019444f84ab0ced020e43a8a39004501de00a87f880d3005401140678d820a42032c291009a225c36085b3111201a4033806513e21e2c3338085010601dc1b7837105ce0c242d88347113609bc3178ad9053a29f203bc07711560a0c16388850abe30b210cc03b0546058c11d843b0ace1ed439b8781039a16445af404d8692199c03380650c5218bc45d804d04320d12026c07711562ae41378a7d114616c444d84a10b66222401d82a302c61a5c2c7804d098a031407085490eca086444984bf17122de413a81c1111a0b9c0d88264898b00ec03b88ab00ce01940348a2905021e2c0db819b0abe072444f873509562d3210cc649043222fa25fc07711561a5c1a4866700ce0194449834517122f944464291917e178c55742198ca615da043c187036101de03b889b097e149c45d8c2f117e16f4582407780ee149c45d4077897e1ad44618ab90dbe180c44985b9097e1ad4461832701060a440438077113e12ec2c285290d9222dc61788bf05de131413786e714fa2224618803b04760d443b287630ec21cdc3aa89ff0396073433782190be62cfc16b872f0e7e07da373c4bf0d9222dc2df87c08c0712fc3738602912312f457c46e78c5222ec25f86c9116e30bc45f865315e9149e373862b0a4e2a4a373c077113e129c54846df957612fa301c8c3157601dc44f88a3094e149a2dcc4bf112e1af436686e6897f01dc25f889e898b01dc44f8683097f12fc25d84a715810a4603b889f0a120a4211cc503071a114a03bc23911861dac11c88c300ee036c26484bf0c622aec53e423980ee131455d85b8846b08d411c45b9914612cc293c0870106228c293853f0b09131603b84bf1776132436f407780ee30bc45f84c511761a1446186830d3222dc567844f097e11b426785b90c0622ba262c077159e30bc45f84c5186a230a2e2c71901bd1316319889116062ab203bcacf110a30bc45f8087010630cc25f8c35118618ac31988bb11221e642628b030b12226c44b807715c61e6c3fd8a270b892b8e2448ae2986b18bc5674c3395762b3a618c2a31112178c2df88ae8f831f044574aff80760a8c5304acf914630c445d8aff159d30b62d8889a9497292c60a4aff985e22fc57f8c2c986330c461788bf0c52230c35c88b70bae22ce32588b298632eec549430186020d42617cc2f0d7e1ac43734c2f810e020c6178589097e01940348c31117612c43218ab698632a4c3158bba985f142c148453b84d2024c359415982b2158a03bc06700ca01a427d84f5115614ec03b47c18d7e1f02301c087010a17743014c2d896212fa5ddc8a30a7e2eea615c0b708c92bf657e88be980b0aac1334c038dde0d425efc13314e62f6e00a80bc861b2e0c16b430b86160c3402b4bc38bc624aa5d0c4ab08c11eee448800f001a00443dd4b6d96c2257434889cc96c31a1434e895e8ee322140078011001a1dc218dc131004508e611c86f4800f001c18d4b0d800e2f0a583c00717bd28ae0038a2a80fb001c03e4a13800e2d82505c00716d901b6003806c80d7001c0354033800e00ca037c00700dd00d600380349053001c4144037800e00da408c0071021146e003851a8f4b001c58646b3800e2c1a0ccc0071425015e0038056806300c435987a30d82300a018c7a5033200c4189800700da099410481d104a10666003803500662e8413e8007141601ac03681989743001c505806b00da0aac0ccc6430331) (ReplayFast.packedGroup 6 0x2572263c8b30cb90fde4778af511fd064607b80b501a2031400b81b704ea09dc0e181bd03822c1c03e80330aa2190c327864b0d0211dc24081911002026c14a8ac307eb1acc1ebc0bd00a206c214ac683052a0c1c15283bf92d225c41d7c5dd12d50c1e46c88e10bba236a152c2a9007618ec39c80de852b23dc47c85dd11fd06462a8847709021a0c31a85a70b46042c14a84a70d7a064447588c511de23a447f88fb054e18ec50f8afa8323129c359818f09021a0c0c8818511b90a5636d84d310922bcc1d183e503b730e402b419189021a0c25386bd0d66063c0c288cd054a08ec31d8753038d0616154803b14aa18ea085c97112d6175c4b640e99312261c29084ef10c103961048250819306444c940b58c5600e6325898d10c217742eb898b0b46263a00bc62b0c6a0abc08583f5019200e406580cf01ee3084583801700de070413c85a1066a0ee4210842b129e258c2de80b501ca262c07380e912ea2fb4134820d034219d41278c0a81d3126431d87e50f7e27ac0c7826881cf1a7443040e5834e09a205ac62b1276026c05b80e901ca25d424c80b50b161ba42c28683132613a456340b58c560a543268986802f00e406580c9055e0fd46108b0701ee18ac08580cf1276036c1b983bf002e168404d80b5016e03a407381b704ee06f44788185129e0a940ed85430a9a0a544c341db8c5623c41528975077e18d43268987052a0ebc4b18bf309320c1a0c2c62b0692061432186810c96264c35d8191985e26320c2c62b12ea105442f88a1104218d429485430a9a26244e7898701f613ac22a879714061bb439387b309ba2e1c26d85610ac6040c08283f702ca1c7438f87890dba1b8c1f181db0322061200bc3f50072032c07b85a1037a005a07bc6110c2622da00bc0170072033c06580c907ea042c15785a104ee070c58380f704d2099c4008c330b2a28c207dc69b10c103de31588f1002e253c07b82a512ea03ec00b862b0d02190c326868304ce20044c9898705ce169c27a865d12c61fec24c8b0081f718ac4ba82a50c6a150c2a68989139e261c35484eb0c761f945018453070a20d201cc0c907ea042c157862b149a09f413d8c35036e070c0e08321067e00d43cc83bf024603ec01c80f797da09a4400820d0c86165418f813508d100e631a80390e7e008426580f8807323c44a780390042190c079817104d2099c106831e80730a942d684c7131e03e407b823b0d4e00e40aa86eb03950a5631589750c6a26244e786a909d61f9a07dc3f5055e09ec33e862b016e0fd4157827d038603240e0803504f60cfc3cc83bf024625d405a809b149a253c61a88f1054a184407d848101de0f5c2d684c707aa263c4c483830d4e18ec1f587e5130e280c14a43d7890218ac4ba88f1054a18d42658307083e0fac1bf83e500ae30e42e386430d7214942c443078c5610c41c18441070a263c22b86a714d103ee1fa82af186a09f40e1827b067e03240e080350f320efc091862b149a02dc1eb80b50c2218d407d817b075e2fcc21884410c86263c325830716552fce20f83eb06fe0f9402b8bf30b8e30e60d6859697e7190c35c85250b050ebe2d3843f08620ebc1ec43d78c560efc01083d70b5a169c1c1898f13160fb45e24123909a11fa064c3f5021602b40648099055e09f413d833f037a004c09180210e7f169c400412381e6048c326811087eb042c15786290c5626544a48b430b22033c0e181bd03820ec401a80ad14ae0264010814b01e6282c1a2816f82de04421d8c629037a24040e1862b132a033c43f88c106e60f045378a5708f611fc4c28973090212cc2948153135e1e64505883513460e1427584530f2e1e74501872713c21ecc26e8b8715d604144e385a313720ec42c983f50329042e15786290c56193c4ca8b430b22033c0e181bd03820cb419c8799141601f461c895f134629bc4c2810b0f4611ec23f8481096620d44d783850d5213ac39f410b8b220abc5a18339038601f419681bd019e02b452b847b08fe026401084b302162fca61cc283132a24045a182a5065a257a10dc21b04a130262fe8c08986f0ad452449dd945e0aac4ee4c35837a09f2619c311061e015a5b1c15516c530c61a88a3b04ad30b6255847697cf16345f385828b7b0a0c61085bd04f2190c3258335132626344a78c2d132216ac617c5d7131d30b6141829b054a243447881a1031a0994613c20703e1308619e8c13838609e25f4c6ab04760d5a5e9c5e313152eee0f6800e97130c6413546218c42161a183c5d713190c16183830500ad2df61ee86f490bb263c2eb885c8097080460940078096001a586c04b16192c1e0258b069457012c515407d809601f2505c04b1415003e025800e801b012c006401180960042426c04b1099146e025851a9503012c54047a580961e920ccc04b033100f6025803c885b012c21640578096015a5bdc25704b6164c08e84030ded2de6256846696bb04b45f64b2b8c562a444c94b058c862c0e32389a2837718b40dd41d78126035c0eb803280630c4c133809301ae00c40ebc477070611741d88053017900fe02581d70b6a00fa57ec2b9168513fe025801109fd103e2c3858b081e02ea185c04b06152bee1778c170bae23cc32888f895eb18a4480864d11e6299e5338c168ebf012c008875e95c72b8c34c869b1351)))) (q (q (ReplayFast.packedGroup 6 0x75c2d089c70456010445b8345135e10a418984a704ca16e42ca83830f450b860e28629010218ac4ca80b50c6a0b8423f8477029e075c4e385c7008212bc4d742e1810218a44dc862b132a02d42a68637002e238c1e1858b130a0b8428889af0d52257c1bdc3330a9d0b8631580810c52005c47186830c6e265405a854d1372162c4c283bb12e600ec1d9832110fe230432389a30b3e0e141e486650efe0b84322894906f627022cfc3c108c211a423984a7016626bc3d186a9038227ec4af437b8eaa1efc2c985df0cca0b9c16c82d7020204142e7837b0329162e314862b132a0eec4b9803b076621fc460839107921dfc3df8a0313d6114c22b811f080a027c0ca8b050c8a0dec1f089c08a9f1e641558331116e09f22a6c9cd16da1a641998331138e141c1e18545801e1492283c1d708fd107e0e087a283af09dc29f85a0833f27342d0853f0a86208a05ac629002e020447180c912020aa43158995016a075c20f819f07860f041dd859f12e60a04557827900762b3429f88b70f460aac3f589c7044a257c511818f14c1067e2f888e301922404154825508fe11dc06280d10a7e12044e3863b0fd61f7c28382ab12be224c1ff8543138217540cf89b9130a169c2538973087626ba2a1c60f0c1a22da0cfc23b055218ec3f58a23118220f42ed85d51372169c4b9803b054a180c0e580a302fe067a283c8e30192240429f89c704f206dc44f81c100de183421489c1070617544dc839d15e625cc29d818f0309107e05a86350d06141c23f847701a214fc4e386a70d3201044af89cd135e0aac20f453f8c0e182445b45078786167c1408279116e0aac304825f92be1a9c4e341d78c52020400b88e30c56265406489010552075c14082790b42031415583b308e60eec4af8973094a00ec283868316da1aa435389af138e168c4dc853f130a04fc288825f0cc914fe1c883c90efe1e1c501871908a62d8c0704507807612944af82a90c6a18ec15287eb0fda026c3c1871707960f240708433070a05540b18467135e26142c2858b0722197c36983d78b4626e20ebc8e3016a032448081b707ee09d40e181c101a201f423b848103ae0f5c40082690b4e063c0c2897287af1204062890111c6026c15289730952169c1eb853a83af238c05a83f7038622dc03e81c101a211dc13a81b70192240415486350d06075c4e386a70d3201044af89cd135e107e1898a71094e277405e41d788ee1204062890111c616b42d18973100200ec04d81d701be107c38a8a23039608bc31340b581a6141a040c0b5067e020406985530a0f03a4140419f833e1ca437b448d891a232c46a88d105de299a246c48d128626744b6897f05de2b3450f8c16891b10fc2eb88f8887f08ec31d810b0fd600ec51181ca8863154c069859f08fd0ee635c86050d0103a62ce847e810318ac43080b5067e18ac040894f1432054407481578c0a1aec34040e98c56263c2eb864b1319020631580b5002e234c31a869d02ae03a429485450a9e02044c4898702c613bc2b187b3143a289c109c64f1275055e315860510b903a600b862b016a0cfc340864f0c9a192c4c3898d0c5624ec46982a70d3a0bbc31a85d7131e1ae404089890c76287c4fe40e798061ff2064c2ad162d02d600b862b016a2934064832106760cf4074853f11a62084450885f129e24ec2638a43054e105401e88f101ce190c4c982ef02ae15341a88763143a1d5451382f705b2101408b86e50f5a10c41dc82128863150c308855b0c762b34240849d12c625d4283843f051e123426a84310c960fca2a6c2a70476263c2d68213959a258a0abc2ef0fca1fbc50e87550dde289c17b82d706a20d4c08d84050426055c37a453f81d2032419e80b50a7e0efc23f852587820f0c0068036877f070400786110fc1048e096817681d3032419e833b064202d452680170c5603a409188d3129e262415383be899713ac29044c78022003400787e8877f24ec32189930c9a06444c341238c5602d452680c9067a03a4190801701f609f45088283098e106421686110c0a048c3d4800d0fae1d7c0078771077e0062263c67d019103a607484c70832154442687a90d521f5a263c42d0c22181409187a9001a003c3528018883311fc1e1881081f71e642a883f681d3253c3548988819302d4315828101921a0c07481c30ed61844340855101f62622074c68303861dac3088b32819302d4140862b01d2070c3b586110a861a0432583f70d621ae406440e9816a0a0452680170c56106429481c30ed615442a688d301d2253a20cc0b504f60a0c1408a4d002e18ac31a864f0c8619341fb893b130e264c040863b146626243fd89fd05de253a1fbc1c300fa11fa1dfc4a318462fa20c8c2ef0df21d8c50e89fc83130f2420c83cc826b1a9c1538acd0fde1bbc3f58a23007608ec15281cd06a2026c0c782e704d902d605a80d1018a005c31a80f70322168423983c107860eec23a8033116e193c610833d05060ab415586810c8606240d385a3031a1b6c0f2813504d60efc0998abb01790efe14a80bd060f015c1d48460852b014c0958294826b0c7c029812d026a0a5605d858483131a0c325864d0c8618d42e386230d7208b424781e5031218ec14a87e50fda026c50e871704d60b9c18f813508ca0efc1fb83070076038426389ad02c6) (q (ReplayFast.packedGroup 6 0x25cc25280b3130a162c1eb407f8c52268c4a482a900761294044887f118220f4316862b159a1f943f587ed0fde1d543ae8a230f061c5c37783c90796012c1fd81a10132026c05982a501c626140ae838700fd06861fd80ff02220b7c270811306ee105c37987890dba07841f1419f894a1aa40b18521159a13a43f587ed0f061c5c1e480e3070a026c22884631309022e23a8a4312020aa41dd8973007612941e0846f10520a0450c81c3161a257c03e89af0d52058c0a68acd01320d1c3f640838c520204315899500c600c4294801711c609540d080c91202022c3d180d1155e11ec50c81b703862c34240895f135e1aa40b1808313e626140cf800d029a152c04c89a3013613ac5fa8454833f14a42a384cb1345022e04086290c56265403181a101922404018801711c618b404580c502a2067c4b981f1116e14f4213842f106a168413a81fb100226bc47184a501360a9434186a90d36257c4e68a2f025605e20fdcaf30b2a14ea0f8c0c9120200ec25280c50552230441e8211038609e42d082ab0a7e150c4af89c7138208ec3538acd0fd61fb451187170bb22cfc07085db0e5a0574379419f8062022c0a88629010218ac4ca819f0a7a00440e185a10a7e150c2d3832d138d067e018862b0c5202044ca808b08e2054400b88e30342032448082a9007a26bc02680110aae070c2d38647033d013625186290c5626542118547106a0a3c4d185ad070a26144e384eb0f720132045c629010218ac4ca8063034203244808031002e0954140847b1432070c4af8b0d0115020e47189af02c61aa424082a912e600ec56681850fda1fbc38b86ef01c6038455380828117238c4d781630d5212040db82a90a52166c290863b0fd61fb4511871703e225cc01d81850396038c07081fb0107022c04141f193e60f544c2883509d620442a589a2834318a400b80810c562654018815303421e6413b81c31416268c0de827100c611ec31488e30c56265429e89af094624041548415036e14a431a81f1138e1a9431d87e50fd61fb4501875d14461e0c2aa821513e60f544c2883509d61e8c22a89d709b908564e389af120221fc460883d11c625cc2e384d3007610ec276858f089e072c119877283e3168c2d684d3101a20043d1845d1069068631480810062018c09ac0b50b41020e4b988e3159a1fb42aa87170902230441e8635135e134c0b18521089e038c1fe811f010502d60a9842f045602ae00680110f45018e0188629010218ac4ca81c100c6290c0648475011f00fc2d040638c5202040e080310c56265400b88e30c6a24040318973094a00ec04783b3078611bc23a828104fa054c0078223031a063c0d38261137202ac3e2878507920e141c88bea8157164c4f5838517d5023e0e085a1085e00fc58a8151116e14fc11281a70b8d018e31480810c5626540e08031077616842d385ad1372271c01f8b1502a2153a01fc42f02a608ac0074031810218a43158995026a0eec4b9801711c602d41e181f1007e240401d81c102fa0dec4af82a7094a0ecc0188321118220f4316863b0fca1fac3f7875514461e0c37780ab07920f2c02580c507f610cc13e81a1026e0ce44a48063031a076416f82d7011e04543874063894a18ec3f58a23007605f4314887f118218ac4ca818f034e06140e689b9042a06ec1c88731130a018c50a8435135d06861c286290c5626541dd8973078618d4216800f043a088c0c681a7034609844dc85c70722261450a84690c4e146c36a403f83820ab452181a1029e22dc10e803e81570a9c252863b0fde1bbc3f687170fd61e0c511887f118220f44ca825500760a941e483cb01c2026c1c283fb02ba058c4d7804b0de61b9438580ab013e30944c240ab8dba0e1c055404b809608dc0e641f18c52005c04088e3016a18ac4ca813507860dec4af82a7077625cc25283c1076600c4190887f118220f431686350f4602240688a4308f2240401d863b0fca1fac3f687ef0eaa288c3c187170aaa1bbc1e483cb070a0fec0f8898509a60e1c2ad80c700fe0a94070809b013203fc0a582e30a4a252410882d905d60d2c379872d167d031e0ae8b6e80ff00ec03f83510396180c1008c0c80ff08ec11b86f300921c343ca80c700c201fa0f8c03b10fe230441e84a7016626bc234816306ae10d427480e101c6158c1a982370462050408e86f4826b02d41908629010218ac4ca801711c607c44af847f018a053c139827703ae04d42d0432d85c2270209ac543138e270417085a90b4e24044b984a5026907c63158629010226543028031016a005c471832d05560ccc198837b0a9a0f442d389730a0e1e8c0e081a704fa16840c682650a860c3c0f84507894a11fc0628277054a168404d842904d216541c143d1810218a44dc862b132a02d415583330a0e271c2a681c506f6181431a85c70b7a01bc23f847704ee0f441ea842907051816068847e8b7b070413e85a10a9f150c5d5454d810218a43158995016a0ccc28389c7120206f452185a10b52150c4e0862905c317544dc4031816a18a4040862b132a005c2a682e112020ab40de8a43029e16d42d485af138e1a9c4af831306f609941e181a10b4210a401842e18c5202043158995016a005c170854f07860dec4af86a70b3f168c4e3454f8a9a18d423f84770c92053c068827304ee) (ReplayFast.packedGroup 6 0xbd449e400b8c5218ac4ca80170d0600c4045800b138e1a9435389af12be030e0d0801301a2037408e80c300a204ac09881bb04a20db4199800d0a4a14f430241bb83860cc455741a1817e03040678a57096605d4029813308f202c62c6853d0175002e04580310c6e1a0c314862b132a005c05889cd16da1a6c4d7800b017e030452b82b502ea009c0988371049a0082005c09b01a204742d6800a823b0acc61a400b92e6261448e890100160f5a06ec0d1023902c6314808b130a00c404d86390c6e005c48e862b132a02c4274813308aa030406187a101a21d4412d85a31372066c48082b9186902c6314808b130a00c404d86390d06005c48e862b132a02c4480866505ce04c412c80c30e9a295c4f08973153e0f5a058c0dd011700c431c80170c5218ac4ca808b12be2db435386a9138e26bc25385110c9211841c280b10b5e2402058c91d0136257c4a482e904b21d344f085a3159626e2045c0310c721a0c00b86290c56265404589af0d4a1a6c4e389cd03760ad405881a10cca0c6c1ad8aae834304cc22d802300260344557847b06660cc429240b183760ad447185af1202191c322809b123a06dc0e081a104ea27cc4b9803b03ae02c40f8866508b6146c23c824b10760db20f8c2e704b2168c3a689b914462ef20ebc8e313e625cc01d891d00461e8c02983c1010211fc1c1883507e106ee2d78901013624740cf81a11686205c18d802302560daa0d0c1c3036e09dc19989f300fa25cc53785a311c626e401d819b1449067e13e827901a60cc40eb83c3116d022e314862b132a022c0b8c0cf023b295c15a8027186a0082045c62b0c52265425380310d06005c045811d037a0acc0b88129152e09f4009814f0662008c007812b026614f42c34171802a0f04011847700a604ac099853d0b5e02ec2c6412984fa03443d1411d8c52238c00b862b132a1a0c018808b12e6240401d84a7013618e431b891d023a168c4dc819b0e9e2d3406287350efe11ec42083b30b3208bc5a383ca824f2ee406f411d8c52005c31589950d0600c404584a70c6a271c34c89cd0a2211842e383a903321992045c3bb13e62b0c06980d10a7a22dc18d802303860cc42da85a100a204ac1b685ad043d00c6314862b132a00c4480811d024e273434c808a824f04fc4d786a501150476314803112020376314898501ba16a44dc40dd8c5218ac4ca81bd0b6a25cc31c86370d06005c48e8391023a031406780d311c6029422b87a10e321d4406e825902aa0b9c1a6895f05662a5c1b88331049a22dc4e383c300c7018c2d0411d8c5230d4159895f0d4e022e2d789c680c7034c2a740318c7218dc00b8629123a18ac4ca81c50062031406780d301a2238c01e808b036e09dc13a81c303821dac03e87a3023a26e40938985014a04a4031415d8d32271a094c385073a115c4b987a100761712031c62910fe230400b891d107a0e0c2d385a307d625cc4e389a30d32018c4e686491291049e1d184670b46129c4e386a5135d04761b9887f118220f40cd81270f7e1d242c9825704b60e14201865b0406047404e83830de627341f686dd13821c0c32481e11291049e34187110e6a07240e3803b045e25cc0478985014a03740aa834f06de257a047cac30952108c147408b8c5218ac4ca8031019e238c06880d3018a18e431b887f002e247441e808b138e14fc2d085ad07660f0c1e084730b4625cc45b87a3137200ec108817d033620fc4c2874f013a2d3439a877f03920f240dd83891551022e314862b132a00c406788e301a6031431b8017123a1a9434c89af139a04fc4c280a5011626e400585d512e627041dd85430b41022e314887f1182005c48e883d0c8e19244d1894900c6020e2d3897280c7029431c86370076037c3888a030e92115422b8aa505e22e0427983870de61b74082809080630714314862b132a005c31a803100c6020c4af82cf0d5209f44d781c303822c3451087a2810718a431589950106070458a83330662003c1e1808f08fd020e31481c50062018c00b891d0c5626543d183c108fe11ec0418281036e070c58689af0d4a271c2d68629135e1a6c4e6862b132a0f0447186390c6a25cc269803b0c8a191c0408835070611a420583f081030e141d18080810718ac31489950782238c31c8017123a18d41998331016a00442d088350a7a109c0db838507aa134c4b98af3007602064dc819b148e0722031c6290c56265452b802100c630dc15a894904f609f403fc3b1083d018e341895f0d4e1aa44e389af096611e423d80f50a7a15041e085730f462c54007803f153500c60e286290c56265400980990062295c010806312be1aa44d784b3183a11e423d80f5029a14940b881c302220cdc5574063856a018c13e403180260714314862b132a005c018807f155e052c1988525026a181203fc6290c56265407481c300261a0c0a68b0d141626bc34d89cd03421924088406383861a0c13d8a490296282c1fb8111161a04a409389af0d3619944e640318c6a257c16786a904f609f44d7814b03862c341fb40178c5218ac00b808111c62654018852900c6020c1d983c308de11d41e083bb1052290c4b9890100760aa4045832102a60dec292895f066e067c4d7853900fe1a0c3538b6d138e057404c8111034304a4093866482bb18a431589950776))) (q (ReplayFast.packedGroup 6 0x2524174825913ae0b62041c6290c562654012847b077625cc1e08479002e2474018895f0536002c31a81c3037a070403e8b0d0f46054c0a689af04f6026424f863b059e026c3f280af140603044c24025802e18a4018800b0c562654012808f0b3a120448e895f0536240431d87ef0dde1f943a4847305020c84041894910b22c3c2cf89b8811f18a43158995004a11cc2408017123a00c44af829b001606f461a828105720c84471808312920ba40478b39135e129c4c280a502260962047c29b1845020e1e18a81066e0ce44084025802e18a448e803112be002c3158995004a031406780d308e2238c0418901037a16a42d089b90b5e150c5d589c68107120414d862b0c5226540418973007618ec15287ed014a1c5c4c280e1094e058c4d7408389020a6c314862b132a2b0c2578985135e22bc38b87ed0c75009624080170c522474018895f0536002c3158995010626e40478973096e27cc47189850b6a0094480411393ca18ea047c6290902020c4dc808f120218ac4ca847f037a0a0405ac5a1007f00fc05a408f802e18a448e803112be0a6c005863b0fca1efc31589950c6a07140cd811d13d606dc4c28a6f059e09f2041c62b0c52265423f85290902005c48e803112be0a6c005887f118220f42c785a91202020c52b8a6f096625cc4c289af0c761f943f587ed0e921f7c2aa82fb05fa222437986fb0fa2167c444843b15d6224c2b384fb0bda17d42fb815b0dfd020e31485a90902005c48e803112be0a6c00586350b46271c31d87eb1446020c471895f12020b3c11d803b039606dc13e40318c52044c0de8901036e002c018808f0c5626542d685a312e626e408e8481094a11ec06788e2823b005c314891d03360a7c31589950c7606143f288e30f7e033c53789eb1309044e0058031011e18a43158995017e037408980ab0c121682089c08f0c0e168206ec5a10c0e182400740bf81a60ccc140408f8c5221fc4608017123a20f4315899507860f041dd897300c62a5c480829f0b3a067c1408aaf056a03140698b070f46238c29f824702fa1294566822d0b460a943f281ed137202743df87491382066c61485e1000a2dea031c3c306660cc42a240318c5218ac4ca803100c6004c06881bb023a023c29283330b3a0a02047c0170c522474480829f138e18ac4ca80d113e625cc227800b118220f43028a6f08f614a44718481094e2b3401d89af0fca1fac3f6843b0e921e0c2aa83cd0ace15841c2815f09d2100405f8bad04b501fe01d8b2e80c7005c314891d0c562654018806311c60a8422789c7001621fc460883d00fe023c4f9847b08fe04744b98481094e14a44808acd007626bc3f287eb0fda10ec3a48a230f0615545af83cb0ace15841ba815f080202fc0c2825704b621040db81fd013a0a04379813502fa1b7205fc19703362ea2047c07f002e18a448e862b132a00c403188e30542271c005887f118220f406280d3017e1e8c1b980dd036e070c0de876b120200f420a808f12e612941528acd00760614050809d0fd6064c0cb86dd0dc21e0c379877908720edc1e540dd81a6031403188e3138e16842a180dd007a044c56184a90736023c14783830896101c29c83f08227240431a89730b8e129415283a315e6026c234840b09ca10a41f840dd81a616842a189c101b716a417040bf8c5218ac4ca80d300fe005c018806311c6271c00581c1017e0acc2d485bd137102fe31485a10a8627042f880c5123a0a844e388c1107a18ac4ca8901017e08940c68b0703b2105421784771586120425389730c7626bc15287e50fd610ec05087c90fbe1e0c30e83f916a207fc061c77b0ded02fe31489c7017e169c17040bf9202271c31a89730b8e129415281a50b2a026c234851b0bae273203fc0170c52247431589950062018c47182a100160ecc1e183c107761e8c4b981c1094a18ec3f5878300fe2a0c1408901018a11cc01d82a515a60f22048c9b90bc6273203fc333066210b44084063819e29bc15a80c2806318a44e3800b130a00c404883490c5218ac4ca807f019e034c47180bf120206f454b8331160e16a41e18063137101fe1a486290c56265408e8901017e238c15a8c3704fa2d0c03f8948817f005c314891d053e230441e80a5093a18ec3f287ed14061d2438b845508ae2e7c5438add0802048410086e30e3e036c4b982a514ee04ec05f816881b7169c4dc4091801618a443f88c1002e247441e862b132a0224068811d12020a7c04888e3014a127431d87e514061d2422a8457173e2a1c56e8b810802048410089b90de61b741c380828123034408e81bb013200540098a57056a30dc21e8021025203cc505816e806318a44c289c70016005c48e862b132a026c01889af092a0244068811d12020a7c31d87e51406030622a80bf89f613ac58189cc8123026c3148985001618ac4ca8017017e03040678a57056a044c4b9843b012211fc061c3c114d61e8a048c6290c5626540678c371292036c24a834910fe230400b891d107a14a40618901053e18ec3f287ed14061d242aa845508ae2e0417888890ace13e41c386f30e3e1b740b2813b02720242061c2b50109022e1e085a0806318a4005862b132a005c06186c7139a00c40b880be8063026c4c2891d01a2037408e88e312020a8424e863b0fca280c3a48c15173e) (q (ReplayFast.packedGroup 6 0x64e0d2819313910696342868f1359068615f8bec833f023c2124197937a26d42ee89c883271a244d5415b82b6262a0c2c9c7131e14bc4d4416f82de271c34489a882df1a1c34f89ae82d3271c345895882cf2f344e1415b8a5e26920abc9df134905364bd897d0baa25fa09dcae3138a272435289ac8273208c2af4135936a04a64e185e31391047600584fe8227066c14b81c88157003c055410b881a10442c640e986620dba04ec00b1395023e5b0895b0d16272a040c4ad185501e649785e3126501360808880801718b4005804d125e18a449a86430c9624cc2eb892c80cb02dc5bc40398aa600e2026c00b0c5a168c31489350c8624cc005862d0c5224d43258844807315443b5401787221fda005c62b002e00e400540178016005c0188035007f0cf419f867b08320efc13b8064806b1a04047828108620fda018c5530aa219f433c81131021005e0058017007e192c32186350d0619d43398671006a00c40e18b8518420a041d983bb08e60a0c06782cf02ae1af4247863b02161f943f58a1d0e921e0c03c804d11fd01e6325864d0c9e04a403c8ad105ea13a45b988b280f3192c3268915121e24442778078809b23844e28827135900d6005867301a603a40044031802e002c01f86710ce619d4341864b0c9a193c32183bf102214940268415010211fc23b81b7006a031406784810062239448a8905121e246c46382a90c761f9450e807909ea13bc48584a7122101e651385d7120e055c48b4031807e00c414f8bd080631204341800b007e193432786430c761f9450e8031118a23a447988ff180e0bd447789fd094e23d2018c683090218ec3f28749143a002c325864300f21ae435e84af094e00c44e2895d087e2382018c629001600fc321864f0d060274325864d091a0bd44a880311299027649c893d126e251c27a8aaa80f31a0c240863b0fca1d244fc87eb0f06288c50e87bf06e6002c325864d0c9e190c315863500f2169c2d1810b09a60e8c04e811d025325042eb8942813b21ec4e289ad11c210ec5a88185054a1de40c9809d0dc1047617a8ad104b213a45d6407980f204744cc893f134a29144db411d93f2066c12b81c90b2612fc2018b7b0eea0474465880f11c10476543803b0729044e0e18281009a11d441c40f589d62d4a06dc4671036008a03bc5710ada118201fc017001600fc03b862b0c86264c2d7898f0b522f4a041cbc5131501de0de86350b6a002403b8013077e16bc03a833d0c26308458a8a9715fa16840e9847308ea16a40c6868103da079432186db0106260c592897a81072aec2328295004501de0de80658012013419e867b00c900fe0058017007e16bc48b85a91226192c53e40658a4a168201fc00b0c5600fc141829b054206f403b8065129d01de0de8a9900ee233201fc5b5037a002c315803f0d06020c06d80f50d02168407bc475050103d60de808f0501036e0de833d066a0cfc1df8525010216bc2d0861100221f5c35380188107020c2d7898e81071a64430403f837a002c315803f12c61264041894f01b60cfc14080cb01e9036e01f862b12c6020c4a78499037a071400580db04f21f0407ac8d3014a18ec3f2874904b20ba410940db8c56020c4a781bd00160c8419d833d1276131c1748611093218ac2d785a1131e0ecc2d4863b13161fac3f783910f061bbc1e3861b06a10306065827e81072a64005403f837a002c0418009077e0cf454b800b010606f400483bf0c9a30840e9818d03da16a42d7803f13322d3c4cd403f8016020c0de8009077e0cf4321864f15fa00fc4a58499119a029449b8be312b902d61e08036811f034c07b4083837a002c004804d067a14942d48221010216842d7861100221dbc5fb8790810318142a8800c809b00241408aaf01ee022c019403f837a002c00483bf067a2bf4012863b0c861f9450e87490062193c17f88aa8063305c12c80a511c1009624e8499119d002619f80088017005c314891d0c562654018895f0536009404180cf01a60344471800b036e070c0de81c100fa1dac480803d0f4611dc2a3853d106a14a44d189af0a4201342758973130a00ec040400b810618a43158995019e009401880170c6a002c4b983bb0b6a11dc2d082cf007e09e2005c0830c5218ac4ca80d1019e238c0698025002e2474018895f001618d4252808f016a0f0c1e088b70f4609e416785af138e16640ea85a9045a26e40f68baa816b18a43158995002e2474005803112be0094041808f0c5218ac4ca808301a6168429f89c70a8627040678031002e18d413c80db059d023e06880d3053618ec3f28749011e02d423b408f87860f0406087a28107009400b8629123a00c44af829b001621fc41e862b132a11ec23c83c307820eec4b9808304fa0a041908153011e1d343a3874913c21bc43b187e50c762b3424c849f11c626144d782b9183a24044d180f5015e1e8c0be800f066e088c4a4818d05d22ecc0c782d906a6271c0808139020a168c0b389b90e3a30a436e40f581ea04fc0aa89cd05fe0d4a047c62b0c522654012847908f60f04041828102a60c8413e83bb12e60f0c00b891d0062257c14d800b018214943d18337011e25243ab875505d228cc3b1825906a6026c0aa80f5159a238a07ac2b9004203d2060c00f066e088c4a48aa30319023e190800d066e) (ReplayFast.packedGroup 6 0xc941ab46f98582212237ac0b90586130c5ae80fc851f0a3c1384567930a159c4dc46db8db62602376c011001a003c3c846eb838218fc13c449d814a2a7224ac49d11a2125446b45f78bee2bc2374c163119d1b862ea896a8db725bc1c889b4846b176411a42eb85d61b8a27cc5a509f21dac11087910b562fda36ac2b11841134e2ea85a713691006269897e86b326cc4d288d911ee08541ac895487f7069c2cb42a188020fec2b041e783ce174a0f9c1f305411aee4ae88ff136e251c48d823b03360ba461846b9852e2312359c0af08cd0fd61fa88008d6319f44ab46a9929a23bc4b0897b04322342353c64302711a96096817a843f19742f1821e8cef19dc4c5469d922e25fc34dc9b311ba23ec311896c8c7718ec4bf46998cb625ea34bcb691371128e25188dc8c2b08ac30a45ed8bda26a231dc5f312f918e64c189b712e2246c47f862311c10c16120830488872e7446e441f902a107a197c63b065e18e422187710f16156427c4695905e21bc45886f48d2320ac43588ad0de919ee06782bd0cf62d0a347c63112411a3606988b68d0b1a144b08497119d1a1624984a111a119fe4f78799145119f64d389bb12d6236c10c88f88cf71e6413e467987e2273211ac43b046a18720afc15f0ac519de319892a8ce706dc5f24671932a1a1c4c7465b92aa2a3446c4639801a004431c463b801a0044007878e8c73003c3f1463794762162316c2e9151a2164462437f814e2ad20fdc37f03f5086625082188c571a545c741918d4606420fdc37d03f508663558218852b04cc14a46298d9e28fa311c49b107d188634486768c3712cc5aa407d838601f2302c2ab14e117d622f8bde8be308f41aa41e3811a078a18fc31f138d17b64d9891711ba25b42ac88fa8b8b26c44b58ad911f116f65138c1b112d0ab60d582ac88a3175c228459f828605da263c5e3098d162e10680568b0b18bc4c74573884a26e2284c509097611822b8c4351001159e1c8897289f3003427c455f831e026c134454f8bba26ea1fec0b70586130c1fe454d8992229a2a5c39104ce099404d818f149d151600a80d48a7f0a1c48c41a983520ab2297c95905d2245a290c34f0cba22ec2f182ef12b113e600780110edd130655286e28947175446d449d894612744bc412d825604b4133441387b6104a252c4c118550cbe00887a8860b0c14197836c817b004c05e433986720cdc27c4443801a1d7a184c44308250c0611b8300840b08141844025804a234425289608a0f0dec13d4141983a23d209ec14102790aa617a82d6853f0a7c15488c6827b04f407044ff86720cdc00744f9801a13fa268c46108d202dc26844e592b60bfc48c44d392f210ec4b044cb8af60db2263c8fb138a26cc4a1891711ba066c14e882c897f0db431f8366851f1a3414742bf857e194432385ab093d12de2178614895316c401043af875e25a2228c451134d127e2d28138893325a44bd849b11b10afe24c86510c8e0afa24cc6470ca2168c0eb44918c421612170c95512ae17544ac425f85c2075a112c2251396270c34a895a844b089412f448d891a272c4ad86971355123624686910d1e254a246c9af0d52257a0fec00b03f91226485819b11dd121e0cd88fc8907108c217862688e318c4496446f885610bc2d0446383d206321eac3d511fd10f621e897e88bb25542ea895688a313ec4be444b8ca204e214dc48312c60a6c4ba443d938a13ec4d4435b86b610f44824097955a161a019c09700650ab61568264887f18cc4c6439d91a223bc59e894c842f085c4c889810912237a10bc39d12ea124446841e385ba0b6410b81e2887b0bfc49b443992b20c8c4974215842a23da21ac093006510a6591897a80f301e449544258c6224aa20fc94315a2245a103c1a3031a081c135441988f6024c41444078c5e26320f6c609048e07b2201c9ab11be125c4c043fd81fa203460780f887e318c449943d7927e0c9c4aa43d58336246a1e8c3d1135a2724354895c87a30f444ad86a313550f4634d869d12a50f360a788b6878f1adc51c43bf877e0f1c4d4869512a50f1e349869712b10efe4d789c70d56257a1d8c9c30d2626aa112c6910d1a25620b4c16904490e7624e848711a50e6e4bf89790d5625321cac39515ae270c350895a872b25744e486a713890dd615782688297053c0a5809900d50d6e17a82ef120d0d3e49f8a2712a90d361158a9a86971b5c51e43478d8227da19dc6c113a10cb6125867e863f18c4497431b8c5e131a086c10d139a272434689c485fb2dc448e41ff986609aa0b4c16903fe1a844af42fb8a7609f2178c9570bae2562171c2e905b10b862d182bf80160932159c2d91706226a153c2ab10010a9623c8477116e03441de8036854306cc107429b8926262208ec00d02390a3e34789a884e3271c4d786a5139505760058271139504360ae89cb0d0e270a04ac095021909c63178990849b059c4e4423382de27344e28693135908be0298055063d08964e689c50d2a257210fc95505fe244a0aec68502b9085611d8954842716ac09c409d813a08060058631126107fe343816883fb270c5c589b483e327344dc85e3138d07b6367862683af002c0cb4125867e0cf4007410d824a04320ddc193139606ec4e641d5801627220e9cc33038b0aac13241bb8d3626ba0d2c6c10271))))) (q (q (q (ReplayFast.packedGroup 6 0xa745a687350391060e4e381130016270c2d285b30c5e263c2558631125e1f4c0c181cd08f6034c00589c3138e18bc4c785a5136616cc47d8631125e1f4c0898183001a070c5f289170336073457388dd053a12ac06d83850b261f1c3a8825b013629ec12b8c1309c60adc2ab8959027e0bfc4e241cd816a11d458a41838956054c3cc800d0456088c2d08673078211d433f818d0cf606d406d41138016270c2d289b30b6623ec317898f095618c449787d312da22d4439883301a227a423d842b0b3a2ae4557827d122e0c84031815305060af40cd8b4d12b2003446e87350ec60cdc01d81cd0226250c11b888d0a5e21644d4874d0e8e14e44f086f1133a164c61482e305ae0e3c0c141b5875a01540da47d789de0bfc57489d50fe51f4e00585b113851f4605b8bf8825f0dc41b48145025d1f3e2ea84068f8325fc349897887af18c41eb892a8f77066c2498ab080f307c431880788f73178c3d6c5a512551ea63d485ab13511ea62d28ba48f4716944d247958baa1e462d289b88ef71a145a98453072623623b7c60f02711db6039816d0a82103a18fc3f1063e1cbe2f184248d771aec4e247018ec618aa35cc0c709ee1c0438845c78b8e233435c88c68b8f171c14e829911d5171e48382a311c9161e57b8c16816302c42c344c194b202aa1f2c3df16f909fe28a819881d703ac13f43d79206239c49188c90c462482008c19b00210d3e46689070c46253204cc09900d5039e23d85c712d2285c07389b70d7e26e44d98739069e04fc2888aad08c20d9e08583ce869f23644aa82a3084a28f43248913127e18ac3b2874b08f9039e46c8955054626cc11d8a37133226e4411836712f613d43298955127e0f5c1a782ef01cd0d9e4aa82a3007608ec456882b13d21ce423d842b0b3a003410885e70bca194c49f83d705de0d443b287370e9618c42128b3f13de1cbc260891283f7034c06780d104ee070c0e0807d001a01ac2d181fb18720e0c10d83e51866015c09683668ed709ec517814305c903a612380e887270e4c468475f8e461f3a374c6e91295060e0c1804c8bdf1f4c2f746ed8626003a128c36b06e2087412846e18ef61ed2352c7230eb5030615c80c08ae312845af4037857a2d0c2c88a53006d125635f854c889b05140a18280880718343f043d989860b0c05b80f8870301cc03a8344823b08ec08e404f8f6a1ecc3cd8a1d0ebe013c60b435d92da2e544b8430b92da2b544d940ab8d5610ec0554307930a25e44bb84010c410b9609681788473126c60a84530472028c04f8c18859b19441c085d2845b0d7409141bf801a06fc5dd860f045907a602a81e906160b9210bcabb060d07f605c851308c9035647185f311b500f60948025042e1a94240847b08ee05442d3853d007a003406a8b850b5a183c0fe4129892a100a01ec0250b6a00f424086a5042e11dc23d80150b5a034400985a7001626d446f8981092e26ac1ec8129089a15c418982cc889b19942b886c705990f66226856b07b11a9610b83bb004b009446f8981093625ba34cc9670a5a25ca347c60d0c1e0032339c0b50b421e64037c15314f101b62f989c280d701ac037806d001918b60cd828715ba280454f4609930213d44cf45538c12181c0064551961a11fa246c2af16850f461e88643091913e65db8be682ef04b40bb44af8aa615440064489867e003223ec25505d2095c34c862d09110f4e1608a0e87270e44467432f8562099a18dc1cf15b508862758b57039f296456a411d8c0613f45af40ab82c612842b44037897219b42c880cf039e0f4c23e40198dc225a2008c4eb14110036006811c801f1b1c332400d801a0064055400d8022003c006803709f1006618d800f001a00442d58019006e1dac19787bb0b4a1dbc2ea86ed04420e4a197c8b70ed627bc33984b1097212d40078011001a12bc2d285b3065d19ce0078011001a20a2257c4ab10510e4e31880aa871b12bc51a419589d62b942d886850b6611b40ca882b115a25a44dc88d911ee10ec349852d00762d5c3da87b30f361e043ae8b5f0796136c1c6838708360edc3bc876d07c6176c37180a308a906562758ae50b621a140ca83910d4a114c4718a030d2614b45b541958b6213ac5728685119e25cc47686930a5a06542b1856102c6252c160863112420e2c1908393100a200c3cd8a1d08aa026c33943938d261864337438b85822f9450c81c78382024a0cac69310ae226427587b50f661ef43cd8737143a1bbc229845507260e2c04d80a3013e06540e3894b05821a3c339c60504ce25c41738c16838f08ec151863117d2071c49083210ce51a9624b84eb072210ec229879d14061e0c3d98b5f1202148e349852d15b503f625582c30dea02dc29180f901fa1b045fe466d85862bbc5a181450d49086621d821916be1e1c3c086ef0fba2fa43368b408f1f178c4d0452389861bd415f80651856104429142eb85da0baa3c5c9cd0a5a2682049c80101260fd23bdc78116bd0626024879503111dce31889268ee3199c492475f982a115c3a9c971072226da39fc95d09ea253239cc541096211e2398c6b501c51ca631789888e3b18c448f46b389861aca387c1ad00ad057e278815e8e1b22cc4d089ad09d6260a381c68512ce126c46b43d387a600822afc55f08ad0d5e4d083259332178c4ce42318462) (q (ReplayFast.packedGroup 6 0x2fc415f806b071e14f42a084750cfe16cc12983410ca604e2073c0e711ed0d061a081bf0cad0e3e25881fd17fe27a42cf863c81231694258838f14c61afc089821307e20242262cc1b0a4d0fc61c784b114c6008c35f8113084a178c1f8438f89c612c42d284c50d7e12543208bfb05060e3c2768649118602ec38e82e90c62239c495892315b22482276c4b10d7e19041418bfb09c6084c4dc8973123a24044c2821312be192454780ba871f1afc258813f0a2203b42c6838f1741138e36689d0898b16940118113093b084c33c8bc30c622eba23ec5ab0d4d0f3602b8abb0b061034230422b84560f3221cc5d5133510be32581d68427190c2d2864b042510ae1518b44884f13d43508a26847313d411c44238b4a075a210c4b1179d10461ff86670dce178c43443ff8cce005a1fec54110e10fde1578bec87eb014c222841117cd0ebe13b85a0843314f42a0800c83af196410c81d686cb196441186c903ad0cfe1d785ad104508be27d849c843316ac41141978a1e29ea0b9c03b043105261988333001900ce1098196802b1b3c619836b06d205cc1258056802700540a48012802b00cc0a48014841b129c19f41618ac2158c1ff816082f710441d640f98966274a032c5b30b620192065c2b10b6216cc2618a75016e060c5f7802101f2083437a8af90196015c1b2817b0d7e08ba0a7c2b10382053a0f5c5091576195c0d181eb0319053e13c89ef0073053c01c43d989762ffc5d081fd17ce0e3e206829286eb115c35a80de8177169449f85ab1286178c4a385d50c8a250204bc0bb00e6108c04b436f82ea0ad41b7433f878611da0acc53302b10c160a88542852702ec210853d08ed0a3e2878abb0ada15bc182423589662d2210cc73108a907ee4d6843b138906ae3558234832b113c0ca40a381461ae2095c34908f9043e349821881f71a242de40d78d562d02059c635051d01ae059806a81a3034403540af815e01aa056c0ad00d50226044806a802b005408740138026043a01cc01301ad00d601a8c21007100d601a80fb04f6034c610800c81f70cfc3cc40358b4e03ec2dc864d0526034429d827700d6063c0d583bd08ee190c3278035090216942d1868303f604ac04d826705ce002c4cf898111fa256c46f89c312de272460b8a6515fd0d164e288ff12ba2bfc4b8412b801604aa17fc8f309ea23ba15ec73f12a104ae4ad894513920bbc095429380e60fda095c99f130227245258c1681f712340678591067e03ea058c51317e204ac058414391c6233c46b814316b50a36342870312f108de35b89f6843b0c8c0c841cd851a23344758293123d06d64e289a9128623744ac8439032226720c4c1a70319050e46b852d11a903661b880d906d5030e236855b0a56030c0c240d9843a0392061c64d1339019605b82c300421bd403280c307fa0ea45f6858b04d1030e0618ae480cb0f6416184c315f2050c359806501b1060e05b837480c3017c03085fe82ef16cc47d411381fa27142d289b3002e192c2a740fd8c86005a061c2c3097230ac07e857d15f102d6528825680df131455540178016270c4e3862f0c62263c497801700470af425c8b4913a6008c025c8170399008e25c89d307862d240a9867a802f002c4e180b50096002c4e1802312fe1f4c4b688dd0936169400589c3138e18bc4c78c010c6224bc158802312fe1f4c4b689b30a960b9c18989c5046610f400b8112809723743e9896d138e18c4497800b138616cc47d803b0562008c4bf849b12b20a8c02589a900de058c03a8071038619fc17d80c5031e038438885a50f7e05da025c9c70c6224bc317898f0016270c2d988fb0562030c190802312fe1f4c4b688dd0936156c2588a3d0b4a1a0c35f89b3138a152c17381130fa625b41c882a30076126c45a88330ff61ff42a487370f021bbc2f480c700960622089c02312fe305c4118651133901be4e38631125e18bc4c7800b138623744ac87d312da030c011897f093626a40b18113068a034c4f7859d00dd05de3e9896d13d626ca089c3bf1352271c318892f0016270c158802312fe1f4c32a8649133a271421e852d0ac6169402740c38046271c318892f0c5e263c00589c301860ac42d98be5102e07042d283f481b716745f240c38016270c05ac5a50016270c3e98917004625fc2d9869a8047271c318892f0c5e263c00589c30956169408980c3169630b42ce80b517ca036c1e780530822008c23240b5938e18bc4c7800b1386030c61683c30c6224bc4f480d3001a044c05a859d169612ac1398063044619040c681771742036c32f81a315761b5a0bbc9c70016270c317898f018630b42ce8631125e044c05a83c313d2034c0068223031a063c031895909fe09cc2d988fb169623740c180c5078216642d289b309561f4c4b68385079e10240da8593082210342e982bf02ee1f142328657140e1c5c04d89a909422c420c1c283054609e403189588187271c089800b138616944d985b311f618bc4c784ab0c6224bc3e9896d116a20cc294818300e601d420a842f08de0f0c29e84270a8e2afc0db847b15ce26a44ce806b018a09dc13a88dd09420dcc1c1839f0c8200ec1c28683046e245c40082e5013602e402b81f50186037c15189591866074c07284be8187128438a85490f061ed41e4815f09da030c1db42378336) (ReplayFast.packedGroup 6 0x7202fc5a303ad007650e860b0eaa0c9c52f8117080a0aa417b834906821d2417a8255003a006c04686fb0dee1bcc39587410e121c6c19781130bc6017c12b8297053202a4608862f0b660bfc45f85c7028223c202fc181033a182c08b83270d160ffc2eb8b0f03ee1d8402f85f913fe042426b8a88865f287430584050eaa0c9c52f811705ee0d0417a87490552007400d86f70e121bec395808d013613a4333844f14f602a414c89ed03020cbc42c85a510d10cbe0ce85e3002d007612c825d052e00740c081130df6178c19743418e92287417a8341113a002c45c8367112a0dbc305836b09d222d42f188ad06ca026c12c82970b7e221a1b5c367112a002c45c874906d6170c443436594f60d921b5c85906d50d9e00588b90b560d9a1b5c5a311590d9e1b5809b001622e41a0889d143a22d41b3888f06e21a1c1b743718682227400588b9143a0bd432e84e914f618cc450436f842623021b5c341113a002c45c8749143a0bd412c85ab116a0d9c4478287110e178c2df88ac86cf0bd441888a90d3e27f42eb88a50ca222c21b2c62f11410d061a08357801622e21a0ca1d06822b4410988c10d0e16ac45a43418e9213ec454800b11720d0404d80a511060d5c1afc5a511590d5e3a48357110e203c42c8283112a12a45ee43578b860d0e2f181128683017402d8059008e010c02282f504ba1694348819b0b66221a19ac21b13950a4603c8290865f1cac0ce4265819e0a040e1800d09660ff2072c31303c60994172807101c901be0cd829700dd0c7e57f80e381c61cea185c0b702d10bf62d583be83e319642d581f085970bd454e416f8b5605ba070c1630546038210dc21b0b56271a10dc7910c2e086c2f1864513990b0e24a8091124905e636082c106260da41b8814506be05e210dc9c10f2a271a071c2a30076058c250843b0e2e1e142aa80e316be02ac04d8ab281ab086c16585f3080e127c10d82c316ce0354255834708e10b2e1ff821a8587086c16185f307fd0b0e06a821b0cce169434b85b10b6618c4335862f125a263400980230cf9035610d80d50c750a863df8a030abe164a06ac21b0cce169434b85b10b66127c3238631002e19ac31786690be626344cd88f912d624b401180d50c46088417e89a705622832147c4eb0615094e2ea86b0845700644b6421b8436190c24f421b938e27042d285d50d2d05663b581e306660b920a1c3910936114a08ac4bb17fd041e16184c30dea1f42001c2a104a608ac25584b1097212d424080030286041c1c985a511b1041e00b8481095612d425c84b10456094c0018143020e16942b34107887614b431087b50f661e6c3c08a1d0eba19742eb85e304061794173801f09ba136c08a8377020e22741cc4107887603d460a809b065e222c472804900761e341e5841b07c5000e32c851d12da1a644b98961119e000c08387b50f661e6c50e80f5182a1974484809b0435000e4b685d70005041e2b18163129615842198385020e1e6c07a8c151212026c19782e71866305c3fa87270826136a083c7a70bae178c14740038286215c4b68699103222644b98961119e114c3cb8a030f3627fc39387b30ff62c4c26e84db0ac2056432e85e5082e186410186f30cde1c6c3c48aed07c6000c08341438286234420088ef0dc20c1a0a1c4530f3a280c3c187b302860b2c4808b8d138d0b2e2968b57002d0a8632c82938b4a0d5a147c52d09b618845ab82a106ee105c1cb89e707c5094e25889a908da178c2d28a7e8457196425584b10b5610f422884b109561944459421b85ce0cba0f3c335056a05d41b7836b0416086c13c41e3862603641324197933a193400b416984d206b4515826682171964073c21302d10006054800103c501a65af83cb070a0ecc40d806908cd01e628d83190a3606b4135851b035a117c2cb407780ee002c48c40779206084c5094013812212c4009807700f215b4287851313d230b45ea8bc708cd01e62d98ba100f20df45f8809100260eb40298577086a1ce429280770d7e084c20481f10d9a171c39c86bf04260c7c36686bf0d0601f41408321066e10b411186bb0ba60d9203cc09117e201dc35f84b113e211ec29e8541001a042c5604077812212c403c89f108f6150407380771582065a073c07913e2150429e800d0842039c288810b8ede2e12034c0690aee1062073c09109622e845f88aad0b1a042c14940798962190414180130122084c0f3807908420aec1fe8aad07861674207800d08ea0a04190833701ce0d9c5d040e789d214440b486bb098e039a0f3c4b1179101e625886410122084c0f385f5079e014c085840d17ce0d84332807883d71a1c4d941e98e5e0ffa0f3c4b10c82004c04882130a12118440d85b3078616641e0850f157614442bb82cb07de10d43b689e9001a0a3c0f38656802702442588213002619041ec8a3d0a1e2aec2888077079e0f042ce846700d6098423181ea80ef12c44f8847b0a822b042a283ad08cd004e2588091002627c423d853d0a8215b40068bf115820ac40e18c1304561682009c6bf096207f4048821304a601dc233850908c227a4009834107fa08341e0859d001a07a4035833703d50d0628484b103fa27a40098acf068607a655d86bf04260f042ce806b03d207aa129c6bf09622ffc0488213079e0df402a850f081a))) (q (ReplayFast.packedGroup 6 0x16ac149405d80060d2a01bc35f0ab6086c1b5864900ba0cec01b405d8c6a01742ad836f02b225421b7c8d50b6623cc2d2899906de043e24b8391021d0dae1af890f06d60dbe2d8896486d716cc47985a51332156401188d486cf1ab41b2c63104350d7e4c382718c5e086a059c27101660ec206cc57f0b0203620c5c18b0b36174a196cb871726057a007c199001d07462248599065905662d582b1008a1b040bc81d102b10d161a288e086af01243bb434188f227bc514847b067b054c4cb432f92d2255435587f10ece035a192c06b08c9030e061898e8613234c4a78a5d12c50c1628c83a506110bfe1e08af2852b11e414a8bd482d302dc15784ad02d1076e38781d283570cf424440b98172076a08cc0490bdd01b606a806d1379007632189cb0c9225142ad8855133e20dc3aa87c909a60fe42e8896f0bb60f7c17f880710121f7c2aa801d09e2136415482de803b10ec5ab85650232040c08081ab0039046616e82df02320aa217fc7c90eba19bc19583290ba22e1c175428b851623f429f893085ef0a1c0e24161843e071200ec01d10c900a6014801d02c10bae00e802907c90b3600e82ea847300a400e8238835700a400e81aa809b00a400e804c859300a400e8c08858f007421b42bd803a2e42154c01d00522bb214cc01d16ed01ee014807a85130074014848a800b00a4002428780521b72142c029003a276210fc01d00521bfa0fbc01d0dc907c600e86fa8093007402441eb803a1bda0f4c01d0dc5071600e86f2824b00a400e8a8a81c7174c20582cc807309f401c827880cf019c23040e195762fc2033c3f5075900be2d5892e805b049413c402b82a60332014c1eb0052217c109862f10fd00a60168029005e169443585b110ae019c421802b10a616cc42382a301c2216c24d839107921e1c39e8ac9043d0386015885300ce210c2d98847054616c442b85a5005a00a42d5887300262b240718866805716cc0338843005616c442b85a510d6211c07084b10956219c42d8559109616ac43985d510de192c328819510c5038601585b110ae16944358067108628e4425829d177e1cd43df80e1109e0adc50d8a9f10b503862d285b110ae21ac0338843053a2efc39a819b0c5a2d3442d4067805616c442b85a510d6008c25c8ae5109e212c164884700ce0a1c5df819b10a61cd443a87bf13d6216a033c02b15ca212c011884f050a16944358847177e066c39a874900ce216443d8649017500ae0e286ad10fe07c40e285ab10e616c442b86c110a607a443380290056210c250887d0f0e1c6407081f683e3008c0f841c5838a087e2d5887283ef16cc42341c58b4a07120f4c5a510d61b2435f81e883e318c442741ef8a7a08d20f5c00b10ed07a643d85e310e5071643d85e310d5042e4ba84eb131101764ce85ab133d016e10f85e3021501662f18878808f01e423483a9000e09aa022c3130389010e052849b14ed00761ab804500ba011c02d804300b2007434a85ab116a17541af418180f2199200ec00b11720114023805900b60174021801d0d2216ac45a86450301067606985428303178c45e408f8782168423b830508f5017e0f783e70ba500762d283568003060402f8017001600740478000832f168c4da408f8b4616bc24389b48003017c00e800b1396080400e805f05ea1d2412b825d0136000400586590376023c0cb88fd053a237c30d815c832f16bc0cb40018002168c0cb411f81a20262000ca1d03ae17243a482f504ba197408f8405032e006c12b801d06821d543df800b136a16bc2d685eb11fa25bc37286fb053a1c2c3a089eb0001065e0c0805f002d06060cb84d50302287417a801d00be196430b810d0cba13a42f187490016057404e89b510a2129c2d38465013616a412c88fd00420a745da802711bd065e00e86590c2e065a0c0c01d0cb2185c0c081978016267c328824c8303287417a801d00be196430b810d0cba1354005860880bf007402f800b1386175c005801d0c9626f202fc64b00bd042e4bd84f5133102a6005899e803b169400e81f1011b1694217401d8b4a042c00e80a90d9a023441884bb0e92095432082c50c62207a085c01d01521b3404684bb14b50076046801d0e920bd4085818112a61b2c0cb89a503d2095c0ce829d050e235c53a892883d3066c0cec5c311e9065e2db810a8303042c2db8a1d05ea1a244fe8181057e26620c0ca1d0d12075c2e482f50cba101459689fd021602341a085eb057e209437d86e50e821c2c0cb819b0301065e22787550e920bd412b825d00020a740c0c5c311e5042e3338a1d05ea1964119810b0bc626a44fe81968217287417a86590cce08cc3d189fd0b4a26643288822811b2874046814102161e8c0b7c4fb0d122b420a0c14103010236046816f030316944bd416f811a05062f185ab12fd0236046810b8bc604262d58112811b02343a485a505ea16ac2d988f7173e21a446c8c1d03d102a600e8b590bc616ac4ac408d803a287432c808d057a2b442d5810a811b199c50e8659011a1c340b78ad0811b02a417a85a5011a178c2d583fe811b28744bd8c17011a07aa054c5a50b560c92046ca1d182e1a0c3a48a03011a24ac2e089690b8623dc0108b9f11b213244e88bd71316026c2428c14811b0a2446c82c70b82170c01088f717ba0a1c594401d8b56) (q (ReplayFast.packedGroup 6 0x2a42d580c3011a192c178408d81860c6c27781cd00b6039c01b8151017606d404684c5144d0d6631a862f068b190c19a40cb8196192c13840cb8c6a18bc19a85a508f901960658064863716cc1a28037122223d44a985ab1352054405d831b043618ac3b2874b10b21e8a1a2c635068a0c6c19a434180060d021a2c34505620b0a1a2c0370636086c39485a5006e16ac4d489a5068a25e400185d5018619144d34345806e16ac4d489a50636286c36b83438c8a277a1a0c64301850c7e2f180c28637190c01b87a901850b6e08182da806f00dc0a0c0830006050201bc5ab0b4a16c404182130436004c01b430b86ce016a17dc5610ac610ec37442f78bae030a172c2c304350b16319805a858718c402d41518586054206bc8f112c6035c4c742c38b4a194c0eb405d80ba030a15fc91112f223d44b3862311ad042e4c78989131625d4085831b12c50aee05d8944856f0f841ee82f6852707044008a2101590a3e2ec81c4850f0aac13c4269897a0abc1854239815e01ac167421d8d9e2cdc00741f58d9e07d40cc8515088a16241b1862683eb061422286cf001e189426541858d9e18a4332415b8bd207a20a6cabf075e15420a1c021004d02c602984a70161016e02d89330b5624bc2d2892b0baa1914496409189d2146c0fa82eb0ba20b5426f405b8b561ee4089401b8556111422081490029000e109821b00061a1c0c240038b4a006c048805b000630040ad40918006016c00d8c010b56084c10d85e30b09006e2d2801b043a0a4a00dc5b10b56000c00f80910b4a08e43fd879b0e6e050c46c85b3136625544b484f5003623dc151803b15fe2b240bf814c828716c42d584f50cb2110c0a1835c847313d42d585a503ae194c290401f8b4a16ac00f405b8b56169402d821d8ca2075a02dc2390b4a16c4227805b0686126202dc29309ea16cc11c821d0b4a16c40018213110a1a6c02d85e3084221b202dc44f0d36016c2f187fb11b21e6c54a42398b62000c10e854d0d9202442d2801e843b16ac2d28213002e196424e401f8cb2084c027401b803e006c22c408d918a0874475403f8e4e1372001c08d000500263088613001a10c400440358daa12bc01f82b10b6628a45f28035038d07ee54881aa839313ec34f858715b5053e2f18358800716ac0014011853a0042027c4110435000e10d85a5000600de31788a2805f27fc3374003805e072415887a904361a2432c844f09f616cc01185b1051a00dc0e782930006169451e814f009e1b5c2b0838b064219bc30c8016806f1ea410d852d006e073e3288422839319640e487fb0f36073c2d289be839f00bc011844f0b621ea427d85a50ef507263d4821b0d1213ec2d281d70ca6107c05d402f8b4a00ba0a7c4fb100a20243cd8555051e2b6c5ca402f8436109410d85e30c6200ba0a6c5e7047104c64888917118e2424485891309d6130456a4083818604c40418108812f13e420680968107020c2d289130baa191448a4083829a169435f8a3d0962084c322821b0c5e020a0a6c645029a24b42ea87ac829b084c1b241318b4a05340a882130436030c2d885ab021204c400986450f9e21b2098c213043602ec174834902621afc2ad81c912f6196c3a487630c5623dc10d814f0ae5072605d864508520ba412a8349026216cc2e385d50b8906162d5801682a31924061414f857619043178a7e829b030c2d881310426086c35f85ab029e05440a684b10842190416285a500260f5a0a6c0c30b62053c0a685a502b7084c436414d829a05465ff82c10d7e16ac2d981e30af21bb20a6c58f042616ac0a68013106224920a6c58f0b5619140a68645026216ac251858f0b56191411585b30b561914098858f0d3a2a843118bc0829f16ac4ac864512ae17545ac4131842616ac16140c38b6206141b780c30b4a04c42d98638826325c4061898311c2126c109815b030a16943a989b7056216ac2d981510262063c0a78421068a0a8439a409f813e0a1a0a7c131030a16cc2d282b112e2030c4c188e1093626dc0a7880104c6152a098c1850b6623fc2d285ab042626dc061897102b60544158898311c21d4c4e68abd04d20bec29d809b026202f40e181c90766154436f415b8b5616942254151938a08cc4c189ad0e1a073c1b540c38b5616cc0ad8213018616c433c895d138a169447f84ab06e223844db821312e2004c4d686d7063e28f41ea40c382b6061415b80c300c6167413c40c3842616941b8815b030a015c25589f711c216c44b88013135a12840fd89b708ee11ec0a882e50dd6034406182bf0aad030e47f803b08de20d40db838513ea030a172c331075e0e3c0a44057856e16c400984ab0682034c172837d08ee015c19883af06f60e3e30684b680af12ac069837d08ee1be415b89f718261bac00680d1106a0e7c0e98c3300ae082425f437d80c601f45f2437782a61e621b8c18506df16ac01185a5042610444e6436b935a260c386878b15b5072624d8a0508ad0616109867882b7084c37340c391fe246c1ea829d0391016602c8185043616ac06185e30b4a056a0c2c1850b6e10ba0c2c0590c9a030c2f185a510f1016602c85ab0b4a2e940c240598c9a16ac2d2805913510d7e1de8b1a8697190c05940a981520a4e14985ab13390a4e2d289990f1e16944cc8645087100de10d8773006e) (ReplayFast.packedGroup 6 0xc4e44077800625ba034c0031321019600184ce80bb000c4c0405b8006246202cc00311bd015e00189b4809f000c4d58981009e124c2d6896e809f000c4d589c90c9606ec001898109f616b44b7804f0cba1fec3cd8ac5032d013e17780358ca60aea018c06b064a05ec233402d800626ac4e489450322237a00fc00304bd006600181668027000c0ea4011800620dc4a289bd020a040415b400980061b4c04b4003800619140618011003d000e2d980190b4a16ac09c80130006054403285ab0012045416080e502f100662d285ab034a002200bcbb10ba500460018013095600242d2815100ca0f1c2d5805705c9000e2d585b30012004c00b831307a61b0400182c1006a078a001c0110006030c32180130282002400880030186056417240118b5618d44bf801101ae0cd2008c1410026002400880c302b22c9a008c1410f82199c00883c5080225fc4688979103a0a340a880bb00320c1c3da87b30bc6179c2f28781143a25ec17c81eb0b7e1dd403f88ee803325fc3288b208027004c0a085ab002600441e28009005a086c02786470b6602a4018833b07fe169402c80190c8a10a200cc52d078a13ac00c87b50f362b543bd891280b30afc4d2403180b2013c2d585a5022600c41a189a480b3013c0098011078a1694323802d0a6a02a42d582710215013e2d58013002d00b62d580130c86005e2d2802c802716ac00480170026013c109808310620b14338404f8b4a005c02c804f1366153c07e80c2809f005c018804e80b319143258232806318d434f8693068a030a00bc5ab0226004c2d2801102a202ec31a8017090212ec01880c30822016419a864d01522e9421d84ef1732107a027c5a502ad00c600985a500620d644c5403786ae2cba018c645002617541ac898c804704bc33240178026002400b80230c8a0d1c02d85d5087d008e18f80178026169400480171362191402782370ced005e2eb85a50026002406183470ced004e00484ab0026030c1a380ca8027169421785a500220f142d58013002e2e9410d85a502a202ec00885ab0cb216cc318805b004626fc000877f002e10ec5d185e311b212842558011007601a200cc69315b500462d88037121200644b080030106259c06180310436002432380a90d8216cc476862f12c616944e889690022233a01bc031001200642d889610006030c32380a90b5625b404189670d820b0451c83130b4a16cc0ca81e3099a00d60778266806300642d8834112c100b60618003163d00662d885ab0032192c4b5896d0c860bda00cc21b0012006436086cb01862e5c4b640198032258c255800913ee0b0a00cc5b1003219142d585a50455006606182710b4a192c19f4009803200242d589590b4a192c22e40098b4a00b401a800900ed00b601680310b6623dc004805b0c6a18c419a864b178100c62d58176805b16ac089800900b6054405d82e9064616c42d5831b0c6a1aac58787650e962164318832f066a192c06a401985ca002602e8009089e16c42d980230b5600d418d80370c6a16942f68019120e24244728913118e04c408780a90c9a0cd200cc151017600d4004805d004616cc2d885a50b8e006446688d9118a2a3c467401982a202ec02e80350012113c2d880230b66171c18d86850006030c0528647015213ac3cf82e916b2252c1a788ea801301742d58035063600dc0a880bb02120024485839b129a0ba401185b30b62234434285c7073a23bc4b084010eca1cdc3a58781023a04aa004c05d003200c40048c2d13d207ec34083c30782034c068807d0c7e00b200cc109006e0bf402e85ab006a054405d85b300460064061835b0b4a204c0008763029d006602e85ab004616cc2d8803705fa086c18d81510176191c32280d50b4a006206dcb3b15110066054852d00321f644ff8a8908b9035e2d2897b0baa192c4be405d8b660172046c04d09c101762d281510176084c10d85ab006a044c317890d129e23c44c586370c5500d601a808d0b560172046c5a50212023401a80d715ca008c18540d781ae00d431a85b101ce191c05485b3020e0d1404685b10636199c06d41078c8e02a42d5831b006e054405d86830d5a0b8410d83270a5a19bc3ff801881cf16cc01a85b101ae0c6c34281510176194405480e70d061ab410d852d0d5213ac17d87b113fe2a24466894b04422552073c08d0ca202a42d8831b0c96086c06dc1950a5a1aa206bc0350c8a054405d803501ae1ab410d8683011a16cc2d580650b620c6c01b8647015214b400c87dd0fb21e044ff8a8911d6252c32f843b17420e142b888cc8033006421d861d04a6085206bc08d006a12ac51e80cb80b6190c1b2408d8c6a023419a86430069023606585b311e2253c18d80350b56263c01b81510176199c193808d11a6191c5f485350ec227fc02e8a88811b169418d80cb006a253c2d98771011a1f6c2d8803702a2019414d897512c60ac44c58391054102362d585b101ae017632280d4806b032c18d803702a202ec06180030b6200d44b18975129e016403285ab0d460bbc469898f09420c243de86ef167a16cc47840358b6200dc2d98021011a0ac4336805d006a00c42558a1b08ee19d406d405d8b5616cc01b808d01ce030c0e7805c811b0b942d885b3004216942d580c3000600dc04681071632044a046c64d0b66)))) (q (q (ReplayFast.packedGroup 6 0xb4407280d7010e01640da84eb15c21ecc3d88163005d021e157848d041a16440678b09052501163628313008a18140da85af0cca04cc0f180550362021c2c880bc817f0c8419380c9091a03541558a19038e0a1a014c09d026206d407284eb0052016407a87a10ea22a1c10a4029810a039c3dd821a80470a7402c40118b1e0774014805d00661b140618221026e199428d824b0022016c0d0802305560272008c58f03ba00cc01486c50186088409b866509d2017432482bb036a041c19a85e10bbe035c09782f3038a00442fd85cd02c20b2415487ab02061c9416f40118b5e035c32482bb05e6071412a86c50cca146c12584e9036a041c06183350b1e039c0cd80bf020a1d5c3ac875b0f9a1c8c2e883df09ba040c008821f03721bf205fc6c50cca146c12581d9041e06cc0c38131013a02fc0cf80dc820b030c08283df02cd041606b81c50576030c2c782a905be0414081821f042207cc0be82b702cf17443af84da825f095436286650a36092c2748649057606d408383350bc2177c06b85af01ce066c09782570e8e1bc439384db07be173c0fb412f8506059c1b4812f0292120c5a58130826f192415d81b5020e0cd42f085df01ca035c17386630626016c0ef85fb0b9a07dc3ad8723026d07de16e82d702020aa209bc5cb0bfa17ec2f085df026d077e02e83350bc2177c06b85ad0b5e01dc073819b04621d5c3d38b87045a20140f4810303ee0a2416b866f0aba13640ef81e1050a02341da870683ef040c19481f684631c4c3a5859317b209720fbc10105aa07dc175870b0ba21f2c3a5825704ba0a745e5422d85ba173c27040298b1e00cc01481b4845718bc03440298b1e00cc02e802903e3192415d41a980b6042c10a402981ca088419a852d0006035406185e10bbe035c1938029100619bc2fd85fd0b9a172c11c82d705be0b34119402984420cd407280c30bc2177c06b802902c71d7429685fb0bfa172c09bc16109e208da014c0290b1e00cc32f87c90eba1d54110833501aa0c9c16880e50a5a000c06181dd0bc2177c2ea80d70cde201440586ef0352174426d81df09e213840f882d30e8a04dc1158077094a016444d8163054617c20d4c58f006600a4330875504420cd406a8327018607742e781a909b20b7a0d4c00301ca0cd429680d5064e1d5431880bb0cde20242aa82d705d216b402d83f700b2042456f4029800603540618221066a163c0ee80330bc2177c07280d70c92041c0da82bb064e08b433284e90a3600a43aa875d02c219bc40586ef09b6173c31884dd170e02ec08182eb05ae0ba402d81a907ee039c118805882c317ec2fe85cb09be040c080816080530cd406a82bb064e000c2f080e501ae1ecc40181390cde17ec2fe85cb0b5a136c2d780290f4e039c084874b07ee216402d422d866a035432482bb064e06d408380030bc2177c07280d705ce198c09b8007045a200c33785fb0bfa17342e582d704731d6c3918b87046f13840f4823382060a12116c3270bc2177c06b87550466071411b822d0cdd08de2e682db059108b640586ef100a178406b85df064e08cc0f887450f9217541168077094a0c1402c83db1136058c2e882a306aa077c11e42338eba2e1a116c7550457177c2f081e905ae0b642e781df03c2040c026828507120ed43824137866a035415d80030bc2177c07280d700b618bc034822709e2071409b874910b2085209bc33501aa0aec193800301ca1d8c401888d027219bc02c8b4b05922b9c09b83c303cd089e1938227100619bc2e685cb05ae1a9426d42278eaa1d7409282d6844b18c405d42218b1e190c019421b8b5a01da10ac5af01cd084e00982130016015a109c5e302f1007e321801e83bb030c04b85d500ad007e325801e82f3002c04b40ed8642192415d86450186190c19a81b50136033c06b80d507020ba410984e909ee13cc27580e501f208d425983b30a5205e4584833d01ce084413e810b01da09643a387490de21d8c17182d70c56040c26c81dd012e0714361821f05921634219841c8427192415d80d505d2191406181b501ae084c5a4852902f20a24073874b02160962109c645018606d432482bb01ae12042598455020e1e6c144420d8b22089c2464041843208d200ec0410039067e2d6819e840314f410641fb89aa195a0f3c4d50aad078e26a851e83ab13541f9411189aa0442054c3eb0151074628680a8839f14e405441cd8a1602a20ddc547015106d632380a8834b1944054401d8c8e00720cfc05503a1057635e81e68227057408941978556141a0cac4eb15a9021615c80848327002c06b4145828a08b20c8c00b01cd05e657e837702f105ee27380a882f3033c15c827c8007000c1e84177800608e20b3c00305150576001834a803b000c00e41598006089201ec0030079009600180248253000c094415780061b6a0a8c0030671053e00184e48283000c1ca413b8006134209cc00304010276001809c821b000c0864135800604d2098c00302b904ae00181ba823b000c12640b3800602ca08ac0030325044e001813a821f000c0cf410b80062ed2084c003091d041e00188548083000c02040fd80060b3a077c0030da5039e00188fc81cb000c4d540d7800620da06ac00312b5032e00186d88187000c4de40bb800624c204bc0031385020e00186d080ff) (q (ReplayFast.packedGroup 6 0x16c052837509fa1d3a029c47f0502070c10c40458d1a09ea002c02f0006004400c807f0c86030c0ee8615000a16841d78abf170a1542002c0970bb2176c1dd86430292056406a815105760c84227809700ee16a41e080e70476001406980cf04ee09cc068800d00b216e411182a300b60634174818f00e1001622783210292054415d864302b2025c1d985a90782011403380e701aa08ec010858f000a0e141d580530b3a09f403c85910966016c18e80ed08f215d433240798506039c03b80d5089e035c02c802501fa00ec39082550f0e1c6439e80c70c06072c0f5817f1525001603b809701ce08ec1d983c1089e035c2cb818f0b3a09f4141807105d20bb402d81eb055e069c01e826100b2022404c8aff01fe1cd439d87550f0a0b7c39081e1070e0012038c3510eca1cdc3a5860304ae01642c8805a808b025c06a80e7047601541d5804480cf025c06a80e704761e9453980458b2e063c0d6805b05d2042c618402f808a00ba032c62f0669018e006855317090116001806500ba004403c80450d861994046864900c6129c2d6846107fa00342a985a303862e140458067079e08345854065808a000c361866505ce01e403283190b46016c02b821502162b6410d4065808a000c36180790cca0b9c0328447088a01dc003805b0b5e039c0858ad9017d019602280030d86004403286270aa6166c226858902a61fe2032c44f000601e436180450cca02340088071037a091400680910156051c0a9858d01820192055c5890b0605ac032c5b500c902460de8219089a1622038c00300f21b0c0228665011a0044321824f0c3e01c41a681c301222adc07b8b84812316242c1812301e203aa046c0750882181c313820b0b5e093a022c01100060114220808d005e1b0c28881cd0f4a145428b86070b4616b4313805700ee0924105820901ce04c402e807504322cd41e181d5011607bc23f805917b609d4311826d00b5011600180450ad615b404882190a8200bc3d282430aa6189a048c131011b190c01740458006011419a809100210116115808d0022000c2d1803300ba1e9436184e90b5a01dc0ab8235008a0164012800d0aa6114c121879d0c4e1e0c21985af16be039a022c0d30b5a01dc02e84e9046a11fc02280590766114c3ce87830e420852046c08d000502460d583b8811b1444017407980f2000c367808d0cca00ba046c079000600bc046816d0af6154c0c2408d800600bc3d2824b002201e4367836d011a052203cc079000609fc01740798b4601e40018033043a05b40ba81450aa607d2046c0030882181c314802e80f3000c00885a30066190c09886cf04320cc412380791482199203cc199088a07b2031c6430261012e12382290c4d012602c805d00ee00940b9404589020334012402f8b4600ca00ec537043d004600e85a30032004403f401d80660046321809c8007004402b85a300060cd400c864300fd000e00880c30006017402282bb005e015c33380e50192006404b80b300da01fc083801d0f662b6c065401d836a035c3ae8125003900be01780e4808f017407284930195011606480190c9201fa017c4fb09d606d403f40038006037403f40038c92000c06186670022015c07282bb008a168c2d3809700da01dc2ed85d9087606d42968047070a012403180e700961dfc017404b8bb2176c00e85cf0095018e00885a900ad012600880570186000c02285a300da025c2ed85d9008e0e1433380b3057606d4072804900c616a4073406381ca169c03b843b0cce00be0158059005e2d7a024c3e10a5a1dfc3be875d003a27fc27082d50cdd011e02b86670b4602cc07281b50a5a0aec02380970b4e01dc21d859708d211842d4818f01361204073806300b6015c2d38077089e035c0158059053a00ec196825b00921d343bb8783165d018e02b85a901ce118424084690b46025c07285a700ee10ec22780d703420fec09d805900d600ec1b982ff07b6012c3bf87b3165e057c1ab404b81ae1d74046801c808f199c189831503320c5c1d4859708d216a40d7802b0aed011615d80030022015c022805901ca0744296807900b613a406180d70b46169c2d48097022601b403b80e716ae10ec14e87b50f661edc3d8874b0eba1f243ef89ff0bee19bc552832b01210116333802b813a04c415a8ae71696018c0254003808a016406e807f0022015c0618649008e016c00180d501ca035c15d82e9005613a40e8852d044d00ae33381b5027200ac115408d83c20232015c4ad174e2b9c5a580cf16ea02bc1e18b150056079a023c0b705221654023404581ba01fc00880570cce02ac02d8079008a040a055c01100ae037403f80bd0156168c04b40ab81aa039432482bb111a1da42aa80ab0197169c03b40bd81ba01fc06a801101ca02f402d80c9012e01b432482bb020e036c44640bd880a13a403f80d50cce015c072864905760c9c08180cb017a03d408b8121056503d630b80d701ea080c08c41038302001c1d48a2d08d103d606a832700ae035c30b80bd0232226c0fc830c81bb0064064c011017f168c02b40bd81aa0a8c2dd80e6808b168c065403f8bb60a3a017c48102520e9c0844029807e1e5a008c58f006607c42c78033020e030c2ef85e10b1e00cc0ee82210022113c04e802900b604c402285af01aa113c0018335017e) (ReplayFast.packedGroup 6 0x405b8a85054d005600083a90746165400a401980020aac0288311025a0ab4128401580d607fa007c6cf0002129c0fe83fd001e0524198853d14da0a941e6850f0346074a007c00100360aac25381fd050e005402a83cd00960862006c5a9009900060058001066a01fc013800e8003002c04485a901ce006401a80270016025c00680d500b601fc00087008033002c01b400d804e002c006801d004a006454c80e702ba008a00cc131004a003400e800b011200bc2d48018804b002c0138025001e01fa012c13100160cd404480e5004e044c006801d012e016c03f83490b52039c011829d0b4e307c01580770576017421d8493000205bc27d87b30fb61fec5cd856916fe1e6c299853106fe01ea00cc02301cd003e3258018801b009c005807f0032192c005807f004e0114005800f02620274044802f00b216a4073855b004e02fc04b805b01ae01fc1a482bb00021c44006805d00de029416584f50a06179c03c81e900ee009438f803b024e010a006c00f02620274044802f004e002c03f80190402129c1fe800d03860524013868f011e2e1414080d108ea06fc032824101c1022e026807e8113002c03f8027011101362f18056806f009c059400f804e02fc005809700b601fc0078037008a0aea01bc131013a16a4072807f00020bd43d9803700ba13ec11782cb00b2026c15a80cf0b4e01dc010843b09262cc4079403780fe00043bf85a901ce163c07280d7089e00ac2d38059021201dc04c843b0076179c2f28036808b194c00c402f8b52169c0a14023853e008c02d4027805e009c00581a8804f002c00885a3001600bc2d7819100b60a7402c802b004d00be2d1800b008a002c02b805b01ae01fc050855b004e113c098809d066a129c10085ad07fa01dc2a9800d0386022c05d80d5029e02ac01782bb00020c9c3b1835302aa16bc073819b10b20c0405a874d0e8e17a4274811b13c21bc42d084910532164c61482e308ea0e14026827d08d605f40bb40bb8262002c05d8334808b192c019402f840200bc0a887af008902ee01380a10402129c005805700fe1774061822507fa0524031800d078201f41238281037e0342050c00b0022003e00580bd001e002c02d85af01aa039402b807f01ce1f5c046406d8ca6000a007c00b00fe015c007800b0006194c2d6800b00fe016c15d80010e6a01dc01380570c2e0d2405d80e50bd616bc073819b00560164050806c805300a40fd404f8052013a016c029005900260148008818300a40a040138052004a05fc029021902f60148134817700a409540b380520472057c029022902ae014810e814f00a407740838052020a03fc02900fd0286014807f00b60aec06b8099013f17ac0ad409985ea14040508a9c80db00ec036408d834a075a013c029004e084a044c00f00ad009e013800b00ba16b40ab80570052039403b849300fe13ec02d85af0f86039a020c6cf02ea03a4020406f860614140538a9c804f002c008800b00ba016c02b8089026216b404e8029096601fc04280cf01ce0084046802709ea043c03780d4812302ec3188334811b073c23c40898016017402c85ad00ee016c02b85af0c46039a03cc1cf13b500ce014803280e313ac291405380a604c2036c743047d019e0a4804480cb08042538ac30529014e02980650c1e0862032c053033a0e32029c3bb170a08644ed4049866e054430683c3029a100a01fc06500d100e60e08038805f07bc0a8826480531914002401d803e0272008c64b0005003e2f18096800b002c001c003002200bc0ee801900fe001402e86430c920aec0988643066a144404b8201094e04fc1fe800d08c22dd404d81c30752003c06a801d00b60ba42d480e7052e2d94315401d80d607f40c481e5042d0016017801900fe190c0028130800f13dc080802908a5001601781dd0b5200bc0ee85a701ce030c0018011005e077400c807f000a0f0c29e8075089e025c2ec80770c860cd4036801d007e0e14003805b00a60314067805900760124052802506e9014e29e847e800f001c23f404985460a7406a86ed00b5001e0738077019e016401d844f004a03141c286ed0c92035415185950a7609d4003826b01360dd2003c007184e0e840c680d0807f01dc073844f012e035c2cb818f08fe0314067805900760094024805b0dda19240d380d5057603441518aff06e60e0c0da87350e760f6c05187c90e2e174401f80df03c2027a00ec07701ce14f422787a5003a165c0c781ad00b603e423f8059004a031401d8049853a02943a7401d8a2a1e942748077082a11b422780d7070a0eac1b980f90c92016401285f50576114c3ce87a10f061d4439083b70ef20af402d81ad17110016061802f012e17642ed81dd003201fc0088003000a00741dd83b30b1e025c2d483c10b3a039c140827904ca11d423980d10092035407e823b07f60e1403c404980b20a0c22786c70556103c02d815506c2029433284e9009101166098044803b00bc0ee85a70006004401781dd003201fc00280c3012e190c19a806d0b52019c06a807701ce113c1328059004a00ec1328059054608ec321833504de035c32481b500a60aec05180d3007e00343968211167e1ccc39d89ff0e2e2a2409e801c80cf00840738077089e009c02c80250076014c06280d3001a070c60982870506))) (q (ReplayFast.packedGroup 5 0x4c4022801702e2019c02880750a7a008c0088595009500560018045002e003401780350072005401240018006002c0098007066a0aec0728083003a01dc00080d505de006402e81a50a5a072200cc00b066a04c4005801301ca06942778017001a039c03f8059054603ea000c0030016004c003807701ca005c00c81a509de14b4000805d008e01c40e487b505ce1e6c4f180808003005c0448055008a0ea4000801f00ce052403280990816062a00fc055006100762d38016801b001c009800b0019006e001800b000e0354060842a802f001c005808a802303441af8026800f05e4001c5a30016000c019864b0139000e005800701aa0044019801f0b5e013c07385ad00ee055c001800f0261000e00580130326015c0088033009e156c2f4805d000613d430b8059007a0a8c01d845301461e7404f87830f25003e005804100f2012400e40078016011400f8335000e02bc0078130800f007c098800b0026064c00880330b5a055c03b85af01ce007c19a80570bd217ac2ee80450692017400184f50c2e01ec033865301ca105415d81950a5a124c3cb879d14061e6c00382c713fe1c9c3c187b3013e0aa43c487d50cde136c2b1871f00c20f8c0b283790e41000e00581a5000500462d1800b0022002c036800b066a04e4098800b003616b400b80028037002c00982bb066a006c02c85af01ce00a406a8327054600b40464029813a16bc098804500ce01cc30383c3157e018c04a806b005600a41af83ed073e174c102805a805706ec01580a908b605ea00dc00b0022002c00d86530065006e04e801b0b5e021c098401b803e002c048800b00fa16bc021801b009a00fa01bc4a700de00da03dc045001d013603d807f009a02140e081b080030fec0004087810e000204cc2870001025e1348000812730e4000408983b60002040cc05000101fe0b4800080fb0fdc000406b80d6000203dc183000101e6246800080df07f4000403d807a0002032c13b0001018e153800080bf081c000405b83a60002028c5b9000101362c88000809714ec000404585560002021c30f0001010615780008037006c000401d803a000201bc4a7042d00d61008066806301d4306805e805f00040ba8890803b2d0c10683811612033c510801c801f0004020800f0b5e019c30383c30a7a168c55f8093004500ae0dd8b1c804f00043468196804b00041fd859718722aec234846100d602e4130826307d203645f0402380020aac13e8a1908fe0ccc03e40098002129c0408bf10012118200bc0010c02129c10083fd00c60f040188bbb01c6005a00ec001091a16440e08799015a052a00dc6af149a) (q (ReplayFast.packedGroup 2 0x39c000801101aa0c9c17781a50006017421387fd0dde18bc00d8069001e0162001c013000e002c00180010576014c00880a7066a035419382ef034a00340738077002e025c02c803b0546006c3b28737159218bc0db8069006e002425380b10126117c04783fd0222017c08f4011801a00040298021002a) (ReplayFast.packedGroup 0 0x50ca6192c04e80070026002c19a82bb001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471399 : (runProg 6 (evenMask 217) (s2471399,get4 s2471399 0) p2471399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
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
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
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
  intro h54 h59 h115 h116 h122 h125
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u51 := (R u115 Z2594 115)
  have u52 := (R u116 Z2647 116)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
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
  have good : Claims4 f s2471399 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1074 6),(R u6 Z1923 6),(R u115 Z2833 115)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3978,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1374 u89 89) u123 123),Z2223,(R Z3262 u123 123)⟩,⟨⟨Z590,Z4047,Z590,Z590⟩,Z1496,Z2345,Z3384⟩,⟨⟨(R u1 Z798 1),Z4120,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u65 Z1679 65),Z2479,Z3654⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3919,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1148 71),(R u71 Z1991 71),(R u116 Z2902 116)⟩,⟨⟨Z433,Z3995,Z433,Z433⟩,Z1391,Z2241,Z3279⟩,⟨⟨(R u6 Z653 6),Z4065,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1534,Z2378,Z3472⟩,⟨⟨Z873,Z4138,Z873,Z873⟩,Z1725,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3715⟩⟩,⟨⟨⟨Z190,Z3942,Z190,Z190⟩,Z1191,Z2045,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z472,Z4013,Z472,Z472⟩,Z1414,Z2264,Z3303⟩,⟨⟨(R u7 Z704 7),Z4085,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1582,Z2415,Z3524⟩,⟨⟨(R u115 Z939 115),Z4161,(R u115 Z939 115),(R u115 Z939 115)⟩,(R u115 Z1786 115),(R u116 Z2690 116),Z3778⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3960,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1309,(R (R Z2164 u105 105) u122 122),(R u125 Z3188 125)⟩,⟨⟨Z552,Z4030,Z552,Z552⟩,(R u125 Z1458 125),(R (R Z2302 u41 41) u61 61),Z3319⟩,⟨⟨Z755,Z4102,Z755,Z755⟩,Z1625,Z2456,Z3614⟩,⟨Z1022,Z1869,(R u54 Z2760 54),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1095 70),(R u70 Z1938 70),(R u115 Z2839 115)⟩,⟨⟨Z368,Z3982,Z368,Z368⟩,Z1378,Z2227,Z3267⟩,⟨⟨(R Z602 u5 5),Z4051,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1511,Z2356,Z3415⟩,⟨⟨(R u65 Z824 65),Z4124,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1696,Z2485,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3924,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1155 71),(R u71 Z2000 71),(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z443,Z3999,Z443,Z443⟩,Z1395,Z2251,Z3283⟩,⟨⟨(R u70 Z668 70),Z4069,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1549,Z2382,Z3491⟩,⟨⟨Z882,Z4143,Z882,Z882⟩,Z1736,(R u116 (R u115 Z2677 115) 116),Z3739⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3946,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1202,Z2059,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z503,Z4017,Z503,Z503⟩,Z1421,Z2268,Z3307⟩,⟨⟨(R u71 Z723 71),Z4089,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1587,Z2420,Z3564⟩,⟨⟨(R Z975 u52 52),Z4165,(R Z975 u52 52),(R Z975 u52 52)⟩,(R Z1823 u52 52),Z2700,Z3803⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3964,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z1319 u89 89) u122 122),(R (R Z2168 u105 105) u122 122),(R u59 Z3216 59)⟩,⟨⟨Z557,Z4034,Z557,Z557⟩,Z1482,Z2329,Z3333⟩,⟨⟨Z763,Z4106,Z763,Z763⟩,Z1635,Z2461,Z3618⟩,⟨Z1035,Z1884,(R u54 Z2770 54),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3906,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1110,(R u70 Z1949 70),(R u115 Z2849 115)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3986,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1382,Z2233,Z3271⟩,⟨⟨(R Z630 u69 69),Z4055,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1519,Z2367,Z3433⟩,⟨⟨Z846,Z4129,Z846,Z846⟩,Z1707,(R u54 Z2560 54),Z3683⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3930,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1168,Z2005,(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z454,Z4005,Z454,Z454⟩,Z1405,Z2255,Z3293⟩,⟨⟨(R u70 Z676 70),Z4074,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1565,Z2390,Z3505⟩,⟨⟨Z894,Z4148,Z894,Z894⟩,Z1745,(R u116 (R u115 Z2681 115) 116),Z3758⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3950,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1212,Z2135,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z516,Z4021,Z516,Z516⟩,Z1428,Z2274,Z3311⟩,⟨⟨(R u71 Z730 71),Z4093,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1609,Z2425,Z3570⟩,⟨(R u116 Z990 116),(R u116 Z1833 116),(R (R Z2726 u49 49) u61 61),Z3816⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3970,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1353,Z2203,(R u125 Z3239 125)⟩,⟨⟨Z572,Z4038,Z572,Z572⟩,Z1486,Z2333,Z3341⟩,⟨⟨Z778,Z4111,Z778,Z778⟩,Z1639,Z2467,Z3625⟩,⟨(R Z1054 u69 69),(R Z1902 u69 69),Z2806,Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3915,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1129 7),(R u7 Z1965 7),(R u54 Z2862 54)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3991,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1387,Z2237,Z3275⟩,⟨⟨(R u6 Z647 6),Z4060,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1525,Z2372,Z3439⟩,⟨⟨Z858,Z4133,Z858,Z858⟩,Z1718,(R u116 (R u115 Z2626 115) 116),Z3708⟩⟩,⟨⟨⟨Z141,Z3934,Z141,Z141⟩,Z1178,Z2023,(R u59 Z3059 59)⟩,⟨⟨Z466,Z4009,Z466,Z466⟩,Z1409,Z2259,Z3298⟩,⟨⟨(R u7 Z688 7),Z4079,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1572,Z2409,Z3512⟩,⟨⟨Z899,Z4152,Z899,Z899⟩,(R u115 Z1778 115),(R u116 Z2685 116),Z3762⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3956,(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R Z1292 u25 25) u58 58),(R (R Z2142 u41 41) u58 58),Z3158⟩,⟨⟨Z526,Z4025,Z526,Z526⟩,(R (R Z1451 u25 25) u61 61),Z2285,Z3315⟩,⟨⟨Z746,Z4098,Z746,Z746⟩,Z1613,Z2434,Z3594⟩,⟨Z1004,Z1847,(R u54 Z2756 54),Z3826⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3974,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1370 u89 89) u123 123),(R (R Z2219 u105 105) u123 123),(R u125 Z3251 125)⟩,⟨⟨Z577,Z4043,Z577,Z577⟩,Z1491,Z2340,Z3376⟩,⟨⟨Z787,Z4115,Z787,Z787⟩,(R u1 Z1653 1),Z2474,Z3644⟩,⟨(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1915 6) 54),Z2815,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3882,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1924 6) 54),Z2834⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3979,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1375,Z2224,Z3264⟩,⟨⟨Z596,Z4048,Z596,Z596⟩,Z1500,Z2346,Z3386⟩,⟨⟨(R u1 Z804 1),Z4121,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1687 u105 105) u113 113),Z2482,Z3656⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3920,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1150 71),(R u71 Z1993 71),(R u116 Z2903 116)⟩,⟨⟨Z434,Z3996,Z434,Z434⟩,Z1392,Z2242,Z3280⟩,⟨⟨(R u70 Z661 70),Z4066,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1535,Z2379,Z3479⟩,⟨⟨Z876,Z4139,Z876,Z876⟩,Z1727,(R u116 (R u115 Z2674 115) 116),Z3733⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3943,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1193,Z2049,(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z473,Z4014,Z473,Z473⟩,Z1417,Z2265,Z3304⟩,⟨⟨(R u71 Z717 71),Z4086,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1583,Z2416,Z3546⟩,⟨⟨(R u115 Z942 115),Z4162,(R u115 Z942 115),(R u115 Z942 115)⟩,(R u115 Z1789 115),(R u116 Z2691 116),Z3780⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3961,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1312,(R Z2165 u105 105),(R u125 Z3194 125)⟩,⟨⟨Z553,Z4031,Z553,Z553⟩,(R u125 Z1470 125),(R u125 Z2305 125),Z3320⟩,⟨⟨Z758,Z4103,Z758,Z758⟩,Z1627,Z2458,Z3615⟩,⟨(R Z1027 u5 5),(R Z1875 u5 5),(R u54 Z2764 54),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1097 70),(R u70 Z1940 70),(R u115 Z2843 115)⟩,⟨⟨(R u1 Z370 1),Z3983,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1379,Z2228,Z3268⟩,⟨⟨Z612,Z4052,Z612,Z612⟩,Z1512,Z2358,Z3417⟩,⟨⟨(R u65 Z830 65),Z4125,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1701,Z2486,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3925,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1156 71),(R u71 Z2002 71),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z446,Z4000,Z446,Z446⟩,Z1402,Z2252,Z3284⟩,⟨⟨(R u70 Z670 70),Z4070,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1550,Z2383,Z3495⟩,⟨⟨Z886,Z4144,Z886,Z886⟩,Z1741,(R u116 (R u115 Z2678 115) 116),Z3741⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3947,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1204,Z2060,(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨Z506,Z4018,Z506,Z506⟩,Z1422,Z2270,Z3308⟩,⟨⟨(R u71 Z726 71),Z4090,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1601,Z2421,Z3566⟩,⟨⟨(R Z976 u52 52),Z4166,(R Z976 u52 52),(R Z976 u52 52)⟩,(R Z1824 u52 52),(R u54 Z2703 54),Z3805⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3965,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1320 u89 89) u122 122),(R Z2169 u122 122),(R u59 Z3228 59)⟩,⟨⟨Z560,Z4035,Z560,Z560⟩,Z1483,Z2330,Z3335⟩,⟨⟨Z772,Z4108,Z772,Z772⟩,Z1636,Z2463,Z3619⟩,⟨Z1037,Z1889,(R u54 Z2771 54),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3908,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1113 7),(R Z1952 u118 118),(R u115 Z2850 115)⟩,⟨⟨(R u65 Z396 65),Z3988,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1383,Z2234,Z3272⟩,⟨⟨Z633,Z4056,Z633,Z633⟩,Z1520,Z2368,Z3434⟩,⟨⟨Z847,Z4130,Z847,Z847⟩,Z1710,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3931,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1170,Z2011,(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z457,Z4006,Z457,Z457⟩,Z1406,Z2256,Z3294⟩,⟨⟨(R u70 Z677 70),Z4075,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1566,Z2392,Z3508⟩,⟨⟨Z895,Z4149,Z895,Z895⟩,Z1746,(R u116 (R u115 Z2682 115) 116),Z3759⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3953,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1215,(R (R Z2138 u41 41) u58 58),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z519,Z4022,Z519,Z519⟩,Z1436,Z2275,Z3312⟩,⟨⟨(R u71 Z732 71),Z4094,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1610,Z2427,Z3589⟩,⟨(R u116 Z992 116),(R u116 Z1835 116),(R (R Z2749 u113 113) u118 118),Z3817⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3971,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1354,Z2205,(R u125 Z3240 125)⟩,⟨⟨Z574,Z4039,Z574,Z574⟩,Z1487,Z2334,Z3372⟩,⟨⟨Z781,Z4112,Z781,Z781⟩,Z1640,Z2470,Z3632⟩,⟨(R Z1056 u69 69),(R Z1903 u69 69),Z2808,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3916,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1142 71),(R u7 Z1971 7),(R u54 Z2875 54)⟩,⟨⟨Z421,Z3992,Z421,Z421⟩,Z1388,Z2238,Z3276⟩,⟨⟨(R u6 Z648 6),Z4061,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1526,Z2374,Z3441⟩,⟨⟨Z860,Z4135,Z860,Z860⟩,Z1721,(R u116 (R u115 Z2627 115) 116),Z3710⟩⟩,⟨⟨⟨Z161,Z3936,Z161,Z161⟩,Z1181,Z2028,(R (R Z3078 u52 52) u58 58)⟩,⟨⟨Z468,Z4010,Z468,Z468⟩,Z1410,Z2261,Z3299⟩,⟨⟨(R u7 Z691 7),Z4080,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1573,Z2411,Z3514⟩,⟨⟨(R Z924 u51 51),Z4158,(R Z924 u51 51),(R Z924 u51 51)⟩,(R u115 Z1780 115),(R u116 Z2686 116),Z3763⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3957,(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R Z1293 u25 25) u58 58),Z2156,(R u54 Z3173 54)⟩,⟨⟨Z527,Z4027,Z527,Z527⟩,(R Z1452 u61 61),(R (R Z2297 u41 41) u61 61),Z3316⟩,⟨⟨Z749,Z4099,Z749,Z749⟩,Z1614,Z2435,Z3595⟩,⟨Z1011,Z1852,(R u54 Z2757 54),Z3827⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3975,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1371 u89 89) u123 123),(R (R Z2220 u105 105) u123 123),(R u125 Z3252 125)⟩,⟨⟨Z578,Z4044,Z578,Z578⟩,Z1492,Z2341,Z3378⟩,⟨⟨Z789,Z4116,Z789,Z789⟩,(R (R Z1661 u41 41) u49 49),Z2476,Z3645⟩,⟨(R u6 Z1069 6),(R u6 Z1918 6),Z2820,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3883,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1089 70),(R u54 (R u6 Z1925 6) 54),(R u115 Z2837 115)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3980,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1376,Z2225,Z3265⟩,⟨⟨Z599,Z4049,Z599,Z599⟩,Z1509,Z2348,Z3388⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4122,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1693,Z2483,Z3658⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3921,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1152 71),(R u71 Z1997 71),(R u116 Z2904 116)⟩,⟨⟨Z437,Z3997,Z437,Z437⟩,Z1393,Z2243,Z3281⟩,⟨⟨(R u70 Z664 70),Z4067,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1536,Z2380,Z3481⟩,⟨⟨Z878,Z4140,Z878,Z878⟩,Z1730,(R u116 (R u115 Z2675 115) 116),Z3735⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3944,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1196,Z2051,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z474,Z4015,Z474,Z474⟩,Z1419,Z2266,Z3305⟩,⟨⟨(R u71 Z720 71),Z4087,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1584,Z2418,Z3550⟩,⟨⟨Z951,Z4163,Z951,Z951⟩,Z1799,(R u116 Z2693 116),Z3782⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3962,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2166 u105 105) u122 122),(R (R Z3210 u118 118) u122 122)⟩,⟨⟨Z554,Z4032,Z554,Z554⟩,(R Z1475 u89 89),(R u125 Z2310 125),Z3321⟩,⟨⟨Z760,Z4104,Z760,Z760⟩,Z1629,Z2459,Z3616⟩,⟨Z1031,Z1879,(R u54 Z2767 54),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3902,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1100 70),(R u70 Z1944 70),(R u115 Z2844 115)⟩,⟨⟨(R u1 Z373 1),Z3984,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1380,Z2229,Z3269⟩,⟨⟨(R Z627 u69 69),Z4053,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1513,Z2361,Z3422⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4127,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1704,Z2487,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3926,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1158,(R u71 Z2003 71),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z450,Z4001,Z450,Z450⟩,Z1403,Z2253,Z3291⟩,⟨⟨(R u70 Z673 70),Z4072,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1561,Z2385,Z3498⟩,⟨⟨Z889,Z4145,Z889,Z889⟩,Z1742,(R u116 (R u115 Z2679 115) 116),Z3746⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3948,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1207,Z2061,(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨Z507,Z4019,Z507,Z507⟩,Z1426,Z2271,Z3309⟩,⟨⟨(R u71 Z727 71),Z4091,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1603,Z2422,Z3568⟩,⟨⟨(R Z977 u52 52),Z4167,(R Z977 u52 52),(R Z977 u52 52)⟩,(R Z1825 u52 52),(R u54 Z2704 54),Z3806⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3966,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1321 u122 122),Z2170,Z3231⟩,⟨⟨Z565,Z4036,Z565,Z565⟩,Z1484,Z2331,Z3337⟩,⟨⟨Z775,Z4109,Z775,Z775⟩,Z1637,Z2464,Z3620⟩,⟨Z1043,Z1890,(R u54 Z2778 54),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3910,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1116 7),Z1958,Z2856⟩,⟨⟨(R u65 Z399 65),Z3989,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1384,Z2235,Z3273⟩,⟨⟨(R u6 Z641 6),Z4058,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1522,Z2369,Z3436⟩,⟨⟨Z849,Z4131,Z849,Z849⟩,Z1715,(R u116 Z2583 116),Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3932,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1172,Z2016,Z3052⟩,⟨⟨Z459,Z4007,Z459,Z459⟩,Z1407,Z2257,Z3296⟩,⟨⟨(R u70 Z679 70),Z4076,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1567,Z2394,Z3509⟩,⟨⟨Z897,Z4150,Z897,Z897⟩,Z1747,(R u116 (R u115 Z2683 115) 116),Z3760⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3954,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1269,(R (R Z2140 u41 41) u58 58),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z521,Z4023,Z521,Z521⟩,Z1442,Z2276,Z3313⟩,⟨⟨Z739,Z4095,Z739,Z739⟩,Z1611,Z2430,Z3591⟩,⟨(R u116 Z995 116),(R u116 Z1839 116),(R u54 Z2754 54),Z3818⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3972,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1356,Z2214,(R u125 Z3241 125)⟩,⟨⟨Z575,Z4040,Z575,Z575⟩,Z1488,Z2335,Z3373⟩,⟨⟨Z784,Z4113,Z784,Z784⟩,(R u1 Z1644 1),Z2471,Z3635⟩,⟨Z1057,Z1905,Z2809,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3917,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1144 71),Z1979,(R Z2884 u52 52)⟩,⟨⟨Z424,Z3993,Z424,Z424⟩,Z1389,Z2239,Z3277⟩,⟨⟨(R u6 Z650 6),Z4062,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1528,Z2376,Z3469⟩,⟨⟨Z868,Z4136,Z868,Z868⟩,Z1722,(R u116 (R u115 Z2630 115) 116),Z3712⟩⟩,⟨⟨⟨Z188,Z3937,Z188,Z188⟩,Z1186,Z2035,(R u116 Z3095 116)⟩,⟨⟨Z469,Z4011,Z469,Z469⟩,Z1411,Z2262,Z3300⟩,⟨⟨(R u7 Z695 7),Z4081,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1578,Z2413,Z3515⟩,⟨⟨(R u115 Z933 115),Z4159,(R u115 Z933 115),(R u115 Z933 115)⟩,Z1783,(R u116 Z2687 116),Z3764⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3958,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R Z1294 u25 25) u58 58),Z2158,(R (R Z3181 u58 58) u61 61)⟩,⟨⟨Z550,Z4028,Z550,Z550⟩,(R (R Z1453 u25 25) u61 61),(R (R Z2299 u41 41) u61 61),Z3317⟩,⟨⟨Z751,Z4100,Z751,Z751⟩,Z1616,Z2449,Z3596⟩,⟨Z1013,Z1860,(R u54 Z2758 54),Z3828⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3976,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1372 u89 89) u123 123),(R Z2221 u123 123),(R u125 Z3253 125)⟩,⟨⟨Z579,Z4045,Z579,Z579⟩,Z1493,Z2342,Z3380⟩,⟨⟨Z792,Z4118,Z792,Z792⟩,(R u65 Z1670 65),Z2477,Z3652⟩,⟨(R u6 Z1071 6),(R u6 Z1920 6),Z2821,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1091 70),(R u70 Z1935 70),(R u115 Z2838 115)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3981,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1377,Z2226,Z3266⟩,⟨⟨(R Z601 u5 5),Z4050,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1510,Z2351,Z3403⟩,⟨⟨(R u65 Z821 65),Z4123,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1695,Z2484,Z3660⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3922,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1153 71),(R u71 Z1999 71),(R Z2909 u118 118)⟩,⟨⟨Z440,Z3998,Z440,Z440⟩,Z1394,Z2250,Z3282⟩,⟨⟨(R u70 Z667 70),Z4068,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1538,Z2381,Z3485⟩,⟨⟨Z880,Z4142,Z880,Z880⟩,Z1733,(R u116 (R u115 Z2676 115) 116),Z3737⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3945,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1198,Z2054,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z500,Z4016,Z500,Z500⟩,Z1420,Z2267,Z3306⟩,⟨⟨(R u71 Z721 71),Z4088,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1586,Z2419,Z3563⟩,⟨⟨(R Z973 u52 52),Z4164,(R Z973 u52 52),(R Z973 u52 52)⟩,(R Z1820 u52 52),(R u116 Z2699 116),Z3783⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3963,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R Z1318 u89 89) u122 122),(R (R Z2167 u105 105) u122 122),Z3211⟩,⟨⟨Z555,Z4033,Z555,Z555⟩,Z1481,(R Z2324 u105 105),Z3331⟩,⟨⟨Z761,Z4105,Z761,Z761⟩,Z1634,Z2460,Z3617⟩,⟨Z1034,Z1881,(R u54 Z2768 54),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3904,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1105 u118 118),(R u70 Z1946 70),(R u115 Z2845 115)⟩,⟨⟨(R u1 Z379 1),Z3985,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1381,Z2230,Z3270⟩,⟨⟨(R Z628 u69 69),Z4054,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1518,Z2366,Z3424⟩,⟨⟨Z845,Z4128,Z845,Z845⟩,Z1705,Z2541,Z3682⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3929,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1163,(R u71 Z2004 71),(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z451,Z4002,Z451,Z451⟩,Z1404,Z2254,Z3292⟩,⟨⟨(R u70 Z674 70),Z4073,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1562,Z2388,Z3500⟩,⟨⟨Z892,Z4146,Z892,Z892⟩,Z1744,(R u116 (R u115 Z2680 115) 116),Z3756⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3949,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1210,Z2117,(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨Z510,Z4020,Z510,Z510⟩,Z1427,Z2273,Z3310⟩,⟨⟨(R u71 Z729 71),Z4092,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1607,Z2424,Z3569⟩,⟨(R u116 Z987 116),(R u116 Z1828 116),(R u54 Z2710 54),Z3808⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3969,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1322,Z2201,(R Z3235 u61 61)⟩,⟨⟨Z566,Z4037,Z566,Z566⟩,Z1485,Z2332,Z3339⟩,⟨⟨Z777,Z4110,Z777,Z777⟩,Z1638,Z2465,Z3623⟩,⟨(R Z1051 u69 69),(R Z1900 u69 69),(R u54 Z2779 54),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3914,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1124 7),(R u7 Z1962 7),Z2859⟩,⟨⟨(R u65 Z405 65),Z3990,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1386,Z2236,Z3274⟩,⟨⟨(R u6 Z642 6),Z4059,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1523,Z2371,Z3437⟩,⟨⟨Z856,Z4132,Z856,Z856⟩,Z1716,(R (R (R Z2592 u113 113) u118 118) u122 122),Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3933,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1174,Z2022,(R u59 Z3058 59)⟩,⟨⟨Z463,Z4008,Z463,Z463⟩,Z1408,Z2258,Z3297⟩,⟨⟨Z686,Z4077,Z686,Z686⟩,Z1571,Z2396,Z3510⟩,⟨⟨Z898,Z4151,Z898,Z898⟩,(R Z1772 u51 51),(R u116 Z2684 116),Z3761⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3955,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R Z1291 u25 25) u58 58),(R (R Z2141 u41 41) u58 58),(R u125 Z3155 125)⟩,⟨⟨Z522,Z4024,Z522,Z522⟩,(R (R Z1450 u25 25) u61 61),Z2280,Z3314⟩,⟨⟨Z745,Z4097,Z745,Z745⟩,Z1612,Z2432,Z3593⟩,⟨Z998,(R u116 Z1841 116),(R u54 Z2755 54),Z3823⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3973,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1365,(R (R Z2217 u105 105) u123 123),Z3247⟩,⟨⟨Z576,Z4041,Z576,Z576⟩,Z1490,Z2336,Z3375⟩,⟨⟨Z786,Z4114,Z786,Z786⟩,(R u1 Z1647 1),Z2473,Z3641⟩,⟨(R u6 Z1063 6),(R u6 Z1909 6),Z2810,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3918,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1146 71),(R u71 Z1988 71),(R u116 Z2892 116)⟩,⟨⟨Z425,Z3994,Z425,Z425⟩,Z1390,Z2240,Z3278⟩,⟨⟨(R u6 Z651 6),Z4064,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1531,Z2377,Z3470⟩,⟨⟨Z870,Z4137,Z870,Z870⟩,Z1724,(R u115 Z2639 115),Z3713⟩⟩,⟨⟨⟨Z189,Z3938,Z189,Z189⟩,Z1187,Z2042,(R u116 Z3096 116)⟩,⟨⟨Z471,Z4012,Z471,Z471⟩,Z1413,Z2263,Z3302⟩,⟨⟨(R u7 Z697 7),Z4083,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1579,Z2414,Z3519⟩,⟨⟨(R u115 Z937 115),Z4160,(R u115 Z937 115),(R u115 Z937 115)⟩,(R u115 Z1784 115),(R u116 Z2688 116),Z3776⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3959,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1307,Z2161,(R u125 Z3187 125)⟩,⟨⟨Z551,Z4029,Z551,Z551⟩,(R (R Z1454 u25 25) u61 61),(R Z2300 u61 61),Z3318⟩,⟨⟨Z752,Z4101,Z752,Z752⟩,Z1619,Z2450,Z3613⟩,⟨Z1019,Z1866,(R u54 Z2759 54),Z3829⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3977,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1373 u123 123),(R (R Z2222 u105 105) u123 123),Z3257⟩,⟨⟨Z580,Z4046,Z580,Z580⟩,Z1494,Z2343,Z3382⟩,⟨⟨(R u1 Z795 1),Z4119,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u65 Z1673 65),Z2478,Z3653⟩,⟨(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1921 6) 54),(R Z2829 u51 51),Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471399 ok2471399)
